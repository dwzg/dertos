import MC.Image.KernelSet
import DeRTOS.Proofs.Kernel

/-!
# The bytes of `kernel::set` in a kernel image, against the proven core

`set` of the proven core (`crates/dertos-core/src/kernel.rs`) sets
notifications for a task. In the kernel of the system `check` for RISC-V
it stands as a function of its own: 36 instructions, no loop. The theorem
at the end, `set_agrees`, says that these bytes do to the table of tasks
in memory what the model that Aeneas made of the source does to its table,
and leave the effect that the model returns.

For that the proof has to say how a task lies in memory. It says only
what this function reads or writes: where the state and the kept
notifications of a task are, and which number stands for which state. The
compiler chose all of it; none of it is taken on trust. A wrong number
makes the proof fail.
-/

open MC MC.Image.KernelSet DeRTOS.Spec
open Aeneas Aeneas.Std dertos_core dertos_core.task

namespace MC.Proof.KernelSet

/-! ## How a task and an effect lie in memory -/

/-- The number that stands for a state. A state that carries an optional
time has the numbers 0 and 1, of that option, and the others follow from 2
on in the order of the source, with a gap where that state would be. -/
def tag : TaskState → Word
  | .Receiving none => 0#32
  | .Receiving (some _) => 1#32
  | .Runnable => 2#32
  | .Sleeping _ => 3#32
  | .Faulted => 4#32
  | .Sending _ => 6#32
  | .Awaiting _ => 7#32

/-- What is said of the 80 bytes of a task at `a`: the number of its state
is a word of eight bytes at 24, and its kept notifications are the word at
72. -/
structure TaskAt (s : State) (a : Word) (t : Task) : Prop where
  tag : s.word (a + 24#32) = tag t.state
  high : s.word (a + 28#32) = 0#32
  pending : s.word (a + 72#32) = t.pending.bv

/-- A table of tasks at `table`: 80 bytes each, one after the other. -/
def TableAt (s : State) (table : Word) (tasks : List Task) : Prop :=
  ∀ i (h : i < tasks.length), TaskAt s (table + BitVec.ofNat 32 (80 * i)) tasks[i]

/-- An effect in the twelve bytes at `a`, for the two effects that `set`
has: a number, and for a notification the task and the bits. -/
def EffectAt (s : State) (a : Word) : kernel.Effect → Prop
  | .Nothing => s.word a = 0#32
  | .Notification receiver bits =>
    s.word a = 2#32 ∧ s.word (a + 4#32) = BitVec.ofNat 32 receiver.val ∧
      s.word (a + 8#32) = bits.bv
  | _ => False

/-! ## The three ways through the code

Each from the place where `a1` holds the address of the task, and each
said of the number `tg` at 24 that takes the code that way. -/

theorem kept_not_used : ∀ r, kept r →
    r ≠ 11#5 ∧ r ≠ 12#5 ∧ r ≠ 14#5 ∧ r ≠ 15#5 ∧ r ≠ 16#5 := by
  unfold kept
  decide

/-- What is read through the stores that the code has made, in the task
or in the result, which lie apart. -/
macro "settle" : tactic =>
  `(tactic| simp (disch := first | bv_omega | fail) only [State.put_word_same, Apart.word_left ‹Apart _ 12 _ 80›,
              Apart.word_right ‹Apart _ 12 _ 80›, State.put_word_ne, State.put_mem_ne])

/-- No register that a function keeps is one that the code writes. -/
macro "untouched" : tactic =>
  `(tactic| (intro r hr
             obtain ⟨n11, n12, n14, n15, n16⟩ := kept_not_used r hr
             simp only [n11, n12, n14, n15, n16, reduceIte]))

/-- A task that waits for a message: it becomes runnable, and the effect
is a notification. -/
theorem receiving (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x800064b0#32)
    (tg : Word) (htag : t.word (t.get 11#5 + 24#32) = tg) (hlow : tg < 2#32)
    (hhigh : t.word (t.get 11#5 + 28#32) = 0#32)
    (hct : Apart entry code.size (t.get 11#5) 80) (hco : Apart entry code.size (t.get 10#5) 12)
    (hot : Apart (t.get 10#5) 12 (t.get 11#5) 80) :
    Leads t fun u => u.pc = t.get 1#5 &&& ~~~1#32 ∧
      u.word (t.get 11#5 + 24#32) = 2#32 ∧ u.word (t.get 11#5 + 28#32) = 0#32 ∧
      u.word (t.get 11#5 + 72#32) = t.word (t.get 11#5 + 72#32) ∧
      u.word (t.get 10#5) = 2#32 ∧ u.word (t.get 10#5 + 4#32) = t.get 12#5 ∧
      u.word (t.get 10#5 + 8#32) = t.get 13#5 ∧
      (∀ x, 80 ≤ (x - t.get 11#5).toNat → 12 ≤ (x - t.get 10#5).toNat → u.mem x = t.mem x) ∧
      ∀ r, kept r → u.get r = t.get r := by
  walk
  arrive
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun x h1 h2 => ?_, ?_⟩
  iterate 7 settle
  untouched

/-- A task that has faulted: nothing changes, and the effect is nothing. -/
theorem faulted (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x800064b0#32)
    (htag : t.word (t.get 11#5 + 24#32) = 4#32)
    (hct : Apart entry code.size (t.get 11#5) 80) (hco : Apart entry code.size (t.get 10#5) 12)
    (hot : Apart (t.get 10#5) 12 (t.get 11#5) 80) :
    Leads t fun u => u.pc = t.get 1#5 &&& ~~~1#32 ∧
      u.word (t.get 11#5 + 24#32) = t.word (t.get 11#5 + 24#32) ∧
      u.word (t.get 11#5 + 28#32) = t.word (t.get 11#5 + 28#32) ∧
      u.word (t.get 11#5 + 72#32) = t.word (t.get 11#5 + 72#32) ∧
      u.word (t.get 10#5) = 0#32 ∧
      (∀ x, 80 ≤ (x - t.get 11#5).toNat → 12 ≤ (x - t.get 10#5).toNat → u.mem x = t.mem x) ∧
      ∀ r, kept r → u.get r = t.get r := by
  walk
  arrive
  refine ⟨?_, ?_, ?_, ?_, fun x h1 h2 => ?_, ?_⟩
  iterate 5 settle
  untouched

/-- A task in any other state: the notifications are kept for it, and the
effect is nothing. -/
theorem other (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x800064b0#32)
    (tg : Word) (htag : t.word (t.get 11#5 + 24#32) = tg) (hlow : ¬tg < 2#32) (h4 : ¬tg = 4#32)
    (h5 : ¬tg = 5#32)
    (hct : Apart entry code.size (t.get 11#5) 80) (hco : Apart entry code.size (t.get 10#5) 12)
    (hot : Apart (t.get 10#5) 12 (t.get 11#5) 80) :
    Leads t fun u => u.pc = t.get 1#5 &&& ~~~1#32 ∧
      u.word (t.get 11#5 + 24#32) = t.word (t.get 11#5 + 24#32) ∧
      u.word (t.get 11#5 + 28#32) = t.word (t.get 11#5 + 28#32) ∧
      u.word (t.get 11#5 + 72#32) = t.word (t.get 11#5 + 72#32) ||| t.get 13#5 ∧
      u.word (t.get 10#5) = 0#32 ∧
      (∀ x, 80 ≤ (x - t.get 11#5).toNat → 12 ≤ (x - t.get 10#5).toNat → u.mem x = t.mem x) ∧
      ∀ r, kept r → u.get r = t.get r := by
  walk
  arrive
  refine ⟨?_, ?_, ?_, ?_, fun x h1 h2 => ?_, ?_⟩
  iterate 5 settle
  untouched

/-! ## One task -/

/-- What setting notifications does to the task itself, and the effect:
`setBits` of the specification, said of one task. -/
def touched (receiver : Usize) (bits : U32) (t : Task) : Task × kernel.Effect :=
  match t.state with
  | .Receiving _ => (setState .Runnable t, .Notification receiver bits)
  | .Faulted => (t, .Nothing)
  | _ => (notified bits t, .Nothing)

/-- The code from the place where `a1` holds the address of the task, for
a task in any state. -/
theorem one_task (t : State) (task : Task) (receiver : Usize) (bits : U32)
    (hload : Loaded t.mem entry code) (hpc : t.pc = 0x800064b0#32)
    (hrep : TaskAt t (t.get 11#5) task)
    (ha2 : t.get 12#5 = BitVec.ofNat 32 receiver.val) (ha3 : t.get 13#5 = bits.bv)
    (hct : Apart entry code.size (t.get 11#5) 80) (hco : Apart entry code.size (t.get 10#5) 12)
    (hot : Apart (t.get 10#5) 12 (t.get 11#5) 80) :
    Leads t fun u => u.pc = t.get 1#5 &&& ~~~1#32 ∧
      TaskAt u (t.get 11#5) (touched receiver bits task).1 ∧
      EffectAt u (t.get 10#5) (touched receiver bits task).2 ∧
      (∀ x, 80 ≤ (x - t.get 11#5).toNat → 12 ≤ (x - t.get 10#5).toNat → u.mem x = t.mem x) ∧
      ∀ r, kept r → u.get r = t.get r := by
  obtain ⟨htag, hhigh, hpend⟩ := hrep
  unfold touched
  cases hs : task.state
  case Receiving limit =>
    refine Leads.then (receiving t hload hpc _ htag (by rw [hs]; cases limit <;> simp [tag]) hhigh
      hct hco hot) ?_
    rintro u ⟨hpcu, w24, w28, w72, o0, o4, o8, hmem, hkept⟩
    exact Leads.here ⟨hpcu, ⟨w24, w28, w72.trans hpend⟩, ⟨o0, o4.trans ha2, o8.trans ha3⟩, hmem,
      hkept⟩
  case Faulted =>
    refine Leads.then (faulted t hload hpc (by rw [htag, hs]; rfl) hct hco hot) ?_
    rintro u ⟨hpcu, w24, w28, w72, o0, hmem, hkept⟩
    exact Leads.here ⟨hpcu, ⟨w24.trans htag, w28.trans hhigh, w72.trans hpend⟩, o0, hmem, hkept⟩
  all_goals
    refine Leads.then (other t hload hpc _ htag (by rw [hs]; simp [tag]) (by rw [hs]; simp [tag])
      (by rw [hs]; simp [tag]) hct hco hot) ?_
    rintro u ⟨hpcu, w24, w28, w72, o0, hmem, hkept⟩
    exact Leads.here ⟨hpcu, ⟨w24.trans htag, w28.trans hhigh, by rw [w72, hpend, ha3]; rfl⟩, o0,
      hmem, hkept⟩

/-! ## The table of two tasks -/

theorem TableAt.pair {s : State} {table : Word} {t0 t1 : Task} (h0 : TaskAt s table t0)
    (h1 : TaskAt s (table + 80#32) t1) : TableAt s table [t0, t1] := by
  intro i hi
  match i, hi with
  | 0, _ => simpa using h0
  | 1, _ => simpa using h1

/-- A task that lies apart from the two areas in which bytes have changed
is as it was. -/
theorem TaskAt.kept {s u : State} {a b o : Word} {n m : Nat} {t : Task} (h : TaskAt s a t)
    (hmem : ∀ x, n ≤ (x - b).toNat → m ≤ (x - o).toNat → u.mem x = s.mem x)
    (h1 : Apart a 80 b n) (h2 : Apart a 80 o m) : TaskAt u a t :=
  have at_ (d : Word) (hd : d.toNat + 4 ≤ 80) : u.word (a + d) = s.word (a + d) :=
    State.word_kept hmem (h1.inside d 4 hd (by decide)) (h2.inside d 4 hd (by decide))
  ⟨(at_ 24#32 (by decide)).trans h.tag, (at_ 28#32 (by decide)).trans h.high,
   (at_ 72#32 (by decide)).trans h.pending⟩

theorem setBits_first (t0 t1 : Task) (receiver : Usize) (bits : U32) (h : receiver.val = 0) :
    setBits [t0, t1] receiver bits t0.state =
      ([(touched receiver bits t0).1, t1], (touched receiver bits t0).2) := by
  unfold setBits touched
  cases t0.state <;> simp [h]

theorem setBits_second (t0 t1 : Task) (receiver : Usize) (bits : U32) (h : receiver.val = 1) :
    setBits [t0, t1] receiver bits t1.state =
      ([t0, (touched receiver bits t1).1], (touched receiver bits t1).2) := by
  unfold setBits touched
  cases t1.state <;> simp [h]

/-- **`set` as bytes, against its specification.** -/
theorem set_bytes (s : State) (tasks : List Task) (receiver : Usize) (bits : U32) (task : Task)
    (hload : Loaded s.mem entry code) (hpc : s.pc = entry)
    (hlen : tasks.length = 2) (ht : tasks[receiver.val]? = some task)
    (ha2 : s.get 12#5 = BitVec.ofNat 32 receiver.val) (ha3 : s.get 13#5 = bits.bv)
    (htable : TableAt s (s.get 11#5) tasks)
    (hct : Apart entry code.size (s.get 11#5) 160) (hco : Apart entry code.size (s.get 10#5) 12)
    (hot : Apart (s.get 10#5) 12 (s.get 11#5) 160) :
    Leads s fun u => u.pc = s.get 1#5 &&& ~~~1#32 ∧
      TableAt u (s.get 11#5) (setBits tasks receiver bits task.state).1 ∧
      EffectAt u (s.get 10#5) (setBits tasks receiver bits task.state).2 ∧
      (∀ x, 160 ≤ (x - s.get 11#5).toNat → 12 ≤ (x - s.get 10#5).toNat → u.mem x = s.mem x) ∧
      ∀ r, kept r → u.get r = s.get r := by
  replace hpc : s.pc = 0x8000649e#32 := hpc
  obtain ⟨t0, t1, rfl⟩ : ∃ t0 t1, tasks = [t0, t1] := by
    match tasks, hlen with
    | [t0, t1], _ => exact ⟨t0, t1, rfl⟩
  have ⟨g24, g28, g72⟩ : TaskAt s (s.get 11#5) t0 := by simpa using htable 0 (by simp)
  have r0 : TaskAt s (s.get 11#5) t0 := ⟨g24, g28, g72⟩
  have r1 : TaskAt s (s.get 11#5 + 80#32) t1 := by simpa using htable 1 (by simp)
  have ⟨k24, k28, k72⟩ := r1
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at k24 k28 k72
  have hreceiver : receiver.val = 0 ∨ receiver.val = 1 := by
    have := (List.getElem?_eq_some_iff.mp ht).1
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hout := hot.symm (by decide)
  rcases hreceiver with hz | ho
  · have h12 : s.get 12#5 = 0#32 := by rw [ha2, hz]
    replace ha2 := ha2.symm
    rw [hz] at ht
    obtain rfl : t0 = task := by simpa using ht
    rw [setBits_first _ _ _ _ hz]
    walk_to 0x800064b0#32
    refine Leads.then (one_task _ t0 receiver bits (by is_loaded) (by tidy) ⟨by tidy, by tidy, by tidy⟩
      (by tidy) (by tidy) (by tidy; exact hct.start 80 (by decide)) (by tidy)
      (by tidy; exact hot.start 80 (by decide))) ?_
    intro u
    tidy
    rintro ⟨hpcu, hta, hef, hmem, hkept⟩
    arrive
    refine ⟨hpcu, TableAt.pair hta (r1.kept hmem ⟨by bv_omega, by bv_omega⟩
      (hout.inside 80#32 80 (by decide) (by decide))), hef, fun x h1 h2 => hmem x (by omega) h2,
      fun r hr => ?_⟩
    obtain ⟨n11, n12, n14, n15, n16⟩ := kept_not_used r hr
    rw [hkept r hr]
    simp only [n11, n14, n15, reduceIte]
  · have h12 : s.get 12#5 = 1#32 := by rw [ha2, ho]
    replace ha2 := ha2.symm
    rw [ho] at ht
    obtain rfl : t1 = task := by simpa using ht
    rw [setBits_second _ _ _ _ ho]
    walk_to 0x800064b0#32
    refine Leads.then (one_task _ t1 receiver bits (by is_loaded) (by tidy) ⟨by tidy, by tidy, by tidy⟩
      (by tidy) (by tidy) (by tidy; exact hct.part 80#32 80 (by decide)) (by tidy)
      (by tidy; exact hot.part 80#32 80 (by decide))) ?_
    intro u
    tidy
    rintro ⟨hpcu, hta, hef, hmem, hkept⟩
    arrive
    refine ⟨hpcu, TableAt.pair (r0.kept hmem ⟨by bv_omega, by bv_omega⟩
      (hout.first 80 (by decide))) hta, hef, fun x h1 h2 => hmem x (by bv_omega) h2,
      fun r hr => ?_⟩
    obtain ⟨n11, n12, n14, n15, n16⟩ := kept_not_used r hr
    rw [hkept r hr]
    simp only [n11, n14, n15, reduceIte]

/-- **`set` as bytes, against the model of its source.** The model that
Aeneas made of `kernel::set` returns a table and an effect for a table of
two tasks and a task of it. If the machine is at the first of the 94
bytes, with that table at the address in `a1`, the number of the task in
`a2`, the bits in `a3` and room for the effect at the address in `a0`,
then it comes to the address in `ra` with the model's table where the
table was and the model's effect where the room was. No other memory has
changed, and no register that a function has to keep. -/
theorem set_agrees (s : State) (tasks : Slice Task) (receiver : Usize) (bits : U32)
    (hload : Loaded s.mem entry code) (hpc : s.pc = entry)
    (hlen : tasks.val.length = 2) (hreceiver : receiver.val < 2)
    (ha2 : s.get 12#5 = BitVec.ofNat 32 receiver.val) (ha3 : s.get 13#5 = bits.bv)
    (htable : TableAt s (s.get 11#5) tasks.val)
    (hct : Apart entry code.size (s.get 11#5) 160) (hco : Apart entry code.size (s.get 10#5) 12)
    (hot : Apart (s.get 10#5) 12 (s.get 11#5) 160) :
    kernel.set tasks receiver bits ⦃ effect tasks' =>
      ∃ n u, run n s = some u ∧ u.pc = s.get 1#5 &&& ~~~1#32 ∧
        TableAt u (s.get 11#5) tasks'.val ∧ EffectAt u (s.get 10#5) effect ∧
        (∀ x, 160 ≤ (x - s.get 11#5).toNat → 12 ≤ (x - s.get 10#5).toNat → u.mem x = s.mem x) ∧
        ∀ r, kept r → u.get r = s.get r ⦄ := by
  have hlt : receiver.val < tasks.val.length := by omega
  refine WP.spec_mono (DeRTOS.Proofs.set_spec tasks receiver bits hlt) fun r hr => ?_
  obtain ⟨effect, tasks'⟩ := r
  have h := hr _ (List.getElem?_eq_getElem hlt)
  have hb := set_bytes s tasks.val receiver bits _ hload hpc hlen (List.getElem?_eq_getElem hlt)
    ha2 ha3 htable hct hco hot
  rw [← h] at hb
  exact hb.run

end MC.Proof.KernelSet

#print axioms MC.Proof.KernelSet.set_agrees
