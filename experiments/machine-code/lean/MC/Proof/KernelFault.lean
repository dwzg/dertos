import MC.Image.KernelFault
import MC.Proof.KernelSet

/-!
# The bytes of `kernel::fault` in a kernel image, against the proven core

`fault` of the proven core (`crates/dertos-core/src/kernel.rs`) stops a
task: the task has faulted, every task that waits for it continues, and
what its fault means is done, which may be a notification for its
supervisor. In the source these are three functions; in the kernel of the
system `check` for RISC-V the compiler made one of them, 41 instructions,
which goes through the table of tasks and ends in a jump to `set`.

The theorem at the end, `fault_agrees`, says that these bytes do to the
table of tasks in memory what the model that Aeneas made of the source
does to its table. Where the code jumps to `set`, the proof uses the
theorem about the bytes of `set`.
-/

open MC MC.Image.KernelFault MC.Layout DeRTOS.Spec
open Aeneas Aeneas.Std dertos_core dertos_core.task dertos_core.config

namespace MC.Proof.KernelFault

/-! ## One task of the table

From the place where `a3` holds the address of the task. Three ways
through the code, each said of what it finds in the task. -/

/-- A task that has not sent a message is left as it is. -/
theorem passes (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x80006526#32)
    (tg : Word) (htag : t.word (t.get 13#5 + 24#32) = tg) (hc : ¬tg &&& 0xfffffffe#32 = 6#32)
    (h5 : t.get 5#5 = 6#32) :
    Leads t fun u => ∃ j, u = (t.set 15#5 j).jump 0x8000653c#32 := by
  walk_to 0x8000653c#32
  subst_vars
  exact Leads.here ⟨_, rfl⟩

/-- A task that has sent a message to another task is left as it is. -/
theorem differs (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x80006526#32)
    (tg : Word) (htag : t.word (t.get 13#5 + 24#32) = tg) (hc : tg &&& 0xfffffffe#32 = 6#32)
    (hp : ¬t.word (t.get 13#5 + 32#32) = t.get 12#5) (h5 : t.get 5#5 = 6#32) :
    Leads t fun u => ∃ j, u = (t.set 15#5 j).jump 0x8000653c#32 := by
  walk_to 0x8000653c#32
  subst_vars
  exact Leads.here ⟨_, rfl⟩

/-- A task that has sent a message to the task that is stopped becomes
runnable. -/
theorem releases (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x80006526#32)
    (tg : Word) (htag : t.word (t.get 13#5 + 24#32) = tg) (hc : tg &&& 0xfffffffe#32 = 6#32)
    (hp : t.word (t.get 13#5 + 32#32) = t.get 12#5) (h5 : t.get 5#5 = 6#32)
    (h17 : t.get 17#5 = 2#32) (hct : Apart entry code.size (t.get 13#5) 80) :
    Leads t fun u => ∃ j, u = (((t.put (t.get 13#5 + 24#32) 2#32).put (t.get 13#5 + 28#32) 0#32).set
      15#5 j).jump 0x8000653c#32 := by
  walk_to 0x8000653c#32
  subst_vars
  exact Leads.here ⟨_, rfl⟩

/-- The numbers 6 and 7 are those of a task that has sent a message. -/
theorem tag_sending (st : TaskState) :
    tag st &&& 0xfffffffe#32 = 6#32 ↔ ∃ p, st = .Sending p ∨ st = .Awaiting p := by
  cases st with
  | Receiving limit => cases limit <;> simp [tag]
  | _ => simp [tag]

theorem release_yes {task : Task} {tid : Nat} {p : Usize}
    (hp : task.state = .Sending p ∨ task.state = .Awaiting p) (hq : p.val = tid) :
    (release tid task).state = .Runnable := by
  unfold release waitsFor
  rcases hp with hp | hp <;> simp [hp, partnerOf, hq, setState]

theorem release_no {task : Task} {tid : Nat}
    (h : ∀ p, task.state = .Sending p ∨ task.state = .Awaiting p → p.val ≠ tid) :
    release tid task = task := by
  unfold release waitsFor
  cases hs : task.state <;> simp_all [partnerOf]

/-- The code from the place where `a3` holds the address of a task, for a
task in any state: the task is released if it waits for the task that is
stopped. -/
theorem one (t : State) (task : Task) (tid : Usize) (hload : Loaded t.mem entry code)
    (hpc : t.pc = 0x80006526#32) (hrep : TaskAt t (t.get 13#5) task)
    (h12 : (t.get 12#5).toNat = tid.val) (h5 : t.get 5#5 = 6#32) (h17 : t.get 17#5 = 2#32)
    (hct : Apart entry code.size (t.get 13#5) 80) :
    Leads t fun u => ∃ j, u = (((t.put (t.get 13#5 + 24#32) (tag (release tid.val task).state)).put
      (t.get 13#5 + 28#32) 0#32).set 15#5 j).jump 0x8000653c#32 := by
  have same : (t.put (t.get 13#5 + 24#32) (tag task.state)).put (t.get 13#5 + 28#32) 0#32 = t := by
    rw [← hrep.tag, State.put_word_self]
    have := State.put_word_self t (t.get 13#5 + 28#32)
    rwa [hrep.high] at this
  by_cases hc : tag task.state &&& 0xfffffffe#32 = 6#32
  · obtain ⟨p, hp⟩ := (tag_sending _).mp hc
    have hw := hrep.partner p hp
    by_cases hq : p.val = tid.val
    · refine Leads.then (releases t hload hpc _ hrep.tag hc (BitVec.eq_of_toNat_eq (by omega)) h5
        h17 hct) ?_
      rintro u ⟨j, rfl⟩
      exact Leads.here ⟨j, by simp only [release_yes hp hq, tag]⟩
    · refine Leads.then (differs t hload hpc _ hrep.tag hc (fun e => hq (by rw [← hw, e, h12]))
        h5) ?_
      rintro u ⟨j, rfl⟩
      have hrel : release tid.val task = task := release_no fun q hq' => by
        have := hrep.partner q hq'
        omega
      exact Leads.here ⟨j, by rw [hrel, same]⟩
  · refine Leads.then (passes t hload hpc _ hrep.tag hc h5) ?_
    rintro u ⟨j, rfl⟩
    have hrel : release tid.val task = task :=
      release_no fun q hq' => absurd ((tag_sending _).mpr ⟨q, hq'⟩) hc
    exact Leads.here ⟨j, by rw [hrel, same]⟩

/-! ## The table: the task is stopped, and who waits for it continues -/

theorem release_faulted (tid : Nat) (t : Task) :
    release tid (setState .Faulted t) = setState .Faulted t := by
  simp [release, waitsFor, partnerOf, setState]

theorem stop_first (t0 t1 : Task) : stop [t0, t1] 0 = [setState .Faulted t0, release 0 t1] := by
  simp [stop, release_faulted]

theorem stop_second (t0 t1 : Task) : stop [t0, t1] 1 = [release 1 t0, setState .Faulted t1] := by
  simp [stop, release_faulted]

theorem setState_release (tid : Nat) (t : Task) :
    setState (release tid t).state t = release tid t := by
  unfold release
  split <;> simp [setState]

/-- A task of which only the state is as after its release. -/
theorem released {s u : State} {a : Word} {task : Task} (tid : Nat) (h : TaskAt s a task)
    (h24 : u.word (a + 24#32) = tag (release tid task).state) (h28 : u.word (a + 28#32) = 0#32)
    (hw : ∀ d : Word, 32 ≤ d.toNat → d.toNat + 4 ≤ 80 → u.word (a + d) = s.word (a + d)) :
    TaskAt u a (release tid task) := by
  rw [← setState_release]
  refine h.state _ h24 h28 (fun p hp => ?_) hw
  unfold release at hp
  split at hp <;> simp_all [setState]

/-- No register that this part has to leave alone is one that it writes. -/
theorem left : ∀ r, (r = 1#5 ∨ r = 10#5 ∨ r = 11#5 ∨ kept r) →
    r ≠ 5#5 ∧ r ≠ 13#5 ∧ r ≠ 14#5 ∧ r ≠ 15#5 ∧ r ≠ 16#5 ∧ r ≠ 17#5 := by
  unfold kept
  decide

set_option maxHeartbeats 400000 in
-- Two rounds of the loop for each of the two tasks in one proof.
/-- The first part of the code, up to where it asks what the fault means:
the table is as after `stop` of the specification, and `a6` holds the
address of the task that was stopped. -/
theorem stops (s : State) (t0 t1 : Task) (tid : Usize)
    (hload : Loaded s.mem entry code) (hpc : s.pc = entry)
    (htid : tid.val < 2) (ha2 : (s.get 12#5).toNat = tid.val)
    (htable : TableAt s (s.get 11#5) [t0, t1])
    (hct : Apart entry code.size (s.get 11#5) 160) :
    Leads s fun u => u.pc = 0x80006546#32 ∧
      TableAt u (s.get 11#5) (stop [t0, t1] tid.val) ∧
      u.get 16#5 = s.get 11#5 + BitVec.ofNat 32 (80 * tid.val) ∧
      (∀ x, 160 ≤ (x - s.get 11#5).toNat → u.mem x = s.mem x) ∧
      ∀ r, (r = 1#5 ∨ r = 10#5 ∨ r = 11#5 ∨ kept r) → u.get r = s.get r := by
  replace hpc : s.pc = 0x800064fc#32 := hpc
  have r0 : TaskAt s (s.get 11#5) t0 := by simpa using htable 0 (by simp)
  have r1 : TaskAt s (s.get 11#5 + 80#32) t1 := by simpa using htable 1 (by simp)
  obtain hz | ho : tid.val = 0 ∨ tid.val = 1 := by omega
  · have h12 : s.get 12#5 = 0#32 := BitVec.eq_of_toNat_eq (by rw [ha2, hz]; rfl)
    rw [hz, stop_first]
    walk_to 0x80006526#32
    refine Leads.then (one _ (setState .Faulted t0) tid (by is_loaded) (by tidy)
      (by tidy; exact r0.state .Faulted (by tidy; rfl) (by tidy) (by simp) fun d h1 h2 => by tidy)
      (by tidy) (by tidy) (by tidy) (by tidy; exact hct.of_part (by bv_omega))) ?_
    rintro u ⟨j, rfl⟩
    tidy
    walk_to 0x80006526#32
    refine Leads.then (one _ t1 tid (by is_loaded) (by tidy)
      (by tidy; exact r1.of_words fun d hd => by tidy)
      (by tidy) (by tidy) (by tidy) (by tidy; exact hct.of_part (by bv_omega))) ?_
    rintro u ⟨j', rfl⟩
    tidy
    walk_to 0x80006546#32
    arrive
    refine ⟨TableAt.pair
      (r0.state .Faulted (by tidy; simp only [release_faulted]; rfl) (by tidy) (by simp)
        fun d h1 h2 => by tidy)
      (released 0 r1 (by tidy) (by tidy) fun d h1 h2 => by tidy), by simp, fun x hx => ?_,
      fun r hr => ?_⟩
    · simp (disch := first | bv_omega | fail) only [State.put_mem_ne]
    · obtain ⟨n5, n13, n14, n15, n16, n17⟩ := left r hr
      simp only [n5, n13, n14, n15, n16, n17, reduceIte]
  · have h12 : s.get 12#5 = 1#32 := BitVec.eq_of_toNat_eq (by rw [ha2, ho]; rfl)
    rw [ho, stop_second]
    walk_to 0x80006526#32
    refine Leads.then (one _ t0 tid (by is_loaded) (by tidy)
      (by tidy; exact r0.of_words fun d hd => by tidy)
      (by tidy) (by tidy) (by tidy) (by tidy; exact hct.of_part (by bv_omega))) ?_
    rintro u ⟨j, rfl⟩
    tidy
    walk_to 0x80006526#32
    refine Leads.then (one _ (setState .Faulted t1) tid (by is_loaded) (by tidy)
      (by tidy; exact r1.state .Faulted (by tidy; rfl) (by tidy) (by simp) fun d h1 h2 => by tidy)
      (by tidy) (by tidy) (by tidy) (by tidy; exact hct.of_part (by bv_omega))) ?_
    rintro u ⟨j', rfl⟩
    tidy
    walk_to 0x80006546#32
    arrive
    refine ⟨TableAt.pair (released 1 r0 (by tidy) (by tidy) fun d h1 h2 => by tidy)
      (r1.state .Faulted (by tidy; simp only [release_faulted]; rfl) (by tidy) (by simp)
        fun d h1 h2 => by tidy), fun x hx => ?_, fun r hr => ?_⟩
    · simp (disch := first | bv_omega | fail) only [State.put_mem_ne]
    · obtain ⟨n5, n13, n14, n15, n16, n17⟩ := left r hr
      simp only [n5, n13, n14, n15, n16, n17, reduceIte]

/-! ## What the fault means

`report` of the source, which the compiler put into `fault`: from the
place where `a6` holds the address of the task that was stopped. -/

/-- No register that a function keeps is one that this part writes. -/
theorem ends : ∀ r, kept r → r ≠ 6#5 ∧ r ≠ 11#5 ∧ r ≠ 12#5 ∧ r ≠ 13#5 := by
  unfold kept
  decide

/-- What is read through the store of the effect. -/
macro "stored" : tactic =>
  `(tactic| simp (disch := first | bv_omega | fail) only [State.set_word, State.jump_word,
      State.set_mem, State.jump_mem, State.put_word_same, State.put_word_ne, State.put_mem_ne])

/-- The end of a way that returns with an effect and no change of the
table. -/
macro "returned" : tactic =>
  `(tactic| (arrive
             have hout := Apart.symm ‹Apart _ 12 _ 160› (by decide)
             refine ⟨TableAt.kept ‹TableAt _ _ _› ‹_ = 2› (fun x hx => ?_) hout, ?_,
               fun x _ hx => ?_, fun r hr => ?_⟩
             · stored
             · stored
             · stored
             · obtain ⟨n6, n11, n12, n13⟩ := ends r hr
               simp only [n6, n11, n12, n13, reduceIte]))

theorem reports (t : State) (tasks : List Task) (policy : OnFault)
    (hload : Loaded t.mem entry code)
    (hset : Loaded t.mem Image.KernelSet.entry Image.KernelSet.code)
    (hpc : t.pc = 0x80006546#32) (hlen : tasks.length = 2)
    (htable : TableAt t (t.get 11#5) tasks) (hpolicy : PolicyAt t (t.get 16#5) policy)
    (hco : Apart entry code.size (t.get 10#5) 12)
    (hst : Apart Image.KernelSet.entry Image.KernelSet.code.size (t.get 11#5) 160)
    (hso : Apart Image.KernelSet.entry Image.KernelSet.code.size (t.get 10#5) 12)
    (hot : Apart (t.get 10#5) 12 (t.get 11#5) 160) :
    Leads t fun u => u.pc = t.get 1#5 &&& ~~~1#32 ∧
      TableAt u (t.get 11#5) (reported tasks policy).1 ∧
      EffectAt u (t.get 10#5) (reported tasks policy).2 ∧
      (∀ x, 160 ≤ (x - t.get 11#5).toNat → 12 ≤ (x - t.get 10#5).toNat → u.mem x = t.mem x) ∧
      ∀ r, kept r → u.get r = t.get r := by
  cases policy with
  | Stop =>
    simp only [PolicyAt] at hpolicy
    simp only [reported, EffectAt]
    walk
    returned
  | Halt =>
    simp only [PolicyAt] at hpolicy
    simp only [reported, EffectAt]
    walk
    returned
  | Report supervisor bits =>
    obtain ⟨h56, h60, h64⟩ := hpolicy
    by_cases hsup : supervisor.val < 2
    · have hin : ¬1#32 < t.word (t.get 16#5 + 60#32) := by bv_omega
      obtain ⟨task, htask⟩ : ∃ task, tasks[supervisor.val]? = some task :=
        ⟨tasks[supervisor.val], List.getElem?_eq_getElem (by omega)⟩
      by_cases hb : bits.bv = 0#32
      · have e : reported tasks (.Report supervisor bits) = (tasks, .Nothing) := by
          have : bits = 0#u32 := (UScalar.eq_equiv_bv_eq _ _).mpr hb
          simp [reported, htask, this]
        simp only [e, EffectAt]
        walk
        returned
      · have e : reported tasks (.Report supervisor bits) =
            setBits tasks supervisor bits task.state := by
          have : bits ≠ 0#u32 := fun h => hb (by rw [h]; rfl)
          simp [reported, htask, this]
        rw [e]
        walk_to 0x8000649e#32
        subst_vars
        refine Leads.then (KernelSet.set_bytes _ tasks supervisor bits task (by is_loaded) rfl hlen
          htask (by tidy) (by tidy)
          (by tidy; exact htable.of_mem (by simp only [State.set_mem, State.jump_mem]))
          (by tidy) (by tidy) (by tidy)) ?_
        intro u
        tidy
        rintro ⟨hpcu, hta, hef, hmem, hkept⟩
        refine Leads.here ⟨hpcu, hta, hef, hmem, fun r hr => ?_⟩
        obtain ⟨n6, n11, n12, n13⟩ := ends r hr
        rw [hkept r hr]
        simp only [n6, n12, n13, reduceIte]
    · have hout : 1#32 < t.word (t.get 16#5 + 60#32) := by bv_omega
      have e : reported tasks (.Report supervisor bits) = (tasks, .Nothing) := by
        simp [reported, List.getElem?_eq_none (show tasks.length ≤ supervisor.val by omega)]
      simp only [e, EffectAt]
      walk
      returned

/-! ## The function -/

/-- **`fault` as bytes, against its specification.** -/
theorem fault_bytes (s : State) (tasks : List Task) (tid : Usize) (task : Task)
    (hload : Loaded s.mem entry code)
    (hset : Loaded s.mem Image.KernelSet.entry Image.KernelSet.code) (hpc : s.pc = entry)
    (hlen : tasks.length = 2) (ht : tasks[tid.val]? = some task)
    (ha2 : (s.get 12#5).toNat = tid.val) (htable : TableAt s (s.get 11#5) tasks)
    (hct : Apart entry code.size (s.get 11#5) 160) (hco : Apart entry code.size (s.get 10#5) 12)
    (hst : Apart Image.KernelSet.entry Image.KernelSet.code.size (s.get 11#5) 160)
    (hso : Apart Image.KernelSet.entry Image.KernelSet.code.size (s.get 10#5) 12)
    (hot : Apart (s.get 10#5) 12 (s.get 11#5) 160) :
    Leads s fun u => u.pc = s.get 1#5 &&& ~~~1#32 ∧
      TableAt u (s.get 11#5) (faulted tasks tid.val).1 ∧
      EffectAt u (s.get 10#5) (faulted tasks tid.val).2 ∧
      (∀ x, 160 ≤ (x - s.get 11#5).toNat → 12 ≤ (x - s.get 10#5).toNat → u.mem x = s.mem x) ∧
      ∀ r, kept r → u.get r = s.get r := by
  obtain ⟨t0, t1, rfl⟩ : ∃ t0 t1, tasks = [t0, t1] := by
    match tasks, hlen with
    | [t0, t1], _ => exact ⟨t0, t1, rfl⟩
  have htid : tid.val < 2 := by simpa using (List.getElem?_eq_some_iff.mp ht).1
  have hf : faulted [t0, t1] tid.val = reported (stop [t0, t1] tid.val) task.on_fault := by
    simp only [faulted, ht]
  rw [hf]
  refine Leads.then (stops s t0 t1 tid hload hpc htid ha2 htable hct) ?_
  rintro u ⟨hpcu, htab, h16, hmem, hreg⟩
  have g1 := hreg 1#5 (Or.inl rfl)
  have g10 := hreg 10#5 (Or.inr (Or.inl rfl))
  have g11 := hreg 11#5 (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨v, hv, hpol⟩ := DeRTOS.Proofs.stop_on_fault (tid := tid.val) ht
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hv
  have hpolicy : PolicyAt u (u.get 16#5) task.on_fault := by
    have := (htab tid.val hlt).policy
    rwa [hget, hpol, ← h16] at this
  refine Leads.then (reports u (stop [t0, t1] tid.val) task.on_fault (hload.apart hmem hct)
    (hset.apart hmem hst) hpcu (by simp [stop]) (by rw [g11]; exact htab) hpolicy
    (by rw [g10]; exact hco) (by rw [g11]; exact hst) (by rw [g10]; exact hso)
    (by rw [g10, g11]; exact hot)) ?_
  rintro w ⟨hpcw, htw, hew, hmemw, hkw⟩
  rw [g1] at hpcw
  rw [g11] at htw hmemw
  rw [g10] at hew hmemw
  exact Leads.here ⟨hpcw, htw, hew, fun x h1 h2 => (hmemw x h1 h2).trans (hmem x h1),
    fun r hr => (hkw r hr).trans (hreg r (Or.inr (Or.inr (Or.inr hr))))⟩

/-- **`fault` as bytes, against the model of its source.** The model that
Aeneas made of `kernel::fault` returns a table and an effect for a table
of two tasks and a task of it. If the machine is at the first of the 120
bytes, with the bytes of `set` where they were linked, that table at the
address in `a1`, the number of the task in `a2` and room for the effect at
the address in `a0`, then it comes to the address in `ra` with the model's
table where the table was and the model's effect where the room was. No
other memory has changed, and no register that a function has to keep. -/
theorem fault_agrees (s : State) (tasks : Slice Task) (tid : Usize)
    (hload : Loaded s.mem entry code)
    (hset : Loaded s.mem Image.KernelSet.entry Image.KernelSet.code) (hpc : s.pc = entry)
    (hlen : tasks.val.length = 2) (htid : tid.val < 2)
    (ha2 : (s.get 12#5).toNat = tid.val) (htable : TableAt s (s.get 11#5) tasks.val)
    (hct : Apart entry code.size (s.get 11#5) 160) (hco : Apart entry code.size (s.get 10#5) 12)
    (hst : Apart Image.KernelSet.entry Image.KernelSet.code.size (s.get 11#5) 160)
    (hso : Apart Image.KernelSet.entry Image.KernelSet.code.size (s.get 10#5) 12)
    (hot : Apart (s.get 10#5) 12 (s.get 11#5) 160) :
    kernel.fault tasks tid ⦃ effect tasks' =>
      ∃ n u, run n s = some u ∧ u.pc = s.get 1#5 &&& ~~~1#32 ∧
        TableAt u (s.get 11#5) tasks'.val ∧ EffectAt u (s.get 10#5) effect ∧
        (∀ x, 160 ≤ (x - s.get 11#5).toNat → 12 ≤ (x - s.get 10#5).toNat → u.mem x = s.mem x) ∧
        ∀ r, kept r → u.get r = s.get r ⦄ := by
  have hlt : tid.val < tasks.val.length := by omega
  refine WP.spec_mono (DeRTOS.Proofs.fault_spec tasks tid hlt) fun r hr => ?_
  obtain ⟨effect, tasks'⟩ := r
  have hb := fault_bytes s tasks.val tid _ hload hset hpc hlen (List.getElem?_eq_getElem hlt) ha2
    htable hct hco hst hso hot
  rw [← hr] at hb
  exact hb.run

end MC.Proof.KernelFault

#print axioms MC.Proof.KernelFault.fault_agrees
