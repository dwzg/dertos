import MC.Image.KernelStarted
import MC.Proof.KernelMemset

/-!
# The bytes of `started` in a kernel image

`dertos_kernel::started` gives the registers with which a task starts
(REQ-TSK-001). In the image the compiler has put the board's `start` and
the architecture's `Context::new` into it, the first of which contains
unsafe code, and it calls `memset`, which the compiler brought. No model
by Aeneas exists for it, because it is not part of the proven core; what
it has to do is said here, after its source.
-/

open MC MC.Image.KernelStarted

namespace MC.Proof.KernelStarted

/-! ## What it has to do -/

/-- Whether the region at the address `a` belongs to task `tid` and may
be executed. A region has 20 bytes: whether a task owns it, which task,
its first address, its size, and (in byte 17) what its owner may do,
where 2 is to read and to execute. -/
def Meant (s : State) (tid a : Word) : Prop :=
  s.word a ≠ 0#32 ∧ s.word (a + 4#32) = tid ∧ s.mem (a + 17#32) = 2#8

instance (s : State) (tid a : Word) : Decidable (Meant s tid a) := by unfold Meant; infer_instance

/-- The first of the `k` regions from the address `a` on that is the
code of task `tid`. -/
def program (s : State) (tid : Word) : Word → Nat → Option Word
  | _, 0 => none
  | a, k + 1 =>
    if Meant s tid a then some a
    else program s tid (a + 20#32) k

/-- Which region holds the stack of the task in `a4`: the table of tasks
in `a1` has 48 bytes for each task and says it at byte 36. -/
def stackIndex (s : State) : Word := s.word (s.get 11#5 + (48#32 * s.get 14#5 + 36#32))

/-- The first address of that region, from the table of regions in `a2`. -/
def stackBase (s : State) : Word := s.word (s.get 12#5 + (20#32 * stackIndex s + 8#32))

/-- The size of that region. -/
def stackSize (s : State) : Word := s.word (s.get 12#5 + (20#32 * stackIndex s + 12#32))

/-- The end of the stack: its region with the size rounded down to words. -/
def stackTop (s : State) : Word := stackBase s + (stackSize s &&& ~~~3#32)

/-- The registers with which the task in `a4` starts, as the source says
it: the stack pointer and the program counter, or none. The task is one
of the two of the table, and the region of its stack one of the `count`
regions. That region begins at an address that is not zero and that four
divides, and does not go beyond the last address. The stack pointer is
its end, and sixteen divides it. The program counter is the first
address of the task's code. -/
def start (s : State) (count : Nat) : Option (Word × Word) :=
  if (s.get 14#5).toNat < 2 ∧ (stackIndex s).toNat < count ∧ stackBase s ≠ 0#32 ∧
      stackBase s &&& 3#32 = 0#32 ∧ (stackBase s).toNat + (stackSize s).toNat < 2 ^ 32 ∧
      stackTop s &&& 15#32 = 0#32 then
    (program s (s.get 14#5) (s.get 12#5) count).map fun r => (stackTop s, s.word (r + 8#32))
  else none

/-! ## The search for the region of code -/

/-- A region that is the one looked for. -/
theorem found (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x800042ba#32)
    (h15 : t.get 15#5 = 2#32) (h0 : ¬t.word (t.get 12#5) = 0#32)
    (h4 : t.word (t.get 12#5 + 4#32) = t.get 14#5) (h17 : t.mem (t.get 12#5 + 17#32) = 2#8) :
    Leads t fun u => ∃ j, u = (t.set 10#5 j).jump 0x800042e2#32 := by
  walk_to 0x800042e2#32
  arrive
  exact ⟨_, rfl⟩

/-- A region that no task owns. -/
theorem unowned (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x800042ba#32)
    (h0 : t.word (t.get 12#5) = 0#32) :
    Leads t fun u => ∃ j, u = (((t.set 10#5 j).set 12#5 (t.get 12#5 + 20#32)).set 13#5
      (t.get 13#5 + 4294967276#32)).jump 0x800042d0#32 := by
  walk_to 0x800042d0#32
  arrive
  exact ⟨_, rfl⟩

/-- A region of another task. -/
theorem others (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x800042ba#32)
    (h0 : ¬t.word (t.get 12#5) = 0#32) (h4 : ¬t.word (t.get 12#5 + 4#32) = t.get 14#5) :
    Leads t fun u => ∃ j, u = (((t.set 10#5 j).set 12#5 (t.get 12#5 + 20#32)).set 13#5
      (t.get 13#5 + 4294967276#32)).jump 0x800042d0#32 := by
  walk_to 0x800042d0#32
  arrive
  exact ⟨_, rfl⟩

/-- A region of the task that is not its code. -/
theorem data (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x800042ba#32)
    (h15 : t.get 15#5 = 2#32) (h0 : ¬t.word (t.get 12#5) = 0#32)
    (h4 : t.word (t.get 12#5 + 4#32) = t.get 14#5) (h17 : ¬t.mem (t.get 12#5 + 17#32) = 2#8) :
    Leads t fun u => ∃ j, u = (((t.set 10#5 j).set 12#5 (t.get 12#5 + 20#32)).set 13#5
      (t.get 13#5 + 4294967276#32)).jump 0x800042d0#32 := by
  have h : ¬BitVec.zeroExtend 32 (t.mem (t.get 12#5 + 17#32)) = 2#32 := fun h => h17 (by bv_omega)
  walk_to 0x800042d0#32
  arrive
  exact ⟨_, rfl⟩

/-- Once round the loop: one region looked at. -/
theorem one (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x800042ba#32)
    (h15 : t.get 15#5 = 2#32) :
    Leads t fun u => ∃ j, u =
      if Meant t (t.get 14#5) (t.get 12#5) then (t.set 10#5 j).jump 0x800042e2#32
      else (((t.set 10#5 j).set 12#5 (t.get 12#5 + 20#32)).set 13#5
        (t.get 13#5 + 4294967276#32)).jump 0x800042d0#32 := by
  by_cases h0 : t.word (t.get 12#5) = 0#32
  · refine Leads.then (unowned t hload hpc h0) ?_
    rintro u ⟨j, rfl⟩
    exact Leads.here ⟨j, by rw [passed _ _ (fun h => h.1 h0)]⟩
  by_cases h4 : t.word (t.get 12#5 + 4#32) = t.get 14#5
  swap
  · refine Leads.then (others t hload hpc h0 h4) ?_
    rintro u ⟨j, rfl⟩
    exact Leads.here ⟨j, by rw [passed _ _ (fun h => h4 h.2.1)]⟩
  by_cases h17 : t.mem (t.get 12#5 + 17#32) = 2#8
  · refine Leads.then (found t hload hpc h15 h0 h4 h17) ?_
    rintro u ⟨j, rfl⟩
    exact Leads.here ⟨j, by rw [taken _ _ ⟨h0, h4, h17⟩]⟩
  · refine Leads.then (data t hload hpc h15 h0 h4 h17) ?_
    rintro u ⟨j, rfl⟩
    exact Leads.here ⟨j, by rw [passed _ _ (fun h => h17 h.2.2)]⟩

/-- The search finds the same in a state whose memory is the same where
the regions are. -/
theorem program_kept (s t : State) (tid : Word) : ∀ (k : Nat) (a : Word), 20 * k ≤ 2 ^ 32 →
    (∀ x, (x - a).toNat < 20 * k → t.mem x = s.mem x) → program t tid a k = program s tid a k
  | 0, _, _, _ => rfl
  | k + 1, a, hk, h => by
    have hm : Meant t tid a ↔ Meant s tid a := by
      simp (disch := bv_omega) only [Meant, State.word, h]
    simp only [program, hm]
    rw [program_kept s t tid k (a + 20#32) (by omega) fun x hx => h x (by bv_omega)]

/-- The region that the search finds is one of the regions. -/
theorem program_in (s : State) (tid : Word) : ∀ (k : Nat) (a r : Word),
    program s tid a k = some r → 20 * k ≤ 2 ^ 32 → (r - a).toNat + 20 ≤ 20 * k
  | 0, _, _, h, _ => by simp [program] at h
  | k + 1, a, r, h, hk => by
    unfold program at h
    split at h
    · injection h with h
      subst h
      simp
    · have := program_in s tid k (a + 20#32) r h (by omega)
      bv_omega

/-- The loop's count, twenty for each region that is left, is not zero.
(`bv_omega` does not come back from this goal.) -/
theorem regions_left (k : Nat) (hk : 20 * (k + 1) < 2 ^ 32) :
    ¬BitVec.ofNat 32 (20 * (k + 1)) = 0#32 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at this
  simp at this

/-- The whole loop: `k + 1` regions from the address in `a2` on. It ends
at the region that is meant, or after the last. -/
theorem search (k : Nat) : ∀ t : State, Loaded t.mem entry code → t.pc = 0x800042ba#32 →
    t.get 15#5 = 2#32 → t.get 13#5 = BitVec.ofNat 32 (20 * (k + 1)) → 20 * (k + 1) < 2 ^ 32 →
    Leads t fun u => ∃ j10 j13,
      match program t (t.get 14#5) (t.get 12#5) (k + 1) with
      | some r => u = (((t.set 10#5 j10).set 12#5 r).set 13#5 j13).jump 0x800042e2#32
      | none => ∃ j12, u = (((t.set 10#5 j10).set 12#5 j12).set 13#5 j13).jump 0x800042d2#32 := by
  induction k with
  | zero =>
    intro t hload hpc h15 h13 _
    refine Leads.then (one t hload hpc h15) ?_
    rintro u ⟨j, rfl⟩
    by_cases hm : Meant t (t.get 14#5) (t.get 12#5)
    · refine Leads.here ⟨j, t.get 13#5, ?_⟩
      simp only [program, hm, reduceIte]
      rw [State.set_same (t.set 10#5 j) 12#5 _ (by simp), State.set_same (t.set 10#5 j) 13#5 _ (by simp)]
    · rw [passed _ _ hm]
      walk_to 0x800042d2#32
      arrive
      simp only [program, hm, reduceIte]
      exact ⟨_, _, _, rfl⟩
  | succ k ih =>
    intro t hload hpc h15 h13 hk
    refine Leads.then (one t hload hpc h15) ?_
    rintro u ⟨j, rfl⟩
    by_cases hm : Meant t (t.get 14#5) (t.get 12#5)
    · refine Leads.here ⟨j, t.get 13#5, ?_⟩
      simp only [program, hm, reduceIte]
      rw [State.set_same (t.set 10#5 j) 12#5 _ (by simp), State.set_same (t.set 10#5 j) 13#5 _ (by simp)]
    · rw [passed _ _ hm]
      have e : t.get 13#5 + 4294967276#32 = BitVec.ofNat 32 (20 * (k + 1)) := by rw [h13]; bv_omega
      have ne := regions_left k (by omega)
      rw [e]
      clear h13 e
      mstep
      refine Leads.then (ih _ (by is_loaded) (by tidy) (by tidy) (by tidy) (by omega)) ?_
      rintro u ⟨j10, j13, h⟩
      subst_vars
      refine Leads.here ⟨j10, j13, ?_⟩
      rw [program_kept t _ _ _ _ (by omega) fun x _ => by simp only [State.set_mem, State.jump_mem]]
        at h
      rw [show program t (t.get 14#5) (t.get 12#5) (k + 1 + 1) =
        program t (t.get 14#5) (t.get 12#5 + 20#32) (k + 1) by simp only [program, hm, reduceIte]]
      revert h
      tidy
      exact id

/-! ## The whole function -/

/-- What the function leaves at the address that `a0` held, and of the
rest of memory: nothing, or the registers of a task, which are a return
address of zero, the stack pointer, 29 registers of zero and the program
counter. Memory is as it was but for the frame of the function, 16 bytes
below the stack pointer, and for what it returns. -/
def Result (s u : State) : Option (Word × Word) → Prop
  | none => u.word (s.get 10#5) = 0#32 ∧
    ∀ x, 16 ≤ (x - (s.get 2#5 - 16#32)).toNat → 4 ≤ (x - s.get 10#5).toNat → u.mem x = s.mem x
  | some (sp, pc) => u.word (s.get 10#5) = 1#32 ∧ u.word (s.get 10#5 + 4#32) = 0#32 ∧
    u.word (s.get 10#5 + 8#32) = sp ∧
    (∀ x, (x - (s.get 10#5 + 12#32)).toNat < 116 → u.mem x = 0#8) ∧
    u.word (s.get 10#5 + 128#32) = pc ∧
    ∀ x, 16 ≤ (x - (s.get 2#5 - 16#32)).toNat → 132 ≤ (x - s.get 10#5).toNat → u.mem x = s.mem x

/-- A register that a function keeps is one of the four that this one
saves and gives back, or one that it does not write. -/
theorem kept_cases : ∀ r, kept r → r = 2#5 ∨ r = 8#5 ∨ r = 9#5 ∨ r = 18#5 ∨
    (r ≠ 1#5 ∧ r ≠ 2#5 ∧ r ≠ 8#5 ∧ r ≠ 9#5 ∧ r ≠ 10#5 ∧ r ≠ 11#5 ∧ r ≠ 12#5 ∧ r ≠ 13#5 ∧
      r ≠ 14#5 ∧ r ≠ 15#5 ∧ r ≠ 16#5 ∧ r ≠ 18#5) := by
  unfold kept
  decide

/-- A word that lies apart from the frame is read through the four
stores to the frame as it was. -/
theorem through_frame (s : State) (v0 v1 v2 v3 : Word) {y : Word}
    (h : Apart (s.get 2#5 - 16#32) 16 y 4) :
    ((((s.put (s.get 2#5 + 4294967292#32) v0).put (s.get 2#5 + 4294967288#32) v1).put
      (s.get 2#5 + 4294967284#32) v2).put (s.get 2#5 + 4294967280#32) v3).word y = s.word y := by
  have := h.after
  have := h.before
  rw [State.put_word_ne _ _ (by bv_omega), State.put_word_ne _ _ (by bv_omega),
    State.put_word_ne _ _ (by bv_omega), State.put_word_ne _ _ (by bv_omega)]

/-- Where a word of the entry of region `i` lies in the table of `count`
regions, said so that linear arithmetic can use it. -/
theorem region_off (i : Word) (count : Nat) (d : Word) (hi : i.toNat < count)
    (hfew : 20 * count < 2 ^ 32) (hd : d.toNat + 4 ≤ 20) : (20#32 * i + d).toNat + 4 ≤ 20 * count := by
  have e : (20#32 * i).toNat = 20 * i.toNat := by
    rw [BitVec.toNat_mul, show (20#32).toNat = 20 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, e]
  omega

/-- Twenty times the number of regions, as the code computes it. -/
theorem twenty (c : Nat) :
    BitVec.ofNat 32 c <<< 4 + BitVec.ofNat 32 c <<< 2 = BitVec.ofNat 32 (20 * c) := by
  bv_omega

/-- All bits of a word turned over, as the code does it. -/
theorem flipped (x : Word) : x ^^^ 4294967295#32 = ~~~x := BitVec.xor_allOnes

/-- A word of the frame, read after the stores to the frame and to what
is returned. -/
macro "framed" : tactic =>
  `(tactic| (have := Apart.after ‹Apart _ 16 (State.get _ 10#5) 132›
             have := Apart.before ‹Apart _ 16 (State.get _ 10#5) 132›
             (try (simp only [reduceIte, BitVec.reduceEq]));
             (try (simp (disch := first | bv_omega | fail) only
               [Apart.word_left ‹Apart _ 16 (State.get _ 10#5) 132›, State.fill_word_ne]));
             tidy))

/-- The end of a way that returns nothing. -/
macro "fails" : tactic =>
  `(tactic| (arrive
             refine ⟨?_, fun r hr => ?_, ?_⟩
             · framed
             · rcases kept_cases r hr with h | h | h | h | ⟨n1, n2, n8, n9, n10, n11, n12, n13,
                 n14, n15, n16, n18⟩
               · subst h; framed
               · subst h; framed
               · subst h; framed
               · subst h; framed
               · simp only [n1, n2, n8, n9, n10, n11, n12, n13, n14, n15, n16, n18, reduceIte]
             · rw [‹start _ _ = none›]
               refine ⟨?_, fun x hf ho => ?_⟩
               · tidy
               · simp (disch := first | bv_omega | fail) only [State.set_mem, State.jump_mem,
                   State.put_mem_ne]))

set_option maxHeartbeats 4000000 in
-- Eight ways through the code in one proof.
/-- **`started` as bytes.** If the machine is at the first of the 166
bytes, with room for the result at the address in `a0`, the table of
tasks in `a1`, the table of `count` regions in `a2`, their number in `a3`
and the task in `a4`, then it comes to the return address with what
`start` says at the address that `a0` held: nothing, or the registers
with which the task starts. Every register that a function keeps is as
it was, and so is memory but for the result and 16 bytes below the stack
pointer.

On the way the machine goes through the bytes of `memset` and comes
back; that part of the proof is the theorem about those bytes.

Assumed: the code of both functions lies apart from the frame and from
the result, and the frame from the result and from both tables. -/
theorem started_bytes (s : State) (count : Nat) (hload : Loaded s.mem entry code)
    (hmemset : Loaded s.mem Image.KernelMemset.entry Image.KernelMemset.code)
    (hpc : s.pc = entry) (hcount : s.get 13#5 = BitVec.ofNat 32 count) (hfew : 20 * count < 2 ^ 32)
    (hcf : Apart entry code.size (s.get 2#5 - 16#32) 16)
    (hco : Apart entry code.size (s.get 10#5) 132)
    (hmf : Apart Image.KernelMemset.entry Image.KernelMemset.code.size (s.get 2#5 - 16#32) 16)
    (hmo : Apart Image.KernelMemset.entry Image.KernelMemset.code.size (s.get 10#5) 132)
    (hfo : Apart (s.get 2#5 - 16#32) 16 (s.get 10#5) 132)
    (hft : Apart (s.get 2#5 - 16#32) 16 (s.get 11#5) 96)
    (hfr : Apart (s.get 2#5 - 16#32) 16 (s.get 12#5) (20 * count))
    (hfit : (s.get 10#5).toNat + 132 ≤ 2 ^ 32) :
    Leads s fun u => u.pc = s.get 1#5 &&& ~~~1#32 ∧ (∀ r, kept r → u.get r = s.get r) ∧
      Result s u (start s count) := by
  replace hpc : s.pc = 0x8000426a#32 := hpc
  walk_to 0x800042d4#32
  -- The task is one of the two of the table.
  by_cases h1 : 1#32 < s.get 14#5
  · rw [taken _ _ h1]
    have hnone : start s count = none := passed _ _ fun h => absurd h.1 (by bv_omega)
    walk
    fails
  rw [passed _ _ h1]
  have hoff : (48#32 * s.get 14#5 + 36#32).toNat + 4 ≤ 96 := by
    obtain h | h : s.get 14#5 = 0#32 ∨ s.get 14#5 = 1#32 := by bv_omega
    all_goals rw [h]; decide
  walk_to 0x800042d4#32
  subst_vars
  -- The region of its stack is one of the table.
  rw [show s.get 14#5 <<< 4 + s.get 14#5 <<< 5 + s.get 11#5 + 36#32 =
    s.get 11#5 + (48#32 * s.get 14#5 + 36#32) by bv_omega,
    through_frame s _ _ _ _ (hft.of_off hoff),
    show s.word (s.get 11#5 + (48#32 * s.get 14#5 + 36#32)) = stackIndex s from rfl]
  by_cases h2 : (stackIndex s).toNat < count
  swap
  · rw [passed _ _ (by bv_omega)]
    have hnone : start s count = none := passed _ _ fun h => absurd h.2.1 h2
    walk
    fails
  rw [taken _ _ (by bv_omega)]
  walk_to 0x800042d4#32
  subst_vars
  -- That region does not go beyond the last address.
  have hr8 := region_off (stackIndex s) count 8#32 h2 hfew (by decide)
  have hr12 := region_off (stackIndex s) count 12#32 h2 hfew (by decide)
  rw [show s.get 12#5 + (stackIndex s <<< 4 + stackIndex s <<< 2) + 8#32 =
      s.get 12#5 + (20#32 * stackIndex s + 8#32) by bv_omega,
    show s.get 12#5 + (stackIndex s <<< 4 + stackIndex s <<< 2) + 12#32 =
      s.get 12#5 + (20#32 * stackIndex s + 12#32) by bv_omega,
    through_frame s _ _ _ _ (hfr.of_off hr8), through_frame s _ _ _ _ (hfr.of_off hr12),
    show s.word (s.get 12#5 + (20#32 * stackIndex s + 8#32)) = stackBase s from rfl,
    show s.word (s.get 12#5 + (20#32 * stackIndex s + 12#32)) = stackSize s from rfl, flipped]
  clear hr8 hr12 hoff
  by_cases h3 : (stackBase s).toNat + (stackSize s).toNat < 2 ^ 32
  swap
  · rw [taken _ _ (by bv_omega)]
    have hnone : start s count = none := passed _ _ fun h => absurd h.2.2.2.2.1 h3
    walk
    fails
  rw [passed _ _ (by bv_omega)]
  walk_to 0x800042d4#32
  subst_vars
  -- It does not begin at the address zero.
  by_cases h4 : stackBase s = 0#32
  · rw [taken _ _ h4]
    have hnone : start s count = none := passed _ _ fun h => h.2.2.1 h4
    walk
    fails
  rw [passed _ _ h4]
  walk_to 0x800042d4#32
  subst_vars
  -- Four divides that address.
  by_cases h5 : stackBase s &&& 3#32 = 0#32
  swap
  · rw [passed _ _ h5]
    have hnone : start s count = none := passed _ _ fun h => h5 h.2.2.2.1
    walk
    fails
  rw [taken _ _ h5]
  -- The task has a region of code.
  walk_to 0x800042ba#32
  subst_vars
  refine Leads.then (search (count - 1) _ (by is_loaded) (by tidy) (by tidy)
    (by tidy; rw [twenty]; congr 2; omega) (by omega)) ?_
  rintro u ⟨j10, j13, h⟩
  revert h
  tidy
  intro h
  rw [show count - 1 + 1 = count by omega, program_kept s _ _ _ _ (Nat.le_of_lt hfew)] at h
  swap
  · intro x hx
    have := hfr.after
    have := hfr.before
    simp (disch := first | bv_omega | fail) only [State.set_mem, State.jump_mem, State.put_mem_ne]
  cases hp : program s (s.get 14#5) (s.get 12#5) count with
  | none =>
    rw [hp] at h
    obtain ⟨j12, rfl⟩ := h
    have hnone : start s count = none := by unfold start; rw [hp]; split <;> rfl
    walk
    fails
  | some r =>
    rw [hp] at h
    subst h
    -- Sixteen divides the end of the stack.
    walk_to 0x800042d4#32
    subst_vars
    rw [show stackBase s + (stackSize s &&& 4294967292#32) = stackTop s from rfl]
    have ht : stackTop s &&& 3#32 = 0#32 := by
      have hb := KernelMemset.left (stackBase s)
      rw [h5] at hb
      apply BitVec.eq_of_toNat_eq
      rw [KernelMemset.left, show stackTop s = stackBase s + stackSize s >>> 2 <<< 2 by
        rw [← KernelMemset.round]; rfl]
      bv_omega
    have hm : stackTop s &&& 15#32 = stackTop s &&& 12#32 := by
      rw [show (15#32 : Word) = 12#32 ||| 3#32 from rfl, BitVec.and_or_distrib_left, ht,
        BitVec.or_zero]
    by_cases h6 : stackTop s &&& 15#32 = 0#32
    swap
    · rw [passed _ _ (hm ▸ h6)]
      have hnone : start s count = none := passed _ _ fun h => h6 h.2.2.2.2.2
      walk
      fails
    rw [taken _ _ (hm ▸ h6)]
    have hsome : start s count = some (stackTop s, s.word (r + 8#32)) := by
      unfold start
      rw [taken _ _ ⟨by bv_omega, h2, h4, h5, h3, h6⟩, hp]
      rfl
    have hin := program_in s _ _ _ _ hp (Nat.le_of_lt hfew)
    -- The registers are set to zero by `memset`, which returns.
    walk_to 0x80006c60#32
    subst_vars
    rw [through_frame s _ _ _ _ (hfr.of_part (by bv_omega))]
    refine Leads.then (KernelMemset.memset_bytes _ 116 (by is_loaded)
      (by simp only [State.jump_pc]; rfl) (by tidy) (by tidy; bv_omega)
      (by tidy; exact hmo.of_off (by decide))) ?_
    rintro u ⟨k12, k13, k14, k15, k16, rfl⟩
    tidy
    walk
    arrive
    simp only [show BitVec.extractLsb 7 0 0#32 = 0#8 from rfl]
    refine ⟨?_, fun r hr => ?_, ?_⟩
    · framed
    · rcases kept_cases r hr with h | h | h | h | ⟨n1, n2, n8, n9, n10, n11, n12, n13, n14, n15,
        n16, n18⟩
      · subst h; framed
      · subst h; framed
      · subst h; framed
      · subst h; framed
      · simp only [n1, n2, n8, n9, n10, n11, n12, n13, n14, n15, n16, n18, reduceIte,
          State.fill_get, State.put_get]
    · refine ⟨?_, ?_, ?_, fun x hx => ?_, ?_, fun x hf ho => ?_⟩
      · tidy
      · simp (disch := first | bv_omega | fail) only [State.set_word, State.jump_word,
          State.put_word_same, State.put_word_ne]
      · simp (disch := first | bv_omega | fail) only [State.set_word, State.jump_word,
          State.put_word_same, State.put_word_ne]
      · simp (disch := first | bv_omega | fail) only [State.set_mem, State.jump_mem,
          State.put_mem_ne, State.fill_mem, hx, reduceIte]
      · simp (disch := first | bv_omega | fail) only [State.set_word, State.jump_word,
          State.put_word_same, State.put_word_ne]
      · have hout : ¬(x - (s.get 10#5 + 12#32)).toNat < 116 := by bv_omega
        simp (disch := first | bv_omega | fail) only [State.set_mem, State.jump_mem,
          State.put_mem_ne, State.fill_mem, hout, reduceIte]

end MC.Proof.KernelStarted

#print axioms MC.Proof.KernelStarted.started_bytes
