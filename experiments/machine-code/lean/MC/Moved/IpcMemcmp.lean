import MC.Image.IpcMemcmp

/-! Moved by `tools/moved.py` from `MC/Proof/KernelMemcmp.lean` to the bytes of `IpcMemcmp`. -/

/-!
# The bytes of `memcmp` in a kernel image

`memcmp` comes with the compiler (`compiler_builtins`), as `memset` does.
Its 12 instructions are one loop that reads two areas a byte at a time
and stores nothing. The theorem at the end says what `a0` holds at the
return: zero if the areas are equal, and else the first byte that differs
minus its counterpart.
-/

open MC MC.Image.IpcMemcmp

namespace MC.Proof.IpcMemcmp

/-- What comparing `n` bytes at `a` with `n` bytes at `b` gives: zero, or
the first byte of the one area that differs, minus that of the other. -/
def differ (m : Word → BitVec 8) : Word → Word → Nat → Word
  | _, _, 0 => 0#32
  | a, b, n + 1 =>
    if m a = m b then differ m (a + 1#32) (b + 1#32) n
    else (m a).zeroExtend 32 - (m b).zeroExtend 32

/-- The result is zero exactly if the areas are equal. -/
theorem differ_zero (m : Word → BitVec 8) : ∀ (n : Nat) (a b : Word),
    differ m a b n = 0#32 ↔ ∀ i, i < n → m (a + BitVec.ofNat 32 i) = m (b + BitVec.ofNat 32 i)
  | 0, _, _ => by simp [differ]
  | n + 1, a, b => by
    unfold differ
    split
    · rename_i h
      rw [differ_zero m n]
      constructor
      · intro hall i hi
        cases i with
        | zero => simpa using h
        | succ i =>
          have := hall i (by omega)
          rwa [show a + BitVec.ofNat 32 (i + 1) = a + 1#32 + BitVec.ofNat 32 i by bv_omega,
            show b + BitVec.ofNat 32 (i + 1) = b + 1#32 + BitVec.ofNat 32 i by bv_omega]
      · intro hall i hi
        have := hall (i + 1) (by omega)
        rwa [show a + BitVec.ofNat 32 (i + 1) = a + 1#32 + BitVec.ofNat 32 i by bv_omega,
          show b + BitVec.ofNat 32 (i + 1) = b + 1#32 + BitVec.ofNat 32 i by bv_omega] at this
    · rename_i h
      constructor
      · intro hz
        exact absurd (by bv_omega) h
      · intro hall
        exact absurd (by simpa using hall 0 (by omega)) h

/-- Two registers that were not written, said as written with what they
held. -/
theorem unwritten (x : State) (d : Word) :
    x.set 10#5 d = ((x.set 10#5 d).set 11#5 (x.get 11#5)).set 12#5 (x.get 12#5) := by
  rw [State.set_same (x.set 10#5 d) 11#5 (x.get 11#5) (by tidy),
    State.set_same (x.set 10#5 d) 12#5 (x.get 12#5) (by tidy)]

/-- The loop: `k + 1` bytes are left to compare. -/
theorem loop (k : Nat) : ∀ t : State, Loaded t.mem entry code → t.pc = 0x800067b4#32 →
    t.get 12#5 = BitVec.ofNat 32 (k + 1) → k + 1 < 2 ^ 32 →
    Leads t fun u => ∃ j11 j12 j13 j14, u =
      (((((t.set 10#5 (differ t.mem (t.get 10#5) (t.get 11#5) (k + 1))).set 11#5 j11).set
        12#5 j12).set 13#5 j13).set 14#5 j14).jump (t.get 1#5 &&& ~~~1#32) := by
  induction k with
  | zero =>
    intro t hload hpc h12 _
    walk
    subst_vars
    by_cases hm : t.mem (t.get 10#5) = t.mem (t.get 11#5)
    · rw [taken _ _ (by rw [hm])]
      walk
      arrive
      rw [show differ t.mem (t.get 10#5) (t.get 11#5) (0 + 1) = 0#32 by
        simp only [differ, hm, reduceIte]]
      exact ⟨_, _, _, _, rfl⟩
    · rw [passed _ _ (fun h => hm (by bv_omega))]
      walk
      arrive
      rw [show differ t.mem (t.get 10#5) (t.get 11#5) (0 + 1) = BitVec.zeroExtend 32
        (t.mem (t.get 10#5)) - BitVec.zeroExtend 32 (t.mem (t.get 11#5)) by
        simp only [differ, hm, reduceIte]]
      exact ⟨t.get 11#5, t.get 12#5, _, _, by rw [← unwritten]⟩
  | succ k ih =>
    intro t hload hpc h12 hk
    walk
    subst_vars
    by_cases hm : t.mem (t.get 10#5) = t.mem (t.get 11#5)
    · rw [taken _ _ (by rw [hm])]
      walk_to 0x800067b4#32
      subst_vars
      refine Leads.then (ih _ (by is_loaded) (by tidy) (by tidy; bv_omega) (by omega)) ?_
      rintro u ⟨j11, j12, j13, j14, rfl⟩
      arrive
      tidy
      rw [show differ t.mem (t.get 10#5) (t.get 11#5) (k + 1 + 1) =
        differ t.mem (t.get 10#5 + 1#32) (t.get 11#5 + 1#32) (k + 1) by
        rw [differ]; simp only [hm, reduceIte]]
      exact ⟨_, _, _, _, rfl⟩
    · rw [passed _ _ (fun h => hm (by bv_omega))]
      walk
      arrive
      rw [show differ t.mem (t.get 10#5) (t.get 11#5) (k + 1 + 1) = BitVec.zeroExtend 32
        (t.mem (t.get 10#5)) - BitVec.zeroExtend 32 (t.mem (t.get 11#5)) by
        simp only [differ, hm, reduceIte]]
      exact ⟨t.get 11#5, t.get 12#5, _, _, by rw [← unwritten]⟩

/-- **`memcmp` as bytes.** From the first of the 32 bytes the machine comes
to the return address, with `a0` holding what comparing the `n` bytes at
the addresses in `a0` and `a1` gives (`differ`: zero exactly if they are
equal, `differ_zero`). Four registers that a caller does not rely on hold
some value; nothing else has changed, and memory not at all. -/
theorem memcmp_bytes (s : State) (n : Nat) (hload : Loaded s.mem entry code) (hpc : s.pc = entry)
    (hn : s.get 12#5 = BitVec.ofNat 32 n) (hfit : n < 2 ^ 32) :
    Leads s fun u => ∃ j11 j12 j13 j14, u =
      (((((s.set 10#5 (differ s.mem (s.get 10#5) (s.get 11#5) n)).set 11#5 j11).set
        12#5 j12).set 13#5 j13).set 14#5 j14).jump (s.get 1#5 &&& ~~~1#32) := by
  replace hpc : s.pc = 0x800067b2#32 := hpc
  cases n with
  | zero =>
    walk
    arrive
    exact ⟨s.get 11#5, s.get 12#5, s.get 13#5, s.get 14#5, by
      rw [← unwritten, State.set_same (s.set 10#5 _) 13#5 (s.get 13#5) (by tidy),
        State.set_same (s.set 10#5 _) 14#5 (s.get 14#5) (by tidy)]
      rfl⟩
  | succ m =>
    walk_to 0x800067b4#32
    refine Leads.then (loop m _ (by is_loaded) (by tidy) (by tidy) hfit) ?_
    rintro u ⟨j11, j12, j13, j14, rfl⟩
    arrive
    tidy
    exact ⟨_, _, _, _, rfl⟩

end MC.Proof.IpcMemcmp

#print axioms MC.Proof.IpcMemcmp.memcmp_bytes
