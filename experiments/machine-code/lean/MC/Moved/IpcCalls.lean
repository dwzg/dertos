import MC.Image.IpcNew
import MC.Image.IpcRead
import MC.Moved.IpcGet
import MC.Moved.IpcCheck

/-! Moved by `tools/moved.py` from `MC/Proof/KernelCalls.lean` to the bytes of `IpcCalls`. -/

/-!
# Functions, in the form that a walk passes by

A walk through code goes on behind a loop by a theorem that gives the
state after the loop as the state before it, with some registers written
and some bytes rewritten (`KernelTrapLoops.lean`). Here two functions have
a theorem of that form, so that a walk goes on behind a call of them the
same way. For `memcpy` and `Twice::get` it follows from the theorem that
says what the function does, and says less: where the function writes,
and not what. `Kept::new`, which has no loop and calls nothing, has no
other theorem: this one is a walk on every way to its return. So has
`Kernel::read`, which returns or gives up.

Addresses are written as a register and a constant added, also where the
constant is below zero, as a walk has them once a state is in order.
-/

set_option linter.unusedVariables false

open MC

namespace MC.Proof.IpcCalls

/-- **`memcpy`.** From its first instruction the machine comes to the
return address, in the state in which it began but for nine registers
that a caller does not rely on and for the `n` bytes at the address in
`a0`. Assumed is what `memcpy_bytes` assumes. -/
theorem memcpy_passed (s : State) (n : Nat)
    (hload : Loaded s.mem Image.IpcMemcpy.entry Image.IpcMemcpy.code)
    (hpc : s.pc = Image.IpcMemcpy.entry)
    (hn : s.get 12#5 = BitVec.ofNat 32 n) (hfit : (s.get 10#5).toNat + n < 2 ^ 32)
    (hct : Apart Image.IpcMemcpy.entry Image.IpcMemcpy.code.size (s.get 10#5) n)
    (hap : Apart (s.get 10#5) n (s.get 11#5) n)
    (hal : n < 16 ∨ (s.get 10#5).toNat % 4 = (s.get 11#5).toNat % 4) :
    Leads s fun u => ∃ f0 j5 j6 j11 j12 j13 j14 j15 j16 j17, u =
      ((((((((((s.patch (s.get 10#5) n f0).set 5#5 j5).set 6#5 j6).set 11#5 j11).set
        12#5 j12).set 13#5 j13).set 14#5 j14).set 15#5 j15).set 16#5 j16).set 17#5 j17).jump
        (s.get 1#5 &&& ~~~1#32) := by
  obtain ⟨k, u, hrun, j5, j6, j11, j12, j13, j14, j15, j16, j17, rfl⟩ :=
    IpcMemcpy.memcpy_bytes s n hload hpc hn hfit hct hap hal
  exact ⟨k, _, hrun, _, j5, j6, j11, j12, j13, j14, j15, j16, j17, rfl⟩

/-- A register that is none of those a function may write is one that it
keeps, or `x0`. -/
theorem kept_or_zero : ∀ q : Reg,
    q ∉ ([1#5, 5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 28#5, 29#5, 30#5,
      31#5] : List Reg) → q = 0#5 ∨ kept q := by
  unfold kept
  decide

/-- **`Twice::get`.** From its first instruction the machine comes to the
return address, in the state in which it began but for the registers that
a function need not keep, for its frame of 272 bytes below the stack
pointer, and for the 132 bytes at the address in `a0`. Assumed is what
`get_bytes` assumes. -/
theorem get_passed (s : State) (hload : Loaded s.mem Image.IpcGet.entry Image.IpcGet.code)
    (hcopy : Loaded s.mem Image.IpcMemcpy.entry Image.IpcMemcpy.code)
    (hcmp : Loaded s.mem Image.IpcMemcmp.entry Image.IpcMemcmp.code)
    (hpc : s.pc = Image.IpcGet.entry)
    (hcf : Apart Image.IpcGet.entry Image.IpcGet.code.size (s.get 2#5 + 4294967024#32) 272)
    (hco : Apart Image.IpcGet.entry Image.IpcGet.code.size (s.get 10#5) 132)
    (hpf : Apart Image.IpcMemcpy.entry Image.IpcMemcpy.code.size (s.get 2#5 + 4294967024#32) 272)
    (hpo : Apart Image.IpcMemcpy.entry Image.IpcMemcpy.code.size (s.get 10#5) 132)
    (hmf : Apart Image.IpcMemcmp.entry Image.IpcMemcmp.code.size (s.get 2#5 + 4294967024#32) 272)
    (hfs : Apart (s.get 2#5 + 4294967024#32) 272 (s.get 11#5) 256)
    (hfo : Apart (s.get 2#5 + 4294967024#32) 272 (s.get 10#5) 132)
    (hos : Apart (s.get 10#5) 132 (s.get 11#5) 256)
    (hsp : 272 ≤ (s.get 2#5).toNat) (hfit : (s.get 10#5).toNat + 132 < 2 ^ 32)
    (hal : (s.get 10#5).toNat % 4 = (s.get 11#5).toNat % 4) :
    Leads s fun u => ∃ f0 f1 j1 j5 j6 j7 j10 j11 j12 j13 j14 j15 j16 j17 j28 j29 j30 j31, u =
      ((((((((((((((((((s.patch (s.get 2#5 + 4294967024#32) 272 f0).patch (s.get 10#5) 132 f1).set
        1#5 j1).set 5#5 j5).set 6#5 j6).set 7#5 j7).set 10#5 j10).set 11#5 j11).set 12#5 j12).set
        13#5 j13).set 14#5 j14).set 15#5 j15).set 16#5 j16).set 17#5 j17).set 28#5 j28).set
        29#5 j29).set 30#5 j30).set 31#5 j31).jump (s.get 1#5 &&& ~~~1#32) := by
  have below : s.get 2#5 + 4294967024#32 = s.get 2#5 - 272#32 := by bv_omega
  rw [below] at hcf hpf hmf hfs hfo ⊢
  obtain ⟨k, u, hrun, hu, hzero⟩ :=
    (IpcGet.get_bytes s hload hcopy hcmp hpc hcf hco hpf hpo hmf hfs hfo hos hsp hfit hal).zero
  have frame := State.frame_in (s := u) (t := s)
    [1#5, 5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 28#5, 29#5, 30#5, 31#5]
    [(s.get 2#5 - 272#32, 272), (s.get 10#5, 132)] (by decide)
    (fun q hq => by
      rcases kept_or_zero q hq with rfl | hk
      · exact hzero
      · have h := hu.kept q hk
        have hne : q ≠ 0#5 := fun e => by subst e; revert hk; unfold kept; decide
        simpa [State.get, hne] using h)
    (fun x hx => hu.rest x (hx (s.get 2#5 - 272#32, 272) (by simp)) (hx (s.get 10#5, 132) (by simp)))
  rw [hu.pc] at frame
  exact ⟨k, u, hrun, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, frame⟩

/-- What `images_intact` assumes, with its frame of 32 bytes at `p` and the
table of `count` regions at `base`: the frame is none of its code, of the
table at `base`, and of the code of a region that holds code. -/
structure Regions (s : State) (p base : Word) (count : Nat) : Prop where
  bound : 20 * count < 2 ^ 32
  code : Clear p Image.IpcCheck.entry Image.IpcCheck.code.size
  table : Clear p base (20 * count)
  images : ∀ i, i < count → s.mem (IpcCheck.record base i + 17#32) = 2#8 →
    Clear p (s.word (IpcCheck.record base i + 8#32)) (s.word (IpcCheck.record base i + 12#32)).toNat

/-- **`images_intact`.** From its first instruction the machine comes to
the return address, in the state in which it began but for the registers
that a function need not keep and for its frame of 32 bytes below the
stack pointer. Assumed is what the theorem of that function assumes, of
the table in `a0` and the count of regions in `a1`. -/
theorem images_passed (s : State)
    (hload : Loaded s.mem Image.IpcCheck.entry Image.IpcCheck.code) (hpc : s.pc = Image.IpcCheck.entry)
    (h : Regions s (s.get 2#5 - 32#32) (s.get 10#5) (s.get 11#5).toNat) :
    Leads s fun u => ∃ f0 j1 j5 j6 j7 j10 j11 j12 j13 j14 j15 j16 j17 j28 j29 j30 j31, u =
      (((((((((((((((((s.patch (s.get 2#5 + 4294967264#32) 32 f0).set
        1#5 j1).set 5#5 j5).set 6#5 j6).set 7#5 j7).set 10#5 j10).set 11#5 j11).set 12#5 j12).set
        13#5 j13).set 14#5 j14).set 15#5 j15).set 16#5 j16).set 17#5 j17).set 28#5 j28).set
        29#5 j29).set 30#5 j30).set 31#5 j31).jump (s.get 1#5 &&& ~~~1#32) := by
  obtain ⟨k, u, hrun, hpc', _, hmem, hkept⟩ :=
    IpcCheck.images_intact s (s.get 11#5).toNat hload hpc (by simp) h.bound h.code h.table h.images
  have hzero := run_reg_zero k s u hrun
  have frame := State.frame_in (s := u) (t := s)
    [1#5, 5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 28#5, 29#5, 30#5, 31#5]
    [(s.get 2#5 + 4294967264#32, 32)] (by decide)
    (fun q hq => by
      rcases kept_or_zero q hq with rfl | hk
      · exact hzero
      · have h := hkept q hk
        have hne : q ≠ 0#5 := fun e => by subst e; revert hk; unfold kept; decide
        simpa [State.get, hne] using h)
    (fun x hx => hmem x (by rw [IpcCheck.frame_base]; exact hx (s.get 2#5 + 4294967264#32, 32) (by simp)))
  rw [hpc'] at frame
  exact ⟨k, u, hrun, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, frame⟩

/-- What `images_intact` assumes holds of a state whose bytes of the table
are those of the first. -/
theorem Regions.kept {s t : State} {p table : Word} {count : Nat}
    (hsame : ∀ x, (x - table).toNat < 20 * count → t.mem x = s.mem x)
    (h : Regions s p table count) : Regions t p table count := by
  refine ⟨h.bound, h.code, h.table, fun i hi => ?_⟩
  have hbound := h.bound
  have hr : (BitVec.ofNat 32 (20 * i)).toNat = 20 * i := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have at_ : ∀ y, (y - IpcCheck.record table i).toNat < 20 → t.mem y = s.mem y := fun y hy =>
    hsame _ (by unfold IpcCheck.record at hy; bv_omega)
  have w : ∀ y, (y - IpcCheck.record table i).toNat + 4 ≤ 20 → t.word y = s.word y := fun y hy => by
    simp only [State.word]
    rw [at_ y (by omega), at_ (y + 1) (by bv_omega), at_ (y + 2) (by bv_omega), at_ (y + 3) (by bv_omega)]
  rw [at_ _ (by bv_omega), w _ (by bv_omega), w (IpcCheck.record table i + 12#32) (by bv_omega)]
  exact h.images i hi

section New

open MC.Image.IpcNew

-- A walk on nine ways.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
/-- **`Kept::new`.** From its first instruction the machine comes to the
return address, in the state in which it began but for four registers
that a caller does not rely on and for 33 bytes at the address in `a0`.
Assumed is that the code is none of those bytes. -/
theorem new_passed (s : State) (hload : Loaded s.mem entry code) (hpc : s.pc = entry)
    (hco : Apart entry code.size (s.get 10#5) 33) :
    Leads s fun u => ∃ f0 j5 j6 j11 j17, u =
      (((((s.patch (s.get 10#5) 33 f0).set 5#5 j5).set 6#5 j6).set 11#5 j11).set 17#5 j17).jump
        (s.get 1#5 &&& ~~~1#32) := by
  replace hpc : s.pc = 0x8000664e#32 := hpc
  walk_out
  all_goals (arrive; exact ⟨_, _, _, _, _, by
    only_wrote ([5#5, 6#5, 11#5, 17#5] : List Reg) in [(s.get 10#5, 33)]⟩)

end New

section Read

open MC.Image.IpcRead

/-- **`Kernel::read`**, which is given a value of two words and its
mirror. From its first instruction the machine comes to the return
address, in the state in which it began but for `a2` and `a3`; or to
0x8000431e, from where the function calls the board's `halt`: there the
two are not each other's mirror, and the kernel gives up. -/
theorem read_passed (s : State) (hload : Loaded s.mem entry code) (hpc : s.pc = entry) :
    Leads s fun u => ∃ j12 j13 p, u = ((s.set 12#5 j12).set 13#5 j13).jump p ∧
      (p = s.get 1#5 &&& ~~~1#32 ∨ p = 0x8000431e#32) := by
  replace hpc : s.pc = 0x80004310#32 := hpc
  walk_all 0x8000431e#32
  all_goals (arrive; exact ⟨_, _, _, by only_wrote ([12#5, 13#5] : List Reg),
    by first | exact Or.inl rfl | exact Or.inr rfl⟩)

end Read

#print axioms memcpy_passed
#print axioms get_passed
#print axioms images_passed
#print axioms Regions.kept
#print axioms new_passed
#print axioms read_passed

end MC.Proof.IpcCalls
