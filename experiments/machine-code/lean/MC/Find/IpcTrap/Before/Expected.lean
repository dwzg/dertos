import MC.Find.IpcTrap.Expected
import MC.Find.Entered
import MC.Find.Meets
import DeRTOS.Proofs.Kernel

/-!
# From 0x8000596c to behind the loop at 0x80005980, against `idle.expected`

Written by `tools/enter.py`. The code from 0x8000596c to the loop is straight
and stores nothing; it writes `s0`, `a1`, `a2`, `a3`, `a4`. `Before` is what the loop's theorem
assumes at the loop, said of the state at 0x8000596c; what that code sets
itself is not in it.
-/

open MC MC.Image.IpcTrap
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.IpcTrap.Expected

/-- At 0x8000596c, before the code that leads to the loop. -/
structure Before (interrupts : Slice Interrupt) (tasks : Slice task.Task) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x8000596c#32
  rest : Steps (s.word (s.get 2#5 + 28#32) + 4#32) (((s.get 13#5 <<< 2) + (s.get 13#5 <<< 3)) + (s.word (s.get 2#5 + 28#32) + 4#32)) 12 (interrupts.val.length - 0)
  more : 0 < interrupts.val.length
  table : ∀ j (h : 0 + j < interrupts.val.length),
    Entry s ((s.word (s.get 2#5 + 28#32) + 4#32) + BitVec.ofNat 32 (12 * j)) interrupts.val[0 + j]
  rows : tasks.val.length = 5
  row0 : ∀ h : 0 < tasks.val.length, Row s (s.get 2#5 + 856#32) tasks.val[0]
  row1 : ∀ h : 1 < tasks.val.length, Row s ((s.get 2#5 + 856#32) + 80#32) tasks.val[1]
  row2 : ∀ h : 2 < tasks.val.length, Row s ((s.get 2#5 + 856#32) + 160#32) tasks.val[2]
  row3 : ∀ h : 3 < tasks.val.length, Row s ((s.get 2#5 + 856#32) + 240#32) tasks.val[3]
  row4 : ∀ h : 4 < tasks.val.length, Row s ((s.get 2#5 + 856#32) + 320#32) tasks.val[4]

/-- Behind the loop: the result of the model's function in the registers,
and of the state `s0` at 0x8000596c the memory and every register that
neither the code before the loop nor the loop writes. -/
def Behind (s0 : State) (r : Bool) (s : State) : Prop := s.pc = 0x800059a6#32 ∧ Wrote [8#5, 9#5, 11#5, 12#5, 13#5, 14#5, 15#5] s0 s ∧ (s.get 8#5 = if r then 1#32 else 0#32)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- The code before the loop leads to the loop's first instruction, in
the state that the loop's theorem asks for. -/
theorem reaches (interrupts : Slice Interrupt) (tasks : Slice task.Task) (s : State) (h : Before interrupts tasks s) :
    Leads s fun u => Head u interrupts tasks (false, 0#usize) u ∧ Wrote [8#5, 11#5, 12#5, 13#5, 14#5] s u ∧ u.get 12#5 = (((s.get 13#5 <<< 2) + (s.get 13#5 <<< 3)) + (s.word (s.get 2#5 + 28#32) + 4#32)) ∧ u.get 13#5 = 4#32 ∧ u.get 14#5 = s.get 2#5 + 856#32 := by
  have hload := h.loaded
  have hpc := h.pc
  walk_to 0x80005980#32
  subst_vars
  refine Leads.here ?_
  try beta_reduce
  refine ⟨⟨by is_loaded, by tidy, Wrote.none _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · first
    | (tidy; done)
    | rfl
    | decide
    | (tidy; simp; done)
    | (tidy; simp [wide]; done)
    | (refine ⟨?_, ?_⟩ <;> (first | (tidy; done) | (tidy; simp [wide]; done)))
  · first
    | (tidy; done)
    | rfl
    | decide
    | (tidy; simp; done)
    | (tidy; simp [wide]; done)
    | (refine ⟨?_, ?_⟩ <;> (first | (tidy; done) | (tidy; simp [wide]; done)))
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE rest")
    | (tidy; exact h.rest)
    | (have hf := h.rest; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.rest; bv_omega)
        | exact Steps.of_eq h.rest (by tidy) (by tidy) rfl
    | (intro a b; exact (h.rest a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.rest a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.rest a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.rest a; bv_omega))
        | exact h.rest
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE more")
    | (tidy; exact h.more)
    | (have hf := h.more; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.more; bv_omega)
        | exact Steps.of_eq h.more (by tidy) (by tidy) rfl
    | (intro a b; exact (h.more a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.more a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.more a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.more a; bv_omega))
        | exact h.more
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE table")
    | (tidy; exact h.table)
    | (have hf := h.table; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.table; bv_omega)
        | exact Steps.of_eq h.table (by tidy) (by tidy) rfl
    | (intro a b; exact (h.table a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.table a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.table a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.table a; bv_omega))
        | exact h.table
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE rows")
    | (tidy; exact h.rows)
    | (have hf := h.rows; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.rows; bv_omega)
        | exact Steps.of_eq h.rows (by tidy) (by tidy) rfl
    | (intro a b; exact (h.rows a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.rows a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.rows a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.rows a; bv_omega))
        | exact h.rows
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE row0")
    | (tidy; exact h.row0)
    | (have hf := h.row0; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.row0; bv_omega)
        | exact Steps.of_eq h.row0 (by tidy) (by tidy) rfl
    | (intro a b; exact (h.row0 a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.row0 a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.row0 a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.row0 a; bv_omega))
        | exact h.row0
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE row1")
    | (tidy; exact h.row1)
    | (have hf := h.row1; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.row1; bv_omega)
        | exact Steps.of_eq h.row1 (by tidy) (by tidy) rfl
    | (intro a b; exact (h.row1 a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.row1 a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.row1 a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.row1 a; bv_omega))
        | exact h.row1
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE row2")
    | (tidy; exact h.row2)
    | (have hf := h.row2; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.row2; bv_omega)
        | exact Steps.of_eq h.row2 (by tidy) (by tidy) rfl
    | (intro a b; exact (h.row2 a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.row2 a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.row2 a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.row2 a; bv_omega))
        | exact h.row2
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE row3")
    | (tidy; exact h.row3)
    | (have hf := h.row3; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.row3; bv_omega)
        | exact Steps.of_eq h.row3 (by tidy) (by tidy) rfl
    | (intro a b; exact (h.row3 a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.row3 a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.row3 a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.row3 a; bv_omega))
        | exact h.row3
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE row4")
    | (tidy; exact h.row4)
    | (have hf := h.row4; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.row4; bv_omega)
        | exact Steps.of_eq h.row4 (by tidy) (by tidy) rfl
    | (intro a b; exact (h.row4 a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.row4 a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.row4 a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.row4 a; bv_omega))
        | exact h.row4
  · (repeat (with_reducible first | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _)); exact Wrote.none _ _
  · tidy
  · tidy
  · tidy

/-- From 0x8000596c: where the model's function returns a value, the
machine arrives behind the loop with that value. -/
theorem called (interrupts : Slice Interrupt) (tasks : Slice task.Task) (s : State) (h : Before interrupts tasks s) :
    Gen.Returns (idle.expected tasks interrupts) fun r => Leads s (Behind s r) := by
  unfold idle.expected
  exact returns_after (reaches interrupts tasks s h) fun u ⟨hu, hw, he12, he13, he14⟩ =>
    (loop interrupts tasks false 0#usize u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨hpc, Wrote.then hw hw2 (by decide) (by decide), hv⟩

/-- What the code before the loop sets and the loop does not write:
behind the loop as the code before it left it, said of the state `s0`
at 0x8000596c. -/
def Left (s0 s : State) : Prop := s.get 12#5 = (((s0.get 13#5 <<< 2) + (s0.get 13#5 <<< 3)) + (s0.word (s0.get 2#5 + 28#32) + 4#32)) ∧ s.get 13#5 = 4#32 ∧ s.get 14#5 = s0.get 2#5 + 856#32

/-- `called`, and what the registers that the loop keeps hold. -/
theorem leaves (interrupts : Slice Interrupt) (tasks : Slice task.Task) (s : State) (h : Before interrupts tasks s) :
    Gen.Returns (idle.expected tasks interrupts) fun r => Leads s fun u => Behind s r u ∧ Left s u := by
  unfold idle.expected
  exact returns_after (reaches interrupts tasks s h) fun u ⟨hu, hw, he12, he13, he14⟩ =>
    (loop interrupts tasks false 0#usize u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨⟨hpc, Wrote.then hw hw2 (by decide) (by decide), hv⟩, (hw2.get (by decide)).trans he12, (hw2.get (by decide)).trans he13, (hw2.get (by decide)).trans he14⟩

section
open DeRTOS.Spec DeRTOS.Proofs

/-- With what is proven of the source: from 0x8000596c the model's
function returns a value, the specification of the core holds of it
(`expected_spec`), and the machine arrives behind the loop with it. -/
theorem computes (interrupts : Slice Interrupt) (tasks : Slice task.Task) (s : State) (h : Before interrupts tasks s) :
    idle.expected tasks interrupts ⦃ r =>
      (r = true ↔ Expected tasks.val interrupts.val) ∧ Leads s (Behind s r) ⦄ :=
  meets (DeRTOS.Proofs.expected_spec tasks interrupts) (called interrupts tasks s h)

end

#print axioms computes
#print axioms leaves

end MC.Find.IpcTrap.Expected
