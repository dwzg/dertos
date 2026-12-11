import MC.Find.KernelTrap.Wake_expired
import MC.Find.Entered
import MC.Find.Meets
import DeRTOS.Proofs.Kernel

/-!
# From 0x80005782 to behind the loop at 0x8000578c, against `timer.wake_expired`

Written by `tools/enter.py`. The code from 0x80005782 to the loop is straight
and stores nothing; it writes `a0`, `a1`, `a3`, `a4`, `a6`. `Before` is what the loop's theorem
assumes at the loop, said of the state at 0x80005782; what that code sets
itself is not in it.
-/

open MC MC.Image.KernelTrap
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.KernelTrap.Wake_expired

/-- At 0x80005782, before the code that leads to the loop. -/
structure Before (now : U64) (tasks : Slice Task) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x80005782#32
  clear : Apart entry code.size (s.get 21#5 - 80#32) 160
  r0 : wide (s.get 25#5) (s.get 26#5) = now.val
  count : tasks.val.length = 2
  more : 0 < tasks.val.length
  table : ∀ j (h : 0 + j < tasks.val.length),
    Entry s (if j = 0 then (s.get 2#5 + 376#32) else s.get 21#5) tasks.val[0 + j]
  near : 0 = 0 → (s.get 2#5 + 376#32) + 80#32 = s.get 21#5
  here : 0 = 1 → s.get 21#5 = (s.get 2#5 + 376#32)
  done : ∀ (_ : 0 = 1) (h : 0 < tasks.val.length), Entry s (s.get 21#5 - 80#32) tasks.val[0]

/-- Behind the loop: the result of the model's function in the registers,
and of the state `s0` at 0x80005782 the memory and every register that
neither the code before the loop nor the loop writes. -/
def Behind (s0 : State) (r : Slice Task) (s : State) : Prop := s.pc = 0x800057e0#32 ∧ WroteIn [8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5] (s0.get 21#5 - 80#32) 160 s0 s ∧ Whole s r

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- The code before the loop leads to the loop's first instruction, in
the state that the loop's theorem asks for. -/
theorem reaches (now : U64) (tasks : Slice Task) (s : State) (h : Before now tasks s) :
    Leads s fun u => Head u now (tasks, 0#usize) u ∧ Wrote [10#5, 11#5, 13#5, 14#5, 16#5] s u ∧ u.get 11#5 = 1#32 ∧ u.get 13#5 = 3#32 ∧ u.get 16#5 = 2#32 ∧ u.get 21#5 = s.get 21#5 := by
  have hload := h.loaded
  have hpc := h.pc
  walk_to 0x8000578c#32
  subst_vars
  refine Leads.here ?_
  try beta_reduce
  refine ⟨⟨by is_loaded, by tidy, WroteIn.none _ _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE clear")
    | (tidy; exact h.clear)
    | (have hf := h.clear; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.clear; bv_omega)
        | exact Steps.of_eq h.clear (by tidy) (by tidy) rfl
    | (intro a b; exact (h.clear a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.clear a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.clear a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.clear a; bv_omega))
        | exact h.clear
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE r0")
    | (tidy; exact h.r0)
    | (have hf := h.r0; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.r0; bv_omega)
        | exact Steps.of_eq h.r0 (by tidy) (by tidy) rfl
    | (intro a b; exact (h.r0 a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.r0 a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.r0 a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.r0 a; bv_omega))
        | exact h.r0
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
    | (tidy; done)
    | rfl
    | decide
    | (tidy; simp; done)
    | (tidy; simp [wide]; done)
    | (refine ⟨?_, ?_⟩ <;> (first | (tidy; done) | (tidy; simp [wide]; done)))
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE count")
    | (tidy; exact h.count)
    | (have hf := h.count; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.count; bv_omega)
        | exact Steps.of_eq h.count (by tidy) (by tidy) rfl
    | (intro a b; exact (h.count a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.count a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.count a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.count a; bv_omega))
        | exact h.count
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
    | (tidy; done)
    | rfl
    | decide
    | (tidy; simp; done)
    | (tidy; simp [wide]; done)
    | (refine ⟨?_, ?_⟩ <;> (first | (tidy; done) | (tidy; simp [wide]; done)))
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
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE near")
    | (tidy; exact h.near)
    | (have hf := h.near; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.near; bv_omega)
        | exact Steps.of_eq h.near (by tidy) (by tidy) rfl
    | (intro a b; exact (h.near a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.near a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.near a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.near a; bv_omega))
        | exact h.near
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE here")
    | (tidy; exact h.here)
    | (have hf := h.here; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.here; bv_omega)
        | exact Steps.of_eq h.here (by tidy) (by tidy) rfl
    | (intro a b; exact (h.here a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.here a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.here a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.here a; bv_omega))
        | exact h.here
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE done")
    | (tidy; exact h.done)
    | (have hf := h.done; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.done; bv_omega)
        | exact Steps.of_eq h.done (by tidy) (by tidy) rfl
    | (intro a b; exact (h.done a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.done a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.done a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.done a; bv_omega))
        | exact h.done
  · (repeat (with_reducible first | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _)); exact Wrote.none _ _
  · tidy
  · tidy
  · tidy
  · tidy

/-- From 0x80005782: where the model's function returns a value, the
machine arrives behind the loop with that value. -/
theorem called (now : U64) (tasks : Slice Task) (s : State) (h : Before now tasks s) :
    Gen.Returns (timer.wake_expired tasks now) fun r => Leads s (Behind s r) := by
  unfold timer.wake_expired
  exact returns_after (reaches now tasks s h) fun u ⟨hu, hw, he11, he13, he16, he21⟩ =>
    (loop now tasks 0#usize u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨hpc, (by rw [← he21]; exact WroteIn.after hw hw2 (by decide) (by decide)), hv⟩

/-- What the code before the loop sets and the loop does not write:
behind the loop as the code before it left it, said of the state `s0`
at 0x80005782. -/
def Left (s0 s : State) : Prop := s.get 11#5 = 1#32 ∧ s.get 13#5 = 3#32 ∧ s.get 16#5 = 2#32

/-- `called`, and what the registers that the loop keeps hold. -/
theorem leaves (now : U64) (tasks : Slice Task) (s : State) (h : Before now tasks s) :
    Gen.Returns (timer.wake_expired tasks now) fun r => Leads s fun u => Behind s r u ∧ Left s u := by
  unfold timer.wake_expired
  exact returns_after (reaches now tasks s h) fun u ⟨hu, hw, he11, he13, he16, he21⟩ =>
    (loop now tasks 0#usize u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨⟨hpc, (by rw [← he21]; exact WroteIn.after hw hw2 (by decide) (by decide)), hv⟩, (hw2.get (by decide)).trans he11, (hw2.get (by decide)).trans he13, (hw2.get (by decide)).trans he16⟩

section
open DeRTOS.Spec DeRTOS.Proofs

/-- With what is proven of the source: from 0x80005782 the model's
function returns a value, the specification of the core holds of it
(`wake_expired_spec`), and the machine arrives behind the loop with it. -/
theorem computes (now : U64) (tasks : Slice Task) (s : State) (h : Before now tasks s) :
    timer.wake_expired tasks now ⦃ r =>
      (r.val = tasks.val.map (wake now.val)) ∧ Leads s (Behind s r) ⦄ :=
  meets (DeRTOS.Proofs.wake_expired_spec tasks now) (called now tasks s h)

end

#print axioms computes
#print axioms leaves

end MC.Find.KernelTrap.Wake_expired
