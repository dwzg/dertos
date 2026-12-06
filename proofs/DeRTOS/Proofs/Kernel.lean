import DeRTOS.Spec.Kernel
import DeRTOS.Proofs.Sched
import DeRTOS.Proofs.Timer

/-!
# Kernel proofs

`step` is a straight-line composition of functions that are already proven,
so its proof is a composition of their theorems.
-/

open Aeneas Aeneas.Std Result ControlFlow
open dertos_core dertos_core.task

namespace DeRTOS.Proofs

open DeRTOS.Spec

-- PROVES: REQ-KRN-001
-- PROVES: REQ-SYS-001
/-- `syscall` never fails and decodes exactly as specified. -/
@[step]
theorem syscall_spec (tid : Usize) (number : U32) (argument : U64) :
    kernel.syscall tid number argument ⦃ e => e = decode tid number argument ⦄ := by
  unfold kernel.syscall decode
  have h : number = kernel.SYS_SLEEP_UNTIL ↔ number.val = 0 := by
    simp only [global_simps]; scalar_tac
  split <;> simp_all

/-- `set_state` never fails and changes the state of one task, or of none if
the index is outside the table. -/
@[step]
theorem set_state_spec (tasks : Slice Task) (tid : Usize) (state : TaskState) :
    kernel.set_state tasks tid state ⦃ r =>
      r.val = tasks.val.modify tid.val ({ · with state := state }) ⦄ := by
  unfold kernel.set_state
  simp only []
  split
  · step as ⟨t, back, ht, hback⟩
    simp only [hback, ht, Slice.set_val_eq]
    apply List.ext_getElem?
    grind
  · simp only [WP.spec_ok]
    apply List.ext_getElem?
    have : tasks.length ≤ tid.val := by scalar_tac
    grind

-- PROVES: REQ-KRN-001
-- PROVES: REQ-KRN-002
/-- `step` never fails and does what one kernel entry must do. -/
@[step]
theorem step_spec (tasks : Slice Task) (event : kernel.Event) (now : U64) :
    kernel.step tasks event now ⦃ d tasks' =>
      Step tasks.val event now.val tasks'.val (answer d.run) (deadline d.wake_at) ⦄ := by
  unfold kernel.step
  cases event <;> simp only [] <;> step* <;> refine ⟨?_, ‹_›, ‹_›⟩ <;> simp [apply, *]

end DeRTOS.Proofs
