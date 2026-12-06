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

/-- `set_state` never fails and grants the request of one task, or of none
if the index is outside the table. -/
@[step]
theorem set_state_spec (tasks : Slice Task) (tid : Usize) (state : TaskState) :
    kernel.set_state tasks tid state ⦃ r =>
      r.val = tasks.val.modify tid.val (request state) ⦄ := by
  unfold kernel.set_state
  simp only []
  split
  · step as ⟨t, ht⟩
    cases hs : t.state <;> simp only []
    · step as ⟨t1, back, ht1, hback⟩
      simp only [hback, ht1, Slice.set_val_eq]
      apply List.ext_getElem?
      grind [request]
    all_goals
      simp only [WP.spec_ok]
      apply List.ext_getElem?
      grind [request]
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

/-- A request leaves a faulted task as it is. -/
theorem request_faulted {state : TaskState} {t : Task} (hs : t.state = .Faulted) :
    request state t = t := by
  simp [request, hs]

/-- What `Step` specifies implies containment of faults. -/
theorem Step.contained {tasks tasks' : List Task} {event : kernel.Event} {now : Nat}
    {run wakeAt : Option Nat} (h : Step tasks event now tasks' run wakeAt) :
    Contained tasks tasks' run := by
  constructor
  · intro i t hi hf
    have happly : (apply tasks event)[i]? = some t := by
      cases event <;> grind [apply, request_faulted]
    simp [h.table, happly, wake_faulted hf]
  · intro i hrun
    have hnext := h.run
    rw [hrun] at hnext
    obtain ⟨t, ht, hr, _⟩ := hnext
    exact ⟨t, ht, hr⟩

-- PROVES: REQ-FLT-001
/-- `step` never revives a faulted task and never selects one. -/
theorem step_contains_faults (tasks : Slice Task) (event : kernel.Event) (now : U64) :
    kernel.step tasks event now ⦃ d tasks' =>
      Contained tasks.val tasks'.val (answer d.run) ⦄ := by
  apply WP.spec_mono (step_spec tasks event now)
  rintro ⟨d, tasks'⟩ h
  exact Step.contained h

end DeRTOS.Proofs
