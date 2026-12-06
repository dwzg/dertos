import DeRTOS.Spec.Kernel
import DeRTOS.Proofs.Lists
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

/-! ## The state between two entries -/

-- PROVES: REQ-KRN-001
-- PROVES: REQ-KRN-003
/-- `store` never fails and gives the specified form. -/
@[step]
theorem store_spec (state : TaskState) :
    task.store state ⦃ s => s = stored state ⦄ := by
  unfold task.store stored
  cases state <;> simp [global_simps]

-- PROVES: REQ-KRN-001
-- PROVES: REQ-KRN-003
/-- `restore` never fails, and returns a state exactly for what is the
stored form of that state: anything else it refuses. -/
@[step]
theorem restore_spec (s : Stored) :
    task.restore s ⦃ r => ∀ state, r = some state ↔ s = stored state ⦄ := by
  unfold task.restore
  obtain ⟨kind, time⟩ := s
  simp only [global_simps]
  split_ifs <;> simp only [WP.spec_ok] <;> intro state <;> cases state <;>
    simp_all [stored]

/-- The scheduler has one answer for a task table. -/
theorem PickNext.unique {tasks : List Task} {a b : Option Nat}
    (ha : PickNext tasks a) (hb : PickNext tasks b) : a = b := by
  cases a <;> cases b
  · rfl
  · obtain ⟨t, ht, hr, _⟩ := hb
    exact absurd hr (ha t (List.mem_of_getElem? ht))
  · obtain ⟨t, ht, hr, _⟩ := ha
    exact absurd hr (hb t (List.mem_of_getElem? ht))
  · rename_i i j
    obtain ⟨t, ht, hr, hi⟩ := ha
    obtain ⟨u, hu, hs, hj⟩ := hb
    have h1 := hi j u hu hs
    have h2 := hj i t ht hr
    have : i = j := by omega
    rw [this]

/-- The loop of `settled`. Invariant: `ok1` says whether none of the first
`i` tasks sleeps until a time before `last`. -/
theorem settled_loop_spec (tasks : Slice Task) (last : U64) (ok1 : Bool) (i : Usize)
    (h : ok1 = true ↔ ∀ t ∈ tasks.val.take i.val, ∀ w, wakeTime t = some w → last.val ≤ w) :
    kernel.settled_loop tasks last ok1 i
      ⦃ r => r = true ↔ ∀ t ∈ tasks.val, ∀ w, wakeTime t = some w → last.val ≤ w ⦄ := by
  unfold kernel.settled_loop
  apply loop.spec_decr_nat (fun p => tasks.length - p.2.val)
    (fun p => p.1 = true ↔
      ∀ t ∈ tasks.val.take p.2.val, ∀ w, wakeTime t = some w → last.val ≤ w) _ _ _ ?_ h
  rintro ⟨ok1, i⟩ h
  simp only [kernel.settled_loop.body]
  simp only at h
  split
  case isFalse =>
    have : tasks.val.take i.val = tasks.val := List.take_of_length_le (by scalar_tac)
    simp_all
  case isTrue =>
    have hlt : i.val < tasks.val.length := by scalar_tac
    step as ⟨t, ht⟩
    cases hs : t.state <;> simp only []
    · step as ⟨i2, hi2⟩
      refine ⟨?_, by scalar_tac⟩
      simp_all [forall_take_succ hlt, wakeTime]
    · rename_i wakeAt
      split <;> step as ⟨i2, hi2⟩ <;> refine ⟨?_, by scalar_tac⟩ <;>
        simp_all [forall_take_succ hlt, wakeTime]
    · step as ⟨i2, hi2⟩
      refine ⟨?_, by scalar_tac⟩
      simp_all [forall_take_succ hlt, wakeTime]

@[step]
theorem settled_spec (tasks : Slice Task) (last : U64) :
    kernel.settled tasks last
      ⦃ r => r = true ↔ ∀ t ∈ tasks.val, ∀ w, wakeTime t = some w → last.val ≤ w ⦄ := by
  unfold kernel.settled
  apply settled_loop_spec
  simp

-- PROVES: REQ-KRN-001
-- PROVES: REQ-KRN-003
/-- `consistent` never fails and says whether the state is one that a kernel
entry can have left. -/
@[step]
theorem consistent_spec (tasks : Slice Task) (current : Option Usize) (last : U64) :
    kernel.consistent tasks current last
      ⦃ r => r = true ↔ Consistent tasks.val (answer current) last.val ⦄ := by
  unfold kernel.consistent
  step as ⟨settled, hsettled⟩
  step as ⟨next, hnext⟩
  have key : ∀ c : Option Usize, PickNext tasks.val (answer c) ↔ c = next := by
    intro c
    constructor
    · intro hc
      have := PickNext.unique hc hnext
      cases c <;> cases next <;> simp_all [answer]
      scalar_tac
    · rintro rfl
      exact hnext
  have iff : Consistent tasks.val (answer current) last.val ↔
      settled = true ∧ current = next := by
    rw [hsettled, ← key]
    exact ⟨fun h => ⟨h.settled, h.current⟩, fun h => ⟨h.1, h.2⟩⟩
  cases next <;> cases current <;> simp only []
  · simp_all
  · simp_all
  · simp_all
  · split
    · simp_all
    · simp_all

/-- A task that still sleeps after a timer expiry at `now` sleeps until
later than `now`. -/
theorem wakeTime_wake {now w : Nat} {t : Task} (h : wakeTime (wake now t) = some w) :
    now < w := by
  unfold wake at h
  cases hs : t.state with
  | Runnable => simp [hs, wakeTime] at h
  | Faulted => simp [hs, wakeTime] at h
  | Sleeping time =>
    simp only [hs] at h
    split at h
    · simp [wakeTime] at h
    · simp [wakeTime, hs] at h
      omega

/-- What `Step` specifies leaves a consistent state. -/
theorem Step.consistent {tasks tasks' : List Task} {event : kernel.Event} {now : Nat}
    {run wakeAt : Option Nat} (h : Step tasks event now tasks' run wakeAt) :
    Consistent tasks' run now := by
  refine ⟨?_, h.run⟩
  intro t ht w hw
  rw [h.table] at ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  exact Nat.le_of_lt (wakeTime_wake hw)

-- PROVES: REQ-KRN-003
/-- Every kernel entry leaves a state that `consistent` accepts, whatever
the state before it and whatever the event. So a state that it does not
accept at the next entry was not left by the kernel. -/
theorem step_leaves_consistent (tasks : Slice Task) (event : kernel.Event) (now : U64) :
    kernel.step tasks event now ⦃ d tasks' =>
      Consistent tasks'.val (answer d.run) now.val ⦄ := by
  apply WP.spec_mono (step_spec tasks event now)
  rintro ⟨d, tasks'⟩ h
  exact Step.consistent h

-- PROVES: REQ-KRN-003
/-- The state in which the kernel starts is consistent: every task sleeps
until time zero, none runs, and no entry has happened. -/
theorem Consistent.initial {tasks : List Task}
    (h : ∀ t ∈ tasks, t.state = .Sleeping 0#u64) : Consistent tasks none 0 := by
  refine ⟨fun _ _ _ _ => Nat.zero_le _, ?_⟩
  intro t ht hr
  simp [Runnable, h t ht] at hr

end DeRTOS.Proofs
