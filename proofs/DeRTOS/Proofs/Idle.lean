import DeRTOS.Spec.Idle
import DeRTOS.Proofs.Sched
import DeRTOS.Proofs.Timer

/-!
# Idle proofs

`rest` scans the task table for the depth that the waiting tasks allow, and
the sleep table for the deepest state within it from which the processor
wakes in time. Each loop invariant is the answer for the part scanned so
far.
-/

open Aeneas Aeneas.Std Result ControlFlow
open dertos_core dertos_core.task dertos_core.config

namespace DeRTOS.Proofs

open DeRTOS.Spec

/-! ## What the waiting tasks allow -/

/-- `least` is the depth that the tasks allow, of at most `deepest`: a
depth is within it exactly if it is within `deepest` and allowed. -/
def BoundUpTo (tasks : List Task) (deepest least : Nat) : Prop :=
  ∀ k, k ≤ least ↔ k ≤ deepest ∧ Tolerated tasks k

theorem Tolerated.append {l : List Task} {t : Task} {k : Nat} :
    Tolerated (l ++ [t]) k ↔ Tolerated l k ∧ (t.state = .Receiving → k ≤ t.depth.val) := by
  simp [Tolerated, List.mem_append, or_imp, forall_and]

/-- A task that does not wait for a message does not change the answer. -/
theorem BoundUpTo.skip {l : List Task} {t : Task} {d least : Nat}
    (h : BoundUpTo l d least) (ht : t.state ≠ .Receiving) : BoundUpTo (l ++ [t]) d least := by
  intro k
  rw [Tolerated.append, h k]
  simp [ht]

/-- A task that waits for a message and allows less than the answer so far
replaces it. -/
theorem BoundUpTo.lower {l : List Task} {t : Task} {d least : Nat}
    (h : BoundUpTo l d least) (ht : t.state = .Receiving) (hlt : t.depth.val < least) :
    BoundUpTo (l ++ [t]) d t.depth.val := by
  intro k
  rw [Tolerated.append]
  constructor
  · intro hle
    obtain ⟨h1, h2⟩ := (h k).mp (by omega)
    exact ⟨h1, h2, fun _ => hle⟩
  · rintro ⟨_, _, h3⟩
    exact h3 ht

/-- Any other task that waits for a message leaves the answer so far in
place. -/
theorem BoundUpTo.keep {l : List Task} {t : Task} {d least : Nat}
    (h : BoundUpTo l d least) (hge : least ≤ t.depth.val) : BoundUpTo (l ++ [t]) d least := by
  intro k
  rw [Tolerated.append]
  constructor
  · intro hle
    obtain ⟨h1, h2⟩ := (h k).mp hle
    exact ⟨h1, h2, fun _ => by omega⟩
  · rintro ⟨h1, h2, _⟩
    exact (h k).mpr ⟨h1, h2⟩

/-- The loop of `bound`. Invariant: `least` is the right answer for the
first `i` tasks. -/
theorem bound_loop_spec (tasks : Slice Task) (deepest least i : Usize)
    (h : BoundUpTo (tasks.val.take i.val) deepest.val least.val) :
    idle.bound_loop tasks least i ⦃ r => BoundUpTo tasks.val deepest.val r.val ⦄ := by
  unfold idle.bound_loop
  apply loop.spec_decr_nat (fun p => tasks.length - p.2.val)
    (fun p => BoundUpTo (tasks.val.take p.2.val) deepest.val p.1.val) _ _ _ ?_ h
  rintro ⟨least, i⟩ h
  simp only [idle.bound_loop.body]
  simp only at h
  split
  case isFalse =>
    -- The whole table is scanned.
    have : tasks.val.take i.val = tasks.val := List.take_of_length_le (by scalar_tac)
    simp_all
  case isTrue =>
    have hlt : i.val < tasks.length := by scalar_tac
    step as ⟨t, ht⟩
    -- What every branch must show once the index has advanced to `i2`.
    have next {least' : Usize} {i2 : Usize} (hi2 : i2.val = i.val + 1)
        (h' : BoundUpTo (tasks.val.take i.val ++ [t]) deepest.val least'.val) :
        BoundUpTo (tasks.val.take i2.val) deepest.val least'.val ∧
          tasks.length - i2.val < tasks.length - i.val := by
      refine ⟨?_, by scalar_tac⟩
      rw [hi2, List.take_succ_eq_append_getElem hlt, ← ht]
      exact h'
    cases hs : t.state <;> simp only []
    case Receiving =>
      split
      · step as ⟨i2, hi2⟩
        exact next hi2 (BoundUpTo.lower h hs (by scalar_tac))
      · step as ⟨i2, hi2⟩
        exact next hi2 (BoundUpTo.keep h (by scalar_tac))
    all_goals
      step as ⟨i2, hi2⟩
      exact next hi2 (BoundUpTo.skip h (by simp [hs]))

@[step]
theorem bound_spec (tasks : Slice Task) (deepest : Usize) :
    idle.bound tasks deepest ⦃ r => BoundUpTo tasks.val deepest.val r.val ⦄ := by
  apply bound_loop_spec
  simp [BoundUpTo, Tolerated]

/-! ## The deepest sleep state from which the processor wakes in time -/

@[step]
theorem in_time_spec (wake : U64) (spare : Option U64) :
    idle.in_time wake spare ⦃ b => b = true ↔ InTime wake.val (deadline spare) ⦄ := by
  unfold idle.in_time
  cases spare <;> simp [InTime]

/-- The machine has a sleep state of depth `k` within `bound`, from which
the processor wakes in time. -/
def Fits (sleeps : List SleepState) (bound : Nat) (spare : Option Nat) (k : Nat) : Prop :=
  k ≤ bound ∧ ∃ wake, wakeOf sleeps k = some wake ∧ InTime wake spare

/-- The answer of `deepest` for the first `n` sleep states: waking from
`depth` takes `wake`; it is 0, or fits; and no depth up to `n` that fits is
deeper. -/
def DeepestUpTo (sleeps : List SleepState) (bound : Nat) (spare : Option Nat) (n depth wake : Nat) :
    Prop :=
  wakeOf sleeps depth = some wake ∧ (depth = 0 ∨ (depth ≤ bound ∧ InTime wake spare)) ∧
    ∀ k, k ≤ n → Fits sleeps bound spare k → k ≤ depth

/-- A depth that the machine has is within its sleep table. -/
theorem wakeOf_le {sleeps : List SleepState} {k wake : Nat} (h : wakeOf sleeps k = some wake) :
    k ≤ sleeps.length := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [wakeOf, Option.map_eq_some_iff] at h
    obtain ⟨s, hs, _⟩ := h
    have := (List.getElem?_eq_some_iff.mp hs).1
    omega

theorem wakeOf_succ {sleeps : List SleepState} {i : Nat} (hlt : i < sleeps.length) :
    wakeOf sleeps (i + 1) = some sleeps[i].wake.val := by
  simp [wakeOf, hlt]

/-- The loop of `deepest`. Invariant: `depth` and `wake` are the right
answer for the first `i` sleep states. -/
theorem deepest_loop_spec (sleeps : Slice SleepState) (bound : Usize) (spare : Option U64)
    (depth : Usize) (wake : U64) (i : Usize)
    (h : DeepestUpTo sleeps.val bound.val (deadline spare) i.val depth.val wake.val) :
    idle.deepest_loop sleeps bound spare depth wake i ⦃ r =>
      DeepestUpTo sleeps.val bound.val (deadline spare) sleeps.val.length r.1.val r.2.val ⦄ := by
  unfold idle.deepest_loop
  apply loop.spec_decr_nat (fun p => sleeps.length - p.2.2.val)
    (fun p => DeepestUpTo sleeps.val bound.val (deadline spare) p.2.2.val p.1.val p.2.1.val)
    _ _ _ ?_ h
  rintro ⟨depth, wake, i⟩ h
  simp only [idle.deepest_loop.body]
  simp only at h
  obtain ⟨hwake, hfits, hmost⟩ := h
  split
  case isFalse =>
    -- The whole table is scanned.
    have hdone : DeepestUpTo sleeps.val bound.val (deadline spare) sleeps.val.length depth.val
        wake.val := by
      refine ⟨hwake, hfits, fun k _ hk => hmost k ?_ hk⟩
      obtain ⟨_, w, hw, _⟩ := hk
      have := wakeOf_le hw
      scalar_tac
    simpa using hdone
  case isTrue =>
    have hlt : i.val < sleeps.val.length := by scalar_tac
    step as ⟨s, hs⟩
    have hsucc : wakeOf sleeps.val (i.val + 1) = some s.wake.val := by
      rw [wakeOf_succ hlt, hs]
    -- The answer stays if the state of depth `i + 1` does not fit.
    have stay {i2 : Usize} (hi2 : i2.val = i.val + 1)
        (hno : ¬ (i.val < bound.val ∧ InTime s.wake.val (deadline spare))) :
        DeepestUpTo sleeps.val bound.val (deadline spare) i2.val depth.val wake.val ∧
          sleeps.length - i2.val < sleeps.length - i.val := by
      refine ⟨⟨hwake, hfits, fun k hk hfit => ?_⟩, by scalar_tac⟩
      by_cases hlast : k = i.val + 1
      · subst hlast
        obtain ⟨hb, w, hw, ht⟩ := hfit
        rw [hsucc] at hw
        obtain rfl := Option.some.inj hw
        exact absurd ⟨by omega, ht⟩ hno
      · exact hmost k (by omega) hfit
    split
    · step as ⟨b, hb⟩
      split
      · step as ⟨depth2, hdepth2⟩
        step as ⟨i2, hi2⟩
        have ht := hb.mp ‹b = true›
        refine ⟨⟨?_, .inr ⟨by scalar_tac, ht⟩, fun k hk _ => by scalar_tac⟩, by scalar_tac⟩
        rw [hdepth2]
        exact hsucc
      · step as ⟨i2, hi2⟩
        exact stay hi2 (fun hboth => ‹¬ b = true› (hb.mpr hboth.2))
    · step as ⟨i2, hi2⟩
      exact stay hi2 (fun hboth => by scalar_tac)

@[step]
theorem deepest_spec (sleeps : Slice SleepState) (bound : Usize) (spare : Option U64) :
    idle.deepest sleeps bound spare ⦃ r =>
      DeepestUpTo sleeps.val bound.val (deadline spare) sleeps.val.length r.1.val r.2.val ⦄ := by
  apply deepest_loop_spec
  exact ⟨rfl, .inl rfl, fun k hk _ => hk⟩

/-- What the two loops find together is the deepest that the processor may
sleep. -/
theorem DeepestUpTo.deepest {tasks : List Task} {sleeps : List SleepState} {spare : Option Nat}
    {bound depth wake : Nat} (hb : BoundUpTo tasks sleeps.length bound)
    (h : DeepestUpTo sleeps bound spare sleeps.length depth wake) :
    Deepest tasks sleeps spare depth := by
  obtain ⟨hwake, hfits, hmost⟩ := h
  constructor
  · rcases hfits with h0 | ⟨hle, ht⟩
    · exact .inl h0
    · exact .inr ⟨((hb depth).mp hle).2, wake, hwake, ht⟩
  · rintro d (rfl | ⟨hallowed, w, hw, ht⟩)
    · omega
    · have hlen := wakeOf_le hw
      exact hmost d hlen ⟨(hb d).mpr ⟨hlen, hallowed⟩, w, hw, ht⟩

/-! ## Whether a device can make a task runnable -/

@[step]
theorem receiving_spec (tasks : Slice Task) (tid : Usize) :
    idle.receiving tasks tid ⦃ b =>
      b = true ↔ ∃ t, tasks.val[tid.val]? = some t ∧ t.state = .Receiving ⦄ := by
  unfold idle.receiving
  simp only []
  split
  · have hlt : tid.val < tasks.val.length := by scalar_tac
    step as ⟨t, ht⟩
    have hget : tasks.val[tid.val]? = some t := by rw [List.getElem?_eq_getElem hlt, ht]
    cases hs : t.state <;> simp [hget, hs]
  · have : tasks.val[tid.val]? = none := by simp; scalar_tac
    simp [this]

/-- One more interrupt to look at. -/
theorem expected_take_succ {tasks : List Task} {l : List Interrupt} {i : Nat}
    (hlt : i < l.length) :
    Expected tasks (l.take (i + 1)) ↔
      Expected tasks (l.take i) ∨ ∃ t, tasks[l[i].owner.val]? = some t ∧ t.state = .Receiving := by
  simp only [Expected, List.take_succ_eq_append_getElem hlt, List.mem_append,
    List.mem_singleton]
  constructor
  · rintro ⟨e, he | rfl, h⟩
    · exact .inl ⟨e, he, h⟩
    · exact .inr h
  · rintro (⟨e, he, h⟩ | h)
    · exact ⟨e, .inl he, h⟩
    · exact ⟨_, .inr rfl, h⟩

/-- The loop of `expected`. Invariant: `found` says whether one of the first
`i` interrupts belongs to a task that waits for a message. -/
theorem expected_loop_spec (tasks : Slice Task) (interrupts : Slice Interrupt) (found : Bool)
    (i : Usize) (h : found = true ↔ Expected tasks.val (interrupts.val.take i.val)) :
    idle.expected_loop tasks interrupts found i
      ⦃ r => r = true ↔ Expected tasks.val interrupts.val ⦄ := by
  unfold idle.expected_loop
  apply loop.spec_decr_nat (fun p => interrupts.length - p.2.val)
    (fun p => p.1 = true ↔ Expected tasks.val (interrupts.val.take p.2.val)) _ _ _ ?_ h
  rintro ⟨found, i⟩ h
  simp only [idle.expected_loop.body]
  simp only at h
  split
  case isFalse =>
    have : interrupts.val.take i.val = interrupts.val := List.take_of_length_le (by scalar_tac)
    simp_all
  case isTrue =>
    have hlt : i.val < interrupts.val.length := by scalar_tac
    step as ⟨e, he⟩
    have hsucc := expected_take_succ (tasks := tasks.val) hlt
    rw [← he] at hsucc
    step as ⟨b, hb⟩
    split <;> step as ⟨i2, hi2⟩ <;> refine ⟨?_, by scalar_tac⟩ <;> simp_all

@[step]
theorem expected_spec (tasks : Slice Task) (interrupts : Slice Interrupt) :
    idle.expected tasks interrupts ⦃ r => r = true ↔ Expected tasks.val interrupts.val ⦄ := by
  unfold idle.expected
  apply expected_loop_spec
  simp [Expected]

/-! ## The decision -/

-- PROVES: REQ-KRN-001
-- PROVES: REQ-SLP-001
-- PROVES: REQ-SLP-002
-- PROVES: REQ-SLP-003
/-- `rest` never fails and decides what the processor must do while no task
runs. -/
@[step]
theorem rest_spec (tasks : Slice Task) (interrupts : Slice Interrupt)
    (sleeps : Slice SleepState) (due : Option U64) (now : U64) :
    idle.rest tasks interrupts sleeps due now ⦃ r =>
      Rest tasks.val interrupts.val sleeps.val (deadline due) now.val (answer r.1)
        (deadline r.2) ⦄ := by
  unfold idle.rest
  cases due with
  | none =>
    simp only []
    step as ⟨b, hb⟩
    split
    · step as ⟨bound, hbound⟩
      step as ⟨depth, wake, hdeepest⟩
      exact ⟨fun _ => hb.mp ‹b = true›, hdeepest.deepest hbound, wake.val, hdeepest.1, trivial⟩
    · have hnone : Rest tasks.val interrupts.val sleeps.val none now.val none none :=
        ⟨rfl, fun h => ‹¬ b = true› (hb.mpr h), rfl⟩
      simpa using hnone
  | some due =>
    simp only []
    have spare_spec : (if now < due then due - now else ok 0#u64) ⦃ spare =>
        spare.val = due.val - now.val ⦄ := by
      split
      · step as ⟨spare, hspare⟩
        scalar_tac
      · simp
        scalar_tac
    step with spare_spec as ⟨spare, hspare⟩
    step as ⟨bound, hbound⟩
    step as ⟨depth, wake, hdeepest⟩
    have hdeepest' : DeepestUpTo sleeps.val bound.val (some (due.val - now.val))
        sleeps.val.length depth.val wake.val := by
      simpa [hspare] using hdeepest
    have hle : wake.val ≤ due.val := by
      rcases hdeepest'.2.1 with h0 | ⟨_, ht⟩
      · have := hdeepest'.1
        simp [h0, wakeOf] at this
        omega
      · simp only [InTime] at ht
        omega
    step as ⟨alarm, halarm⟩
    refine ⟨fun h => by simp at h, by simpa using hdeepest'.deepest hbound, wake.val,
      hdeepest'.1, ?_⟩
    simp only [deadline, Option.map_some, Early]
    scalar_tac

end DeRTOS.Proofs
