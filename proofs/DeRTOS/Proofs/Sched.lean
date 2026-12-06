import DeRTOS.Spec.Sched

/-!
# Scheduler proofs

`pick_next` scans the task table once. The loop invariant is the
specification itself, applied to the part of the table scanned so far.
-/

open Aeneas Aeneas.Std Result ControlFlow
open dertos_core dertos_core.task

namespace DeRTOS.Proofs

open DeRTOS.Spec

/-! ## The specification, one task at a time -/

/-- Looking up an index in a list extended by one element. -/
theorem getElem?_concat_eq_some {α : Type} (l : List α) (t u : α) (j : Nat) :
    (l ++ [t])[j]? = some u ↔ l[j]? = some u ∨ (j = l.length ∧ t = u) := by
  grind

/-- A task that is not runnable does not change the answer. -/
theorem PickNext.skip {l : List Task} {t : Task} {best : Option Nat}
    (h : PickNext l best) (ht : ¬ Runnable t) : PickNext (l ++ [t]) best := by
  cases best <;> grind [PickNext, IsNext, getElem?_concat_eq_some]

/-- The first runnable task found is the answer so far. -/
theorem PickNext.first {l : List Task} {t : Task} {n : Nat}
    (h : PickNext l none) (ht : Runnable t) (hn : l.length = n) :
    PickNext (l ++ [t]) (some n) := by
  grind [PickNext, IsNext, getElem?_concat_eq_some]

/-- A runnable task strictly more urgent than the answer so far replaces it. -/
theorem PickNext.replace {l : List Task} {t tb : Task} {b n : Nat}
    (h : PickNext l (some b)) (ht : Runnable t) (hb : l[b]? = some tb)
    (hlt : t.priority.val < tb.priority.val) (hn : l.length = n) :
    PickNext (l ++ [t]) (some n) := by
  grind [PickNext, IsNext, getElem?_concat_eq_some]

/-- A task that is not strictly more urgent leaves the answer so far in place. -/
theorem PickNext.keep {l : List Task} {t tb : Task} {b : Nat}
    (h : PickNext l (some b)) (hb : l[b]? = some tb)
    (hge : tb.priority.val ≤ t.priority.val) : PickNext (l ++ [t]) (some b) := by
  grind [PickNext, IsNext, getElem?_concat_eq_some]

/-- The answer so far names a task inside the scanned part of the table. -/
theorem IsNext.lookup {l : List Task} {n b : Nat} (h : IsNext (l.take n) b) :
    ∃ hb : b < l.length, b < n ∧ (l.take n)[b]? = some l[b] := by
  grind [IsNext]

/-! ## The code meets the specification -/

/-- The scheduler's answer, as a plain number. -/
abbrev answer (r : Option Usize) : Option Nat := r.map (·.val)

/-- The loop of `pick_next`. Invariant: `best` is the right answer for the
first `i` tasks. -/
theorem pick_next_loop_spec (tasks : Slice Task) (best : Option Usize) (i : Usize)
    (h : PickNext (tasks.val.take i.val) (answer best)) :
    sched.pick_next_loop tasks best i ⦃ r => PickNext tasks.val (answer r) ⦄ := by
  unfold sched.pick_next_loop
  apply loop.spec_decr_nat (fun p => tasks.length - p.2.val)
    (fun p => PickNext (tasks.val.take p.2.val) (answer p.1)) _ _ _ ?_ h
  rintro ⟨best, i⟩ h
  simp only [sched.pick_next_loop.body]
  simp only at h
  split
  case isFalse =>
    -- The whole table is scanned.
    have : tasks.val.take i.val = tasks.val := List.take_of_length_le (by scalar_tac)
    simp_all
  case isTrue =>
    have hlt : i.val < tasks.length := by scalar_tac
    have hlen : (tasks.val.take i.val).length = i.val := by simp; scalar_tac
    step as ⟨t, ht⟩
    -- What every branch must show once the index has advanced to `i2`.
    have next {best' : Option Usize} {i2 : Usize} (hi2 : i2.val = i.val + 1)
        (h' : PickNext (tasks.val.take i.val ++ [t]) (answer best')) :
        PickNext (tasks.val.take i2.val) (answer best') ∧
          tasks.length - i2.val < tasks.length - i.val := by
      refine ⟨?_, by scalar_tac⟩
      rw [hi2, List.take_succ_eq_append_getElem hlt, ← ht]
      exact h'
    cases hs : t.state <;> simp only []
    · have hrun : Runnable t := hs
      cases best with
      | none =>
        step as ⟨i2, hi2⟩
        exact next hi2 (PickNext.first h hrun hlen)
      | some b =>
        obtain ⟨hb, -, hbt⟩ := IsNext.lookup h
        step as ⟨tb, htb⟩
        split
        · step as ⟨i2, hi2⟩
          exact next hi2 (PickNext.replace h hrun (htb ▸ hbt) (by scalar_tac) hlen)
        · step as ⟨i2, hi2⟩
          exact next hi2 (PickNext.keep h (htb ▸ hbt) (by scalar_tac))
    · step as ⟨i2, hi2⟩
      exact next hi2 (PickNext.skip h (by simp [Runnable, hs]))
    · step as ⟨i2, hi2⟩
      exact next hi2 (PickNext.skip h (by simp [Runnable, hs]))

-- PROVES: REQ-KRN-001
-- PROVES: REQ-SCHED-001
-- PROVES: REQ-SCHED-002
/-- `pick_next` never fails and returns the task that must run next. -/
@[step]
theorem pick_next_spec (tasks : Slice Task) :
    sched.pick_next tasks ⦃ r => PickNext tasks.val (answer r) ⦄ := by
  apply pick_next_loop_spec
  simp [PickNext]

end DeRTOS.Proofs
