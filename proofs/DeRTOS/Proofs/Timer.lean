import DeRTOS.Spec.Timer
import DeRTOS.Proofs.Lists

/-!
# Timer proofs

`next_deadline` scans the task table once; its loop invariant is the
specification applied to the part scanned so far. `wake_expired` rewrites the
table in place; its loop invariant says the part scanned so far has been
woken and the rest is untouched.
-/

open Aeneas Aeneas.Std Result ControlFlow
open dertos_core dertos_core.task

namespace DeRTOS.Proofs

open DeRTOS.Spec

/-! ## A length of time -/

-- PROVES: REQ-KRN-001
/-- `span` never fails, and gives the time from the first time to the second:
nothing if the second is not later. -/
@[step]
theorem span_spec (a b : U64) : timer.span a b ⦃ r => r.val = b.val - a.val ⦄ := by
  unfold timer.span
  split
  · step as ⟨r, hr⟩
    scalar_tac
  · simp
    scalar_tac

/-! ## The deadline specification, one task at a time -/

/-- A task that waits for no time does not change the answer. -/
theorem NextDeadline.skip {l : List Task} {t : Task} {d : Option Nat}
    (h : NextDeadline l d) (ht : wakeTime t = none) : NextDeadline (l ++ [t]) d := by
  cases d <;> grind [NextDeadline]

/-- The first sleeper found gives the answer so far. -/
theorem NextDeadline.first {l : List Task} {t : Task} {w : Nat}
    (h : NextDeadline l none) (ht : wakeTime t = some w) : NextDeadline (l ++ [t]) (some w) := by
  grind [NextDeadline]

/-- A sleeper due strictly earlier than the answer so far replaces it. -/
theorem NextDeadline.earlier {l : List Task} {t : Task} {e w : Nat}
    (h : NextDeadline l (some e)) (ht : wakeTime t = some w) (hlt : w < e) :
    NextDeadline (l ++ [t]) (some w) := by
  grind [NextDeadline]

/-- Any other sleeper leaves the answer so far in place. -/
theorem NextDeadline.keep {l : List Task} {t : Task} {e w : Nat}
    (h : NextDeadline l (some e)) (ht : wakeTime t = some w) (hge : e ≤ w) :
    NextDeadline (l ++ [t]) (some e) := by
  grind [NextDeadline]

/-! ## Waking, one task at a time -/

theorem wake_due {now w : Nat} {t : Task}
    (hs : wakeTime t = some w) (hw : w ≤ now) :
    wake now t = { t with state := .Runnable } := by
  simp [wake, hs, hw]

theorem wake_not_due {now w : Nat} {t : Task}
    (hs : wakeTime t = some w) (hw : ¬ w ≤ now) : wake now t = t := by
  simp [wake, hs, hw]

/-- Only a task that waits for a time is woken. -/
theorem wake_awake {now : Nat} {t : Task} (hs : wakeTime t = none) : wake now t = t := by
  simp [wake, hs]

theorem wake_faulted {now : Nat} {t : Task} (hs : t.state = .Faulted) : wake now t = t :=
  wake_awake (by simp [wakeTime, hs])

/-! ## The code meets the specification -/

/-- The kernel's answer, as a plain number. -/
abbrev deadline (r : Option U64) : Option Nat := r.map (·.val)

-- PROVES: REQ-KRN-001
-- PROVES: REQ-TIME-001
/-- `wake_time` never fails, and gives the time for which a task in that
state waits. -/
@[step]
theorem wake_time_spec (t : Task) :
    timer.wake_time t.state ⦃ r => deadline r = wakeTime t ⦄ := by
  unfold timer.wake_time wakeTime
  rcases t.state with _ | _ | _ | (_ | _) | _ | _ <;> simp

/-- The loop of `next_deadline`. Invariant: `earliest` is the right answer for
the first `i` tasks. -/
theorem next_deadline_loop_spec (tasks : Slice Task) (earliest : Option U64) (i : Usize)
    (h : NextDeadline (tasks.val.take i.val) (deadline earliest)) :
    timer.next_deadline_loop tasks earliest i ⦃ r => NextDeadline tasks.val (deadline r) ⦄ := by
  unfold timer.next_deadline_loop
  apply loop.spec_decr_nat (fun p => tasks.length - p.2.val)
    (fun p => NextDeadline (tasks.val.take p.2.val) (deadline p.1)) _ _ _ ?_ h
  rintro ⟨earliest, i⟩ h
  simp only [timer.next_deadline_loop.body]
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
    have next {earliest' : Option U64} {i2 : Usize} (hi2 : i2.val = i.val + 1)
        (h' : NextDeadline (tasks.val.take i.val ++ [t]) (deadline earliest')) :
        NextDeadline (tasks.val.take i2.val) (deadline earliest') ∧
          tasks.length - i2.val < tasks.length - i.val := by
      refine ⟨?_, by scalar_tac⟩
      rw [hi2, List.take_succ_eq_append_getElem hlt, ← ht]
      exact h'
    step as ⟨o, ho⟩
    cases o with
    | none =>
      simp only []
      step as ⟨i2, hi2⟩
      exact next hi2 (NextDeadline.skip h (by simpa using ho.symm))
    | some w =>
      have hw : wakeTime t = some w.val := by simpa using ho.symm
      cases earliest with
      | none =>
        simp only []
        step as ⟨i2, hi2⟩
        exact next hi2 (NextDeadline.first h hw)
      | some e =>
        simp only []
        split
        · step as ⟨i2, hi2⟩
          exact next hi2 (NextDeadline.earlier h hw (by scalar_tac))
        · step as ⟨i2, hi2⟩
          exact next hi2 (NextDeadline.keep h hw (by scalar_tac))

-- PROVES: REQ-KRN-001
-- PROVES: REQ-TIME-001
/-- `next_deadline` never fails and returns the earliest wake-up time. -/
@[step]
theorem next_deadline_spec (tasks : Slice Task) :
    timer.next_deadline tasks ⦃ r => NextDeadline tasks.val (deadline r) ⦄ := by
  apply next_deadline_loop_spec
  simp [NextDeadline]

/-- The loop of `wake_expired`. Invariant: the first `i` tasks of the original
table `orig` have been woken in the current table `cur`. -/
theorem wake_expired_loop_spec (orig cur : Slice Task) (now : U64) (i : Usize)
    (h : cur.length = orig.length ∧ MappedUpTo (wake now.val) orig.val cur.val i.val) :
    timer.wake_expired_loop cur now i ⦃ r => r.val = orig.val.map (wake now.val) ⦄ := by
  unfold timer.wake_expired_loop
  apply loop.spec_decr_nat (fun p => orig.length - p.2.val)
    (fun p => p.1.length = orig.length ∧ MappedUpTo (wake now.val) orig.val p.1.val p.2.val) _ _ _ ?_ h
  rintro ⟨cur, i⟩ ⟨hlen, h⟩
  simp only [timer.wake_expired_loop.body]
  simp only at hlen h
  split
  case isFalse =>
    -- The whole table is scanned.
    have := MappedUpTo.finish h (by scalar_tac)
    simp_all
  case isTrue =>
    have hlt : i.val < cur.length := by scalar_tac
    step as ⟨t, ht⟩
    have hcur : cur.val[i.val]? = some t := by simp [ht, hlt]
    -- What every branch must show once the index has advanced to `i2`.
    have next {cur' : Slice Task} {i2 : Usize} (hi2 : i2.val = i.val + 1)
        (hlen' : cur'.length = orig.length)
        (h' : MappedUpTo (wake now.val) orig.val cur'.val (i.val + 1)) :
        cur'.length = orig.length ∧ MappedUpTo (wake now.val) orig.val cur'.val i2.val ∧
          orig.length - i2.val < orig.length - i.val := by
      refine ⟨hlen', ?_, by scalar_tac⟩
      rw [hi2]
      exact h'
    step as ⟨o, ho⟩
    cases o with
    | none =>
      simp only []
      step as ⟨i2, hi2⟩
      exact next hi2 hlen (h.same hcur (wake_awake (by simpa using ho.symm)))
    | some w =>
      have hs : wakeTime t = some w.val := by simpa using ho.symm
      simp only []
      split
      · step as ⟨t1, back, ht1, hback⟩
        step as ⟨i2, hi2⟩
        obtain rfl : t1 = t := ht1.trans ht.symm
        have hwake := wake_due (now := now.val) hs (by scalar_tac)
        subst hback
        exact next hi2 (by simp [hlen]) (by simpa [hwake] using h.set hcur)
      · step as ⟨i2, hi2⟩
        exact next hi2 hlen (h.same hcur (wake_not_due hs (by scalar_tac)))

-- PROVES: REQ-KRN-001
-- PROVES: REQ-TIME-002
/-- `wake_expired` never fails, wakes exactly the sleepers whose time has
come, and leaves every other task unchanged. A task that waits for a message
until a time is such a sleeper. -/
@[step]
theorem wake_expired_spec (tasks : Slice Task) (now : U64) :
    timer.wake_expired tasks now ⦃ r => r.val = tasks.val.map (wake now.val) ⦄ := by
  apply wake_expired_loop_spec
  exact ⟨rfl, MappedUpTo.start _ _⟩

end DeRTOS.Proofs
