import DeRTOS.Spec.Budget
import DeRTOS.Proofs.Sched
import DeRTOS.Proofs.Timer

/-!
# Proofs of time budgets

The three functions of the core that deal with budgets never fail and do
what the specification says: `charge` charges the task that ran and changes
no other, `overdrawn` says whether a task has a budget and nothing left, and
`limit` gives the time by which the kernel must be entered again.
-/

open Aeneas Aeneas.Std Result ControlFlow
open dertos_core dertos_core.task dertos_core.config

namespace DeRTOS.Proofs

open DeRTOS.Spec

@[step]
theorem after_spec (time length : U64) :
    budget.after time length ⦃ r => r.val = after time.val length.val ⦄ := by
  unfold budget.after
  have hmax : (budget.LAST : U64).val = U64.max := by
    simp [budget.LAST]
    scalar_tac
  have hle : time.val ≤ (budget.LAST : U64).val := by
    rw [hmax]
    scalar_tac
  step as ⟨i, hi⟩
  split
  · step as ⟨r, hr⟩
    simp only [after]
    scalar_tac
  · have : (budget.LAST : U64).val = after time.val length.val := by
      simp only [after, hmax]
      scalar_tac
    simpa using this

@[step]
theorem account_spec (entry : Task) (allowed : Budget) (time : U64) :
    budget.account entry allowed time ⦃ r =>
      (r.1.val, r.2.val) = account entry allowed time.val ⦄ := by
  unfold budget.account
  split
  · step as ⟨i, hi⟩
    have : entry.until.val ≤ time.val := by scalar_tac
    simp [account, this, hi]
  · have : ¬ entry.until.val ≤ time.val := by scalar_tac
    simp [account, this]

/-- Writing the two numbers of an account one after the other. -/
theorem set_account_eq {l : List Task} {i : Nat} {t u : Task} {left ending : U64}
    (hi : i < l.length)
    (hu : u = (l.set i { t with left := left })[i]'(by simpa using hi)) :
    (l.set i { t with left := left }).set i { u with «until» := ending } =
      l.set i { t with left := left, «until» := ending } := by
  subst hu
  simp

-- PROVES: REQ-BUD-001
-- PROVES: REQ-KRN-001
/-- `charge` never fails. It charges the task that ran, and changes no
other task. -/
@[step]
theorem charge_spec (tasks : Slice Task) (ran : Option Usize) (last now : U64) :
    budget.charge tasks ran last now ⦃ tasks' =>
      Billed tasks.val (answer ran) last.val now.val tasks'.val ⦄ := by
  unfold budget.charge
  cases ran with
  | none => simp [Billed]
  | some tid =>
    simp only []
    split
    · have hlt : tid.val < tasks.val.length := by scalar_tac
      step as ⟨entry, hentry⟩
      have hget : tasks.val[tid.val]? = some entry := by
        rw [List.getElem?_eq_getElem hlt, hentry]
      cases hb : entry.budget with
      | none =>
        have : Billed tasks.val (some tid.val) last.val now.val tasks.val := by
          simp only [Billed, hget]
          exact ⟨entry, by simp [Charged, hb], by rw [hentry]; simp⟩
        simpa using this
      | some allowed =>
        simp only []
        step as ⟨had, ending, hacc⟩
        step as ⟨spent, hspent⟩
        step as ⟨left, hleft⟩
        step as ⟨t1, back, ht1, hback⟩
        subst hback
        step as ⟨t2, back2, ht2, hback2⟩
        subst hback2
        simp only [Slice.set_val_eq] at ht2 ⊢
        have ht1' : t1 = entry := by rw [ht1, hentry]
        subst ht1'
        rw [set_account_eq hlt ht2]
        simp only [Billed, answer, Option.map_some, hget]
        refine ⟨_, ?_, rfl⟩
        simp only [Charged, hb]
        refine ⟨left, ending, rfl, ?_, ?_⟩
        · have := congrArg Prod.fst hacc
          simp only at this
          rw [← this, hleft, hspent]
        · have := congrArg Prod.snd hacc
          simp only at this
          exact this
    · have : tasks.val[tid.val]? = none := by simp; scalar_tac
      simp [Billed, this]

-- PROVES: REQ-BUD-002
-- PROVES: REQ-KRN-001
/-- `overdrawn` never fails, and says whether the task has a budget and
nothing left of it. -/
@[step]
theorem overdrawn_spec (tasks : Slice Task) (tid : Usize) :
    budget.overdrawn tasks tid ⦃ b => b = true ↔ Overdrawn tasks.val tid.val ⦄ := by
  unfold budget.overdrawn
  simp only []
  split
  · have hlt : tid.val < tasks.val.length := by scalar_tac
    step as ⟨entry, hentry⟩
    have hget : tasks.val[tid.val]? = some entry := by
      rw [List.getElem?_eq_getElem hlt, hentry]
    cases hb : entry.budget <;> simp [Overdrawn, Spent, hget, hb]
    scalar_tac
  · have : tasks.val[tid.val]? = none := by simp; scalar_tac
    simp [Overdrawn, this]

-- PROVES: REQ-BUD-003
-- PROVES: REQ-KRN-001
/-- `limit` never fails, and gives the time by which the kernel must be
entered again while the task runs. -/
@[step]
theorem expiry_spec (tasks : Slice Task) (tid : Usize) (now : U64) :
    budget.expiry tasks tid now ⦃ r => deadline r = Expiry tasks.val tid.val now.val ⦄ := by
  unfold budget.expiry
  simp only []
  split
  · have hlt : tid.val < tasks.val.length := by scalar_tac
    step as ⟨entry, hentry⟩
    have hget : tasks.val[tid.val]? = some entry := by
      rw [List.getElem?_eq_getElem hlt, hentry]
    cases hb : entry.budget with
    | none => simp [Expiry, expiryOf, hget, hb]
    | some allowed =>
      simp only []
      step as ⟨left, ending, hacc⟩
      step as ⟨spent, hspent⟩
      have h1 := congrArg Prod.fst hacc
      have h2 := congrArg Prod.snd hacc
      simp only at h1 h2
      split <;> simp [Expiry, expiryOf, hget, hb, ← h1, ← h2, ← hspent] <;> scalar_tac
  · have : tasks.val[tid.val]? = none := by simp; scalar_tac
    simp [Expiry, this]

-- PROVES: REQ-BUD-003
/-- With a budget and a period that are more than nothing, the time by which
the kernel must be entered again is after now, unless the task has nothing
left in a period that has not ended. So a task with something left gets to
run before the timer comes. -/
theorem expiryOf_after {now limit : Nat} {t : Task} (h : expiryOf now t = some limit)
    (hok : ∀ b, t.budget = some b → 0 < b.ticks.val ∧ 0 < b.period.val)
    (hnow : now < U64.max) : now < limit ∨ (now < t.until.val ∧ t.left.val = 0) := by
  unfold expiryOf at h
  cases hb : t.budget with
  | none => simp [hb] at h
  | some b =>
    obtain ⟨hticks, hperiod⟩ := hok b hb
    simp only [hb, Option.map_some, Option.some.injEq] at h
    subst h
    simp only [account, after]
    split <;> omega

end DeRTOS.Proofs
