import DeRTOS.Spec.Sched

/-!
# Scheduler proofs

`most_urgent` scans the task table once. The loop invariant is the
specification itself, applied to the part of the table scanned so far.
`pick_next` is `most_urgent` for the runnable tasks.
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

variable {P : Task → Prop}

/-- A task that is not looked for does not change the answer. -/
theorem MostUrgent.skip {l : List Task} {t : Task} {best : Option Nat}
    (h : MostUrgent P l best) (ht : ¬ P t) : MostUrgent P (l ++ [t]) best := by
  cases best <;> grind [MostUrgent, IsMostUrgent, getElem?_concat_eq_some]

/-- The first task found is the answer so far. -/
theorem MostUrgent.first {l : List Task} {t : Task} {n : Nat}
    (h : MostUrgent P l none) (ht : P t) (hn : l.length = n) :
    MostUrgent P (l ++ [t]) (some n) := by
  grind [MostUrgent, IsMostUrgent, getElem?_concat_eq_some]

/-- A task strictly more urgent than the answer so far replaces it. -/
theorem MostUrgent.replace {l : List Task} {t tb : Task} {b n : Nat}
    (h : MostUrgent P l (some b)) (ht : P t) (hb : l[b]? = some tb)
    (hlt : t.priority.val < tb.priority.val) (hn : l.length = n) :
    MostUrgent P (l ++ [t]) (some n) := by
  grind [MostUrgent, IsMostUrgent, getElem?_concat_eq_some]

/-- A task that is not strictly more urgent leaves the answer so far in place. -/
theorem MostUrgent.keep {l : List Task} {t tb : Task} {b : Nat}
    (h : MostUrgent P l (some b)) (hb : l[b]? = some tb)
    (hge : tb.priority.val ≤ t.priority.val) : MostUrgent P (l ++ [t]) (some b) := by
  grind [MostUrgent, IsMostUrgent, getElem?_concat_eq_some]

/-- The answer so far names a task inside the scanned part of the table. -/
theorem IsMostUrgent.lookup {l : List Task} {n b : Nat} (h : IsMostUrgent P (l.take n) b) :
    ∃ hb : b < l.length, b < n ∧ (l.take n)[b]? = some l[b] := by
  grind [IsMostUrgent]

/-- There is one most urgent task. -/
theorem MostUrgent.unique {tasks : List Task} {a b : Option Nat}
    (ha : MostUrgent P tasks a) (hb : MostUrgent P tasks b) : a = b := by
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

/-! ## The code meets the specification -/

/-- The scheduler's answer, as a plain number. -/
abbrev answer (r : Option Usize) : Option Nat := r.map (·.val)

@[step]
theorem wanted_spec (t : Task) (receiver : Option Usize) :
    sched.wanted t.state receiver ⦃ b => b = true ↔ Wanted receiver t ⦄ := by
  unfold sched.wanted
  cases receiver <;> cases hs : t.state <;> simp [Wanted, Runnable, hs]

/-- The loop of `most_urgent`. Invariant: `best` is the right answer for the
first `i` tasks. -/
theorem most_urgent_loop_spec (tasks : Slice Task) (receiver : Option Usize)
    (best : Option Usize) (i : Usize)
    (h : MostUrgent (Wanted receiver) (tasks.val.take i.val) (answer best)) :
    sched.most_urgent_loop tasks receiver best i
      ⦃ r => MostUrgent (Wanted receiver) tasks.val (answer r) ⦄ := by
  unfold sched.most_urgent_loop
  apply loop.spec_decr_nat (fun p => tasks.length - p.2.val)
    (fun p => MostUrgent (Wanted receiver) (tasks.val.take p.2.val) (answer p.1)) _ _ _ ?_ h
  rintro ⟨best, i⟩ h
  simp only [sched.most_urgent_loop.body]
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
        (h' : MostUrgent (Wanted receiver) (tasks.val.take i.val ++ [t]) (answer best')) :
        MostUrgent (Wanted receiver) (tasks.val.take i2.val) (answer best') ∧
          tasks.length - i2.val < tasks.length - i.val := by
      refine ⟨?_, by scalar_tac⟩
      rw [hi2, List.take_succ_eq_append_getElem hlt, ← ht]
      exact h'
    step as ⟨wanted, hwanted⟩
    split
    · have hwant : Wanted receiver t := hwanted.mp ‹_›
      cases best with
      | none =>
        step as ⟨i2, hi2⟩
        exact next hi2 (MostUrgent.first h hwant hlen)
      | some b =>
        obtain ⟨hb, -, hbt⟩ := IsMostUrgent.lookup h
        step as ⟨tb, htb⟩
        split
        · step as ⟨i2, hi2⟩
          exact next hi2 (MostUrgent.replace h hwant (htb ▸ hbt) (by scalar_tac) hlen)
        · step as ⟨i2, hi2⟩
          exact next hi2 (MostUrgent.keep h (htb ▸ hbt) (by scalar_tac))
    · step as ⟨i2, hi2⟩
      exact next hi2 (MostUrgent.skip h (by simp_all))

-- PROVES: REQ-KRN-001
/-- `most_urgent` never fails and returns the most urgent of the tasks that
it looks for. -/
@[step]
theorem most_urgent_spec (tasks : Slice Task) (receiver : Option Usize) :
    sched.most_urgent tasks receiver
      ⦃ r => MostUrgent (Wanted receiver) tasks.val (answer r) ⦄ := by
  apply most_urgent_loop_spec
  simp [MostUrgent]

-- PROVES: REQ-KRN-001
-- PROVES: REQ-SCHED-001
-- PROVES: REQ-SCHED-002
/-- `pick_next` never fails and returns the task that must run next. -/
@[step]
theorem pick_next_spec (tasks : Slice Task) :
    sched.pick_next tasks ⦃ r => PickNext tasks.val (answer r) ⦄ := by
  unfold sched.pick_next
  exact most_urgent_spec tasks none

end DeRTOS.Proofs
