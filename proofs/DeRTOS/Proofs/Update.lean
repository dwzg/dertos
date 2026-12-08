import DeRTOS.Spec.Update

/-!
# Update proofs

`start` has no loop: it is a handful of comparisons. Each of its helpers is
first shown to compute a plain statement, and `start` is then followed
through its cases.
-/

open Aeneas Aeneas.Std Result
open dertos_core dertos_core.update

namespace DeRTOS.Proofs.Update

open DeRTOS.Spec.Update

theorem holds_eq (system : Option U32) (version : U32) :
    update.holds system version = ok (decide (system = some version)) := by
  unfold update.holds
  cases system <;> simp

theorem may_eq (system : Option U32) (least : U32) :
    update.may system least = ok (decide (∃ v, system = some v ∧ least.val ≤ v.val)) := by
  unfold update.may
  cases system <;> simp

/-- What may start of a place: its system, if it is not older than
`least`. -/
def allowed (system : Option U32) (least : U32) : Option U32 :=
  if ∃ v, system = some v ∧ least.val ≤ v.val then system else none

theorem allowed_eq (system : Option U32) (least : U32) :
    update.allowed system least = ok (allowed system least) := by
  unfold update.allowed
  by_cases h : ∃ v, system = some v ∧ least.val ≤ v.val <;> simp [may_eq, h, allowed]

theorem allowed_some {system : Option U32} {least v : U32} :
    allowed system least = some v ↔ system = some v ∧ least.val ≤ v.val := by
  unfold allowed
  split
  · rename_i h
    obtain ⟨w, hw, hle⟩ := h
    subst hw
    constructor
    · intro heq
      cases heq
      exact ⟨rfl, hle⟩
    · intro ⟨heq, _⟩
      exact heq
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    intro ⟨heq, hle⟩
    exact h ⟨v, heq, hle⟩

theorem allowed_none {system : Option U32} {least : U32} :
    allowed system least = none ↔ ∀ v, system = some v → v.val < least.val := by
  unfold allowed
  split
  · rename_i h
    obtain ⟨w, hw, hle⟩ := h
    subst hw
    simp only [reduceCtorEq, false_iff]
    intro hall
    have := hall w rfl
    omega
  · rename_i h
    simp only [true_iff]
    intro v hv
    by_contra hlt
    exact h ⟨v, hv, by omega⟩

/-- The newer of the systems that may start, settled on. -/
def newestOf (a b : Option U32) (least : U32) : Start :=
  match a, b with
  | none, none => { kept := { least, trial := 0#u32 }, slot := none }
  | none, some y => { kept := { least := y, trial := 0#u32 }, slot := some .Second }
  | some x, none => { kept := { least := x, trial := 0#u32 }, slot := some .First }
  | some x, some y =>
    if x.val < y.val then { kept := { least := y, trial := 0#u32 }, slot := some .Second }
    else { kept := { least := x, trial := 0#u32 }, slot := some .First }

theorem newest_eq (a b : Option U32) (least : U32) :
    update.newest a b least = ok (newestOf a b least) := by
  unfold update.newest update.settled newestOf
  cases a <;> cases b <;> simp
  split <;> simp_all

theorem went_well_eq (kept : Kept) (said : Said) (first second : Option U32) :
    update.went_well kept said first second =
      ok (decide (kept.least.val < kept.trial.val ∧ said.good = kept.trial ∧
        (first = some kept.trial ∨ second = some kept.trial))) := by
  unfold update.went_well
  by_cases h1 : kept.least.val < kept.trial.val <;>
  by_cases h2 : said.good = kept.trial <;>
  by_cases h3 : first = some kept.trial <;>
  simp [holds_eq, h1, h2, h3]

theorem asked_eq (system : Option U32) (said : Said) (least : U32) :
    update.asked system said least =
      ok (decide (least.val < said.wanted.val ∧ system = some said.wanted)) := by
  unfold update.asked
  by_cases h : least.val < said.wanted.val <;> simp [holds_eq, h]

/-- The decision of `start`, as one expression. -/
def decision (kept : Kept) (said : Said) (first second : Option U32) : Start :=
  let least :=
    if kept.least.val < kept.trial.val ∧ said.good = kept.trial ∧
        (first = some kept.trial ∨ second = some kept.trial)
    then kept.trial else kept.least
  let a := allowed first least
  let b := allowed second least
  if least.val < said.wanted.val ∧ a = some said.wanted then
    { kept := { least, trial := said.wanted }, slot := some .First }
  else if least.val < said.wanted.val ∧ b = some said.wanted then
    { kept := { least, trial := said.wanted }, slot := some .Second }
  else if a = some least then { kept := { least, trial := 0#u32 }, slot := some .First }
  else if b = some least then { kept := { least, trial := 0#u32 }, slot := some .Second }
  else newestOf a b least

theorem start_eq (kept : Kept) (said : Said) (first second : Option U32) :
    update.start kept said first second = ok (decision kept said first second) := by
  simp only [update.start, update.settled, went_well_eq, asked_eq, holds_eq, allowed_eq,
    newest_eq, decision]
  by_cases h : kept.least.val < kept.trial.val ∧ said.good = kept.trial ∧
      (first = some kept.trial ∨ second = some kept.trial)
  all_goals simp [h]
  all_goals split_ifs <;> rfl

/-! ## What the decision is, case by case -/

/-- What `newestOf` gives for the systems that may start: none if both
places hold nothing that may start, and otherwise the newer of them, the
first if they are of one version. -/
theorem newestOf_cases (first second : Option U32) (least : U32) :
    let r := newestOf (allowed first least) (allowed second least) least
    ((∀ v, first = some v → v.val < least.val) ∧ (∀ v, second = some v → v.val < least.val) ∧
        r = { kept := { least, trial := 0#u32 }, slot := none }) ∨
      (∃ v, first = some v ∧ least.val ≤ v.val ∧ (∀ u, second = some u → u.val ≤ v.val) ∧
        r = { kept := { least := v, trial := 0#u32 }, slot := some .First }) ∨
      (∃ v, second = some v ∧ least.val ≤ v.val ∧ (∀ u, first = some u → u.val < v.val) ∧
        r = { kept := { least := v, trial := 0#u32 }, slot := some .Second }) := by
  intro r
  rcases ha : allowed first least with _ | x <;> rcases hb : allowed second least with _ | y
  · exact .inl ⟨allowed_none.mp ha, allowed_none.mp hb, by simp [r, ha, hb, newestOf]⟩
  · obtain ⟨h1, h2⟩ := allowed_some.mp hb
    refine .inr (.inr ⟨y, h1, h2, ?_, by simp [r, ha, hb, newestOf]⟩)
    intro u hu
    have := allowed_none.mp ha u hu
    omega
  · obtain ⟨h1, h2⟩ := allowed_some.mp ha
    refine .inr (.inl ⟨x, h1, h2, ?_, by simp [r, ha, hb, newestOf]⟩)
    intro u hu
    have := allowed_none.mp hb u hu
    omega
  · obtain ⟨h1, h2⟩ := allowed_some.mp ha
    obtain ⟨h3, h4⟩ := allowed_some.mp hb
    by_cases hlt : x.val < y.val
    · refine .inr (.inr ⟨y, h3, h4, ?_, by simp [r, ha, hb, newestOf, hlt]⟩)
      intro u hu
      obtain rfl : x = u := Option.some.inj (h1.symm.trans hu)
      exact hlt
    · refine .inr (.inl ⟨x, h1, h2, ?_, by simp [r, ha, hb, newestOf, hlt]⟩)
      intro u hu
      obtain rfl : y = u := Option.some.inj (h3.symm.trans hu)
      omega

/-- The cases of the decision. `least` is the oldest version that may start
once a trial is over. -/
theorem decision_cases (kept : Kept) (said : Said) (first second : Option U32) :
    let r := decision kept said first second
    ∃ least : U32, TrialOver kept said first second least ∧
      ((least.val < said.wanted.val ∧ first = some said.wanted ∧
          r = { kept := { least, trial := said.wanted }, slot := some .First }) ∨
        (least.val < said.wanted.val ∧ second = some said.wanted ∧
          r = { kept := { least, trial := said.wanted }, slot := some .Second }) ∨
        (¬ (least.val < said.wanted.val ∧ There first second said.wanted) ∧
          ((first = some least ∧
              r = { kept := { least, trial := 0#u32 }, slot := some .First }) ∨
            (second = some least ∧
              r = { kept := { least, trial := 0#u32 }, slot := some .Second }) ∨
            (¬ There first second least ∧
              r = newestOf (allowed first least) (allowed second least) least)))) := by
  intro r
  have key : ∀ least : U32,
      r = (if least.val < said.wanted.val ∧ allowed first least = some said.wanted then
          { kept := { least, trial := said.wanted }, slot := some .First }
        else if least.val < said.wanted.val ∧ allowed second least = some said.wanted then
          { kept := { least, trial := said.wanted }, slot := some .Second }
        else if allowed first least = some least then
          { kept := { least, trial := 0#u32 }, slot := some .First }
        else if allowed second least = some least then
          { kept := { least, trial := 0#u32 }, slot := some .Second }
        else newestOf (allowed first least) (allowed second least) least) →
      (least.val < said.wanted.val ∧ first = some said.wanted ∧
          r = { kept := { least, trial := said.wanted }, slot := some .First }) ∨
        (least.val < said.wanted.val ∧ second = some said.wanted ∧
          r = { kept := { least, trial := said.wanted }, slot := some .Second }) ∨
        (¬ (least.val < said.wanted.val ∧ There first second said.wanted) ∧
          ((first = some least ∧
              r = { kept := { least, trial := 0#u32 }, slot := some .First }) ∨
            (second = some least ∧
              r = { kept := { least, trial := 0#u32 }, slot := some .Second }) ∨
            (¬ There first second least ∧
              r = newestOf (allowed first least) (allowed second least) least))) := by
    intro least hr
    simp only [allowed_some] at hr
    split_ifs at hr with h1 h2 h3 h4
    · exact .inl ⟨h1.1, h1.2.1, hr⟩
    · exact .inr (.inl ⟨h2.1, h2.2.1, hr⟩)
    · refine .inr (.inr ⟨?_, .inl ⟨h3.1, hr⟩⟩)
      rintro ⟨hlt, hf | hs⟩
      · exact h1 ⟨hlt, hf, by omega⟩
      · exact h2 ⟨hlt, hs, by omega⟩
    · refine .inr (.inr ⟨?_, .inr (.inl ⟨h4.1, hr⟩)⟩)
      rintro ⟨hlt, hf | hs⟩
      · exact h1 ⟨hlt, hf, by omega⟩
      · exact h2 ⟨hlt, hs, by omega⟩
    · refine .inr (.inr ⟨?_, .inr (.inr ⟨?_, hr⟩)⟩)
      · rintro ⟨hlt, hf | hs⟩
        · exact h1 ⟨hlt, hf, by omega⟩
        · exact h2 ⟨hlt, hs, by omega⟩
      · rintro (hf | hs)
        · exact h3 ⟨hf, le_refl _⟩
        · exact h4 ⟨hs, le_refl _⟩
  by_cases hw : WentWell kept said first second
  · refine ⟨kept.trial, .inl ⟨hw, rfl⟩, key _ ?_⟩
    have hw' := hw
    simp only [WentWell, There] at hw'
    simp only [r, decision, hw', and_self, ite_true]
  · refine ⟨kept.least, .inr ⟨hw, rfl⟩, key _ ?_⟩
    have hw' := hw
    simp only [WentWell, There] at hw'
    simp only [r, decision, hw', ite_false]

/-! ## What the decision promises -/

/-- Everything that the specification asks of a start holds of the
decision. -/
theorem decision_spec (kept : Kept) (said : Said) (first second : Option U32) :
    let r := decision kept said first second
    Sound first second r ∧ NoWayBack kept first second r ∧ Starts kept first second r ∧
      OnTrial said first second r ∧ Tried kept said first second r ∧
      Stays kept said first second r ∧ Newest kept said first second r := by
  intro r
  obtain ⟨least, hl, hc⟩ := decision_cases kept said first second
  -- There is one oldest version that may start once the trial is over.
  have hsame : ∀ l, TrialOver kept said first second l → l = least := by
    intro l hl'
    rcases hl with ⟨hw, rfl⟩ | ⟨hn, rfl⟩ <;> rcases hl' with ⟨hw', rfl⟩ | ⟨hn', rfl⟩
    · rfl
    · exact absurd hw hn'
    · exact absurd hw' hn
    · rfl
  -- The oldest version that may start has not fallen, and a system of it
  -- is there if it has risen.
  have hle : kept.least.val ≤ least.val := by
    rcases hl with ⟨hw, rfl⟩ | ⟨_, rfl⟩
    · exact Nat.le_of_lt hw.1
    · exact le_refl _
  have hthere : least = kept.least ∨ There first second least := by
    rcases hl with ⟨hw, rfl⟩ | ⟨_, rfl⟩
    · exact .inr hw.2.2
    · exact .inl rfl
  have hwell : WentWell kept said first second → least = kept.trial := by
    intro hw
    rcases hl with ⟨_, h⟩ | ⟨hn, _⟩
    · exact h
    · exact absurd hw hn
  have hnot : ¬ WentWell kept said first second → least = kept.least := by
    intro hn
    rcases hl with ⟨hw, _⟩ | ⟨_, h⟩
    · exact absurd hw hn
    · exact h
  rcases hc with ⟨hlt, hf, hr⟩ | ⟨hlt, hs, hr⟩ | ⟨hno, hrest⟩
  · -- The system in the first place is on trial.
    have hr' : r = _ := hr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s hslot
      simp only [hr'] at hslot ⊢
      cases hslot
      exact ⟨said.wanted, hf, Nat.le_of_lt hlt⟩
    · simp only [NoWayBack, hr']
      exact ⟨hle, hthere⟩
    · intro _
      simp [hr']
    · rw [hr']
      intro _
      exact ⟨rfl, hlt, .First, rfl, hf⟩
    · intro l hl' _
      obtain rfl := hsame l hl'
      rw [hr']
      exact ⟨rfl, .First, rfl, hf⟩
    · intro l hl' hask _
      obtain rfl := hsame l hl'
      exact absurd ⟨hlt, .inl hf⟩ hask
    · intro l hl' hask _
      obtain rfl := hsame l hl'
      exact absurd ⟨hlt, .inl hf⟩ hask
  · -- The system in the second place is on trial.
    have hr' : r = _ := hr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s hslot
      simp only [hr'] at hslot ⊢
      cases hslot
      exact ⟨said.wanted, hs, Nat.le_of_lt hlt⟩
    · simp only [NoWayBack, hr']
      exact ⟨hle, hthere⟩
    · intro _
      simp [hr']
    · rw [hr']
      intro _
      exact ⟨rfl, hlt, .Second, rfl, hs⟩
    · intro l hl' _
      obtain rfl := hsame l hl'
      rw [hr']
      exact ⟨rfl, .Second, rfl, hs⟩
    · intro l hl' hask _
      obtain rfl := hsame l hl'
      exact absurd ⟨hlt, .inr hs⟩ hask
    · intro l hl' hask _
      obtain rfl := hsame l hl'
      exact absurd ⟨hlt, .inr hs⟩ hask
  · rcases hrest with ⟨hf, hr⟩ | ⟨hs, hr⟩ | ⟨hgone, hr⟩
    · -- The system that was settled on is in the first place.
      have hr' : r = _ := hr
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro s hslot
        simp only [hr'] at hslot ⊢
        cases hslot
        exact ⟨least, hf, le_refl _⟩
      · simp only [NoWayBack, hr']
        exact ⟨hle, hthere⟩
      · intro _
        simp [hr']
      · intro h
        simp [hr'] at h
      · intro l hl' hask
        obtain rfl := hsame l hl'
        exact absurd hask hno
      · intro l hl' _ _
        obtain rfl := hsame l hl'
        rw [hr']
        exact ⟨rfl, .First, rfl, hf⟩
      · intro l hl' _ hgone
        obtain rfl := hsame l hl'
        exact absurd (.inl hf) hgone
    · -- It is in the second place.
      have hr' : r = _ := hr
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro s hslot
        simp only [hr'] at hslot ⊢
        cases hslot
        exact ⟨least, hs, le_refl _⟩
      · simp only [NoWayBack, hr']
        exact ⟨hle, hthere⟩
      · intro _
        simp [hr']
      · intro h
        simp [hr'] at h
      · intro l hl' hask
        obtain rfl := hsame l hl'
        exact absurd hask hno
      · intro l hl' _ _
        obtain rfl := hsame l hl'
        rw [hr']
        exact ⟨rfl, .Second, rfl, hs⟩
      · intro l hl' _ hgone
        obtain rfl := hsame l hl'
        exact absurd (.inr hs) hgone
    · -- It is gone, or there never was one: the newer of what may start.
      have hr' : r = _ := hr
      -- A trial that went well leaves its system there.
      have hnw : ¬ WentWell kept said first second := by
        intro hw
        rw [hwell hw] at hgone
        exact hgone hw.2.2
      obtain rfl := hnot hnw
      rcases newestOf_cases first second kept.least with ⟨hf, hs, hn⟩ |
        ⟨v, hv, hlv, hmax, hn⟩ | ⟨v, hv, hlv, hmax, hn⟩
      · -- Nothing may start.
        rw [hn] at hr'
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro s hslot
          simp [hr'] at hslot
        · rw [hr']
          exact ⟨le_refl _, .inl rfl⟩
        · rintro ⟨v, hv | hv, hlv⟩
          · have := hf v hv
            omega
          · have := hs v hv
            omega
        · intro h
          simp [hr'] at h
        · intro l hl' hask
          obtain rfl := hsame l hl'
          exact absurd hask hno
        · intro l hl' _ hth
          obtain rfl := hsame l hl'
          exact absurd hth hgone
        · intro l hl' _ _
          obtain rfl := hsame l hl'
          rw [hr']
          refine ⟨rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
          rintro ⟨u, hu | hu, hlu⟩
          · have := hf u hu
            omega
          · have := hs u hu
            omega
      · -- The system in the first place.
        rw [hn] at hr'
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro s hslot
          simp only [hr'] at hslot ⊢
          cases hslot
          exact ⟨v, hv, le_refl _⟩
        · simp only [NoWayBack, hr']
          exact ⟨by omega, .inr (.inl hv)⟩
        · intro _
          simp [hr']
        · intro h
          simp [hr'] at h
        · intro l hl' hask
          obtain rfl := hsame l hl'
          exact absurd hask hno
        · intro l hl' _ hth
          obtain rfl := hsame l hl'
          exact absurd hth hgone
        · intro l hl' _ _
          obtain rfl := hsame l hl'
          rw [hr']
          refine ⟨rfl, fun hnone => absurd ⟨v, .inl hv, hlv⟩ hnone, fun _ => ?_⟩
          refine ⟨.First, v, rfl, hv, rfl, ?_, fun _ => rfl⟩
          rintro u (hu | hu)
          · obtain rfl : v = u := Option.some.inj (hv.symm.trans hu)
            exact le_refl _
          · exact hmax u hu
      · -- The system in the second place.
        rw [hn] at hr'
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro s hslot
          simp only [hr'] at hslot ⊢
          cases hslot
          exact ⟨v, hv, le_refl _⟩
        · simp only [NoWayBack, hr']
          exact ⟨by omega, .inr (.inr hv)⟩
        · intro _
          simp [hr']
        · intro h
          simp [hr'] at h
        · intro l hl' hask
          obtain rfl := hsame l hl'
          exact absurd hask hno
        · intro l hl' _ hth
          obtain rfl := hsame l hl'
          exact absurd hth hgone
        · intro l hl' _ _
          obtain rfl := hsame l hl'
          rw [hr']
          refine ⟨rfl, fun hnone => absurd ⟨v, .inr hv, hlv⟩ hnone, fun _ => ?_⟩
          refine ⟨.Second, v, rfl, hv, rfl, ?_, fun hfirst => ?_⟩
          · rintro u (hu | hu)
            · exact Nat.le_of_lt (hmax u hu)
            · obtain rfl : v = u := Option.some.inj (hv.symm.trans hu)
              exact le_refl _
          · have := hmax v hfirst
            omega

-- PROVES: REQ-UPD-001
-- PROVES: REQ-UPD-002
-- PROVES: REQ-UPD-003
-- PROVES: REQ-UPD-004
-- PROVES: REQ-KRN-001
/-- `start` never fails, and what it decides is sound, leaves no way back
and starts a system while one may start. A system is on trial only if it
was asked for, and in each of the three cases that there are, a system
asked for, the settled system there, and neither, the decision is the one
that the specification names. -/
@[step]
theorem start_spec (kept : Kept) (said : Said) (first second : Option U32) :
    update.start kept said first second ⦃ r =>
      Sound first second r ∧ NoWayBack kept first second r ∧ Starts kept first second r ∧
        OnTrial said first second r ∧ Tried kept said first second r ∧
        Stays kept said first second r ∧ Newest kept said first second r ⦄ := by
  rw [start_eq]
  simpa using decision_spec kept said first second

-- PROVES: REQ-UPD-003
/-- The place that a system was started from holds a system that may start
at the next start too. So the next start starts a system, whatever the
system that ran has said and whatever has become of the other place, which
that system may have written. -/
theorem start_lasts (kept : Kept) (said said' : Said)
    (first second first' second' : Option U32) :
    update.start kept said first second ⦃ r =>
      ∀ s, r.slot = some s → inSlot first' second' s = inSlot first second s →
        update.start r.kept said' first' second' ⦃ r' => r'.slot ≠ none ⦄ ⦄ := by
  rw [start_eq]
  suffices h : ∀ s, (decision kept said first second).slot = some s →
      inSlot first' second' s = inSlot first second s →
        (decision (decision kept said first second).kept said' first' second').slot ≠ none by
    simpa [start_eq] using h
  intro s hslot hsame
  obtain ⟨hsound, _⟩ := decision_spec kept said first second
  obtain ⟨v, hv, hle⟩ := hsound s hslot
  obtain ⟨_, _, hstarts, _⟩ :=
    decision_spec (decision kept said first second).kept said' first' second'
  refine hstarts ⟨v, ?_, hle⟩
  rw [← hsame] at hv
  cases s
  · exact .inl hv
  · exact .inr hv

end DeRTOS.Proofs.Update
