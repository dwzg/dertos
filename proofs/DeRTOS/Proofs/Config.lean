import DeRTOS.Spec.Config
import DeRTOS.Proofs.Lists

/-!
# Configuration proofs

The validator is a conjunction of conditions, each checked by a loop over a
table. Every function is shown to return `true` exactly when its condition
in the specification holds.
-/

open Aeneas Aeneas.Std Result ControlFlow
open dertos_core dertos_core.config

namespace DeRTOS.Proofs

open DeRTOS.Spec

/-- `limit` is the first address past the region, and cannot overflow. -/
@[step]
theorem limit_spec (r : Region) :
    config.limit r ⦃ v => v.val = r.base.val + r.size.val ⦄ := by
  unfold config.limit
  step*

@[step]
theorem overlap_spec (a b : Region) :
    config.overlap a b ⦃ r => r = true ↔ Overlap a b ⦄ := by
  unfold config.overlap
  step*
  all_goals simp_all [Overlap]

@[step]
theorem same_owner_spec (a b : Owner) :
    config.same_owner a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold config.same_owner
  cases a <;> cases b <;> simp

@[step]
theorem criticality_spec (tasks : Slice TaskConfig) (tid : Usize) :
    config.criticality tasks tid ⦃ c => c.val = criticalityOf tasks.val tid.val ⦄ := by
  unfold config.criticality
  simp only []
  split
  · have hlt : tid.val < tasks.val.length := by scalar_tac
    step as ⟨entry, hentry⟩
    simp [criticalityOf, List.getElem?_eq_getElem hlt, hentry]
  · have : tasks.val[tid.val]? = none := by simp; scalar_tac
    simp [criticalityOf, this]

@[step]
theorem may_overlap_spec (tasks : Slice TaskConfig) (a b : Region) :
    config.may_overlap tasks a b ⦃ r => r = true ↔ MayOverlap tasks.val a b ⦄ := by
  unfold config.may_overlap
  cases ha : a.owner <;> simp only []
  · simp [MayOverlap, ownerTask, ha]
  · cases hb : b.owner <;> simp only []
    · simp [MayOverlap, ownerTask, ha, hb]
    · cases hacc : a.access <;> simp only []
      · cases hsa : a.shared <;> cases hsb : b.shared <;> simp [MayOverlap, ownerTask, ha, hb, hacc, hsa, hsb]
      · step as ⟨ca, hca⟩
        step as ⟨cb, hcb⟩
        cases hsa : a.shared <;> cases hsb : b.shared <;>
          simp [MayOverlap, ownerTask, ha, hb, hacc, hsa, hsb, ← hca, ← hcb]
      · cases hsa : a.shared <;> cases hsb : b.shared <;> simp [MayOverlap, ownerTask, ha, hb, hacc, hsa, hsb]

@[step]
theorem injects_spec (a b : Region) :
    config.injects a b ⦃ r => r = true ↔ Injects a b ⦄ := by
  unfold config.injects
  cases ha : a.access <;> simp only []
  · simp [Injects, ha]
  · cases hb : b.access <;> simp only []
    · simp [Injects, ha, hb]
    · simp [Injects, ha, hb]
    · step as ⟨over, hover⟩
      simp [Injects, ha, hb, hover]
  · simp [Injects, ha]

@[step]
theorem apart_spec (tasks : Slice TaskConfig) (a b : Region) :
    config.apart tasks a b ⦃ r => r = true ↔ Apart tasks.val a b ⦄ := by
  unfold config.apart
  step as ⟨inj, hinj⟩
  split
  · simp_all [Apart]
  · step as ⟨same, hsame⟩
    split
    · simp_all [Apart]
    · step as ⟨over, hover⟩
      split
      · step as ⟨may, hmay⟩
        simp_all [Apart]
      · simp_all [Apart]

/-! ## Loops that check a condition for every entry of a table -/

/-- The loop of `apart_from_all`. Invariant: `ok1` says whether `a` leaves
the first `i` regions undisturbed. -/
theorem apart_from_all_loop_spec (tasks : Slice TaskConfig) (regions : Slice Region)
    (a : Region) (ok1 : Bool) (i : Usize)
    (h : ok1 = true ↔ ∀ b ∈ regions.val.take i.val, Apart tasks.val a b) :
    config.apart_from_all_loop tasks regions a ok1 i
      ⦃ r => r = true ↔ ∀ b ∈ regions.val, Apart tasks.val a b ⦄ := by
  unfold config.apart_from_all_loop
  apply loop.spec_decr_nat (fun p => regions.length - p.2.val)
    (fun p => p.1 = true ↔ ∀ b ∈ regions.val.take p.2.val, Apart tasks.val a b) _ _ _ ?_ h
  rintro ⟨ok1, i⟩ h
  simp only [config.apart_from_all_loop.body]
  simp only at h
  split
  case isFalse =>
    have : regions.val.take i.val = regions.val := List.take_of_length_le (by scalar_tac)
    simp_all
  case isTrue =>
    have hlt : i.val < regions.val.length := by scalar_tac
    step as ⟨r, hr⟩
    step as ⟨b, hb⟩
    split <;> step as ⟨i2, hi2⟩ <;>
      refine ⟨?_, by scalar_tac⟩ <;>
      simp_all [forall_take_succ hlt]

@[step]
theorem apart_from_all_spec (tasks : Slice TaskConfig) (regions : Slice Region) (a : Region) :
    config.apart_from_all tasks regions a
      ⦃ r => r = true ↔ ∀ b ∈ regions.val, Apart tasks.val a b ⦄ := by
  unfold config.apart_from_all
  apply apart_from_all_loop_spec
  simp

/-- The same for a condition that depends on the position in the table. -/
theorem forall_lt_succ {α : Type} {Q : Nat → α → Prop} {l : List α} {i : Nat}
    (hlt : i < l.length) :
    (∀ t x, t ≤ i → l[t]? = some x → Q t x) ↔
      (∀ t x, t < i → l[t]? = some x → Q t x) ∧ Q i l[i] := by
  constructor
  · intro h
    exact ⟨fun t x ht hx => h t x (by omega) hx, h i l[i] (by omega) (List.getElem?_eq_getElem hlt)⟩
  · rintro ⟨h1, h2⟩ t x ht hx
    rcases Nat.lt_or_eq_of_le ht with ht | rfl
    · exact h1 t x ht hx
    · rw [List.getElem?_eq_getElem hlt] at hx
      cases hx
      exact h2

/-! ## Regions -/

@[step]
theorem owned_spec (tasks : Slice TaskConfig) (owner : Owner) (shared : Bool) :
    config.owned tasks owner shared ⦃ r => r = true ↔
      match owner with
      | .Kernel => shared = false
      | .Task tid => tid.val < tasks.val.length ⦄ := by
  unfold config.owned
  cases owner <;> simp

@[step]
theorem well_formed_spec (tasks : Slice TaskConfig) (region : Region) :
    config.well_formed tasks region ⦃ r => r = true ↔ WellFormed tasks.val region ⦄ := by
  unfold config.well_formed
  split
  · step as ⟨l, hl⟩
    split
    · step as ⟨o, ho⟩
      simp_all [WellFormed, config.ADDRESS_SPACE]
      exact Iff.rfl
    · simp_all [WellFormed, config.ADDRESS_SPACE]
  · simp_all [WellFormed]

/-- What `regions_valid` checks for one region. -/
abbrev RegionOk (tasks : List TaskConfig) (regions : List Region) (r : Region) : Prop :=
  WellFormed tasks r ∧ ∀ b ∈ regions, Apart tasks r b

/-- The loop of `regions_valid`. Invariant: `ok1` says whether the first `i`
regions are in order. -/
theorem regions_valid_loop_spec (tasks : Slice TaskConfig) (regions : Slice Region)
    (ok1 : Bool) (i : Usize)
    (h : ok1 = true ↔ ∀ r ∈ regions.val.take i.val, RegionOk tasks.val regions.val r) :
    config.regions_valid_loop tasks regions ok1 i
      ⦃ r => r = true ↔ ∀ r ∈ regions.val, RegionOk tasks.val regions.val r ⦄ := by
  unfold config.regions_valid_loop
  apply loop.spec_decr_nat (fun p => regions.length - p.2.val)
    (fun p => p.1 = true ↔ ∀ r ∈ regions.val.take p.2.val, RegionOk tasks.val regions.val r)
    _ _ _ ?_ h
  rintro ⟨ok1, i⟩ h
  simp only [config.regions_valid_loop.body]
  simp only at h
  split
  case isFalse =>
    have : regions.val.take i.val = regions.val := List.take_of_length_le (by scalar_tac)
    simp_all
  case isTrue =>
    have hlt : i.val < regions.val.length := by scalar_tac
    step as ⟨r, hr⟩
    step as ⟨b, hb⟩
    split
    · step as ⟨b1, hb1⟩
      split <;> step as ⟨i2, hi2⟩ <;>
        refine ⟨?_, by scalar_tac⟩ <;>
        simp_all [forall_take_succ hlt, RegionOk]
    · step as ⟨i2, hi2⟩
      refine ⟨?_, by scalar_tac⟩
      simp_all [forall_take_succ hlt, RegionOk]

-- PROVES: REQ-KRN-001
/-- `regions_valid` never fails, and says whether every region is in order. -/
@[step]
theorem regions_valid_spec (tasks : Slice TaskConfig) (regions : Slice Region) :
    config.regions_valid tasks regions
      ⦃ r => r = true ↔ ∀ r ∈ regions.val, RegionOk tasks.val regions.val r ⦄ := by
  unfold config.regions_valid
  apply regions_valid_loop_spec
  simp

/-! ## Tasks -/

/-- A region belongs to task `tid` exactly if its owner is that task. -/
theorem ownerTask_eq_some (o : Owner) (tid : Usize) :
    ownerTask o = some tid.val ↔ o = .Task tid := by
  cases o <;> simp [ownerTask]
  scalar_tac

@[step]
theorem stack_valid_spec (regions : Slice Region) (tid : Usize) (entry : TaskConfig) :
    config.stack_valid regions tid entry ⦃ r => r = true ↔ HasStack regions.val tid.val entry ⦄ := by
  unfold config.stack_valid
  simp only []
  split
  · have hlt : entry.stack.val < regions.val.length := by scalar_tac
    step as ⟨stack, hstack⟩
    have hget : regions.val[entry.stack.val]? = some stack := by
      rw [List.getElem?_eq_getElem hlt, hstack]
    cases hacc : stack.access <;> simp only [] <;> step as ⟨b, hb⟩ <;>
      cases hs : stack.shared <;> cases b <;>
      simp_all [HasStack, ownerTask_eq_some]
  · have : regions.val[entry.stack.val]? = none := by simp; scalar_tac
    simp [HasStack, this]

/-- The loop of `yields_to_all`. Invariant: `ok1` says whether `a` yields to
the first `i` tasks. -/
theorem yields_to_all_loop_spec (tasks : Slice TaskConfig) (a : TaskConfig)
    (ok1 : Bool) (i : Usize)
    (h : ok1 = true ↔ ∀ b ∈ tasks.val.take i.val, Yields a b) :
    config.yields_to_all_loop tasks a ok1 i ⦃ r => r = true ↔ ∀ b ∈ tasks.val, Yields a b ⦄ := by
  unfold config.yields_to_all_loop
  apply loop.spec_decr_nat (fun p => tasks.length - p.2.val)
    (fun p => p.1 = true ↔ ∀ b ∈ tasks.val.take p.2.val, Yields a b) _ _ _ ?_ h
  rintro ⟨ok1, i⟩ h
  simp only [config.yields_to_all_loop.body]
  simp only at h
  split
  case isFalse =>
    have : tasks.val.take i.val = tasks.val := List.take_of_length_le (by scalar_tac)
    simp_all
  case isTrue =>
    have hlt : i.val < tasks.val.length := by scalar_tac
    step as ⟨b, hb⟩
    split <;> (try split) <;> step as ⟨i2, hi2⟩ <;>
      refine ⟨?_, by scalar_tac⟩ <;>
      simp_all [forall_take_succ hlt, Yields]

@[step]
theorem yields_to_all_spec (tasks : Slice TaskConfig) (a : TaskConfig) :
    config.yields_to_all tasks a ⦃ r => r = true ↔ ∀ b ∈ tasks.val, Yields a b ⦄ := by
  unfold config.yields_to_all
  apply yields_to_all_loop_spec
  simp

/-- The loop of `most_critical`. Invariant: `ok1` says whether none of the
first `i` tasks is more critical than `level`. -/
theorem most_critical_loop_spec (tasks : Slice TaskConfig) (level : U8)
    (ok1 : Bool) (i : Usize)
    (h : ok1 = true ↔ ∀ b ∈ tasks.val.take i.val, b.criticality.val ≤ level.val) :
    config.most_critical_loop tasks level ok1 i
      ⦃ r => r = true ↔ ∀ b ∈ tasks.val, b.criticality.val ≤ level.val ⦄ := by
  unfold config.most_critical_loop
  apply loop.spec_decr_nat (fun p => tasks.length - p.2.val)
    (fun p => p.1 = true ↔ ∀ b ∈ tasks.val.take p.2.val, b.criticality.val ≤ level.val)
    _ _ _ ?_ h
  rintro ⟨ok1, i⟩ h
  simp only [config.most_critical_loop.body]
  simp only at h
  split
  case isFalse =>
    have : tasks.val.take i.val = tasks.val := List.take_of_length_le (by scalar_tac)
    simp_all
  case isTrue =>
    have hlt : i.val < tasks.val.length := by scalar_tac
    step as ⟨b, hb⟩
    split <;> step as ⟨i2, hi2⟩ <;>
      refine ⟨?_, by scalar_tac⟩ <;>
      simp_all [forall_take_succ hlt]

@[step]
theorem most_critical_spec (tasks : Slice TaskConfig) (level : U8) :
    config.most_critical tasks level
      ⦃ r => r = true ↔ ∀ b ∈ tasks.val, b.criticality.val ≤ level.val ⦄ := by
  unfold config.most_critical
  apply most_critical_loop_spec
  simp

@[step]
theorem fault_valid_spec (tasks : Slice TaskConfig) (entry : TaskConfig) :
    config.fault_valid tasks entry ⦃ r => r = true ↔ FaultOk tasks.val entry ⦄ := by
  unfold config.fault_valid
  cases hp : entry.on_fault <;> simp only []
  · simp [FaultOk, hp]
  · step as ⟨b, hb⟩
    simp [FaultOk, hp, hb]
  · rename_i supervisor bits
    split
    · have hlt : supervisor.val < tasks.val.length := by scalar_tac
      step as ⟨s, hs⟩
      have hget : tasks.val[supervisor.val]? = some s := by
        rw [List.getElem?_eq_getElem hlt, hs]
      simp [FaultOk, hp, hget]
    · have : tasks.val[supervisor.val]? = none := by simp; scalar_tac
      simp [FaultOk, hp, this]

@[step]
theorem budget_valid_spec (entry : TaskConfig) :
    config.budget_valid entry ⦃ r => r = true ↔ BudgetOk entry ⦄ := by
  unfold config.budget_valid
  cases hb : entry.budget <;> simp only []
  · simp [BudgetOk, hb]
  · split <;> simp [BudgetOk, hb] <;> scalar_tac

/-- What `tasks_valid` checks for the task at position `tid`. -/
abbrev TaskOk (tasks : List TaskConfig) (regions : List Region) (tid : Nat)
    (entry : TaskConfig) : Prop :=
  HasStack regions tid entry ∧ (∀ b ∈ tasks, Yields entry b) ∧ FaultOk tasks entry ∧
    BudgetOk entry

/-- The loop of `tasks_valid`. Invariant: `ok1` says whether the first `i`
tasks are in order. -/
theorem tasks_valid_loop_spec (tasks : Slice TaskConfig) (regions : Slice Region)
    (ok1 : Bool) (i : Usize)
    (h : ok1 = true ↔ ∀ t x, t < i.val → tasks.val[t]? = some x →
      TaskOk tasks.val regions.val t x) :
    config.tasks_valid_loop tasks regions ok1 i
      ⦃ r => r = true ↔ ∀ t x, tasks.val[t]? = some x → TaskOk tasks.val regions.val t x ⦄ := by
  unfold config.tasks_valid_loop
  apply loop.spec_decr_nat (fun p => tasks.length - p.2.val)
    (fun p => p.1 = true ↔ ∀ t x, t < p.2.val → tasks.val[t]? = some x →
      TaskOk tasks.val regions.val t x) _ _ _ ?_ h
  rintro ⟨ok1, i⟩ h
  simp only [config.tasks_valid_loop.body]
  simp only at h
  split
  case isFalse =>
    -- Every position of the table is below `i`.
    have hall : ∀ t (x : TaskConfig), tasks.val[t]? = some x → t < i.val := by
      intro t x hx
      have := (List.getElem?_eq_some_iff.mp hx).1
      scalar_tac
    have hiff : (∀ t x, t < i.val → tasks.val[t]? = some x → TaskOk tasks.val regions.val t x) ↔
        ∀ t x, tasks.val[t]? = some x → TaskOk tasks.val regions.val t x :=
      ⟨fun h t x hx => h t x (hall t x hx) hx, fun h t x _ hx => h t x hx⟩
    simp_all
  case isTrue =>
    have hlt : i.val < tasks.val.length := by scalar_tac
    step as ⟨entry, hentry⟩
    step as ⟨b, hb⟩
    split
    · step as ⟨b1, hb1⟩
      split
      · step as ⟨b2, hb2⟩
        split
        · step as ⟨b3, hb3⟩
          split <;> step as ⟨i2, hi2⟩ <;>
            refine ⟨?_, by scalar_tac⟩ <;>
            simp_all [forall_lt_succ hlt, TaskOk]
        · step as ⟨i2, hi2⟩
          refine ⟨?_, by scalar_tac⟩
          simp_all [forall_lt_succ hlt, TaskOk]
      · step as ⟨i2, hi2⟩
        refine ⟨?_, by scalar_tac⟩
        simp_all [forall_lt_succ hlt, TaskOk]
    · step as ⟨i2, hi2⟩
      refine ⟨?_, by scalar_tac⟩
      simp_all [forall_lt_succ hlt, TaskOk]

-- PROVES: REQ-KRN-001
/-- `tasks_valid` never fails, and says whether every task is in order. -/
@[step]
theorem tasks_valid_spec (tasks : Slice TaskConfig) (regions : Slice Region) :
    config.tasks_valid tasks regions
      ⦃ r => r = true ↔ ∀ t x, tasks.val[t]? = some x → TaskOk tasks.val regions.val t x ⦄ := by
  unfold config.tasks_valid
  apply tasks_valid_loop_spec
  simp

/-! ## Channels -/

@[step]
theorem channel_valid_spec (tasks : Slice TaskConfig) (c : Channel) :
    config.channel_valid tasks c ⦃ r => r = true ↔ ChannelOk tasks.val c ⦄ := by
  unfold config.channel_valid
  simp only []
  split
  · have hfrom : c.from.val < tasks.val.length := by scalar_tac
    split
    · have hto : c.to.val < tasks.val.length := by scalar_tac
      step as ⟨sender, hsender⟩
      step as ⟨receiver, hreceiver⟩
      have hsender' : tasks.val[c.from.val]? = some sender := by
        rw [List.getElem?_eq_getElem hfrom, hsender]
      have hreceiver' : tasks.val[c.to.val]? = some receiver := by
        rw [List.getElem?_eq_getElem hto, hreceiver]
      simp [ChannelOk, hsender', hreceiver']
    · have : tasks.val[c.to.val]? = none := by simp; scalar_tac
      simp [ChannelOk, this]
  · have : tasks.val[c.from.val]? = none := by simp; scalar_tac
    simp [ChannelOk, this]

/-- The loop of `channels_valid`. Invariant: `ok1` says whether the first
`i` channels are in order. -/
theorem channels_valid_loop_spec (tasks : Slice TaskConfig) (channels : Slice Channel)
    (ok1 : Bool) (i : Usize)
    (h : ok1 = true ↔ ∀ c ∈ channels.val.take i.val, ChannelOk tasks.val c) :
    config.channels_valid_loop tasks channels ok1 i
      ⦃ r => r = true ↔ ∀ c ∈ channels.val, ChannelOk tasks.val c ⦄ := by
  unfold config.channels_valid_loop
  apply loop.spec_decr_nat (fun p => channels.length - p.2.val)
    (fun p => p.1 = true ↔ ∀ c ∈ channels.val.take p.2.val, ChannelOk tasks.val c) _ _ _ ?_ h
  rintro ⟨ok1, i⟩ h
  simp only [config.channels_valid_loop.body]
  simp only at h
  split
  case isFalse =>
    have : channels.val.take i.val = channels.val := List.take_of_length_le (by scalar_tac)
    simp_all
  case isTrue =>
    have hlt : i.val < channels.val.length := by scalar_tac
    step as ⟨c, hc⟩
    step as ⟨b, hb⟩
    split <;> step as ⟨i2, hi2⟩ <;>
      refine ⟨?_, by scalar_tac⟩ <;>
      simp_all [forall_take_succ hlt]

-- PROVES: REQ-KRN-001
/-- `channels_valid` never fails, and says whether every channel is in
order. -/
@[step]
theorem channels_valid_spec (tasks : Slice TaskConfig) (channels : Slice Channel) :
    config.channels_valid tasks channels
      ⦃ r => r = true ↔ ∀ c ∈ channels.val, ChannelOk tasks.val c ⦄ := by
  unfold config.channels_valid
  apply channels_valid_loop_spec
  simp

/-! ## The whole configuration -/

/-- A valid configuration is one in which every region, every task and
every channel is in order. -/
theorem valid_iff (tasks : List TaskConfig) (regions : List Region) (channels : List Channel) :
    Valid tasks regions channels ↔
      (∀ r ∈ regions, RegionOk tasks regions r) ∧
      (∀ t x, tasks[t]? = some x → TaskOk tasks regions t x) ∧
      (∀ c ∈ channels, ChannelOk tasks c) := by
  constructor
  · intro h
    exact ⟨fun r hr => ⟨h.wellFormed r hr, h.apart r hr⟩,
      fun t x hx => ⟨h.ownStack t x hx, h.yields x (List.mem_of_getElem? hx),
        h.faults x (List.mem_of_getElem? hx), h.budgets x (List.mem_of_getElem? hx)⟩,
      h.channels⟩
  · rintro ⟨hr, ht, hc⟩
    refine ⟨fun r h => (hr r h).1, fun a h => (hr a h).2, fun t x hx => (ht t x hx).1, ?_, ?_,
      ?_, hc⟩
    · intro a ha
      obtain ⟨t, hx⟩ := List.getElem?_of_mem ha
      exact (ht t a hx).2.1
    · intro a ha
      obtain ⟨t, hx⟩ := List.getElem?_of_mem ha
      exact (ht t a hx).2.2.1
    · intro a ha
      obtain ⟨t, hx⟩ := List.getElem?_of_mem ha
      exact (ht t a hx).2.2.2

-- PROVES: REQ-KRN-001
-- PROVES: REQ-CFG-001
-- PROVES: REQ-CFG-002
-- PROVES: REQ-CFG-003
-- PROVES: REQ-CFG-007
-- PROVES: REQ-CFG-009
-- PROVES: REQ-CFG-012
/-- `validate` never fails, and accepts exactly the valid configurations. -/
@[step]
theorem validate_spec (tasks : Slice TaskConfig) (regions : Slice Region)
    (channels : Slice Channel) :
    config.validate tasks regions channels
      ⦃ r => r = true ↔ Valid tasks.val regions.val channels.val ⦄ := by
  unfold config.validate
  step as ⟨b, hb⟩
  split
  · step as ⟨b1, hb1⟩
    split
    · step as ⟨b2, hb2⟩
      simp_all [valid_iff]
      exact ⟨fun h => ⟨hb, hb1, h⟩, fun h => h.2.2⟩
    · simp_all [valid_iff]
  · simp_all [valid_iff]

/-- Two regions that have an address in common overlap. -/
theorem Overlap.of_common {a b : Region} {x : Nat} (ha : Contains a x) (hb : Contains b x) :
    Overlap a b := by
  simp only [Contains] at ha hb
  simp only [Overlap]
  omega

-- PROVES: REQ-CFG-001
/-- In a valid configuration, an address in regions of two different owners
is in memory that two tasks both declared shared, and neither task can
write it unless it is at least as critical as the other. In particular, no
task has any access to an address the kernel uses. -/
theorem Valid.isolation {tasks : List TaskConfig} {regions : List Region}
    {channels : List Channel} (h : Valid tasks regions channels) {a b : Region} (ha : a ∈ regions) (hb : b ∈ regions)
    {x : Nat} (hxa : Contains a x) (hxb : Contains b x) (hne : a.owner ≠ b.owner) :
    MayOverlap tasks a b := by
  rcases (h.apart a ha b hb).2 with heq | hno | hmay
  · exact absurd heq hne
  · exact absurd (Overlap.of_common hxa hxb) hno
  · exact hmay

-- PROVES: REQ-CFG-006
/-- In a valid configuration, an address that can be written through one
region can be executed through none, whoever owns the two: no task can run
what it or another task has written. -/
theorem Valid.write_xor_execute {tasks : List TaskConfig} {regions : List Region}
    {channels : List Channel} (h : Valid tasks regions channels) {a b : Region} (ha : a ∈ regions) (hb : b ∈ regions)
    {x : Nat} (hxa : Contains a x) (hxb : Contains b x) (hw : a.access = .ReadWrite) :
    b.access ≠ .ReadExecute :=
  fun hx => (h.apart a ha b hb).1 ⟨hw, hx, Overlap.of_common hxa hxb⟩

/-! ## The stack of a task -/

-- PROVES: REQ-KRN-001
-- PROVES: REQ-CTX-002
/-- `stack_holds` never fails, and says whether the addresses lie in the
stack of the task. -/
@[step]
theorem stack_holds_spec (tasks : Slice TaskConfig) (regions : Slice Region)
    (tid : Usize) (low high : U64) :
    config.stack_holds tasks regions tid low high
      ⦃ r => r = true ↔ StackHolds tasks.val regions.val tid.val low.val high.val ⦄ := by
  unfold config.stack_holds
  simp only []
  split
  · have htid : tid.val < tasks.val.length := by scalar_tac
    step as ⟨entry, hentry⟩
    have hentry' : tasks.val[tid.val]? = some entry := by
      rw [List.getElem?_eq_getElem htid, hentry]
    split
    · have hstack : entry.stack.val < regions.val.length := by scalar_tac
      step as ⟨stack, hstack'⟩
      have hstack'' : regions.val[entry.stack.val]? = some stack := by
        rw [List.getElem?_eq_getElem hstack, hstack']
      have key : StackHolds tasks.val regions.val tid.val low.val high.val ↔
          (stack.base.val ≤ low.val ∧ low.val ≤ high.val ∧
            high.val ≤ stack.base.val + stack.size.val) := by
        constructor
        · rintro ⟨e, s, he, hs, h⟩
          rw [hentry'] at he
          cases he
          rw [hstack''] at hs
          cases hs
          exact h
        · exact fun h => ⟨entry, stack, hentry', hstack'', h⟩
      step as ⟨base, hbase⟩
      have hbase' : base.val = stack.base.val := by simp [hbase]
      split
      · split
        · step as ⟨l, hl⟩
          simp only [key]
          simp
          scalar_tac
        · simp only [key]
          simp
          scalar_tac
      · simp only [key]
        simp
        scalar_tac
    · have : regions.val[entry.stack.val]? = none := by simp; scalar_tac
      simp [StackHolds, hentry', this]
  · have : tasks.val[tid.val]? = none := by simp; scalar_tac
    simp [StackHolds, this]

-- PROVES: REQ-CTX-002
/-- In a valid configuration, what lies in the stack of a task lies in no
region of the kernel or of another task: what the kernel reads there, only
that task can have written. -/
theorem Valid.stack_private {tasks : List TaskConfig} {regions : List Region}
    {channels : List Channel} (h : Valid tasks regions channels) {tid low high : Nat} (hs : StackHolds tasks regions tid low high)
    {x : Nat} (hx : low ≤ x ∧ x < high) {b : Region} (hb : b ∈ regions) (hxb : Contains b x) :
    ownerTask b.owner = some tid := by
  obtain ⟨entry, stack, hentry, hstack, hlow, _, hhigh⟩ := hs
  obtain ⟨stack', hstack', howner, _, hprivate⟩ := h.ownStack tid entry hentry
  have : stack' = stack := by simp_all
  subst this
  have hmem : stack' ∈ regions := List.mem_of_getElem? hstack
  have hxs : Contains stack' x := by simp only [Contains]; omega
  rcases (h.apart stack' hmem b hb).2 with heq | hno | ⟨_, _, _, _, hshared, _⟩
  · rw [← heq]; exact howner
  · exact absurd (Overlap.of_common hxs hxb) hno
  · simp_all

/-! ## What a valid configuration says about waiting -/

-- PROVES: REQ-CFG-007
/-- In a valid configuration, a task sends only to a task that is more
urgent than it and at least as critical. A sender waits for its receiver,
so no task waits for a less urgent or a less critical one; and because
"more urgent" has no circles, tasks cannot wait for each other in one. -/
theorem Valid.sends_upwards {tasks : List TaskConfig} {regions : List Region}
    {channels : List Channel} (h : Valid tasks regions channels) {c : Channel}
    (hc : c ∈ channels) :
    ∃ sender receiver, tasks[c.from.val]? = some sender ∧ tasks[c.to.val]? = some receiver ∧
      receiver.priority.val < sender.priority.val ∧
      sender.criticality.val ≤ receiver.criticality.val := by
  obtain ⟨sender, receiver, hsender, hreceiver, hurgent⟩ := h.channels c hc
  refine ⟨sender, receiver, hsender, hreceiver, hurgent, ?_⟩
  -- Were the receiver less critical, it could not be more urgent.
  have := h.yields receiver (List.mem_of_getElem? hreceiver) sender (List.mem_of_getElem? hsender)
  simp only [Yields] at this
  omega

end DeRTOS.Proofs
