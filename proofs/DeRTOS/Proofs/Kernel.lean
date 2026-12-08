import DeRTOS.Spec.Kernel
import DeRTOS.Proofs.Budget
import DeRTOS.Proofs.Config
import DeRTOS.Proofs.Idle
import DeRTOS.Proofs.Lists
import DeRTOS.Proofs.Sched
import DeRTOS.Proofs.Timer

/-!
# Kernel proofs

`step` is a straight-line composition of functions that are already proven,
so its proof is a composition of their theorems.
-/

open Aeneas Aeneas.Std Result ControlFlow
open dertos_core dertos_core.task dertos_core.config

namespace DeRTOS.Proofs

open DeRTOS.Spec

-- PROVES: REQ-KRN-001
-- PROVES: REQ-SYS-001
/-- `syscall` never fails and decodes exactly as specified. -/
@[step]
theorem syscall_spec (tid : Usize) (number : U32) (partner : Usize) (word : U32) (time : U64) :
    kernel.syscall tid number partner word time
      ⦃ e => e = decode tid number partner word time ⦄ := by
  unfold kernel.syscall decode
  have h0 : number = kernel.SYS_SLEEP_UNTIL ↔ number.val = 0 := by
    simp only [global_simps]; scalar_tac
  have h1 : number = kernel.SYS_SEND ↔ number.val = 1 := by
    simp only [global_simps]; scalar_tac
  have h2 : number = kernel.SYS_RECEIVE ↔ number.val = 2 := by
    simp only [global_simps]; scalar_tac
  have h3 : number = kernel.SYS_REPLY ↔ number.val = 3 := by
    simp only [global_simps]; scalar_tac
  have h4 : number = kernel.SYS_NOTIFY ↔ number.val = 4 := by
    simp only [global_simps]; scalar_tac
  have h5 : number = kernel.SYS_ENABLE ↔ number.val = 5 := by
    simp only [global_simps]; scalar_tac
  have h6 : number = kernel.SYS_RESTART ↔ number.val = 6 := by
    simp only [global_simps]; scalar_tac
  have h7 : number = kernel.SYS_RECEIVE_UNTIL ↔ number.val = 7 := by
    simp only [global_simps]; scalar_tac
  simp only [h0, h1, h2, h3, h4, h5, h6, h7]
  split_ifs <;> simp

/-! ## The parts of a kernel entry -/

/-- Writing a state into a task of the table. -/
theorem set_state_eq {l : List Task} {i : Nat} {t : Task} (hi : i < l.length) (ht : t = l[i])
    (state : TaskState) : l.set i { t with state := state } = l.modify i (setState state) := by
  apply List.ext_getElem?
  grind [setState]

/-- Setting notifications for a task of the table. -/
theorem set_notified_eq {l : List Task} {i : Nat} {t u : Task} (hi : i < l.length)
    (ht : t = l[i]) (hu : u = l[i]) (bits : U32) :
    l.set i { t with pending := u.pending ||| bits } = l.modify i (notified bits) := by
  apply List.ext_getElem?
  grind [notified]

/-- Taking the notifications of a task of the table. -/
theorem set_heard_eq {l : List Task} {i : Nat} {t : Task} (hi : i < l.length) (ht : t = l[i]) :
    l.set i { t with pending := 0#u32 } = l.modify i heard := by
  apply List.ext_getElem?
  grind [heard]

@[step]
theorem runnable_spec (tasks : Slice Task) (tid : Usize) :
    kernel.runnable tasks tid ⦃ b => b = true ↔ Runs tasks.val tid.val ⦄ := by
  unfold kernel.runnable
  simp only []
  split
  · have hlt : tid.val < tasks.val.length := by scalar_tac
    step as ⟨t, ht⟩
    have hget : tasks.val[tid.val]? = some t := by rw [List.getElem?_eq_getElem hlt, ht]
    cases hs : t.state <;> simp [Runs, Runnable, hget, hs]
  · have : tasks.val[tid.val]? = none := by simp; scalar_tac
    simp [Runs, this]

/-- A task that runs is in the table. -/
theorem Runs.lt {tasks : List Task} {tid : Nat} (h : Runs tasks tid) : tid < tasks.length := by
  obtain ⟨t, ht, _⟩ := h
  exact (List.getElem?_eq_some_iff.mp ht).1

/-- One more channel to look at. -/
theorem permitted_take_succ {l : List Channel} {i : Nat} (hlt : i < l.length) (a b : Nat) :
    Permitted (l.take (i + 1)) a b ↔
      Permitted (l.take i) a b ∨ (l[i].from.val = a ∧ l[i].to.val = b) := by
  simp only [Permitted, List.take_succ_eq_append_getElem hlt, List.mem_append,
    List.mem_singleton]
  constructor
  · rintro ⟨c, hc | rfl, h⟩
    · exact .inl ⟨c, hc, h⟩
    · exact .inr h
  · rintro (⟨c, hc, h⟩ | h)
    · exact ⟨c, .inl hc, h⟩
    · exact ⟨_, .inr rfl, h⟩

/-- The loop of `permitted`. Invariant: `found` says whether one of the
first `i` channels leads from the one task to the other. -/
theorem permitted_loop_spec (channels : Slice Channel) (sender receiver : Usize)
    (found : Bool) (i : Usize)
    (h : found = true ↔ Permitted (channels.val.take i.val) sender.val receiver.val) :
    kernel.permitted_loop channels sender receiver found i
      ⦃ r => r = true ↔ Permitted channels.val sender.val receiver.val ⦄ := by
  unfold kernel.permitted_loop
  apply loop.spec_decr_nat (fun p => channels.length - p.2.val)
    (fun p => p.1 = true ↔ Permitted (channels.val.take p.2.val) sender.val receiver.val)
    _ _ _ ?_ h
  rintro ⟨found, i⟩ h
  simp only [kernel.permitted_loop.body]
  simp only at h
  split
  case isFalse =>
    have : channels.val.take i.val = channels.val := List.take_of_length_le (by scalar_tac)
    simp_all
  case isTrue =>
    have hlt : i.val < channels.val.length := by scalar_tac
    step as ⟨c, hc⟩
    have hsucc := permitted_take_succ hlt sender.val receiver.val
    rw [← hc] at hsucc
    split <;> (try split) <;> step as ⟨i2, hi2⟩ <;>
      refine ⟨?_, by scalar_tac⟩ <;>
      simp_all

@[step]
theorem permitted_spec (channels : Slice Channel) (sender receiver : Usize) :
    kernel.permitted channels sender receiver
      ⦃ r => r = true ↔ Permitted channels.val sender.val receiver.val ⦄ := by
  unfold kernel.permitted
  apply permitted_loop_spec
  simp [Permitted]

/-- One more signal to look at. -/
theorem allowed_take_succ {l : List Signal} {i : Nat} (hlt : i < l.length) (a b : Nat)
    (bits : U32) :
    Allowed (l.take (i + 1)) a b bits ↔
      Allowed (l.take i) a b bits ∨
        (l[i].from.val = a ∧ l[i].to.val = b ∧ bits &&& l[i].bits = bits) := by
  simp only [Allowed, List.take_succ_eq_append_getElem hlt, List.mem_append,
    List.mem_singleton]
  constructor
  · rintro ⟨c, hc | rfl, h⟩
    · exact .inl ⟨c, hc, h⟩
    · exact .inr h
  · rintro (⟨c, hc, h⟩ | h)
    · exact ⟨c, .inl hc, h⟩
    · exact ⟨_, .inr rfl, h⟩

/-- The loop of `allowed`. Invariant: `found` says whether one of the first
`i` signals lets the one task set these notifications for the other. -/
theorem allowed_loop_spec (signals : Slice Signal) (sender receiver : Usize) (bits : U32)
    (found : Bool) (i : Usize)
    (h : found = true ↔ Allowed (signals.val.take i.val) sender.val receiver.val bits) :
    kernel.allowed_loop signals sender receiver bits found i
      ⦃ r => r = true ↔ Allowed signals.val sender.val receiver.val bits ⦄ := by
  unfold kernel.allowed_loop
  apply loop.spec_decr_nat (fun p => signals.length - p.2.val)
    (fun p => p.1 = true ↔ Allowed (signals.val.take p.2.val) sender.val receiver.val bits)
    _ _ _ ?_ h
  rintro ⟨found, i⟩ h
  simp only [kernel.allowed_loop.body]
  simp only at h
  split
  case isFalse =>
    have : signals.val.take i.val = signals.val := List.take_of_length_le (by scalar_tac)
    simp_all
  case isTrue =>
    have hlt : i.val < signals.val.length := by scalar_tac
    step as ⟨c, hc⟩
    have hsucc := allowed_take_succ hlt sender.val receiver.val bits
    rw [← hc] at hsucc
    split
    · rename_i hfrom
      split
      · rename_i hto
        step as ⟨x, hx⟩
        have hxe : x = bits &&& c.bits := by scalar_tac
        have hthis : (c.from.val = sender.val ∧ c.to.val = receiver.val ∧
            bits &&& c.bits = bits) ↔ x = bits := by
          rw [hxe, hfrom, hto]
          simp
        clear hx hxe
        split
        · rename_i hxb
          step as ⟨i2, hi2⟩
          refine ⟨?_, by scalar_tac⟩
          rw [hi2, hsucc, hthis]
          exact ⟨fun _ => .inr hxb, fun _ => trivial⟩
        · rename_i hxb
          step as ⟨i2, hi2⟩
          refine ⟨?_, by scalar_tac⟩
          rw [hi2, hsucc, hthis]
          exact ⟨fun hf => .inl (h.mp hf), fun ha => ha.elim h.mpr (fun e => absurd e hxb)⟩
      · step as ⟨i2, hi2⟩
        refine ⟨?_, by scalar_tac⟩
        simp_all
    · step as ⟨i2, hi2⟩
      refine ⟨?_, by scalar_tac⟩
      simp_all

@[step]
theorem allowed_spec (signals : Slice Signal) (sender receiver : Usize) (bits : U32) :
    kernel.allowed signals sender receiver bits
      ⦃ r => r = true ↔ Allowed signals.val sender.val receiver.val bits ⦄ := by
  unfold kernel.allowed
  apply allowed_loop_spec
  simp [Allowed]

@[step]
theorem partner_spec (state : TaskState) :
    kernel.partner state ⦃ r => answer r = partnerOf state ⦄ := by
  unfold kernel.partner
  cases state <;> simp [partnerOf]

/-- A task that waited for the stopped task continues. -/
theorem release_waiting {tid : Nat} {t : Task} (h : waitsFor t = some tid) :
    release tid t = { t with state := .Runnable } := by
  simp [release, h, setState]

/-- Any other task is left as it is. -/
theorem release_other {tid : Nat} {t : Task} (h : waitsFor t ≠ some tid) : release tid t = t := by
  simp [release, h]

/-- The loop of `release`. Invariant: of the first `i` tasks of the original
table `orig`, those that waited for task `tid` are runnable in the current
table `cur`. -/
theorem release_loop_spec (orig cur : Slice Task) (tid : Usize) (i : Usize)
    (h : cur.length = orig.length ∧ MappedUpTo (release tid.val) orig.val cur.val i.val) :
    kernel.release_loop cur tid i ⦃ r => r.val = orig.val.map (release tid.val) ⦄ := by
  unfold kernel.release_loop
  apply loop.spec_decr_nat (fun p => orig.length - p.2.val)
    (fun p => p.1.length = orig.length ∧
      MappedUpTo (release tid.val) orig.val p.1.val p.2.val) _ _ _ ?_ h
  rintro ⟨cur, i⟩ ⟨hlen, h⟩
  simp only [kernel.release_loop.body]
  simp only at hlen h
  split
  case isFalse =>
    have := MappedUpTo.finish h (by scalar_tac)
    simp_all
  case isTrue =>
    have hlt : i.val < cur.length := by scalar_tac
    step as ⟨t, ht⟩
    have hcur : cur.val[i.val]? = some t := by simp [ht, hlt]
    have next {cur' : Slice Task} {i2 : Usize} (hi2 : i2.val = i.val + 1)
        (hlen' : cur'.length = orig.length)
        (h' : MappedUpTo (release tid.val) orig.val cur'.val (i.val + 1)) :
        cur'.length = orig.length ∧ MappedUpTo (release tid.val) orig.val cur'.val i2.val ∧
          orig.length - i2.val < orig.length - i.val := by
      refine ⟨hlen', ?_, by scalar_tac⟩
      rw [hi2]
      exact h'
    step as ⟨o, ho⟩
    have hw : waitsFor t = answer o := by simp [waitsFor, ho, ht]
    cases o with
    | none =>
      simp only []
      step as ⟨i2, hi2⟩
      exact next hi2 hlen (h.same hcur (release_other (by simp [hw])))
    | some partner =>
      simp only []
      split
      · step as ⟨t1, back, ht1, hback⟩
        step as ⟨i2, hi2⟩
        have hrel : release tid.val t = { t1 with state := .Runnable } := by
          rw [ht1.trans ht.symm]
          exact release_waiting (by rw [hw]; simp_all)
        subst hback
        exact next hi2 (by simp [hlen]) (by simpa [hrel] using h.set hcur)
      · step as ⟨i2, hi2⟩
        have hne : waitsFor t ≠ some tid.val := by
          rw [hw]
          simp only [answer, Option.map_some, ne_eq, Option.some.injEq]
          scalar_tac
        exact next hi2 hlen (h.same hcur (release_other hne))

@[step]
theorem release_spec (tasks : Slice Task) (tid : Usize) :
    kernel.release tasks tid ⦃ r => r.val = tasks.val.map (release tid.val) ⦄ := by
  unfold kernel.release
  apply release_loop_spec
  exact ⟨rfl, MappedUpTo.start _ _⟩

/-- `set` never fails for a task in the table, and does what setting
notifications is specified to do. -/
@[step]
theorem set_spec (tasks : Slice Task) (receiver : Usize) (bits : U32)
    (hlt : receiver.val < tasks.val.length) :
    kernel.set tasks receiver bits ⦃ effect tasks' =>
      ∀ t, tasks.val[receiver.val]? = some t →
        (tasks'.val, effect) = setBits tasks.val receiver bits t.state ⦄ := by
  unfold kernel.set
  step as ⟨t, hu⟩
  have hget : ∀ u, tasks.val[receiver.val]? = some u → u = t := by
    intro u h
    rw [List.getElem?_eq_getElem hlt] at h
    rw [hu]
    exact (Option.some.inj h).symm
  cases hs : t.state <;> simp only []
  case Faulted =>
    have : ∀ u, tasks.val[receiver.val]? = some u →
        (tasks.val, kernel.Effect.Nothing) = setBits tasks.val receiver bits u.state := by
      intro u h
      simp [hget u h, hs, setBits]
    simpa using this
  case Receiving limit =>
    step as ⟨t1, back, ht1, hback⟩
    intro u h
    simp [hget u h, hs, setBits, hback, set_state_eq hlt ht1]
  all_goals
    simp only [lift]
    step as ⟨t1, back, ht1, hback⟩
    intro u h
    simp [hget u h, hs, setBits, hback, set_notified_eq hlt ht1 hu]

/-- What a task of the stopped table was before, as far as its fault
policy goes. -/
theorem stop_on_fault {tasks : List Task} {tid i : Nat} {t : Task} (hi : tasks[i]? = some t) :
    ∃ u, (stop tasks tid)[i]? = some u ∧ u.on_fault = t.on_fault := by
  simp only [stop, List.getElem?_map, List.getElem?_modify, hi]
  refine ⟨_, rfl, ?_⟩
  split <;> simp only [release] <;> split <;> simp [setState]

/-- `report` never fails for a task of the table, and does what the fault
policy of the task says. -/
@[step]
theorem report_spec (tasks : Slice Task) (tid : Usize) (h : tid.val < tasks.val.length) :
    kernel.report tasks tid ⦃ effect tasks' =>
      ∀ t, tasks.val[tid.val]? = some t →
        (tasks'.val, effect) = reported tasks.val t.on_fault ⦄ := by
  unfold kernel.report
  step as ⟨t, ht⟩
  have hget : ∀ u, tasks.val[tid.val]? = some u → u = t := by
    intro u hu
    rw [List.getElem?_eq_getElem h] at hu
    rw [ht]
    exact (Option.some.inj hu).symm
  cases hp : t.on_fault <;> simp only []
  case Stop =>
    have : ∀ u, tasks.val[tid.val]? = some u →
        (tasks.val, kernel.Effect.Nothing) = reported tasks.val u.on_fault := by
      intro u hu
      simp [hget u hu, hp, reported]
    simpa using this
  case Halt =>
    have : ∀ u, tasks.val[tid.val]? = some u →
        (tasks.val, kernel.Effect.Halt) = reported tasks.val u.on_fault := by
      intro u hu
      simp [hget u hu, hp, reported]
    simpa using this
  case Report supervisor bits =>
    split
    · have hlt : supervisor.val < tasks.val.length := by scalar_tac
      obtain ⟨sup, hsup⟩ : ∃ sup, tasks.val[supervisor.val]? = some sup :=
        ⟨_, List.getElem?_eq_getElem hlt⟩
      split
      · have hbits : bits ≠ 0#u32 := by simp_all
        step as ⟨effect, tasks', h'⟩
        rename_i u hu
        simp [hget u hu, hp, reported, hsup, hbits, h' sup hsup]
      · have hbits : bits = 0#u32 := by simp_all; scalar_tac
        have : ∀ u, tasks.val[tid.val]? = some u →
            (tasks.val, kernel.Effect.Nothing) = reported tasks.val u.on_fault := by
          intro u hu
          simp [hget u hu, hp, reported, hsup, hbits]
        simpa using this
    · have hnone : tasks.val[supervisor.val]? = none := by simp; scalar_tac
      have : ∀ u, tasks.val[tid.val]? = some u →
          (tasks.val, kernel.Effect.Nothing) = reported tasks.val u.on_fault := by
        intro u hu
        simp [hget u hu, hp, reported, hnone]
      simpa using this

-- PROVES: REQ-SUP-001
/-- `fault` never fails for a task of the table: it stops the task, and
does what the fault policy of the task says. -/
@[step]
theorem fault_spec (tasks : Slice Task) (tid : Usize) (h : tid.val < tasks.val.length) :
    kernel.fault tasks tid ⦃ effect tasks' =>
      (tasks'.val, effect) = faulted tasks.val tid.val ⦄ := by
  unfold kernel.fault
  step as ⟨t, back, ht, hback⟩
  step as ⟨r, hr⟩
  have hstop : r.val = stop tasks.val tid.val := by
    simp only [hr, hback, Slice.set_val_eq, stop, set_state_eq h ht]
  have hget : tasks.val[tid.val]? = some t := by rw [List.getElem?_eq_getElem h, ht]
  obtain ⟨u, hu, hpolicy⟩ := stop_on_fault (tid := tid.val) hget
  have hlen : tid.val < r.val.length := by
    rw [hstop]
    exact (List.getElem?_eq_some_iff.mp hu).1
  step as ⟨effect, tasks', h'⟩
  rw [hstop] at h'
  simp [faulted, hget, h' u hu, hpolicy]

/-- `supervises` never fails and says whether the one task is the
supervisor of the other. -/
@[step]
theorem supervises_spec (tasks : Slice Task) (tid target : Usize) :
    kernel.supervises tasks tid target ⦃ b =>
      b = true ↔ ∃ t, tasks.val[target.val]? = some t ∧ supervisorOf t = some tid.val ⦄ := by
  unfold kernel.supervises
  simp only []
  split
  · have hlt : target.val < tasks.val.length := by scalar_tac
    step as ⟨t, ht⟩
    have hget : tasks.val[target.val]? = some t := by rw [List.getElem?_eq_getElem hlt, ht]
    cases hp : t.on_fault <;> simp [hget, supervisorOf, hp]
    scalar_tac
  · have : tasks.val[target.val]? = none := by simp; scalar_tac
    simp [this]

/-- Starting a task of the table anew. -/
theorem set_restarted_eq {l : List Task} {i : Nat} {t u : Task} {s : TaskState}
    (hi : i < l.length) (ht : t = l[i])
    (hs : s = if Spent t then .Sleeping t.until else .Runnable)
    (hu : u = (l.set i { t with state := s })[i]'(by simpa using hi)) :
    (l.set i { t with state := s }).set i { u with pending := 0#u32 } =
      l.modify i restarted := by
  apply List.ext_getElem?
  grind [restarted]

-- PROVES: REQ-SUP-002
-- PROVES: REQ-BUD-004
/-- `restart` never fails for a task in the table, and does what restarting
is specified to do. -/
@[step]
theorem restart_spec (tasks : Slice Task) (tid target : Usize) (h : tid.val < tasks.val.length) :
    kernel.restart tasks tid target ⦃ effect tasks' =>
      (tasks'.val, effect) = restart tasks.val tid target ⦄ := by
  unfold kernel.restart restart
  step as ⟨b, hb⟩
  split
  · obtain ⟨t0, hget, hsup⟩ := hb.mp ‹_›
    have hlt : target.val < tasks.val.length := (List.getElem?_eq_some_iff.mp hget).1
    step as ⟨t, ht⟩
    have ht0 : t0 = t := by
      rw [List.getElem?_eq_getElem hlt] at hget
      rw [ht]
      exact (Option.some.inj hget).symm
    subst ht0
    cases hs : t0.state <;> simp only []
    case Faulted =>
      step as ⟨b1, hb1⟩
      have hspent : b1 = true ↔ Spent t0 := by
        rw [hb1]
        simp [Overdrawn, hget]
      have hstate : (if b1 = true then ok (TaskState.Sleeping t0.until)
          else ok TaskState.Runnable) ⦃ s =>
          s = if Spent t0 then TaskState.Sleeping t0.until else TaskState.Runnable ⦄ := by
        split <;> simp_all
      step with hstate as ⟨s, hstate⟩
      step as ⟨t1, back, ht1, hback⟩
      subst hback
      step as ⟨t2, back2, ht2, hback2⟩
      subst hback2
      simp only [Slice.set_val_eq] at ht2 ⊢
      have ht1' : t1 = t0 := by rw [ht1, ← ht]
      subst ht1'
      simp [hget, hsup, hs, set_restarted_eq hlt ht hstate ht2]
    all_goals simp [hget, hsup, hs]
  · step as ⟨effect, tasks', hr⟩
    have hno : ¬ ∃ t, tasks.val[target.val]? = some t ∧ supervisorOf t = some tid.val :=
      fun hex => ‹¬ b = true› (hb.mpr hex)
    cases hget : tasks.val[target.val]? with
    | none => simp [hr]
    | some t =>
      have : supervisorOf t ≠ some tid.val := fun hs => hno ⟨t, hget, hs⟩
      simp [this, hr]

@[step]
theorem awaits_spec (tasks : Slice Task) (tid answerer : Usize) :
    kernel.awaits tasks tid answerer ⦃ b =>
      b = true ↔ ∃ t, tasks.val[tid.val]? = some t ∧ t.state = .Awaiting answerer ⦄ := by
  unfold kernel.awaits
  simp only []
  split
  · have hlt : tid.val < tasks.val.length := by scalar_tac
    step as ⟨t, ht⟩
    have hget : tasks.val[tid.val]? = some t := by rw [List.getElem?_eq_getElem hlt, ht]
    cases hs : t.state <;> simp [hget, hs]
  · have : tasks.val[tid.val]? = none := by simp; scalar_tac
    simp [this]

/-- `send` never fails for a sender in the table, and does what sending is
specified to do. -/
@[step]
theorem send_spec (tasks : Slice Task) (channels : Slice Channel) (tid partner : Usize)
    (h : tid.val < tasks.val.length) :
    kernel.send tasks channels tid partner ⦃ effect tasks' =>
      (tasks'.val, effect) = send tasks.val channels.val tid partner ⦄ := by
  unfold kernel.send send
  simp only []
  split
  · have hlt : partner.val < tasks.val.length := by scalar_tac
    step as ⟨b, hb⟩
    split
    · step as ⟨receiver, hreceiver⟩
      have hget : tasks.val[partner.val]? = some receiver := by
        rw [List.getElem?_eq_getElem hlt, hreceiver]
      have hp : Permitted channels.val tid.val partner.val := hb.mp ‹_›
      simp only [hget, hp, ite_true]
      cases hs : receiver.state <;> simp only []
      case Faulted => simp
      case Receiving limit =>
        step as ⟨t1, back, ht1, hback⟩
        subst hback
        step as ⟨t2, back2, ht2, hback2⟩
        subst hback2
        simp only [Slice.set_val_eq, set_state_eq hlt ht1] at ht2 ⊢
        simp [set_state_eq (by simpa using h) ht2]
      all_goals
        step as ⟨t1, back, ht1, hback⟩
        simp [hback, set_state_eq h ht1]
    · step as ⟨effect, tasks', hr⟩
      have hp : ¬ Permitted channels.val tid.val partner.val := by simp_all
      have hsome : ∃ receiver, tasks.val[partner.val]? = some receiver :=
        ⟨_, List.getElem?_eq_getElem hlt⟩
      obtain ⟨receiver, hget⟩ := hsome
      simp [hget, hp, hr]
  · step as ⟨effect, tasks', hr⟩
    have : tasks.val[partner.val]? = none := by simp; scalar_tac
    simp [this, hr]

/-- `receive` never fails for a receiver in the table, and does what
receiving is specified to do. -/
@[step]
theorem receive_spec (tasks : Slice Task) (tid : Usize) (limit : Option U64)
    (h : tid.val < tasks.val.length) :
    kernel.receive tasks tid limit ⦃ effect tasks' =>
      Received tasks.val tid limit (tasks'.val, effect) ⦄ := by
  unfold kernel.receive
  step as ⟨t, ht⟩
  have hget : tasks.val[tid.val]? = some t := by rw [List.getElem?_eq_getElem h, ht]
  split
  · have hne : t.pending ≠ 0#u32 := by simp_all
    step as ⟨t1, back, ht1, hback⟩
    exact ⟨t, hget, by simp [hne, hback, set_heard_eq h ht1]⟩
  · have hz : t.pending = 0#u32 := by simp_all; scalar_tac
    step as ⟨o, ho⟩
    have ho' : MostUrgent (fun t => t.state = .Sending tid) tasks.val (answer o) := ho
    cases o with
    | none =>
      simp only []
      step as ⟨t1, back, ht1, hback⟩
      refine ⟨t, hget, ?_⟩
      simp only [hz, ite_true]
      exact ⟨none, ho', by simp [hback, set_state_eq h ht1]⟩
    | some sender =>
      simp only []
      obtain ⟨u, hu, -⟩ := ho'
      have hlt : sender.val < tasks.val.length := (List.getElem?_eq_some_iff.mp hu).1
      step as ⟨t1, back, ht1, hback⟩
      refine ⟨t, hget, ?_⟩
      simp only [hz, ite_true]
      exact ⟨some sender, ho, by simp [hback, set_state_eq hlt ht1]⟩

/-- `reply` never fails for an answerer in the table, and does what
answering is specified to do. -/
@[step]
theorem reply_spec (tasks : Slice Task) (tid partner : Usize) (h : tid.val < tasks.val.length) :
    kernel.reply tasks tid partner ⦃ effect tasks' =>
      (tasks'.val, effect) = reply tasks.val tid partner ⦄ := by
  unfold kernel.reply reply
  step as ⟨b, hb⟩
  split
  · obtain ⟨client, hget, hs⟩ := hb.mp ‹_›
    have hlt : partner.val < tasks.val.length := (List.getElem?_eq_some_iff.mp hget).1
    step as ⟨t, back, ht, hback⟩
    simp [hget, hs, hback, set_state_eq hlt ht]
  · step as ⟨effect, tasks', hr⟩
    have hno : ¬ ∃ t, tasks.val[partner.val]? = some t ∧ t.state = .Awaiting tid := by simp_all
    cases hget : tasks.val[partner.val]? with
    | none => simp [hr]
    | some client =>
      have : client.state ≠ .Awaiting tid := fun hs => hno ⟨client, hget, hs⟩
      simp [this, hr]

/-- `notify` never fails for a task in the table, and does what notifying
is specified to do. -/
@[step]
theorem notify_spec (tasks : Slice Task) (signals : Slice Signal) (tid partner : Usize)
    (bits : U32) (h : tid.val < tasks.val.length) :
    kernel.notify tasks signals tid partner bits ⦃ effect tasks' =>
      (tasks'.val, effect) = notify tasks.val signals.val tid partner bits ⦄ := by
  unfold kernel.notify notify
  simp only []
  split
  · have hlt : partner.val < tasks.val.length := by scalar_tac
    have hsome : ∃ receiver, tasks.val[partner.val]? = some receiver :=
      ⟨_, List.getElem?_eq_getElem hlt⟩
    obtain ⟨receiver, hget⟩ := hsome
    split
    · have hbits : bits ≠ 0#u32 := by simp_all
      step as ⟨b, hb⟩
      split
      · have hp : Allowed signals.val tid.val partner.val bits := hb.mp ‹_›
        step as ⟨effect, tasks', h'⟩
        simp [hget, hbits, hp, h' receiver hget]
      · step as ⟨effect, tasks', hr⟩
        have hp : ¬ Allowed signals.val tid.val partner.val bits := by simp_all
        simp [hget, hp, hr]
    · step as ⟨effect, tasks', hr⟩
      have hbits : bits = 0#u32 := by simp_all; scalar_tac
      simp [hget, hbits, hr]
  · step as ⟨effect, tasks', hr⟩
    have : tasks.val[partner.val]? = none := by simp; scalar_tac
    simp [this, hr]

/-- The first entry for a line among the first `n + 1` entries is the first
among the first `n`, or else entry `n` if it is for that line. -/
theorem entryOf_take_succ {l : List Interrupt} {i : Nat} (hlt : i < l.length) (line : U32) :
    entryOf (l.take (i + 1)) line =
      (entryOf (l.take i) line).or (if l[i].line = line then some l[i] else none) := by
  simp only [entryOf, List.take_succ_eq_append_getElem hlt, List.find?_append,
    List.find?_cons, List.find?_nil]
  by_cases hline : l[i].line = line <;> simp [hline]

theorem entry_of_loop_spec (interrupts : Slice Interrupt) (line : U32)
    (found : Option Interrupt) (i : Usize)
    (hinv : found = entryOf (interrupts.val.take i.val) line) :
    kernel.entry_of_loop interrupts line found i
      ⦃ r => r = entryOf interrupts.val line ⦄ := by
  unfold kernel.entry_of_loop
  apply loop.spec_decr_nat
    (measure := fun (p : Option Interrupt × Usize) => interrupts.length - p.2.val)
    (inv := fun (p : Option Interrupt × Usize) =>
      p.1 = entryOf (interrupts.val.take p.2.val) line)
  · rintro ⟨found, i⟩ h
    simp only [kernel.entry_of_loop.body]
    simp only [] at h
    split
    · have hlt : i.val < interrupts.val.length := by scalar_tac
      step as ⟨entry, hentry⟩
      have hsucc := entryOf_take_succ hlt line
      rw [← hentry] at hsucc
      split
      · rename_i hline
        cases hf : found <;> simp only [] <;> step as ⟨i2, hi2⟩ <;>
          refine ⟨?_, by scalar_tac⟩ <;> rw [hi2, hsucc, ← h, hf] <;> simp [hline]
      · rename_i hline
        step as ⟨i2, hi2⟩
        refine ⟨?_, by scalar_tac⟩
        rw [hi2, hsucc, ← h]
        simp [hline]
    · have hge : interrupts.val.length ≤ i.val := by scalar_tac
      simp only [h, List.take_of_length_le hge]
      simp
  · exact hinv

/-- `entry_of` never fails and returns the first entry of the table for the
line. -/
@[step]
theorem entry_of_spec (interrupts : Slice Interrupt) (line : U32) :
    kernel.entry_of interrupts line ⦃ r => r = entryOf interrupts.val line ⦄ := by
  unfold kernel.entry_of
  apply entry_of_loop_spec
  simp [entryOf]

/-- `interrupt` never fails and does what an interrupt is specified to
do. -/
@[step]
theorem interrupt_spec (tasks : Slice Task) (interrupts : Slice Interrupt) (line : U32) :
    kernel.interrupt tasks interrupts line ⦃ effect tasks' =>
      (tasks'.val, effect) = interrupt tasks.val interrupts.val line ⦄ := by
  unfold kernel.interrupt interrupt
  step as ⟨o, ho⟩
  rw [← ho]
  cases o <;> simp only []
  case none => simp
  case some entry =>
    split
    · have hlt : entry.owner.val < tasks.val.length := by scalar_tac
      have hget : tasks.val[entry.owner.val]? = some tasks.val[entry.owner.val] :=
        List.getElem?_eq_getElem hlt
      split
      · have hbits : entry.bits ≠ 0#u32 := by simp_all
        step as ⟨effect, tasks', h'⟩
        simp [hget, hbits, h' _ hget]
      · have hbits : entry.bits = 0#u32 := by simp_all; scalar_tac
        simp [hget, hbits]
    · have : tasks.val[entry.owner.val]? = none := by simp; scalar_tac
      simp [this]

/-- `owns` never fails and says whether the first entry of the table for
the line names the task. -/
@[step]
theorem owns_spec (interrupts : Slice Interrupt) (tid : Usize) (line : U32) :
    kernel.owns interrupts tid line
      ⦃ r => r = true ↔ ∃ entry, entryOf interrupts.val line = some entry ∧ entry.owner = tid ⦄ := by
  unfold kernel.owns
  step as ⟨o, ho⟩
  rw [← ho]
  cases o <;> simp

/-- `enable` never fails for a task in the table, and does what asking for
an interrupt is specified to do. -/
@[step]
theorem enable_spec (tasks : Slice Task) (interrupts : Slice Interrupt) (tid : Usize)
    (line : U32) (h : tid.val < tasks.val.length) :
    kernel.enable tasks interrupts tid line ⦃ effect tasks' =>
      (tasks'.val, effect) = enable tasks.val interrupts.val tid line ⦄ := by
  unfold kernel.enable enable
  step as ⟨b, hb⟩
  split
  · obtain ⟨entry, hentry, howner⟩ := hb.mp ‹_›
    simp [hentry, howner]
  · step as ⟨effect, tasks', hr⟩
    have hnot : ¬ ∃ entry, entryOf interrupts.val line = some entry ∧ entry.owner = tid :=
      fun hex => ‹¬ b = true› (hb.mpr hex)
    cases hentry : entryOf interrupts.val line with
    | none => simp [hr]
    | some entry =>
      have howner : entry.owner ≠ tid := fun heq => hnot ⟨entry, hentry, heq⟩
      simp [howner, hr]

-- PROVES: REQ-KRN-001
/-- `apply` never fails and does to the table what the event is specified
to do. -/
@[step]
theorem apply_spec (tasks : Slice Task) (channels : Slice Channel) (signals : Slice Signal)
    (interrupts : Slice Interrupt) (event : kernel.Event) :
    kernel.apply tasks channels signals interrupts event ⦃ effect tasks' =>
      Applied tasks.val channels.val signals.val interrupts.val (tasks'.val, effect) event ⦄ := by
  unfold kernel.apply
  cases event <;> simp only []
  case Timer => simp [Applied, Caused, source]
  case Interrupt line =>
    step as ⟨effect, tasks', h⟩
    simp [Applied, Caused, source, h]
  case Enable tid line =>
    step as ⟨b, hb⟩
    split
    · have hrun := hb.mp ‹b = true›
      have hlt := Runs.lt hrun
      step as ⟨effect, tasks', h⟩
      simp [Applied, Caused, source, hrun, h]
    · have hrun : ¬ Runs tasks.val tid.val := fun h => ‹¬ b = true› (hb.mpr h)
      simp [Applied, source, hrun]
  case Sleep tid wakeAt =>
    step as ⟨b, hb⟩
    split
    · have hrun := hb.mp ‹b = true›
      have hlt := Runs.lt hrun
      step as ⟨t, back, ht, hback⟩
      simp [Applied, Caused, source, hrun, hback, set_state_eq hlt ht]
    · have hrun : ¬ Runs tasks.val tid.val := fun h => ‹¬ b = true› (hb.mpr h)
      simp [Applied, source, hrun]
  case Restart tid target =>
    step as ⟨b, hb⟩
    split
    · have hrun := hb.mp ‹b = true›
      have hlt := Runs.lt hrun
      step as ⟨effect, tasks', h⟩
      simp [Applied, Caused, source, hrun, h]
    · have hrun : ¬ Runs tasks.val tid.val := fun h => ‹¬ b = true› (hb.mpr h)
      simp [Applied, source, hrun]
  case Fault tid =>
    step as ⟨b, hb⟩
    split
    · have hrun := hb.mp ‹b = true›
      have hlt := Runs.lt hrun
      step as ⟨effect, tasks', hr⟩
      simp [Applied, Caused, source, hrun, hr]
    · have hrun : ¬ Runs tasks.val tid.val := fun h => ‹¬ b = true› (hb.mpr h)
      simp [Applied, source, hrun]
  case Send tid partner =>
    step as ⟨b, hb⟩
    split
    · have hrun := hb.mp ‹b = true›
      have hlt := Runs.lt hrun
      step as ⟨effect, tasks', h⟩
      simp [Applied, Caused, source, hrun, h]
    · have hrun : ¬ Runs tasks.val tid.val := fun h => ‹¬ b = true› (hb.mpr h)
      simp [Applied, source, hrun]
  case Receive tid limit =>
    step as ⟨b, hb⟩
    split
    · have hrun := hb.mp ‹b = true›
      have hlt := Runs.lt hrun
      step as ⟨effect, tasks', h⟩
      simpa [Applied, Caused, source, hrun] using h
    · have hrun : ¬ Runs tasks.val tid.val := fun h => ‹¬ b = true› (hb.mpr h)
      simp [Applied, source, hrun]
  case Reply tid partner =>
    step as ⟨b, hb⟩
    split
    · have hrun := hb.mp ‹b = true›
      have hlt := Runs.lt hrun
      step as ⟨effect, tasks', h⟩
      simp [Applied, Caused, source, hrun, h]
    · have hrun : ¬ Runs tasks.val tid.val := fun h => ‹¬ b = true› (hb.mpr h)
      simp [Applied, source, hrun]
  case Notify tid partner bits =>
    step as ⟨b, hb⟩
    split
    · have hrun := hb.mp ‹b = true›
      have hlt := Runs.lt hrun
      step as ⟨effect, tasks', h⟩
      simp [Applied, Caused, source, hrun, h]
    · have hrun : ¬ Runs tasks.val tid.val := fun h => ‹¬ b = true› (hb.mpr h)
      simp [Applied, source, hrun]

/-- `overrun` never fails: whatever but the interrupt of a device finds the
task that ran with a budget and nothing left of it is taken for the fault of
that task, and every other event for what it is. -/
@[step]
theorem overrun_spec (tasks : Slice Task) (ran : Option Usize) (event : kernel.Event) :
    kernel.overrun tasks ran event ⦃ taken =>
      Overrun tasks.val (answer ran) event taken ⦄ := by
  unfold kernel.overrun
  cases event <;> simp only []
  case Interrupt => simp [Overrun, Foreign]
  all_goals
    cases ran with
    | none => simp [Overrun]
    | some tid =>
      simp only []
      step as ⟨b, hb⟩
      split
      · simp only [WP.spec_ok, answer]
        exact .inl ⟨tid, by simp [Foreign], rfl, hb.mp ‹_›, rfl⟩
      · simp only [WP.spec_ok, answer]
        exact .inr ⟨rfl, fun _ t ht => by
          cases ht
          exact fun h => ‹¬ b = true› (hb.mpr h)⟩

/-- `sooner` never fails, and gives the earlier of two times. -/
@[step]
theorem sooner_spec (a b : Option U64) :
    kernel.sooner a b ⦃ r => deadline r = sooner (deadline a) (deadline b) ⦄ := by
  unfold kernel.sooner
  cases a <;> cases b <;> simp [sooner]
  split <;> simp <;> scalar_tac

-- PROVES: REQ-KRN-001
-- PROVES: REQ-BUD-001
-- PROVES: REQ-BUD-002
/-- `bill` never fails: it charges the task that the scheduler selects in
the table as it is found, and takes the event for what `Overrun` says. -/
@[step]
theorem bill_spec (tasks : Slice Task) (event : kernel.Event) (last now : U64) :
    kernel.bill tasks event last now ⦃ taken charged =>
      ∃ ran, PickNext tasks.val ran ∧ Billed tasks.val ran last.val now.val charged.val ∧
        Overrun charged.val ran event taken ⦄ := by
  unfold kernel.bill
  step as ⟨ran, hran⟩
  step as ⟨charged, hcharged⟩
  step as ⟨taken, htaken⟩
  have h : ∃ ran, PickNext tasks.val ran ∧ Billed tasks.val ran last.val now.val charged.val ∧
      Overrun charged.val ran event taken := ⟨answer ran, hran, hcharged, htaken⟩
  simpa using h

-- PROVES: REQ-KRN-001
/-- `decide` never fails: it applies the event, wakes every due sleeper and
gives the scheduler's answer for the table that this leaves. While a task
runs, the timer is for the earliest wake-up time and the processor does not
sleep; while none runs, both are what `Rest` says. -/
@[step]
theorem decide_spec (tasks : Slice Task) (channels : Slice Channel) (signals : Slice Signal)
    (interrupts : Slice Interrupt) (sleeps : Slice SleepState) (event : kernel.Event)
    (now : U64) :
    kernel.decide tasks channels signals interrupts sleeps event now ⦃ d tasks' =>
      (∃ applied, Applied tasks.val channels.val signals.val interrupts.val
          (applied, d.effect) event ∧ tasks'.val = applied.map (wake now.val)) ∧
        PickNext tasks'.val (answer d.run) ∧
        ∃ due, NextDeadline tasks'.val due ∧
          (d.run ≠ none → deadline d.wake_at = due ∧ answer d.sleep = some 0) ∧
          (d.run = none →
            Rest tasks'.val interrupts.val sleeps.val due now.val (answer d.sleep)
              (deadline d.wake_at)) ⦄ := by
  unfold kernel.decide
  step as ⟨effect, applied, happlied⟩
  step as ⟨tasks', htasks'⟩
  step as ⟨run, hrun⟩
  step as ⟨due, hdue⟩
  cases run with
  | none =>
    simp only []
    step as ⟨sleep, wakeAt, hrest⟩
    exact ⟨⟨applied.val, happlied, htasks'⟩, hrun, deadline due, hdue, by simp, fun _ => hrest⟩
  | some next =>
    simp only [WP.spec_ok]
    exact ⟨⟨applied.val, happlied, htasks'⟩, hrun, deadline due, hdue, fun _ => ⟨rfl, rfl⟩,
      by simp⟩

-- PROVES: REQ-KRN-001
-- PROVES: REQ-KRN-002
-- PROVES: REQ-BUD-001
-- PROVES: REQ-BUD-002
-- PROVES: REQ-BUD-003
-- PROVES: REQ-BUD-004
-- PROVES: REQ-TIME-001
-- PROVES: REQ-SUP-001
-- PROVES: REQ-SUP-002
-- PROVES: REQ-IPC-001
-- PROVES: REQ-IPC-002
-- PROVES: REQ-IPC-003
-- PROVES: REQ-IPC-006
-- PROVES: REQ-NTF-001
-- PROVES: REQ-NTF-002
-- PROVES: REQ-IRQ-001
-- PROVES: REQ-IRQ-002
-- PROVES: REQ-SLP-001
-- PROVES: REQ-SLP-002
-- PROVES: REQ-SLP-003
/-- `step` never fails and does what one kernel entry must do. -/
@[step]
theorem step_spec (tasks : Slice Task) (channels : Slice Channel) (signals : Slice Signal)
    (interrupts : Slice Interrupt) (sleeps : Slice SleepState) (event : kernel.Event)
    (last now : U64) :
    kernel.step tasks channels signals interrupts sleeps event last now ⦃ d tasks' =>
      Step tasks.val channels.val signals.val interrupts.val sleeps.val event last.val now.val
        tasks'.val (answer d.run) (deadline d.wake_at) (answer d.sleep) d.effect ⦄ := by
  unfold kernel.step
  step as ⟨taken, charged, ran, hran, hcharged, htaken⟩
  step as ⟨d, tasks', applied, happlied, htasks', hrun, due, hdue, hsome, hnone⟩
  have htable : ∃ ran charged taken applied, PickNext tasks.val ran ∧
      Billed tasks.val ran last.val now.val charged ∧ Overrun charged ran event taken ∧
      Applied charged channels.val signals.val interrupts.val (applied, d.effect) taken ∧
      tasks'.val = applied.map (wake now.val) :=
    ⟨ran, charged.val, taken, applied, hran, hcharged, htaken, happlied, htasks'⟩
  cases hd : d.run with
  | none =>
    simp only [WP.spec_ok]
    refine ⟨htable, ⟨due, hdue, ?_⟩, hrun⟩
    simpa [hd, answer] using hnone hd
  | some next =>
    simp only []
    step as ⟨expires, hexpires⟩
    step as ⟨wakeAt, hwake⟩
    obtain ⟨hdue', hsleep⟩ := hsome (by simp [hd])
    have hstep : Step tasks.val channels.val signals.val interrupts.val sleeps.val event
        last.val now.val tasks'.val (answer d.run) (deadline wakeAt) (answer d.sleep)
        d.effect :=
      ⟨htable, ⟨due, hdue, by simp [hd, answer, hwake, hexpires, hdue', hsleep]⟩, hrun⟩
    simpa [hd, answer] using hstep

/-! ## A faulted task runs again only if its supervisor restarts it -/

/-- A task that has faulted waits for nothing. -/
theorem waitsFor_faulted {t : Task} (hs : t.state = .Faulted) : waitsFor t = none := by
  simp [waitsFor, partnerOf, hs]

/-- Stopping a task leaves a task that has faulted as it is. -/
theorem stop_faulted {tasks : List Task} {tid i : Nat} {t : Task}
    (hi : tasks[i]? = some t) (hs : t.state = .Faulted) : (stop tasks tid)[i]? = some t := by
  have hrel : release tid t = t := release_other (by simp [waitsFor_faulted hs])
  have hset : setState .Faulted t = t := by
    cases t
    simp_all [setState]
  simp only [stop, List.getElem?_map, List.getElem?_modify]
  split <;> simp [hi, hrel, hset]

/-- Changing a task that has not faulted leaves every task that has. -/
theorem modify_faulted {tasks : List Task} {i j : Nat} {t u : Task} (f : Task → Task)
    (hi : tasks[i]? = some t) (hs : t.state = .Faulted)
    (hj : tasks[j]? = some u) (hu : u.state ≠ .Faulted) :
    (tasks.modify j f)[i]? = some t := by
  have hne : j ≠ i := by
    rintro rfl
    rw [hi] at hj
    cases hj
    exact hu hs
  simp [hne, hi]

/-- An event either does nothing, or the task that it comes from runs. -/
theorem Applied.cases {tasks : List Task} {channels : List Channel} {signals : List Signal}
    {interrupts : List Interrupt}
    {outcome : Outcome} {event : kernel.Event}
    (h : Applied tasks channels signals interrupts outcome event) :
    outcome = (tasks, .Nothing) ∨
      ((∀ tid, source event = some tid → Runs tasks tid) ∧
        Caused tasks channels signals interrupts outcome event) := by
  by_cases hrun : ∀ tid, source event = some tid → Runs tasks tid
  · exact .inr ⟨hrun, h.1 hrun⟩
  · simp only [not_forall] at hrun
    obtain ⟨tid, hsource, hnot⟩ := hrun
    exact .inl (h.2 ⟨tid, hsource, hnot⟩)

/-- Setting notifications leaves every task that has faulted as it is. -/
theorem setBits_faulted {tasks applied : List Task} {effect : kernel.Effect} {receiver : Usize}
    {bits : U32} {r : Task} (hr : tasks[receiver.val]? = some r)
    (h : (applied, effect) = setBits tasks receiver bits r.state) {i : Nat} {t : Task}
    (hi : tasks[i]? = some t) (hs : t.state = .Faulted) : applied[i]? = some t := by
  unfold Spec.setBits at h
  split at h
  · rename_i hstate
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact modify_faulted _ hi hs hr (by simp [hstate])
  · obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact hi
  · obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact modify_faulted _ hi hs hr (by simp_all)

/-- The fault of a task leaves every task that has faulted as it is. -/
theorem faulted_keeps {tasks applied : List Task} {effect : kernel.Effect} {tid : Nat}
    (h : (applied, effect) = Spec.faulted tasks tid) {i : Nat} {t : Task}
    (hi : tasks[i]? = some t) (hs : t.state = .Faulted) : applied[i]? = some t := by
  unfold Spec.faulted at h
  split at h
  · have hstop := stop_faulted (tid := tid) hi hs
    unfold reported at h
    split at h
    · obtain ⟨rfl, -⟩ := Prod.mk.inj h
      exact hstop
    · obtain ⟨rfl, -⟩ := Prod.mk.inj h
      exact hstop
    · split at h
      · rename_i sup hsup
        split at h
        · exact setBits_faulted hsup h hstop hs
        · obtain ⟨rfl, -⟩ := Prod.mk.inj h
          exact hstop
      · obtain ⟨rfl, -⟩ := Prod.mk.inj h
        exact hstop
  · obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact hi

/-- An event leaves every task that has faulted as it is, unless the event
is that the supervisor of the task, which runs, restarts it. -/
theorem Applied.faulted {tasks applied : List Task} {channels : List Channel}
    {signals : List Signal} {interrupts : List Interrupt} {effect : kernel.Effect}
    {event : kernel.Event}
    (h : Applied tasks channels signals interrupts (applied, effect) event) {i : Nat} {t : Task}
    (hi : tasks[i]? = some t) (hs : t.state = .Faulted) :
    applied[i]? = some t ∨
      ∃ tid partner, event = .Restart tid partner ∧ partner.val = i ∧
        supervisorOf t = some tid.val ∧ Runs tasks tid.val ∧
        applied[i]? = some (restarted t) := by
  have hcases := Applied.cases h
  clear h
  rcases hcases with h | ⟨hrun, h⟩
  · obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact .inl hi
  -- The task that the event comes from has not faulted: it runs.
  have running : ∀ tid, source event = some tid →
      ∃ u, tasks[tid]? = some u ∧ u.state ≠ .Faulted := by
    intro tid hsource
    obtain ⟨u, hu, hur⟩ := hrun tid hsource
    exact ⟨u, hu, by simp [show u.state = .Runnable from hur]⟩
  cases event <;> simp only [Caused] at h
  case Restart tid partner =>
    unfold restart at h
    split at h
    · rename_i target htarget
      split at h
      · rename_i hsup
        split at h
        · obtain ⟨rfl, -⟩ := Prod.mk.inj h
          by_cases hsame : partner.val = i
          · rw [hsame, hi] at htarget
            cases htarget
            exact .inr ⟨tid, partner, rfl, hsame, hsup, hrun tid.val rfl, by simp [hsame, hi]⟩
          · exact .inl (by simp [hsame, hi])
        · obtain ⟨rfl, -⟩ := Prod.mk.inj h
          exact .inl hi
      · exact .inl (faulted_keeps h hi hs)
    · exact .inl (faulted_keeps h hi hs)
  all_goals refine .inl ?_
  case Timer =>
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact hi
  case Sleep tid wakeAt =>
    obtain ⟨u, hu, hune⟩ := running tid.val rfl
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact modify_faulted _ hi hs hu hune
  case Fault tid =>
    exact faulted_keeps h hi hs
  case Send tid partner =>
    obtain ⟨u, hu, hune⟩ := running tid.val rfl
    unfold send at h
    split at h
    · rename_i receiver hreceiver
      split at h
      · split at h
        · rename_i hstate
          obtain ⟨rfl, -⟩ := Prod.mk.inj h
          have hmid := modify_faulted (setState .Runnable) hi hs hreceiver (by simp [hstate])
          have hu' : ∃ v, (tasks.modify partner.val (setState .Runnable))[tid.val]? = some v ∧
              v.state ≠ .Faulted := by
            by_cases hsame : partner.val = tid.val
            · exact ⟨setState .Runnable u, by simp [hsame, hu],
                by simp [setState]⟩
            · exact ⟨u, by simp [hsame, hu], hune⟩
          obtain ⟨v, hv, hvne⟩ := hu'
          exact modify_faulted _ hmid hs hv hvne
        · obtain ⟨rfl, -⟩ := Prod.mk.inj h
          exact hi
        · obtain ⟨rfl, -⟩ := Prod.mk.inj h
          exact modify_faulted _ hi hs hu hune
      · exact faulted_keeps h hi hs
    · exact faulted_keeps h hi hs
  case Receive tid limit =>
    obtain ⟨u, hu, hune⟩ := running tid.val rfl
    obtain ⟨t0, -, h⟩ := h
    split at h
    · obtain ⟨sender, hsender, h⟩ := h
      cases sender with
      | none =>
        obtain ⟨rfl, -⟩ := Prod.mk.inj h
        exact modify_faulted _ hi hs hu hune
      | some sender =>
        obtain ⟨rfl, -⟩ := Prod.mk.inj h
        obtain ⟨v, hv, hvs, -⟩ := hsender
        exact modify_faulted _ hi hs hv (by simp [hvs])
    · obtain ⟨rfl, -⟩ := Prod.mk.inj h
      exact modify_faulted _ hi hs hu hune
  case Notify tid partner bits =>
    unfold notify at h
    split at h
    · rename_i receiver hreceiver
      split at h
      · exact setBits_faulted hreceiver h hi hs
      · exact faulted_keeps h hi hs
    · exact faulted_keeps h hi hs
  case Interrupt line =>
    unfold interrupt at h
    split at h
    · split at h
      · rename_i owner howner
        split at h
        · exact setBits_faulted howner h hi hs
        · obtain ⟨rfl, -⟩ := Prod.mk.inj h
          exact hi
      · obtain ⟨rfl, -⟩ := Prod.mk.inj h
        exact hi
    · obtain ⟨rfl, -⟩ := Prod.mk.inj h
      exact hi
  case Enable tid line =>
    unfold enable at h
    split at h
    · split at h
      · obtain ⟨rfl, -⟩ := Prod.mk.inj h
        exact hi
      · exact faulted_keeps h hi hs
    · exact faulted_keeps h hi hs
  case Reply tid partner =>
    unfold reply at h
    split at h
    · rename_i client hclient
      split at h
      · rename_i hstate
        obtain ⟨rfl, -⟩ := Prod.mk.inj h
        exact modify_faulted _ hi hs hclient (by simp [hstate])
      · exact faulted_keeps h hi hs
    · exact faulted_keeps h hi hs

/-! ### Charging changes nothing but an account -/

/-- A charged task has the state and the notifications that it had. -/
theorem Charged.alike {last now : Nat} {t t' : Task} (h : Charged last now t t') :
    t'.state = t.state ∧ t'.pending = t.pending := by
  unfold Charged at h
  split at h
  · subst h
    exact ⟨rfl, rfl⟩
  · obtain ⟨left, ending, rfl, -⟩ := h
    exact ⟨rfl, rfl⟩

/-- What charging leaves at each place of the table: what was there, or, at
the place of the task that ran, that task charged. -/
theorem Billed.getElem {tasks charged : List Task} {ran : Option Nat} {last now : Nat}
    (h : Billed tasks ran last now charged) (i : Nat) :
    charged[i]? = tasks[i]? ∨
      ∃ t t', ran = some i ∧ tasks[i]? = some t ∧ charged[i]? = some t' ∧
        Charged last now t t' := by
  unfold Billed at h
  cases ran with
  | none => exact .inl (by rw [h])
  | some tid =>
    simp only at h
    cases hget : tasks[tid]? with
    | none =>
      rw [hget] at h
      exact .inl (by rw [h])
    | some t =>
      rw [hget] at h
      obtain ⟨t', hcharged, rfl⟩ := h
      by_cases hsame : tid = i
      · subst hsame
        have hlt := (List.getElem?_eq_some_iff.mp hget).1
        exact .inr ⟨t, t', rfl, hget, by simp [hlt], hcharged⟩
      · exact .inl (by simp [hsame])

/-- Every task of the charged table is the task of the table before at its
place, with the state and the notifications that it had. -/
theorem Billed.before {tasks charged : List Task} {ran : Option Nat} {last now : Nat}
    (h : Billed tasks ran last now charged) {i : Nat} {t' : Task} (hi : charged[i]? = some t') :
    ∃ t, tasks[i]? = some t ∧ t'.state = t.state ∧ t'.pending = t.pending := by
  rcases Billed.getElem h i with heq | ⟨t, u, -, ht, hu, hc⟩
  · exact ⟨t', by rw [← heq, hi], rfl, rfl⟩
  · rw [hi] at hu
    cases hu
    exact ⟨t, ht, Charged.alike hc⟩

/-- A task that has faulted has not run, and is charged nothing. -/
theorem Billed.faulted {tasks charged : List Task} {ran : Option Nat} {last now : Nat}
    (h : Billed tasks ran last now charged) (hran : PickNext tasks ran) {i : Nat} {t : Task}
    (hi : tasks[i]? = some t) (hs : t.state = .Faulted) : charged[i]? = some t := by
  rcases Billed.getElem h i with heq | ⟨u, u', hrun, hu, -, -⟩
  · rw [heq, hi]
  · subst hrun
    obtain ⟨v, hv, hr, -⟩ := hran
    rw [hi] at hv
    cases hv
    simp [Runnable, hs] at hr

/-- A task that runs in the charged table ran in the table before. -/
theorem Billed.runs {tasks charged : List Task} {ran : Option Nat} {last now : Nat}
    (h : Billed tasks ran last now charged) {tid : Nat} (hr : Runs charged tid) :
    Runs tasks tid := by
  obtain ⟨t', ht', hrun⟩ := hr
  obtain ⟨t, ht, hstate, -⟩ := Billed.before h ht'
  exact ⟨t, ht, by simpa [Runnable, hstate] using hrun⟩

/-- Charging keeps the channels respected. -/
theorem Billed.permitted {tasks charged : List Task} {ran : Option Nat} {last now : Nat}
    {channels : List Channel} (h : Billed tasks ran last now charged)
    (hw : WaitsPermitted tasks channels) : WaitsPermitted charged channels := by
  intro i t' p hi hp
  obtain ⟨t, ht, hstate, -⟩ := Billed.before h hi
  exact hw i t p ht (by simpa [waitsFor, hstate] using hp)

/-- Charging leaves no task waiting for a message with a notification. -/
theorem Billed.attentive {tasks charged : List Task} {ran : Option Nat} {last now : Nat}
    (h : Billed tasks ran last now charged) (ha : Attentive tasks) : Attentive charged := by
  intro t' hmem hs
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hmem
  obtain ⟨t, ht, hstate, hpending⟩ := Billed.before h hi
  obtain ⟨limit, hs⟩ := hs
  rw [hpending]
  exact ha t (List.mem_of_getElem? ht) ⟨limit, by rw [← hstate]; exact hs⟩

/-- An event that the kernel takes for a restart is one. -/
theorem Overrun.restart {tasks : List Task} {ran : Option Nat} {event taken : kernel.Event}
    (h : Overrun tasks ran event taken) {tid partner : Usize}
    (ht : taken = .Restart tid partner) : event = .Restart tid partner := by
  rcases h with ⟨_, -, -, -, rfl⟩ | ⟨rfl, -⟩
  · cases ht
  · exact ht

/-- What `Step` specifies implies containment of faults. -/
theorem Step.contained {tasks tasks' : List Task} {channels : List Channel}
    {signals : List Signal} {interrupts : List Interrupt} {sleeps : List SleepState}
    {event : kernel.Event} {last now : Nat} {run wakeAt sleep : Option Nat}
    {effect : kernel.Effect}
    (h : Step tasks channels signals interrupts sleeps event last now tasks' run wakeAt sleep
      effect) :
    Contained tasks tasks' event now run := by
  constructor
  · intro i t hi hf
    obtain ⟨ran, charged, taken, applied, hran, hbilled, htaken, happlied, rfl⟩ := h.table
    have hi' := Billed.faulted hbilled hran hi hf
    rcases Applied.faulted happlied hi' hf with
      hkept | ⟨tid, partner, hevent, hsame, hsup, hrun, hnew⟩
    · exact .inl (by simp [hkept, wake_faulted hf])
    · exact .inr ⟨tid, partner, Overrun.restart htaken hevent, hsame, hsup, Billed.runs hbilled hrun,
        by simp [hnew]⟩
  · intro i hrun
    have hnext := h.run
    rw [hrun] at hnext
    obtain ⟨t, ht, hr, _⟩ := hnext
    exact ⟨t, ht, hr⟩

-- PROVES: REQ-FLT-001
-- PROVES: REQ-SUP-002
/-- `step` never selects a faulted task, and revives one only when its
supervisor, which runs, restarts it. Using a budget up is a fault like any
other: the task stays stopped until then. -/
theorem step_contains_faults (tasks : Slice Task) (channels : Slice Channel)
    (signals : Slice Signal) (interrupts : Slice Interrupt) (sleeps : Slice SleepState)
    (event : kernel.Event) (last now : U64) :
    kernel.step tasks channels signals interrupts sleeps event last now ⦃ d tasks' =>
      Contained tasks.val tasks'.val event now.val (answer d.run) ⦄ := by
  apply WP.spec_mono (step_spec tasks channels signals interrupts sleeps event last now)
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
  rcases state with _ | _ | _ | (_ | _) | _ | _ <;> simp [global_simps, task.kept]

-- PROVES: REQ-KRN-001
-- PROVES: REQ-KRN-003
/-- `restore` never fails, and returns a state exactly for what is the
stored form of that state: anything else it refuses. -/
@[step]
theorem restore_spec (s : Stored) :
    task.restore s ⦃ r => ∀ state, r = some state ↔ s = stored state ⦄ := by
  unfold task.restore
  obtain ⟨kind, time, partner⟩ := s
  simp only [global_simps]
  split_ifs <;> simp only [WP.spec_ok] <;> intro state <;>
    rcases state with _ | _ | _ | (_ | _) | _ | _ <;> simp_all [stored]

/-- The loop of `settled`. Invariant: `ok1` says whether none of the first
`i` tasks waits for a time before `last`. -/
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
    step as ⟨o, ho⟩
    cases o with
    | none =>
      have hw : wakeTime t = none := by simpa using ho.symm
      clear ho
      simp only []
      step as ⟨i2, hi2⟩
      refine ⟨?_, by scalar_tac⟩
      simp_all [forall_take_succ hlt]
    | some wakeAt =>
      have hw : wakeTime t = some wakeAt.val := by simpa using ho.symm
      clear ho
      simp only []
      split <;> step as ⟨i2, hi2⟩ <;> refine ⟨?_, by scalar_tac⟩ <;>
        simp_all [forall_take_succ hlt]

@[step]
theorem settled_spec (tasks : Slice Task) (last : U64) :
    kernel.settled tasks last
      ⦃ r => r = true ↔ ∀ t ∈ tasks.val, ∀ w, wakeTime t = some w → last.val ≤ w ⦄ := by
  unfold kernel.settled
  apply settled_loop_spec
  simp

/-- What `waits_permitted` has checked once it has looked at the first `n`
tasks. -/
def WaitsPermittedUpTo (tasks : List Task) (channels : List Channel) (n : Nat) : Prop :=
  ∀ (i : Nat) (t : Task) (partner : Nat), i < n → tasks[i]? = some t →
    waitsFor t = some partner → Permitted channels i partner

/-- One more task to look at. -/
theorem waitsPermittedUpTo_succ {tasks : List Task} {channels : List Channel} {n : Nat}
    {t : Task} (ht : tasks[n]? = some t) :
    WaitsPermittedUpTo tasks channels (n + 1) ↔
      WaitsPermittedUpTo tasks channels n ∧
        ∀ partner, waitsFor t = some partner → Permitted channels n partner := by
  constructor
  · intro h
    exact ⟨fun i u p hi => h i u p (by omega), fun p hp => h n t p (by omega) ht hp⟩
  · rintro ⟨hbefore, hthis⟩ i u p hi hu hp
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact hbefore i u p hi hu hp
    · rw [ht] at hu
      cases hu
      exact hthis p hp

/-- The loop of `waits_permitted`. Invariant: `ok1` says whether each of
the first `i` tasks, if it waits for a task, has a channel to it. -/
theorem waits_permitted_loop_spec (tasks : Slice Task) (channels : Slice Channel)
    (ok1 : Bool) (i : Usize)
    (h : ok1 = true ↔ WaitsPermittedUpTo tasks.val channels.val i.val) :
    kernel.waits_permitted_loop tasks channels ok1 i
      ⦃ r => r = true ↔ WaitsPermitted tasks.val channels.val ⦄ := by
  unfold kernel.waits_permitted_loop
  apply loop.spec_decr_nat (fun p => tasks.length - p.2.val)
    (fun p => p.1 = true ↔ WaitsPermittedUpTo tasks.val channels.val p.2.val) _ _ _ ?_ h
  rintro ⟨ok1, i⟩ h
  simp only [kernel.waits_permitted_loop.body]
  simp only at h
  split
  case isFalse =>
    have hall : ∀ j (t : Task), tasks.val[j]? = some t → j < i.val := by
      intro j t hj
      have := (List.getElem?_eq_some_iff.mp hj).1
      scalar_tac
    have hiff : WaitsPermittedUpTo tasks.val channels.val i.val ↔
        WaitsPermitted tasks.val channels.val :=
      ⟨fun h j t p hj hw => h j t p (hall j t hj) hj hw, fun h j t p _ hj hw => h j t p hj hw⟩
    simp_all
  case isTrue =>
    have hlt : i.val < tasks.val.length := by scalar_tac
    step as ⟨t, ht⟩
    have hget : tasks.val[i.val]? = some t := by simp [ht, hlt]
    have hsucc := waitsPermittedUpTo_succ (channels := channels.val) hget
    step as ⟨o, ho⟩
    have hw : waitsFor t = answer o := by simp [waitsFor, ho, ht]
    cases o with
    | none =>
      simp only []
      step as ⟨i2, hi2⟩
      refine ⟨?_, by scalar_tac⟩
      rw [hi2, hsucc]
      simp [hw, h]
    | some partner =>
      simp only []
      step as ⟨b, hb⟩
      have hthis : (∀ p, waitsFor t = some p → Permitted channels.val i.val p) ↔ b = true := by
        rw [hb, hw]
        simp [answer]
      split <;> step as ⟨i2, hi2⟩ <;> refine ⟨?_, by scalar_tac⟩ <;>
        rw [hi2, hsucc, hthis] <;> simp_all

@[step]
theorem waits_permitted_spec (tasks : Slice Task) (channels : Slice Channel) :
    kernel.waits_permitted tasks channels
      ⦃ r => r = true ↔ WaitsPermitted tasks.val channels.val ⦄ := by
  unfold kernel.waits_permitted
  apply waits_permitted_loop_spec
  simp [WaitsPermittedUpTo]

/-- The loop of `attentive`. Invariant: `ok1` says whether none of the
first `i` tasks waits for a message although it has a notification. -/
theorem attentive_loop_spec (tasks : Slice Task) (ok1 : Bool) (i : Usize)
    (h : ok1 = true ↔ Attentive (tasks.val.take i.val)) :
    kernel.attentive_loop tasks ok1 i ⦃ r => r = true ↔ Attentive tasks.val ⦄ := by
  unfold kernel.attentive_loop
  apply loop.spec_decr_nat (fun p => tasks.length - p.2.val)
    (fun p => p.1 = true ↔ Attentive (tasks.val.take p.2.val)) _ _ _ ?_ h
  rintro ⟨ok1, i⟩ h
  simp only [kernel.attentive_loop.body]
  simp only at h
  split
  case isFalse =>
    have : tasks.val.take i.val = tasks.val := List.take_of_length_le (by scalar_tac)
    simp_all
  case isTrue =>
    have hlt : i.val < tasks.val.length := by scalar_tac
    step as ⟨t, ht⟩
    cases hs : t.state <;> simp only []
    case Receiving limit =>
      split <;> step as ⟨i2, hi2⟩ <;> refine ⟨?_, by scalar_tac⟩ <;>
        simp_all [Attentive, Listens, forall_take_succ hlt]
      intros
      scalar_tac
    all_goals
      step as ⟨i2, hi2⟩
      refine ⟨?_, by scalar_tac⟩
      simp_all [Attentive, Listens, forall_take_succ hlt]

@[step]
theorem attentive_spec (tasks : Slice Task) :
    kernel.attentive tasks ⦃ r => r = true ↔ Attentive tasks.val ⦄ := by
  unfold kernel.attentive
  apply attentive_loop_spec
  simp [Attentive]

-- PROVES: REQ-KRN-001
-- PROVES: REQ-KRN-003
-- PROVES: REQ-NTF-003
-- PROVES: REQ-IPC-004
/-- `consistent` never fails and says whether the state is as every kernel
entry leaves it. -/
@[step]
theorem consistent_spec (tasks : Slice Task) (channels : Slice Channel)
    (current : Option Usize) (last : U64) :
    kernel.consistent tasks channels current last
      ⦃ r => r = true ↔ Consistent tasks.val channels.val (answer current) last.val ⦄ := by
  unfold kernel.consistent
  step as ⟨settled, hsettled⟩
  split
  · have hs := hsettled.mp ‹settled = true›
    step as ⟨permitted, hpermitted⟩
    split
    · have hp := hpermitted.mp ‹permitted = true›
      step as ⟨attentive, hattentive⟩
      split
      · have ha := hattentive.mp ‹attentive = true›
        step as ⟨next, hnext⟩
        have key : ∀ c : Option Usize,
            Consistent tasks.val channels.val (answer c) last.val ↔ c = next := by
          intro c
          constructor
          · intro hc
            have := MostUrgent.unique hc.current hnext
            cases c <;> cases next <;> simp_all [answer]
            scalar_tac
          · rintro rfl
            exact ⟨hs, hp, ha, hnext⟩
        have keyNone := key none
        have keySome := fun tid : Usize => key (some tid)
        simp only [answer, Option.map_none, Option.map_some] at keyNone keySome
        cases next <;> cases current <;> simp [keyNone, keySome]
      · have : ¬ Consistent tasks.val channels.val (answer current) last.val :=
          fun hc => ‹¬ attentive = true› (hattentive.mpr hc.attentive)
        simp [this]
    · have : ¬ Consistent tasks.val channels.val (answer current) last.val :=
        fun hc => ‹¬ permitted = true› (hpermitted.mpr hc.permitted)
      simp [this]
  · have : ¬ Consistent tasks.val channels.val (answer current) last.val :=
      fun hc => ‹¬ settled = true› (hsettled.mpr hc.settled)
    simp [this]

/-! ## What a kernel entry leaves -/

/-- A task that still waits for a time after a timer expiry at `now` waits
until later than `now`. -/
theorem wakeTime_wake {now w : Nat} {t : Task} (h : wakeTime (wake now t) = some w) :
    now < w := by
  cases hw : wakeTime t with
  | none =>
    rw [wake_awake hw, hw] at h
    cases h
  | some time =>
    by_cases hle : time ≤ now
    · rw [wake_due hw hle] at h
      simp [wakeTime] at h
    · rw [wake_not_due hw hle, hw] at h
      cases h
      omega

/-- A task that waits after a timer expiry waited before it. -/
theorem waitsFor_wake {now : Nat} {t : Task} : waitsFor (wake now t) = waitsFor t := by
  cases hw : wakeTime t with
  | none => rw [wake_awake hw]
  | some time =>
    by_cases hle : time ≤ now
    · rw [wake_due hw hle]
      unfold wakeTime at hw
      unfold waitsFor
      cases hs : t.state <;> simp_all [partnerOf]
    · rw [wake_not_due hw hle]

/-- Changing tasks in a way that makes none wait keeps the channels
respected. -/
theorem WaitsPermitted.map {tasks : List Task} {channels : List Channel}
    (h : WaitsPermitted tasks channels) {f : Task → Task}
    (hf : ∀ t p, waitsFor (f t) = some p → waitsFor t = some p) :
    WaitsPermitted (tasks.map f) channels := by
  intro i t p hi hp
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hi
  obtain ⟨u, hu, rfl⟩ := hi
  exact h i u p hu (hf u p hp)

/-- Giving a task a state keeps the channels respected, if in that state it
waits for no task or for one that it has a channel to. -/
theorem WaitsPermitted.modify {tasks : List Task} {channels : List Channel}
    (h : WaitsPermitted tasks channels) {j : Nat} {state : TaskState}
    (hs : ∀ p, partnerOf state = some p → Permitted channels j p) :
    WaitsPermitted (tasks.modify j (setState state)) channels := by
  intro i t p hi hp
  by_cases hji : j = i
  · subst hji
    have : ∃ u, tasks[j]? = some u ∧ setState state u = t := by
      simpa [List.getElem?_modify] using hi
    obtain ⟨u, -, rfl⟩ := this
    exact hs p (by simpa [waitsFor, setState] using hp)
  · have : tasks[i]? = some t := by simpa [List.getElem?_modify, hji] using hi
    exact h i t p this hp

/-- Changing a task in a way that leaves what it waits for keeps the
channels respected. -/
theorem WaitsPermitted.keep {tasks : List Task} {channels : List Channel}
    (h : WaitsPermitted tasks channels) {j : Nat} {f : Task → Task}
    (hf : ∀ t, waitsFor (f t) = waitsFor t) : WaitsPermitted (tasks.modify j f) channels := by
  intro i t p hi hp
  by_cases hji : j = i
  · subst hji
    have : ∃ u, tasks[j]? = some u ∧ f u = t := by
      simpa [List.getElem?_modify] using hi
    obtain ⟨u, hu, rfl⟩ := this
    exact h j u p hu (by rwa [hf] at hp)
  · have : tasks[i]? = some t := by simpa [List.getElem?_modify, hji] using hi
    exact h i t p this hp

/-- Stopping a task keeps the channels respected. -/
theorem WaitsPermitted.stop {tasks : List Task} {channels : List Channel}
    (h : WaitsPermitted tasks channels) (tid : Nat) :
    WaitsPermitted (stop tasks tid) channels := by
  refine WaitsPermitted.map (WaitsPermitted.modify (state := .Faulted) h (by simp [partnerOf])) ?_
  intro t p hp
  unfold release at hp
  split at hp
  · simp [waitsFor, partnerOf, setState] at hp
  · exact hp

/-- Setting notifications keeps the channels respected. -/
theorem WaitsPermitted.setBits {tasks applied : List Task} {channels : List Channel}
    (hw : WaitsPermitted tasks channels) {effect : kernel.Effect} {receiver : Usize}
    {bits : U32} {state : TaskState}
    (h : (applied, effect) = Spec.setBits tasks receiver bits state) :
    WaitsPermitted applied channels := by
  unfold Spec.setBits at h
  split at h
  · obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact WaitsPermitted.modify hw (by simp [partnerOf])
  · obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact hw
  · obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact WaitsPermitted.keep hw (fun t => by simp [waitsFor, notified])

/-- The fault of a task keeps the channels respected. -/
theorem WaitsPermitted.fault {tasks applied : List Task} {channels : List Channel}
    (hw : WaitsPermitted tasks channels) {effect : kernel.Effect} {tid : Nat}
    (h : (applied, effect) = Spec.faulted tasks tid) : WaitsPermitted applied channels := by
  unfold Spec.faulted at h
  split at h
  · have hstop := WaitsPermitted.stop hw tid
    unfold reported at h
    split at h
    · obtain ⟨rfl, -⟩ := Prod.mk.inj h
      exact hstop
    · obtain ⟨rfl, -⟩ := Prod.mk.inj h
      exact hstop
    · split at h
      · split at h
        · exact WaitsPermitted.setBits hstop h
        · obtain ⟨rfl, -⟩ := Prod.mk.inj h
          exact hstop
      · obtain ⟨rfl, -⟩ := Prod.mk.inj h
        exact hstop
  · obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact hw

/-- Starting a task anew keeps the channels respected. -/
theorem WaitsPermitted.restart {tasks : List Task} {channels : List Channel}
    (h : WaitsPermitted tasks channels) (j : Nat) :
    WaitsPermitted (tasks.modify j restarted) channels := by
  intro i t p hi hp
  by_cases hji : j = i
  · subst hji
    have : ∃ u, tasks[j]? = some u ∧ restarted u = t := by
      simpa [List.getElem?_modify] using hi
    obtain ⟨u, -, rfl⟩ := this
    simp only [waitsFor, partnerOf, restarted] at hp
    split_ifs at hp
  · have : tasks[i]? = some t := by simpa [List.getElem?_modify, hji] using hi
    exact h i t p this hp

/-- An event keeps the channels respected. -/
theorem Applied.permitted {tasks applied : List Task} {channels : List Channel}
    {signals : List Signal} {interrupts : List Interrupt} {effect : kernel.Effect}
    {event : kernel.Event}
    (h : Applied tasks channels signals interrupts (applied, effect) event)
    (hw : WaitsPermitted tasks channels) : WaitsPermitted applied channels := by
  have hcases := Applied.cases h
  clear h
  rcases hcases with h | ⟨-, h⟩
  · obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact hw
  cases event <;> simp only [Caused] at h
  case Timer =>
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact hw
  case Sleep tid wakeAt =>
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact WaitsPermitted.modify hw (by simp [partnerOf])
  case Fault tid =>
    exact WaitsPermitted.fault hw h
  case Restart tid partner =>
    unfold restart at h
    split at h
    · split at h
      · split at h
        · obtain ⟨rfl, -⟩ := Prod.mk.inj h
          exact WaitsPermitted.restart hw _
        · obtain ⟨rfl, -⟩ := Prod.mk.inj h
          exact hw
      · exact WaitsPermitted.fault hw h
    · exact WaitsPermitted.fault hw h
  case Send tid partner =>
    unfold send at h
    split at h
    · split at h
      · rename_i hpermitted
        split at h
        · obtain ⟨rfl, -⟩ := Prod.mk.inj h
          refine WaitsPermitted.modify
            (WaitsPermitted.modify (state := .Runnable) hw (by simp [partnerOf])) ?_
          simp [partnerOf, hpermitted]
        · obtain ⟨rfl, -⟩ := Prod.mk.inj h
          exact hw
        · obtain ⟨rfl, -⟩ := Prod.mk.inj h
          refine WaitsPermitted.modify hw ?_
          simp [partnerOf, hpermitted]
      · exact WaitsPermitted.fault hw h
    · exact WaitsPermitted.fault hw h
  case Receive tid limit =>
    obtain ⟨t0, -, h⟩ := h
    split at h
    · obtain ⟨sender, hsender, h⟩ := h
      cases sender with
      | none =>
        obtain ⟨rfl, -⟩ := Prod.mk.inj h
        exact WaitsPermitted.modify hw (by simp [partnerOf])
      | some sender =>
        obtain ⟨rfl, -⟩ := Prod.mk.inj h
        obtain ⟨v, hv, hvs, -⟩ := hsender
        refine WaitsPermitted.modify hw ?_
        have := hw sender.val v tid.val hv (by simp [waitsFor, partnerOf, hvs])
        simpa [partnerOf] using this
    · obtain ⟨rfl, -⟩ := Prod.mk.inj h
      exact WaitsPermitted.keep hw (fun t => by simp [waitsFor, heard])
  case Notify tid partner bits =>
    unfold notify at h
    split at h
    · split at h
      · exact WaitsPermitted.setBits hw h
      · exact WaitsPermitted.fault hw h
    · exact WaitsPermitted.fault hw h
  case Interrupt line =>
    unfold interrupt at h
    split at h
    · split at h
      · split at h
        · exact WaitsPermitted.setBits hw h
        · obtain ⟨rfl, -⟩ := Prod.mk.inj h
          exact hw
      · obtain ⟨rfl, -⟩ := Prod.mk.inj h
        exact hw
    · obtain ⟨rfl, -⟩ := Prod.mk.inj h
      exact hw
  case Enable tid line =>
    unfold enable at h
    split at h
    · split at h
      · obtain ⟨rfl, -⟩ := Prod.mk.inj h
        exact hw
      · exact WaitsPermitted.fault hw h
    · exact WaitsPermitted.fault hw h
  case Reply tid partner =>
    unfold reply at h
    split at h
    · split at h
      · obtain ⟨rfl, -⟩ := Prod.mk.inj h
        exact WaitsPermitted.modify hw (by simp [partnerOf])
      · exact WaitsPermitted.fault hw h
    · exact WaitsPermitted.fault hw h

/-- Changing every task in a way that makes none wait for a message, and
leaves the notifications of those that do, keeps the tasks attentive. -/
theorem Attentive.map {tasks : List Task} (h : Attentive tasks) {f : Task → Task}
    (hf : ∀ t, Listens (f t) → Listens t ∧ (f t).pending = t.pending) :
    Attentive (tasks.map f) := by
  intro t ht hs
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  obtain ⟨hus, hp⟩ := hf u hs
  rw [hp]
  exact h u hu hus

/-- Changing one task keeps the tasks attentive, if afterwards it does not
wait for a message with a notification. -/
theorem Attentive.modify {tasks : List Task} (h : Attentive tasks) {j : Nat} {f : Task → Task}
    (hf : ∀ u, tasks[j]? = some u → Listens (f u) → (f u).pending = 0#u32) :
    Attentive (tasks.modify j f) := by
  intro t ht hs
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ht
  by_cases hji : j = i
  · subst hji
    have : ∃ u, tasks[j]? = some u ∧ f u = t := by
      simpa [List.getElem?_modify] using hi
    obtain ⟨u, hu, rfl⟩ := this
    exact hf u hu hs
  · have : tasks[i]? = some t := by simpa [List.getElem?_modify, hji] using hi
    exact h t (List.mem_of_getElem? this) hs

/-- Stopping a task keeps the tasks attentive. -/
theorem Attentive.stop {tasks : List Task} (h : Attentive tasks) (tid : Nat) :
    Attentive (stop tasks tid) := by
  refine Attentive.map (Attentive.modify h (by intro u _ hs; simp [setState, Listens] at hs)) ?_
  intro t hs
  by_cases hw : waitsFor t = some tid
  · simp [release, hw, setState, Listens] at hs
  · simpa [release, hw] using hs

/-- Setting notifications keeps the tasks attentive. -/
theorem Attentive.setBits {tasks applied : List Task} (ha : Attentive tasks)
    {effect : kernel.Effect} {receiver : Usize} {bits : U32} {r : Task}
    (hr : tasks[receiver.val]? = some r)
    (h : (applied, effect) = Spec.setBits tasks receiver bits r.state) : Attentive applied := by
  unfold Spec.setBits at h
  split at h
  · obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact Attentive.modify ha (by intro u _ hs; simp [setState, Listens] at hs)
  · obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact ha
  · obtain ⟨rfl, -⟩ := Prod.mk.inj h
    refine Attentive.modify ha ?_
    intro u hu hs
    rw [hr] at hu
    cases hu
    simp_all [notified, Listens]

/-- The fault of a task keeps the tasks attentive. -/
theorem Attentive.fault {tasks applied : List Task} (ha : Attentive tasks)
    {effect : kernel.Effect} {tid : Nat}
    (h : (applied, effect) = Spec.faulted tasks tid) : Attentive applied := by
  unfold Spec.faulted at h
  split at h
  · have hstop := Attentive.stop ha tid
    unfold reported at h
    split at h
    · obtain ⟨rfl, -⟩ := Prod.mk.inj h
      exact hstop
    · obtain ⟨rfl, -⟩ := Prod.mk.inj h
      exact hstop
    · split at h
      · rename_i sup hsup
        split at h
        · exact Attentive.setBits hstop hsup h
        · obtain ⟨rfl, -⟩ := Prod.mk.inj h
          exact hstop
      · obtain ⟨rfl, -⟩ := Prod.mk.inj h
        exact hstop
  · obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact ha

/-- An event keeps the tasks attentive. -/
theorem Applied.attentive {tasks applied : List Task} {channels : List Channel}
    {signals : List Signal} {interrupts : List Interrupt} {effect : kernel.Effect}
    {event : kernel.Event}
    (h : Applied tasks channels signals interrupts (applied, effect) event)
    (ha : Attentive tasks) : Attentive applied := by
  have hcases := Applied.cases h
  clear h
  rcases hcases with h | ⟨-, h⟩
  · obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact ha
  cases event <;> simp only [Caused] at h
  case Timer =>
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact ha
  case Sleep tid wakeAt =>
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact Attentive.modify ha (by intro u _ hs; simp [setState, Listens] at hs)
  case Fault tid =>
    exact Attentive.fault ha h
  case Restart tid partner =>
    unfold restart at h
    split at h
    · split at h
      · split at h
        · obtain ⟨rfl, -⟩ := Prod.mk.inj h
          exact Attentive.modify ha (by
            intro u _ hs
            obtain ⟨limit, hs⟩ := hs
            simp only [restarted] at hs
            split_ifs at hs)
        · obtain ⟨rfl, -⟩ := Prod.mk.inj h
          exact ha
      · exact Attentive.fault ha h
    · exact Attentive.fault ha h
  case Send tid partner =>
    unfold send at h
    split at h
    · split at h
      · split at h
        · obtain ⟨rfl, -⟩ := Prod.mk.inj h
          exact Attentive.modify
            (Attentive.modify ha (by intro u _ hs; simp [setState, Listens] at hs))
            (by intro u _ hs; simp [setState, Listens] at hs)
        · obtain ⟨rfl, -⟩ := Prod.mk.inj h
          exact ha
        · obtain ⟨rfl, -⟩ := Prod.mk.inj h
          exact Attentive.modify ha (by intro u _ hs; simp [setState, Listens] at hs)
      · exact Attentive.fault ha h
    · exact Attentive.fault ha h
  case Receive tid limit =>
    obtain ⟨t, ht, h⟩ := h
    split at h
    · rename_i hz
      obtain ⟨sender, -, h⟩ := h
      cases sender with
      | none =>
        obtain ⟨rfl, -⟩ := Prod.mk.inj h
        refine Attentive.modify ha ?_
        intro u hu _
        rw [ht] at hu
        cases hu
        simpa [setState] using hz
      | some sender =>
        obtain ⟨rfl, -⟩ := Prod.mk.inj h
        exact Attentive.modify ha (by intro u _ hs; simp [setState, Listens] at hs)
    · obtain ⟨rfl, -⟩ := Prod.mk.inj h
      exact Attentive.modify ha (by intro u _ _; simp [heard])
  case Reply tid partner =>
    unfold reply at h
    split at h
    · split at h
      · obtain ⟨rfl, -⟩ := Prod.mk.inj h
        exact Attentive.modify ha (by intro u _ hs; simp [setState, Listens] at hs)
      · exact Attentive.fault ha h
    · exact Attentive.fault ha h
  case Notify tid partner bits =>
    unfold notify at h
    split at h
    · rename_i receiver hreceiver
      split at h
      · exact Attentive.setBits ha hreceiver h
      · exact Attentive.fault ha h
    · exact Attentive.fault ha h
  case Interrupt line =>
    unfold interrupt at h
    split at h
    · split at h
      · rename_i owner howner
        split at h
        · exact Attentive.setBits ha howner h
        · obtain ⟨rfl, -⟩ := Prod.mk.inj h
          exact ha
      · obtain ⟨rfl, -⟩ := Prod.mk.inj h
        exact ha
    · obtain ⟨rfl, -⟩ := Prod.mk.inj h
      exact ha
  case Enable tid line =>
    unfold enable at h
    split at h
    · split at h
      · obtain ⟨rfl, -⟩ := Prod.mk.inj h
        exact ha
      · exact Attentive.fault ha h
    · exact Attentive.fault ha h

/-- A task that waits for a message after a timer expiry waited for one
before it, with the same notifications. -/
theorem wake_receiving {now : Nat} {t : Task} (h : Listens (wake now t)) :
    Listens t ∧ (wake now t).pending = t.pending := by
  cases hw : wakeTime t with
  | none => simpa [wake, hw] using h
  | some time =>
    by_cases hle : time ≤ now
    · simp [wake, hw, hle, Listens] at h
    · simpa [wake, hw, hle] using h

/-- What `Step` specifies leaves a consistent state, if in the state before
it every task that waited for a task had a channel to it, and none waited
for a message although it had a notification. -/
theorem Step.consistent {tasks tasks' : List Task} {channels : List Channel}
    {signals : List Signal} {interrupts : List Interrupt} {sleeps : List SleepState}
    {event : kernel.Event} {last now : Nat} {run wakeAt sleep : Option Nat}
    {effect : kernel.Effect}
    (h : Step tasks channels signals interrupts sleeps event last now tasks' run wakeAt sleep
      effect)
    (hw : WaitsPermitted tasks channels) (ha : Attentive tasks) :
    Consistent tasks' channels run now := by
  obtain ⟨ran, charged, taken, applied, -, hbilled, -, happlied, rfl⟩ := h.table
  refine ⟨?_, ?_, ?_, h.run⟩
  · intro t ht w hw
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    exact Nat.le_of_lt (wakeTime_wake hw)
  · exact WaitsPermitted.map (Applied.permitted happlied (Billed.permitted hbilled hw))
      (fun t p hp => by rwa [waitsFor_wake] at hp)
  · exact Attentive.map (Applied.attentive happlied (Billed.attentive hbilled ha))
      (fun t => wake_receiving)

-- PROVES: REQ-KRN-003
-- PROVES: REQ-NTF-003
-- PROVES: REQ-IPC-004
/-- A kernel entry leaves a state that `consistent` accepts if it starts
from one, whatever the event. So a state that `consistent` does not accept
at the next entry was not left by the kernel. -/
theorem step_leaves_consistent (tasks : Slice Task) (channels : Slice Channel)
    (signals : Slice Signal) (interrupts : Slice Interrupt) (sleeps : Slice SleepState)
    (event : kernel.Event) (last now : U64) (current : Option Nat)
    (h : Consistent tasks.val channels.val current last.val) :
    kernel.step tasks channels signals interrupts sleeps event last now ⦃ d tasks' =>
      Consistent tasks'.val channels.val (answer d.run) now.val ⦄ := by
  apply WP.spec_mono (step_spec tasks channels signals interrupts sleeps event last now)
  rintro ⟨d, tasks'⟩ hstep
  exact Step.consistent hstep h.permitted h.attentive

-- PROVES: REQ-IPC-006
/-- After a kernel entry at time `now`, a task that waits for a message with
a time limit waits until later than `now`: one whose time has come has been
made runnable. Until then it waits like any task that waits for a message,
which is what `Step` says of messages and notifications. -/
theorem step_ends_waits_in_time (tasks : Slice Task) (channels : Slice Channel)
    (signals : Slice Signal) (interrupts : Slice Interrupt) (sleeps : Slice SleepState)
    (event : kernel.Event) (last now : U64) :
    kernel.step tasks channels signals interrupts sleeps event last now ⦃ _ tasks' =>
      ∀ t ∈ tasks'.val, ∀ limit, t.state = .Receiving (some limit) → now.val < limit.val ⦄ := by
  apply WP.spec_mono (step_spec tasks channels signals interrupts sleeps event last now)
  rintro ⟨d, tasks'⟩ hstep
  obtain ⟨_, _, _, applied, -, -, -, -, htable⟩ := hstep.table
  intro t ht limit hs
  have hw : wakeTime t = some limit.val := by simp only [wakeTime, hs]
  rw [htable] at ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  exact wakeTime_wake hw

/-! ## The processor is awake when a task is due -/

/-- The earliest wake-up time of a table is no later than any time that is
the earliest. -/
theorem NextDeadline.le {tasks : List Task} {a : Option Nat} {due : Nat}
    (ha : NextDeadline tasks a) (hd : NextDeadline tasks (some due)) :
    ∃ d, a = some d ∧ d ≤ due := by
  obtain ⟨⟨t, ht, hw⟩, _⟩ := hd
  cases a with
  | none =>
    simp only [NextDeadline] at ha
    simp [ha t ht] at hw
  | some d => exact ⟨d, rfl, ha.2 t ht due hw⟩

/-- What `Step` specifies sets the timer for no later than the earliest
wake-up time of the tasks. -/
theorem Step.punctual {tasks tasks' : List Task} {channels : List Channel}
    {signals : List Signal} {interrupts : List Interrupt} {sleeps : List SleepState}
    {event : kernel.Event} {last now : Nat} {run wakeAt sleep : Option Nat}
    {effect : kernel.Effect}
    (h : Step tasks channels signals interrupts sleeps event last now tasks' run wakeAt sleep
      effect)
    {due : Nat} (hd : NextDeadline tasks' (some due)) :
    ∃ alarm, wakeAt = some alarm ∧ alarm ≤ due := by
  obtain ⟨due0, hdue, htimed⟩ := h.timed
  obtain ⟨d, rfl, hle⟩ := NextDeadline.le hdue hd
  cases run with
  | some next =>
    obtain ⟨rfl, -⟩ := htimed
    cases hl : Expiry tasks' next now with
    | none => exact ⟨d, by simp [sooner], hle⟩
    | some l => exact ⟨min d l, by simp [sooner], by omega⟩
  | none =>
    cases sleep with
    | none => exact absurd htimed.1 (by simp)
    | some depth =>
      obtain ⟨-, -, wake, -, hearly⟩ := htimed
      cases wakeAt with
      | none => simp [Early] at hearly
      | some alarm =>
        simp only [Early] at hearly
        exact ⟨alarm, rfl, by omega⟩

/-- What `Step` specifies sets the timer for no later than the time by which
the task that runs has used its budget up, or its period ends. -/
theorem Step.within {tasks tasks' : List Task} {channels : List Channel}
    {signals : List Signal} {interrupts : List Interrupt} {sleeps : List SleepState}
    {event : kernel.Event} {last now : Nat} {run wakeAt sleep : Option Nat}
    {effect : kernel.Effect}
    (h : Step tasks channels signals interrupts sleeps event last now tasks' run wakeAt sleep
      effect)
    {tid limit : Nat} (hr : run = some tid) (hl : Expiry tasks' tid now = some limit) :
    ∃ alarm, wakeAt = some alarm ∧ alarm ≤ limit := by
  obtain ⟨due, -, htimed⟩ := h.timed
  subst hr
  obtain ⟨rfl, -⟩ := htimed
  rw [hl]
  cases due with
  | none => exact ⟨limit, by simp [sooner], Nat.le_refl _⟩
  | some d => exact ⟨min d limit, by simp [sooner], by omega⟩

/-- What `Step` specifies sets the timer for a time after the entry, unless
the budget of the task that runs allows no later one. -/
theorem Step.ahead {tasks tasks' : List Task} {channels : List Channel}
    {signals : List Signal} {interrupts : List Interrupt} {sleeps : List SleepState}
    {event : kernel.Event} {last now : Nat} {run wakeAt sleep : Option Nat}
    {effect : kernel.Effect}
    (h : Step tasks channels signals interrupts sleeps event last now tasks' run wakeAt sleep
      effect)
    {alarm : Nat} (ha : wakeAt = some alarm) :
    now < alarm ∨
      ∃ tid limit, run = some tid ∧ Expiry tasks' tid now = some limit ∧ limit ≤ now := by
  obtain ⟨ran, charged, taken, applied, -, -, -, -, rfl⟩ := h.table
  obtain ⟨due, hdue, htimed⟩ := h.timed
  -- Every task that still sleeps is due after this entry.
  have later : ∀ d, due = some d → now < d := by
    rintro d rfl
    obtain ⟨⟨t, ht, hw⟩, _⟩ := hdue
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    exact wakeTime_wake hw
  subst ha
  cases run with
  | some next =>
    obtain ⟨hw, -⟩ := htimed
    cases hl : Expiry (applied.map (wake now)) next now with
    | none =>
      rw [hl] at hw
      cases due with
      | none => simp [sooner] at hw
      | some d =>
        simp only [sooner, Option.some.injEq] at hw
        subst hw
        exact .inl (later _ rfl)
    | some l =>
      by_cases hnow : l ≤ now
      · exact .inr ⟨next, l, rfl, hl, hnow⟩
      · rw [hl] at hw
        cases due with
        | none =>
          simp only [sooner, Option.some.injEq] at hw
          exact .inl (by omega)
        | some d =>
          simp only [sooner, Option.some.injEq] at hw
          have := later d rfl
          exact .inl (by omega)
  | none =>
    refine .inl ?_
    cases sleep with
    | none => exact absurd htimed.2.2 (by simp)
    | some depth =>
      obtain ⟨_, ⟨hmay, _⟩, wake, hwake, hearly⟩ := htimed
      cases due with
      | none => simp [Early] at hearly
      | some d =>
        simp only [Early] at hearly
        have hlater := later d rfl
        rcases hmay with h0 | ⟨_, w, hw, ht⟩
        · subst h0
          simp only [wakeOf, Option.some.injEq] at hwake
          omega
        · rw [hwake] at hw
          obtain rfl := Option.some.inj hw
          simp only [Option.map_some, InTime] at ht
          omega

-- PROVES: REQ-SLP-002
-- PROVES: REQ-TIME-001
-- PROVES: REQ-BUD-003
/-- `step` sets the timer for no later than the earliest wake-up time of the
tasks, whether the processor sleeps or not, and for no later than the time
by which the task that runs has used its budget up or its period ends. It
sets it for a time after the entry, unless that budget allows no later
one. `Step` says how much earlier than a wake-up time: by the time that
waking takes. -/
theorem step_wakes_in_time (tasks : Slice Task) (channels : Slice Channel)
    (signals : Slice Signal) (interrupts : Slice Interrupt) (sleeps : Slice SleepState)
    (event : kernel.Event) (last now : U64) :
    kernel.step tasks channels signals interrupts sleeps event last now ⦃ d tasks' =>
      (∀ due, NextDeadline tasks'.val (some due) →
        ∃ alarm, deadline d.wake_at = some alarm ∧ alarm ≤ due) ∧
      (∀ tid limit, answer d.run = some tid → Expiry tasks'.val tid now.val = some limit →
        ∃ alarm, deadline d.wake_at = some alarm ∧ alarm ≤ limit) ∧
      ∀ alarm, deadline d.wake_at = some alarm →
        now.val < alarm ∨ ∃ tid limit, answer d.run = some tid ∧
          Expiry tasks'.val tid now.val = some limit ∧ limit ≤ now.val ⦄ := by
  apply WP.spec_mono (step_spec tasks channels signals interrupts sleeps event last now)
  rintro ⟨d, tasks'⟩ hstep
  exact ⟨fun _ hd => Step.punctual hstep hd, fun _ _ hr hl => Step.within hstep hr hl,
    fun _ ha => Step.ahead hstep ha⟩

/-- What `Step` specifies says that no task can run again exactly if none
is runnable, none waits for a time, and none waits for a message that an
interrupt of its own can bring. -/
theorem Step.over {tasks tasks' : List Task} {channels : List Channel}
    {signals : List Signal} {interrupts : List Interrupt} {sleeps : List SleepState}
    {event : kernel.Event} {last now : Nat} {run wakeAt sleep : Option Nat}
    {effect : kernel.Effect}
    (h : Step tasks channels signals interrupts sleeps event last now tasks' run wakeAt sleep
      effect) :
    sleep = none ↔
      run = none ∧ (∀ t ∈ tasks', wakeTime t = none) ∧ ¬ Expected tasks' interrupts := by
  obtain ⟨due, hdue, htimed⟩ := h.timed
  cases run with
  | some next => simp [htimed.2]
  | none =>
    cases sleep with
    | none =>
      obtain ⟨rfl, hno, _⟩ := htimed
      simpa using ⟨hdue, hno⟩
    | some depth =>
      simp only [reduceCtorEq, true_and, false_iff, not_and, not_not]
      intro hnone
      refine htimed.1 ?_
      cases due with
      | none => rfl
      | some d =>
        obtain ⟨⟨t, ht, hw⟩, _⟩ := hdue
        simp [hnone t ht] at hw

-- PROVES: REQ-SLP-003
/-- `step` says that no task can run again exactly if none is runnable,
none waits for a time, and none waits for a message that an interrupt of
its own can bring. -/
theorem step_says_when_nothing_can_run (tasks : Slice Task) (channels : Slice Channel)
    (signals : Slice Signal) (interrupts : Slice Interrupt) (sleeps : Slice SleepState)
    (event : kernel.Event) (last now : U64) :
    kernel.step tasks channels signals interrupts sleeps event last now ⦃ d tasks' =>
      answer d.sleep = none ↔ answer d.run = none ∧
        (∀ t ∈ tasks'.val, wakeTime t = none) ∧ ¬ Expected tasks'.val interrupts.val ⦄ := by
  apply WP.spec_mono (step_spec tasks channels signals interrupts sleeps event last now)
  rintro ⟨d, tasks'⟩ hstep
  exact Step.over hstep

/-- Whether no task can run again depends on the states of the tasks only:
it is as true of a table whose tasks have the same states. -/
theorem Over.of_states {tasks applied : List Task} {interrupts : List Interrupt}
    (hs : ∀ i : Nat, applied[i]?.map Task.state = tasks[i]?.map Task.state)
    (h : Over tasks interrupts) : Over applied interrupts := by
  have back : ∀ {i : Nat} {t : Task}, applied[i]? = some t →
      ∃ u, tasks[i]? = some u ∧ u.state = t.state := by
    intro i t ht
    have := hs i
    rw [ht] at this
    cases hu : tasks[i]? with
    | none => simp [hu] at this
    | some u => exact ⟨u, rfl, by simpa [hu] using this.symm⟩
  obtain ⟨hrun, hwait, hexp⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro t ht hr
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ht
    obtain ⟨u, hu, hst⟩ := back hi
    exact hrun u (List.mem_of_getElem? hu) (by simpa [Runnable, hst] using hr)
  · intro t ht
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ht
    obtain ⟨u, hu, hst⟩ := back hi
    have := hwait u (List.mem_of_getElem? hu)
    simpa [wakeTime, hst] using this
  · rintro ⟨e, he, t, ht, limit, hl⟩
    obtain ⟨u, hu, hst⟩ := back ht
    exact hexp ⟨e, he, u, hu, limit, by rw [hst, hl]⟩

/-- Once no task can run again, none ever does. Whatever event a later
kernel entry is for, it leaves no task runnable, none waiting for a time
and none waiting for a message that an interrupt of its own can bring; it
selects no task and names no depth. -/
theorem Step.stays_over {tasks tasks' : List Task} {channels : List Channel}
    {signals : List Signal} {interrupts : List Interrupt} {sleeps : List SleepState}
    {event : kernel.Event} {last now : Nat} {run wakeAt sleep : Option Nat}
    {effect : kernel.Effect}
    (h : Step tasks channels signals interrupts sleeps event last now tasks' run wakeAt sleep
      effect) (ho : Over tasks interrupts) :
    Over tasks' interrupts ∧ run = none ∧ sleep = none := by
  obtain ⟨ran, charged, taken, applied, hran, hbilled, hover, happlied, rfl⟩ := h.table
  -- No task has run, so none is charged and the event is what it is.
  have hnone : ∀ {l : List Task} {r : Option Nat}, (∀ t ∈ l, ¬ Runnable t) →
      PickNext l r → r = none := by
    intro l r hl hp
    cases r with
    | none => rfl
    | some i =>
      obtain ⟨t, ht, hr, -⟩ := hp
      exact absurd hr (hl t (List.mem_of_getElem? ht))
  obtain rfl := hnone ho.1 hran
  obtain rfl : tasks = charged := Eq.symm hbilled
  obtain rfl : event = taken := by
    rcases hover with ⟨_, _, hsome, _⟩ | ⟨rfl, _⟩
    · cases hsome
    · rfl
  -- The event leaves every task in its state.
  have hstates : ∀ i : Nat, applied[i]?.map Task.state = tasks[i]?.map Task.state := by
    have same : applied = tasks →
        ∀ i : Nat, applied[i]?.map Task.state = tasks[i]?.map Task.state :=
      fun heq _ => by rw [heq]
    cases hsrc : source event with
    | some tid =>
      have hnot : ¬ Runs tasks tid := fun ⟨t, ht, hr⟩ => ho.1 t (List.mem_of_getElem? ht) hr
      exact same (Prod.mk.inj (happlied.2 ⟨tid, hsrc, hnot⟩)).1
    | none =>
      have hcaused := happlied.1 (fun tid htid => by rw [hsrc] at htid; cases htid)
      cases event <;> simp only [source, reduceCtorEq] at hsrc
      case Timer => exact same (Prod.mk.inj hcaused).1
      case Interrupt line =>
        -- The interrupt of a device, whose task does not wait for a message.
        simp only [Caused, Spec.interrupt] at hcaused
        split at hcaused
        · rename_i entry hentry
          split at hcaused
          · rename_i owner howner
            split at hcaused
            · have hlistens : ¬ Listens owner := fun hl =>
                ho.2.2 ⟨entry, List.mem_of_find?_eq_some hentry, owner, howner, hl⟩
              unfold Spec.setBits at hcaused
              split at hcaused
              · rename_i limit hstate
                exact absurd ⟨limit, hstate⟩ hlistens
              · exact same (Prod.mk.inj hcaused).1
              · obtain ⟨rfl, -⟩ := Prod.mk.inj hcaused
                intro i
                rw [List.getElem?_modify]
                by_cases hi : entry.owner.val = i <;> cases tasks[i]? <;> simp [hi, notified]
            · exact same (Prod.mk.inj hcaused).1
          · exact same (Prod.mk.inj hcaused).1
        · exact same (Prod.mk.inj hcaused).1
  have happ : Over applied interrupts := Over.of_states hstates ho
  -- No task waits for a time, so the timer wakes none.
  have hwake : applied.map (wake now) = applied := by
    conv_rhs => rw [← List.map_id applied]
    exact List.map_congr_left fun t ht => wake_awake (happ.2.1 t ht)
  rw [hwake] at h ⊢
  obtain rfl := hnone happ.1 h.run
  exact ⟨happ, rfl, (Step.over h).mpr ⟨rfl, happ.2.1, happ.2.2⟩⟩

-- PROVES: REQ-SLP-003
/-- Once `step` has left a table in which no task can run again, no later
entry makes one runnable, whatever its event: it selects no task and names
no depth again. So when the kernel says that nothing can run, nothing
can. -/
theorem step_stays_over (tasks : Slice Task) (channels : Slice Channel)
    (signals : Slice Signal) (interrupts : Slice Interrupt) (sleeps : Slice SleepState)
    (event : kernel.Event) (last now : U64) (h : Over tasks.val interrupts.val) :
    kernel.step tasks channels signals interrupts sleeps event last now ⦃ d tasks' =>
      Over tasks'.val interrupts.val ∧ answer d.run = none ∧ answer d.sleep = none ⦄ := by
  apply WP.spec_mono (step_spec tasks channels signals interrupts sleeps event last now)
  rintro ⟨d, tasks'⟩ hstep
  exact Step.stays_over hstep h

-- PROVES: REQ-KRN-003
/-- The state in which the kernel starts is consistent: every task sleeps
until time zero, none runs, and no entry has happened. -/
theorem Consistent.initial {tasks : List Task} {channels : List Channel}
    (h : ∀ t ∈ tasks, t.state = .Sleeping 0#u64) : Consistent tasks channels none 0 := by
  refine ⟨fun _ _ _ _ => Nat.zero_le _, ?_, ?_, ?_⟩
  · intro i t p hi hp
    simp [waitsFor, partnerOf, h t (List.mem_of_getElem? hi)] at hp
  · intro t ht hs
    simp [Listens, h t ht] at hs
  · intro t ht hr
    simp [Runnable, h t ht] at hr

-- PROVES: REQ-KRN-003
/-- The codes of two kinds of state are the same code or differ in at least
four bits, so no change of up to three bits turns the code of one kind of
state into that of another. -/
theorem stored_codes_differ (a b : TaskState) :
    (stored a).kind = (stored b).kind ∨ 4 ≤ distance (stored a).kind (stored b).kind := by
  rcases a with _ | _ | _ | (_ | _) | _ | _ <;> rcases b with _ | _ | _ | (_ | _) | _ | _ <;>
    simp only [stored] <;> decide

/-! ## Nobody waits in a circle -/

-- PROVES: REQ-IPC-004
/-- In a consistent state of a system with a valid configuration, a task
that waits for another waits for a task that exists and is more urgent than
itself. "More urgent" has no circles, so no tasks wait for each other in
one; and the most urgent of the tasks that wait waits for a task that does
not wait for any task. -/
theorem Consistent.waits_upwards {config : List TaskConfig} {regions : List Region}
    {channels : List Channel} (hvalid : Valid config regions channels)
    {tasks : List Task} {current : Option Nat} {last : Nat}
    (hc : Consistent tasks channels current last)
    (hpriority : tasks.map Task.priority = config.map TaskConfig.priority)
    {i partner : Nat} {t : Task} (ht : tasks[i]? = some t) (hw : waitsFor t = some partner) :
    ∃ u, tasks[partner]? = some u ∧ u.priority.val < t.priority.val := by
  obtain ⟨c, hc, rfl, rfl⟩ := hc.permitted i t partner ht hw
  obtain ⟨sender, receiver, hsender, hreceiver, hurgent, -⟩ := Valid.sends_upwards hvalid hc
  have hat : ∀ k : Nat, Option.map Task.priority (tasks[k]?) =
      Option.map TaskConfig.priority (config[k]?) := by
    intro k
    rw [← List.getElem?_map, ← List.getElem?_map, hpriority]
  have hi := hat c.from.val
  have hp := hat c.to.val
  rw [ht, hsender] at hi
  rw [hreceiver] at hp
  simp only [Option.map_some, Option.some.injEq] at hi
  simp only [Option.map_some, Option.map_eq_some_iff] at hp
  obtain ⟨u, hu, hup⟩ := hp
  exact ⟨u, hu, by rw [hup, hi]; exact hurgent⟩

-- PROVES: REQ-IPC-004
/-- In a consistent state of a system with a valid configuration no task
waits for itself, directly or through other tasks: nobody waits in a
circle. -/
theorem Consistent.no_circle {config : List TaskConfig} {regions : List Region}
    {channels : List Channel} (hvalid : Valid config regions channels)
    {tasks : List Task} {current : Option Nat} {last : Nat}
    (hc : Consistent tasks channels current last)
    (hpriority : tasks.map Task.priority = config.map TaskConfig.priority) (i : Nat) :
    ¬ WaitsOn tasks i i := by
  have hup : ∀ {i j : Nat}, WaitsOn tasks i j →
      ∃ t u, tasks[i]? = some t ∧ tasks[j]? = some u ∧ u.priority.val < t.priority.val := by
    intro i j h
    induction h with
    | direct ht hw =>
      obtain ⟨u, hu, hlt⟩ := Consistent.waits_upwards hvalid hc hpriority ht hw
      exact ⟨_, u, ht, hu, hlt⟩
    | through ht hw _ ih =>
      obtain ⟨u, hu, hlt⟩ := Consistent.waits_upwards hvalid hc hpriority ht hw
      obtain ⟨u', v, hu', hv, hlt'⟩ := ih
      obtain rfl : u = u' := Option.some.inj (hu.symm.trans hu')
      exact ⟨_, v, ht, hv, by omega⟩
  intro h
  obtain ⟨t, u, ht, hu, hlt⟩ := hup h
  obtain rfl : t = u := Option.some.inj (ht.symm.trans hu)
  omega

end DeRTOS.Proofs
