import MC.Find.SelftestUrgent.Before.Most_urgent
import MC.Find.Chain

/-!
# `sched.most_urgent`, from its first instruction to its return

Written by `tools/call.py`: behind the stretch of `tools/enter.py` the
function moves its result and returns to where `ra` says.
-/

open MC MC.Image.SelftestUrgent
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.SelftestUrgent.Most_urgent

/-- Back at the caller: the result in the registers of the calling
convention, and of the state `s0` at the first instruction the memory and
every register that the function does not write. -/
def Back (s0 : State) (r : Option Usize) (s : State) : Prop :=
  s.pc = s0.get 1#5 &&& 4294967294#32 ∧ Wrote [5#5, 6#5, 7#5, 10#5, 11#5, 14#5, 15#5, 16#5, 17#5, 28#5] s0 s ∧ ((Kept (s.get 10#5) (s.get 11#5) r))

set_option maxRecDepth 8000 in
theorem returns (tasks : Slice Task) (receiver : Option Usize) (s : State) (h : Before tasks receiver s) :
    Gen.Returns (sched.most_urgent tasks receiver) fun r => Leads s (Back s r) := by
  refine (called tasks receiver s h).imp fun r hr => Leads.then hr fun u hq => ?_
  obtain ⟨hpc, hw, hv⟩ := hq
  have hload : Loaded u.mem entry code := hw.1 ▸ h.loaded
  have hra : u.get 1#5 = s.get 1#5 := hw.get (by decide)
  walk
  subst_vars
  refine Leads.here ⟨?_, Wrote.then (ys := [10#5, 11#5]) (zs := [5#5, 6#5, 7#5, 10#5, 11#5, 14#5, 15#5, 16#5, 17#5, 28#5]) hw ?_ (by decide) (by decide), ?_⟩
  · first | rfl | (tidy; done) | (tidy; rw [hra]; done) | (tidy; rw [hra]; rfl) | (tidy; simp [hra])
  · (repeat (with_reducible first | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _)); exact Wrote.none _ _
  · first | (tidy; exact hv) | (tidy; done) | (obtain ⟨hv1, hv2⟩ := hv; tidy; first | (rw [hv2]; exact hv1) | (rw [← hv2]; exact hv1))

#print axioms returns

/-- At the first instruction, which asks whether `tasks` is empty: what
the stretch asks for, but that it is not. -/
structure Entered (tasks : Slice Task) (receiver : Option Usize) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x80007b22#32
  r0 : Given (s.get 12#5) (s.get 13#5) receiver
  len : (s.get 11#5).toNat = tasks.val.length
  table : ∀ j (h : 0 + j < tasks.val.length), Entry s ((s.get 10#5 + 76#32) + BitVec.ofNat 32 (80 * j)) tasks.val[0 + j]
  rows : (s.get 11#5).toNat = tasks.val.length
  row : ∀ k (h : k < tasks.val.length), Row s (s.get 10#5 + BitVec.ofNat 32 (80 * k)) tasks.val[k]

/-- With an empty table the model's function returns what it gives its
loop to begin with. -/
theorem empty (tasks : Slice Task) (receiver : Option Usize) (hz : tasks.val.length = 0) :
    sched.most_urgent tasks receiver = ok none := by
  unfold sched.most_urgent sched.most_urgent_loop
  rw [loop.eq_1]
  simp [sched.most_urgent_loop.body, hz]

set_option maxRecDepth 8000 in
/-- From the first instruction: where the table is empty the machine
returns at once, else it goes through the stretch. -/
theorem entered (tasks : Slice Task) (receiver : Option Usize) (s : State) (h : Entered tasks receiver s) :
    Gen.Returns (sched.most_urgent tasks receiver) fun r => Leads s (Back s r) := by
  have hload := h.loaded
  have hpc := h.pc
  have hlen := h.len
  by_cases hz : tasks.val.length = 0
  · rw [empty tasks receiver hz]
    refine Gen.Returns.ok_iff.mpr ?_
    walk
    subst_vars
    refine Leads.here ⟨?_, ?_, ?_⟩
    · first | rfl | (tidy; done)
    · (repeat (with_reducible first | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _)); exact Wrote.none _ _
    · first | (tidy; done) | (simp only [Kept]; tidy; done) | (tidy; simp only [Kept]; done)
  · have link : Leads s fun w => w.pc = 0x80007b24#32 ∧ Wrote ([] : List (BitVec 5)) s w := by
      walk_to 0x80007b24#32
      subst_vars
      refine Leads.here ⟨by tidy, ?_⟩
      (repeat (with_reducible first | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _)); exact Wrote.none _ _
    refine returns_after link fun w hl => ?_
    obtain ⟨hpw, hw⟩ := hl
    have hv10 : w.get 10#5 = s.get 10#5 := hw.get (by decide)
    have hv11 : w.get 11#5 = s.get 11#5 := hw.get (by decide)
    have hv12 : w.get 12#5 = s.get 12#5 := hw.get (by decide)
    have hv13 : w.get 13#5 = s.get 13#5 := hw.get (by decide)
    have hb : Before tasks receiver w := by
      refine ⟨by rw [hw.1]; exact h.loaded, hpw, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · first | (with_reducible exact h.r0) | (simp only [hv10, hv11, hv12, hv13]; with_reducible exact h.r0)
      · first | (with_reducible exact h.len) | (simp only [hv10, hv11, hv12, hv13]; with_reducible exact h.len)
      · omega
      · first
        | (intro j hj; refine (h.table j hj).of_word (fun a => hw.word a) hw.1 ?_ rfl; first | (simp only [hv10, hv11, hv12, hv13]; done) | (with_reducible rfl) | (simp only [hv10, hv11, hv12, hv13]; with_reducible rfl) | (simp only [hv10, hv11, hv12, hv13]; bv_omega))
        | (intro hh; refine (h.table hh).of_word (fun a => hw.word a) hw.1 ?_ rfl; first | (simp only [hv10, hv11, hv12, hv13]; done) | (with_reducible rfl) | (simp only [hv10, hv11, hv12, hv13]; with_reducible rfl) | (simp only [hv10, hv11, hv12, hv13]; bv_omega))
      · first | (with_reducible exact h.rows) | (simp only [hv10, hv11, hv12, hv13]; with_reducible exact h.rows)
      · first
        | (intro j hj; refine (h.row j hj).of_word (fun a => hw.word a) hw.1 ?_ rfl; first | (simp only [hv10, hv11, hv12, hv13]; done) | (with_reducible rfl) | (simp only [hv10, hv11, hv12, hv13]; with_reducible rfl) | (simp only [hv10, hv11, hv12, hv13]; bv_omega))
        | (intro hh; refine (h.row hh).of_word (fun a => hw.word a) hw.1 ?_ rfl; first | (simp only [hv10, hv11, hv12, hv13]; done) | (with_reducible rfl) | (simp only [hv10, hv11, hv12, hv13]; with_reducible rfl) | (simp only [hv10, hv11, hv12, hv13]; bv_omega))
    refine (returns tasks receiver w hb).imp fun r hr => Leads.then hr fun u hq => ?_
    obtain ⟨hpu, hwu, hk⟩ := hq
    refine Leads.here ⟨?_, Wrote.then (zs := [5#5, 6#5, 7#5, 10#5, 11#5, 14#5, 15#5, 16#5, 17#5, 28#5]) hw hwu (by decide) (by decide), hk⟩
    rw [hpu, hw.get (by decide)]

#print axioms entered

end MC.Find.SelftestUrgent.Most_urgent
