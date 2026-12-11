import MC.Find.IpcUrgent.Before.Most_urgent
import MC.Find.Chain

/-!
# `sched.most_urgent`, from its first instruction to its return

Written by `tools/call.py`: behind the stretch of `tools/enter.py` the
function moves its result and returns to where `ra` says.
-/

open MC MC.Image.IpcUrgent
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.IpcUrgent.Most_urgent

/-- Back at the caller: the result in the registers of the calling
convention, and of the state `s0` at the first instruction the memory and
every register that the function does not write. -/
def Back (s0 : State) (r : Option Usize) (s : State) : Prop :=
  s.pc = s0.get 1#5 &&& 4294967294#32 ∧ Wrote [5#5, 6#5, 7#5, 10#5, 11#5, 13#5, 14#5, 15#5, 16#5, 17#5, 28#5] s0 s ∧ (Kept (s.get 10#5) (s.get 11#5) r)

set_option maxRecDepth 8000 in
theorem returns (tasks : Slice Task) (receiver : Option Usize) (s : State) (h : Before tasks receiver s) :
    Gen.Returns (sched.most_urgent tasks receiver) fun r => Leads s (Back s r) := by
  refine (called tasks receiver s h).imp fun r hr => Leads.then hr fun u hq => ?_
  obtain ⟨hpc, hw, hv⟩ := hq
  have hload : Loaded u.mem entry code := hw.1 ▸ h.loaded
  have hra : u.get 1#5 = s.get 1#5 := hw.get (by decide)
  walk
  subst_vars
  refine Leads.here ⟨?_, Wrote.then (ys := [10#5, 11#5]) (zs := [5#5, 6#5, 7#5, 10#5, 11#5, 13#5, 14#5, 15#5, 16#5, 17#5, 28#5]) hw ?_ (by decide) (by decide), ?_⟩
  · first | rfl | (tidy; done) | (tidy; rw [hra]; done) | (tidy; rw [hra]; rfl) | (tidy; simp [hra])
  · (repeat (with_reducible first | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _)); exact Wrote.none _ _
  · first | (tidy; exact hv) | (tidy; done) | (obtain ⟨hv1, hv2⟩ := hv; tidy; first | (rw [hv2]; exact hv1) | (rw [← hv2]; exact hv1))

#print axioms returns

end MC.Find.IpcUrgent.Most_urgent
