import MC.Find.SelftestUrgent.Back.Most_urgent
import MC.Image.SelftestConsistent
import MC.Find.Chain

/-!
# The call of `sched.most_urgent` at 0x80008168

Written by `tools/call.py`: from 0x80008162, where the arguments are
set, through the function (`MC.Find.SelftestUrgent`) to 0x8000816c, in the form
of a stretch.
-/

open MC MC.Image.SelftestConsistent
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.SelftestConsistent.Most_urgent_call

/-- At 0x80008162: both pieces of code are in memory, and what the
function asks for at its first instruction holds of the arguments that
the code is about to set. -/
structure Before (tasks : Slice Task) (receiver : Option Usize) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x80008162#32
  callee : Loaded s.mem MC.Image.SelftestUrgent.entry MC.Image.SelftestUrgent.code
  r0 : MC.Find.SelftestUrgent.Most_urgent.Given ((0#32)) (s.get 13#5) receiver
  len : (s.get 11#5).toNat = tasks.val.length
  table : ∀ j (h : 0 + j < tasks.val.length), MC.Find.SelftestUrgent.Most_urgent.Entry s ((s.get 10#5 + 76#32) + BitVec.ofNat 32 (80 * j)) tasks.val[0 + j]
  rows : (s.get 11#5).toNat = tasks.val.length
  row : ∀ k (h : k < tasks.val.length), MC.Find.SelftestUrgent.Most_urgent.Row s (s.get 10#5 + BitVec.ofNat 32 (80 * k)) tasks.val[k]

/-- Behind the call: the result in the registers of the calling
convention, and of the state `s0` at 0x80008162 the memory and every
register that neither the call nor the function writes. -/
def Behind (s0 : State) (r : Option Usize) (s : State) : Prop := s.pc = 0x8000816c#32 ∧ Wrote [1#5, 5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 14#5, 15#5, 16#5, 17#5, 28#5] s0 s ∧ ((MC.Find.SelftestUrgent.Most_urgent.Kept (s.get 10#5) (s.get 11#5) r))

set_option maxRecDepth 8000 in
/-- From 0x80008162: where the model's function returns a value, the
machine arrives behind the call with that value. -/
theorem called (tasks : Slice Task) (receiver : Option Usize) (s : State) (h : Before tasks receiver s) :
    Gen.Returns (sched.most_urgent tasks receiver) fun r => Leads s (Behind s r) := by
  have link : Leads s fun w => w.pc = 0x80007b22#32 ∧ Wrote [1#5, 12#5] s w ∧ w.get 1#5 = 0x8000816c#32 ∧ w.get 12#5 = 0#32 := by
    have hl := h.loaded
    have hp := h.pc
    walk_to 0x80007b22#32
    subst_vars
    refine Leads.here ⟨by tidy, ?_, by tidy, by tidy⟩
    (repeat (with_reducible first | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _)); exact Wrote.none _ _
  refine returns_after link fun w hl => ?_
  obtain ⟨hpw, hw, hra, hv12⟩ := hl
  have hv10 : w.get 10#5 = s.get 10#5 := hw.get (by decide)
  have hv11 : w.get 11#5 = s.get 11#5 := hw.get (by decide)
  have hv13 : w.get 13#5 = s.get 13#5 := hw.get (by decide)
  have hb : MC.Find.SelftestUrgent.Most_urgent.Entered tasks receiver w := by
    refine ⟨by rw [hw.1]; exact h.callee, hpw, ?_, ?_, ?_, ?_, ?_⟩
    · first | (with_reducible exact h.r0) | (simp only [hv10, hv11, hv12, hv13]; with_reducible exact h.r0)
    · first | (with_reducible exact h.len) | (simp only [hv10, hv11, hv12, hv13]; with_reducible exact h.len)
    · first
      | (intro j hj; refine (h.table j hj).of_word (fun a => hw.word a) hw.1 ?_ rfl; first | (simp only [hv10, hv11, hv12, hv13]; done) | (with_reducible rfl) | (simp only [hv10, hv11, hv12, hv13]; with_reducible rfl) | (simp only [hv10, hv11, hv12, hv13]; bv_omega))
      | (intro hh; refine (h.table hh).of_word (fun a => hw.word a) hw.1 ?_ rfl; first | (simp only [hv10, hv11, hv12, hv13]; done) | (with_reducible rfl) | (simp only [hv10, hv11, hv12, hv13]; with_reducible rfl) | (simp only [hv10, hv11, hv12, hv13]; bv_omega))
    · first | (with_reducible exact h.rows) | (simp only [hv10, hv11, hv12, hv13]; with_reducible exact h.rows)
    · first
      | (intro j hj; refine (h.row j hj).of_word (fun a => hw.word a) hw.1 ?_ rfl; first | (simp only [hv10, hv11, hv12, hv13]; done) | (with_reducible rfl) | (simp only [hv10, hv11, hv12, hv13]; with_reducible rfl) | (simp only [hv10, hv11, hv12, hv13]; bv_omega))
      | (intro hh; refine (h.row hh).of_word (fun a => hw.word a) hw.1 ?_ rfl; first | (simp only [hv10, hv11, hv12, hv13]; done) | (with_reducible rfl) | (simp only [hv10, hv11, hv12, hv13]; with_reducible rfl) | (simp only [hv10, hv11, hv12, hv13]; bv_omega))
  refine (MC.Find.SelftestUrgent.Most_urgent.entered tasks receiver w hb).imp fun r hr => Leads.then hr fun u hq => ?_
  obtain ⟨hpu, hwu, hk⟩ := hq
  refine Leads.here ⟨?_, Wrote.then (zs := [1#5, 5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 14#5, 15#5, 16#5, 17#5, 28#5]) hw hwu (by decide) (by decide), hk⟩
  rw [hpu, hra]
  rfl

#print axioms called

end MC.Find.SelftestConsistent.Most_urgent_call
