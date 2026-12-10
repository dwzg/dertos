import MC.Find.IpcUrgent.Back.Most_urgent
import MC.Image.IpcTrap
import MC.Find.Chain

/-!
# The call of `sched.most_urgent` at 0x8000580a

Written by `tools/call.py`: from 0x80005802, where the arguments are
set, through the function (`MC.Find.IpcUrgent`) to 0x8000580e, in the form
of a stretch.
-/

open MC MC.Image.IpcTrap
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.IpcTrap.Most_urgent_call4

/-- At 0x80005802: both pieces of code are in memory, and what the
function asks for at its first instruction holds of the arguments that
the code is about to set. -/
structure Before (tasks : Slice Task) (receiver : Option Usize) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x80005802#32
  callee : Loaded s.mem MC.Image.IpcUrgent.entry MC.Image.IpcUrgent.code
  r0 : MC.Find.IpcUrgent.Most_urgent.Given ((0#32)) (s.get 12#5) receiver
  len : (5#32).toNat = tasks.val.length
  more : 0 < tasks.val.length
  table : ∀ j (h : 0 + j < tasks.val.length), MC.Find.IpcUrgent.Most_urgent.Entry s (((s.get 2#5 + 856#32) + 76#32) + BitVec.ofNat 32 (80 * j)) tasks.val[0 + j]
  rows : tasks.val.length = 5
  row0 : ∀ h : 0 < tasks.val.length, MC.Find.IpcUrgent.Most_urgent.Row s ((s.get 2#5 + 856#32)) tasks.val[0]
  row1 : ∀ h : 1 < tasks.val.length, MC.Find.IpcUrgent.Most_urgent.Row s ((s.get 2#5 + 856#32) + 80#32) tasks.val[1]
  row2 : ∀ h : 2 < tasks.val.length, MC.Find.IpcUrgent.Most_urgent.Row s ((s.get 2#5 + 856#32) + 160#32) tasks.val[2]
  row3 : ∀ h : 3 < tasks.val.length, MC.Find.IpcUrgent.Most_urgent.Row s ((s.get 2#5 + 856#32) + 240#32) tasks.val[3]
  row4 : ∀ h : 4 < tasks.val.length, MC.Find.IpcUrgent.Most_urgent.Row s ((s.get 2#5 + 856#32) + 320#32) tasks.val[4]

/-- Behind the call: the result in the registers of the calling
convention, and of the state `s0` at 0x80005802 the memory and every
register that neither the call nor the function writes. -/
def Behind (s0 : State) (r : Option Usize) (s : State) : Prop := s.pc = 0x8000580e#32 ∧ Wrote [1#5, 5#5, 6#5, 7#5, 10#5, 11#5, 13#5, 14#5, 15#5, 16#5, 17#5, 28#5] s0 s ∧ (MC.Find.IpcUrgent.Most_urgent.Kept (s.get 10#5) (s.get 11#5) r)

set_option maxRecDepth 8000 in
/-- From 0x80005802: where the model's function returns a value, the
machine arrives behind the call with that value. -/
theorem called (tasks : Slice Task) (receiver : Option Usize) (s : State) (h : Before tasks receiver s) :
    Gen.Returns (sched.most_urgent tasks receiver) fun r => Leads s (Behind s r) := by
  have link : Leads s fun w => w.pc = 0x800064fe#32 ∧ Wrote [1#5, 10#5, 11#5] s w ∧ w.get 1#5 = 0x8000580e#32 ∧ w.get 10#5 = s.get 2#5 + 856#32 ∧ w.get 11#5 = 0#32 := by
    have hl := h.loaded
    have hp := h.pc
    walk_to 0x800064fe#32
    subst_vars
    refine Leads.here ⟨by tidy, ?_, by tidy, by tidy, by tidy⟩
    (repeat (with_reducible first | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _)); exact Wrote.none _ _
  refine returns_after link fun w hl => ?_
  obtain ⟨hpw, hw, hra, hv10, hv11⟩ := hl
  have hv12 : w.get 12#5 = s.get 12#5 := hw.get (by decide)
  have hb : MC.Find.IpcUrgent.Most_urgent.Before tasks receiver w := by
    refine ⟨by rw [hw.1]; exact h.callee, hpw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · first | (with_reducible exact h.r0) | (simp only [hv10, hv11, hv12]; with_reducible exact h.r0)
    · first | (with_reducible exact h.len) | (simp only [hv10, hv11, hv12]; with_reducible exact h.len)
    · first | (with_reducible exact h.more) | (simp only [hv10, hv11, hv12]; with_reducible exact h.more)
    · first
      | (intro j hj; refine (h.table j hj).of_word (fun a => hw.word a) hw.1 ?_ rfl; first | (simp only [hv10, hv11, hv12]; done) | (with_reducible rfl) | (simp only [hv10, hv11, hv12]; with_reducible rfl) | (simp only [hv10, hv11, hv12]; bv_omega))
      | (intro hh; refine (h.table hh).of_word (fun a => hw.word a) hw.1 ?_ rfl; first | (simp only [hv10, hv11, hv12]; done) | (with_reducible rfl) | (simp only [hv10, hv11, hv12]; with_reducible rfl) | (simp only [hv10, hv11, hv12]; bv_omega))
    · first | (with_reducible exact h.rows) | (simp only [hv10, hv11, hv12]; with_reducible exact h.rows)
    · first
      | (intro j hj; refine (h.row0 j hj).of_word (fun a => hw.word a) hw.1 ?_ rfl; first | (simp only [hv10, hv11, hv12]; done) | (with_reducible rfl) | (simp only [hv10, hv11, hv12]; with_reducible rfl) | (simp only [hv10, hv11, hv12]; bv_omega))
      | (intro hh; refine (h.row0 hh).of_word (fun a => hw.word a) hw.1 ?_ rfl; first | (simp only [hv10, hv11, hv12]; done) | (with_reducible rfl) | (simp only [hv10, hv11, hv12]; with_reducible rfl) | (simp only [hv10, hv11, hv12]; bv_omega))
    · first
      | (intro j hj; refine (h.row1 j hj).of_word (fun a => hw.word a) hw.1 ?_ rfl; first | (simp only [hv10, hv11, hv12]; done) | (with_reducible rfl) | (simp only [hv10, hv11, hv12]; with_reducible rfl) | (simp only [hv10, hv11, hv12]; bv_omega))
      | (intro hh; refine (h.row1 hh).of_word (fun a => hw.word a) hw.1 ?_ rfl; first | (simp only [hv10, hv11, hv12]; done) | (with_reducible rfl) | (simp only [hv10, hv11, hv12]; with_reducible rfl) | (simp only [hv10, hv11, hv12]; bv_omega))
    · first
      | (intro j hj; refine (h.row2 j hj).of_word (fun a => hw.word a) hw.1 ?_ rfl; first | (simp only [hv10, hv11, hv12]; done) | (with_reducible rfl) | (simp only [hv10, hv11, hv12]; with_reducible rfl) | (simp only [hv10, hv11, hv12]; bv_omega))
      | (intro hh; refine (h.row2 hh).of_word (fun a => hw.word a) hw.1 ?_ rfl; first | (simp only [hv10, hv11, hv12]; done) | (with_reducible rfl) | (simp only [hv10, hv11, hv12]; with_reducible rfl) | (simp only [hv10, hv11, hv12]; bv_omega))
    · first
      | (intro j hj; refine (h.row3 j hj).of_word (fun a => hw.word a) hw.1 ?_ rfl; first | (simp only [hv10, hv11, hv12]; done) | (with_reducible rfl) | (simp only [hv10, hv11, hv12]; with_reducible rfl) | (simp only [hv10, hv11, hv12]; bv_omega))
      | (intro hh; refine (h.row3 hh).of_word (fun a => hw.word a) hw.1 ?_ rfl; first | (simp only [hv10, hv11, hv12]; done) | (with_reducible rfl) | (simp only [hv10, hv11, hv12]; with_reducible rfl) | (simp only [hv10, hv11, hv12]; bv_omega))
    · first
      | (intro j hj; refine (h.row4 j hj).of_word (fun a => hw.word a) hw.1 ?_ rfl; first | (simp only [hv10, hv11, hv12]; done) | (with_reducible rfl) | (simp only [hv10, hv11, hv12]; with_reducible rfl) | (simp only [hv10, hv11, hv12]; bv_omega))
      | (intro hh; refine (h.row4 hh).of_word (fun a => hw.word a) hw.1 ?_ rfl; first | (simp only [hv10, hv11, hv12]; done) | (with_reducible rfl) | (simp only [hv10, hv11, hv12]; with_reducible rfl) | (simp only [hv10, hv11, hv12]; bv_omega))
  refine (MC.Find.IpcUrgent.Most_urgent.returns tasks receiver w hb).imp fun r hr => Leads.then hr fun u hq => ?_
  obtain ⟨hpu, hwu, hk⟩ := hq
  refine Leads.here ⟨?_, Wrote.then (zs := [1#5, 5#5, 6#5, 7#5, 10#5, 11#5, 13#5, 14#5, 15#5, 16#5, 17#5, 28#5]) hw hwu (by decide) (by decide), hk⟩
  rw [hpu, hra]
  rfl

#print axioms called

end MC.Find.IpcTrap.Most_urgent_call4
