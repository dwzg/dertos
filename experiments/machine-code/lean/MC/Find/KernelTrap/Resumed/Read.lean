import MC.Image.KernelRead
import MC.Find.Twice

/-!
# `Kernel::read`, as the kernel calls it before `kernel.consistent`

Written by `tools/reads.py`. The function gets the two copies of a value
kept twice in registers, returns where every word of the second is the
first's inverted, and otherwise enters the board's halt (at 0x80006488) with
the reason 4 (`Halt::StateCorrupt`) in register 12.
-/

open MC MC.Image.KernelRead

namespace MC.Find.KernelTrap.Read

theorem read (s : State) (hload : Loaded s.mem entry code) (hpc : s.pc = 0x80004310#32) :
    Leads s fun u =>
      (s.get 12#5 = ~~~ s.get 10#5 ∧ s.get 13#5 = ~~~ s.get 11#5 →
        ∃ j12 j13, u = ((s.set 12#5 j12).set 13#5 j13).jump (s.get 1#5 &&& ~~~1#32)) ∧
      (¬ (s.get 12#5 = ~~~ s.get 10#5 ∧ s.get 13#5 = ~~~ s.get 11#5) →
        u.pc = 0x80006488#32 ∧ u.get 12#5 = 4#32) := by
  walk_all 0x80006488#32
  all_goals (arrive; subst_vars)
  all_goals first
    | (rename_i hf
       refine ⟨fun _ => ⟨_, _, rfl⟩, fun hn => (hn ?_).elim⟩
       simp only [and_ones, mirror_iff] at hf
       exact hf)
    | (rename_i hf
       refine ⟨fun hm => (hf ?_).elim, fun _ => by first | trivial | exact ⟨by tidy, by tidy⟩⟩
       simp only [and_ones, mirror_iff]
       exact hm)

#print axioms read

end MC.Find.KernelTrap.Read
