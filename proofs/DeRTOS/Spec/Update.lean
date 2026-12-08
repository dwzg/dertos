import DeRTOS.Extracted.DertosCore

/-!
# Update specification

What a first stage must decide at a start, when a device has two places for
a system. Stated over the data types generated from `dertos-core`, with none
of its functions.

Of each place the first stage knows the version of the system in it, if the
place holds a system that is signed and whose every image is the one listed.
It keeps the oldest version that may start, and the version that it has
started on trial. The system that ran may have left it a version to try and
a version that runs well.
-/

namespace DeRTOS.Spec.Update

open Aeneas.Std dertos_core.update

/-- The version of the system in a place. -/
def inSlot (first second : Option U32) : Slot → Option U32
  | .First => first
  | .Second => second

/-- A system of version `v` is in one of the two places. -/
def There (first second : Option U32) (v : U32) : Prop :=
  first = some v ∨ second = some v

/-- One of the two systems may start when nothing older than `least` may. -/
def MayStart (first second : Option U32) (least : Nat) : Prop :=
  ∃ v, There first second v ∧ least ≤ v.val

/-- What starts is there, and is not older than what may start from now
on. -/
def Sound (first second : Option U32) (r : Start) : Prop :=
  ∀ s, r.slot = some s → ∃ v, inSlot first second s = some v ∧ r.kept.least.val ≤ v.val

/-- There is no way back: the oldest version that may start does not fall,
and it rises only to the version of a system that is there. -/
def NoWayBack (kept : Kept) (first second : Option U32) (r : Start) : Prop :=
  kept.least.val ≤ r.kept.least.val ∧
    (r.kept.least = kept.least ∨ There first second r.kept.least)

/-- While one of the two systems may start, one starts. -/
def Starts (kept : Kept) (first second : Option U32) (r : Start) : Prop :=
  MayStart first second kept.least.val → r.slot ≠ none

/-- The trial went well: a system was on trial, the system that ran says
that this version runs well, and it is still there. -/
def WentWell (kept : Kept) (said : Said) (first second : Option U32) : Prop :=
  kept.least.val < kept.trial.val ∧ said.good = kept.trial ∧ There first second kept.trial

/-- A system is on trial only if it was asked for, is newer than what may
start at the least, and is the system that starts. -/
def OnTrial (said : Said) (first second : Option U32) (r : Start) : Prop :=
  r.kept.trial ≠ 0#u32 →
    r.kept.trial = said.wanted ∧ r.kept.least.val < said.wanted.val ∧
      ∃ s, r.slot = some s ∧ inSlot first second s = some said.wanted

/-- A system that is asked for, is there and is newer than what may start
at the least is on trial. -/
def Tried (said : Said) (first second : Option U32) (r : Start) : Prop :=
  r.kept.least.val < said.wanted.val → There first second said.wanted →
    r.kept.trial = said.wanted

/-- After a trial that went well, nothing older than the system that was
tried may start. -/
def Settled (kept : Kept) (said : Said) (first second : Option U32) (r : Start) : Prop :=
  WentWell kept said first second → kept.trial.val ≤ r.kept.least.val

/-- Without a trial that went well, and without a system to try, the system
that was settled on last starts if it is there, and what is kept is as if
nothing had been tried. -/
def Back (kept : Kept) (said : Said) (first second : Option U32) (r : Start) : Prop :=
  ¬ WentWell kept said first second → There first second kept.least →
    ¬ (kept.least.val < said.wanted.val ∧ There first second said.wanted) →
    r.kept = { least := kept.least, trial := 0#u32 } ∧
      ∃ s, r.slot = some s ∧ inSlot first second s = some kept.least

end DeRTOS.Spec.Update
