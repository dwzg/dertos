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

/-- With the trial over, `least` is the oldest version that may start: the
version that was on trial if the trial went well, and what it was
otherwise. -/
def TrialOver (kept : Kept) (said : Said) (first second : Option U32) (least : U32) : Prop :=
  (WentWell kept said first second ∧ least = kept.trial) ∨
    (¬ WentWell kept said first second ∧ least = kept.least)

/-- A system is asked for: the system that ran wants a version tried that
is newer than `least`, and a system of that version is there. -/
def Asked (said : Said) (first second : Option U32) (least : U32) : Prop :=
  least.val < said.wanted.val ∧ There first second said.wanted

/-- A system that is asked for starts and is on trial, and the oldest
version that may start is what the trial before left, no newer. -/
def Tried (kept : Kept) (said : Said) (first second : Option U32) (r : Start) : Prop :=
  ∀ least, TrialOver kept said first second least → Asked said first second least →
    r.kept = { least, trial := said.wanted } ∧
      ∃ s, r.slot = some s ∧ inSlot first second s = some said.wanted

/-- With no system asked for, the system of the oldest version that may
start starts if it is there, no system is on trial, and that version stays
the oldest that may start. After a trial that went well it is the system
that was tried; after any other trial it is the system before it, and what
is kept is as if nothing had been tried. -/
def Stays (kept : Kept) (said : Said) (first second : Option U32) (r : Start) : Prop :=
  ∀ least, TrialOver kept said first second least → ¬ Asked said first second least →
    There first second least →
      r.kept = { least, trial := 0#u32 } ∧
        ∃ s, r.slot = some s ∧ inSlot first second s = some least

/-- With no system asked for and no system of the oldest version that may
start, no system is on trial. If none of the two systems may start, none
starts and the oldest version that may start stays. Otherwise the newest
system starts, the one in the first place if both are of that version, and
its version is the oldest that may start from now on. -/
def Newest (kept : Kept) (said : Said) (first second : Option U32) (r : Start) : Prop :=
  ∀ least, TrialOver kept said first second least → ¬ Asked said first second least →
    ¬ There first second least →
      r.kept.trial = 0#u32 ∧
        (¬ MayStart first second least.val → r.slot = none ∧ r.kept.least = least) ∧
        (MayStart first second least.val →
          ∃ s w, r.slot = some s ∧ inSlot first second s = some w ∧ r.kept.least = w ∧
            (∀ v, There first second v → v.val ≤ w.val) ∧ (first = some w → s = .First))

end DeRTOS.Spec.Update
