import MC.Image.KernelSaved
import MC.Proof.KernelGet

/-!
# The bytes of `Kernel::saved` in a kernel image

`saved` gives the registers of a task as they were last kept, or nothing
if there is no such task, and halts the system if the two copies of them
do not fit any more. It calls `Twice::get`, which has a frame of its own,
and then `memcpy` or the board's `halt`.
-/

open MC MC.Image.KernelSaved

namespace MC.Proof.KernelSaved

/-- Where the kernel keeps the registers of task `tid`, twice. -/
def place (tid : Word) : Word := (tid <<< 8) + 0x80100138#32

/-- The machine is back at the caller, with every register that a function
keeps as it was. -/
structure Back (s u : State) : Prop where
  pc : u.pc = s.get 1#5 &&& ~~~1#32
  kept : ∀ r, kept r → u.get r = s.get r

/-- What `saved` leaves. For a task that does not exist: a word of zero
at the address that `a0` held. For one whose registers are kept twice and
fit: a word of one and the 128 bytes of the registers. For one whose two
copies do not fit: the machine does not come back; it is at the first
instruction of the board's `halt`, with the reason "state corrupt" in
`a2`. Memory is as it was but for the result and 416 bytes below the
stack pointer: the frame of `saved` and that of `get`. -/
structure Outcome (s u : State) : Prop where
  none : 1#32 < s.get 11#5 → Back s u ∧ u.word (s.get 10#5) = 0#32
  some : ¬1#32 < s.get 11#5 → KernelGet.Fits s.mem (place (s.get 11#5)) →
    Back s u ∧ u.word (s.get 10#5) = 1#32 ∧ ∀ i, i < 128 →
      u.mem (s.get 10#5 + 4#32 + BitVec.ofNat 32 i) =
        s.mem (place (s.get 11#5) + BitVec.ofNat 32 i)
  halt : ¬1#32 < s.get 11#5 → ¬KernelGet.Fits s.mem (place (s.get 11#5)) →
    u.pc = 0x80006488#32 ∧ u.get 12#5 = 4#32 ∧ u.get 10#5 = s.word 0x80100090#32 ∧
      u.get 11#5 = s.word 0x80100094#32
  rest : ∀ x, 416 ≤ (x - (s.get 2#5 - 416#32)).toNat → 132 ≤ (x - s.get 10#5).toNat →
    u.mem x = s.mem x

/-- The end of a run, as `arrive`, after the values that were read have
been put in by hand. (`subst_vars` does not come back in the context of
this proof; one `subst` for each does.) -/
macro "landed" : tactic =>
  `(tactic| (refine Leads.here ?_
             (try (simp only [State.set_get, State.jump_get, State.get_zero, State.set_pc,
               State.jump_pc, State.set_mem, State.jump_mem, State.store_get, State.put_get,
               State.set_word, State.jump_word]))
             (try (simp only [reduceIte, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, BitVec.reduceNot,
               eq_self, true_and, and_true]))))

/-- A register, a word or a byte, read at an end through the stores to the
frame and to the result. -/
macro "through" : tactic =>
  `(tactic| simp (disch := first | bv_omega | fail) only [State.jump_pc, State.jump_get,
      State.set_get, State.put_get, State.copy_get, State.jump_word, State.set_word,
      State.put_word_same, State.put_word_ne, State.copy_word_ne, State.jump_mem, State.set_mem,
      State.put_mem_ne, reduceIte, BitVec.reduceEq, BitVec.reduceNot])

set_option maxHeartbeats 1000000 in
-- Three ways through the code and two calls in one proof.
/-- **`saved` as bytes.** If the machine is at the first of the 100
bytes, with room for the result at the address in `a0` and the number of
a task in `a1`, then it comes to what `Outcome` says: back at the caller
with nothing, or with the registers of the task, or at the board's `halt`
if the two copies of the registers do not fit.

On the way the machine goes through the bytes of `Twice::get`, which has
a frame of its own below that of `saved`, and through those of `memcpy`.
The call of `get` is one use of the theorem about its bytes: that theorem
says that nothing above its frame has changed, so the three registers
that `saved` has stored in its own frame are read back as they were.

Assumed: 416 bytes below the stack pointer are in the address space and
lie apart from the code that runs, from the kernel's state and from the
result; the result lies apart from the code and ends below the top of the
address space; four divides the stack pointer and the address of the
result. The kernel's state lies where the image has it, at
`0x80100000`. -/
theorem saved_bytes (s : State) (hload : Loaded s.mem entry code)
    (hget : Loaded s.mem Image.KernelGet.entry Image.KernelGet.code)
    (hcopy : Loaded s.mem Image.KernelMemcpy.entry Image.KernelMemcpy.code)
    (hcmp : Loaded s.mem Image.KernelMemcmp.entry Image.KernelMemcmp.code) (hpc : s.pc = entry)
    (hcs : Apart entry code.size (s.get 2#5 - 416#32) 416)
    (hgs : Apart Image.KernelGet.entry Image.KernelGet.code.size (s.get 2#5 - 416#32) 416)
    (hps : Apart Image.KernelMemcpy.entry Image.KernelMemcpy.code.size (s.get 2#5 - 416#32) 416)
    (hms : Apart Image.KernelMemcmp.entry Image.KernelMemcmp.code.size (s.get 2#5 - 416#32) 416)
    (hco : Apart entry code.size (s.get 10#5) 132)
    (hpo : Apart Image.KernelMemcpy.entry Image.KernelMemcpy.code.size (s.get 10#5) 132)
    (hsk : Apart (s.get 2#5 - 416#32) 416 0x80100090#32 680)
    (hso : Apart (s.get 2#5 - 416#32) 416 (s.get 10#5) 132)
    (hsp : 416 ≤ (s.get 2#5).toNat) (hfit : (s.get 10#5).toNat + 132 < 2 ^ 32)
    (hal : (s.get 2#5).toNat % 4 = 0) (hao : (s.get 10#5).toNat % 4 = 0) :
    Leads s (Outcome s) := by
  replace hpc : s.pc = 0x80004338#32 := hpc
  walk_to 0x80004344#32
  mstep
  by_cases h : 1#32 < s.get 11#5
  · rw [taken _ _ h]
    walk
    arrive
    have := hso.after
    have := hso.before
    refine ⟨fun _ => ⟨⟨?_, fun r hr => ?_⟩, ?_⟩, fun n => absurd h n, fun n => absurd h n,
      fun x hs ho => ?_⟩
    · through
    · rcases KernelGet.kept_cases r hr with e | e | e | e |
        ⟨n1, n2, _, _, n8, n9, n10, _, n12, _, _, _, _, _, _⟩
      · subst e; through
      · subst e; through
      · subst e; through
      · subst e; through
      · simp only [State.jump_get, State.set_get, State.put_get, n1, n2, n8, n9, n10, n12, reduceIte]
    · through
    · through
  rw [passed _ _ h]
  walk_to 0x8000439c#32
  subst_vars
  have ht : s.get 11#5 = 0#32 ∨ s.get 11#5 = 1#32 := by bv_omega
  have hin : ((s.get 11#5 <<< 8) + 2148532536#32 - 2148532368#32).toNat + 256 ≤ 680 := by
    rcases ht with e | e <;> rw [e] <;> decide
  have hfour : ((s.get 11#5 <<< 8) + 2148532536#32).toNat % 4 = 0 := by
    rcases ht with e | e <;> rw [e] <;> decide
  refine Leads.then (KernelGet.get_bytes _ (by is_loaded) (by is_loaded) (by is_loaded)
    (by simp only [State.jump_pc]; rfl)
    (by tidy; exact hgs.of_part (by bv_omega)) (by tidy; exact hgs.of_part (by bv_omega))
    (by tidy; exact hps.of_part (by bv_omega)) (by tidy; exact hps.of_part (by bv_omega))
    (by tidy; exact hms.of_part (by bv_omega))
    (by tidy; exact (hsk.part (k := 272) (by bv_omega) (by omega)).of_part hin)
    (by tidy; exact ⟨by bv_omega, by bv_omega⟩)
    (by tidy; exact (hsk.part (k := 132) (by bv_omega) (by omega)).of_part hin)
    (by tidy; bv_omega) (by tidy; bv_omega) (by tidy; bv_omega)) fun u hu => ?_
  have hpcu := hu.pc
  have h2 := hu.kept 2#5 (by unfold kept; decide)
  have h8 := hu.kept 8#5 (by unfold kept; decide)
  have h9 := hu.kept 9#5 (by unfold kept; decide)
  have hsome := hu.some
  have hnone := hu.none
  have hrest := hu.rest
  revert hpcu h2 h8 h9 hsome hnone hrest
  tidy
  intro hpcu h2 h8 h9 hsome hnone hrest
  -- What `saved` itself had stored before the call.
  obtain ⟨X, hX⟩ : ∃ X : State, X = ((s.put (s.get 2#5 + 4294967292#32) (s.get 1#5)).put
      (s.get 2#5 + 4294967288#32) (s.get 8#5)).put (s.get 2#5 + 4294967284#32) (s.get 9#5) :=
    ⟨_, rfl⟩
  rw [← hX] at hsome hnone hrest
  have hXm : ∀ x, 12 ≤ (x - (s.get 2#5 + 4294967284#32)).toNat → X.mem x = s.mem x := fun x hx => by
    rw [hX]; simp (disch := first | bv_omega | fail) only [State.put_mem_ne]
  have hXra : X.word (s.get 2#5 + 4294967292#32) = s.get 1#5 := by rw [hX]; through
  have hX8 : X.word (s.get 2#5 + 4294967288#32) = s.get 8#5 := by rw [hX]; through
  have hX9 : X.word (s.get 2#5 + 4294967284#32) = s.get 9#5 := by rw [hX]; through
  clear hX
  -- What is known of memory after the call.
  have hstack : ∀ x, 416 ≤ (x - (s.get 2#5 - 416#32)).toNat → u.mem x = s.mem x := fun x hx => by
    rw [hrest x (by bv_omega) (by bv_omega), hXm x (by bv_omega)]
  have hword : ∀ y, 132 ≤ (y - (s.get 2#5 + 4294967152#32)).toNat →
      (y - (s.get 2#5 + 4294967152#32)).toNat + 4 ≤ 144 → u.word y = X.word y := fun y h1 h2 => by
    simp only [State.word]
    rw [hrest (y + 3) (by bv_omega) (by bv_omega), hrest (y + 2) (by bv_omega) (by bv_omega),
      hrest (y + 1) (by bv_omega) (by bv_omega), hrest y (by bv_omega) (by bv_omega)]
  have hra : u.word (s.get 2#5 + 4294967292#32) = s.get 1#5 :=
    (hword _ (by bv_omega) (by bv_omega)).trans hXra
  have hs0 : u.word (s.get 2#5 + 4294967288#32) = s.get 8#5 :=
    (hword _ (by bv_omega) (by bv_omega)).trans hX8
  have hs1 : u.word (s.get 2#5 + 4294967284#32) = s.get 9#5 :=
    (hword _ (by bv_omega) (by bv_omega)).trans hX9
  have hkX : ∀ x, (x - 2148532368#32).toNat < 680 → X.mem x = s.mem x := fun x hx =>
    hXm x (by have := hsk.after; have := hsk.before; bv_omega)
  have hfits : KernelGet.Fits X.mem (s.get 11#5 <<< 8 + 2148532536#32) ↔
      KernelGet.Fits s.mem (place (s.get 11#5)) := by
    unfold place
    constructor
    · intro hF i hi
      have := hF i hi
      rwa [hkX _ (by bv_omega), hkX _ (by bv_omega)] at this
    · intro hF i hi
      rw [hkX _ (by bv_omega), hkX _ (by bv_omega)]
      exact hF i hi
  have hloadu : Loaded u.mem entry code := hload.apart hstack hcs
  have hcopyu : Loaded u.mem Image.KernelMemcpy.entry Image.KernelMemcpy.code :=
    hcopy.apart hstack hps
  by_cases hF : KernelGet.Fits s.mem (place (s.get 11#5))
  · obtain ⟨h1, hv⟩ := hsome (hfits.2 hF)
    clear hsome hnone hfits
    walk_to 0x800066f2#32
    have hsa := hso.after
    have hsb := hso.before
    refine Leads.then (KernelMemcpy.memcpy_bytes _ 128 (by is_loaded)
      (by simp only [State.jump_pc]; rfl) (by tidy) (by tidy; bv_omega)
      (by tidy; exact hpo.of_off (by decide)) (by tidy; exact ⟨by bv_omega, by bv_omega⟩)
      (by tidy; right; bv_omega)) ?_
    rintro w ⟨j5, j6, j11, j12, j13, j14, j15, j16, j17, rfl⟩
    tidy
    walk
    rename_i p hp v1 hv1 v2 hv2 v3 hv3
    subst hv1 hv2 hv3 hp
    landed
    have hkept : ∀ r, kept r → r ≠ 2#5 → r ≠ 8#5 → r ≠ 9#5 → u.get r = s.get r := by
      intro r hr n2 n8 n9
      have e := hu.kept r hr
      rcases KernelGet.kept_cases r hr with c | c | c | c |
        ⟨n1, _, _, _, _, _, n10, n11, n12, _, _, _, _, _, _⟩
      · exact absurd c n2
      · exact absurd c n8
      · exact absurd c n9
      · subst c
        simpa only [State.jump_get, State.set_get, State.put_get, reduceIte, BitVec.reduceEq] using e
      · simpa only [State.jump_get, State.set_get, State.put_get, n1, n2, n8, n9, n10, n11, n12,
          reduceIte] using e
    refine ⟨fun n => absurd n h, fun _ _ => ⟨⟨?_, fun r hr => ?_⟩, ?_, fun i hi => ?_⟩,
      fun _ n => absurd hF n, fun x hs ho => ?_⟩
    · through
      rw [hra]
    · rcases KernelGet.kept_cases r hr with e | e | e | e |
        ⟨n1, n2, n5, n6, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, _⟩
      · subst e; through
      · subst e; through; exact hs0
      · subst e; through; exact hs1
      · subst e; through; exact hkept _ hr (by decide) (by decide) (by decide)
      · simp only [State.jump_get, State.set_get, State.put_get, State.copy_get, n1, n2, n5, n6, n8,
          n9, n10, n11, n12, n13, n14, n15, n16, n17, reduceIte]
        exact hkept r hr n2 n8 n9
    · through
    · through
      have c : (s.get 10#5 + 4#32 + BitVec.ofNat 32 i - (s.get 10#5 + 4#32)).toNat < 128 := by
        bv_omega
      simp only [State.copy_mem, c, reduceIte]
      rw [show s.get 2#5 + 4294967156#32 + (s.get 10#5 + 4#32 + BitVec.ofNat 32 i -
          (s.get 10#5 + 4#32)) = s.get 2#5 + (4294967156#32 + BitVec.ofNat 32 i) by bv_omega,
        hv i hi, hkX _ (by bv_omega),
        show s.get 11#5 <<< 8 + (2148532536#32 + BitVec.ofNat 32 i) =
          place (s.get 11#5) + BitVec.ofNat 32 i by unfold place; bv_omega]
    · through
      have c : ¬(x - (s.get 10#5 + 4#32)).toNat < 128 := by bv_omega
      simp only [State.copy_mem, c, reduceIte]
      exact hstack x hs
  · have h0 := hnone fun hF' => hF (hfits.1 hF')
    clear hsome hnone hfits
    walk_to 0x8000438a#32
    mstep; mstep; mstep; mstep; mstep
    rename_i p hp v1 hv1 v2 hv2
    subst hv1 hv2 hp
    landed
    have hkern : ∀ y, (y - 2148532368#32).toNat + 4 ≤ 680 → u.word y = s.word y := fun y hy => by
      have := hsk.after
      have := hsk.before
      simp only [State.word]
      rw [hstack (y + 3) (by bv_omega), hstack (y + 2) (by bv_omega), hstack (y + 1) (by bv_omega),
        hstack y (by bv_omega)]
    refine ⟨fun n => absurd n h, fun _ hF' => absurd hF' hF, fun _ _ => ⟨?_, ?_, ?_, ?_⟩,
      fun x hs ho => ?_⟩
    · through
    · through
    · through; exact hkern _ (by decide)
    · through; exact hkern _ (by decide)
    · through; exact hstack x hs

#print axioms saved_bytes

end MC.Proof.KernelSaved
