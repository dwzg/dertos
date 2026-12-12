import MC.Find.Chain

/-!
# What a frame leaves alone

A function with a frame stores below the stack pointer before its first
loop, and its result at an address that its caller gives it. What the
loops read lies apart from both: these lemmas carry what is known of it
across such stores, one entry of a table at a time.
-/

open MC

namespace MC.Find

/-- A word stored at an address leaves the word further on as it is. -/
theorem put_word_ahead (s : State) (p c w : Word) (h : 4 ≤ c.toNat ∧ c.toNat + 4 ≤ 2 ^ 32) :
    (s.put p w).word (p + c) = s.word (p + c) :=
  State.put_word_ne _ _ (by constructor <;> bv_omega)

/-- Stores into an area apart from the bytes leave them. -/
theorem WroteIn.kept {rs : List Reg} {a : Word} {n : Nat} {t u : State} (h : WroteIn rs a n t u)
    {q : Word} {m : Nat} (ha : Apart q m a n) : Kept t u q m :=
  fun d hd => h.1 _ (by have := ha.after; have := ha.before; bv_omega)

theorem WroteAll.kept {rs : List Reg} {areas : List (Word × Nat)} {t u : State} (h : WroteAll rs areas t u)
    {q : Word} {m : Nat} (ha : ∀ p ∈ areas, Apart q m p.1 p.2) : Kept t u q m :=
  fun d hd => h.1 _ fun p hp => by have := (ha p hp).after; have := (ha p hp).before; bv_omega

/-- Code apart from every area that a stretch stored in is still loaded behind it. -/
theorem _root_.MC.Loaded.wrote_all {rs : List Reg} {areas : List (Word × Nat)} {t u : State} {base : Word}
    {bytes : Array (BitVec 8)} (h : Loaded t.mem base bytes) (hw : WroteAll rs areas t u)
    (ha : ∀ p ∈ areas, Apart base bytes.size p.1 p.2) : Loaded u.mem base bytes := fun i hi => by
  rw [hw.1 _ fun p hp => by have := (ha p hp).after; have := (ha p hp).before; bv_omega]
  exact h i hi

/-- Areas that lie within one: what was written in them was written in it. -/
theorem WroteAll.within {rs : List Reg} {areas : List (Word × Nat)} {t u : State} (h : WroteAll rs areas t u)
    {a : Word} {n : Nat} (hin : ∀ p ∈ areas, (p.1 - a).toNat + p.2 ≤ n) :
    WroteIn rs a n t u :=
  ⟨fun x hx => h.1 x fun p hp => by have := hin p hp; bv_omega, h.2⟩

theorem WroteAll.wider {xs ys : List Reg} {areas : List (Word × Nat)} {t u : State} (h : WroteAll xs areas t u)
    (hs : xs ⊆ ys) : WroteAll ys areas t u :=
  ⟨h.1, fun q hq => h.2 q fun m => hq (hs m)⟩

/-- A register that the code saved and loads back is as it was. -/
theorem WroteAll.back {rs : List Reg} {areas : List (Word × Nat)} {t u : State} {r : Reg}
    (h : WroteAll (r :: rs) areas t u) (hr : r ≠ 0) (v : Word) (hv : v = t.get r) :
    WroteAll rs areas t (u.set r v) :=
  ⟨fun x hx => by rw [State.set_mem]; exact h.1 x hx, fun q hq => by
    by_cases e : q = r
    · subst e
      unfold State.set
      simp only [hr, ↓reduceIte, hv, State.get]
    · rw [State.set_reg _ _ e]; exact h.2 q fun m => by
        rcases List.mem_cons.mp m with m | m
        · exact e m
        · exact hq m⟩

/-- An entry of a table lies within the table. -/
theorem Apart.row {base a : Word} {c len j n : Nat} (ha : Apart base (c * len) a n) (hj : j < len) :
    Apart (base + BitVec.ofNat 32 (c * j)) c a n := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact ⟨by simpa using ha.after, by simp only [Nat.zero_mul, BitVec.add_zero, Nat.add_zero]; bv_omega⟩
  have h1 : c * j + c ≤ c * len := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left c hj
  have h2 := ha.after
  have h3 := ha.before
  generalize c * j = k at *
  generalize c * len = l at *
  have h4 : k < 2 ^ 32 := by omega
  exact ⟨by bv_omega, by bv_omega⟩

/-- Bytes copied into an area of the list leave the rest. -/
theorem WroteAll.copy {rs : List Reg} {areas : List (Word × Nat)} {t u : State} (h : WroteAll rs areas t u)
    (a b : Word) (n : Nat) {c : Word} {m : Nat} (hm : (c, m) ∈ areas) (hb : (a - c).toNat + n ≤ m) :
    WroteAll rs areas t (u.copy a b n) :=
  ⟨fun x hx => by
    have := hx _ hm
    dsimp only at this
    rw [State.copy_mem, passed _ _ (by bv_omega)]
    exact h.1 x hx, h.2⟩

/-- Bytes written into an area of the list leave the rest. -/
theorem WroteAll.patch {rs : List Reg} {areas : List (Word × Nat)} {t u : State} (h : WroteAll rs areas t u)
    (a : Word) (n : Nat) (f : Word → BitVec 8) {c : Word} {m : Nat} (hm : (c, m) ∈ areas)
    (hb : (a - c).toNat + n ≤ m) : WroteAll rs areas t (u.patch a n f) :=
  ⟨fun x hx => by
    have := hx _ hm
    dsimp only at this
    rw [State.patch_mem, passed _ _ (by bv_omega)]
    exact h.1 x hx, h.2⟩

/-- The machine has come to `p`, and has written no register but `rs` and
no byte outside `areas`. -/
def Reached (p : Word) (rs : List Reg) (areas : List (Word × Nat)) (s u : State) : Prop :=
  u.pc = p ∧ WroteAll rs areas s u

/-- A word inside an area `A` that lies apart from an area `a`, of which
the bytes from `w` on are a part, is none of them. -/
theorem Apart.word_out {A a w x : Word} {N M n : Nat} (h : Apart A N a M) (hx : (x - A).toNat + 4 ≤ N)
    (hw : (w - a).toNat + n ≤ M) : n ≤ (x - w).toNat ∧ (x - w).toNat + 4 ≤ 2 ^ 32 := by
  have := h.after; have := h.before; bv_omega

/-- The same, for a word stored at `w`. -/
theorem Apart.put_out {A a w x : Word} {N M : Nat} (h : Apart A N a M) (hx : (x - A).toNat + 4 ≤ N)
    (hw : (w - a).toNat + 4 ≤ M) : 4 ≤ (x - w).toNat ∧ 4 ≤ (w - x).toNat := by
  have := h.after; have := h.before; bv_omega

/-! Code that the compiler put into its caller has no frame: an area of
no bytes, outside which the memory is as it was. -/

theorem WroteIn.as_wrote {rs : List Reg} {a : Word} {t u : State} (h : WroteIn rs a 0 t u) : Wrote rs t u :=
  ⟨funext fun x => h.1 x (Nat.zero_le _), h.2⟩

theorem WroteIn.kept_all {rs : List Reg} {a : Word} {t u : State} (h : WroteIn rs a 0 t u)
    (q : Word) (m : Nat) : Kept t u q m :=
  fun _ _ => h.1 _ (Nat.zero_le _)

theorem _root_.MC.Loaded.wrote_nothing {t u : State} {base a : Word} {bytes : Array (BitVec 8)}
    {rs : List Reg} (h : Loaded t.mem base bytes) (hw : WroteIn rs a 0 t u) : Loaded u.mem base bytes := by
  rw [hw.as_wrote.1]; exact h

end MC.Find
