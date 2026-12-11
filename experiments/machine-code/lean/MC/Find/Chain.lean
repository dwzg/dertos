import MC.Find.Entered
import MC.Find.Meets

/-!
# One stretch of code after another

A function of the model that calls several functions with loops is a
chain of binds. The machine's code for it is the stretches of those
loops with code between them. What joins a stretch to what follows is
said here once.
-/

open Aeneas Aeneas.Std Result MC

namespace MC.Find

/-- A bind of the model: the machine gets to where the first part's
result is, and from every such state to the result of the rest. -/
theorem returns_then {γ β : Type} {s : State} {P : γ → State → Prop} {Q : β → State → Prop}
    {m : Result γ} {k : γ → Result β} (hm : Gen.Returns m fun b => Leads s (P b))
    (hk : ∀ b u, P b u → Gen.Returns (k b) fun r => Leads u (Q r)) :
    Gen.Returns (Std.bind m k) fun r => Leads s (Q r) :=
  Gen.Returns.bind hm fun b hb => returns_after hb (hk b)

/-- Two things that hold of what one call of the model returns hold together. -/
theorem returns_both {α : Type} {m : Result α} {p q : α → Prop} (hp : Gen.Returns m p)
    (hq : Gen.Returns m q) : Gen.Returns m fun r => p r ∧ q r := by
  cases m with
  | ret x => exact Gen.Returns.ok_iff.mpr ⟨Gen.Returns.ok_iff.mp hp, Gen.Returns.ok_iff.mp hq⟩
  | _ => first | exact Gen.Returns.vis | exact Gen.Returns.div | exact hp

/-- What is proven of the source holds of a value that the model returns. -/
theorem returns_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) : Gen.Returns m p := by
  obtain ⟨r, rfl, hp⟩ := returned h
  exact Gen.Returns.ok_iff.mpr hp

/-- Code that stores nothing has stored nothing outside any area. -/
theorem Wrote.inside {rs : List Reg} {t u : State} (h : Wrote rs t u) (a : Word) (n : Nat) :
    WroteIn rs a n t u :=
  ⟨fun x _ => by rw [h.1], h.2⟩

theorem WroteIn.wider {xs zs : List Reg} {a : Word} {n : Nat} {t u : State} (h : WroteIn xs a n t u)
    (hs : xs ⊆ zs) : WroteIn zs a n t u :=
  ⟨h.1, fun q hq => h.2 q fun m => hq (hs m)⟩

/-- Two stretches that store in the same area, one after the other. -/
theorem WroteIn.then {xs ys zs : List Reg} {a : Word} {n : Nat} {t u v : State} (h1 : WroteIn xs a n t u)
    (h2 : WroteIn ys a n u v) (ha : xs ⊆ zs) (hb : ys ⊆ zs) : WroteIn zs a n t v :=
  ⟨fun x hx => (h2.1 x hx).trans (h1.1 x hx), fun q hq =>
    (h2.2 q fun m => hq (hb m)).trans (h1.2 q fun m => hq (ha m))⟩

/-- A checked subtraction of the model that returns a value returns the
difference, and nothing was borrowed. -/
theorem sub_returns {ty} (x y : UScalar ty) :
    Gen.Returns (x - y) fun z => y.val ≤ x.val ∧ z.val = x.val - y.val := by
  refine Gen.Returns.iff.mpr fun z h => ?_
  have := UScalar.sub_equiv x y
  rw [h] at this
  have h1 := this.1
  have h2 := this.2.1
  exact ⟨h1, by omega⟩

/-- What a mask made of a comparison lets through: nothing, or all. -/
theorem pick_none (x : Word) : (1#32 + 4294967295#32) &&& x = 0#32 := by
  rw [show (1#32 + 4294967295#32 : Word) = 0#32 from rfl, BitVec.zero_and]

theorem pick_all (x : Word) : (0#32 + 4294967295#32) &&& x = x := by
  rw [show (0#32 + 4294967295#32 : Word) = BitVec.allOnes 32 from rfl, BitVec.allOnes_and]

/-- What code wrote: the registers of `rs`, and memory only inside the
areas of `areas`. -/
def WroteAll (rs : List Reg) (areas : List (Word × Nat)) (t u : State) : Prop :=
  (∀ x : Word, (∀ p ∈ areas, p.2 ≤ (x - p.1).toNat) → u.mem x = t.mem x) ∧ ∀ q, q ∉ rs → u.reg q = t.reg q

theorem WroteAll.none (rs : List Reg) (areas : List (Word × Nat)) (t : State) : WroteAll rs areas t t :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem WroteIn.all {rs : List Reg} {a : Word} {n : Nat} {t u : State} (h : WroteIn rs a n t u)
    {areas : List (Word × Nat)} (hm : (a, n) ∈ areas) : WroteAll rs areas t u :=
  ⟨fun x hx => h.1 x (hx _ hm), h.2⟩

theorem Wrote.all {rs : List Reg} {t u : State} (h : Wrote rs t u) (areas : List (Word × Nat)) :
    WroteAll rs areas t u :=
  ⟨fun x _ => by rw [h.1], h.2⟩

theorem WroteAll.then {xs ys zs : List Reg} {areas : List (Word × Nat)} {t u v : State}
    (h1 : WroteAll xs areas t u) (h2 : WroteAll ys areas u v) (ha : xs ⊆ zs) (hb : ys ⊆ zs) :
    WroteAll zs areas t v :=
  ⟨fun x hx => (h2.1 x hx).trans (h1.1 x hx), fun q hq =>
    (h2.2 q fun m => hq (hb m)).trans (h1.2 q fun m => hq (ha m))⟩

theorem WroteAll.jump {rs : List Reg} {areas : List (Word × Nat)} {t u : State} (h : WroteAll rs areas t u)
    (p : Word) : WroteAll rs areas t (u.jump p) :=
  ⟨fun x hx => by rw [State.jump_mem]; exact h.1 x hx, fun q hq => by rw [State.jump_reg]; exact h.2 q hq⟩

theorem WroteAll.set {rs : List Reg} {areas : List (Word × Nat)} {t u : State} (h : WroteAll rs areas t u)
    {r : Reg} (hr : r ∈ rs) (v : Word) : WroteAll rs areas t (u.set r v) :=
  ⟨fun x hx => by rw [State.set_mem]; exact h.1 x hx, fun q hq => by
    have ne : q ≠ r := fun e => hq (e ▸ hr)
    rw [State.set_reg _ _ ne]; exact h.2 q hq⟩

/-- A word stored inside one of the areas. -/
theorem WroteAll.put {rs : List Reg} {areas : List (Word × Nat)} {t u : State} (h : WroteAll rs areas t u)
    (b v : Word) {a : Word} {n : Nat} (hm : (a, n) ∈ areas) (hb : (b - a).toNat + 4 ≤ n) :
    WroteAll rs areas t (u.put b v) :=
  ⟨fun x hx => by
    have hx' : n ≤ (x - a).toNat := hx _ hm
    rw [State.put_mem_ne _ _ (by bv_omega)]; exact h.1 x hx,
   fun q hq => by rw [State.put_reg]; exact h.2 q hq⟩

theorem WroteAll.get {rs : List Reg} {areas : List (Word × Nat)} {t u : State} (h : WroteAll rs areas t u)
    {q : Reg} (hq : q ∉ rs) : u.get q = t.get q := by
  unfold State.get
  rw [h.2 q hq]

theorem WroteAll.more {rs : List Reg} {areas wider : List (Word × Nat)} {t u : State}
    (h : WroteAll rs areas t u) (hs : areas ⊆ wider) : WroteAll rs wider t u :=
  ⟨fun x hx => h.1 x fun p hp => hx p (hs hp), h.2⟩

/-- A word that lies outside every area that code stored in. -/
theorem WroteAll.word {rs : List Reg} {areas : List (Word × Nat)} {t u : State} (h : WroteAll rs areas t u)
    (x : Word) (hx : ∀ p ∈ areas, p.2 ≤ (x - p.1).toNat ∧ (x - p.1).toNat + 4 ≤ 2 ^ 32) : u.word x = t.word x := by
  unfold State.word
  rw [h.1 x fun p hp => by have := hx p hp; bv_omega, h.1 (x + 1) fun p hp => by have := hx p hp; bv_omega,
    h.1 (x + 2) fun p hp => by have := hx p hp; bv_omega, h.1 (x + 3) fun p hp => by have := hx p hp; bv_omega]

/-- A word lies outside each of the areas of a list. -/
macro "outside_all" : tactic => `(tactic| (
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_singleton] at hp
  first
  | (subst hp; dsimp only; constructor <;> bv_omega)
  | (rcases hp with rfl | rfl <;> dsimp only <;> constructor <;> bv_omega)
  | (rcases hp with rfl | rfl | rfl <;> dsimp only <;> constructor <;> bv_omega)))

/-- A word that lies outside the area that code stored in. -/
theorem WroteIn.word {rs : List Reg} {a : Word} {n : Nat} {t u : State} (h : WroteIn rs a n t u)
    (x : Word) (hx : n ≤ (x - a).toNat ∧ (x - a).toNat + 4 ≤ 2 ^ 32) : u.word x = t.word x := by
  unfold State.word
  rw [h.1 x (by bv_omega), h.1 (x + 1) (by bv_omega), h.1 (x + 2) (by bv_omega), h.1 (x + 3) (by bv_omega)]

/-- Code that lies apart from the area that a stretch stored in is still
loaded behind it. -/
theorem _root_.MC.Loaded.wrote_in {t u : State} {base a : Word} {bytes : Array (BitVec 8)} {n : Nat}
    {rs : List Reg} (h : Loaded t.mem base bytes) (hw : WroteIn rs a n t u) (ha : Apart base bytes.size a n) :
    Loaded u.mem base bytes := fun i hi => by
  rw [hw.1 _ (by have := ha.after; have := ha.before; bv_omega)]
  exact h i hi

end MC.Find
