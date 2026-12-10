import MC.Find.Loop

/-!
# A loop that stores

What a loop that writes its table leaves of the state it began in: the
registers that it does not write, and memory outside the table.
-/

open MC
open Aeneas Aeneas.Std Result

namespace MC.Find

/-- The state `u` has the memory of `t` outside `n` bytes from `a`, and
its registers but for those of `rs`. -/
def WroteIn (rs : List Reg) (a : Word) (n : Nat) (t u : State) : Prop :=
  (∀ x : Word, n ≤ (x - a).toNat → u.mem x = t.mem x) ∧ ∀ q, q ∉ rs → u.reg q = t.reg q

theorem WroteIn.none (rs : List Reg) (a : Word) (n : Nat) (t : State) : WroteIn rs a n t t :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem WroteIn.jump {rs : List Reg} {a : Word} {n : Nat} {t u : State} (h : WroteIn rs a n t u)
    (p : Word) : WroteIn rs a n t (u.jump p) :=
  ⟨fun x hx => by rw [State.jump_mem]; exact h.1 x hx, fun q hq => by rw [State.jump_reg]; exact h.2 q hq⟩

theorem WroteIn.set {rs : List Reg} {a : Word} {n : Nat} {t u : State} (h : WroteIn rs a n t u)
    {r : Reg} (hr : r ∈ rs) (v : Word) : WroteIn rs a n t (u.set r v) :=
  ⟨fun x hx => by rw [State.set_mem]; exact h.1 x hx, fun q hq => by
    have ne : q ≠ r := fun e => hq (e ▸ hr)
    rw [State.set_reg _ _ ne]; exact h.2 q hq⟩

/-- A word stored inside the area. -/
theorem WroteIn.put {rs : List Reg} {a : Word} {n : Nat} {t u : State} (h : WroteIn rs a n t u)
    (b v : Word) (hb : (b - a).toNat + 4 ≤ n) : WroteIn rs a n t (u.put b v) :=
  ⟨fun x hx => by rw [State.put_mem_ne _ _ (by bv_omega)]; exact h.1 x hx,
   fun q hq => by rw [State.put_reg]; exact h.2 q hq⟩

theorem WroteIn.of_eq {rs : List Reg} {a a' : Word} {n n' : Nat} {t u : State}
    (h : WroteIn rs a n t u) (ea : a' = a) (en : n' = n) : WroteIn rs a' n' t u := by
  subst ea en; exact h

/-- A part of the second of two areas that lie apart lies apart from the
first. -/
theorem _root_.MC.Apart.within {a b x : Word} {n m k : Nat} (h : Apart a n b m)
    (hx : (x - b).toNat + k ≤ m) : Apart a n x k := by
  obtain ⟨h1, h2⟩ := h
  constructor <;> bv_omega

/-- The entry that a register stands at lies inside the table that ends
where the register stops. -/
theorem _root_.MC.Steps.inside {p e : Word} {c n m : Nat} (h : Steps p e c m) (hm : 0 < m) (hmn : m ≤ n)
    (hn : c * n < 2 ^ 32) : (p - (e - BitVec.ofNat 32 (c * n))).toNat + c ≤ c * n := by
  unfold Steps at h
  have h1 : c * m ≤ c * n := Nat.mul_le_mul_left c hmn
  have h2 : c ≤ c * m := Nat.le_mul_of_pos_right c hm
  generalize c * n = N at *
  generalize c * m = M at *
  bv_omega

/-- A word of that entry lies inside the table too. -/
theorem _root_.MC.Steps.word_inside {p e a : Word} {c n m : Nat} (h : Steps p e c m) (hm : 0 < m)
    (hmn : m ≤ n) (hn : c * n < 2 ^ 32) (ha : (a - p).toNat + 4 ≤ c) :
    (a - (e - BitVec.ofNat 32 (c * n))).toNat + 4 ≤ c * n := by
  unfold Steps at h
  have h1 : c * m ≤ c * n := Nat.mul_le_mul_left c hmn
  have h2 : c ≤ c * m := Nat.le_mul_of_pos_right c hm
  generalize c * n = N at *
  generalize c * m = M at *
  bv_omega

/-- A register that the loop does not write is as it was. -/
theorem WroteIn.get {rs : List Reg} {a : Word} {n : Nat} {t u : State} (h : WroteIn rs a n t u)
    {q : Reg} (hq : q ∉ rs) : u.get q = t.get q := by
  unfold State.get
  rw [h.2 q hq]

/-- A word of an entry that lies `m` bytes before the one that a word is
stored in is apart from that word. -/
theorem back_apart {p a d : Word} {c m : Nat} (h1 : c ≤ m) (h2 : m + c ≤ 2 ^ 32)
    (hd : d.toNat + 4 ≤ c) (ha : (a - p).toNat + 4 ≤ c) :
    4 ≤ (p - BitVec.ofNat 32 m + d - a).toNat ∧ 4 ≤ (a - (p - BitVec.ofNat 32 m + d)).toNat := by
  constructor <;> bv_omega

/-- The same for an entry that lies `m` bytes behind. -/
theorem ahead_apart {p a d : Word} {c m : Nat} (h1 : c ≤ m) (h2 : m + c ≤ 2 ^ 32)
    (hd : d.toNat + 4 ≤ c) (ha : (a - p).toNat + 4 ≤ c) :
    4 ≤ (p + (BitVec.ofNat 32 m + d) - a).toNat ∧ 4 ≤ (a - (p + (BitVec.ofNat 32 m + d))).toNat := by
  constructor <;> bv_omega

/-- A word stored further on leaves the word at an address as it is. -/
theorem put_word_base (s : State) (p c w : Word) (h : 4 ≤ c.toNat ∧ c.toNat + 4 ≤ 2 ^ 32) :
    (s.put (p + c) w).word p = s.word p :=
  State.put_word_ne _ _ (by constructor <;> bv_omega)

/-- Borrowing an entry of a slice to change it gives that entry and the
slice with another one in its place. -/
theorem index_mut_returns {α : Type} (v : Slice α) (i : Usize) :
    Gen.Returns (Slice.index_mut_usize v i) fun x =>
      ∃ _ : i.val < v.val.length, x = (v.val[i.val], Slice.set v i) :=
  Gen.Returns.bind (index_returns v i) fun _ ⟨h, e⟩ => Gen.Returns.ok_iff.mpr ⟨h, by rw [e]⟩

/-- A byte of an entry whose words are as they were. -/
theorem mem_of_words {s u : State} {p : Word} {n : Nat}
    (hw : ∀ d : Word, d.toNat + 4 ≤ n → u.word (p + d) = s.word (p + d)) (d : Word) (hd : d.toNat + 4 ≤ n) :
    u.mem (p + d) = s.mem (p + d) := by
  have low : ∀ a b c e : BitVec 8, (a ++ b ++ c ++ e).setWidth 8 = e := by
    intro a b c e
    ext i hi
    simp only [BitVec.getElem_setWidth] 
    rw [BitVec.getLsbD_append, if_pos hi, BitVec.getLsbD_eq_getElem]
  have h := congrArg (fun w : Word => w.setWidth 8) (hw d hd)
  simp only [State.word, low] at h
  exact h

end MC.Find
