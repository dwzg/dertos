import MC.Machine
import DeRTOS.Proofs.Checksum

/-!
# Running code on the machine, in a proof

What holds of a state after a register or the program counter was written,
and the tactics that take an image through its instructions one by one.
-/

namespace MC

namespace State

@[simp] theorem set_zero (s : State) (v : Word) : s.set 0#5 v = s := rfl
@[simp] theorem set_pc (s : State) (r : Reg) (v : Word) : (s.set r v).pc = s.pc := by
  unfold set; split <;> rfl
@[simp] theorem set_mem (s : State) (r : Reg) (v : Word) : (s.set r v).mem = s.mem := by
  unfold set; split <;> rfl
@[simp] theorem set_word (s : State) (r : Reg) (v a : Word) : (s.set r v).word a = s.word a := by
  unfold set; split <;> rfl
@[simp] theorem jump_pc (s : State) (p : Word) : (s.jump p).pc = p := by
  cases s; rfl
@[simp] theorem jump_mem (s : State) (p : Word) : (s.jump p).mem = s.mem := by
  cases s; rfl
@[simp] theorem jump_word (s : State) (p a : Word) : (s.jump p).word a = s.word a := by
  cases s; rfl
@[simp] theorem get_zero (s : State) : s.get 0#5 = 0#32 := by
  cases s; rfl
@[simp] theorem jump_get (s : State) (p : Word) (q : Reg) : (s.jump p).get q = s.get q := by
  cases s; rfl

@[simp] theorem set_get (s : State) (r q : Reg) (v : Word) :
    (s.set r v).get q = if q = r then (if q = 0 then 0 else v) else s.get q := by
  by_cases hr : r = 0 <;> by_cases hq : q = 0 <;> by_cases h : q = r <;> simp_all [get, set]

theorem jump_reg (s : State) (p : Word) (q : Reg) : (s.jump p).reg q = s.reg q := rfl

theorem set_reg (s : State) {r q : Reg} (v : Word) (h : q ≠ r) : (s.set r v).reg q = s.reg q := by
  unfold set; split <;> simp [h]

/-- A state that has the memory of `t`, and its registers but for those of
`rs`, is `t` with those registers written and the program counter moved:
what a piece of code without stores leaves, said without what it computed. -/
theorem frame (rs : List Reg) {s t : State} (hzero : 0#5 ∉ rs)
    (hreg : ∀ q, q ∉ rs → s.reg q = t.reg q) (hmem : s.mem = t.mem) :
    s = (rs.foldl (fun u r => u.set r (s.get r)) t).jump s.pc := by
  have fold : ∀ rs : List Reg, 0#5 ∉ rs → ∀ u : State,
      (rs.foldl (fun u r => u.set r (s.get r)) u).mem = u.mem ∧
      ∀ q, (rs.foldl (fun u r => u.set r (s.get r)) u).reg q = if q ∈ rs then s.reg q else u.reg q := by
    intro rs
    induction rs with
    | nil => intro _ u; simp
    | cons r rs ih =>
      intro hz u
      have hr : r ≠ 0#5 := fun h => hz (by subst h; exact List.mem_cons_self)
      obtain ⟨hm, hq⟩ := ih (fun h => hz (List.mem_cons_of_mem _ h)) (u.set r (s.get r))
      refine ⟨by rw [List.foldl_cons, hm, set_mem], fun q => ?_⟩
      rw [List.foldl_cons, hq]
      by_cases h1 : q ∈ rs
      · simp [h1]
      · by_cases h2 : q = r
        · subst h2; simp [h1, set, get, hr]
        · simp [h1, h2, set, hr]
  obtain ⟨hm, hq⟩ := fold rs hzero t
  have same : ∀ a b : State, a.pc = b.pc → a.reg = b.reg → a.mem = b.mem → a = b := by
    intro a b; cases a; cases b; simp_all
  refine same _ _ rfl (funext fun q => ?_) (hmem.trans hm.symm)
  show s.reg q = (rs.foldl (fun u r => u.set r (s.get r)) t).reg q
  rw [hq]
  by_cases h : q ∈ rs
  · simp only [h, ite_true]
  · simp only [h, ite_false]; exact hreg q h

/-! A state in order: the jump outermost, then one `set` for each register,
the registers in ascending order. -/

theorem jump_jump (s : State) (p q : Word) : (s.jump p).jump q = s.jump q := by
  cases s; rfl

theorem set_jump (s : State) (p : Word) (r : Reg) (v : Word) :
    (s.jump p).set r v = (s.set r v).jump p := by
  unfold set; split <;> rfl

theorem set_set (s : State) (r : Reg) (v w : Word) : (s.set r v).set r w = s.set r w := by
  by_cases h : r = 0
  · simp only [set, h, ite_true]
  · simp only [set, h, ite_false]
    congr 1
    funext q
    by_cases hq : q = r <;> simp [hq]

/-- A register written with what it holds. -/
theorem set_same (s : State) (r : Reg) (v : Word) (hv : s.get r = v) : s.set r v = s := by
  subst hv
  cases s
  simp only [set, get]
  split
  · rfl
  · congr 1
    funext q
    by_cases hq : q = r <;> simp [hq]

theorem set_swap (s : State) (r q : Reg) (v w : Word) (h : r < q) :
    (s.set q v).set r w = (s.set r w).set q v := by
  have hne : r ≠ q := by bv_omega
  simp only [set]
  by_cases hr0 : r = 0 <;> by_cases hq0 : q = 0 <;> simp only [hr0, hq0, ite_true, ite_false]
  congr 1
  funext x
  by_cases hr : x = r <;> by_cases hq : x = q <;> simp_all

/-! Memory. A store is kept innermost, below the registers. -/

@[simp] theorem store_pc (s : State) (a : Word) (b : BitVec 8) : (s.store a b).pc = s.pc := by
  cases s; rfl
@[simp] theorem store_get (s : State) (a : Word) (b : BitVec 8) (q : Reg) :
    (s.store a b).get q = s.get q := by
  cases s; rfl
@[simp] theorem put_pc (s : State) (a v : Word) : (s.put a v).pc = s.pc := by
  cases s; rfl
@[simp] theorem put_get (s : State) (a v : Word) (q : Reg) : (s.put a v).get q = s.get q := by
  cases s; rfl

theorem store_mem (s : State) (a x : Word) (b : BitVec 8) :
    (s.store a b).mem x = if x = a then b else s.mem x := by
  cases s; rfl

theorem store_jump (s : State) (p a : Word) (b : BitVec 8) :
    (s.jump p).store a b = (s.store a b).jump p := by
  cases s; rfl
theorem store_set (s : State) (r : Reg) (v a : Word) (b : BitVec 8) :
    (s.set r v).store a b = (s.store a b).set r v := by
  unfold set; split <;> rfl
theorem put_jump (s : State) (p a v : Word) : (s.jump p).put a v = (s.put a v).jump p := by
  cases s; rfl
theorem put_set (s : State) (r : Reg) (w a v : Word) :
    (s.set r w).put a v = (s.put a v).set r w := by
  simp only [put, store_set]

theorem store_mem_same (s : State) (a : Word) (b : BitVec 8) : (s.store a b).mem a = b := by
  simp [store_mem]

theorem store_mem_ne (s : State) {a x : Word} (b : BitVec 8) (h : x ≠ a) :
    (s.store a b).mem x = s.mem x := by
  simp [store_mem, h]

theorem put_mem_ne (s : State) {a x : Word} (v : Word) (h : 4 ≤ (x - a).toNat) :
    (s.put a v).mem x = s.mem x := by
  unfold put
  rw [store_mem_ne _ _ (by bv_omega), store_mem_ne _ _ (by bv_omega),
    store_mem_ne _ _ (by bv_omega), store_mem_ne _ _ (by bv_omega)]

theorem bytes_word (v : Word) :
    v.extractLsb 31 24 ++ v.extractLsb 23 16 ++ v.extractLsb 15 8 ++ v.extractLsb 7 0 = v := by
  ext i hi
  simp
  grind

theorem put_word_same (s : State) (a v : Word) : (s.put a v).word a = v := by
  have h1 : a ≠ a + 1 := by bv_omega
  have h2 : a ≠ a + 2 := by bv_omega
  have h3 : a ≠ a + 3 := by bv_omega
  have h12 : a + 1 ≠ a + 2 := by bv_omega
  have h13 : a + 1 ≠ a + 3 := by bv_omega
  have h23 : a + 2 ≠ a + 3 := by bv_omega
  simp only [word, put, store_mem, h1, h2, h3, h12, h13, h23, ite_true, ite_false]
  exact bytes_word v

/-! Memory filled with a byte: what a loop of stores leaves. -/

@[simp] theorem fill_get (s : State) (a : Word) (n : Nat) (b : BitVec 8) (q : Reg) :
    (s.fill a n b).get q = s.get q := by
  cases s; rfl
@[simp] theorem fill_pc (s : State) (a : Word) (n : Nat) (b : BitVec 8) :
    (s.fill a n b).pc = s.pc := rfl
theorem fill_mem (s : State) (a x : Word) (n : Nat) (b : BitVec 8) :
    (s.fill a n b).mem x = if (x - a).toNat < n then b else s.mem x := rfl
theorem fill_jump (s : State) (p a : Word) (n : Nat) (b : BitVec 8) :
    (s.jump p).fill a n b = (s.fill a n b).jump p := rfl
theorem fill_set (s : State) (r : Reg) (v a : Word) (n : Nat) (b : BitVec 8) :
    (s.set r v).fill a n b = (s.fill a n b).set r v := by
  unfold set; split <;> rfl

theorem fill_zero (s : State) (a : Word) (b : BitVec 8) : s.fill a 0 b = s := by
  cases s; simp [fill]

/-- A word outside a filled area is as it was. -/
theorem fill_word_ne (s : State) {a x : Word} (n : Nat) (b : BitVec 8)
    (h : n ≤ (x - a).toNat ∧ (x - a).toNat + 4 ≤ 2 ^ 32) : (s.fill a n b).word x = s.word x := by
  have h0 : ¬(x - a).toNat < n := by omega
  have h1 : ¬(x + 1 - a).toNat < n := by bv_omega
  have h2 : ¬(x + 2 - a).toNat < n := by bv_omega
  have h3 : ¬(x + 3 - a).toNat < n := by bv_omega
  simp only [word, fill_mem, h0, h1, h2, h3, reduceIte]

/-- A byte stored, and the same byte in the places after it. -/
theorem fill_store (s : State) (a : Word) (n : Nat) (b : BitVec 8) :
    (s.store a b).fill (a + 1#32) n b = s.fill a (n + 1) b := by
  obtain ⟨pc, reg, mem⟩ := s
  simp only [fill, store, State.mk.injEq, true_and]
  funext x
  by_cases h : x = a
  · subst h
    simp
  · have e : (x - a).toNat = (x - (a + 1#32)).toNat + 1 := by bv_omega
    simp [h, e]

/-- A word of four equal bytes stored, and the same byte in the places
after it. -/
theorem fill_put (s : State) (a : Word) (n : Nat) (b : BitVec 8) :
    (s.put a (b ++ b ++ b ++ b)).fill (a + 4#32) n b = s.fill a (n + 4) b := by
  have e0 : (b ++ b ++ b ++ b).extractLsb 7 0 = b := by ext i hi; simp; grind
  have e1 : (b ++ b ++ b ++ b).extractLsb 15 8 = b := by ext i hi; simp; grind
  have e2 : (b ++ b ++ b ++ b).extractLsb 23 16 = b := by ext i hi; simp; grind
  have e3 : (b ++ b ++ b ++ b).extractLsb 31 24 = b := by ext i hi; simp; grind
  unfold put
  rw [e0, e1, e2, e3, show a + 4#32 = a + 3 + 1#32 by bv_omega, fill_store,
    show a + 3 = a + 2 + 1#32 by bv_omega, fill_store,
    show a + 2 = a + 1 + 1#32 by bv_omega, fill_store, show a + 1 = a + 1#32 from rfl,
    fill_store]

/-- Two areas filled one after the other are one. -/
theorem fill_fill (s : State) (a : Word) (n m : Nat) (b : BitVec 8) (h : n + m ≤ 2 ^ 32) :
    (s.fill a n b).fill (a + BitVec.ofNat 32 n) m b = s.fill a (n + m) b := by
  obtain ⟨pc, reg, mem⟩ := s
  simp only [fill, State.mk.injEq, true_and]
  funext x
  have hx := (x - a).isLt
  by_cases h2 : (x - a).toNat < n
  · have e : (x - (a + BitVec.ofNat 32 n)).toNat = (x - a).toNat + 2 ^ 32 - n := by bv_omega
    have e1 : ¬(x - (a + BitVec.ofNat 32 n)).toNat < m := by omega
    have e3 : (x - a).toNat < n + m := by omega
    simp only [e1, h2, e3, reduceIte]
  · have e : (x - a).toNat = (x - (a + BitVec.ofNat 32 n)).toNat + n := by bv_omega
    have e1 : ((x - (a + BitVec.ofNat 32 n)).toNat < m) = ((x - a).toNat < n + m) :=
      propext (by omega)
    simp only [e1, h2, reduceIte]

/-! Memory copied: what a loop of loads and stores leaves. -/

@[simp] theorem copy_get (s : State) (a b : Word) (n : Nat) (q : Reg) :
    (s.copy a b n).get q = s.get q := by
  cases s; rfl
@[simp] theorem copy_pc (s : State) (a b : Word) (n : Nat) : (s.copy a b n).pc = s.pc := rfl
theorem copy_mem (s : State) (a b x : Word) (n : Nat) :
    (s.copy a b n).mem x = if (x - a).toNat < n then s.mem (b + (x - a)) else s.mem x := rfl
theorem copy_jump (s : State) (p a b : Word) (n : Nat) :
    (s.jump p).copy a b n = (s.copy a b n).jump p := rfl
theorem copy_set (s : State) (r : Reg) (v a b : Word) (n : Nat) :
    (s.set r v).copy a b n = (s.copy a b n).set r v := by
  unfold set; split <;> rfl

theorem copy_zero (s : State) (a b : Word) : s.copy a b 0 = s := by
  cases s; simp [copy]

/-- A word outside a copy is as it was. -/
theorem copy_word_ne (s : State) {a x : Word} (b : Word) (n : Nat)
    (h : n ≤ (x - a).toNat ∧ (x - a).toNat + 4 ≤ 2 ^ 32) : (s.copy a b n).word x = s.word x := by
  have h0 : ¬(x - a).toNat < n := by omega
  have h1 : ¬(x + 1 - a).toNat < n := by bv_omega
  have h2 : ¬(x + 2 - a).toNat < n := by bv_omega
  have h3 : ¬(x + 3 - a).toNat < n := by bv_omega
  simp only [word, copy_mem, h0, h1, h2, h3, reduceIte]

/-- A word inside a copy is the word at the same place of what was
copied. -/
theorem copy_word (s : State) {a x : Word} (b : Word) (n : Nat) (h : (x - a).toNat + 4 ≤ n) :
    (s.copy a b n).word x = s.word (b + (x - a)) := by
  have h0 : (x - a).toNat < n := by omega
  have h1 : (x + 1 - a).toNat < n := by bv_omega
  have h2 : (x + 2 - a).toNat < n := by bv_omega
  have h3 : (x + 3 - a).toNat < n := by bv_omega
  simp only [word, copy_mem, h0, h1, h2, h3, reduceIte]
  rw [show b + (x + 1 - a) = b + (x - a) + 1 by bv_omega,
    show b + (x + 2 - a) = b + (x - a) + 2 by bv_omega,
    show b + (x + 3 - a) = b + (x - a) + 3 by bv_omega]

/-- A byte copied, and the bytes after it. The place is none of those
that are copied after it. -/
theorem copy_store (s : State) (a b : Word) (n : Nat) (h : n + 1 ≤ (a - b).toNat) :
    (s.store a (s.mem b)).copy (a + 1#32) (b + 1#32) n = s.copy a b (n + 1) := by
  obtain ⟨pc, reg, mem⟩ := s
  simp only [copy, store, State.mk.injEq, true_and]
  funext x
  have hab := (a - b).isLt
  by_cases hx : x = a
  · subst hx
    have c1 : ¬(x - (x + 1#32)).toNat < n := by bv_omega
    have c2 : (x - x).toNat < n + 1 := by bv_omega
    have c3 : b + (x - x) = b := by bv_omega
    simp only [c1, c2, c3, reduceIte]
  · have e : (x - a).toNat = (x - (a + 1#32)).toNat + 1 := by bv_omega
    by_cases hin : (x - (a + 1#32)).toNat < n
    · have c2 : (x - a).toNat < n + 1 := by omega
      have hs : b + 1#32 + (x - (a + 1#32)) = b + (x - a) := by bv_omega
      have hne : ¬b + (x - a) = a := by bv_omega
      simp only [hin, c2, hs, hne, reduceIte]
    · have c2 : ¬(x - a).toNat < n + 1 := by omega
      simp only [hin, c2, hx, reduceIte]

/-- A word copied, and the bytes after it. -/
theorem copy_put (s : State) (a b : Word) (n : Nat) (h : n + 4 ≤ (a - b).toNat) :
    (s.put a (s.word b)).copy (a + 4#32) (b + 4#32) n = s.copy a b (n + 4) := by
  have e0 : (s.word b).extractLsb 7 0 = s.mem b := by simp only [word]; ext i hi; simp; grind
  have e1 : (s.word b).extractLsb 15 8 = s.mem (b + 1) := by simp only [word]; ext i hi; simp; grind
  have e2 : (s.word b).extractLsb 23 16 = s.mem (b + 2) := by simp only [word]; ext i hi; simp; grind
  have e3 : (s.word b).extractLsb 31 24 = s.mem (b + 3) := by simp only [word]; ext i hi; simp; grind
  unfold put
  rw [e0, e1, e2, e3]
  have s1 : (s.store a (s.mem b)).mem (b + 1) = s.mem (b + 1) := store_mem_ne _ _ (by bv_omega)
  have s2 : ((s.store a (s.mem b)).store (a + 1) (s.mem (b + 1))).mem (b + 2) = s.mem (b + 2) := by
    rw [store_mem_ne _ _ (by bv_omega), store_mem_ne _ _ (by bv_omega)]
  have s3 : (((s.store a (s.mem b)).store (a + 1) (s.mem (b + 1))).store (a + 2)
      (s.mem (b + 2))).mem (b + 3) = s.mem (b + 3) := by
    rw [store_mem_ne _ _ (by bv_omega), store_mem_ne _ _ (by bv_omega),
      store_mem_ne _ _ (by bv_omega)]
  rw [← s3, show a + 4#32 = a + 3 + 1#32 by bv_omega, show b + 4#32 = b + 3 + 1#32 by bv_omega,
    copy_store _ _ _ _ (by bv_omega), ← s2,
    show a + 3 = a + 2 + 1#32 by bv_omega, show b + 3 = b + 2 + 1#32 by bv_omega,
    copy_store _ _ _ _ (by bv_omega), ← s1,
    show a + 2 = a + 1 + 1#32 by bv_omega, show b + 2 = b + 1 + 1#32 by bv_omega,
    copy_store _ _ _ _ (by bv_omega),
    show a + 1 = a + 1#32 from rfl, show b + 1 = b + 1#32 from rfl,
    copy_store _ _ _ _ (by bv_omega)]

/-- Two areas copied one after the other are one. Nothing that the second
copies was written by the first. -/
theorem copy_copy (s : State) (a b : Word) (n m : Nat) (h : n + m ≤ (a - b).toNat) :
    (s.copy a b n).copy (a + BitVec.ofNat 32 n) (b + BitVec.ofNat 32 n) m = s.copy a b (n + m) := by
  obtain ⟨pc, reg, mem⟩ := s
  simp only [copy, State.mk.injEq, true_and]
  funext x
  have hx := (x - a).isLt
  have hnm : n + m ≤ 2 ^ 32 := by have := (a - b).isLt; omega
  by_cases h2 : (x - a).toNat < n
  · have e : (x - (a + BitVec.ofNat 32 n)).toNat = (x - a).toNat + 2 ^ 32 - n := by
      clear h; bv_omega
    have e1 : ¬(x - (a + BitVec.ofNat 32 n)).toNat < m := by omega
    have e3 : (x - a).toNat < n + m := by omega
    simp only [e1, h2, e3, reduceIte]
  · have e : (x - a).toNat = (x - (a + BitVec.ofNat 32 n)).toNat + n := by clear h; bv_omega
    have e1 : ((x - (a + BitVec.ofNat 32 n)).toNat < m) = ((x - a).toNat < n + m) :=
      propext (by omega)
    simp only [e1, h2, reduceIte]
    split
    · rename_i hin
      have hout : ¬(b + (x - a) - a).toNat < n := by
        rw [show b + (x - a) - a = x - a - (a - b) by clear h e e1 hin; bv_omega, BitVec.toNat_sub]
        have := (a - b).isLt
        clear e e1
        omega
      have hs : b + BitVec.ofNat 32 n + (x - (a + BitVec.ofNat 32 n)) = b + (x - a) := by
        clear h e e1 hin hout; bv_omega
      simp only [hs, hout, reduceIte]
    · rfl

/-! Memory rewritten place by place: what a loop leaves that stores
something computed. -/

@[simp] theorem patch_get (s : State) (a : Word) (n : Nat) (f : Word → BitVec 8) (q : Reg) :
    (s.patch a n f).get q = s.get q := by
  cases s; rfl
@[simp] theorem patch_pc (s : State) (a : Word) (n : Nat) (f : Word → BitVec 8) :
    (s.patch a n f).pc = s.pc := rfl
theorem patch_mem (s : State) (a x : Word) (n : Nat) (f : Word → BitVec 8) :
    (s.patch a n f).mem x = if (x - a).toNat < n then f x else s.mem x := rfl
theorem patch_jump (s : State) (p a : Word) (n : Nat) (f : Word → BitVec 8) :
    (s.jump p).patch a n f = (s.patch a n f).jump p := rfl
theorem patch_set (s : State) (r : Reg) (v a : Word) (n : Nat) (f : Word → BitVec 8) :
    (s.set r v).patch a n f = (s.patch a n f).set r v := by
  unfold set; split <;> rfl

theorem patch_zero (s : State) (a : Word) (f : Word → BitVec 8) : s.patch a 0 f = s := by
  cases s; simp [patch]

/-- A word outside a rewritten area is as it was. -/
theorem patch_word_ne (s : State) {a x : Word} (n : Nat) (f : Word → BitVec 8)
    (h : n ≤ (x - a).toNat ∧ (x - a).toNat + 4 ≤ 2 ^ 32) : (s.patch a n f).word x = s.word x := by
  have h0 : ¬(x - a).toNat < n := by omega
  have h1 : ¬(x + 1 - a).toNat < n := by bv_omega
  have h2 : ¬(x + 2 - a).toNat < n := by bv_omega
  have h3 : ¬(x + 3 - a).toNat < n := by bv_omega
  simp only [word, patch_mem, h0, h1, h2, h3, reduceIte]

/-- A byte stored, and the places after it rewritten. -/
theorem patch_store (s : State) (a : Word) (n : Nat) (f : Word → BitVec 8) (h : n < 2 ^ 32) :
    (s.store a (f a)).patch (a + 1#32) n f = s.patch a (n + 1) f := by
  obtain ⟨pc, reg, mem⟩ := s
  simp only [patch, store, State.mk.injEq, true_and]
  funext x
  by_cases hx : x = a
  · subst hx
    have c1 : ¬(x - (x + 1#32)).toNat < n := by bv_omega
    have c2 : (x - x).toNat < n + 1 := by bv_omega
    simp only [c1, c2, reduceIte]
  · have e : (x - a).toNat = (x - (a + 1#32)).toNat + 1 := by bv_omega
    have c : ((x - a).toNat < n + 1) = ((x - (a + 1#32)).toNat < n) := propext (by omega)
    simp only [c, hx, reduceIte]

/-- A word stored, and the places after it rewritten. -/
theorem patch_put (s : State) (a : Word) (n : Nat) (f : Word → BitVec 8) (h : n + 4 ≤ 2 ^ 32) :
    (s.put a (f (a + 3) ++ f (a + 2) ++ f (a + 1) ++ f a)).patch (a + 4#32) n f =
      s.patch a (n + 4) f := by
  have e0 : (f (a + 3) ++ f (a + 2) ++ f (a + 1) ++ f a).extractLsb 7 0 = f a := by
    ext i hi; simp; grind
  have e1 : (f (a + 3) ++ f (a + 2) ++ f (a + 1) ++ f a).extractLsb 15 8 = f (a + 1) := by
    ext i hi; simp; grind
  have e2 : (f (a + 3) ++ f (a + 2) ++ f (a + 1) ++ f a).extractLsb 23 16 = f (a + 2) := by
    ext i hi; simp; grind
  have e3 : (f (a + 3) ++ f (a + 2) ++ f (a + 1) ++ f a).extractLsb 31 24 = f (a + 3) := by
    ext i hi; simp; grind
  unfold put
  rw [e0, e1, e2, e3, show a + 4#32 = a + 3 + 1#32 by bv_omega, patch_store _ _ _ _ (by omega),
    show a + 3 = a + 2 + 1#32 by bv_omega, patch_store _ _ _ _ (by omega),
    show a + 2 = a + 1 + 1#32 by bv_omega, patch_store _ _ _ _ (by omega),
    show a + 1 = a + 1#32 from rfl, patch_store _ _ _ _ (by omega)]

theorem put_reg (s : State) (a v : Word) : (s.put a v).reg = s.reg := rfl
theorem store_reg (s : State) (a : Word) (b : BitVec 8) : (s.store a b).reg = s.reg := rfl
theorem patch_reg (s : State) (a : Word) (n : Nat) (f : Word → BitVec 8) :
    (s.patch a n f).reg = s.reg := rfl
theorem copy_reg (s : State) (a b : Word) (n : Nat) : (s.copy a b n).reg = s.reg := rfl

/-- As `frame`, for code that stores: a state that has the registers of `t`
but for those of `rs`, and its memory but for the bytes of `areas` (where
each begins, and how many bytes it has), is `t` with those bytes rewritten
and those registers written. -/
theorem frame_in (rs : List Reg) (areas : List (Word × Nat)) {s t : State} (hzero : 0#5 ∉ rs)
    (hreg : ∀ q, q ∉ rs → s.reg q = t.reg q)
    (hmem : ∀ x, (∀ p ∈ areas, p.2 ≤ (x - p.1).toNat) → s.mem x = t.mem x) :
    s = (rs.foldl (fun u r => u.set r (s.get r))
      (areas.foldl (fun u p => u.patch p.1 p.2 s.mem) t)).jump s.pc := by
  have fold : ∀ (areas : List (Word × Nat)) (u : State),
      (areas.foldl (fun u p => u.patch p.1 p.2 s.mem) u).reg = u.reg ∧
      ∀ x, (areas.foldl (fun u p => u.patch p.1 p.2 s.mem) u).mem x =
        if ∀ p ∈ areas, p.2 ≤ (x - p.1).toNat then u.mem x else s.mem x := by
    intro areas
    induction areas with
    | nil => intro u; simp
    | cons p ps ih =>
      intro u
      obtain ⟨hr, hm⟩ := ih (u.patch p.1 p.2 s.mem)
      refine ⟨by rw [List.foldl_cons, hr, patch_reg], fun x => ?_⟩
      rw [List.foldl_cons, hm, patch_mem]
      by_cases h2 : (x - p.1).toNat < p.2
      · have out : ¬∀ q ∈ p :: ps, q.2 ≤ (x - q.1).toNat := fun h => by
          have := h p List.mem_cons_self
          omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_right_of_eq_false _ _ (eq_false out)]
        split <;> rfl
      · have same : (∀ q ∈ p :: ps, q.2 ≤ (x - q.1).toNat) ↔ ∀ q ∈ ps, q.2 ≤ (x - q.1).toNat := by
          rw [List.forall_mem_cons]
          exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
        simp only [same]
  obtain ⟨hr, hm⟩ := fold areas t
  refine frame rs hzero (fun q hq => by rw [hr]; exact hreg q hq) ?_
  funext x
  rw [hm]
  split
  · exact hmem x ‹_›
  · rfl

/-- A constant added to a register is written with the register first, as
an address at a constant distance. -/
theorem const_add_get (s : State) (n : Nat) (r : Reg) :
    BitVec.ofNat 32 n + s.get r = s.get r + BitVec.ofNat 32 n := BitVec.add_comm _ _

/-- A store of what is there changes nothing. -/
theorem put_word_self (s : State) (a : Word) : s.put a (s.word a) = s := by
  obtain ⟨pc, reg, mem⟩ := s
  simp only [put, store, word, State.mk.injEq, true_and]
  funext x
  have e0 : (mem (a + 3) ++ mem (a + 2) ++ mem (a + 1) ++ mem a).extractLsb 7 0 = mem a := by
    ext i hi; simp; grind
  have e1 : (mem (a + 3) ++ mem (a + 2) ++ mem (a + 1) ++ mem a).extractLsb 15 8 = mem (a + 1) := by
    ext i hi; simp; grind
  have e2 : (mem (a + 3) ++ mem (a + 2) ++ mem (a + 1) ++ mem a).extractLsb 23 16 = mem (a + 2) := by
    ext i hi; simp; grind
  have e3 : (mem (a + 3) ++ mem (a + 2) ++ mem (a + 1) ++ mem a).extractLsb 31 24 = mem (a + 3) := by
    ext i hi; simp; grind
  rw [e0, e1, e2, e3]
  repeat' split
  all_goals simp_all

theorem put_word_ne (s : State) {a x : Word} (v : Word)
    (h : 4 ≤ (x - a).toNat ∧ 4 ≤ (a - x).toNat) : (s.put a v).word x = s.word x := by
  simp only [word]
  rw [put_mem_ne _ _ (by bv_omega), put_mem_ne _ _ (by bv_omega), put_mem_ne _ _ (by bv_omega),
    put_mem_ne _ _ (by bv_omega)]

theorem store_word_ne (s : State) {a x : Word} (b : BitVec 8) (h : 4 ≤ (a - x).toNat) :
    (s.store a b).word x = s.word x := by
  simp only [word]
  rw [store_mem_ne _ _ (by bv_omega), store_mem_ne _ _ (by bv_omega),
    store_mem_ne _ _ (by bv_omega), store_mem_ne _ _ (by bv_omega)]

/-! The same for two places at known distances from one address, where the
question is one about two constants. -/

theorem store_mem_off (s : State) (p : Word) {c d : Word} (b : BitVec 8) (h : c ≠ d) :
    (s.store (p + d) b).mem (p + c) = s.mem (p + c) :=
  store_mem_ne _ _ (by bv_omega)

theorem put_mem_off (s : State) (p : Word) {c d : Word} (v : Word) (h : 4 ≤ (c - d).toNat) :
    (s.put (p + d) v).mem (p + c) = s.mem (p + c) :=
  put_mem_ne _ _ (by bv_omega)

theorem put_word_off (s : State) (p : Word) {c d : Word} (v : Word)
    (h : 4 ≤ (c - d).toNat ∧ 4 ≤ (d - c).toNat) : (s.put (p + d) v).word (p + c) = s.word (p + c) :=
  put_word_ne _ _ (by bv_omega)

theorem store_word_off (s : State) (p : Word) {c d : Word} (b : BitVec 8) (h : 4 ≤ (d - c).toNat) :
    (s.store (p + d) b).word (p + c) = s.word (p + c) :=
  store_word_ne _ _ (by bv_omega)

/-- Four bytes in a row are a word. -/
theorem word_eq (s : State) (a : Word) {a0 a1 a2 a3 : Word} (h0 : a0 = a) (h1 : a1 = a + 1)
    (h2 : a2 = a + 2) (h3 : a3 = a + 3) : s.mem a3 ++ s.mem a2 ++ s.mem a1 ++ s.mem a0 = s.word a := by
  subst_vars
  rfl

/-- Four bytes that code has read one after the other, counting up from
`a`, are the word at `a`. -/
theorem word_at (s : State) (a : Word) :
    s.mem (3#32 + a) ++ s.mem (2#32 + a) ++ s.mem (1#32 + a) ++ s.mem a = s.word a :=
  word_eq s a rfl (BitVec.add_comm _ _) (BitVec.add_comm _ _) (BitVec.add_comm _ _)

/-- A word read where four bytes were stored one after the other. -/
theorem stores_word (s : State) (p d0 d1 d2 d3 : Word) (b0 b1 b2 b3 : BitVec 8)
    (h1 : d1 = d0 + 1#32) (h2 : d2 = d0 + 2#32) (h3 : d3 = d0 + 3#32) :
    ((((s.store (p + d0) b0).store (p + d1) b1).store (p + d2) b2).store (p + d3) b3).word
      (p + d0) = b3 ++ b2 ++ b1 ++ b0 := by
  subst h1 h2 h3
  simp only [word]
  rw [show p + d0 + 3 = p + (d0 + 3#32) by bv_omega, store_mem_same,
    show p + d0 + 2 = p + (d0 + 2#32) by bv_omega, store_mem_ne _ _ (by bv_omega), store_mem_same,
    show p + d0 + 1 = p + (d0 + 1#32) by bv_omega, store_mem_ne _ _ (by bv_omega),
    store_mem_ne _ _ (by bv_omega), store_mem_same, store_mem_ne _ _ (by bv_omega),
    store_mem_ne _ _ (by bv_omega), store_mem_ne _ _ (by bv_omega), store_mem_same]

/-- All bits of a word turned over, as code does it. -/
theorem flipped (x : Word) : x ^^^ 4294967295#32 = ~~~x := BitVec.xor_allOnes

/-- A byte that was loaded and is stored again. -/
theorem low_byte (b : BitVec 8) : (b.zeroExtend 32).extractLsb 7 0 = b := by
  ext i hi
  simp
  exact BitVec.getLsbD_eq_getElem (by omega)

end State

/-- The `n` bytes from `base` on are none of the 32 from `p` on: of the
frame that a function has on the stack. -/
structure Clear (p base : Word) (n : Nat) : Prop where
  out : ∀ i, i < n → 32 ≤ (base + BitVec.ofNat 32 i - p).toNat

/-- The `n` bytes from `a` on are none of the `m` bytes from `b` on: they
begin after them and end before the addresses come round to them again. -/
structure Apart (a : Word) (n : Nat) (b : Word) (m : Nat) : Prop where
  after : m ≤ (a - b).toNat
  before : (a - b).toNat + n ≤ 2 ^ 32

/-- A part of the first of two areas that lie apart lies apart from the
second; an empty part at its very end would not. -/
theorem Apart.part {a b y : Word} {n m k : Nat} (h : Apart a n b m)
    (hy : (y - a).toNat + k ≤ n) (hk : 0 < k) : Apart y k b m :=
  ⟨by have := h.after; have := h.before; bv_omega, by have := h.after; have := h.before; bv_omega⟩

/-- The first of two areas that lie apart lies apart from a part of the
second. -/
theorem Apart.of_part {a b z : Word} {n m k : Nat} (h : Apart a n b m)
    (hz : (z - b).toNat + k ≤ m) : Apart a n z k :=
  ⟨by have := h.after; have := h.before; bv_omega, by have := h.after; have := h.before; bv_omega⟩

/-- As `of_part`, for a part that is given by where it begins in the
area. The condition is then about that offset alone, which linear
arithmetic finds easier than an address taken away from an address. -/
theorem Apart.of_off {a b d : Word} {n m k : Nat} (h : Apart a n b m)
    (hd : d.toNat + k ≤ m) : Apart a n (b + d) k :=
  h.of_part (by bv_omega)

/-- As `of_off`, where the area itself is given by a distance from an
address: with both distances constants, what is left to show is a
comparison of numbers. -/
theorem Apart.of_offs {a b c d : Word} {n m k : Nat} (h : Apart a n (b + c) m)
    (hd : (d - c).toNat + k ≤ m) : Apart a n (b + d) k :=
  h.of_part (by rw [show b + d - (b + c) = d - c by bv_omega]; exact hd)

/-- What is left of an area of so many steps, after one step into it. The
length stays a product, as in `Steps`. -/
theorem Apart.rest {a b : Word} {n c k : Nat} (h : Apart a n b (c * (k + 1 + 1))) :
    Apart a n (b + BitVec.ofNat 32 c) (c * (k + 1)) := by
  have h1 := h.after
  have h2 := h.before
  rw [Nat.mul_succ] at h1
  refine ⟨?_, ?_⟩ <;> generalize c * (k + 1) = m at * <;> bv_omega

/-- Smaller areas at the same places lie apart too. -/
theorem Apart.less {a b : Word} {n m k l : Nat} (h : Apart a n b m) (hk : k ≤ n) (hl : l ≤ m) :
    Apart a k b l :=
  ⟨by have := h.after; omega, by have := h.before; omega⟩

/-- Two areas that lie apart, both moved by the same distance. -/
theorem Apart.shift {a b : Word} {n m : Nat} (h : Apart a n b m) (d : Word) :
    Apart (a + d) n (b + d) m := by
  have e : a + d - (b + d) = a - b := by bv_omega
  exact ⟨by rw [e]; exact h.after, by rw [e]; exact h.before⟩

/-- To lie apart is mutual, if the other area is not empty. -/
theorem Apart.symm {a b : Word} {n m : Nat} (h : Apart a n b m) (hm : 0 < m) : Apart b m a n :=
  ⟨by have := h.after; have := h.before; bv_omega, by have := h.after; have := h.before; bv_omega⟩

/-- A word that lies apart from the two areas in which bytes have changed
is as it was. -/
theorem State.word_kept {u t : State} {a o y : Word} {n m : Nat}
    (hmem : ∀ x, n ≤ (x - a).toNat → m ≤ (x - o).toNat → u.mem x = t.mem x)
    (h1 : Apart y 4 a n) (h2 : Apart y 4 o m) : u.word y = t.word y := by
  have := h1.after
  have := h1.before
  have := h2.after
  have := h2.before
  simp only [State.word]
  rw [hmem (y + 3) (by bv_omega) (by bv_omega), hmem (y + 2) (by bv_omega) (by bv_omega),
    hmem (y + 1) (by bv_omega) (by bv_omega), hmem y (by bv_omega) (by bv_omega)]

/-- A word in one of two areas that lie apart, read past a word that was
stored in the other. -/
theorem Apart.word_left {a b : Word} {n m : Nat} (h : Apart a n b m) (s : State) {x y : Word}
    (v : Word) (hx : (x - a).toNat + 4 ≤ n) (hy : (y - b).toNat + 4 ≤ m) :
    (s.put y v).word x = s.word x :=
  State.put_word_ne _ _ (by have := h.after; have := h.before; bv_omega)

theorem Apart.word_right {a b : Word} {n m : Nat} (h : Apart a n b m) (s : State) {x y : Word}
    (v : Word) (hx : (x - a).toNat + 4 ≤ n) (hy : (y - b).toNat + 4 ≤ m) :
    (s.put x v).word y = s.word y :=
  State.put_word_ne _ _ (by have := h.after; have := h.before; bv_omega)

/-- Part of what is clear of the frame is clear of it. -/
theorem Clear.part {p base : Word} {n : Nat} (h : Clear p base n) (off : Word) (m : Nat)
    (hle : off.toNat + m ≤ n) : Clear p (base + off) m :=
  ⟨fun i hi => by
    have := h.out (off.toNat + i) (by omega)
    have e : base + BitVec.ofNat 32 (off.toNat + i) = base + off + BitVec.ofNat 32 i := by
      bv_omega
    rw [e] at this
    exact this⟩

theorem State.store_mem_clear (s : State) {p d x : Word} (b : BitVec 8)
    (hx : 32 ≤ (x - p).toNat) (hd : d.toNat < 32) : (s.store (p + d) b).mem x = s.mem x :=
  store_mem_ne _ _ (by bv_omega)

theorem State.put_mem_clear (s : State) {p d x : Word} (v : Word)
    (hx : 32 ≤ (x - p).toNat) (hd : d.toNat + 4 ≤ 32) : (s.put (p + d) v).mem x = s.mem x :=
  put_mem_ne _ _ (by bv_omega)

/-- Code that lies apart from an area that was copied to is still loaded. -/
theorem Loaded.copy {s : State} {base a b : Word} {bytes : Array (BitVec 8)} {n : Nat}
    (h : Loaded s.mem base bytes) (ha : Apart base bytes.size a n) :
    Loaded (s.copy a b n).mem base bytes := fun i hi => by
  have hout : ¬(base + BitVec.ofNat 32 i - a).toNat < n := by
    have := ha.after; have := ha.before; bv_omega
  simp only [State.copy_mem, hout, reduceIte]
  exact h i hi

/-- Code that lies apart from an area that was rewritten is still loaded. -/
theorem Loaded.patch {s : State} {base a : Word} {bytes : Array (BitVec 8)} {n : Nat}
    {f : Word → BitVec 8} (h : Loaded s.mem base bytes) (ha : Apart base bytes.size a n) :
    Loaded (s.patch a n f).mem base bytes := fun i hi => by
  have hout : ¬(base + BitVec.ofNat 32 i - a).toNat < n := by
    have := ha.after; have := ha.before; bv_omega
  simp only [State.patch_mem, hout, reduceIte]
  exact h i hi

/-- Code that lies apart from an area that was filled is still loaded. -/
theorem Loaded.fill {s : State} {base a : Word} {bytes : Array (BitVec 8)} {n : Nat}
    {b : BitVec 8} (h : Loaded s.mem base bytes) (ha : Apart base bytes.size a n) :
    Loaded (s.fill a n b).mem base bytes := fun i hi => by
  have hout : ¬(base + BitVec.ofNat 32 i - a).toNat < n := by
    have := ha.after
    have := ha.before
    bv_omega
  simp only [State.fill_mem, hout, reduceIte]
  exact h i hi

/-- Code that lies apart from the bytes that have changed is still
loaded. -/
theorem Loaded.apart {m m' : Word → BitVec 8} {base a : Word} {bytes : Array (BitVec 8)} {n : Nat}
    (h : Loaded m base bytes) (hm : ∀ x, n ≤ (x - a).toNat → m' x = m x)
    (ha : Apart base bytes.size a n) : Loaded m' base bytes := fun i hi => by
  rw [hm _ (by have := ha.after; have := ha.before; bv_omega)]
  exact h i hi

theorem Loaded.store {s : State} {base : Word} {bytes : Array (BitVec 8)} {a : Word} {b : BitVec 8}
    (h : Loaded s.mem base bytes) (hout : ∀ i, i < bytes.size → base + BitVec.ofNat 32 i ≠ a) :
    Loaded (s.store a b).mem base bytes := by
  intro i hi
  rw [State.store_mem_ne _ _ (hout i hi), h i hi]

theorem Loaded.put {s : State} {base : Word} {bytes : Array (BitVec 8)} {a v : Word}
    (h : Loaded s.mem base bytes)
    (hout : ∀ i, i < bytes.size → 4 ≤ (base + BitVec.ofNat 32 i - a).toNat) :
    Loaded (s.put a v).mem base bytes := by
  intro i hi
  rw [State.put_mem_ne _ _ (hout i hi), h i hi]

/-- Code that lies apart from a word that was written is still loaded. -/
theorem Loaded.put_apart {s : State} {base : Word} {bytes : Array (BitVec 8)} {a v : Word}
    (h : Loaded s.mem base bytes) (ha : Apart base bytes.size a 4) :
    Loaded (s.put a v).mem base bytes :=
  h.put fun i hi => by have := ha.after; have := ha.before; bv_omega

/-- Code that lies apart from a byte that was written is still loaded. -/
theorem Loaded.store_apart {s : State} {base : Word} {bytes : Array (BitVec 8)} {a : Word}
    {b : BitVec 8} (h : Loaded s.mem base bytes) (ha : Apart base bytes.size a 1) :
    Loaded (s.store a b).mem base bytes :=
  h.store fun i hi => by have := ha.after; have := ha.before; bv_omega

theorem Loaded.store_off {s : State} {base : Word} {bytes : Array (BitVec 8)} {p d : Word}
    {b : BitVec 8} (h : Loaded s.mem base bytes) (hclear : Clear p base bytes.size)
    (hd : d.toNat < 32) : Loaded (s.store (p + d) b).mem base bytes :=
  h.store fun i hi => by have := hclear.out i hi; bv_omega

theorem Loaded.put_off {s : State} {base : Word} {bytes : Array (BitVec 8)} {p d v : Word}
    (h : Loaded s.mem base bytes) (hclear : Clear p base bytes.size) (hd : d.toNat + 4 ≤ 32) :
    Loaded (s.put (p + d) v).mem base bytes :=
  h.put fun i hi => by have := hclear.out i hi; bv_omega

theorem run_succ (n : Nat) (s : State) : run (n + 1) s = (step s).bind (run n) := rfl

theorem run_add (m n : Nat) (s : State) : run (m + n) s = (run m s).bind (run n) := by
  induction m generalizing s with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.add_right_comm, run_succ, run_succ]
    cases step s <;> simp [ih]

@[simp] theorem run_zero (s : State) : run 0 s = some s := rfl

/-- A branch whose condition holds, and one whose condition does not. -/
theorem taken {α : Type} {c : Prop} [Decidable c] (a b : α) (h : c) : (if c then a else b) = a := by
  simp [h]

theorem passed {α : Type} {c : Prop} [Decidable c] (a b : α) (h : ¬c) : (if c then a else b) = b := by
  simp [h]

/-- One step, as a rewriting rule. -/
theorem run_step {n : Nat} {s t : State} (h : step s = some t) : run (n + 1) s = run n t := by
  rw [run_succ, h]; rfl

/-- From `s` the machine comes to a state of which `P` holds. Statements
about code with loops are made with this: how many steps it takes is not
part of them, and they are joined without counting. -/
def Leads (s : State) (P : State → Prop) : Prop := ∃ n u, run n s = some u ∧ P u

theorem Leads.here {s : State} {P : State → Prop} (h : P s) : Leads s P := ⟨0, s, rfl, h⟩

/-- What a `Leads` says, written out. -/
theorem Leads.run {s : State} {P : State → Prop} (l : Leads s P) : ∃ n u, run n s = some u ∧ P u := l

theorem Leads.step {s t : State} {P : State → Prop} (h : step s = some t) (l : Leads t P) :
    Leads s P := by
  obtain ⟨n, u, hrun, hu⟩ := l
  exact ⟨n + 1, u, by rw [run_step h, hrun], hu⟩

theorem Leads.then {s : State} {P Q : State → Prop} (l : Leads s Q) (h : ∀ u, Q u → Leads u P) :
    Leads s P := by
  obtain ⟨m, t, hm, ht⟩ := l
  obtain ⟨n, u, hn, hu⟩ := h t ht
  exact ⟨m + n, u, by rw [run_add, hm, Option.bind_some, hn], hu⟩

open Lean Meta Simp in
/-- Writes to registers, in ascending order of the registers. As a lemma
(`State.set_swap`) this is a rule that only reorders, and the simplifier
applies such a rule only where it finds the result the smaller term; that
depends on the values written, so it left some states unordered. -/
simproc_decl orderSets (State.set (State.set _ _ _) _ _) := fun e => do
  let_expr State.set inner r w := e | return .continue
  let_expr State.set s q v := inner | return .continue
  let (some ⟨5, first⟩, some ⟨5, second⟩) := (← getBitVecValue? r, ← getBitVecValue? q)
    | return .continue
  unless first < second do return .continue
  let less ← mkDecideProof (← mkAppM ``LT.lt #[r, q])
  return .visit {
    expr := mkApp3 (mkConst ``State.set) (mkApp3 (mkConst ``State.set) s r w) q v
    proof? := mkApp6 (mkConst ``State.set_swap) s r q v w less }

open Lean Elab Tactic Meta in
/-- Gives a name to the value that the last instruction wrote, unless it is
a constant or has a name already. The state then stays a list of names,
however large the expressions grow, and no tactic has to walk through an
expression again at every instruction. `subst_vars` puts the expressions
back.

A value at a constant distance from another keeps its expression: an
address on the stack stays the stack pointer and a constant, and whether
two of them are the same place is a question about two constants. -/
elab "name_computed" : tactic => withMainContext do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  let written := type.find? fun e =>
    e.isAppOfArity ``State.set 3 && !e.appArg!.isFVar && e.appArg!.hasFVar &&
      !(e.appArg!.isAppOfArity ``HAdd.hAdd 6 && !e.appArg!.appArg!.hasFVar) &&
      !e.appArg!.isAppOfArity ``State.get 2
  if let some e := written then
    let (_, goal) ← goal.generalize
      #[{ expr := e.appArg!, xName? := ← mkFreshUserName `v, hName? := ← mkFreshUserName `hv }]
    replaceMainGoal [goal]

open Lean Elab Tactic Meta in
/-- `decide`, for a statement without variables only: with variables it
can compute for a long time before it gives up. -/
elab "decide_closed" : tactic => withMainContext do
  let type ← instantiateMVars (← (← getMainGoal).getType)
  if type.hasFVar || type.hasMVar then throwError "not closed"
  evalTactic (← `(tactic| decide))

open Lean Elab Tactic in
/-- What the facts at hand about areas that lie apart say, as arithmetic. -/
elab "apart" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).isAppOfArity ``Apart 4 then
      let h ← Term.exprToSyntax d.toExpr
      evalTactic (← `(tactic| (have := Apart.after $h; have := Apart.before $h)))

open Lean Elab Tactic in
/-- For a goal that an area lies apart from another: what is known of the
areas that the first lies apart from, and no more. With many areas at
hand, the facts of all of them at once are more than linear arithmetic
comes back from; so is one fact about two areas that the goal does not
need. -/
elab "apart_base" : tactic => withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  unless goal.isAppOfArity ``Apart 4 do throwError "the goal is not that two areas lie apart"
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Apart 4 && t.getArg! 0 == goal.getArg! 0 then
      let h ← Term.exprToSyntax d.toExpr
      -- A part of an area at hand, at constant distances: no arithmetic over the context.
      -- An address that is a constant itself is not tried as a distance from an address:
      -- to see a number as such a sum does not end.
      let constant := (← Meta.getBitVecValue? (t.getArg! 2)).isSome || (← Meta.getBitVecValue? (goal.getArg! 2)).isSome
      try
        if constant then evalTactic (← `(tactic| exact Apart.of_part $h (by decide_closed)))
        else evalTactic (← `(tactic| first
          | exact Apart.of_offs $h (by decide_closed)
          | exact Apart.of_off $h (by decide_closed)
          | exact Apart.less $h (Nat.le_refl _) (by decide_closed)))
        return
      catch _ => pure ()
      evalTactic (← `(tactic| (have := Apart.after $h; have := Apart.before $h)))
  evalTactic (← `(tactic| refine ⟨?_, ?_⟩ <;> bv_omega))

/-- The code is still where it was loaded, after stores into the frame or
into an area that the code lies apart from. -/
macro "loaded" : tactic =>
  `(tactic| repeat (first
      | with_reducible assumption
      | with_reducible refine Loaded.put_off ?_ (by assumption) (by decide_closed)
      | with_reducible refine Loaded.store_off ?_ (by assumption) (by decide_closed)
      | (with_reducible refine Loaded.put ?_ ?_; rotate_left;
         focus (intro i hi; have := Clear.out ‹Clear _ _ _› i hi; bv_omega))
      | (with_reducible refine Loaded.store ?_ ?_; rotate_left;
         focus (intro i hi; have := Clear.out ‹Clear _ _ _› i hi; bv_omega))
      | (with_reducible refine Loaded.fill ?_ ?_; rotate_left; focus apart_base)
      | (with_reducible refine Loaded.copy ?_ ?_; rotate_left; focus apart_base)
      | (with_reducible refine Loaded.patch ?_ ?_; rotate_left; focus apart_base)
      | (with_reducible refine Loaded.put_apart ?_ ?_; rotate_left; focus apart_base)
      | (with_reducible refine Loaded.store_apart ?_ ?_; rotate_left; focus apart_base)))

/-- A state brought into order, and what is read from it looked up.

The lemmas about states, which hold by definition, are applied in a pass
of their own, apart from the arithmetic on constants, and the constants
are computed with a fixed set of rules: so the value an instruction writes
stays the expression that the code computes.

Stores go below the registers. A load is looked up in the stores before
it, where the two places are at constant distances from one address or
the context says that the place read is clear of the frame. A branch that
the context decides is decided. -/
macro "tidy" : tactic =>
  `(tactic| ((try (simp only [State.set_get, State.jump_get, State.get_zero, State.set_pc,
               State.jump_pc, State.set_mem, State.jump_mem, State.set_word, State.jump_word,
               State.store_get, State.put_get, State.store_pc, State.put_pc, State.fill_get,
               State.fill_pc, State.copy_get, State.copy_pc, State.patch_get, State.patch_pc]));
             (try (simp only [*, reduceIte, BitVec.ofNat_eq_ofNat, BitVec.reduceEq,
               BitVec.reduceAdd, BitVec.reduceSignExtend, BitVec.reduceToNat, BitVec.reduceAppend,
               BitVec.reduceShiftLeft, BitVec.reduceUShiftRight, BitVec.reduceSShiftRight,
               BitVec.reduceHShiftLeft, BitVec.reduceHShiftRight,
               BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceXOr, BitVec.reduceNot, BitVec.zero_add,
               BitVec.add_zero, BitVec.add_assoc, BitVec.reduceSetWidth, State.const_add_get]));
             (try (simp (disch := first | decide_closed | assumption | bv_omega | fail) only [State.put_word_same,
               State.stores_word, State.store_mem_same, State.put_word_off, State.store_word_off, State.store_mem_off,
               State.put_mem_off, State.store_mem_clear, State.put_mem_clear]));
             (try (simp only [*, reduceIte, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, BitVec.reduceAdd,
               BitVec.zero_add, BitVec.add_zero, BitVec.add_assoc, BitVec.add_right_inj, ne_eq,
               not_false_eq_true, not_true_eq_false, BitVec.reduceLT, BitVec.reduceAnd,
               BitVec.and_zero, BitVec.zero_and]));
             (try (simp (disch := first | bv_omega | fail) only [taken, passed]));
             (try (simp only [State.jump_jump, State.set_jump, State.set_set, State.set_zero, orderSets,
               State.store_jump, State.store_set, State.put_jump, State.put_set, State.fill_jump,
               State.fill_set, State.copy_jump, State.copy_set, State.patch_jump, State.patch_set]))))

/-- That the code is loaded in the state that runs, and where that state is. -/
macro "is_loaded" : tactic =>
  `(tactic| first | with_reducible assumption
                  | (simp only [State.set_mem, State.jump_mem]; loaded))
macro "is_at" : tactic => `(tactic| simp only [State.set_pc, State.jump_pc, *])

/-- One instruction: the step lemma `h` of the image, then what the
instruction does, with the state brought into order and the value that
was written named.

The step is taken by rewriting with `run_step`, or with `Leads.step`: left
to hold by definition, it made Lean's kernel unfold `run` at the count of
steps that remain, and the time doubled with every instruction. -/
macro "minstr " h:ident : tactic =>
  `(tactic| ((first | rw [run_step ($h:ident _ (by is_loaded) (by is_at))]
                    | refine Leads.step ($h:ident _ (by is_loaded) (by is_at)) ?_);
             simp only [exec]; tidy; name_computed))

open Lean Elab Tactic Meta in
/-- The state that runs in the goal, whether the goal is a `Leads`, and
where the program counter is, if that is a constant: in the state itself
or by a hypothesis. -/
def running : TacticM (Expr × Bool × Option (BitVec 32)) := withMainContext do
  let type := (← instantiateMVars (← (← getMainGoal).getType)).cleanupAnnotations
  let leads := type.isAppOfArity ``Leads 2
  let some state := if leads then some type.appFn!.appArg! else
      (type.find? (·.isAppOfArity ``run 2)).map (·.appArg!)
    | throwError "nothing runs"
  let known ← (← getLCtx).findDeclM? fun hyp => do
    match (← instantiateMVars hyp.type).eq? with
    | some (_, .app (.const ``State.pc _) s, at_) => pure (if s == state then some at_ else none)
    | _ => pure none
  let some pc := if state.isAppOfArity ``State.jump 2 then some state.appArg! else known
    | return (state, leads, none)
  match ← getBitVecValue? pc with
  | some ⟨32, pc⟩ => return (state, leads, some pc)
  | _ => return (state, leads, none)

open Lean Elab Tactic Meta in
/-- What a `Leads` says of the state that is reached gets a name, so that
no rule rewrites it while the state that runs is brought into order. -/
def namePost : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let post := (← instantiateMVars (← goal.getType)).cleanupAnnotations.appArg!
  unless post.isFVar do
    let (_, goal) ← goal.generalize
      #[{ expr := post, xName? := ← mkFreshUserName `post, hName? := ← mkFreshUserName `hpost }]
    replaceMainGoal [goal]

open Lean Elab Tactic in
/-- The state that runs brought into order, where a theorem was used and
no instruction taken: behind a call, the place to go on at is what the
return address works out to. -/
elab "settle" : tactic => do
  namePost
  evalTactic (← `(tactic| tidy))

/-- What a theorem asks for where a walk uses it: it is at hand; or it is
arithmetic on addresses at constant distances from one register, which
needs nothing at hand; or it follows from areas at hand. What is at hand
is compared as it is written: to compare two addresses by what they are
defined to be does not end. -/
macro "side" : tactic =>
  `(tactic| first
      | (tidy; done)
      | (tidy; first
          | with_reducible assumption
          | (clear * -; first | bv_omega | (refine ⟨?_, ?_⟩ <;> bv_omega))
          | apart_base))

open Lean Elab Tactic Meta in
/-- One instruction, found by where the machine is: the lemma for the
instruction at `entry + k` is `step_k`, of the image that the proof has
opened. What a `Leads` says of the state that is reached gets a name
first, so that no rule rewrites it on the way. -/
elab "mstep" : tactic => do
  let (_, leads, some pc) ← running | throwError "the program counter is not a constant"
  let entry ← realizeGlobalConstNoOverloadWithInfo (mkIdent `entry)
  let some ⟨32, entry⟩ ← getBitVecValue? (← getConstInfo entry).value!
    | throwError "the entry is not a constant"
  if leads then namePost
  let step := mkIdent (Name.mkSimple s!"step_{(pc - entry).toNat}")
  evalTactic (← `(tactic| minstr $step:ident))

open Lean Elab Tactic Meta in
/-- Steps until the machine is at `stop`, the program counter is no
constant (a branch that the facts at hand do not decide, a return), or
the run has ended. -/
def walkTo (stop : Option (BitVec 32)) : TacticM Unit := do
  repeat
    let (_, _, pc) ← running
    if pc.isSome && pc == stop then break
    try evalTactic (← `(tactic| mstep)) catch _ => break

/-- The word `b` is `n` steps of `c` ahead of the word `a`: what a loop that
counts has before it. It is said with a word of its own, so that the
arithmetic that decides other things does not look into it: with a
multiple of a number that is no power of two next to `2 ^ 32`, `omega`
does not end. -/
def Steps (a b : Word) (c n : Nat) : Prop := (b - a).toNat = c * n

theorem Steps.small {a b : Word} {c n : Nat} (h : Steps a b c (n + 1)) : c < 2 ^ 32 := by
  have := (b - a).isLt
  have : c ≤ c * (n + 1) := Nat.le_mul_of_pos_right c (by omega)
  unfold Steps at h
  omega

/-- After a step there is one step less to go. -/
theorem Steps.next {a b : Word} {c n : Nat} (h : Steps a b c (n + 1 + 1)) :
    Steps (a + BitVec.ofNat 32 c) b c (n + 1) := by
  have hs := h.small
  unfold Steps at *
  rw [Nat.mul_succ] at h
  generalize c * (n + 1) = m at *
  bv_omega

/-- With one step to go, a step arrives. -/
theorem Steps.last {a b : Word} {c : Nat} (h : Steps a b c (0 + 1)) :
    (a + BitVec.ofNat 32 c = b) = True := by
  have hs := h.small
  unfold Steps at h
  rw [Nat.zero_add, Nat.mul_one] at h
  exact eq_true (by bv_omega)

/-- With more than one step to go, a step does not arrive. -/
theorem Steps.more {a b : Word} {c n : Nat} (h : Steps a b c (n + 1 + 1)) (hc : 0 < c) :
    (a + BitVec.ofNat 32 c = b) = False := by
  have hs := h.small
  have : c ≤ c * (n + 1) := Nat.le_mul_of_pos_right c (by omega)
  unfold Steps at h
  rw [Nat.mul_succ] at h
  generalize c * (n + 1) = m at *
  exact eq_false (by bv_omega)

theorem Steps.last' {a b : Word} {c : Nat} (h : Steps a b c (0 + 1)) :
    (b = a + BitVec.ofNat 32 c) = True := eq_true (of_eq_true h.last).symm

theorem Steps.more' {a b : Word} {c n : Nat} (h : Steps a b c (n + 1 + 1)) (hc : 0 < c) :
    (b = a + BitVec.ofNat 32 c) = False :=
  eq_false fun e => of_eq_false (h.more hc) e.symm

/-- A branch that the facts at hand do not decide: both ways lead on. -/
theorem State.set_reg_zero (s : State) (r : Reg) (v : Word) : (s.set r v).reg 0#5 = s.reg 0#5 := by
  unfold State.set
  split
  · rfl
  · next h => exact ite_eq_right_of_eq_false _ _ (eq_false fun e => h e.symm)

/-- No instruction changes what the state has behind `x0`: a write to that
register leaves the state as it is. A statement that gives the state after
some code as the state before it, with some registers written, needs it. -/
theorem exec_reg_zero (i : Instr) (len : Word) (s : State) : (exec i len s).reg 0#5 = s.reg 0#5 := by
  cases i <;> (try rename_i f _ _ _; cases f) <;> simp only [exec] <;> (try split) <;>
    simp only [State.set_reg_zero, State.jump_reg, State.put_reg, State.store_reg]

theorem step_reg_zero {s t : State} (h : step s = some t) : t.reg 0#5 = s.reg 0#5 := by
  unfold step at h
  cases hf : fetch s with
  | none => rw [hf] at h; cases h
  | some i => rw [hf] at h; cases h; exact exec_reg_zero _ _ _

theorem run_reg_zero : ∀ (n : Nat) (s u : State), run n s = some u → u.reg 0#5 = s.reg 0#5
  | 0, s, u, h => by cases h; rfl
  | n + 1, s, u, h => by
    cases hs : step s with
    | none => rw [run_succ, hs] at h; cases h
    | some t =>
      rw [run_step hs] at h
      rw [run_reg_zero n t u h, step_reg_zero hs]

theorem Leads.zero {s : State} {P : State → Prop} (l : Leads s P) :
    Leads s fun u => P u ∧ u.reg 0#5 = s.reg 0#5 := by
  obtain ⟨n, u, hrun, hu⟩ := l
  exact ⟨n, u, hrun, hu, run_reg_zero n s u hrun⟩

theorem Leads.branch {c : Prop} [Decidable c] {a b : State} {P : State → Prop}
    (ha : c → Leads a P) (hb : ¬c → Leads b P) : Leads (if c then a else b) P := by
  by_cases h : c
  · rw [taken _ _ h]; exact ha h
  · rw [passed _ _ h]; exact hb h

open Lean Elab Tactic Meta in
/-- Steps on every way until each is at one of `stops`, cannot go on, or
`fuel` instructions have been taken on all ways together. Where a branch
is not decided, both ways are gone, each with what decides it as a fact. -/
partial def walkAll (stops : List (BitVec 32)) (fuel : IO.Ref Nat) : TacticM Unit := do
  repeat
    let (_, _, pc) ← running
    if pc.any stops.contains then return
    if (← fuel.get) == 0 then throwError "the walk does not end"
    fuel.modify (· - 1)
    try evalTactic (← `(tactic| mstep)) catch _ => break
  let rest := (← getGoals).drop 1
  try evalTactic (← `(tactic| refine Leads.branch (fun _ => ?_) (fun _ => ?_))) catch _ => return
  let ways := (← getGoals).take ((← getGoals).length - rest.length)
  let mut reached := []
  for way in ways do
    setGoals [way]
    walkAll stops fuel
    reached := reached ++ (← getGoals)
  setGoals (reached ++ rest)

open Lean Elab Tactic Meta in
/-- As `walk_to`, with several addresses to stop at, and on both ways of
every branch that is not decided. It gives up after 1500 instructions. -/
elab "walk_all " stops:term,+ : tactic => do
  let stops ← stops.getElems.toList.mapM fun a => do
    let some ⟨32, stop⟩ ← getBitVecValue? (← Term.elabTerm a (some (mkConst ``Word)))
      | throwError "the address is not a constant"
    pure stop
  walkAll stops (← IO.mkRef 1500)

/-- As `walk`, on both ways of every branch that is not decided: to the
end of the run on every way, as far as 1500 instructions. -/
elab "walk_out" : tactic => do walkAll [] (← IO.mkRef 1500)

open Lean Elab Tactic Meta in
/-- `tac` on every way that is at the address `a`, and on no other: after
a walk the ways are at different places, and what comes next depends on
the place. -/
elab "ways_at " a:term " => " tac:tacticSeq : tactic => do
  let some ⟨32, place⟩ ← getBitVecValue? (← Term.elabTerm a (some (mkConst ``Word)))
    | throwError "the address is not a constant"
  let mut after := []
  for goal in ← getGoals do
    setGoals [goal]
    let (_, _, pc) ← try running catch _ => pure (default, false, none)
    if pc == some place then evalTactic tac
    after := after ++ (← getGoals)
  setGoals after

/-- The end of a way through code that stores nothing: the state reached is
the state `t` that the code met, but for the registers `rs` and for where
it is. Each of those registers is given the value that it has. -/
macro "only_wrote " rs:term : tactic =>
  `(tactic| (refine State.frame $rs (by decide) (fun q hq => ?_) ?_
             · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
               repeat (first
                 | rw [State.jump_reg]
                 | rw [State.set_reg _ _ (by simp only [hq, ne_eq, not_false_eq_true])])
             · simp only [State.set_mem, State.jump_mem]))

/-- As `only_wrote`, for code that stores or copies: the memory is that of
`t` but for the bytes of `areas`, a list of pairs of where an area begins
and how many bytes it has. Those bytes are given the values that they
have. -/
macro "only_wrote " rs:term " in " areas:term : tactic =>
  `(tactic| (refine State.frame_in $rs $areas (by decide) (fun q hq => ?_) (fun x hx => ?_)
             · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
               repeat (first
                 | rw [State.jump_reg]
                 | rw [State.put_reg]
                 | rw [State.store_reg]
                 | rw [State.patch_reg]
                 | rw [State.copy_reg]
                 | rw [State.set_reg _ _ (by simp only [hq, ne_eq, not_false_eq_true])])
             · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
               repeat (first
                 | rw [State.jump_mem]
                 | rw [State.set_mem]
                 | rw [State.put_mem_ne _ _ (by clear * - hx; bv_omega)]
                 | rw [State.store_mem_ne _ _ (by clear * - hx; bv_omega)]
                 | rw [State.patch_mem, passed _ _ (by clear * - hx; bv_omega)]
                 | rw [State.copy_mem, passed _ _ (by clear * - hx; bv_omega)])))

/-- Every instruction up to the end of the run, or up to a branch that the
facts at hand do not decide. -/
elab "walk" : tactic => walkTo none

open Lean Elab Tactic Meta in
/-- As `walk`, but no further than the address `a`. -/
elab "walk_to " a:term : tactic => do
  let some ⟨32, stop⟩ ← getBitVecValue? (← Term.elabTerm a (some (mkConst ``Word)))
    | throwError "the address is not a constant"
  walkTo (some stop)

open Lean Elab Tactic Meta in
/-- Every name that stands for a value is replaced by that value. As
`subst_vars`, but an equation is taken as it is written: `subst_vars`
first works out by their definitions the two sides of an equation that
names nothing, which does not end for a comparison of a word that is not
known (`blt` leaves one among the facts). -/
elab "unname" : tactic => do
  let rec go : Nat → TacticM Unit
    | 0 => pure ()
    | fuel + 1 => do
      let found ← withMainContext do
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
          if a.isFVar || b.isFVar then
            try
              replaceMainGoal [← subst (← getMainGoal) d.fvarId]
              return true
            catch _ => continue
        return false
      if found then go fuel
  go 10000

/-- The end of a run: the state that was reached, and what the statement
says of it, with its registers looked up. -/
macro "arrive" : tactic =>
  `(tactic| (unname;
             first | refine ⟨_, run_zero _, ?_⟩ | refine Leads.here ?_;
             (try (simp only [State.set_get, State.jump_get, State.get_zero, State.set_pc,
               State.jump_pc, State.set_mem, State.jump_mem, State.store_get, State.put_get,
               State.set_word, State.jump_word]));
             (try (simp only [reduceIte, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, BitVec.reduceNot,
               eq_self, true_and, and_true]))))

/-- What `fetch` reads where bytes are loaded. -/
theorem fetch_at {s : State} {base : Word} {bytes : Array (BitVec 8)} {off : Nat} {i : Instr}
    {len : Word} (hload : Loaded s.mem base bytes) (hpc : s.pc = base + BitVec.ofNat 32 off)
    (hdec : decodeAt bytes off = some (i, len)) (hin : off + len.toNat ≤ bytes.size) :
    fetch s = some (i, len) := by
  have byte : ∀ k, off + k < bytes.size →
      s.mem (s.pc + BitVec.ofNat 32 k) = bytes[off + k]! := by
    intro k hk
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add, hload _ hk, getElem!_pos bytes (off + k) hk]
  have hlen : len = 2#32 ∨ len = 4#32 := by
    unfold decodeAt at hdec
    simp only at hdec
    split at hdec <;> simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hdec <;>
      obtain ⟨_, _, _, rfl⟩ := hdec <;> simp
  have h0 : s.mem s.pc = bytes[off]! := by
    have := byte 0 (by rcases hlen with rfl | rfl <;> simp at hin <;> omega)
    simpa using this
  have h1 : s.mem (s.pc + 1) = bytes[off + 1]! :=
    byte 1 (by rcases hlen with rfl | rfl <;> simp at hin <;> omega)
  unfold decodeAt at hdec
  unfold fetch
  simp only [h0, h1]
  simp only at hdec
  split at hdec
  · rename_i wide
    have h4 : len = 4#32 := by
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hdec
      obtain ⟨_, _, _, rfl⟩ := hdec; rfl
    subst h4
    have h2 : s.mem (s.pc + 2) = bytes[off + 2]! := byte 2 (by simp at hin; omega)
    have h3 : s.mem (s.pc + 3) = bytes[off + 3]! := byte 3 (by simp at hin; omega)
    simp only [h2, h3, wide, ite_true]
    exact hdec
  · rename_i narrow
    simp only [narrow, ite_false]
    exact hdec

/-- Of two runs of bytes that are loaded one after the other, the first is
loaded. A long function is cut into such runs, so that what is checked for
one instruction is checked against a few hundred bytes and not against all
of them. -/
theorem Loaded.left {mem : Word → BitVec 8} {base : Word} {a b : Array (BitVec 8)}
    (h : Loaded mem base (a ++ b)) : Loaded mem base a := by
  intro i hi
  rw [h i (by simp; omega)]
  simp [hi]

/-- And the second is loaded behind the first. -/
theorem Loaded.after {mem : Word → BitVec 8} {base : Word} {a b : Array (BitVec 8)} (off n : Nat)
    (h : Loaded mem (base + BitVec.ofNat 32 off) (a ++ b)) (hn : a.size = n) :
    Loaded mem (base + BitVec.ofNat 32 (off + n)) b := by
  intro i hi
  have := h (n + i) (by simp; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc] at this
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, this]
  simp [hn]

/-- One step where bytes are loaded. -/
theorem step_at {s : State} {base : Word} {bytes : Array (BitVec 8)} {off : Nat} {i : Instr}
    {len : Word} (hload : Loaded s.mem base bytes) (hpc : s.pc = base + BitVec.ofNat 32 off)
    (hdec : decodeAt bytes off = some (i, len)) (hin : off + len.toNat ≤ bytes.size) :
    step s = some (exec i len s) := by
  simp [step, fetch_at hload hpc hdec hin]

end MC
