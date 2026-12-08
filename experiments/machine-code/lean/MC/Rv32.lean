import MC.Machine
import DeRTOS.Proofs.Checksum

/-!
# Running code on the machine, in a proof

What holds of a state after a register or the program counter was written,
and the tactics that take an image through its instructions one by one.
-/

namespace MC

namespace State

@[simp] theorem set_pc (s : State) (r : Reg) (v : Word) : (s.set r v).pc = s.pc := by
  cases s; rfl
@[simp] theorem set_mem (s : State) (r : Reg) (v : Word) : (s.set r v).mem = s.mem := by
  cases s; rfl
@[simp] theorem set_word (s : State) (r : Reg) (v a : Word) : (s.set r v).word a = s.word a := by
  cases s; rfl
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
  simp only [get, set]
  split <;> split <;> simp_all

/-! A state in order: the jump outermost, then one `set` for each register,
the registers in ascending order. -/

theorem jump_jump (s : State) (p q : Word) : (s.jump p).jump q = s.jump q := by
  cases s; rfl

theorem set_jump (s : State) (p : Word) (r : Reg) (v : Word) :
    (s.jump p).set r v = (s.set r v).jump p := by
  cases s; rfl

theorem set_set (s : State) (r : Reg) (v w : Word) : (s.set r v).set r w = s.set r w := by
  simp only [set]
  congr 1
  funext q
  split <;> rfl

theorem set_swap (s : State) (r q : Reg) (v w : Word) (h : r < q) :
    (s.set q v).set r w = (s.set r w).set q v := by
  have hne : r ≠ q := by bv_omega
  simp only [set]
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
  cases s; rfl
theorem put_jump (s : State) (p a v : Word) : (s.jump p).put a v = (s.put a v).jump p := by
  cases s; rfl
theorem put_set (s : State) (r : Reg) (w a v : Word) :
    (s.set r w).put a v = (s.put a v).set r w := by
  cases s; rfl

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

open Lean Elab Tactic Meta in
/-- Gives a name to the value that the last instruction wrote, unless it is
a constant or has a name already. The state then stays a list of names,
however large the expressions grow, and no tactic has to walk through an
expression again at every instruction. `subst_vars` puts the expressions
back. -/
elab "name_value" : tactic => withMainContext do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  let written := type.find? fun e =>
    e.isAppOfArity ``State.set 3 && !e.appArg!.isFVar && e.appArg!.hasFVar
  if let some e := written then
    let (_, goal) ← goal.generalize
      #[{ expr := e.appArg!, xName? := ← mkFreshUserName `v, hName? := ← mkFreshUserName `hv }]
    replaceMainGoal [goal]

open Lean Elab Tactic Meta in
/-- As `name_value`, but a value at a constant distance from another keeps
its expression: an address on the stack stays the stack pointer and a
constant, and whether two of them are the same place is a question about
two constants. -/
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

/-- The code is still where it was loaded, after stores into the frame. -/
macro "loaded" : tactic =>
  `(tactic| repeat (first
      | with_reducible exact ‹Loaded _ _ _›
      | with_reducible refine Loaded.put_off ?_ (by assumption) (by decide_closed)
      | with_reducible refine Loaded.store_off ?_ (by assumption) (by decide_closed)
      | (with_reducible refine Loaded.put ?_ ?_; rotate_left;
         focus (intro i hi; have := Clear.out ‹Clear _ _ _› i hi; bv_omega))
      | (with_reducible refine Loaded.store ?_ ?_; rotate_left;
         focus (intro i hi; have := Clear.out ‹Clear _ _ _› i hi; bv_omega))))

/-- One instruction: the step lemma `h` of the image, then what the
instruction does, with the state brought into order.

Two things keep Lean's kernel from computing where it should only compare.
The step is taken by rewriting with `run_step`: left to hold by definition,
it made the kernel unfold `run` at the count of steps that remain, and the
time doubled with every instruction. And the lemmas about states, which
hold by definition, are applied in a pass of their own, apart from the
arithmetic on constants.

The constants are computed with a fixed set of rules, so that the value an
instruction writes stays the expression that the code computes, and that
value gets a name. -/
macro "instr " h:ident : tactic =>
  `(tactic| (rw [run_step ($h:ident _
               (by first | exact ‹Loaded _ _ _› | simpa only [State.set_mem, State.jump_mem])
               (by simp only [State.set_pc, State.jump_pc, *]))];
             simp only [exec];
             (try (simp only [State.set_get, State.jump_get, State.get_zero, State.set_pc,
               State.jump_pc, State.set_mem, State.jump_mem, State.set_word, State.jump_word]));
             (try (simp only [*, reduceIte, BitVec.ofNat_eq_ofNat, BitVec.reduceEq,
               BitVec.reduceAdd, BitVec.reduceSignExtend, BitVec.reduceToNat, BitVec.reduceAppend,
               BitVec.reduceShiftLeft, BitVec.reduceUShiftRight, BitVec.reduceSShiftRight,
               BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceXOr, BitVec.reduceNot, BitVec.zero_add,
               BitVec.add_zero]));
             (try (simp (disch := decide) only [State.jump_jump, State.set_jump, State.set_set,
               State.set_swap]));
             name_value))


/-- One instruction of code that reads and writes memory. As `instr`, and:
stores go below the registers; a load is looked up in the stores before
it, where the two places are at constant distances from one address or
the context says that the place read is clear of the frame; a branch that
the context decides is decided. -/
macro "minstr " h:ident : tactic =>
  `(tactic| (rw [run_step ($h:ident _
               (by first | with_reducible exact ‹Loaded _ _ _›
                         | (simp only [State.set_mem, State.jump_mem]; loaded))
               (by simp only [State.set_pc, State.jump_pc, *]))];
             simp only [exec];
             (try (simp only [State.set_get, State.jump_get, State.get_zero, State.set_pc,
               State.jump_pc, State.set_mem, State.jump_mem, State.set_word, State.jump_word,
               State.store_get, State.put_get, State.store_pc, State.put_pc]));
             (try (simp only [*, reduceIte, BitVec.ofNat_eq_ofNat, BitVec.reduceEq,
               BitVec.reduceAdd, BitVec.reduceSignExtend, BitVec.reduceToNat, BitVec.reduceAppend,
               BitVec.reduceShiftLeft, BitVec.reduceUShiftRight, BitVec.reduceSShiftRight,
               BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceXOr, BitVec.reduceNot, BitVec.zero_add,
               BitVec.add_zero, BitVec.add_assoc, BitVec.reduceSetWidth]));
             (try (simp (disch := first | decide_closed | assumption | bv_omega) only [State.put_word_same,
               State.store_mem_same, State.put_word_off, State.store_word_off, State.store_mem_off,
               State.put_mem_off, State.store_mem_clear, State.put_mem_clear]));
             (try (simp only [*, reduceIte, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, BitVec.reduceAdd,
               BitVec.zero_add, BitVec.add_zero, BitVec.add_assoc, BitVec.add_right_inj, ne_eq,
               not_false_eq_true, not_true_eq_false, BitVec.reduceLT]));
             (try (simp (disch := first | bv_omega | fail) only [taken, passed]));
             (try (simp (disch := decide) only [State.jump_jump, State.set_jump, State.set_set,
               State.set_swap, State.store_jump, State.store_set, State.put_jump, State.put_set]));
             name_computed))

/-- The end of a run: the state that was reached, and what the statement
says of it, with its registers looked up. -/
macro "arrive" : tactic =>
  `(tactic| (subst_vars;
             refine ⟨_, run_zero _, ?_⟩;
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

/-- One step where bytes are loaded. -/
theorem step_at {s : State} {base : Word} {bytes : Array (BitVec 8)} {off : Nat} {i : Instr}
    {len : Word} (hload : Loaded s.mem base bytes) (hpc : s.pc = base + BitVec.ofNat 32 off)
    (hdec : decodeAt bytes off = some (i, len)) (hin : off + len.toNat ≤ bytes.size) :
    step s = some (exec i len s) := by
  simp [step, fetch_at hload hpc hdec hin]

end MC
