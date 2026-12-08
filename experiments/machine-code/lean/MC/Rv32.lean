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

end State

theorem run_succ (n : Nat) (s : State) : run (n + 1) s = (step s).bind (run n) := rfl

theorem run_add (m n : Nat) (s : State) : run (m + n) s = (run m s).bind (run n) := by
  induction m generalizing s with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.add_right_comm, run_succ, run_succ]
    cases step s <;> simp [ih]

@[simp] theorem run_zero (s : State) : run 0 s = some s := rfl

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
             try simp only [State.set_get, State.jump_get, State.get_zero, State.set_pc,
               State.jump_pc, State.set_mem, State.jump_mem, State.set_word, State.jump_word];
             try simp only [*, reduceIte, BitVec.ofNat_eq_ofNat, BitVec.reduceEq,
               BitVec.reduceAdd, BitVec.reduceSignExtend, BitVec.reduceToNat, BitVec.reduceAppend,
               BitVec.reduceShiftLeft, BitVec.reduceUShiftRight, BitVec.reduceSShiftRight,
               BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceXOr, BitVec.reduceNot, BitVec.zero_add,
               BitVec.add_zero];
             try simp (disch := decide) only [State.jump_jump, State.set_jump, State.set_set,
               State.set_swap];
             name_value))


/-- The end of a run: the state that was reached, and what the statement
says of it, with its registers looked up. -/
macro "arrive" : tactic =>
  `(tactic| (subst_vars;
             refine ⟨_, run_zero _, ?_⟩;
             try simp only [State.set_get, State.jump_get, State.get_zero, State.set_pc,
               State.jump_pc, State.set_mem, State.jump_mem];
             try simp only [reduceIte, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, BitVec.reduceNot,
               eq_self, true_and, and_true]))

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
