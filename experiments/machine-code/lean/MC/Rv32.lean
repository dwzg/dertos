import DeRTOS.Proofs.Checksum

/-!
# A small RV32IMAC machine, for the first experiment

The instructions that the compiled function uses, with a decoder for their
32-bit and 16-bit forms, and a state of program counter, registers and
memory. Hand-written: what makes it believable is a lemma for every
instruction form against the official model (the next layer down).
-/

namespace MC

abbrev Word := BitVec 32
abbrev Reg := BitVec 5

structure State where
  pc : Word
  reg : Reg → Word
  mem : Word → BitVec 8

namespace State

/-- A register; `x0` reads as zero. -/
def get (s : State) (r : Reg) : Word := if r = 0 then 0 else s.reg r

/-- Writes a register; a write to `x0` is lost. -/
def set (s : State) (r : Reg) (v : Word) : State :=
  { s with reg := fun q => if q = r then v else s.reg q }

def jump (s : State) (pc : Word) : State := { s with pc := pc }

/-- Four bytes of memory, the least significant first. -/
def word (s : State) (a : Word) : Word :=
  s.mem (a + 3) ++ s.mem (a + 2) ++ s.mem (a + 1) ++ s.mem a

end State

inductive Imm | addi | xori | ori | andi
  deriving DecidableEq, Repr
inductive Shift | slli | srli | srai
  deriving DecidableEq, Repr
inductive Op | add | sub | xor | or | and
  deriving DecidableEq, Repr
inductive Cond | eq | ne
  deriving DecidableEq, Repr

inductive Instr
  | lui (rd : Reg) (imm : BitVec 20)
  | imm (f : Imm) (rd rs1 : Reg) (imm : BitVec 12)
  | shift (f : Shift) (rd rs1 : Reg) (amount : BitVec 5)
  | op (f : Op) (rd rs1 rs2 : Reg)
  | lw (rd rs1 : Reg) (offset : BitVec 12)
  | branch (c : Cond) (rs1 rs2 : Reg) (offset : BitVec 13)
  | jalr (rd rs1 : Reg) (offset : BitVec 12)
  deriving DecidableEq, Repr

/-- What an instruction of `len` bytes does. -/
def exec (i : Instr) (len : Word) (s : State) : State :=
  let next := s.jump (s.pc + len)
  match i with
  | .lui rd imm => next.set rd (imm ++ 0#12)
  | .imm .addi rd rs1 imm => next.set rd (s.get rs1 + imm.signExtend 32)
  | .imm .xori rd rs1 imm => next.set rd (s.get rs1 ^^^ imm.signExtend 32)
  | .imm .ori rd rs1 imm => next.set rd (s.get rs1 ||| imm.signExtend 32)
  | .imm .andi rd rs1 imm => next.set rd (s.get rs1 &&& imm.signExtend 32)
  | .shift .slli rd rs1 n => next.set rd (s.get rs1 <<< n.toNat)
  | .shift .srli rd rs1 n => next.set rd (s.get rs1 >>> n.toNat)
  | .shift .srai rd rs1 n => next.set rd ((s.get rs1).sshiftRight n.toNat)
  | .op .add rd rs1 rs2 => next.set rd (s.get rs1 + s.get rs2)
  | .op .sub rd rs1 rs2 => next.set rd (s.get rs1 - s.get rs2)
  | .op .xor rd rs1 rs2 => next.set rd (s.get rs1 ^^^ s.get rs2)
  | .op .or rd rs1 rs2 => next.set rd (s.get rs1 ||| s.get rs2)
  | .op .and rd rs1 rs2 => next.set rd (s.get rs1 &&& s.get rs2)
  | .lw rd rs1 offset => next.set rd (s.word (s.get rs1 + offset.signExtend 32))
  | .branch .eq rs1 rs2 offset =>
    if s.get rs1 = s.get rs2 then s.jump (s.pc + offset.signExtend 32) else next
  | .branch .ne rs1 rs2 offset =>
    if s.get rs1 = s.get rs2 then next else s.jump (s.pc + offset.signExtend 32)
  | .jalr rd rs1 offset =>
    (s.jump ((s.get rs1 + offset.signExtend 32) &&& ~~~1#32)).set rd (s.pc + len)

/-- An instruction of 32 bits. -/
def decode32 (w : BitVec 32) : Option Instr :=
  let opcode : BitVec 7 := w.extractLsb 6 0
  let rd : Reg := w.extractLsb 11 7
  let f3 : BitVec 3 := w.extractLsb 14 12
  let rs1 : Reg := w.extractLsb 19 15
  let rs2 : Reg := w.extractLsb 24 20
  let f7 : BitVec 7 := w.extractLsb 31 25
  let imm : BitVec 12 := w.extractLsb 31 20
  if opcode = 0b0110111#7 then some (.lui rd (w.extractLsb 31 12))
  else if opcode = 0b0010011#7 then
    if f3 = 0 then some (.imm .addi rd rs1 imm)
    else if f3 = 4 then some (.imm .xori rd rs1 imm)
    else if f3 = 6 then some (.imm .ori rd rs1 imm)
    else if f3 = 7 then some (.imm .andi rd rs1 imm)
    else if f3 = 1 ∧ f7 = 0 then some (.shift .slli rd rs1 rs2)
    else if f3 = 5 ∧ f7 = 0 then some (.shift .srli rd rs1 rs2)
    else if f3 = 5 ∧ f7 = 0b0100000#7 then some (.shift .srai rd rs1 rs2)
    else none
  else if opcode = 0b0110011#7 then
    if f7 = 0 then
      if f3 = 0 then some (.op .add rd rs1 rs2)
      else if f3 = 4 then some (.op .xor rd rs1 rs2)
      else if f3 = 6 then some (.op .or rd rs1 rs2)
      else if f3 = 7 then some (.op .and rd rs1 rs2)
      else none
    else if f7 = 0b0100000#7 ∧ f3 = 0 then some (.op .sub rd rs1 rs2)
    else none
  else if opcode = 0b0000011#7 ∧ f3 = 2 then some (.lw rd rs1 imm)
  else if opcode = 0b1100011#7 then
    let offset : BitVec 13 :=
      w.extractLsb 31 31 ++ w.extractLsb 7 7 ++ w.extractLsb 30 25 ++ w.extractLsb 11 8 ++ 0#1
    if f3 = 0 then some (.branch .eq rs1 rs2 offset)
    else if f3 = 1 then some (.branch .ne rs1 rs2 offset)
    else none
  else if opcode = 0b1100111#7 ∧ f3 = 0 then some (.jalr rd rs1 imm)
  else none

/-- A compressed instruction, as the instruction of 32 bits that it stands
for. -/
def decode16 (h : BitVec 16) : Option Instr :=
  let op : BitVec 2 := h.extractLsb 1 0
  let f3 : BitVec 3 := h.extractLsb 15 13
  let bit12 : BitVec 1 := h.extractLsb 12 12
  let r : Reg := h.extractLsb 11 7
  let r2 : Reg := h.extractLsb 6 2
  let r' : Reg := 1#2 ++ h.extractLsb 9 7
  let r2' : Reg := 1#2 ++ h.extractLsb 4 2
  let imm6 : BitVec 6 := bit12 ++ h.extractLsb 6 2
  if op = 1 then
    if f3 = 0 ∧ r ≠ 0 then some (.imm .addi r r (imm6.signExtend 12))
    else if f3 = 2 ∧ r ≠ 0 then some (.imm .addi r 0 (imm6.signExtend 12))
    else if f3 = 4 then
      let f2 : BitVec 2 := h.extractLsb 11 10
      if f2 = 0 ∧ bit12 = 0 then some (.shift .srli r' r' r2)
      else if f2 = 1 ∧ bit12 = 0 then some (.shift .srai r' r' r2)
      else if f2 = 2 then some (.imm .andi r' r' (imm6.signExtend 12))
      else if f2 = 3 ∧ bit12 = 0 then
        let g : BitVec 2 := h.extractLsb 6 5
        if g = 0 then some (.op .sub r' r' r2')
        else if g = 1 then some (.op .xor r' r' r2')
        else if g = 2 then some (.op .or r' r' r2')
        else some (.op .and r' r' r2')
      else none
    else if f3 = 6 ∨ f3 = 7 then
      let offset : BitVec 9 :=
        bit12 ++ h.extractLsb 6 5 ++ h.extractLsb 2 2 ++ h.extractLsb 11 10
          ++ h.extractLsb 4 3 ++ 0#1
      some (.branch (if f3 = 6 then .eq else .ne) r' 0 (offset.signExtend 13))
    else none
  else if op = 2 then
    if f3 = 0 ∧ r ≠ 0 ∧ bit12 = 0 then some (.shift .slli r r r2)
    else if f3 = 4 ∧ r ≠ 0 then
      if bit12 = 0 then
        if r2 = 0 then some (.jalr 0 r 0) else some (.op .add r 0 r2)
      else if r2 ≠ 0 then some (.op .add r r r2)
      else none
    else none
  else if op = 0 ∧ f3 = 2 then
    let offset : BitVec 7 :=
      h.extractLsb 5 5 ++ h.extractLsb 12 10 ++ h.extractLsb 6 6 ++ 0#2
    some (.lw r2' r' (offset.zeroExtend 12))
  else none

/-- The instruction at the program counter, and its length. -/
def fetch (s : State) : Option (Instr × Word) :=
  let low : BitVec 16 := s.mem (s.pc + 1) ++ s.mem s.pc
  if low.extractLsb 1 0 = 3#2 then
    (decode32 (s.mem (s.pc + 3) ++ s.mem (s.pc + 2) ++ low)).map (·, 4#32)
  else (decode16 low).map (·, 2#32)

def step (s : State) : Option State := (fetch s).map fun i => exec i.1 i.2 s

def run : Nat → State → Option State
  | 0, s => some s
  | n + 1, s => (step s).bind (run n)

/-- The bytes are in memory from `base` on. -/
def Loaded (mem : Word → BitVec 8) (base : Word) (bytes : Array (BitVec 8)) : Prop :=
  ∀ i (h : i < bytes.size), mem (base + BitVec.ofNat 32 i) = bytes[i]

/-- The instruction at an offset of some bytes, as `fetch` reads it. -/
def decodeAt (bytes : Array (BitVec 8)) (off : Nat) : Option (Instr × Word) :=
  let low : BitVec 16 := bytes[off + 1]! ++ bytes[off]!
  if low.extractLsb 1 0 = 3#2 then
    (decode32 (bytes[off + 3]! ++ bytes[off + 2]! ++ low)).map (·, 4#32)
  else (decode16 low).map (·, 2#32)

/-- The registers that a function leaves as it found them: `sp`, `gp`,
`tp`, `s0` to `s11`. -/
def kept (r : Reg) : Prop := r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ (18 ≤ r ∧ r ≤ 27)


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
