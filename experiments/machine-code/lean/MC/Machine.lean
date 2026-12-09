/-!
# A small RV32IMAC machine

The instructions that the compiled function uses, with a decoder for their
32-bit and 16-bit forms, and a state of program counter, registers and
memory. Hand-written: what makes it believable is a lemma for every
instruction form against the official model (the next layer down).

Definitions only, and nothing imported: this file is also read next to the
official model, which is built with another version of Lean.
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

/-- Writes a register; a write to `x0` leaves the state as it is. -/
def set (s : State) (r : Reg) (v : Word) : State :=
  if r = 0 then s else { s with reg := fun q => if q = r then v else s.reg q }

def jump (s : State) (pc : Word) : State := { s with pc := pc }

/-- Writes a byte of memory. -/
def store (s : State) (a : Word) (b : BitVec 8) : State :=
  { s with mem := fun x => if x = a then b else s.mem x }

/-- Writes a word of memory, least significant byte first. -/
def put (s : State) (a v : Word) : State :=
  (((s.store a (v.extractLsb 7 0)).store (a + 1) (v.extractLsb 15 8)).store (a + 2)
    (v.extractLsb 23 16)).store (a + 3) (v.extractLsb 31 24)

/-- Writes the byte `b` to the `n` places from `a` on. -/
def fill (s : State) (a : Word) (n : Nat) (b : BitVec 8) : State :=
  { s with mem := fun x => if (x - a).toNat < n then b else s.mem x }

/-- Writes the `n` bytes that lie from `b` on to the `n` places from `a`
on. -/
def copy (s : State) (a b : Word) (n : Nat) : State :=
  { s with mem := fun x => if (x - a).toNat < n then s.mem (b + (x - a)) else s.mem x }

/-- Writes to the `n` places from `a` on what `f` says of each. -/
def patch (s : State) (a : Word) (n : Nat) (f : Word → BitVec 8) : State :=
  { s with mem := fun x => if (x - a).toNat < n then f x else s.mem x }

/-- Four bytes of memory, the least significant first. -/
def word (s : State) (a : Word) : Word :=
  s.mem (a + 3) ++ s.mem (a + 2) ++ s.mem (a + 1) ++ s.mem a

end State

inductive Imm | addi | sltiu | xori | ori | andi
  deriving DecidableEq, Repr
inductive Shift | slli | srli | srai
  deriving DecidableEq, Repr
inductive Op | add | sub | sll | sltu | xor | srl | or | and
  deriving DecidableEq, Repr
inductive Cond | eq | ne | lt | ge | ltu | geu
  deriving DecidableEq, Repr

inductive Instr
  | lui (rd : Reg) (imm : BitVec 20)
  | auipc (rd : Reg) (imm : BitVec 20)
  | imm (f : Imm) (rd rs1 : Reg) (imm : BitVec 12)
  | shift (f : Shift) (rd rs1 : Reg) (amount : BitVec 5)
  | op (f : Op) (rd rs1 rs2 : Reg)
  | mul (rd rs1 rs2 : Reg)
  | lw (rd rs1 : Reg) (offset : BitVec 12)
  | lbu (rd rs1 : Reg) (offset : BitVec 12)
  | lh (rd rs1 : Reg) (offset : BitVec 12)
  | sw (rs1 rs2 : Reg) (offset : BitVec 12)
  | sb (rs1 rs2 : Reg) (offset : BitVec 12)
  | sh (rs1 rs2 : Reg) (offset : BitVec 12)
  | branch (c : Cond) (rs1 rs2 : Reg) (offset : BitVec 13)
  | jal (rd : Reg) (offset : BitVec 21)
  | jalr (rd rs1 : Reg) (offset : BitVec 12)
  deriving DecidableEq, Repr

/-- What an instruction of `len` bytes does. -/
def exec (i : Instr) (len : Word) (s : State) : State :=
  let next := s.jump (s.pc + len)
  match i with
  | .lui rd imm => next.set rd (imm ++ 0#12)
  | .auipc rd imm => next.set rd (s.pc + (imm ++ 0#12))
  | .imm .addi rd rs1 imm => next.set rd (s.get rs1 + imm.signExtend 32)
  | .imm .sltiu rd rs1 imm => next.set rd (if s.get rs1 < imm.signExtend 32 then 1 else 0)
  | .imm .xori rd rs1 imm => next.set rd (s.get rs1 ^^^ imm.signExtend 32)
  | .imm .ori rd rs1 imm => next.set rd (s.get rs1 ||| imm.signExtend 32)
  | .imm .andi rd rs1 imm => next.set rd (s.get rs1 &&& imm.signExtend 32)
  | .shift .slli rd rs1 n => next.set rd (s.get rs1 <<< n.toNat)
  | .shift .srli rd rs1 n => next.set rd (s.get rs1 >>> n.toNat)
  | .shift .srai rd rs1 n => next.set rd ((s.get rs1).sshiftRight n.toNat)
  | .op .add rd rs1 rs2 => next.set rd (s.get rs1 + s.get rs2)
  | .op .sub rd rs1 rs2 => next.set rd (s.get rs1 - s.get rs2)
  | .op .sll rd rs1 rs2 => next.set rd (s.get rs1 <<< ((s.get rs2).toNat % 32))
  | .op .sltu rd rs1 rs2 => next.set rd (if s.get rs1 < s.get rs2 then 1 else 0)
  | .op .xor rd rs1 rs2 => next.set rd (s.get rs1 ^^^ s.get rs2)
  | .op .srl rd rs1 rs2 => next.set rd (s.get rs1 >>> ((s.get rs2).toNat % 32))
  | .op .or rd rs1 rs2 => next.set rd (s.get rs1 ||| s.get rs2)
  | .op .and rd rs1 rs2 => next.set rd (s.get rs1 &&& s.get rs2)
  | .mul rd rs1 rs2 => next.set rd (s.get rs1 * s.get rs2)
  | .lw rd rs1 offset => next.set rd (s.word (s.get rs1 + offset.signExtend 32))
  | .lbu rd rs1 offset => next.set rd ((s.mem (s.get rs1 + offset.signExtend 32)).zeroExtend 32)
  | .lh rd rs1 offset =>
    let a := s.get rs1 + offset.signExtend 32
    next.set rd ((s.mem (a + 1) ++ s.mem a).signExtend 32)
  | .sw rs1 rs2 offset => next.put (s.get rs1 + offset.signExtend 32) (s.get rs2)
  | .sb rs1 rs2 offset => next.store (s.get rs1 + offset.signExtend 32) ((s.get rs2).extractLsb 7 0)
  | .sh rs1 rs2 offset =>
    let a := s.get rs1 + offset.signExtend 32
    (next.store a ((s.get rs2).extractLsb 7 0)).store (a + 1) ((s.get rs2).extractLsb 15 8)
  | .branch .lt rs1 rs2 offset =>
    if (s.get rs1).slt (s.get rs2) then s.jump (s.pc + offset.signExtend 32) else next
  | .branch .ge rs1 rs2 offset =>
    if (s.get rs1).slt (s.get rs2) then next else s.jump (s.pc + offset.signExtend 32)
  | .branch .ltu rs1 rs2 offset =>
    if s.get rs1 < s.get rs2 then s.jump (s.pc + offset.signExtend 32) else next
  | .branch .geu rs1 rs2 offset =>
    if s.get rs1 < s.get rs2 then next else s.jump (s.pc + offset.signExtend 32)
  | .jal rd offset => (s.jump (s.pc + offset.signExtend 32)).set rd (s.pc + len)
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
  else if opcode = 0b0010111#7 then some (.auipc rd (w.extractLsb 31 12))
  else if opcode = 0b0010011#7 then
    if f3 = 0 then some (.imm .addi rd rs1 imm)
    else if f3 = 3 then some (.imm .sltiu rd rs1 imm)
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
      else if f3 = 1 then some (.op .sll rd rs1 rs2)
      else if f3 = 3 then some (.op .sltu rd rs1 rs2)
      else if f3 = 4 then some (.op .xor rd rs1 rs2)
      else if f3 = 5 then some (.op .srl rd rs1 rs2)
      else if f3 = 6 then some (.op .or rd rs1 rs2)
      else if f3 = 7 then some (.op .and rd rs1 rs2)
      else none
    else if f7 = 0b0100000#7 ∧ f3 = 0 then some (.op .sub rd rs1 rs2)
    else if f7 = 1 ∧ f3 = 0 then some (.mul rd rs1 rs2)
    else none
  else if opcode = 0b0000011#7 ∧ f3 = 2 then some (.lw rd rs1 imm)
  else if opcode = 0b0000011#7 ∧ f3 = 4 then some (.lbu rd rs1 imm)
  else if opcode = 0b0000011#7 ∧ f3 = 1 then some (.lh rd rs1 imm)
  else if opcode = 0b0100011#7 ∧ f3 = 2 then some (.sw rs1 rs2 (f7 ++ rd))
  else if opcode = 0b0100011#7 ∧ f3 = 0 then some (.sb rs1 rs2 (f7 ++ rd))
  else if opcode = 0b0100011#7 ∧ f3 = 1 then some (.sh rs1 rs2 (f7 ++ rd))
  else if opcode = 0b1100011#7 then
    let offset : BitVec 13 :=
      w.extractLsb 31 31 ++ w.extractLsb 7 7 ++ w.extractLsb 30 25 ++ w.extractLsb 11 8 ++ 0#1
    if f3 = 0 then some (.branch .eq rs1 rs2 offset)
    else if f3 = 1 then some (.branch .ne rs1 rs2 offset)
    else if f3 = 4 then some (.branch .lt rs1 rs2 offset)
    else if f3 = 5 then some (.branch .ge rs1 rs2 offset)
    else if f3 = 6 then some (.branch .ltu rs1 rs2 offset)
    else if f3 = 7 then some (.branch .geu rs1 rs2 offset)
    else none
  else if opcode = 0b1101111#7 then
    some (.jal rd (w.extractLsb 31 31 ++ w.extractLsb 19 12 ++ w.extractLsb 20 20 ++
      w.extractLsb 30 21 ++ 0#1))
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
    else if f3 = 1 ∨ f3 = 5 then
      let offset : BitVec 12 :=
        bit12 ++ h.extractLsb 8 8 ++ h.extractLsb 10 9 ++ h.extractLsb 6 6 ++ h.extractLsb 7 7
          ++ h.extractLsb 2 2 ++ h.extractLsb 11 11 ++ h.extractLsb 5 3 ++ 0#1
      some (.jal (if f3 = 1 then 1 else 0) (offset.signExtend 21))
    else if f3 = 2 ∧ r ≠ 0 then some (.imm .addi r 0 (imm6.signExtend 12))
    else if f3 = 3 ∧ r = 2 ∧ imm6 ≠ 0 then
      let imm : BitVec 10 :=
        bit12 ++ h.extractLsb 4 3 ++ h.extractLsb 5 5 ++ h.extractLsb 2 2 ++ h.extractLsb 6 6
          ++ 0#4
      some (.imm .addi 2 2 (imm.signExtend 12))
    else if f3 = 3 ∧ r ≠ 0 ∧ imm6 ≠ 0 then some (.lui r (imm6.signExtend 20))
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
    else if f3 = 2 ∧ r ≠ 0 then
      let offset : BitVec 8 := h.extractLsb 3 2 ++ bit12 ++ h.extractLsb 6 4 ++ 0#2
      some (.lw r 2 (offset.zeroExtend 12))
    else if f3 = 4 ∧ r ≠ 0 then
      if bit12 = 0 then
        if r2 = 0 then some (.jalr 0 r 0) else some (.op .add r 0 r2)
      else if r2 ≠ 0 then some (.op .add r r r2)
      else none
    else if f3 = 6 then
      let offset : BitVec 8 := h.extractLsb 8 7 ++ h.extractLsb 12 9 ++ 0#2
      some (.sw 2 r2 (offset.zeroExtend 12))
    else none
  else if op = 0 ∧ (f3 = 2 ∨ f3 = 6) then
    let offset : BitVec 7 :=
      h.extractLsb 5 5 ++ h.extractLsb 12 10 ++ h.extractLsb 6 6 ++ 0#2
    if f3 = 2 then some (.lw r2' r' (offset.zeroExtend 12))
    else some (.sw r' r2' (offset.zeroExtend 12))
  else if op = 0 ∧ f3 = 0 then
    let imm : BitVec 10 :=
      h.extractLsb 10 7 ++ h.extractLsb 12 11 ++ h.extractLsb 5 5 ++ h.extractLsb 6 6 ++ 0#2
    if imm = 0 then none else some (.imm .addi r2' 2 (imm.zeroExtend 12))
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

end MC
