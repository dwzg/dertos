import MC.Gen.Asm

/-!
# From instructions to bytes

Nothing here is trusted. `encode` proposes the bytes of an instruction; the
proof about a program asks the machine's decoder what those bytes are.
-/

namespace MC.Gen

/-- The 32 bits proposed for an instruction. -/
def encode (i : Instr) : BitVec 32 :=
  let word (parts : List (Nat × Nat)) : BitVec 32 :=
    BitVec.ofNat 32 (parts.foldl (fun n p => n ||| (p.1 <<< p.2)) 0)
  match i with
  | .lui rd v => word [(v.toNat, 12), (rd.toNat, 7), (0b0110111, 0)]
  | .imm f rd rs1 v =>
    let f3 := match f with | .addi => 0 | .sltiu => 3 | .xori => 4 | .ori => 6 | .andi => 7
    word [(v.toNat, 20), (rs1.toNat, 15), (f3, 12), (rd.toNat, 7), (0b0010011, 0)]
  | .shift f rd rs1 n =>
    let (f7, f3) := match f with | .slli => (0, 1) | .srli => (0, 5) | .srai => (0x20, 5)
    word [(f7, 25), (n.toNat, 20), (rs1.toNat, 15), (f3, 12), (rd.toNat, 7), (0b0010011, 0)]
  | .op f rd rs1 rs2 =>
    let (f7, f3) := match f with
      | .add => (0, 0) | .sub => (0x20, 0) | .sll => (0, 1) | .sltu => (0, 3)
      | .xor => (0, 4) | .srl => (0, 5) | .or => (0, 6) | .and => (0, 7)
    word [(f7, 25), (rs2.toNat, 20), (rs1.toNat, 15), (f3, 12), (rd.toNat, 7), (0b0110011, 0)]
  | .mul rd rs1 rs2 => word [(1, 25), (rs2.toNat, 20), (rs1.toNat, 15), (rd.toNat, 7), (0b0110011, 0)]
  | .branch c rs1 rs2 o =>
    let f3 := match c with | .eq => 0 | .ne => 1 | .lt => 4 | .ge => 5 | .ltu => 6 | .geu => 7
    let n := o.toNat
    word [(n >>> 12, 31), (n >>> 5 &&& 0x3f, 25), (rs2.toNat, 20), (rs1.toNat, 15), (f3, 12),
      (n >>> 1 &&& 0xf, 8), (n >>> 11 &&& 1, 7), (0b1100011, 0)]
  | .jal rd o =>
    let n := o.toNat
    word [(n >>> 20, 31), (n >>> 1 &&& 0x3ff, 21), (n >>> 11 &&& 1, 20), (n >>> 12 &&& 0xff, 12),
      (rd.toNat, 7), (0b1101111, 0)]
  | .jalr rd rs1 o => word [(o.toNat, 20), (rs1.toNat, 15), (rd.toNat, 7), (0b1100111, 0)]
  | .lw rd rs1 o => word [(o.toNat, 20), (rs1.toNat, 15), (2, 12), (rd.toNat, 7), (0b0000011, 0)]
  | .sw rs1 rs2 o =>
    word [(o.toNat >>> 5, 25), (rs2.toNat, 20), (rs1.toNat, 15), (2, 12), (o.toNat &&& 0x1f, 7), (0b0100011, 0)]
  | _ => 0

/-- The bytes proposed for a program. -/
def bytes (is : List Instr) : Array (BitVec 8) :=
  (is.flatMap fun i =>
    let w := encode i
    [w.extractLsb 7 0, w.extractLsb 15 8, w.extractLsb 23 16, w.extractLsb 31 24]).toArray

/-- Bytes in memory that the decoder reads as a program are that program. -/
theorem At.of_loaded {mem : Word → BitVec 8} {base : Word} {image : Array (BitVec 8)} {is : List Instr}
    (hload : Loaded mem base image) (hsize : 4 * is.length ≤ image.size)
    (hdec : ∀ k (h : k < is.length), decodeAt image (4 * k) = some (is[k], 4#32)) : At mem base is := by
  intro k h s hm hpc
  exact fetch_at (hm ▸ hload) hpc (hdec k h) (by simp; omega)

/-- The same of a program that writes: its bytes lie outside the area. -/
theorem Code.of_loaded {w : Area} {mem : Word → BitVec 8} {base : Word} {image : Array (BitVec 8)}
    {is : List Instr} (hload : Loaded mem base image) (hsize : 4 * is.length ≤ image.size)
    (hdec : ∀ k (h : k < is.length), decodeAt image (4 * k) = some (is[k], 4#32))
    (hout : ∀ i, i < image.size → ∀ a ∈ w, a.2 ≤ (base + BitVec.ofNat 32 i - a.1).toNat) :
    Code w mem base is :=
  fun _ hm => At.of_loaded (fun i hi => (hm _ (hout i hi)).trans (hload i hi)) hsize hdec

/-- No byte: the area of a program that writes nothing. -/
def nowhere : Area := []

end MC.Gen
