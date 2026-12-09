import MC.Gen.Bytes
import MC.Gen.Model

/-!
# `checksum::with`, as structured assembly that follows its model
-/

open Aeneas Aeneas.Std Result ControlFlow MC dertos_core

namespace MC.Gen.Checksum

def first : Stmt :=
  .seq (.basic (.imm .xori 10#5 10#5 (-1)))
  (.seq (.basic (.op .xor 10#5 10#5 11#5))
  (.seq (.basic (.imm .addi 5#5 0#5 0))
  (.seq (.basic (.imm .addi 7#5 0#5 8))
  (.seq (.basic (.imm .addi 29#5 0#5 1))
  (.seq (.basic (.lui 28#5 0x82F64))
        (.basic (.imm .addi 28#5 28#5 0xB78)))))))

def round : Stmt :=
  .seq (.basic (.imm .andi 6#5 10#5 1))
  (.seq (.basic (.shift .srli 10#5 10#5 1))
  (.seq (.ite .eq 6#5 29#5 (.basic (.op .xor 10#5 10#5 28#5)) .skip)
        (.basic (.imm .addi 5#5 5#5 1))))

def last : Stmt := .basic (.imm .xori 10#5 10#5 (-1))

def code : Stmt := .seq first (.seq (.while .lt 5#5 7#5 round) last)

def wrote : List Reg := [5#5, 6#5, 7#5, 10#5, 28#5, 29#5]

/-- What holds each time round: where the model's variables are. -/
def Round (s : State) (x : U32 × I32) (t : State) : Prop :=
  t.get 10#5 = x.1.bv ∧ t.get 5#5 = x.2.bv ∧ t.get 7#5 = 8#32 ∧ t.get 29#5 = 1#32 ∧
    t.get 28#5 = 0x82F63B78#32 ∧ ∀ q, q ∉ wrote → t.reg q = s.reg q

/-- What holds behind the loop. -/
def Done (s : State) (r : U32) (t : State) : Prop :=
  t.get 10#5 = r.bv ∧ ∀ q, q ∉ wrote → t.reg q = s.reg q

theorem sim (sum : U32) (byte : U8) (s : State) (h0 : s.get 10#5 = sum.bv)
    (h1 : s.get 11#5 = byte.bv.setWidth 32) (r : U32) (h : checksum.with sum byte = ok r) :
    ∃ t, denote nowhere code s = ok t ∧ t.get 10#5 = r.bv ∧ ∀ q, q ∉ wrote → t.reg q = s.reg q := by
  unfold checksum.with at h
  simp only [lift, bind_ok] at h
  obtain ⟨rest1, hloop, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold checksum.with_loop at hloop
  have hfirst : ∃ t, denote nowhere first s = ok t ∧
      Round s (sum ^^^ checksum.ONES ^^^ UScalar.cast UScalarTy.U32 byte, 0#i32) t := by
    simp only [first, denote, Basic.safe, ↓reduceIte, bind_ok, Basic.run_eq]
    refine ⟨_, rfl, ?_⟩
    simp +contextual [Round, State.set_get, reg_set, h0, h1, wrote, checksum.ONES]
  obtain ⟨t0, ht0, hR0⟩ := hfirst
  have hl := fun hr => loop_follows _ (whileBody .lt 5#5 7#5 (denote nowhere round)) (Round s) (Done s) hr _ _ _ hR0 hloop
  have hround := hl (by
    rintro ⟨rest, bit⟩ t ⟨g10, g5, g7, g29, g28, gframe⟩
    follow [checksum.with_loop.body, checksum.shift]
    all_goals
      simp only [lt_slt, UScalar.eq_equiv_bv_eq] at *
      simp at *
      simp +contextual [whileBody, round, denote, Basic.safe, Basic.run_eq, Round, Done, holds, State.set_get, reg_set, wrote,
        checksum.POLYNOMIAL, *])
  obtain ⟨t1, ht1, hQ, hframe⟩ := hround
  have hcode : denote nowhere code s = ok (t1.set 10#5 (t1.get 10#5 ^^^ BitVec.signExtend 32 (-1 : BitVec 12))) := by
    simp only [code, denote, ht0, ht1, bind_ok, last, Basic.safe, ↓reduceIte, Basic.run_eq]
  have hlast : (t1.set 10#5 (t1.get 10#5 ^^^ BitVec.signExtend 32 (-1 : BitVec 12))).get 10#5 = (rest1 ^^^ checksum.ONES).bv ∧
      ∀ q, q ∉ wrote → (t1.set 10#5 (t1.get 10#5 ^^^ BitVec.signExtend 32 (-1 : BitVec 12))).reg q = s.reg q := by
    simp +contextual [State.set_get, reg_set, hQ, hframe, wrote, checksum.ONES]
  exact ⟨_, hcode, hlast⟩

#print axioms sim

/-- The whole function: the code, and the return. -/
def program : List Instr := compile code ++ [.jalr 0#5 1#5 0]

def image : Array (BitVec 8) := bytes program

#eval (program.length, image.size)

theorem decodes : ∀ k (h : k < program.length), decodeAt image (4 * k) = some (program[k], 4#32) := by
  decide +kernel

/-- Where these bytes are in memory and the machine is at the first of them
with `sum` in `a0` and `byte` in `a1`: if the model returns a value, the
machine comes to the address in `ra` with that value in `a0`, and has
changed no memory and no register but `a0` and five temporary ones. -/
theorem checksum_bytes (sum : U32) (byte : U8) (r : U32) (s : State) (base : Word)
    (hload : Loaded s.mem base image) (hpc : s.pc = base)
    (h0 : s.get 10#5 = sum.bv) (h1 : s.get 11#5 = byte.bv.setWidth 32)
    (h : checksum.with sum byte = ok r) :
    Leads s fun u => u.pc = s.get 1#5 &&& ~~~1#32 ∧ u.get 10#5 = r.bv ∧ u.mem = s.mem ∧
      ∀ q, q ∉ wrote → u.reg q = s.reg q := by
  have hat : Code nowhere s.mem base program :=
    Code.of_loaded hload (by decide +kernel) decodes (by simp [nowhere])
  obtain ⟨t, ht, h10, hframe⟩ := sim sum byte s h0 h1 r h
  obtain ⟨hmem, hleads⟩ := (compile_correct nowhere code s base (by decide +kernel) hat.left).of_ok ht
  have hs : s.jump base = s := by cases s; cases hpc; rfl
  rw [hs] at hleads
  refine hleads.then fun u hu => ?_
  subst hu
  have hmem : t.mem = s.mem := funext fun x => hmem x (by simp [nowhere])
  have hfetch := hat s.mem (Outside.refl _ _) (compile code).length (by decide +kernel) (t.jump (base + far (compile code).length))
    (by simp [hmem]) (by simp)
  have h1' : t.get 1#5 = s.get 1#5 := by
    simp only [State.get]; rw [hframe 1#5 (by decide)]
  refine Leads.step (by simp only [step, hfetch, Option.map_some]; rfl) (Leads.here ?_)
  have hlast : program[(compile code).length]'(by decide +kernel) = .jalr 0#5 1#5 0 := by decide +kernel
  simp [hlast, exec, h1', h10, hmem, State.jump_reg]
  exact hframe

#print axioms checksum_bytes

end MC.Gen.Checksum
