import MC.Rv32
import MC.Gen.Returns

/-!
# Structured assembly, and its translation, proven once

A program here is instructions that go on at the next one, put together in
sequence, by `if` and by `while`. It has a meaning that knows no addresses
(`denote`: a function on states, in the monad of the models), and a
translation to instructions with their branches (`compile`).

`compile_correct` says for every program: where the translation is in
memory, the machine comes to what the meaning returns. Nothing about one
program has to be proven about the machine after this; what is left for a
program is that its meaning is the model's, which is a statement about two
functions.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace MC.Gen

open MC

/-- The instructions that go on at the next one. -/
inductive Basic
  | lui (rd : Reg) (value : BitVec 20)
  | imm (f : Imm) (rd rs1 : Reg) (value : BitVec 12)
  | shift (f : Shift) (rd rs1 : Reg) (amount : BitVec 5)
  | op (f : Op) (rd rs1 rs2 : Reg)
  | mul (rd rs1 rs2 : Reg)
  | lw (rd rs1 : Reg) (offset : BitVec 12)
  | sw (rs1 rs2 : Reg) (offset : BitVec 12)
  deriving DecidableEq, Repr

def Basic.instr : Basic → Instr
  | .lui rd value => .lui rd value
  | .imm f rd rs1 value => .imm f rd rs1 value
  | .shift f rd rs1 amount => .shift f rd rs1 amount
  | .op f rd rs1 rs2 => .op f rd rs1 rs2
  | .mul rd rs1 rs2 => .mul rd rs1 rs2
  | .lw rd rs1 offset => .lw rd rs1 offset
  | .sw rs1 rs2 offset => .sw rs1 rs2 offset

/-- What an instruction does to a state, the place in the code left as it is. -/
def Basic.run (b : Basic) (s : State) : State := (exec b.instr 4#32 s).jump s.pc

/-- The bytes that a program may write: some areas, each so many bytes
from an address on. -/
abbrev Area := List (Word × Nat)

/-- Whether an instruction stays inside the area with what it writes. -/
def Basic.safe (w : Area) (b : Basic) (s : State) : Bool :=
  match b with
  | .sw rs1 _ offset => w.any fun a => decide ((s.get rs1 + offset.signExtend 32 - a.1).toNat + 4 ≤ a.2)
  | _ => true

/-- Two memories that are the same outside the area. -/
def Outside (w : Area) (m m' : Word → BitVec 8) : Prop :=
  ∀ x, (∀ a ∈ w, a.2 ≤ (x - a.1).toNat) → m x = m' x

theorem Outside.refl (w : Area) (m : Word → BitVec 8) : Outside w m m := fun _ _ => rfl

theorem Outside.trans {w : Area} {a b c : Word → BitVec 8} (h1 : Outside w a b) (h2 : Outside w b c) :
    Outside w a c := fun x hx => (h1 x hx).trans (h2 x hx)

inductive Stmt
  | basic (b : Basic)
  | skip
  | seq (first second : Stmt)
  | ite (c : Cond) (r1 r2 : Reg) (yes no : Stmt)
  | while (c : Cond) (r1 r2 : Reg) (body : Stmt)
  deriving Repr

/-- Whether a comparison holds of two words, as a branch decides it. -/
def holds : Cond → Word → Word → Bool
  | .eq, a, b => a = b
  | .ne, a, b => ¬ a = b
  | .lt, a, b => a.slt b
  | .ge, a, b => ¬ a.slt b
  | .ltu, a, b => a < b
  | .geu, a, b => ¬ a < b

def opposite : Cond → Cond
  | .eq => .ne | .ne => .eq | .lt => .ge | .ge => .lt | .ltu => .geu | .geu => .ltu

/-- One round of a loop: the test, and the body if it holds. -/
def whileBody (c : Cond) (r1 r2 : Reg) (body : State → Result State) (s : State) :
    Result (ControlFlow State State) :=
  if holds c (s.get r1) (s.get r2) then do
    let t ← body s
    ok (cont t)
  else ok (done s)

/-- The meaning of a program that may write the area `w`: the state that
it leaves. A write outside the area is a failure. -/
def denote (w : Area) : Stmt → State → Result State
  | .basic b, s => if b.safe w s then ok (b.run s) else fail .panic
  | .skip, s => ok s
  | .seq first second, s => do
    let t ← denote w first s
    denote w second t
  | .ite c r1 r2 yes no, s => if holds c (s.get r1) (s.get r2) then denote w yes s else denote w no s
  | .while c r1 r2 body, s => loop (whileBody c r1 r2 (denote w body)) s

/-- The address `n` instructions on from zero. -/
def far (n : Nat) : Word := BitVec.ofNat 32 (4 * n)

/-- The instructions of a program. A branch goes round what it guards, and
a jump at the end of a loop goes back to its test. -/
def compile : Stmt → List Instr
  | .basic b => [b.instr]
  | .skip => []
  | .seq first second => compile first ++ compile second
  | .ite c r1 r2 yes no =>
    .branch (opposite c) r1 r2 (BitVec.ofNat 13 (4 * ((compile yes).length + 2))) :: compile yes ++
      .jal 0#5 (BitVec.ofNat 21 (4 * ((compile no).length + 1))) :: compile no
  | .while c r1 r2 body =>
    .branch (opposite c) r1 r2 (BitVec.ofNat 13 (4 * ((compile body).length + 2))) :: compile body ++
      [.jal 0#5 (-BitVec.ofNat 21 (4 * ((compile body).length + 1)))]

/-- The instructions `is` are in memory from `a` on, four bytes each. -/
def At (mem : Word → BitVec 8) (a : Word) (is : List Instr) : Prop :=
  ∀ (k : Nat) (h : k < is.length) (s : State), s.mem = mem → s.pc = a + far k →
    fetch s = some (is[k], 4#32)

theorem far_add (m n : Nat) : far (m + n) = far m + far n := by
  simp [far, Nat.mul_add, BitVec.ofNat_add]

@[simp] theorem far_zero : far 0 = 0#32 := rfl
@[simp] theorem far_one : far 1 = 4#32 := rfl

theorem At.left {mem : Word → BitVec 8} {a : Word} {x y : List Instr} (h : At mem a (x ++ y)) :
    At mem a x := by
  intro k hk s hm hp
  have := h k (by simp; omega) s hm hp
  rwa [List.getElem_append_left hk] at this

theorem At.right {mem : Word → BitVec 8} {a : Word} {x y : List Instr} (h : At mem a (x ++ y)) :
    At mem (a + far x.length) y := by
  intro k hk s hm hp
  have := h (x.length + k) (by simp; omega) s hm (by rw [hp, far_add, BitVec.add_assoc])
  simpa using this

theorem At.head {mem : Word → BitVec 8} {a : Word} {i : Instr} {x : List Instr} (h : At mem a (i :: x))
    (s : State) (hm : s.mem = mem) (hp : s.pc = a) : step s = some (exec i 4#32 s) := by
  have := h 0 (by simp) s hm (by simp [hp])
  simp [step, this]

theorem At.tail {mem : Word → BitVec 8} {a : Word} {i : Instr} {x : List Instr} (h : At mem a (i :: x)) :
    At mem (a + 4#32) x := At.right (x := [i]) h

/-- Instructions that are in every memory that is `mem` outside the area:
no write of the program reaches them. -/
def Code (w : Area) (mem : Word → BitVec 8) (a : Word) (is : List Instr) : Prop :=
  ∀ m, Outside w m mem → At m a is

theorem Code.left {w : Area} {mem : Word → BitVec 8} {a : Word} {x y : List Instr}
    (h : Code w mem a (x ++ y)) : Code w mem a x := fun m hm => (h m hm).left

theorem Code.right {w : Area} {mem : Word → BitVec 8} {a : Word} {x y : List Instr}
    (h : Code w mem a (x ++ y)) : Code w mem (a + far x.length) y := fun m hm => (h m hm).right

theorem Code.tail {w : Area} {mem : Word → BitVec 8} {a : Word} {i : Instr} {x : List Instr}
    (h : Code w mem a (i :: x)) : Code w mem (a + 4#32) x := fun m hm => (h m hm).tail

theorem Code.head {w : Area} {mem : Word → BitVec 8} {a : Word} {i : Instr} {x : List Instr}
    (h : Code w mem a (i :: x)) (s : State) (hm : Outside w s.mem mem) (hp : s.pc = a) :
    step s = some (exec i 4#32 s) := (h s.mem hm).head s rfl hp

theorem Code.move {w : Area} {mem mem' : Word → BitVec 8} {a : Word} {is : List Instr}
    (h : Code w mem a is) (hm : Outside w mem' mem) : Code w mem' a is :=
  fun m h' => h m (h'.trans hm)

/-- An instruction that goes on, on the machine: what it does to the state,
at the next place. -/
theorem written (s : State) (p : Word) (rd : Reg) (v : Word) :
    ((s.jump p).jump (p + 4#32)).set rd v = (((s.jump (s.pc + 4#32)).set rd v).jump s.pc).jump (p + 4#32) := by
  cases s
  by_cases h : rd = 0#5 <;> simp [State.set, State.jump, h]

theorem Basic.exec_eq (b : Basic) (s : State) (p : Word) :
    exec b.instr 4#32 (s.jump p) = (b.run s).jump (p + 4#32) := by
  cases b with
  | lui rd value => simp only [Basic.run, Basic.instr, exec, State.jump_pc, written]
  | imm f rd rs1 value =>
    cases f <;> simp only [Basic.run, Basic.instr, exec, State.jump_pc, State.jump_get, written]
  | shift f rd rs1 amount =>
    cases f <;> simp only [Basic.run, Basic.instr, exec, State.jump_pc, State.jump_get, written]
  | op f rd rs1 rs2 =>
    cases f <;> simp only [Basic.run, Basic.instr, exec, State.jump_pc, State.jump_get, written]
  | mul rd rs1 rs2 => simp only [Basic.run, Basic.instr, exec, State.jump_pc, State.jump_get, written]
  | lw rd rs1 offset =>
    simp only [Basic.run, Basic.instr, exec, State.jump_pc, State.jump_get, State.jump_word, written]
  | sw rs1 rs2 offset =>
    simp only [Basic.run, Basic.instr, exec, State.jump_pc, State.jump_get, State.put_jump, State.jump_jump]

theorem Basic.run_outside (w : Area) (b : Basic) (s : State) (h : b.safe w s = true) :
    Outside w (b.run s).mem s.mem := by
  cases b with
  | lui rd value => intro x _; simp [Basic.run, Basic.instr, exec]
  | imm f rd rs1 value => intro x _; cases f <;> simp [Basic.run, Basic.instr, exec]
  | shift f rd rs1 amount => intro x _; cases f <;> simp [Basic.run, Basic.instr, exec]
  | op f rd rs1 rs2 => intro x _; cases f <;> simp [Basic.run, Basic.instr, exec]
  | mul rd rs1 rs2 => intro x _; simp [Basic.run, Basic.instr, exec]
  | lw rd rs1 offset => intro x _; simp [Basic.run, Basic.instr, exec]
  | sw rs1 rs2 offset =>
    intro x hx
    simp only [Basic.safe, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨a, ha, h⟩ := h
    have hx := hx a ha
    simp only [Basic.run, Basic.instr, exec, State.jump_mem, State.put_jump]
    exact State.put_mem_ne _ _ (by clear * - h hx; bv_omega)

/-- What is behind a register after a write. -/
theorem reg_set (s : State) (r q : Reg) (v : Word) :
    (s.set r v).reg q = if r = 0#5 then s.reg q else if q = r then v else s.reg q := by
  by_cases h : r = 0#5 <;> simp [State.set, h]

/-- What each instruction that goes on does, said of the state alone. -/
theorem Basic.run_eq (b : Basic) (s : State) :
    b.run s = match b with
      | .lui rd value => s.set rd (value ++ 0#12)
      | .imm .addi rd rs1 value => s.set rd (s.get rs1 + value.signExtend 32)
      | .imm .sltiu rd rs1 value => s.set rd (if s.get rs1 < value.signExtend 32 then 1 else 0)
      | .imm .xori rd rs1 value => s.set rd (s.get rs1 ^^^ value.signExtend 32)
      | .imm .ori rd rs1 value => s.set rd (s.get rs1 ||| value.signExtend 32)
      | .imm .andi rd rs1 value => s.set rd (s.get rs1 &&& value.signExtend 32)
      | .shift .slli rd rs1 n => s.set rd (s.get rs1 <<< n.toNat)
      | .shift .srli rd rs1 n => s.set rd (s.get rs1 >>> n.toNat)
      | .shift .srai rd rs1 n => s.set rd ((s.get rs1).sshiftRight n.toNat)
      | .op .add rd rs1 rs2 => s.set rd (s.get rs1 + s.get rs2)
      | .op .sub rd rs1 rs2 => s.set rd (s.get rs1 - s.get rs2)
      | .op .sll rd rs1 rs2 => s.set rd (s.get rs1 <<< ((s.get rs2).toNat % 32))
      | .op .sltu rd rs1 rs2 => s.set rd (if s.get rs1 < s.get rs2 then 1 else 0)
      | .op .xor rd rs1 rs2 => s.set rd (s.get rs1 ^^^ s.get rs2)
      | .op .srl rd rs1 rs2 => s.set rd (s.get rs1 >>> ((s.get rs2).toNat % 32))
      | .op .or rd rs1 rs2 => s.set rd (s.get rs1 ||| s.get rs2)
      | .op .and rd rs1 rs2 => s.set rd (s.get rs1 &&& s.get rs2)
      | .mul rd rs1 rs2 => s.set rd (s.get rs1 * s.get rs2)
      | .lw rd rs1 offset => s.set rd (s.word (s.get rs1 + offset.signExtend 32))
      | .sw rs1 rs2 offset => s.put (s.get rs1 + offset.signExtend 32) (s.get rs2) := by
  have back : ∀ (rd : Reg) (v : Word), ((s.jump (s.pc + 4#32)).set rd v).jump s.pc = s.set rd v := by
    intro rd v
    cases s
    by_cases h : rd = 0#5 <;> simp [State.set, State.jump, h]
  cases b with
  | lui rd value => simp only [Basic.run, Basic.instr, exec, back]
  | imm f rd rs1 value => cases f <;> simp only [Basic.run, Basic.instr, exec, back]
  | shift f rd rs1 amount => cases f <;> simp only [Basic.run, Basic.instr, exec, back]
  | op f rd rs1 rs2 => cases f <;> simp only [Basic.run, Basic.instr, exec, back]
  | mul rd rs1 rs2 => simp only [Basic.run, Basic.instr, exec, back]
  | lw rd rs1 offset => simp only [Basic.run, Basic.instr, exec, back]
  | sw rs1 rs2 offset => cases s; rfl

/-- A branch, by whether its comparison holds. -/
theorem exec_branch (c : Cond) (r1 r2 : Reg) (offset : BitVec 13) (s : State) :
    exec (.branch c r1 r2 offset) 4#32 s =
      if holds c (s.get r1) (s.get r2) then s.jump (s.pc + offset.signExtend 32)
      else s.jump (s.pc + 4#32) := by
  cases c <;> simp [exec, holds] <;> split <;> simp_all

theorem holds_opposite (c : Cond) (a b : Word) : holds (opposite c) a b = !holds c a b := by
  cases c <;> simp [holds, opposite]

/-- A jump forward over `n` instructions. -/
theorem forward_branch (n : Nat) (h : n ≤ 1000) :
    (BitVec.ofNat 13 (4 * n)).signExtend 32 = far n := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega)]
  simp only [far, BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat, Int.bmod]
  (repeat' split) <;> omega

theorem forward_jump (n : Nat) (h : n ≤ 1000) :
    (BitVec.ofNat 21 (4 * n)).signExtend 32 = far n := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega)]
  simp only [far, BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat, Int.bmod]
  (repeat' split) <;> omega

/-- A jump back over `n` instructions. -/
theorem backward_jump (n : Nat) (h : n ≤ 1000) :
    (-BitVec.ofNat 21 (4 * n)).signExtend 32 = -far n := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega)]
  simp only [far, BitVec.toInt_eq_toNat_bmod, BitVec.toNat_neg, BitVec.toNat_ofNat, Int.bmod]
  (repeat' split) <;> omega

/-- The translation is right: where the instructions of a program are in
memory, outside the area that it may write, the machine comes from the
first of them to the place behind the last, in the state that the meaning
of the program returns; and memory outside the area is as it was. -/
theorem compile_correct (w : Area) (c : Stmt) : ∀ (s : State) (p : Word), (compile c).length ≤ 1000 →
    Code w s.mem p (compile c) →
    Returns (denote w c s) fun t =>
      Outside w t.mem s.mem ∧ Leads (s.jump p) (· = t.jump (p + far (compile c).length)) := by
  induction c with
  | basic b =>
    intro s p _ hat
    simp only [denote]
    split
    · rename_i hsafe
      refine Returns.ok_iff.mpr ⟨b.run_outside w s hsafe, ?_⟩
      refine Leads.step (hat.head (s.jump p) (by simpa using Outside.refl w s.mem) (by simp)) (Leads.here ?_)
      simp [b.exec_eq, compile]
    · rw [Result.fail_eq_vis]; exact Returns.vis
  | skip =>
    intro s p _ _
    exact Returns.ok_iff.mpr ⟨Outside.refl w _, Leads.here (by simp [compile])⟩
  | seq first second ih1 ih2 =>
    intro s p hlen hat
    simp only [compile, List.length_append] at hlen hat ⊢
    refine Returns.bind (ih1 s p (by omega) hat.left) fun t ⟨hm, hl⟩ => ?_
    refine (ih2 t _ (by omega) (hat.right.move hm)).imp fun u ⟨hm2, hl2⟩ => ⟨hm2.trans hm, ?_⟩
    refine hl.then fun v hv => ?_
    subst hv
    rw [far_add, ← BitVec.add_assoc]
    exact hl2
  | ite c r1 r2 yes no ih1 ih2 =>
    intro s p hlen hat
    simp only [compile, List.length_cons, List.length_append] at hlen hat ⊢
    have hstep := hat.head (s.jump p) (by simpa using Outside.refl w s.mem) (by simp)
    rw [exec_branch, holds_opposite] at hstep
    simp only [State.jump_get, State.jump_pc, State.jump_jump] at hstep
    simp only [denote]
    have hrest := hat.tail
    split
    · rename_i hc
      simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
      refine (ih1 s (p + 4#32) (by omega) hrest.left).imp fun t ⟨hm, hl⟩ => ⟨hm, ?_⟩
      refine Leads.step hstep (hl.then fun v hv => ?_)
      subst hv
      have hjal := (hrest.right).head (t.jump (p + 4#32 + far (compile yes).length)) (by simpa using hm)
        (by simp)
      refine Leads.step hjal (Leads.here ?_)
      simp only [exec, State.jump_pc, State.jump_jump, State.set_zero, forward_jump _ (show (compile no).length + 1 ≤ 1000 by omega)]
      congr 1
      simp only [far_add, far_one]
      bv_omega
    · rename_i hc
      simp only [hc, Bool.not_false, ite_true, forward_branch _ (show (compile yes).length + 2 ≤ 1000 by omega)] at hstep
      have hno : Code w s.mem (p + far ((compile yes).length + 2)) (compile no) := by
        have := (hrest.right).tail
        rwa [show p + 4#32 + far (compile yes).length + 4#32 = p + far ((compile yes).length + 2) by
          simp only [far_add, show far 2 = 8#32 from rfl]; bv_omega] at this
      refine (ih2 s _ (by omega) hno).imp fun t ⟨hm, hl⟩ => ⟨hm, ?_⟩
      refine Leads.step hstep (hl.then fun v hv => ?_)
      subst hv
      refine Leads.here ?_
      congr 1
      simp only [far_add, far_one, show far 2 = 8#32 from rfl]
      bv_omega
  | «while» c r1 r2 body ih =>
    intro s p hlen hat
    simp only [compile, List.length_cons, List.length_append, List.length_nil] at hlen hat ⊢
    simp only [denote]
    refine (Returns.loop _ (fun x : State => Outside w x.mem s.mem ∧ Leads (s.jump p) (· = x.jump p))
      (fun r : State => Outside w r.mem s.mem ∧ Leads (s.jump p) (· = r.jump (p + far ((compile body).length + 1 + 1)))) ?_ s
      ⟨Outside.refl w _, Leads.here rfl⟩)
    intro x ⟨hxm, hxl⟩
    have hstep := hat.head (x.jump p) (by simpa using hxm) (by simp)
    rw [exec_branch, holds_opposite] at hstep
    simp only [State.jump_get, State.jump_pc, State.jump_jump] at hstep
    have hrest := hat.tail
    simp only [whileBody]
    split
    · rename_i hc
      simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
      refine Returns.bind (ih x (p + 4#32) (by omega) (hrest.left.move hxm)) fun t ⟨hm, hl⟩ =>
        Returns.ok_iff.mpr ⟨hm.trans hxm, ?_⟩
      refine hxl.then fun v hv => ?_
      subst hv
      refine Leads.step hstep (hl.then fun v hv => ?_)
      subst hv
      have hjal := (hrest.right).head (t.jump (p + 4#32 + far (compile body).length))
        (by simpa using hm.trans hxm) (by simp)
      refine Leads.step hjal (Leads.here ?_)
      simp only [exec, State.jump_pc, State.jump_jump, State.set_zero,
        backward_jump _ (show (compile body).length + 1 ≤ 1000 by omega)]
      congr 1
      simp only [far_add, far_one]
      bv_omega
    · rename_i hc
      simp only [hc, Bool.not_false, ite_true, forward_branch _ (show (compile body).length + 2 ≤ 1000 by omega)] at hstep
      refine Returns.ok_iff.mpr ⟨hxm, hxl.then fun v hv => ?_⟩
      subst hv
      exact Leads.step hstep (Leads.here rfl)

#print axioms compile_correct

end MC.Gen
