import MC.Gen.Bytes
import MC.Gen.Model
import MC.Proof.Layout

/-!
# `kernel::set`, as structured assembly that follows its model

The first function here with data in memory: a table of tasks that it
reads and writes, and an effect that it writes. Where the data lies is
what the compiler chose for the rest of the kernel (`MC.Layout`).
-/

open Aeneas Aeneas.Std Result ControlFlow MC MC.Layout DeRTOS.Spec
open dertos_core dertos_core.task dertos_core.config

namespace MC.Gen.Set

/-- `a0`: where the effect goes. `a1`: the table. `a2`: the task. `a3`:
the bits. -/
def code : Stmt :=
  .seq (.basic (.shift .slli 5#5 12#5 6))
  (.seq (.basic (.shift .slli 6#5 12#5 4))
  (.seq (.basic (.op .add 5#5 5#5 6#5))
  (.seq (.basic (.op .add 5#5 5#5 11#5))
  (.seq (.basic (.lw 6#5 5#5 24))
  (.seq (.basic (.imm .addi 7#5 0#5 4))
  (.ite .eq 6#5 7#5
    (.basic (.sw 10#5 0#5 0))
    (.seq (.basic (.imm .addi 7#5 0#5 2))
    (.ite .ltu 6#5 7#5
      (.seq (.basic (.sw 5#5 7#5 24))
      (.seq (.basic (.sw 10#5 7#5 0))
      (.seq (.basic (.sw 10#5 12#5 4))
            (.basic (.sw 10#5 13#5 8)))))
      (.seq (.basic (.lw 6#5 5#5 72))
      (.seq (.basic (.op .or 6#5 6#5 13#5))
      (.seq (.basic (.sw 5#5 6#5 72))
            (.basic (.sw 10#5 0#5 0)))))))))))))

def wrote : List Reg := [5#5, 6#5, 7#5]

/-- What the function does to the task that it is about, and what it
returns. -/
def touched (receiver : Usize) (bits : U32) (t : Task) : Task × kernel.Effect :=
  match t.state with
  | .Receiving _ => (setState .Runnable t, .Notification receiver bits)
  | .Faulted => (t, .Nothing)
  | _ => (notified bits t, .Nothing)

set_option linter.unusedSimpArgs false

/-- Reads a word through the stores behind which it lies. -/
macro "words" : tactic => `(tactic|
  (repeat first
    | rw [State.put_word_same]
    | rw [State.put_word_ne _ _ (by constructor <;> bv_omega)]
   try simp only [State.set_word]))

/-- The program on one task at `a` in the table. -/
theorem one_task (s : State) (a : Word) (task : Task) (receiver : Usize) (bits : U32)
    (ha : s.get 12#5 <<< 6 + s.get 12#5 <<< 4 + s.get 11#5 = a)
    (hin : (a - s.get 11#5).toNat + 80 ≤ 160)
    (ha2 : (s.get 12#5).toNat = receiver.val) (ha3 : s.get 13#5 = bits.bv)
    (htask : TaskAt s a task)
    (hot : Apart (s.get 10#5) 12 (s.get 11#5) 160) :
    ∃ t, denote [(s.get 11#5, 160), (s.get 10#5, 12)] code s = ok t ∧
      TaskAt t a (touched receiver bits task).1 ∧ EffectAt t (s.get 10#5) (touched receiver bits task).2 ∧
      (∀ x, 80 ≤ (x - a).toNat → 12 ≤ (x - s.get 10#5).toNat → t.mem x = s.mem x) ∧
      ∀ q, q ∉ wrote → t.reg q = s.reg q := by
  have htag := htask.tag
  have hpend := htask.pending
  have hhigh := htask.high
  have hafter := hot.after
  have hbefore := hot.before
  have s24 : (a + 24#32 - s.get 11#5).toNat + 4 ≤ 160 := by clear * - hin; bv_omega
  have s72 : (a + 72#32 - s.get 11#5).toNat + 4 ≤ 160 := by clear * - hin; bv_omega
  have o0 : (s.get 10#5 - s.get 10#5).toNat + 4 ≤ 12 := by simp
  have o4 : (s.get 10#5 + 4#32 - s.get 10#5).toNat + 4 ≤ 12 := by bv_omega
  have o8 : (s.get 10#5 + 8#32 - s.get 10#5).toNat + 4 ≤ 12 := by bv_omega
  rcases hst : task.state with _ | _ | _ | (_ | _) | _ | _ <;> simp only [touched, hst, Layout.tag] at htag ⊢
  all_goals
    simp only [code, denote, Basic.run_eq, Basic.safe, holds, State.set_get, State.set_word, List.any_cons,
      List.any_nil, ha, htag, hpend, s24, s72, o0, o4, o8, decide_true, Bool.or_true, Bool.true_or, Bool.or_false,
      ↓reduceIte, bind_ok, State.put_get, State.put_word_same, BitVec.reduceSignExtend, BitVec.add_zero, BitVec.reduceEq, decide_false, decide_true,
      Bool.false_eq_true, BitVec.zero_add, BitVec.reduceLT, BitVec.reduceToNat, show s.get 0#5 = 0#32 from rfl]
  all_goals refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  -- the task
  · exact htask.notified bits (by words; simp [ha3]) fun d hd => by words
  rotate_left 3
  · exact htask.notified bits (by words; simp [ha3]) fun d hd => by words
  rotate_left 3
  · exact htask.of_words fun d hd => by words
  rotate_left 3
  · exact htask.state .Runnable (by words; rfl) (by words; exact hhigh) (by simp) fun d h32 hd => by words
  rotate_left 3
  · exact htask.state .Runnable (by words; rfl) (by words; exact hhigh) (by simp) fun d h32 hd => by words
  rotate_left 3
  · exact htask.notified bits (by words; simp [ha3]) fun d hd => by words
  rotate_left 3
  · exact htask.notified bits (by words; simp [ha3]) fun d hd => by words
  rotate_left 3
  -- the effect, memory, registers
  · simp only [EffectAt]; words
  · intro x hx ho
    repeat rw [State.put_mem_ne _ _ (by bv_omega)]
    simp only [State.set_mem]
  · simp +contextual [State.put_reg, reg_set, wrote]
  · simp only [EffectAt]; words
  · intro x hx ho
    repeat rw [State.put_mem_ne _ _ (by bv_omega)]
    simp only [State.set_mem]
  · simp +contextual [State.put_reg, reg_set, wrote]
  · simp only [EffectAt]; words
  · intro x hx ho
    repeat rw [State.put_mem_ne _ _ (by bv_omega)]
    simp only [State.set_mem]
  · simp +contextual [State.put_reg, reg_set, wrote]
  · refine ⟨?_, ?_, ?_⟩ <;> words <;> first | rfl | exact ha2 | exact ha3
  · intro x hx ho
    repeat rw [State.put_mem_ne _ _ (by bv_omega)]
    simp only [State.set_mem]
  · simp +contextual [State.put_reg, reg_set, wrote]
  · refine ⟨?_, ?_, ?_⟩ <;> words <;> first | rfl | exact ha2 | exact ha3
  · intro x hx ho
    repeat rw [State.put_mem_ne _ _ (by bv_omega)]
    simp only [State.set_mem]
  · simp +contextual [State.put_reg, reg_set, wrote]
  · simp only [EffectAt]; words
  · intro x hx ho
    repeat rw [State.put_mem_ne _ _ (by bv_omega)]
    simp only [State.set_mem]
  · simp +contextual [State.put_reg, reg_set, wrote]
  · simp only [EffectAt]; words
  · intro x hx ho
    repeat rw [State.put_mem_ne _ _ (by bv_omega)]
    simp only [State.set_mem]
  · simp +contextual [State.put_reg, reg_set, wrote]

#print axioms one_task

/-- What the model returns, said with `touched`. -/
theorem model (tasks : Slice Task) (receiver : Usize) (bits : U32) (r : kernel.Effect × Slice Task)
    (h : kernel.set tasks receiver bits = ok r) :
    ∃ hi : receiver.val < tasks.val.length,
      r.1 = (touched receiver bits tasks.val[receiver.val]).2 ∧
      r.2.val = tasks.val.set receiver.val (touched receiver bits tasks.val[receiver.val]).1 := by
  unfold kernel.set at h
  obtain ⟨task, hidx, h⟩ := bind_eq_ok h
  obtain ⟨hi, rfl⟩ := index_ok hidx
  refine ⟨hi, ?_⟩
  rcases hst : tasks.val[receiver.val].state with _ | _ | _ | _ | _ | _ <;>
    simp only [hst, lift, bind_ok, touched] at h ⊢
  all_goals first
    | (obtain ⟨⟨t, back⟩, hm, h⟩ := bind_eq_ok h
       obtain ⟨_, ht, hback⟩ := index_mut_ok hm
       simp only at ht hback
       subst ht hback
       cases Result.ok_injective h
       exact ⟨rfl, by simp [notified, setState]⟩)
    | (cases Result.ok_injective h
       exact ⟨rfl, by simp⟩)

/-- The program follows the model: where the model returns an effect and a
table, the program leaves that table and that effect in memory. -/
theorem sim (s : State) (tasks : Slice Task) (receiver : Usize) (bits : U32)
    (r : kernel.Effect × Slice Task)
    (hlen : tasks.val.length = 2)
    (ha2 : (s.get 12#5).toNat = receiver.val) (ha3 : s.get 13#5 = bits.bv)
    (htable : TableAt s (s.get 11#5) tasks.val)
    (hot : Apart (s.get 10#5) 12 (s.get 11#5) 160)
    (h : kernel.set tasks receiver bits = ok r) :
    ∃ t, denote [(s.get 11#5, 160), (s.get 10#5, 12)] code s = ok t ∧
      TableAt t (s.get 11#5) r.2.val ∧ EffectAt t (s.get 10#5) r.1 ∧
      ∀ q, q ∉ wrote → t.reg q = s.reg q := by
  obtain ⟨hi, heff, htasks⟩ := model tasks receiver bits r h
  have hafter := hot.after
  have hbefore := hot.before
  rw [heff, htasks]
  obtain hr | hr : receiver.val = 0 ∨ receiver.val = 1 := by omega
  · have h12 : s.get 12#5 = 0#32 := by apply BitVec.eq_of_toNat_eq; simp [ha2, hr]
    obtain ⟨t, ht, htask, heffect, hmem, hreg⟩ := one_task s (s.get 11#5) tasks.val[receiver.val] receiver bits
      (by simp [h12]) (by simp) ha2 ha3 (by simpa [hr] using htable 0 (by omega)) hot
    refine ⟨t, ht, ?_, heffect, hreg⟩
    intro i hi'
    simp only [List.length_set] at hi'
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simpa [hr] using htask
    · simp only [hr, List.getElem_set_ne (show 0 ≠ 1 by decide)]
      exact (htable 1 (by omega)).kept hmem ⟨by bv_omega, by bv_omega⟩ ⟨by bv_omega, by bv_omega⟩
  · have h12 : s.get 12#5 = 1#32 := by apply BitVec.eq_of_toNat_eq; simp [ha2, hr]
    obtain ⟨t, ht, htask, heffect, hmem, hreg⟩ := one_task s (s.get 11#5 + 80#32) tasks.val[receiver.val]
      receiver bits (by rw [h12]; bv_omega) (by bv_omega) ha2 ha3 (by simpa [hr] using htable 1 (by omega)) hot
    refine ⟨t, ht, ?_, heffect, hreg⟩
    intro i hi'
    simp only [List.length_set] at hi'
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp only [hr, List.getElem_set_ne (show 1 ≠ 0 by decide)]
      exact (htable 0 (by omega)).kept hmem ⟨by bv_omega, by bv_omega⟩ ⟨by bv_omega, by bv_omega⟩
    · simpa [hr] using htask

#print axioms sim

/-- The whole function: the code, and the return. -/
def program : List Instr := compile code ++ [.jalr 0#5 1#5 0]

def image : Array (BitVec 8) := bytes program

#eval (program.length, image.size)

theorem decodes : ∀ k (h : k < program.length), decodeAt image (4 * k) = some (program[k], 4#32) := by
  decide +kernel

theorem EffectAt.jump {t : State} {a p : Word} {e : kernel.Effect} (h : EffectAt t a e) :
    EffectAt (t.jump p) a e := by
  cases e <;> simp_all [EffectAt]

/-- Where these bytes are in memory, apart from a table of two tasks and
from the place for the effect, and the machine is at the first of them
with that place in `a0`, the table in `a1`, a task in `a2` and bits in
`a3`: if the model returns an effect and a table, the machine comes to the
address in `ra` with that table and that effect in memory, and has changed
no other memory and no register but three temporary ones. -/
theorem set_bytes (s : State) (base : Word) (tasks : Slice Task) (receiver : Usize) (bits : U32)
    (r : kernel.Effect × Slice Task)
    (hload : Loaded s.mem base image) (hpc : s.pc = base)
    (hlen : tasks.val.length = 2)
    (ha2 : (s.get 12#5).toNat = receiver.val) (ha3 : s.get 13#5 = bits.bv)
    (htable : TableAt s (s.get 11#5) tasks.val)
    (hct : Apart base 84 (s.get 11#5) 160) (hco : Apart base 84 (s.get 10#5) 12)
    (hot : Apart (s.get 10#5) 12 (s.get 11#5) 160)
    (h : kernel.set tasks receiver bits = ok r) :
    Leads s fun u => u.pc = s.get 1#5 &&& ~~~1#32 ∧
      TableAt u (s.get 11#5) r.2.val ∧ EffectAt u (s.get 10#5) r.1 ∧
      (∀ x, 160 ≤ (x - s.get 11#5).toNat → 12 ≤ (x - s.get 10#5).toNat → u.mem x = s.mem x) ∧
      ∀ q, q ∉ wrote → u.reg q = s.reg q := by
  have hsize : image.size = 84 := by decide +kernel
  have hat : Code [(s.get 11#5, 160), (s.get 10#5, 12)] s.mem base program := by
    refine Code.of_loaded hload (by decide +kernel) decodes fun i hi a ha => ?_
    rw [hsize] at hi
    have h1 := hct.after; have h2 := hct.before; have h3 := hco.after; have h4 := hco.before
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    obtain rfl | rfl := ha
    · show 160 ≤ _; clear * - hi h1 h2; bv_omega
    · show 12 ≤ _; clear * - hi h3 h4; bv_omega
  obtain ⟨t, ht, htab, heff, hframe⟩ := sim s tasks receiver bits r hlen ha2 ha3 htable hot h
  obtain ⟨hmem, hleads⟩ := (compile_correct [(s.get 11#5, 160), (s.get 10#5, 12)] code s base (by decide +kernel) hat.left).of_ok ht
  have hs : s.jump base = s := by cases s; cases hpc; rfl
  rw [hs] at hleads
  refine hleads.then fun u hu => ?_
  subst hu
  have hfetch := hat t.mem hmem (compile code).length (by decide +kernel)
    (t.jump (base + MC.Gen.far (compile code).length)) (by simp) (by simp)
  have h1' : t.get 1#5 = s.get 1#5 := by
    simp only [State.get]; rw [hframe 1#5 (by decide)]
  refine Leads.step (by simp only [step, hfetch, Option.map_some]; rfl) (Leads.here ?_)
  have hlast : program[(compile code).length]'(by decide +kernel) = .jalr 0#5 1#5 0 := by decide +kernel
  simp only [hlast, exec, State.jump_get, h1', BitVec.reduceSignExtend, BitVec.add_zero, State.set_zero,
    State.jump_jump, State.jump_pc, State.jump_mem, State.jump_reg, true_and]
  refine ⟨htab.of_mem (by simp), EffectAt.jump heff, fun x h1 h2 => hmem x fun a ha => ?_, hframe⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  obtain rfl | rfl := ha
  · exact h1
  · exact h2

#print axioms set_bytes

end MC.Gen.Set
