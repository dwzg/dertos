import MC.Proof.Rust
import MC.Image.ClangC
import MC.Image.ClangCpp

/-!
# `clang` made the same bytes of the C and of the C++ version

So the theorem about the Rust image is the theorem about these two.
-/

open MC DeRTOS.Spec

namespace MC.Proof

theorem clangC_is_rust : Image.ClangC.code = Image.Rust.code ∧ Image.ClangC.entry = Image.Rust.entry := by
  decide

theorem clangCpp_is_rust :
    Image.ClangCpp.code = Image.Rust.code ∧ Image.ClangCpp.entry = Image.Rust.entry := by
  decide

theorem ClangC.checksum_with (s : State) (sum : Word) (byte : BitVec 8)
    (hload : Loaded s.mem Image.ClangC.entry Image.ClangC.code) (hpc : s.pc = Image.ClangC.entry)
    (ha0 : s.get 10#5 = sum) (ha1 : s.get 11#5 = byte.setWidth 32) :
    ∃ s', run 63 s = some s' ∧ s'.pc = s.get 1#5 &&& ~~~1#32 ∧ s'.get 10#5 = sumWith sum byte ∧
      s'.mem = s.mem ∧ ∀ r, kept r → s'.get r = s.get r := by
  rw [clangC_is_rust.1, clangC_is_rust.2] at hload
  exact Rust.checksum_with s sum byte hload (clangC_is_rust.2 ▸ hpc) ha0 ha1

theorem ClangCpp.checksum_with (s : State) (sum : Word) (byte : BitVec 8)
    (hload : Loaded s.mem Image.ClangCpp.entry Image.ClangCpp.code)
    (hpc : s.pc = Image.ClangCpp.entry)
    (ha0 : s.get 10#5 = sum) (ha1 : s.get 11#5 = byte.setWidth 32) :
    ∃ s', run 63 s = some s' ∧ s'.pc = s.get 1#5 &&& ~~~1#32 ∧ s'.get 10#5 = sumWith sum byte ∧
      s'.mem = s.mem ∧ ∀ r, kept r → s'.get r = s.get r := by
  rw [clangCpp_is_rust.1, clangCpp_is_rust.2] at hload
  exact Rust.checksum_with s sum byte hload (clangCpp_is_rust.2 ▸ hpc) ha0 ha1

open Aeneas Aeneas.Std dertos_core in
/-- The Rust image against the model that Aeneas made of the Rust source:
the model returns a value, and the bytes leave that value in `a0`. -/
theorem Rust.agrees_with_model (s : State) (sum : U32) (byte : U8)
    (hload : Loaded s.mem Image.Rust.entry Image.Rust.code) (hpc : s.pc = Image.Rust.entry)
    (ha0 : s.get 10#5 = sum.bv) (ha1 : s.get 11#5 = byte.bv.setWidth 32) :
    checksum.with sum byte ⦃ r => ∃ s', run 63 s = some s' ∧ s'.get 10#5 = r.bv ⦄ := by
  obtain ⟨s', hrun, -, h10, -, -⟩ := Rust.checksum_with s sum.bv byte.bv hload hpc ha0 ha1
  exact WP.spec_mono (DeRTOS.Proofs.with_spec sum byte) fun r hr => ⟨s', hrun, by rw [h10, hr]⟩

end MC.Proof

#print axioms MC.Proof.ClangC.checksum_with
#print axioms MC.Proof.Rust.agrees_with_model
