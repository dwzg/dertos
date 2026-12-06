# Trusted base

A proof is only as good as what it rests on. This is everything DeRTOS
trusts rather than proves, and what limits the risk in each case.

| Trusted | Why it matters | What limits the risk |
|---|---|---|
| Lean 4 proof kernel | Accepts or rejects every proof | Small, widely scrutinised; axiom audit in every build |
| Charon and Aeneas | The proofs are about their translation of the Rust code, not the Rust code itself | Pinned commit; the generated Lean is checked in and reviewable; host tests exercise the same functions |
| The specifications in `proofs/DeRTOS/Spec/` | A proof against a wrong specification proves the wrong thing | Kept short and free of implementation detail; traced to requirements |
| `rustc` and LLVM | Compile the proven source to machine code | Pinned version; tests on three architectures; overflow checks kept on in release builds |
| The shell (unsafe Rust and assembly) | Executes the core's decisions | Kept minimal and free of decisions; pure computations moved out of it and model-checked; the same scenario must give the same trace on three architectures, and is shown to fail when a register is mishandled |
| Kani and CBMC | Their verdict on the shell is accepted | Used alongside tests, not instead of them |
| The build-time configuration generator | Produces the static tables | Does not exist yet. Phase 2: validator in the core, proven, run at boot |
| Hardware and its documentation | The shell is written against the manuals | Real boards from Phase 4 |
| QEMU | Until there is a real board, it stands in for the hardware in every test of the shell | Three machine models of two unrelated architectures would have to be wrong in the same way |

Assumptions made inside proofs are listed in `assumptions.md`.
