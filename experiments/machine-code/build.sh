#!/bin/sh
# Compiles the function five times, links each result at a fixed address and
# writes the bytes as Lean data, with a checked lemma for every instruction.
# Needs: the Rust toolchain of the repository, riscv64-elf-gcc, clang with
# the RISC-V back end (CLANG, default Homebrew's), and Lean as for proofs/.
set -e
cd "$(dirname "$0")"
CLANG=${CLANG:-/opt/homebrew/opt/llvm/bin}
ARCH="-march=rv32imac -mabi=ilp32 -Os -ffreestanding"
CXX="-fno-exceptions -fno-rtti -std=c++20"
mkdir -p img
(cd rust && cargo build --release)
riscv64-elf-gcc $ARCH -c c/checksum.c -o img/gcc-c.o
riscv64-elf-g++ $ARCH $CXX -c cpp/checksum.cpp -o img/gcc-cpp.o
"$CLANG/clang" --target=riscv32-unknown-elf $ARCH -c c/checksum.c -o img/clang-c.o
"$CLANG/clang++" --target=riscv32-unknown-elf $ARCH $CXX -c cpp/checksum.cpp -o img/clang-cpp.o
link() { riscv64-elf-ld -m elf32lriscv --gc-sections -T link.ld -o "img/$1.elf" "$2"; }
link rust rust/target/riscv32imac-unknown-none-elf/release/libleaf.a
for name in gcc-c gcc-cpp clang-c clang-cpp; do link $name img/$name.o; done
./check.sh MC/Machine
./check.sh MC/Rv32
python3 tools/image.py rust Rust
python3 tools/image.py clang-c ClangC
python3 tools/image.py clang-cpp ClangCpp
python3 tools/image.py gcc-cpp GccCpp
python3 tools/image.py gcc-c GccC
for pair in "rust Rust" "gcc-cpp GccCpp" "gcc-c GccC"; do python3 tools/compare.py $pair; done
# The function that contains the checksum in a real kernel image, if built.
KERNEL=../../target/riscv32imac-unknown-none-elf/release/check
if [ -f "$KERNEL" ]; then
  python3 tools/image.py kernel-check Kernel "$KERNEL" images_intact
  python3 tools/compare.py kernel-check Kernel "$KERNEL"
  # Two functions of the proven core that stand on their own in that image,
  # and one that the compiler brought.
  python3 tools/image.py kernel-set KernelSet "$KERNEL" 6kernel3set
  python3 tools/compare.py kernel-set KernelSet "$KERNEL"
  python3 tools/image.py kernel-fault KernelFault "$KERNEL" 6kernel5fault
  python3 tools/compare.py kernel-fault KernelFault "$KERNEL"
  python3 tools/image.py kernel-memset KernelMemset "$KERNEL" memset
  python3 tools/compare.py kernel-memset KernelMemset "$KERNEL"
  # A function of the kernel outside the core, which calls it.
  python3 tools/image.py kernel-started KernelStarted "$KERNEL" dertos_kernel7started
  python3 tools/compare.py kernel-started KernelStarted "$KERNEL"
  # Two more that the compiler brought; `memcpy` is two functions, one after the other:
  # `memcpy` and `compiler_builtins::mem::memcpy`, which `emcpy` finds both of.
  python3 tools/image.py kernel-memcmp KernelMemcmp "$KERNEL" memcmp
  python3 tools/compare.py kernel-memcmp KernelMemcmp "$KERNEL"
  python3 tools/image.py kernel-memcpy KernelMemcpy "$KERNEL" emcpy
  python3 tools/compare.py kernel-memcpy KernelMemcpy "$KERNEL"
  # A function of the kernel with a frame of its own, which calls both.
  python3 tools/image.py kernel-get KernelGet "$KERNEL" 7ContextE3get
  python3 tools/compare.py kernel-get KernelGet "$KERNEL"
  # A function that calls it, and then `memcpy` or the board's `halt`.
  python3 tools/image.py kernel-saved KernelSaved "$KERNEL" 5savedCs
  python3 tools/compare.py kernel-saved KernelSaved "$KERNEL"
  # A function without a loop that the kernel entry calls in a loop.
  python3 tools/image.py kernel-new KernelNew "$KERNEL" 4Kept3new
  python3 tools/compare.py kernel-new KernelNew "$KERNEL"
  # One that the entry calls between its loops: it returns, or calls the board's `halt`.
  python3 tools/image.py kernel-read KernelRead "$KERNEL" 4readyE
  python3 tools/compare.py kernel-read KernelRead "$KERNEL"
  # The whole kernel entry, cut into pieces, and what a tool proves of
  # its loops without a person.
  python3 tools/image.py kernel-trap KernelTrap "$KERNEL" dertos_trap
  python3 tools/compare.py kernel-trap KernelTrap "$KERNEL"
  python3 tools/loops.py "$KERNEL" dertos_trap KernelTrap
  # The loops of the core in it that compute what the model's loops
  # compute, found by trying; and the same for the kernel of another
  # system, where the compiler put them elsewhere.
  python3 tools/hints.py "$KERNEL" dertos_trap img/check.md > /dev/null
  python3 tools/find.py KernelTrap "$KERNEL" img/check.json
  # The same from the straight code before each loop, against the
  # model's function.
  python3 tools/enter.py KernelTrap "$KERNEL"
  # One stretch after another, against a function of the model that
  # calls several functions with a loop.
  python3 tools/chain.py KernelTrap "$KERNEL" idle.rest due=none
  python3 tools/chain.py KernelTrap "$KERNEL" idle.rest "due=some «at»"
  # A stretch that stores, and the stretches that read its table.
  python3 tools/straight.py KernelTrap "$KERNEL" kernel.decide timer.wake_expired timer.next_deadline
  OTHER=../../target/riscv32imac-unknown-none-elf/release/ipc
  python3 tools/image.py ipc-trap IpcTrap "$OTHER" dertos_trap
  python3 tools/compare.py ipc-trap IpcTrap "$OTHER"
  python3 tools/hints.py "$OTHER" dertos_trap img/ipc.md > /dev/null
  python3 tools/find.py IpcTrap "$OTHER" img/ipc.json
  python3 tools/enter.py IpcTrap "$OTHER"
  python3 tools/chain.py IpcTrap "$OTHER" idle.rest due=none
  python3 tools/chain.py IpcTrap "$OTHER" idle.rest "due=some «at»"
  # A function with a loop that the compiler left as a function in this
  # kernel: its loop, the code before it, its return, and every call of it
  # in the entry, each call in the form of a stretch.
  URGENT=dertos_core5sched11most_urgent
  python3 tools/image.py ipc-urgent IpcUrgent "$OTHER" $URGENT
  python3 tools/compare.py ipc-urgent IpcUrgent "$OTHER"
  python3 tools/hints.py "$OTHER" $URGENT img/ipc-urgent.md > /dev/null
  MC_SYMBOL=$URGENT python3 tools/find.py IpcUrgent "$OTHER" img/ipc-urgent.json
  MC_SYMBOL=$URGENT python3 tools/enter.py IpcUrgent "$OTHER"
  python3 tools/call.py IpcTrap "$OTHER" IpcUrgent $URGENT Most_urgent
  # The same three calls as in the first kernel; one of them is that call.
  python3 tools/straight.py IpcTrap "$OTHER" kernel.decide timer.wake_expired timer.next_deadline
  # A function with a frame of its own and five loops, which the compiler
  # left as a function in the kernel of a third system: its loops and the
  # code before each.
  SELF=../../target/riscv32imac-unknown-none-elf/release/selftest
  REST=dertos_core4idle4rest
  python3 tools/image.py selftest-rest SelftestRest "$SELF" $REST
  python3 tools/compare.py selftest-rest SelftestRest "$SELF"
  python3 tools/hints.py "$SELF" $REST img/selftest-rest.md > /dev/null
  MC_SYMBOL=$REST python3 tools/find.py SelftestRest "$SELF" img/selftest-rest.json
  MC_SYMBOL=$REST python3 tools/enter.py SelftestRest "$SELF"
  # The function from its first instruction to its return, both arms.
  MC_SYMBOL=$REST python3 tools/whole.py SelftestRest "$SELF" idle.rest due=none
  MC_SYMBOL=$REST python3 tools/whole.py SelftestRest "$SELF" idle.rest "due=some «at»"
  # A function of the core that calls another: the run-time check of the
  # kernel's state, whose last step asks for the most urgent task. The
  # function it calls, then its own loops, the call, and the whole function
  # with the callee's theorem used at the call.
  URGENT=dertos_core5sched11most_urgent
  python3 tools/image.py selftest-urgent SelftestUrgent "$SELF" $URGENT
  python3 tools/compare.py selftest-urgent SelftestUrgent "$SELF"
  python3 tools/hints.py "$SELF" $URGENT img/selftest-urgent.md > /dev/null
  MC_SYMBOL=$URGENT python3 tools/find.py SelftestUrgent "$SELF" img/selftest-urgent.json
  MC_SYMBOL=$URGENT python3 tools/enter.py SelftestUrgent "$SELF"
  CONSISTENT=dertos_core6kernel10consistent
  python3 tools/image.py selftest-consistent SelftestConsistent "$SELF" $CONSISTENT
  python3 tools/compare.py selftest-consistent SelftestConsistent "$SELF"
  python3 tools/hints.py "$SELF" $CONSISTENT img/selftest-consistent.md > /dev/null
  MC_SYMBOL=$CONSISTENT python3 tools/find.py SelftestConsistent "$SELF" img/selftest-consistent.json
  MC_SYMBOL=$CONSISTENT python3 tools/enter.py SelftestConsistent "$SELF"
  MC_SYMBOL=$CONSISTENT python3 tools/call.py SelftestConsistent "$SELF" SelftestUrgent $URGENT Most_urgent
  MC_SYMBOL=$CONSISTENT python3 tools/whole.py SelftestConsistent "$SELF" kernel.consistent current=none
  MC_SYMBOL=$CONSISTENT python3 tools/whole.py SelftestConsistent "$SELF" kernel.consistent "current=some tid"
  # The same check where the compiler put it into the kernel's entry of the
  # first two systems: from its first stretch to where the entry goes on,
  # which its result decides (on, or to the halt).
  python3 tools/whole.py KernelTrap "$KERNEL" kernel.consistent current=none
  python3 tools/whole.py KernelTrap "$KERNEL" kernel.consistent "current=some tid"
  python3 tools/whole.py IpcTrap "$OTHER" kernel.consistent current=none
  python3 tools/whole.py IpcTrap "$OTHER" kernel.consistent "current=some tid"
  # And from where the entry reads the check's arguments, which it keeps
  # twice: `read<u64>` of the second system as an image of its own, then
  # the read, and the check joined with it in both systems.
  python3 tools/image.py ipc-read IpcRead "$OTHER" 4readyE
  python3 tools/compare.py ipc-read IpcRead "$OTHER"
  python3 tools/reads.py KernelTrap "$KERNEL" kernel.consistent KernelRead
  python3 tools/reads.py IpcTrap "$OTHER" kernel.consistent IpcRead
  # The proofs written by hand for functions of the first kernel, moved to the
  # same functions in the second, where `memcpy` and `memcmp` lie elsewhere; and
  # with them the loops of the second kernel's entry, among them those that call.
  python3 tools/image.py ipc-check IpcCheck "$OTHER" images_intact
  python3 tools/compare.py ipc-check IpcCheck "$OTHER"
  python3 tools/image.py ipc-memcmp IpcMemcmp "$OTHER" memcmp
  python3 tools/compare.py ipc-memcmp IpcMemcmp "$OTHER"
  python3 tools/image.py ipc-memcpy IpcMemcpy "$OTHER" emcpy
  python3 tools/compare.py ipc-memcpy IpcMemcpy "$OTHER"
  python3 tools/image.py ipc-get IpcGet "$OTHER" 7ContextE3get
  python3 tools/compare.py ipc-get IpcGet "$OTHER"
  python3 tools/image.py ipc-new IpcNew "$OTHER" 4Kept3new
  python3 tools/compare.py ipc-new IpcNew "$OTHER"
  python3 tools/moved.py Kernel=IpcCheck KernelMemcmp=IpcMemcmp KernelMemcpy=IpcMemcpy KernelGet=IpcGet \
    KernelCalls=IpcCalls KernelNew=IpcNew KernelRead=IpcRead
  python3 tools/loops.py "$OTHER" dertos_trap IpcTrap
  # What the entry does after the check: from where the reads' theorem
  # leaves it to the end of the inlined `check`, through `memcpy`, a read,
  # `images_intact` and a loop that calls; joined with the reads' theorem
  # where that keeps the memory.
  python3 tools/onward.py KernelTrap "$KERNEL" KernelRead check
  python3 tools/onward.py IpcTrap "$OTHER" IpcRead check
  # From the end of `check` to where the guard of the entry's `match` has
  # decided: the registers of the task that ran saved, and the stack test of
  # the core, joined with its specification, in both systems.
  python3 tools/guard.py KernelTrap "$KERNEL" config.stack_holds
  python3 tools/guard.py IpcTrap "$OTHER" config.stack_holds
  # And joined with the theorem before it, from the reads of the check's
  # arguments to where the guard has decided.
  python3 tools/decided.py KernelTrap
  python3 tools/decided.py IpcTrap
fi
