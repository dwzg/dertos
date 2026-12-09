"""compare.py <name> <Name> [<program>]: the decoder of the Lean machine
against the disassembler."""
import glob, subprocess, sys, os, re
E = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
name, Name = sys.argv[1], sys.argv[2]
reg = "zero ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6".split()
def sx(v, bits): return v - (1 << bits) if v >> (bits - 1) else v
def show(instr, c):
    f = instr.replace("(", " ").replace(")", " ").split()
    kind = f[0].split(".")[-1]
    num = lambda x: (int(x.split("#")[0], 16), int(x.split("#")[1]))
    if kind in ("lui", "auipc"): return f"{kind} {reg[num(f[1])[0]]},0x{num(f[2])[0]:x}"
    if kind == "imm":
        v, b = num(f[4]); return f"{f[1].split('.')[-1]} {reg[num(f[2])[0]]},{reg[num(f[3])[0]]},{sx(v, b)}"
    if kind == "shift": return f"{f[1].split('.')[-1]} {reg[num(f[2])[0]]},{reg[num(f[3])[0]]},0x{num(f[4])[0]:x}"
    if kind == "mul": return f"mul {reg[num(f[1])[0]]},{reg[num(f[2])[0]]},{reg[num(f[3])[0]]}"
    if kind == "op": return f"{f[1].split('.')[-1]} {reg[num(f[2])[0]]},{reg[num(f[3])[0]]},{reg[num(f[4])[0]]}"
    if kind in ("lw", "lbu", "lh"): v, b = num(f[3]); return f"{kind} {reg[num(f[1])[0]]},{sx(v, b)}({reg[num(f[2])[0]]})"
    if kind in ("sw", "sb", "sh"): v, b = num(f[3]); return f"{kind} {reg[num(f[2])[0]]},{sx(v, b)}({reg[num(f[1])[0]]})"
    if kind == "jal": v, b = num(f[2]); return f"jal {reg[num(f[1])[0]]},{c + sx(v, b):x}"
    if kind == "branch":
        v, b = num(f[4]); return f"b{f[1].split('.')[-1]} {reg[num(f[2])[0]]},{reg[num(f[3])[0]]},{c + sx(v, b):x}"
    if kind == "jalr": v, b = num(f[3]); return f"jalr {reg[num(f[1])[0]]},{sx(v, b)}({reg[num(f[2])[0]]})"
ours = {}
entry = None
# The lemmas of a long function are in a file for each of its pieces.
files = [f"{E}/lean/MC/Image/{Name}.lean"] + sorted(glob.glob(f"{E}/lean/MC/Image/{Name}/*.lean"))
for l in (l for file in files for l in open(file)):
    m = re.match(r"theorem step_(\d+) .*hpc : s.pc = 0x([0-9a-f]+)#32", l)
    if m: addr = int(m.group(2), 16)
    m = re.match(r"\s+step s = some \(exec \((.*)\) (\d)#32 s\)", l)
    if m: ours[addr] = show(m.group(1), addr)
elf = sys.argv[3] if len(sys.argv) > 3 else f"{E}/img/{name}.elf"
dis = subprocess.run(["riscv64-elf-objdump", "-d", "-M", "no-aliases,numeric=no", elf], capture_output=True, text=True).stdout
bad = 0
for l in dis.splitlines():
    m = re.match(r"\s*([0-9a-f]+):\s+[0-9a-f]+\s+(\S+)\s*(\S*)", l)
    if not m or int(m.group(1), 16) not in ours: continue
    mn, args = m.group(2), m.group(3)
    mn = {"c.jr": "jalr", "c.li": "addi", "c.bnez": "bne", "c.beqz": "beq", "c.mv": "add", "c.j": "jal",
          "c.addi16sp": "addi", "c.addi4spn": "addi", "c.swsp": "sw", "c.lwsp": "lw"}.get(mn, mn.replace("c.", ""))
    o = ours[int(m.group(1), 16)]
    theirs = f"{mn} {args}"
    # the disassembler prints compressed forms with fewer operands
    a, b = o.split(" ", 1)[1].split(","), args.split(",")
    same = a == b or (len(b) == len(a) - 1 and (a[1:] == b or [a[0]] + a[2:] == b)) or (mn == "jalr" and a[1].startswith("0(") and a[1][2:-1] == b[0])
    if o.split()[0] != mn or not same:
        bad += 1; print(f"  differ at {m.group(1)}: ours `{o}`, disassembler `{theirs}`")
print(f"{name}: {len(ours)} instructions compared, {bad} differ")
