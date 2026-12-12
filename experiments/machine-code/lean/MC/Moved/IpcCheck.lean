import MC.Image.IpcCheck

/-! Moved by `tools/moved.py` from `MC/Proof/Kernel.lean` to the bytes of `IpcCheck`. -/

/-!
# The bytes of `images_intact` in a kernel image

The function of the kernel that says whether every code region of a system
holds an intact image (ADR 0022), as the compiler left it in the kernel of
the system `check` for RISC-V: 93 instructions, with `checksum::with` of
the proven core inlined. The theorem is `images_intact`, at the end.

In order: what the code computes; the loops over the bits of a byte, the
bytes of an image and the image, each by induction; what holds from one
region to the next; the code for one region, as one walk through it; all
regions; the function.

Nothing is said about a stretch of code without a loop: `walk` runs it
(`MC/Rv32.lean`). A loop is stated with the state that it leaves, written
out, so that the walk goes on from there. What is written by hand is what
holds each time round a loop, and the statement at the end.
-/

open MC MC.Image.IpcCheck DeRTOS.Spec

namespace MC.Proof.IpcCheck

/-! ## What the code computes -/

/-- The loop body of the compiled code is the division step of the
specification, without its branch. -/
theorem shift_branchless (x : Word) :
    x >>> 1 ^^^ (x <<< 31).sshiftRight 31 &&& 2197175160#32 = shift x := by
  unfold shift polynomial
  grind

/-- The division with one more byte taken in. The code keeps the rest of
the division from byte to byte; the checksum is that rest inverted, and
`sumWith` inverts twice for every byte. -/
def feed (rest : Word) (byte : BitVec 8) : Word := shift^[8] (rest ^^^ byte.zeroExtend 32)

theorem inverted_twice (x : Word) : x ^^^ 4294967295#32 ^^^ 4294967295#32 = x := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem feed_inverted (sum : Word) (byte : BitVec 8) :
    feed (sum ^^^ 4294967295#32) byte ^^^ 4294967295#32 = sumWith sum byte := by
  have : BitVec.allOnes 32 = 4294967295#32 := by decide
  simp only [feed, sumWith, this]

theorem fold_inverted (bytes : List (BitVec 8)) (sum : Word) :
    bytes.foldl feed (sum ^^^ 4294967295#32) ^^^ 4294967295#32 = bytes.foldl sumWith sum := by
  induction bytes generalizing sum with
  | nil => exact inverted_twice sum
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rw [← ih (sumWith sum b), ← feed_inverted, inverted_twice]

/-- The `n` bytes of memory from `a` on. -/
def bytesAt (m : Word → BitVec 8) (a : Word) (n : Nat) : List (BitVec 8) :=
  (List.range n).map fun j => m (a + BitVec.ofNat 32 j)

/-! ## The loops over the bits and over the bytes -/

/-- The innermost loop: `n + 1` division steps are left. -/
theorem bits (n : Nat) : ∀ t : State, Loaded t.mem entry code → t.pc = 0x80004222#32 →
    t.get 15#5 = 2197175160#32 → t.get 8#5 = BitVec.ofNat 32 (n + 1) → n < 8 →
    Leads t fun u => ∃ j, u =
      (((t.set 8#5 0#32).set 11#5 j).set 12#5 (shift^[n + 1] (t.get 12#5))).jump 0x80004232#32 := by
  induction n with
  | zero =>
    intro t hload hpc h15 h8 _
    simp only [Nat.zero_add] at h8
    walk_to 0x80004232#32
    arrive
    exact ⟨_, by rw [shift_branchless]; rfl⟩
  | succ n ih =>
    intro t hload hpc h15 h8 hn
    mstep
    walk_to 0x80004222#32
    refine Leads.then (ih _ (by is_loaded) (by tidy) (by tidy) (by tidy; bv_omega) (by omega)) ?_
    rintro u ⟨j, rfl⟩
    arrive
    tidy
    exact ⟨_, by rw [shift_branchless, ← Function.iterate_succ_apply]⟩

/-- One byte of the image: taken in, divided eight times, and on to the
next, or out of the loop after the last. -/
theorem byte (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x80004216#32)
    (h15 : t.get 15#5 = 2197175160#32) :
    Leads t fun u => ∃ j, u = ((((t.set 8#5 0#32).set 11#5 j).set 12#5
        (feed (t.get 12#5) (t.mem (t.get 14#5 + t.get 31#5)))).set 14#5 (t.get 14#5 + 1#32)).jump
      (if t.get 14#5 + 1#32 = t.get 13#5 then 0x80004238#32 else 0x80004216#32) := by
  walk_to 0x80004222#32
  refine Leads.then (bits 7 _ (by is_loaded) (by tidy) (by tidy) (by tidy) (by omega)) ?_
  rintro u ⟨j, rfl⟩
  tidy
  walk
  arrive
  exact ⟨j, (apply_ite _ _ _ _).symm⟩

/-- The loop over the bytes of the image: byte `i` is next, and `k` more
come after it. -/
theorem bytes (k : Nat) : ∀ (t : State) (i : Nat), Loaded t.mem entry code →
    t.pc = 0x80004216#32 → t.get 15#5 = 2197175160#32 → t.get 14#5 = BitVec.ofNat 32 i →
    t.get 13#5 = BitVec.ofNat 32 (i + k + 1) → i + k + 1 < 2 ^ 32 →
    Leads t fun u => ∃ j8 j11, u = ((((t.set 8#5 j8).set 11#5 j11).set 12#5
        (((List.range' i (k + 1)).map fun j => t.mem (BitVec.ofNat 32 j + t.get 31#5)).foldl feed
          (t.get 12#5))).set 14#5 (t.get 13#5)).jump 0x80004238#32 := by
  induction k with
  | zero =>
    intro t i hload hpc h15 h14 h13 hb
    have hlast : t.get 14#5 + 1#32 = t.get 13#5 := by rw [h14, h13]; bv_omega
    refine Leads.then (byte t hload hpc h15) ?_
    rintro u ⟨j, rfl⟩
    refine Leads.here ⟨0#32, j, ?_⟩
    rw [taken _ _ hlast, hlast, h14]
    simp only [Nat.zero_add, List.range'_one, List.map_cons, List.map_nil, List.foldl_cons,
      List.foldl_nil]
  | succ k ih =>
    intro t i hload hpc h15 h14 h13 hb
    have hmore : ¬t.get 14#5 + 1#32 = t.get 13#5 := by rw [h14, h13]; bv_omega
    refine Leads.then (byte t hload hpc h15) ?_
    rintro u ⟨j, rfl⟩
    rw [passed _ _ hmore]
    refine Leads.then (ih _ (i + 1) (by is_loaded) (by tidy) (by tidy) (by tidy; bv_omega)
      (by tidy; congr 1; omega) (by omega)) ?_
    rintro u ⟨j8, j11, rfl⟩
    refine Leads.here ⟨j8, j11, ?_⟩
    tidy
    rw [(List.range'_succ : List.range' i (k + 1 + 1) = i :: List.range' (i + 1) (k + 1))]
    simp only [List.map_cons, List.foldl_cons]

/-- From the count of bytes in `a3` to the checksum of that many bytes of
the image at `t6`. -/
theorem image (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x80004210#32)
    (h15 : t.get 15#5 = 2197175160#32) :
    Leads t fun u => ∃ j8 j11 j14, u = ((((t.set 8#5 j8).set 11#5 j11).set 12#5
        (checksum (bytesAt t.mem (t.get 31#5) (t.get 13#5).toNat))).set 14#5 j14).jump
      0x80004240#32 := by
  by_cases h13 : t.get 13#5 = 0#32
  · walk_to 0x80004240#32
    arrive
    refine ⟨t.get 8#5, t.get 11#5, t.get 14#5, ?_⟩
    rw [State.set_same t 8#5 _ rfl, State.set_same t 11#5 _ rfl, State.set_same _ 14#5 _ (by tidy),
      h13]
    rfl
  · have hk : (t.get 13#5).toNat - 1 + 1 = (t.get 13#5).toNat := by bv_omega
    walk_to 0x80004216#32
    refine Leads.then (bytes ((t.get 13#5).toNat - 1) _ 0 (by is_loaded) (by tidy) (by tidy)
      (by tidy) (by tidy; bv_omega) (by omega)) ?_
    rintro u ⟨j8, j11, rfl⟩
    tidy
    walk_to 0x80004240#32
    arrive
    refine ⟨j8, j11, t.get 13#5, ?_⟩
    have h := fold_inverted (bytesAt t.mem (t.get 31#5) (t.get 13#5).toNat) 0#32
    rw [BitVec.zero_xor] at h
    rw [checksum, ← h, bytesAt, List.range_eq_range']

/-! ## What holds from one region to the next -/

/-- The registers that the code for one region uses for itself. -/
abbrev scratch (q : Reg) : Prop :=
  q = 8#5 ∨ q = 11#5 ∨ q = 12#5 ∨ q = 13#5 ∨ q = 14#5 ∨ q = 28#5 ∨ q = 29#5 ∨ q = 30#5 ∨ q = 31#5

/-- What the loop over the regions relies on at every region: the code is
loaded and clear of the frame, and six registers hold what the entry put
there. -/
structure Ready (t : State) : Prop where
  loaded : Loaded t.mem entry code
  clear : Clear (t.get 2#5) entry code.size
  t1 : t.get 6#5 = 2#32
  a6 : t.get 16#5 = 8#32
  a7 : t.get 17#5 = 1#32
  t0 : t.get 5#5 = 3#32
  a5 : t.get 15#5 = 2197175160#32
  s1 : t.get 9#5 = t.get 2#5 + 20#32

theorem Ready.keep {t u : State} (r : Ready t)
    (hregs : ∀ q, ¬scratch q → q ≠ 10#5 → u.get q = t.get q)
    (hmem : ∀ x, 20 ≤ (x - (t.get 2#5 + 4#32)).toNat → u.mem x = t.mem x) : Ready u where
  loaded := fun i hi => by
    rw [hmem _ (by have := r.clear.out i hi; bv_omega), r.loaded i hi]
  clear := by rw [hregs _ (by decide) (by decide)]; exact r.clear
  t1 := by rw [hregs _ (by decide) (by decide), r.t1]
  a6 := by rw [hregs _ (by decide) (by decide), r.a6]
  a7 := by rw [hregs _ (by decide) (by decide), r.a7]
  t0 := by rw [hregs _ (by decide) (by decide), r.t0]
  a5 := by rw [hregs _ (by decide) (by decide), r.a5]
  s1 := by rw [hregs _ (by decide) (by decide), hregs 2#5 (by decide) (by decide), r.s1]

/-- From `t` to `u` only scratch registers have changed, and of the memory
only the 20 bytes of the frame from its fourth on. -/
structure Kept (t u : State) : Prop where
  regs : ∀ q, ¬scratch q → u.get q = t.get q
  mem : ∀ x, 20 ≤ (x - (t.get 2#5 + 4#32)).toNat → u.mem x = t.mem x

theorem bytesAt_congr {m m' : Word → BitVec 8} {a : Word} {n : Nat}
    (h : ∀ j, j < n → m (a + BitVec.ofNat 32 j) = m' (a + BitVec.ofNat 32 j)) :
    bytesAt m a n = bytesAt m' a n :=
  List.map_congr_left fun j hj => h j (List.mem_range.mp hj)

/-! ## One region -/

/-- The memory from `base` with `size` bytes holds an image and its trailer
(ADR 0022; `intact` in `dertos-kernel`): there is room for the two words of
the trailer; the first of them, the length of the image, is at least one
and at most the room before the trailer; and the second is the checksum of
that many bytes from `base` on. -/
def Intact (s : State) (base size : Word) : Prop :=
  ¬size < 8#32 ∧ 0#32 < s.word (base + (size - 8#32)) ∧
    s.word (base + (size - 8#32)) ≤ size - 8#32 ∧
    checksum (bytesAt s.mem base (s.word (base + (size - 8#32))).toNat) =
      s.word (base + (size - 4#32))

/-- A byte outside the 20 bytes of the frame from its fourth on is not one
that the code stores to. -/
theorem frame_store (s : State) (p d x : Word) (b : BitVec 8)
    (hx : 20 ≤ (x - (p + 4#32)).toNat) (hd : (d - 4#32).toNat < 20) :
    (s.store (p + d) b).mem x = s.mem x :=
  State.store_mem_ne _ _ (by bv_omega)

theorem frame_put (s : State) (p d x v : Word)
    (hx : 20 ≤ (x - (p + 4#32)).toNat) (hd : (d - 4#32).toNat + 4 ≤ 20) :
    (s.put (p + d) v).mem x = s.mem x :=
  State.put_mem_ne _ _ (by bv_omega)

/-- From `t` to a state that the code has reached, written out, only
scratch registers and the 20 bytes of the frame have changed. -/
macro "kept" : tactic =>
  `(tactic| (refine ⟨fun q hq => ?_, fun x hx => ?_⟩
             · simp only [scratch, not_or] at hq
               simp only [State.set_get, State.jump_get, State.store_get, State.put_get, hq,
                 ite_false]
             · simp (disch := first | assumption | decide_closed | fail) only [State.set_mem,
                 State.jump_mem, frame_store, frame_put]))

/-- What the code compares at the end, and what an intact image is. `m` is
the memory as the code has left it, and `count` the number of bytes of
which it took the checksum: the length that the trailer names, or the room
before the trailer if that is less. -/
theorem compared (t : State) (m : Word → BitVec 8) (base size count : Word) (hsmall : ¬size < 8#32)
    (hm : ∀ j, j < (size + 4294967288#32).toNat →
      m (base + BitVec.ofNat 32 j) = t.mem (base + BitVec.ofNat 32 j))
    (hcount : count = if t.word (base + (size + 4294967288#32)) < size + 4294967288#32
      then t.word (base + (size + 4294967288#32)) else size + 4294967288#32) :
    ((if checksum (bytesAt m base count.toNat) ^^^ t.word (size + base + 4294967292#32) < 1#32
        then 1#32 else 0#32) &&&
      (if t.word (base + (size + 4294967288#32)) + 4294967295#32 < size + 4294967288#32
        then 1#32 else 0#32) = 0#32) ↔ ¬Intact t base size := by
  have hbytes : bytesAt m base count.toNat = bytesAt t.mem base count.toNat := by
    apply bytesAt_congr
    intro j hj
    apply hm
    rw [hcount] at hj
    split at hj <;> bv_omega
  unfold Intact
  rw [hbytes, show size - 8#32 = size + 4294967288#32 by bv_omega,
    show base + (size - 4#32) = size + base + 4294967292#32 by bv_omega]
  generalize t.word (base + (size + 4294967288#32)) = length at *
  generalize t.word (size + base + 4294967292#32) = sum at *
  generalize size + 4294967288#32 = room at *
  subst hcount
  by_cases hl : length + 4294967295#32 < room
  · have hmin : (if length < room then length else room) = length := by split <;> bv_omega
    have hpos : 0#32 < length := by bv_omega
    have hle : length ≤ room := by bv_omega
    rw [hmin]
    by_cases hc : checksum (bytesAt t.mem base length.toNat) = sum
    · simp [hl, hc, hsmall, hpos, hle]
    · simp [hl, hc, hsmall]
  · have : ¬(0#32 < length ∧ length ≤ room) := by bv_omega
    simp only [hl, ite_false, BitVec.and_zero, true_iff]
    exact fun h => this ⟨h.2.1, h.2.2.1⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
/-- The code for one region, from the state `t` at its first instruction to
the place where the next region is taken or to the place where the answer
becomes no. The region is described by 20 bytes at the address in `a0`:
its base is the word at 8, its size the word at 12, and the byte at 17 is 2
if it holds code. -/
theorem region (t : State) (r : Ready t) (hpc : t.pc = 0x8000419a#32)
    (hregion : t.mem (t.get 10#5 + 17#32) = 2#8 →
      Clear (t.get 2#5) (t.word (t.get 10#5 + 8#32)) (t.word (t.get 10#5 + 12#32)).toNat) :
    Leads t fun u => Kept t u ∧
      (u.pc = 0x80004252#32 ∧ (t.mem (t.get 10#5 + 17#32) = 2#8 →
          Intact t (t.word (t.get 10#5 + 8#32)) (t.word (t.get 10#5 + 12#32))) ∨
       u.pc = 0x80004260#32 ∧ t.mem (t.get 10#5 + 17#32) = 2#8 ∧
          ¬Intact t (t.word (t.get 10#5 + 8#32)) (t.word (t.get 10#5 + 12#32))) := by
  obtain ⟨hload, hcode, h6, h16, h17, h5, h15, h9⟩ := r
  by_cases hacc : t.mem (t.get 10#5 + 17#32) = 2#8
  swap
  · have hacc' : ¬BitVec.zeroExtend 32 (t.mem (t.get 10#5 + 17#32)) = 2#32 := by
      intro h; apply hacc; bv_omega
    walk_to 0x80004252#32
    arrive
    exact ⟨by kept, Or.inl fun h => absurd h hacc⟩
  have hacc' : BitVec.zeroExtend 32 (t.mem (t.get 10#5 + 17#32)) = 2#32 := by rw [hacc]; rfl
  by_cases hsmall : t.word (t.get 10#5 + 12#32) < 8#32
  · walk_to 0x80004260#32
    arrive
    exact ⟨by kept, Or.inr ⟨hacc, fun h => h.1 hsmall⟩⟩
  have himage := hregion hacc
  have c8 := himage.part (t.word (t.get 10#5 + 12#32) + 4294967288#32) 4 (by bv_omega)
  have c4 := himage.part (t.word (t.get 10#5 + 12#32) + 4294967292#32) 4 (by bv_omega)
  have c80 := c8.out 0 (by decide)
  have c81 := c8.out 1 (by decide)
  have c82 := c8.out 2 (by decide)
  have c83 := c8.out 3 (by decide)
  have c40 := c4.out 0 (by decide)
  have c41 := c4.out 1 (by decide)
  have c42 := c4.out 2 (by decide)
  have c43 := c4.out 3 (by decide)
  walk_to 0x80004210#32
  split <;> walk_to 0x80004210#32 <;>
    refine Leads.then (image _ (by is_loaded) (by tidy) (by tidy)) ?_ <;>
    rintro u ⟨j8, j11, j14, rfl⟩ <;> tidy <;> walk <;> split <;> arrive <;>
    simp only [State.low_byte, State.word_at] at * <;>
    generalize hbase : t.word (t.get 10#5 + 8#32) = base at * <;>
    generalize hsize : t.word (t.get 10#5 + 12#32) = size at * <;>
    rename_i hlt hv <;>
    (first
      | with_reducible refine ⟨?_, Or.inr ⟨hacc, (compared t _ base size _ hsmall ?_ ?_).mp hv⟩⟩
      | with_reducible refine ⟨?_, Or.inl fun _ => Classical.not_not.mp fun h =>
          absurd ((compared t _ base size _ hsmall ?_ ?_).mpr h) hv⟩)
  iterate 4
    · kept
    · intro j hj
      have := himage.out j (by bv_omega)
      simp (disch := first | assumption | decide_closed | fail) only [State.store_mem_clear,
        State.put_mem_clear]
    · first | rw [taken _ _ hlt] | rw [passed _ _ hlt]

/-! ## All regions -/

/-- Where region `i` of the table at `table` is described: 20 bytes each. -/
def record (table : Word) (i : Nat) : Word := table + BitVec.ofNat 32 (20 * i)

/-- The region that the 20 bytes at `r` describe is no code, or it holds an
intact image. -/
def Good (s : State) (r : Word) : Prop :=
  s.mem (r + 17#32) = 2#8 → Intact s (s.word (r + 8#32)) (s.word (r + 12#32))

theorem record_zero (table : Word) : record table 0 = table := by
  simp [record]

theorem record_succ (table : Word) (i : Nat) : record table i + 20#32 = record table (i + 1) := by
  unfold record
  bv_omega

theorem record_last (table : Word) (count : Nat) :
    table + (BitVec.ofNat 32 count <<< 2 + BitVec.ofNat 32 count <<< 4) = record table count := by
  unfold record
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem record_ne (table : Word) {i count : Nat} (hi : i < count) (hbound : 20 * count < 2 ^ 32) :
    ¬record table i = record table count := by
  unfold record
  have hlt : 20 * i < 2 ^ 32 := Nat.lt_trans (by omega) hbound
  intro h
  have h := congrArg BitVec.toNat ((BitVec.add_right_inj table).mp h)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound, Nat.mod_eq_of_lt hlt] at h
  omega

/-! The frame: 32 bytes below the stack pointer of the caller. -/

theorem frame_base (x : Word) : x - 32#32 = x + 4294967264#32 := by bv_omega
theorem frame_top (x : Word) : x + 4294967264#32 + 32#32 = x := by bv_omega
theorem frame_28 (x : Word) : x + 4294967264#32 + 28#32 = x + 4294967292#32 := by bv_omega
theorem frame_24 (x : Word) : x + 4294967264#32 + 24#32 = x + 4294967288#32 := by bv_omega

theorem count_some (c : Nat) (h : 20 * (c + 1) < 2 ^ 32) : ¬BitVec.ofNat 32 (c + 1) = 0#32 := by
  bv_omega

/-- What holds from the entry of the function to its exit, of a state `t`
on the way and the state `s` in which the function was called. -/
structure Framed (s t : State) : Prop where
  ready : Ready t
  sp : t.get 2#5 = s.get 2#5 + 4294967264#32
  last : t.get 7#5 = s.get 10#5 + (s.get 11#5 <<< 2 + s.get 11#5 <<< 4)
  saved8 : t.word (s.get 2#5 + 4294967292#32) = s.get 8#5
  saved9 : t.word (s.get 2#5 + 4294967288#32) = s.get 9#5
  rest : ∀ q, q = 1#5 ∨ q = 3#5 ∨ q = 4#5 ∨ 18#5 ≤ q ∧ q ≤ 27#5 → t.get q = s.get q
  outside : ∀ x, 32 ≤ (x - (s.get 2#5 + 4294967264#32)).toNat → t.mem x = s.mem x

theorem saved_not_scratch : ∀ q : Reg, q = 1#5 ∨ q = 3#5 ∨ q = 4#5 ∨ 18#5 ≤ q ∧ q ≤ 27#5 →
    ¬scratch q ∧ q ≠ 10#5 := by
  decide

theorem Framed.keep {s t u : State} (f : Framed s t)
    (hregs : ∀ q, ¬scratch q → q ≠ 10#5 → u.get q = t.get q)
    (hmem : ∀ x, 20 ≤ (x - (t.get 2#5 + 4#32)).toNat → u.mem x = t.mem x) : Framed s u where
  ready := f.ready.keep hregs hmem
  sp := by rw [hregs _ (by decide) (by decide), f.sp]
  last := by rw [hregs _ (by decide) (by decide), f.last]
  saved8 := by
    have hsp := f.sp
    rw [← f.saved8]
    simp only [State.word]
    rw [hmem _ (by bv_omega), hmem _ (by bv_omega), hmem _ (by bv_omega), hmem _ (by bv_omega)]
  saved9 := by
    have hsp := f.sp
    rw [← f.saved9]
    simp only [State.word]
    rw [hmem _ (by bv_omega), hmem _ (by bv_omega), hmem _ (by bv_omega), hmem _ (by bv_omega)]
  rest := fun q hq => by
    rw [hregs q (saved_not_scratch q hq).1 (saved_not_scratch q hq).2, f.rest q hq]
  outside := fun x hx => by
    have hsp := f.sp
    rw [hmem x (by bv_omega), f.outside x hx]

/-- A step that writes `a0` and nothing else. -/
theorem Framed.answer {s t u : State} (f : Framed s t) (hrest : ∀ q, q ≠ 10#5 → u.get q = t.get q)
    (hmem : u.mem = t.mem) : Framed s u :=
  f.keep (fun q _ h10 => hrest q h10) (fun x _ => by rw [hmem])

theorem Framed.word {s t : State} (f : Framed s t) {a : Word}
    (ha : Clear (s.get 2#5 + 4294967264#32) a 4) : t.word a = s.word a := by
  have h0 := ha.out 0 (by decide)
  have h1 := ha.out 1 (by decide)
  have h2 := ha.out 2 (by decide)
  have h3 := ha.out 3 (by decide)
  simp only [State.word]
  rw [f.outside (a + 3) (by bv_omega), f.outside (a + 2) (by bv_omega),
    f.outside (a + 1) (by bv_omega), f.outside a (by bv_omega)]

/-- Whether an image is intact is a matter of its region alone. -/
theorem Intact.outside {s t : State} {p base size : Word}
    (hmem : ∀ x, 32 ≤ (x - p).toNat → t.mem x = s.mem x) (hclear : Clear p base size.toNat) :
    Intact t base size ↔ Intact s base size := by
  unfold Intact
  by_cases hsmall : size < 8#32
  · simp [hsmall]
  have word : ∀ off : Word, off.toNat + 4 ≤ size.toNat → t.word (base + off) = s.word (base + off) := by
    intro off hoff
    have c := hclear.part off 4 hoff
    have h0 := c.out 0 (by decide)
    have h1 := c.out 1 (by decide)
    have h2 := c.out 2 (by decide)
    have h3 := c.out 3 (by decide)
    simp only [State.word]
    rw [hmem (base + off + 3) (by bv_omega), hmem (base + off + 2) (by bv_omega),
      hmem (base + off + 1) (by bv_omega), hmem (base + off) (by bv_omega)]
  rw [word (size - 8#32) (by bv_omega), word (size - 4#32) (by bv_omega)]
  have bytes : s.word (base + (size - 8#32)) ≤ size - 8#32 →
      bytesAt t.mem base (s.word (base + (size - 8#32))).toNat =
        bytesAt s.mem base (s.word (base + (size - 8#32))).toNat := by
    intro hle
    apply bytesAt_congr
    intro j hj
    exact hmem _ (hclear.out j (by bv_omega))
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by rw [← bytes h3]; exact h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by rw [bytes h3]; exact h4⟩

/-- The code for one region, said of the memory in which the function was
called. -/
theorem one (s t : State) (count i : Nat) (hbound : 20 * count < 2 ^ 32)
    (htable : Clear (s.get 2#5 + 4294967264#32) (s.get 10#5) (20 * count))
    (himages : ∀ i, i < count → s.mem (record (s.get 10#5) i + 17#32) = 2#8 →
      Clear (s.get 2#5 + 4294967264#32) (s.word (record (s.get 10#5) i + 8#32))
        (s.word (record (s.get 10#5) i + 12#32)).toNat)
    (f : Framed s t) (hpc : t.pc = 0x8000419a#32) (h10 : t.get 10#5 = record (s.get 10#5) i)
    (hi : i < count) :
    Leads t fun u => Framed s u ∧ u.get 10#5 = t.get 10#5 ∧
      (u.pc = 0x80004252#32 ∧ Good s (record (s.get 10#5) i) ∨
       u.pc = 0x80004260#32 ∧ ¬Good s (record (s.get 10#5) i)) := by
  have hrec : Clear (s.get 2#5 + 4294967264#32) (record (s.get 10#5) i) 20 :=
    htable.part _ 20 (by simp only [BitVec.toNat_ofNat]; omega)
  have himage := himages i hi
  generalize record (s.get 10#5) i = r at *
  have eacc : t.mem (r + 17#32) = s.mem (r + 17#32) := f.outside _ (hrec.out 17 (by decide))
  have ebase : t.word (r + 8#32) = s.word (r + 8#32) := f.word (hrec.part 8#32 4 (by decide))
  have esize : t.word (r + 12#32) = s.word (r + 12#32) := f.word (hrec.part 12#32 4 (by decide))
  refine Leads.then (region t f.ready hpc (by rw [h10, eacc, ebase, esize, f.sp]; exact himage)) ?_
  rintro u ⟨k, hcase⟩
  rw [h10, eacc, ebase, esize] at hcase
  refine Leads.here ⟨f.keep (fun q hq _ => k.regs q hq) k.mem, k.regs 10#5 (by decide), ?_⟩
  rcases hcase with ⟨hpcu, hgood⟩ | ⟨hpcu, hcode, hbad⟩
  · exact Or.inl ⟨hpcu, fun hc => (Intact.outside f.outside (himage hc)).mp (hgood hc)⟩
  · exact Or.inr ⟨hpcu, fun g => hbad ((Intact.outside f.outside (himage hcode)).mpr (g hcode))⟩

/-- A state that differs from a framed one in `a0` and in where it is. -/
theorem Framed.at {s t : State} (f : Framed s t) (v p : Word) : Framed s ((t.set 10#5 v).jump p) :=
  f.answer (fun q hq => by simp [State.set_get, hq]) rfl

/-- The loop over the regions, from region `i` on, with `k` more after it. -/
theorem regions (s : State) (count : Nat) (hbound : 20 * count < 2 ^ 32)
    (hcount : s.get 11#5 = BitVec.ofNat 32 count)
    (htable : Clear (s.get 2#5 + 4294967264#32) (s.get 10#5) (20 * count))
    (himages : ∀ i, i < count → s.mem (record (s.get 10#5) i + 17#32) = 2#8 →
      Clear (s.get 2#5 + 4294967264#32) (s.word (record (s.get 10#5) i + 8#32))
        (s.word (record (s.get 10#5) i + 12#32)).toNat)
    (k : Nat) : ∀ (t : State) (i : Nat), Framed s t → t.pc = 0x8000419a#32 →
      t.get 10#5 = record (s.get 10#5) i → i + k + 1 = count →
      Leads t fun u => u.pc = 0x80004262#32 ∧ Framed s u ∧
        (u.get 10#5 = 1#32 ∧ (∀ j, i ≤ j → j < count → Good s (record (s.get 10#5) j)) ∨
         u.get 10#5 = 0#32 ∧ ¬∀ j, i ≤ j → j < count → Good s (record (s.get 10#5) j)) := by
  induction k with
  | zero =>
    intro t i f hpc h10 hi
    refine Leads.then (one s t count i hbound htable himages f hpc h10 (by omega)) ?_
    rintro t1 ⟨f1, h10', hcase⟩
    have hload := f1.ready.loaded
    rcases hcase with ⟨hpc1, hgood⟩ | ⟨hpc1, hbad⟩
    · have hlast : t1.get 10#5 + 20#32 = t1.get 7#5 := by
        rw [h10', h10, record_succ, f1.last, hcount, record_last]
        congr 1
      walk_to 0x80004262#32
      arrive
      exact ⟨f1.at _ _, Or.inl fun j hij hj => by
        have : j = i := by omega
        rw [this]
        exact hgood⟩
    · walk_to 0x80004262#32
      arrive
      exact ⟨f1.at _ _, Or.inr fun h => hbad (h i (Nat.le_refl i) (by omega))⟩
  | succ k ih =>
    intro t i f hpc h10 hi
    refine Leads.then (one s t count i hbound htable himages f hpc h10 (by omega)) ?_
    rintro t1 ⟨f1, h10', hcase⟩
    have hload := f1.ready.loaded
    rcases hcase with ⟨hpc1, hgood⟩ | ⟨hpc1, hbad⟩
    · have hnext : t1.get 10#5 + 20#32 = record (s.get 10#5) (i + 1) := by
        rw [h10', h10, record_succ]
      have hmore : ¬t1.get 10#5 + 20#32 = t1.get 7#5 := by
        rw [hnext, f1.last, hcount, record_last]
        exact record_ne _ (by omega) hbound
      mstep
      walk_to 0x8000419a#32
      refine Leads.then (ih _ (i + 1) (f1.at _ _) (by tidy) (by tidy; exact record_succ _ _)
        (by omega)) ?_
      rintro u ⟨hpc3, f3, hcase3⟩
      arrive
      refine ⟨hpc3, f3, ?_⟩
      rcases hcase3 with ⟨h1, hall⟩ | ⟨h0, hnot⟩
      · refine Or.inl ⟨h1, fun j hij hj => ?_⟩
        by_cases hji : j = i
        · rw [hji]
          exact hgood
        · exact hall j (by omega) hj
      · exact Or.inr ⟨h0, fun h => hnot fun j hij hj => h j (by omega) hj⟩
    · walk_to 0x80004262#32
      arrive
      exact ⟨f1.at _ _, Or.inr fun h => hbad (h i (Nat.le_refl i) (by omega))⟩

/-! ## The function -/

theorem kept_saved : ∀ r, kept r → r = 2#5 ∨ r = 8#5 ∨ r = 9#5 ∨
    (r ≠ 2#5 ∧ r ≠ 8#5 ∧ r ≠ 9#5 ∧ r ≠ 10#5 ∧ (r = 1#5 ∨ r = 3#5 ∨ r = 4#5 ∨ 18#5 ≤ r ∧ r ≤ 27#5)) := by
  unfold kept
  decide

theorem kept_not_answer : ∀ r, kept r → r ≠ 10#5 := by
  unfold kept
  decide

theorem saved_untouched : ∀ q : Reg, q = 1#5 ∨ q = 3#5 ∨ q = 4#5 ∨ 18#5 ≤ q ∧ q ≤ 27#5 →
    q ≠ 2#5 ∧ q ≠ 5#5 ∧ q ≠ 6#5 ∧ q ≠ 7#5 ∧ q ≠ 9#5 ∧ q ≠ 12#5 ∧ q ≠ 13#5 ∧ q ≠ 15#5 ∧ q ≠ 16#5 ∧
      q ≠ 17#5 := by
  decide

/-- **`images_intact` as bytes.** The 248 bytes are loaded and the machine
is at the first of them, with the address of a table of `count` regions in
`a0` and `count` in `a1`. The 32 bytes below the stack pointer, the frame
that the code makes for itself, hold none of the code, of the table, or of
a region that the table calls code.

Then the machine comes back to its caller, with 1 in `a0` if every region
of the table is no code or holds an intact image, and with 0 if one does
not. It has changed no memory outside that frame and no register that a
function keeps. -/
theorem images_intact (s : State) (count : Nat)
    (hload : Loaded s.mem entry code) (hpc : s.pc = entry)
    (hcount : s.get 11#5 = BitVec.ofNat 32 count) (hbound : 20 * count < 2 ^ 32)
    (hcode : Clear (s.get 2#5 - 32#32) entry code.size)
    (htable : Clear (s.get 2#5 - 32#32) (s.get 10#5) (20 * count))
    (himages : ∀ i, i < count → s.mem (record (s.get 10#5) i + 17#32) = 2#8 →
      Clear (s.get 2#5 - 32#32) (s.word (record (s.get 10#5) i + 8#32))
        (s.word (record (s.get 10#5) i + 12#32)).toNat) :
    ∃ n s', run n s = some s' ∧ s'.pc = s.get 1#5 &&& ~~~1#32 ∧
      (s'.get 10#5 = 1#32 ∧ (∀ i, i < count → Good s (record (s.get 10#5) i)) ∨
       s'.get 10#5 = 0#32 ∧ ¬∀ i, i < count → Good s (record (s.get 10#5) i)) ∧
      (∀ x, 32 ≤ (x - (s.get 2#5 - 32#32)).toNat → s'.mem x = s.mem x) ∧
      ∀ r, kept r → s'.get r = s.get r := by
  rw [frame_base] at hcode htable himages ⊢
  replace hpc : s.pc = 0x80004172#32 := hpc
  refine Leads.run ?_
  cases count with
  | zero =>
    walk
    arrive
    exact ⟨Or.inl fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => trivial,
      fun r hr => passed _ _ (kept_not_answer r hr)⟩
  | succ c =>
    have hsome : ¬s.get 11#5 = 0#32 := by rw [hcount]; exact count_some c hbound
    walk_to 0x8000419a#32
    subst_vars
    refine Leads.then (regions s (c + 1) hbound hcount htable himages c _ 0 ?_ (by tidy)
      (by tidy; rw [record_zero]) (by omega)) ?_
    · refine ⟨⟨by is_loaded, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, fun q hq => ?_,
        fun x hx => ?_⟩
      iterate 11 tidy
      · obtain ⟨n2, n5, n6, n7, n9, n12, n13, n15, n16, n17⟩ := saved_untouched q hq
        simp only [State.set_get, State.jump_get, State.put_get, n2, n5, n6, n7, n9, n12, n13,
          n15, n16, n17, ite_false]
      · simp only [State.set_mem, State.jump_mem]
        rw [State.put_mem_ne _ _ (by bv_omega), State.put_mem_ne _ _ (by bv_omega)]
    rintro u ⟨hpcu, fu, hres⟩
    have hload := fu.ready.loaded
    walk
    arrive
    refine ⟨by rw [fu.rest _ (Or.inl rfl)], ?_, fu.outside, fun r hr => ?_⟩
    · rcases hres with ⟨h1, hall⟩ | ⟨h0, hnot⟩
      · exact Or.inl ⟨h1, fun i hi => hall i (Nat.zero_le i) hi⟩
      · exact Or.inr ⟨h0, fun h => hnot fun j _ hj => h j hj⟩
    · rcases kept_saved r hr with h | h | h | ⟨n2, n8, n9, -, h⟩
      · subst h
        simp only [BitVec.reduceEq, reduceIte]
        rw [fu.sp, frame_top]
      · subst h
        simp only [BitVec.reduceEq, reduceIte]
        rw [fu.sp, frame_28, fu.saved8]
      · subst h
        simp only [BitVec.reduceEq, reduceIte]
        rw [fu.sp, frame_24, fu.saved9]
      · rw [passed _ _ n9, passed _ _ n8, passed _ _ n2, fu.rest r h]

end MC.Proof.IpcCheck

#print axioms MC.Proof.IpcCheck.images_intact
