import DeRTOS.Spec.Kernel

/-!
# A system that the specifications admit

Many theorems assume a valid configuration or a consistent state. If no
configuration were valid, or no state consistent, they would say nothing.
Here is one of each: two tasks, a server and its client, with a stack
each, a memory that both share and the client only reads, and a channel
from the client to the server; and a state of that system in which the
client waits for the server.
-/

open Aeneas.Std
open dertos_core.task dertos_core.config

namespace DeRTOS.Proofs.Witness

open DeRTOS.Spec

/-- The server is the more urgent and the more critical task; its fault
stops the system. The client has a budget, and its fault is reported to the
server. -/
def tasks : List TaskConfig :=
  [{ priority := 1#u8, criticality := 2#u8, stack := 0#usize, on_fault := .Halt,
     depth := 0#usize, budget := none },
   { priority := 2#u8, criticality := 1#u8, stack := 1#usize, on_fault := .Report 0#usize 1#u32,
     depth := 0#usize, budget := some { ticks := 1#u64, period := 10#u64 } }]

/-- A stack for each task, memory of the kernel, the code of the server, and
one range of addresses that the server writes and the client reads. -/
def regions : List Region :=
  [{ owner := .Task 0#usize, base := 0x20000000#u32, size := 0x400#u32, access := .ReadWrite,
     shared := false },
   { owner := .Task 1#usize, base := 0x20000400#u32, size := 0x400#u32, access := .ReadWrite,
     shared := false },
   { owner := .Kernel, base := 0x20000800#u32, size := 0x800#u32, access := .ReadWrite,
     shared := false },
   { owner := .Task 0#usize, base := 0x1000#u32, size := 0x1000#u32, access := .ReadExecute,
     shared := false },
   { owner := .Task 0#usize, base := 0x20001000#u32, size := 0x100#u32, access := .ReadWrite,
     shared := true },
   { owner := .Task 1#usize, base := 0x20001000#u32, size := 0x100#u32, access := .ReadOnly,
     shared := true }]

/-- The client may send to the server. -/
def channels : List Channel := [{ «from» := 1#usize, «to» := 0#usize }]

/-- The configuration is valid. -/
theorem valid : Valid tasks regions channels := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [regions, tasks, WellFormed]
  · simp [regions, tasks, Apart, Injects, Overlap, MayOverlap, ownerTask, criticalityOf]
  · intro tid entry h
    match tid with
    | 0 => simp [tasks] at h; subst h; simp [HasStack, regions, ownerTask]
    | 1 => simp [tasks] at h; subst h; simp [HasStack, regions, ownerTask]
    | n + 2 => simp [tasks] at h
  · simp [tasks, Yields]
  · simp [tasks, FaultOk]
  · simp [tasks, BudgetOk]
  · simp [channels, tasks, ChannelOk]

/-- The server runs, and the client waits for it to take a message. -/
def state : List Task :=
  [{ priority := 1#u8, on_fault := .Halt, depth := 0#usize, budget := none, left := 0#u64,
     «until» := 0#u64, state := .Runnable, pending := 0#u32 },
   { priority := 2#u8, on_fault := .Report 0#usize 1#u32, depth := 0#usize,
     budget := some { ticks := 1#u64, period := 10#u64 }, left := 1#u64, «until» := 10#u64,
     state := .Sending 0#usize, pending := 0#u32 }]

/-- The state is consistent, with the server as the task that runs. -/
theorem consistent : Consistent state channels (some 0) 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [state, wakeTime]
  · intro i t partner ht hw
    match i with
    | 0 => simp [state] at ht; subst ht; simp [waitsFor, partnerOf] at hw
    | 1 =>
      simp [state] at ht; subst ht
      simp [waitsFor, partnerOf] at hw; subst hw
      simp [Permitted, channels]
    | n + 2 => simp [state] at ht
  · simp [Attentive, state, Listens]
  · refine ⟨_, rfl, rfl, ?_⟩
    intro j u hj hu
    match j with
    | 0 => simp [state] at hj; subst hj; simp
    | 1 => simp [state] at hj; subst hj; simp [Runnable] at hu
    | n + 2 => simp [state] at hj

/-- The tasks of the state have the priorities of the configuration, and
the client waits for the server: what the theorems about waiting assume
can all be true at once. -/
theorem waits : state.map Task.priority = tasks.map TaskConfig.priority ∧
    WaitsOn state 1 0 :=
  ⟨rfl, .direct (t := state[1]) rfl rfl⟩

end DeRTOS.Proofs.Witness
