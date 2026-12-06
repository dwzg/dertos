//! Task descriptors.

/// What a task is currently doing.
#[derive(Clone, Copy)]
pub enum TaskState {
    /// Ready to run; the scheduler may select it.
    Runnable,
    /// Waiting until kernel time reaches the given tick count.
    Sleeping(u64),
    /// Stopped after a fault; only the supervisor can restart it.
    Faulted,
}

/// One entry of the static task table.
#[derive(Clone, Copy)]
pub struct Task {
    /// Scheduling priority. 0 is the most urgent; larger numbers are less
    /// urgent.
    pub priority: u8,
    /// Current state.
    pub state: TaskState,
}
