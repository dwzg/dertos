//! Task descriptors, and the form in which the kernel keeps the state of a
//! task between two entries.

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

/// The state of a task as the kernel keeps it between two entries: two plain
/// numbers. Memory can change under a hardware fault, and whatever these
/// numbers then hold can be examined, which is not true of a [`TaskState`].
#[derive(Clone, Copy)]
pub struct Stored {
    /// Which state it is: one of three codes.
    pub kind: u8,
    /// The time until which the task sleeps; zero if it does not sleep.
    pub time: u64,
}

// The codes differ from each other in four bits, so that a code in which up
// to three bits have changed is none of them.
const RUNNABLE: u8 = 0x0F;
const SLEEPING: u8 = 0x33;
const FAULTED: u8 = 0x55;

/// The form in which `state` is kept.
///
/// Proven in `proofs/DeRTOS/Proofs/Kernel.lean`.
// IMPLEMENTS: REQ-KRN-003
// IMPLEMENTS: REQ-KRN-001
pub fn store(state: TaskState) -> Stored {
    match state {
        TaskState::Runnable => Stored {
            kind: RUNNABLE,
            time: 0,
        },
        TaskState::Sleeping(wake_at) => Stored {
            kind: SLEEPING,
            time: wake_at,
        },
        TaskState::Faulted => Stored {
            kind: FAULTED,
            time: 0,
        },
    }
}

/// The state that was kept as `stored`, or `None` if [`store`] returns that
/// for no state: then the memory has changed since it was written.
///
/// Proven in `proofs/DeRTOS/Proofs/Kernel.lean`.
// IMPLEMENTS: REQ-KRN-003
// IMPLEMENTS: REQ-KRN-001
pub fn restore(stored: Stored) -> Option<TaskState> {
    if stored.kind == SLEEPING {
        Some(TaskState::Sleeping(stored.time))
    } else if stored.time == 0 {
        if stored.kind == RUNNABLE {
            Some(TaskState::Runnable)
        } else if stored.kind == FAULTED {
            Some(TaskState::Faulted)
        } else {
            None
        }
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A number for each state, to compare states without more derives.
    fn code(state: Option<TaskState>) -> Option<(u8, u64)> {
        state.map(|state| match state {
            TaskState::Runnable => (0, 0),
            TaskState::Sleeping(wake_at) => (1, wake_at),
            TaskState::Faulted => (2, 0),
        })
    }

    const STATES: [TaskState; 5] = [
        TaskState::Runnable,
        TaskState::Sleeping(0),
        TaskState::Sleeping(77),
        TaskState::Sleeping(u64::MAX),
        TaskState::Faulted,
    ];

    // TESTS: REQ-KRN-003
    #[test]
    fn a_state_is_restored_as_it_was_stored() {
        for state in STATES {
            assert_eq!(code(restore(store(state))), code(Some(state)));
        }
    }

    // TESTS: REQ-KRN-003
    #[test]
    fn a_changed_bit_in_the_kind_is_noticed() {
        for state in STATES {
            for bits in 1..=u8::MAX {
                let mut stored = store(state);
                stored.kind ^= bits;
                let changed = bits.count_ones();
                // Up to three changed bits give no state at all; more can
                // give another one, but never the same.
                assert!(changed > 3 || restore(stored).is_none());
                assert_ne!(code(restore(stored)), code(Some(state)));
            }
        }
    }

    // TESTS: REQ-KRN-003
    #[test]
    fn a_time_where_none_belongs_is_noticed() {
        for state in [TaskState::Runnable, TaskState::Faulted] {
            for bit in 0..64 {
                let mut stored = store(state);
                stored.time ^= 1 << bit;
                assert!(restore(stored).is_none());
            }
        }
    }
}
