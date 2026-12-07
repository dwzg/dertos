//! Task descriptors, and the form in which the kernel keeps the state of a
//! task between two entries.

use crate::config::{Budget, OnFault};

/// What a task is currently doing.
#[derive(Clone, Copy)]
pub enum TaskState {
    /// Ready to run; the scheduler may select it.
    Runnable,
    /// Waiting until kernel time reaches the given tick count.
    Sleeping(u64),
    /// Stopped after a fault; only its supervisor can restart it.
    Faulted,
    /// Waiting for a message from any task that may send it one, and for
    /// no longer than until the given time, if one is given.
    Receiving(Option<u64>),
    /// Has sent a message to the given task, which has not taken it yet.
    Sending(usize),
    /// Waiting for the answer of the given task, which has taken its
    /// message.
    Awaiting(usize),
}

/// One entry of the static task table.
#[derive(Clone, Copy)]
pub struct Task {
    /// Scheduling priority. 0 is the most urgent; larger numbers are less
    /// urgent.
    pub priority: u8,
    /// What a fault of the task means.
    pub on_fault: OnFault,
    /// How deep the machine may sleep while the task waits for a message.
    pub depth: usize,
    /// How much processor time the task may use, if that is limited.
    pub budget: Option<Budget>,
    /// What is left of the budget in the period that ends at `until`.
    pub left: u64,
    /// When the period ends. From then on the task has its whole budget
    /// again, and a new period begins when it next runs.
    pub until: u64,
    /// Current state.
    pub state: TaskState,
    /// The notifications that the task has not taken yet: one bit each.
    pub pending: u32,
}

/// The state of a task as the kernel keeps it between two entries: three
/// plain numbers. Memory can change under a hardware fault, and whatever these
/// numbers then hold can be examined, which is not true of a [`TaskState`].
#[derive(Clone, Copy)]
pub struct Stored {
    /// Which state it is: one of seven codes.
    pub kind: u8,
    /// The time until which the task sleeps, or waits for a message; zero
    /// if it does neither until a time.
    pub time: u64,
    /// The task that the task waits for; zero if it waits for none.
    pub partner: usize,
}

// The codes differ from each other in four bits, so that a code in which up
// to three bits have changed is none of them.
const RUNNABLE: u8 = 0x0F;
const SLEEPING: u8 = 0x33;
const FAULTED: u8 = 0x55;
const RECEIVING: u8 = 0x3C;
const LISTENING: u8 = 0x69;
const SENDING: u8 = 0x5A;
const AWAITING: u8 = 0x66;

/// The form in which `state` is kept.
///
/// Proven in `proofs/DeRTOS/Proofs/Kernel.lean`.
// IMPLEMENTS: REQ-KRN-003
// IMPLEMENTS: REQ-KRN-001
pub fn store(state: TaskState) -> Stored {
    match state {
        TaskState::Runnable => kept(RUNNABLE, 0, 0),
        TaskState::Sleeping(wake_at) => kept(SLEEPING, wake_at, 0),
        TaskState::Faulted => kept(FAULTED, 0, 0),
        TaskState::Receiving(None) => kept(RECEIVING, 0, 0),
        TaskState::Receiving(Some(until)) => kept(LISTENING, until, 0),
        TaskState::Sending(to) => kept(SENDING, 0, to),
        TaskState::Awaiting(to) => kept(AWAITING, 0, to),
    }
}

const fn kept(kind: u8, time: u64, partner: usize) -> Stored {
    Stored {
        kind,
        time,
        partner,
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
        if stored.partner == 0 {
            Some(TaskState::Sleeping(stored.time))
        } else {
            None
        }
    } else if stored.kind == LISTENING {
        if stored.partner == 0 {
            Some(TaskState::Receiving(Some(stored.time)))
        } else {
            None
        }
    } else if stored.time == 0 {
        if stored.kind == SENDING {
            Some(TaskState::Sending(stored.partner))
        } else if stored.kind == AWAITING {
            Some(TaskState::Awaiting(stored.partner))
        } else if stored.partner == 0 {
            if stored.kind == RUNNABLE {
                Some(TaskState::Runnable)
            } else if stored.kind == FAULTED {
                Some(TaskState::Faulted)
            } else if stored.kind == RECEIVING {
                Some(TaskState::Receiving(None))
            } else {
                None
            }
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
            TaskState::Receiving(None) => (3, 0),
            TaskState::Sending(to) => (4, to as u64),
            TaskState::Awaiting(to) => (5, to as u64),
            TaskState::Receiving(Some(until)) => (6, until),
        })
    }

    const STATES: [TaskState; 13] = [
        TaskState::Runnable,
        TaskState::Sleeping(0),
        TaskState::Sleeping(77),
        TaskState::Sleeping(u64::MAX),
        TaskState::Faulted,
        TaskState::Receiving(None),
        TaskState::Receiving(Some(0)),
        TaskState::Receiving(Some(77)),
        TaskState::Receiving(Some(u64::MAX)),
        TaskState::Sending(0),
        TaskState::Sending(usize::MAX),
        TaskState::Awaiting(0),
        TaskState::Awaiting(3),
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
        for state in STATES {
            if matches!(
                state,
                TaskState::Sleeping(_) | TaskState::Receiving(Some(_))
            ) {
                continue;
            }
            for bit in 0..64 {
                let mut stored = store(state);
                stored.time ^= 1 << bit;
                assert!(restore(stored).is_none());
            }
        }
    }

    // TESTS: REQ-KRN-003
    #[test]
    fn a_partner_where_none_belongs_is_noticed() {
        for state in STATES {
            if matches!(state, TaskState::Sending(_) | TaskState::Awaiting(_)) {
                continue;
            }
            for bit in 0..usize::BITS {
                let mut stored = store(state);
                stored.partner ^= 1 << bit;
                assert!(restore(stored).is_none());
            }
        }
    }
}
