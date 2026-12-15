//! Task `asker` of the scenario `keys`: the task that may ask the keeper
//! of the key for tags.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::keys::{KEEPER, NOT_OWN, SLOT, TAGGED};
use dertos_qemu_tasks::{QUIT, check, sleep_until_ms, survive};
use dertos_user::send;

dertos_user::task!(main);

// TESTS: REQ-KEY-001
/// Asks for the tags of two messages, one at the start of each slot, and
/// checks each against the one that was made with the boards' key when the
/// task was built: the keeper uses the key in its page, and makes HMAC of
/// what this task said and of nothing that another said. Then tells the
/// keeper to stop.
fn main() -> ! {
    for (slot, (message, tag)) in (1..).zip(TAGGED) {
        sleep_until_ms(SLOT.saturating_mul(slot));
        let answer = send(KEEPER, message);
        check(answer == Some(tag) && answer != Some(NOT_OWN));
    }
    check(send(KEEPER, QUIT).is_none());
    survive()
}
