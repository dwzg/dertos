//! The check of an LMS signature (RFC 8554).
//!
//! A signature that rests on nothing but a hash: whoever cannot find a
//! sequence of bytes with a given SHA-256 cannot sign. Checking one is
//! hashing, some thousand times over, and no arithmetic on large numbers.
//!
//! A key signs a fixed number of messages, two to the height of its tree.
//! Each signature uses one leaf of the tree, which is a key for one
//! message only: sixty-seven values, each the end of a chain of fifteen
//! hashes. A signature shows a value on every chain, the further along
//! the smaller the digit of the hash of the message that the chain
//! stands for, and the way from the leaf to the top of the tree. The
//! check walks every chain to its end, hashes the ends into the leaf,
//! climbs the tree and compares what it finds at the top with the key.
//!
//! Of the RFC this checks one tree (no HSS), with the one-time signatures
//! LMOTS_SHA256_N32_W4 and any of the five heights.
//!
//! A key is 56 bytes: the type of the tree, the type of the one-time
//! signatures, sixteen bytes that name the key, and the top of the tree.
//! A signature is the number of the leaf, the type of the one-time
//! signature, 32 random bytes, the 67 values on the chains, the type of
//! the tree, and one hash for every level of it. Numbers have their most
//! significant byte first.

use crate::sha256::{self, Hash, finish, with};

/// The number of bytes of a key.
pub const KEY: usize = 56;

/// The type of the one-time signatures: LMOTS_SHA256_N32_W4.
const ONE_TIME: u32 = 3;

/// The number of chains: 64 for the digits of a hash, and three for the
/// digits of their checksum.
const CHAINS: usize = 67;

/// The last step of a chain.
const LAST: u8 = 15;

/// Where the random bytes of a signature start.
const RANDOM: usize = 8;

/// Where the values on the chains start.
const VALUES: usize = 40;

/// Where the type of the tree stands in a signature.
const TREE: usize = 2184;

/// Where the hashes for the levels of the tree start.
const PATH: usize = 2188;

/// What says of a hash that it is of the ends of the chains.
const OF_ENDS: u16 = 0x8080;

/// What says of a hash that it is of the message.
const OF_MESSAGE: u16 = 0x8181;

/// What says of a hash that it is of a leaf.
const OF_LEAF: u16 = 0x8282;

/// What says of a hash that it is of two nodes of the tree.
const OF_NODES: u16 = 0x8383;

/// The number in the four bytes of `bytes` from `place`.
fn number(bytes: &[u8], place: usize) -> u32 {
    (bytes[place] as u32) << 24
        | (bytes[place + 1] as u32) << 16
        | (bytes[place + 2] as u32) << 8
        | bytes[place + 3] as u32
}

/// The height of a tree of the type `tree` (RFC 8554, table 2, for
/// SHA-256 with 32 bytes).
fn height_of(tree: u32) -> Option<u32> {
    match tree {
        5 => Some(5),
        6 => Some(10),
        7 => Some(15),
        8 => Some(20),
        9 => Some(25),
        _ => None,
    }
}

/// The hash that has also taken the bytes of `bytes` from `start` up to
/// `stop`.
fn with_bytes(hash: Hash, bytes: &[u8], start: usize, stop: usize) -> Hash {
    let mut hash = hash;
    let mut i = start;
    while i < stop {
        hash = with(hash, bytes[i]);
        i += 1;
    }
    hash
}

/// The hash that has also taken the 32 bytes of `value`.
fn with_value(hash: Hash, value: &[u8; 32]) -> Hash {
    let mut hash = hash;
    let mut i = 0;
    while i < 32 {
        hash = with(hash, value[i]);
        i += 1;
    }
    hash
}

/// The hash that has also taken the two bytes of `number`.
fn with_two(hash: Hash, number: u16) -> Hash {
    with(with(hash, (number >> 8) as u8), number as u8)
}

/// The hash that has also taken the four bytes of `number`.
fn with_four(hash: Hash, number: u32) -> Hash {
    with_two(with_two(hash, (number >> 16) as u16), number as u16)
}

/// The 32 bytes of `bytes` from `place`.
fn value_at(bytes: &[u8], place: usize) -> [u8; 32] {
    let mut value = [0; 32];
    let mut i = 0;
    while i < 32 {
        value[i] = bytes[place + i];
        i += 1;
    }
    value
}

/// Digit `i` of a hash: four bits, the more significant ones of a byte
/// first.
fn digit(hashed: &[u8; 32], i: usize) -> u8 {
    let byte = hashed[i / 2];
    if i % 2 == 1 { byte & 15 } else { byte >> 4 }
}

/// The checksum of the digits of a hash: what each lacks of fifteen,
/// added up, and moved to the top twelve of sixteen bits. Whoever walks
/// a chain further makes a digit larger, and the checksum smaller, whose
/// chains cannot be walked back.
fn checksum(hashed: &[u8; 32]) -> u16 {
    let mut sum = 0;
    let mut i = 0;
    while i < 64 {
        sum += (15 - digit(hashed, i)) as u16;
        i += 1;
    }
    sum << 4
}

/// The step at which chain `i` of a signature stands: a digit of the
/// hash of the message, or one of the three of its checksum.
fn step(hashed: &[u8; 32], sum: u16, i: usize) -> u8 {
    if i < 64 {
        digit(hashed, i)
    } else {
        ((sum >> (12 - 4 * (i - 64))) & 15) as u8
    }
}

/// The end of chain `i`, from the `value` that stands at step `first`.
/// `leaf` has taken the name of the key and the number of the leaf.
fn end_of(leaf: Hash, i: u16, first: u8, value: [u8; 32]) -> [u8; 32] {
    let chain = with_two(leaf, i);
    let mut value = value;
    let mut j = first;
    while j < LAST {
        value = finish(with_value(with(chain, j), &value));
        j += 1;
    }
    value
}

/// The one-time key that `signature` gives for `message`: the hash of
/// the ends of all chains. `leaf` has taken the name of the key and the
/// number of the leaf.
fn one_time_key(leaf: Hash, message: &[u8], signature: &[u8]) -> [u8; 32] {
    let randomized = with_bytes(with_two(leaf, OF_MESSAGE), signature, RANDOM, VALUES);
    let hashed = finish(with_bytes(randomized, message, 0, message.len()));
    let sum = checksum(&hashed);
    let mut ends = with_two(leaf, OF_ENDS);
    let mut i = 0;
    while i < CHAINS {
        let first = step(&hashed, sum, i);
        let reached = end_of(leaf, i as u16, first, value_at(signature, VALUES + 32 * i));
        ends = with_value(ends, &reached);
        i += 1;
    }
    finish(ends)
}

/// The top of the tree, from a one-time key at leaf `leaf` and the
/// hashes that `signature` gives for the levels. `tree` has taken the
/// name of the key.
fn top_of(tree: Hash, height: u32, leaf: u32, key: &[u8; 32], signature: &[u8]) -> [u8; 32] {
    let mut node = (1 << height) + leaf;
    let mut value = finish(with_value(with_two(with_four(tree, node), OF_LEAF), key));
    let mut level = 0;
    while level < height as usize {
        let other = PATH + 32 * level;
        let above = with_two(with_four(tree, node / 2), OF_NODES);
        value = if node % 2 == 1 {
            finish(with_value(
                with_bytes(above, signature, other, other + 32),
                &value,
            ))
        } else {
            finish(with_bytes(
                with_value(above, &value),
                signature,
                other,
                other + 32,
            ))
        };
        node /= 2;
        level += 1;
    }
    value
}

/// Whether `value` is the 32 bytes of `bytes` from `place`.
fn same(value: &[u8; 32], bytes: &[u8], place: usize) -> bool {
    let mut same = true;
    let mut i = 0;
    while i < 32 {
        if value[i] != bytes[place + i] {
            same = false;
        }
        i += 1;
    }
    same
}

/// The height of the tree and the number of the leaf, if `key` has the
/// form of a key and `signature` that of a signature made with it.
fn form(key: &[u8], signature: &[u8]) -> Option<(u32, u32)> {
    if key.len() != KEY {
        return None;
    }
    let tree = number(key, 0);
    if number(key, 4) != ONE_TIME {
        return None;
    }
    match height_of(tree) {
        None => None,
        Some(height) => {
            if signature.len() != PATH + 32 * height as usize {
                return None;
            }
            if number(signature, 4) != ONE_TIME {
                return None;
            }
            if number(signature, TREE) != tree {
                return None;
            }
            let leaf = number(signature, 0);
            if leaf >= 1 << height {
                return None;
            }
            Some((height, leaf))
        }
    }
}

/// Whether `signature` is a signature of `message` that the owner of
/// `key` has made.
///
/// Proven in `proofs/DeRTOS/Proofs/Lms.lean`.
// IMPLEMENTS: REQ-LMS-001
// IMPLEMENTS: REQ-KRN-001
pub fn verify(key: &[u8], message: &[u8], signature: &[u8]) -> bool {
    match form(key, signature) {
        None => false,
        Some((height, leaf)) => {
            let tree = with_bytes(sha256::NONE, key, 8, 24);
            let one_time = one_time_key(with_four(tree, leaf), message, signature);
            let top = top_of(tree, height, leaf, &one_time, signature);
            same(&top, key, 24)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // The form of keys and signatures, which needs no hashing, and one
    // signature: that of the RFC. The model signs, and tests the rest
    // (`dertos_model::lms`).

    /// The bytes that `written` is, in hexadecimal digits.
    fn bytes<const N: usize>(written: &str) -> [u8; N] {
        let digit = |place: usize| (written.as_bytes()[place] as char).to_digit(16).unwrap() as u8;
        core::array::from_fn(|i| digit(2 * i) << 4 | digit(2 * i + 1))
    }

    // Test Case 2 of RFC 8554, appendix F: the key of its first tree
    // (LMS_SHA256_M32_H10 with LMOTS_SHA256_N32_W4), what that tree signs
    // there, which is the key of the second tree, and its signature.
    const KEY_OF_THE_RFC: &str = concat!(
        "0000000600000003d08fabd4a2091ff0a8cb4ed834e7453432a58885cd9ba043",
        "1235466bff9651c6c92124404d45fa53cf161c28f1ad5a8e",
    );
    const MESSAGE_OF_THE_RFC: &str = concat!(
        "0000000500000004215f83b7ccb9acbcd08db97b0d04dc2ba1cd035833e0e900",
        "59603f26e07ad2aad152338e7a5e5984bcd5f7bb4eba40b7",
    );
    const SIGNATURE_OF_THE_RFC: &str = concat!(
        "00000003000000033d46bee8660f8f215d3f96408a7a64cf1c4da02b63a55f62",
        "c666ef5707a914ce0674e8cb7a55f0c48d484f31f3aa4af9719a74f22cf823b9",
        "4431d01c926e2a76bb71226d279700ec81c9e95fb11a0d10d065279a5796e265",
        "ae17737c44eb8c594508e126a9a7870bf4360820bdeb9a01d9693779e416828e",
        "75bddd7d8c70d50a0ac8ba39810909d445f44cb5bb58de737e60cb4345302786",
        "ef2c6b14af212ca19edeaa3bfcfe8baa6621ce88480df2371dd37add732c9de4",
        "ea2ce0dffa53c92649a18d39a50788f4652987f226a1d48168205df6ae7c58e0",
        "49a25d4907edc1aa90da8aa5e5f7671773e941d8055360215c6b60dd35463cf2",
        "240a9c06d694e9cb54e7b1e1bf494d0d1a28c0d31acc75161f4f485dfd3cb957",
        "8e836ec2dc722f37ed30872e07f2b8bd0374eb57d22c614e09150f6c0d8774a3",
        "9a6e168211035dc52988ab46eaca9ec597fb18b4936e66ef2f0df26e8d1e34da",
        "28cbb3af752313720c7b345434f72d65314328bbb030d0f0f6d5e47b28ea9100",
        "8fb11b05017705a8be3b2adb83c60a54f9d1d1b2f476f9e393eb5695203d2ba6",
        "ad815e6a111ea293dcc21033f9453d49c8e5a6387f588b1ea4f706217c151e05",
        "f55a6eb7997be09d56a326a32f9cba1fbe1c07bb49fa04cecf9df1a1b815483c",
        "75d7a27cc88ad1b1238e5ea986b53e087045723ce16187eda22e33b2c70709e5",
        "3251025abde8939645fc8c0693e97763928f00b2e3c75af3942d8ddaee81b59a",
        "6f1f67efda0ef81d11873b59137f67800b35e81b01563d187c4a1575a1acb92d",
        "087b517a8833383f05d357ef4678de0c57ff9f1b2da61dfde5d88318bcdde4d9",
        "061cc75c2de3cd4740dd7739ca3ef66f1930026f47d9ebaa713b07176f76f953",
        "e1c2e7f8f271a6ca375dbfb83d719b1635a7d8a13891957944b1c29bb101913e",
        "166e11bd5f34186fa6c0a555c9026b256a6860f4866bd6d0b5bf90627086c614",
        "9133f8282ce6c9b3622442443d5eca959d6c14ca8389d12c4068b503e4e3c39b",
        "635bea245d9d05a2558f249c9661c0427d2e489ca5b5dde220a90333f4862aec",
        "793223c781997da98266c12c50ea28b2c438e7a379eb106eca0c7fd6006e9bf6",
        "12f3ea0a454ba3bdb76e8027992e60de01e9094fddeb3349883914fb17a9621a",
        "b929d970d101e45f8278c14b032bcab02bd15692d21b6c5c204abbf077d46555",
        "3bd6eda645e6c3065d33b10d518a61e15ed0f092c32226281a29c8a0f50cde0a",
        "8c66236e29c2f310a375cebda1dc6bb9a1a01dae6c7aba8ebedc6371a7d52aac",
        "b955f83bd6e4f84d2949dcc198fb77c7e5cdf6040b0f84faf82808bf985577f0",
        "a2acf2ec7ed7c0b0ae8a270e951743ff23e0b2dd12e9c3c828fb5598a22461af",
        "94d568f29240ba2820c4591f71c088f96e095dd98beae456579ebbba36f6d9ca",
        "2613d1c26eee4d8c73217ac5962b5f3147b492e8831597fd89b64aa7fde82e19",
        "74d2f6779504dc21435eb3109350756b9fdabe1c6f368081bd40b27ebcb9819a",
        "75d7df8bb07bb05db1bab705a4b7e37125186339464ad8faaa4f052cc1272919",
        "fde3e025bb64aa8e0eb1fcbfcc25acb5f718ce4f7c2182fb393a1814b0e94249",
        "0e52d3bca817b2b26e90d4c9b0cc38608a6cef5eb153af0858acc867c9922aed",
        "43bb67d7b33acc519313d28d41a5c6fe6cf3595dd5ee63f0a4c4065a083590b2",
        "75788bee7ad875a7f88dd73720708c6c6c0ecf1f43bbaadae6f208557fdc07bd",
        "4ed91f88ce4c0de842761c70c186bfdafafc444834bd3418be4253a71eaf41d7",
        "18753ad07754ca3effd5960b0336981795721426803599ed5b2b7516920efcbe",
        "32ada4bcf6c73bd29e3fa152d9adeca36020fdeeee1b739521d3ea8c0da49700",
        "3df1513897b0f54794a873670b8d93bcca2ae47e64424b7423e1f078d9554bb5",
        "232cc6de8aae9b83fa5b9510beb39ccf4b4e1d9c0f19d5e17f58e5b8705d9a68",
        "37a7d9bf99cd13387af256a8491671f1f2f22af253bcff54b673199bdb7d05d8",
        "1064ef05f80f0153d0be7919684b23da8d42ff3effdb7ca0985033f389181f47",
        "659138003d712b5ec0a614d31cc7487f52de8664916af79c98456b2c94a80380",
        "83db55391e3475862250274a1de2584fec975fb09536792cfbfcf6192856cc76",
        "eb5b13dc4709e2f7301ddff26ec1b23de2d188c999166c74e1e14bbc15f457cf",
        "4e471ae13dcbdd9c50f4d646fc6278e8fe7eb6cb5c94100fa870187380b777ed",
        "19d7868fd8ca7ceb7fa7d5cc861c5bdac98e7495eb0a2ceec1924ae979f44c53",
        "90ebedddc65d6ec11287d978b8df064219bc5679f7d7b264a76ff272b2ac9f2f",
        "7cfc9fdcfb6a51428240027afd9d52a79b647c90c2709e060ed70f87299dd798",
        "d68f4fadd3da6c51d839f851f98f67840b964ebe73f8cec41572538ec6bc1310",
        "34ca2894eb736b3bda93d9f5f6fa6f6c0f03ce43362b8414940355fb54d3dfdd",
        "03633ae108f3de3ebc85a3ff51efeea3bc2cf27e1658f1789ee612c83d0f5fd5",
        "6f7cd071930e2946beeecaa04dccea9f97786001475e0294bc2852f62eb5d39b",
        "b9fbeef75916efe44a662ecae37ede27e9d6eadfdeb8f8b2b2dbccbf96fa6dba",
        "f7321fb0e701f4d429c2f4dcd153a2742574126e5eaccc77686acf6e3ee48f42",
        "3766e0fc466810a905ff5453ec99897b56bc55dd49b991142f65043f2d744eeb",
        "935ba7f4ef23cf80cc5a8a335d3619d781e7454826df720eec82e06034c44699",
        "b5f0c44a8787752e057fa3419b5bb0e25d30981e41cb1361322dba8f69931cf4",
        "2fad3f3bce6ded5b8bfc3d20a2148861b2afc14562ddd27f12897abf0685288d",
        "cc5c4982f826026846a24bf77e383c7aacab1ab692b29ed8c018a65f3dc2b87f",
        "f619a633c41b4fadb1c78725c1f8f922f6009787b1964247df0136b1bc614ab5",
        "75c59a16d089917bd4a8b6f04d95c581279a139be09fcf6e98a470a0bceca191",
        "fce476f9370021cbc05518a7efd35d89d8577c990a5e19961ba16203c959c918",
        "29ba7497cffcbb4b294546454fa5388a23a22e805a5ca35f956598848bda6786",
        "15fec28afd5da61a00000006b326493313053ced3876db9d237148181b7173bc",
        "7d042cefb4dbe94d2e58cd21a769db4657a103279ba8ef3a629ca84ee836172a",
        "9c50e51f45581741cf8083150b491cb4ecbbabec128e7c81a46e62a67b57640a",
        "0a78be1cbf7dd9d419a10cd8686d16621a80816bfdb5bdc56211d72ca70b81f1",
        "117d129529a7570cf79cf52a7028a48538ecdd3b38d3d5d62d26246595c4fb73",
        "a525a5ed2c30524ebb1d8cc82e0c19bc4977c6898ff95fd3d310b0bae71696ce",
        "f93c6a552456bf96e9d075e383bb7543c675842bafbfc7cdb88483b3276c29d4",
        "f0a341c2d406e40d4653b7e4d045851acf6a0a0ea9c710b805cced4635ee8c10",
        "7362f0fc8d80c14d0ac49c516703d26d14752f34c1c0d2c4247581c18c2cf4de",
        "48e9ce949be7c888e9caebe4a415e291fd107d21dc1f084b1158208249f28f4f",
        "7c7e931ba7b3bd0d824a4570",
    );

    // TESTS: REQ-LMS-001
    #[test]
    fn the_signature_of_the_rfc_is_one_of_its_message_and_of_no_other() {
        let key: [u8; 56] = bytes(KEY_OF_THE_RFC);
        let message: [u8; 56] = bytes(MESSAGE_OF_THE_RFC);
        let signature: [u8; 2508] = bytes(SIGNATURE_OF_THE_RFC);
        assert!(verify(&key, &message, &signature));
        assert!(!verify(&key, &message[..55], &signature));
    }

    // TESTS: REQ-LMS-001
    #[test]
    fn a_bit_changed_at_the_end_of_the_key_or_of_the_signature_makes_it_none() {
        let key: [u8; 56] = bytes(KEY_OF_THE_RFC);
        let message: [u8; 56] = bytes(MESSAGE_OF_THE_RFC);
        let signature: [u8; 2508] = bytes(SIGNATURE_OF_THE_RFC);
        let mut changed = key;
        changed[55] ^= 1;
        assert!(!verify(&changed, &message, &signature));
        let mut changed = signature;
        changed[2507] ^= 0x80;
        assert!(!verify(&key, &message, &changed));
    }

    /// A key of the form that `verify` asks for, for a tree of type `tree`.
    fn key(tree: u8) -> [u8; KEY] {
        let mut key = [0; KEY];
        key[3] = tree;
        key[7] = 3;
        key
    }

    /// A signature of the form that `verify` asks for, for a tree of height
    /// five and its leaf `leaf`.
    fn signature(leaf: u8) -> [u8; 2348] {
        let mut signature = [0; 2348];
        signature[3] = leaf;
        signature[7] = 3;
        signature[2187] = 5;
        signature
    }

    // TESTS: REQ-LMS-001
    #[test]
    fn the_form_of_a_key_and_a_signature_gives_the_height_and_the_leaf() {
        assert_eq!(form(&key(5), &signature(0)), Some((5, 0)));
        assert_eq!(form(&key(5), &signature(31)), Some((5, 31)));
    }

    // TESTS: REQ-LMS-001
    #[test]
    fn a_leaf_that_the_tree_does_not_have_is_refused() {
        assert_eq!(form(&key(5), &signature(32)), None);
        let mut far = signature(0);
        far[0] = 0x80;
        assert_eq!(form(&key(5), &far), None);
    }

    // TESTS: REQ-LMS-001
    // TESTS: REQ-KRN-001
    #[test]
    fn a_key_or_a_signature_of_another_length_is_refused() {
        assert_eq!(form(&key(5)[..55], &signature(0)), None);
        assert_eq!(form(&[], &signature(0)), None);
        assert_eq!(form(&key(5), &signature(0)[..2347]), None);
        assert_eq!(form(&key(5), &signature(0)[..2188]), None);
        assert_eq!(form(&key(5), &[]), None);
        assert_eq!(form(&key(6), &signature(0)), None);
        assert!(!verify(&[], &[], &[]));
        assert!(!verify(&key(5), &[], &signature(0)[..2347]));
    }

    // TESTS: REQ-LMS-001
    #[test]
    fn another_type_of_signature_or_of_tree_is_refused() {
        let mut other = key(5);
        other[7] = 4;
        assert_eq!(form(&other, &signature(0)), None);
        assert_eq!(form(&key(4), &signature(0)), None);
        assert_eq!(form(&key(10), &signature(0)), None);
        let mut other = signature(0);
        other[7] = 4;
        assert_eq!(form(&key(5), &other), None);
        let mut other = signature(0);
        other[2187] = 6;
        assert_eq!(form(&key(5), &other), None);
        let mut other = signature(0);
        other[2184] = 1;
        assert_eq!(form(&key(5), &other), None);
    }

    // TESTS: REQ-LMS-001
    #[test]
    fn a_number_is_read_and_hashed_with_its_most_significant_byte_first() {
        let bytes = [0x12, 0x34, 0x56, 0x78, 0x9A];
        assert_eq!(number(&bytes, 0), 0x1234_5678);
        assert_eq!(number(&bytes, 1), 0x3456_789A);
        assert_eq!(
            finish(with_four(sha256::NONE, 0x1234_5678)),
            sha256::sha256(&bytes[..4])
        );
        assert_eq!(
            finish(with_two(sha256::NONE, 0x789A)),
            sha256::sha256(&bytes[3..])
        );
    }

    // TESTS: REQ-LMS-001
    #[test]
    fn the_five_heights_of_the_rfc_are_known_and_no_other() {
        assert_eq!(height_of(4), None);
        assert_eq!(height_of(5), Some(5));
        assert_eq!(height_of(6), Some(10));
        assert_eq!(height_of(7), Some(15));
        assert_eq!(height_of(8), Some(20));
        assert_eq!(height_of(9), Some(25));
        assert_eq!(height_of(10), None);
    }

    // TESTS: REQ-LMS-001
    #[test]
    fn the_digits_of_a_hash_and_of_its_checksum_are_four_bits_each() {
        let mut hashed = [0; 32];
        hashed[0] = 0x12;
        hashed[31] = 0xEF;
        assert_eq!(digit(&hashed, 0), 1);
        assert_eq!(digit(&hashed, 1), 2);
        assert_eq!(digit(&hashed, 62), 14);
        assert_eq!(digit(&hashed, 63), 15);
        // Sixty digits are zero and lack fifteen each; the other four
        // lack 14, 13, 1 and 0.
        let sum = checksum(&hashed);
        assert_eq!(sum, (60 * 15 + 14 + 13 + 1) << 4);
        assert_eq!(step(&hashed, sum, 63), 15);
        assert_eq!(step(&hashed, sum, 64), 0x3);
        assert_eq!(step(&hashed, sum, 65), 0xA);
        assert_eq!(step(&hashed, sum, 66), 0x0);
    }
}
