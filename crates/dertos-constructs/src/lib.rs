//! A test for every construct of the language that the shipped code uses
//! (ADR 0031, step 2).
//!
//! `cargo xtask constructs` reads the shipped code and asks for a row of
//! [`TESTS`] for every kind of syntax in it, and it checks that the function
//! of a row contains that kind. The `selftest` image runs the tests on
//! every board, built as the systems are. A section is one of the FLS, the
//! specification of the language (`docs/verification/compiler.md` says
//! which version).
//!
//! A test passes its values through [`core::hint::black_box`], so that the
//! compiler has to produce code for the construct and cannot compute the
//! answer itself.

#![no_std]
#![forbid(unsafe_code)]
#![allow(
    clippy::arithmetic_side_effects,
    reason = "The operators themselves are what is tested, as in the core"
)]

use core::hint::black_box as o;

/// A kind of syntax, the section of the FLS that says what it means, and
/// the test that contains it.
pub struct Test {
    /// The kind, as `cargo xtask constructs` names it.
    pub kind: &'static str,
    /// The section of the FLS.
    pub section: &'static str,
    /// The name of the function.
    pub name: &'static str,
    /// The function: whether the construct did what the section says.
    pub run: fn() -> bool,
}

/// The first test that fails.
#[must_use]
pub fn failed() -> Option<&'static Test> {
    TESTS.iter().find(|test| !(test.run)())
}

macro_rules! tests {
    ($(($kind:literal, $section:literal, $test:ident),)*) => {
        /// Every kind of syntax in the shipped code that has a test.
        pub const TESTS: &[Test] = &[$(Test {
            kind: $kind,
            section: $section,
            name: stringify!($test),
            run: $test,
        },)*];
    };
}

tests! {
    ("type u8", "4.3.3.2", unsigned_8),
    ("type u16", "4.3.3.2", unsigned_16),
    ("type u32", "4.3.3.2", unsigned_32),
    ("type u64", "4.3.3.2", unsigned_64),
    ("type usize", "4.3.3.2", unsigned_size),
    ("type i32", "4.3.3.1", signed_32),
    ("UnOp::Neg", "6.5.4", signed_32),
    ("type bool", "4.3.1", booleans),
    ("Lit::Bool", "2.4.7", booleans),
    ("UnOp::Not", "6.5.5", booleans),
    ("Expr::Unary", "6.5.5", booleans),
    ("BinOp::And", "6.5.9", lazy),
    ("BinOp::Or", "6.5.9", lazy),
    ("Expr::Binary", "6.5", arithmetic),
    ("BinOp::Add", "6.5.6", arithmetic),
    ("BinOp::Sub", "6.5.6", arithmetic),
    ("BinOp::Mul", "6.5.6", arithmetic),
    ("BinOp::Div", "6.5.6", arithmetic),
    ("BinOp::Rem", "6.5.6", arithmetic),
    ("Lit::Int", "2.4.4.1", arithmetic),
    ("Expr::Lit", "6.2", arithmetic),
    ("BinOp::BitAnd", "6.5.7", bits),
    ("BinOp::BitOr", "6.5.7", bits),
    ("BinOp::BitXor", "6.5.7", bits),
    ("BinOp::Shl", "6.5.7", bits),
    ("BinOp::Shr", "6.5.7", bits),
    ("BinOp::Eq", "6.5.8", comparisons),
    ("BinOp::Ne", "6.5.8", comparisons),
    ("BinOp::Lt", "6.5.8", comparisons),
    ("BinOp::Le", "6.5.8", comparisons),
    ("BinOp::Gt", "6.5.8", comparisons),
    ("BinOp::Ge", "6.5.8", comparisons),
    ("Expr::Assign", "6.5.11", assignments),
    ("BinOp::AddAssign", "6.5.12", assignments),
    ("BinOp::BitOrAssign", "6.5.12", assignments),
    ("BinOp::DivAssign", "6.5.12", assignments),
    ("BinOp::ShlAssign", "6.5.12", assignments),
    ("BinOp::BitXorAssign", "6.5.12", assignments),
    ("Expr::Cast", "6.5.10", casts),
    ("Expr::Paren", "6.7", casts),
    ("Type::Array", "4.4.1", arrays),
    ("Expr::Array", "6.8", arrays),
    ("Expr::Repeat", "6.8", arrays),
    ("Expr::Index", "6.9", arrays),
    ("Type::Slice", "4.4.2", slices),
    ("Pat::Slice", "5.10", slices),
    ("Pat::Rest", "5.9", slices),
    ("Expr::Range", "6.16", slices),
    ("RangeLimits::HalfOpen", "6.16", slices),
    ("RangeLimits::Closed", "6.16", slices),
    ("Type::Tuple", "4.4.4", tuples),
    ("Expr::Tuple", "6.10", tuples),
    ("Pat::Tuple", "5.11.3", tuples),
    ("Item::Struct", "4.5.2", structs),
    ("Expr::Struct", "6.11", structs),
    ("Expr::Field", "6.13", structs),
    ("Pat::Struct", "5.11.1", structs),
    ("attribute repr", "4.12.2", structs),
    ("Item::Enum", "4.5.1", enums),
    ("Expr::Match", "6.18", enums),
    ("Pat::TupleStruct", "5.11.2", enums),
    ("Pat::Path", "5.6", enums),
    ("Pat::Wild", "5.12", enums),
    ("Pat::Or", "5", enums),
    ("Pat::Lit", "5.4", enums),
    ("Pat::Ident", "5.3", enums),
    ("Pat::Guard", "6.18", enums),
    ("macro matches", "20.3", enums),
    ("Expr::If", "6.17.1", branches),
    ("Expr::Let", "6.17.2", branches),
    ("let else", "8.1", branches),
    ("Expr::Block", "6.4", branches),
    ("Expr::While", "6.15.3", loops),
    ("Expr::Loop", "6.15.2", loops),
    ("Expr::ForLoop", "6.15.1", loops),
    ("Expr::Break", "6.15.6", loops),
    ("Expr::Return", "6.19", loops),
    ("Item::Fn", "9", calls),
    ("const fn", "9", calls),
    ("Expr::Call", "6.12.1", calls),
    ("Expr::Path", "6.3", calls),
    ("Type::Path", "4.1", calls),
    ("Pat::Type", "8.1", calls),
    ("Item::Const", "7.1", calls),
    ("Item::Static", "7.3", calls),
    ("Item::Type", "4.11", calls),
    ("Type::FnPtr", "4.8", calls),
    ("macro assert", "20.3", calls),
    ("Item::Impl", "11", methods),
    ("ImplItem::Fn", "10", methods),
    ("ImplItem::Const", "10", methods),
    ("Expr::MethodCall", "6.12.2", methods),
    ("derive Clone", "13.2.3.2", methods),
    ("derive Copy", "13.2.3.2", methods),
    ("derive PartialEq", "13.2.3.2", methods),
    ("derive Eq", "13.2.3.2", methods),
    ("Expr::Reference", "6.5.1", references),
    ("Expr::Reference mut", "6.5.1", references),
    ("Type::Reference", "4.7.2", references),
    ("UnOp::Deref", "6.5.3", references),
    ("GenericParam::Lifetime", "12.1", references),
    ("Type::Ptr", "4.7.1", references),
    ("Expr::RawAddr", "6.5.2", references),
    ("Item::Trait", "4.14", traits),
    ("TraitItem::Fn", "10", traits),
    ("TraitItem::Type", "10", traits),
    ("ImplItem::Type", "10", traits),
    ("GenericParam::Type", "12.1", traits),
    ("GenericParam::Const", "12.1", traits),
    ("Type::ImplTrait", "4.9.1", traits),
    ("Expr::Closure", "6.14", traits),
    ("Expr::Try", "6.5.4", errors),
    ("Type::Never", "4.10.3", errors),
    ("Lit::Str", "2.4.6", texts),
    ("type str", "4.4.3", texts),
    ("Lit::Byte", "2.4.1", texts),
    ("Lit::ByteStr", "2.4.2", texts),
    ("macro macro_rules", "20.1", macros),
    ("Item::Macro", "20.1", macros),
    ("Expr::Macro", "20.3", macros),
}

/// What every unsigned integer type has to do, for one of them: the
/// operators on values at the ends of its range, and against each other.
macro_rules! integer {
    ($type:ty, $most:expr) => {{
        let most: $type = $most;
        let (zero, one, seven): ($type, $type, $type) = (o(0), o(1), o(7));
        let mut sum = zero;
        let mut times = zero;
        while times < seven {
            sum += o(most / 7);
            times += 1;
        }
        let bits = <$type>::BITS;
        // The whole of a number as eight bytes and back.
        let wide = u64::from_le_bytes(o((most as u64).to_le_bytes()));
        most == <$type>::MAX
            && most.checked_add(one).is_none()
            && most.wrapping_add(one) == zero
            && zero.checked_sub(one).is_none()
            && most - one < most
            // Multiplying and dividing by a constant and by a value that
            // the compiler does not know, which it translates differently.
            && o(most / 7) * 7 == sum
            && o(most / 7) * seven == sum
            && most / 7 == most / seven
            && most % 7 == most % seven
            && most / seven * seven + most % seven == most
            && most % seven < seven
            && most.checked_mul(o(2)).is_none()
            && most.checked_div(zero).is_none()
            && one << (bits - 1) > most >> 1
            && (one << o(bits - 1)) >> o(bits - 1) == one
            && most >> o(bits - 1) == one
            && most.checked_shl(o(bits)).is_none()
            && most ^ most == zero
            && !zero == most
            && (most & seven) | one == seven
            && most.count_ones() == bits
            && wide as $type == most
            && <$type>::try_from(wide).is_ok()
    }};
}

fn unsigned_8() -> bool {
    let most: u8 = o(0xff);
    integer!(u8, most)
}

fn unsigned_16() -> bool {
    let most: u16 = o(0xffff);
    integer!(u16, most)
}

fn unsigned_32() -> bool {
    let most: u32 = o(0xffff_ffff);
    integer!(u32, most)
}

fn unsigned_64() -> bool {
    let most: u64 = o(0xffff_ffff_ffff_ffff);
    // Wider than a register of the three processors: the carry from one
    // half to the other, and a product of two halves.
    let low: u64 = o(0xffff_ffff);
    integer!(u64, most)
        && low + o(1) == o(1) << 32
        && (low + o(1)) - o(1) == low
        && low * low == o(0xffff_fffe_0000_0001)
        && (low * low) / low == low
        && o(0x8000_0000_0000_0800_u64) / o(0x800) == o(0x10_0000_0000_0001)
        && most >> o(33_u32) == o(0x7fff_ffff)
        && o(0x1_0000_0000_u64) > low
}

fn unsigned_size() -> bool {
    let most: usize = o(usize::MAX);
    integer!(usize, most)
}

/// A signed number: below zero, across it, at both ends, and turned into
/// and from an unsigned one.
fn signed_32() -> bool {
    let cold: i32 = o(-4_000);
    let warm: i32 = o(2_500);
    let most: i32 = o(0x7fff_ffff);
    let least = -most - 1;
    cold < 0
        && cold < warm
        && warm - cold == 6_500
        && -cold == 4_000
        && cold.wrapping_sub(o(500)) == -4_500
        // Division rounds towards zero, a shift to the right down.
        && cold / o(3) == -1_333
        && cold % o(3) == -1
        && o(-4_001_i32) >> o(4_u32) == -251
        && least == i32::MIN
        && most.wrapping_add(o(1)) == least
        && least.checked_sub(o(1)).is_none()
        && i32::try_from(o(17_500_u32)) == Ok(17_500)
        && i32::try_from(o(0x8000_0000_u32)).is_err()
        && cold as u32 == 0xffff_f060
}

fn booleans() -> bool {
    let yes: bool = o(true);
    let no: bool = o(false);
    yes && !no && u8::from(yes) == 1 && u8::from(no) == 0 && !o(0x0f_u8) == 0xf0
}

/// The right side is not evaluated when the left side decides.
fn lazy() -> bool {
    let mut calls = 0_u32;
    let mut called = |answer: bool| {
        calls += 1;
        o(answer)
    };
    let and = called(false) && called(true);
    let or = called(true) || called(false);
    let both = called(true) && called(true);
    !and && or && both && calls == 4
}

fn arithmetic() -> bool {
    let (a, b): (u32, u32) = (o(1000), o(7));
    a + b == 1007
        && a - b == 993
        && a * b == 7000
        && a / b == 142
        && a % b == 6
        && a + b * b - a / b == 907
}

fn bits() -> bool {
    let (a, b): (u32, u32) = (o(0b1100), o(0b1010));
    a & b == 0b1000
        && a | b == 0b1110
        && a ^ b == 0b0110
        && a << o(4_u32) == 0b1100_0000
        && a >> o(2_u32) == 0b11
        && a << 28 == 0xc000_0000
}

fn comparisons() -> bool {
    let (less, more): (u64, u64) = (o(0x1_0000_0000), o(0x1_0000_0001));
    let same = o(less);
    less == same
        && less != more
        && less < more
        && less <= same
        && more > less
        && same >= less
        && !o(less > more)
        && !o(more <= less)
}

fn assignments() -> bool {
    let mut value: u32 = o(5);
    let before = value;
    value = o(40);
    value += o(2);
    let mut flags: u32 = o(0b01);
    flags |= o(0b10);
    let mut rest: u64 = o(0x1_0000_0000);
    rest /= o(16);
    let mut shifted: u64 = o(1);
    shifted <<= o(33_u32);
    let mut mixed: u8 = o(0b1010);
    mixed ^= o(0b0110);
    before == 5
        && value == 42
        && flags == 0b11
        && rest == 0x1000_0000
        && shifted == 1 << 33
        && mixed == 0b1100
}

fn casts() -> bool {
    let wide: u64 = o(0x0123_4567_89ab_cdef);
    wide as u32 == 0x89ab_cdef
        && wide as u16 == 0xcdef
        && wide as u8 == 0xef
        && (wide >> 32) as u32 == 0x0123_4567
        && u64::from(o(0xffff_ffff_u32)) == 0xffff_ffff
        && o(0xff_u8) as usize == 255
        && o(true) as u32 == 1
}

fn arrays() -> bool {
    let mut squares: [u32; 5] = [0; 5];
    let mut at = 0;
    while at < squares.len() {
        squares[at] = (at * at) as u32;
        at += 1;
    }
    let other = [o(0_u32), 1, 4, 9, 16];
    squares == other && squares[o(3)] == 9 && squares.get(o(5)).is_none()
}

fn slices() -> bool {
    fn ends(values: &[u8]) -> Option<(u8, u8)> {
        match values {
            [first, .., last] => Some((*first, *last)),
            _ => None,
        }
    }
    let values = o([1_u8, 2, 3, 4, 5]);
    let middle = &values[1..4];
    let mut sum = 0;
    for value in 1..o(5_u32) {
        sum += value;
    }
    // A closed range has its last value.
    let closed = o(-2_i32)..=o(4_i32);
    ends(&values) == Some((1, 5))
        && closed.contains(&4)
        && closed.contains(&-2)
        && !closed.contains(&5)
        && !closed.contains(&-3)
        && ends(middle) == Some((2, 4))
        && ends(&values[..1]).is_none()
        && middle.len() == 3
        && sum == 10
}

fn tuples() -> bool {
    fn turned(pair: (u8, u64)) -> (u64, u8) {
        let (small, large) = pair;
        (large, small)
    }
    let pair = turned(o((7, 0x1_0000_0000)));
    pair == (0x1_0000_0000, 7) && pair.1 == 7
}

fn structs() -> bool {
    #[repr(C)]
    struct Laid {
        byte: u8,
        word: u32,
        half: u16,
    }
    let laid = o(Laid {
        byte: 1,
        word: 0x0203_0405,
        half: 0x0607,
    });
    let Laid { byte, word, half } = laid;
    // The order and the gaps of C: the word at 4, the half at 8, 12 in all.
    size_of::<Laid>() == 12
        && core::mem::offset_of!(Laid, word) == 4
        && core::mem::offset_of!(Laid, half) == 8
        && laid.byte == byte
        && u32::from(byte) + word + u32::from(half) == 0x0203_0a0d
}

fn enums() -> bool {
    enum Shape {
        Point,
        Line(u32),
        Area(u32, u32),
    }
    fn size(shape: &Shape) -> u32 {
        match shape {
            Shape::Point => 0,
            Shape::Line(length) if *length > 100 => 100,
            Shape::Line(length) => *length,
            Shape::Area(1, other) | Shape::Area(other, 1) => *other,
            Shape::Area(width, height) => width * height,
        }
    }
    fn rank(number: u32) -> u32 {
        match number {
            0 | 1 => 1,
            2 => 2,
            _ => 3,
        }
    }
    size(&o(Shape::Point)) == 0
        && size(&o(Shape::Line(7))) == 7
        && size(&o(Shape::Line(700))) == 100
        && size(&o(Shape::Area(1, 9))) == 9
        && size(&o(Shape::Area(9, 1))) == 9
        && size(&o(Shape::Area(3, 4))) == 12
        && matches!(o(Shape::Line(2)), Shape::Line(2))
        && !matches!(o(Shape::Point), Shape::Line(_) | Shape::Area(..))
        && rank(o(1)) == 1
        && rank(o(2)) == 2
        && rank(o(7)) == 3
}

fn branches() -> bool {
    fn first(value: Option<u32>) -> u32 {
        let Some(number) = value else {
            return 0;
        };
        number
    }
    let chosen = if o(3_u32) > 2 { 10_u32 } else { 20 };
    let found = if let Some(number) = o(Some(5_u32)) {
        number + 1
    } else {
        0
    };
    let block = {
        let inner = o(4_u32);
        inner * inner
    };
    chosen == 10 && found == 6 && block == 16 && first(o(None)) == 0 && first(o(Some(9))) == 9
}

fn loops() -> bool {
    fn first_over(limit: u32, values: &[u32]) -> Option<u32> {
        for value in values {
            if *value > limit {
                return Some(*value);
            }
        }
        None
    }
    let mut halvings = 0_u32;
    let mut value: u64 = o(0x1_0000_0000);
    while value > 1 {
        value /= 2;
        halvings += 1;
    }
    let mut doubled: u32 = o(1);
    let rounds = loop {
        if doubled >= 1000 {
            break doubled;
        }
        doubled *= 2;
    };
    let values = o([3, 30, 300]);
    halvings == 32
        && rounds == 1024
        && first_over(10, &values) == Some(30)
        && first_over(1000, &values).is_none()
}

fn calls() -> bool {
    type Step = fn(u32) -> u32;
    const fn twice(value: u32) -> u32 {
        value * 2
    }
    fn next(value: u32) -> u32 {
        value + 1
    }
    fn applied(step: Step, value: u32) -> u32 {
        step(step(value))
    }
    const EIGHT: u32 = twice(4);
    static TABLE: [u32; 3] = [2, 3, EIGHT];
    const _: () = assert!(EIGHT == 8);
    let step: Step = if o(true) { next } else { twice };
    let sum: u32 = TABLE.iter().sum();
    twice(o(21)) == 42 && applied(step, 5) == 7 && applied(o(twice), 5) == 20 && sum == 13
}

fn methods() -> bool {
    #[derive(Clone, Copy, PartialEq, Eq)]
    struct Amount(u32);
    impl Amount {
        const NONE: Self = Self(0);
        fn more(self, by: u32) -> Self {
            Self(self.0 + by)
        }
    }
    let amount = o(Amount(5));
    let copy = amount;
    let other = amount.more(1);
    amount == copy && amount != other && other.more(4).0 == 10 && Amount::NONE.0 == 0
}

fn references() -> bool {
    fn larger<'a>(one: &'a u32, other: &'a u32) -> &'a u32 {
        if *one > *other { one } else { other }
    }
    fn raised(value: &mut u32) {
        *value += 1;
    }
    let (mut small, large) = (o(3_u32), o(8_u32));
    raised(&mut small);
    let place: *const u32 = &raw const small;
    let same: *const u32 = &small;
    *larger(&small, &large) == 8 && small == 4 && place == same
}

fn traits() -> bool {
    trait Counter {
        type Count;
        fn count(&self) -> Self::Count;
    }
    struct Bytes<const N: usize>([u8; N]);
    impl<const N: usize> Counter for Bytes<N> {
        type Count = usize;
        fn count(&self) -> usize {
            self.0.iter().filter(|byte| **byte != 0).count()
        }
    }
    fn counted<C: Counter>(counter: &C) -> C::Count {
        counter.count()
    }
    fn applied(step: impl Fn(u32) -> u32, value: u32) -> u32 {
        step(value)
    }
    let by = o(3_u32);
    counted(&o(Bytes([1, 0, 2, 0, 3]))) == 3
        && counted(&o(Bytes([0; 2]))) == 0
        && applied(|value| value * by, 5) == 15
}

fn errors() -> bool {
    fn halved(value: u32) -> Result<u32, u32> {
        if value & 1 == 0 {
            Ok(value / 2)
        } else {
            Err(value)
        }
    }
    fn quartered(value: u32) -> Result<u32, u32> {
        halved(halved(value)?)
    }
    fn never() -> ! {
        loop {
            core::hint::spin_loop();
        }
    }
    let chosen: u32 = if o(true) { 1 } else { never() };
    quartered(o(12)) == Ok(3)
        && quartered(o(6)) == Err(3)
        && quartered(o(5)) == Err(5)
        && chosen == 1
}

fn texts() -> bool {
    let text: &str = o("ok\n");
    let bytes = o(b"\x00\xffz");
    text.len() == 3
        && text.as_bytes()[2] == b'\n'
        && text.as_bytes()[0] == b'o'
        && bytes.len() == 3
        && bytes[1] == 0xff
        && bytes[2] == b'z'
}

fn macros() -> bool {
    macro_rules! sum {
        ($one:expr) => { $one };
        ($one:expr, $($more:expr),+) => { $one + sum!($($more),+) };
    }
    sum!(o(1_u32)) == 1 && sum!(o(1_u32), 2, 3) == 6
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_test_passes() {
        assert_eq!(failed().map(|test| test.name), None);
    }
}
