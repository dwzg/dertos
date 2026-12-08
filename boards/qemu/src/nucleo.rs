//! What the NUCLEO-U575ZI-Q needs before the kernel starts: its clocks.
//!
//! The chip (STM32U575) starts on an internal oscillator of 4 MHz. At that
//! rate a kernel entry takes most of a millisecond, and the scenarios,
//! which count in milliseconds, would print other times than on the
//! emulated machines. So the processor is given 160 MHz, the fastest that
//! the chip allows: the same oscillator, multiplied by its first
//! phase-locked loop.
//!
//! The kernel's clock is the counter of the processor (SysTick), which has
//! 24 bits: at the rate of the processor it would run out ten times a
//! second, and the kernel would be entered that often for nothing. The
//! chip can let the counter count its slow internal oscillator of 32 kHz
//! instead, with which it lasts eight minutes. That oscillator is within
//! a few percent of its rate and no better.
//!
//! The registers and their bits are those of the chip's reference manual
//! (RM0456) and of the vendor's device header.

const RCC: usize = 0x4602_0C00;
const RCC_CR: usize = RCC;
const RCC_CFGR1: usize = RCC + 0x1C;
const RCC_PLL1CFGR: usize = RCC + 0x28;
const RCC_PLL1DIVR: usize = RCC + 0x34;
const RCC_AHB3ENR: usize = RCC + 0x94;
const RCC_CCIPR1: usize = RCC + 0xE0;
const RCC_BDCR: usize = RCC + 0xF0;
const PWR_VOSR: usize = 0x4602_080C;
const PWR_DBPR: usize = 0x4602_0828;
const FLASH_ACR: usize = 0x4002_2000;

/// The loop is on, and it has locked.
const PLL1ON: u32 = 1 << 24;
const PLL1RDY: u32 = 1 << 25;
/// The system clock is the output of the loop, and the chip says so.
const SW_PLL1: u32 = 0b11;
const SWS_PLL1: u32 = 0b11 << 2;
/// The loop takes the oscillator that the chip starts on, undivided, which
/// is between 4 and 8 MHz; so does the booster below. Its output for the
/// system clock is on.
const PLL1_FROM_MSIS: u32 = 0b01 | 1 << 18;
/// Times 80 is 320 MHz inside the loop; divided by two for each output.
const PLL1_TIMES_80_BY_2: u32 = 79 | 1 << 9 | 1 << 16 | 1 << 24;
/// The power controller has a clock.
const PWREN: u32 = 1 << 2;
/// The highest of the four core voltages, which 160 MHz needs, and that
/// it is reached.
const VOS_RANGE_1: u32 = 0b11 << 16;
const VOSRDY: u32 = 1 << 15;
/// The booster that the chip needs above 55 MHz, and that it is ready.
const BOOSTEN: u32 = 1 << 18;
const BOOSTRDY: u32 = 1 << 14;
/// The register of the slow oscillators may be written.
const DBP: u32 = 1;
/// The slow internal oscillator is on, and it runs.
const LSION: u32 = 1 << 26;
const LSIRDY: u32 = 1 << 27;
/// The counter of the processor counts the slow internal oscillator when
/// it is told to count its reference clock.
const SYSTICK_FROM_LSI: u32 = 0b01 << 22;
/// Four cycles of waiting for a read of flash, which 160 MHz needs, and
/// reading ahead.
const LATENCY_4: u32 = 4 | 1 << 8;

/// Sets the bits `set` of the register at `address`, and waits until all
/// of `reached` read as set.
///
/// A chip on which one of them never does stays here. Nothing ends that
/// yet: the board has no watchdog so far.
fn set(address: usize, set: u32, reached: u32) {
    let register = address as *mut u32;
    // SAFETY: the chip has this register, which the kernel may write
    // before any task runs, and it is no memory.
    unsafe {
        register.write_volatile(register.read_volatile() | set);
        while register.read_volatile() & reached != reached {}
    }
}

/// Gives the processor 160 MHz, and its counter 32 kHz to count. The
/// order is the one that the reference manual asks for: the voltage and
/// the waiting for flash go up before the rate does.
// IMPLEMENTS: REQ-PORT-002
pub fn start() {
    set(RCC_AHB3ENR, PWREN, PWREN);
    set(PWR_VOSR, VOS_RANGE_1, VOSRDY);
    set(RCC_PLL1CFGR, PLL1_FROM_MSIS, PLL1_FROM_MSIS);
    set(PWR_VOSR, BOOSTEN, BOOSTRDY);
    // SAFETY: as in `set`; the loop is off, so its factors may be written.
    unsafe { (RCC_PLL1DIVR as *mut u32).write_volatile(PLL1_TIMES_80_BY_2) };
    set(FLASH_ACR, LATENCY_4, LATENCY_4);
    set(RCC_CR, PLL1ON, PLL1RDY);
    set(RCC_CFGR1, SW_PLL1, SWS_PLL1);
    set(PWR_DBPR, DBP, DBP);
    set(RCC_BDCR, LSION, LSIRDY);
    set(RCC_CCIPR1, SYSTICK_FROM_LSI, SYSTICK_FROM_LSI);
}
