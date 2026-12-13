//! What the NUCLEO-U575ZI-Q needs before the kernel starts: its clocks,
//! and the pin and the rate of its UART.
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
//! The first UART of the chip sends on pin 9 of port A, which the board
//! wires to the debug probe; the probe passes the bytes on as a serial
//! port of the computer. A task that is given the UART only sends
//! (`boards/qemu/uart`): what a task may not reach, the clocks and the
//! pin, is set here, and so is the rate: 230 400 bits a second, the
//! fastest that the usual tools of a computer set for a serial port. A
//! byte is out in 43 microseconds, which the scenario that sends some
//! leaves room for (`irq-client`): the emulated UARTs take no time at all.
//!
//! A task may start the chip's watchdog (ADR 0034). The debug probe stops
//! the processor for every character that is printed, and the watchdog
//! would count on meanwhile: it is told to wait while the processor is
//! stopped for the probe. A chip that no probe stops is not affected.
//!
//! The registers and their bits are those of the chip's reference manual
//! (RM0456) and of the vendor's device header.

const RCC: usize = 0x4602_0C00;
const RCC_CR: usize = RCC;
const RCC_CFGR1: usize = RCC + 0x1C;
const RCC_PLL1CFGR: usize = RCC + 0x28;
const RCC_PLL1DIVR: usize = RCC + 0x34;
const RCC_AHB2ENR1: usize = RCC + 0x8C;
const RCC_AHB3ENR: usize = RCC + 0x94;
const RCC_APB2ENR: usize = RCC + 0xA4;
const RCC_CCIPR1: usize = RCC + 0xE0;
const RCC_BDCR: usize = RCC + 0xF0;
const PWR_VOSR: usize = 0x4602_080C;
const PWR_DBPR: usize = 0x4602_0828;
const FLASH_ACR: usize = 0x4002_2000;
const ICACHE_CR: usize = 0x4003_0400;
const GPIOA_MODER: usize = 0x4202_0000;
const GPIOA_AFRH: usize = 0x4202_0024;
const USART1_CR1: usize = 0x4001_3800;
const USART1_BRR: usize = 0x4001_380C;
const USART1_ISR: usize = 0x4001_381C;
const USART1_TDR: usize = 0x4001_3828;
const DBGMCU_APB1FZR1: usize = 0xE004_4008;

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
/// The chip keeps the instructions that it has read from flash.
const ICACHE_ON: u32 = 1;
/// Port A and the UART have a clock.
const GPIOAEN: u32 = 1;
const USART1EN: u32 = 1 << 14;
/// Pin 9 is one of two bits per pin, which are both set after a reset:
/// without the lower one the pin belongs to a device, and of the sixteen
/// devices it can belong to, the UART is the seventh.
const PIN_9_ANALOG: u32 = 1 << 18;
const PIN_9_OF_UART: u32 = 7 << 4;
/// The clock of the UART is that of the processor: 160 MHz by 694 is
/// 230 400 bits a second, to a part in a thousand.
const RATE: u32 = 694;
/// The UART is on, and it sends.
const UART_SENDS: u32 = 1 | 1 << 3;
/// The UART has sent what it was given.
const UART_SENT: u32 = 1 << 6;
/// The watchdog waits while the processor is stopped for the debug probe.
const DBG_IWDG_STOP: u32 = 1 << 12;

/// What the UART sends first. Until the pin is the UART's, nothing holds
/// the wire, and the debug probe hears noise on it as bytes; whoever
/// listens takes what comes after this (`cargo xtask board`).
const MARK: &[u8] = b"uart\n";

/// Sets the bits `set` of the register at `address`, and waits until all
/// of `reached` read as set.
fn set(address: usize, set: u32, reached: u32) {
    let register = address as *mut u32;
    // SAFETY: the chip has this register, which the kernel may write
    // before any task runs, and it is no memory.
    unsafe { core::ptr::write_volatile(register, core::ptr::read_volatile(register) | set) };
    wait(address, reached);
}

/// Waits until all of `reached` read as set in the register at `address`.
///
/// A chip on which one of them never does stays here. Nothing ends that:
/// a task starts the watchdog, later. A product that needs it from the
/// reset on has the chip start it then (ADR 0034).
fn wait(address: usize, reached: u32) {
    // SAFETY: as in `set`.
    while unsafe { core::ptr::read_volatile(address as *const u32) } & reached != reached {}
}

/// Writes `value` to the register at `address`.
fn write(address: usize, value: u32) {
    // SAFETY: as in `set`.
    unsafe { core::ptr::write_volatile(address as *mut u32, value) };
}

/// Lets the UART send to the debug probe, and marks where what it sends
/// begins.
fn serial() {
    set(RCC_AHB2ENR1, GPIOAEN, GPIOAEN);
    set(RCC_APB2ENR, USART1EN, USART1EN);
    set(GPIOA_AFRH, PIN_9_OF_UART, PIN_9_OF_UART);
    // SAFETY: as in `set`.
    let mode = unsafe { core::ptr::read_volatile(GPIOA_MODER as *const u32) };
    write(GPIOA_MODER, mode & !PIN_9_ANALOG);
    write(USART1_BRR, RATE);
    write(USART1_CR1, UART_SENDS);
    for byte in MARK {
        write(USART1_TDR, u32::from(*byte));
        wait(USART1_ISR, UART_SENT);
    }
}

/// Gives the processor 160 MHz, its counter 32 kHz to count, and the UART
/// its pin and its rate. The order is the one that the reference manual
/// asks for: the voltage and the waiting for flash go up before the rate
/// does.
// IMPLEMENTS: REQ-PORT-002
pub fn start() {
    set(RCC_AHB3ENR, PWREN, PWREN);
    set(PWR_VOSR, VOS_RANGE_1, VOSRDY);
    set(RCC_PLL1CFGR, PLL1_FROM_MSIS, PLL1_FROM_MSIS);
    set(PWR_VOSR, BOOSTEN, BOOSTRDY);
    // The loop is off, so its factors may be written.
    write(RCC_PLL1DIVR, PLL1_TIMES_80_BY_2);
    set(FLASH_ACR, LATENCY_4, LATENCY_4);
    set(RCC_CR, PLL1ON, PLL1RDY);
    set(RCC_CFGR1, SW_PLL1, SWS_PLL1);
    set(ICACHE_CR, ICACHE_ON, ICACHE_ON);
    set(PWR_DBPR, DBP, DBP);
    set(RCC_BDCR, LSION, LSIRDY);
    set(RCC_CCIPR1, SYSTICK_FROM_LSI, SYSTICK_FROM_LSI);
    // Not waited for: what a chip without a probe does with it is of no
    // matter.
    set(DBGMCU_APB1FZR1, DBG_IWDG_STOP, 0);
    serial();
}
