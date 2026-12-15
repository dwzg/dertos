//! What the NUCLEO-U575ZI-Q needs before the kernel starts: its clocks,
//! the pin and the rate of its UART, and the pins and the rate of its I2C
//! bus; and what it does when the kernel lets it sleep.
//!
//! The chip (STM32U575) starts on an internal oscillator of 4 MHz. At that
//! rate a kernel entry takes most of a millisecond, and the scenarios,
//! which count in milliseconds, would print other times than on the
//! emulated machines. So the processor is given 160 MHz, the fastest that
//! the chip allows: the same oscillator, multiplied by its first
//! phase-locked loop.
//!
//! The kernel's clock is the chip's real-time clock in binary mode, a
//! counter of 32 bits that counts the board's crystal of 32 768 Hz (ADR
//! 0036). The processor's own counter stops in the chip's Stop modes; the
//! real-time clock runs on in them, and its alarm wakes the chip. A
//! crystal keeps its rate to some parts in a hundred thousand, and the
//! independent watchdog counts another oscillator. While the debug probe
//! holds the processor, the real-time clock waits, as the processor's
//! counter does: the time that printing takes is not the system's.
//!
//! How deep the chip sleeps is the kernel's decision (ADR 0019); the board
//! has two sleep states, the deeper of which only the watchdog works in:
//!
//! 1. Sleep with the flash powered down: the processor waits, the devices
//!    run on.
//! 2. Stop 2: every clock but the slow ones stops, and memory and the
//!    registers of the devices keep what they hold. The chip wakes on the
//!    oscillator of 4 MHz that it started on, and the board gives the
//!    processor its 160 MHz again before the kernel goes on. The power
//!    controller is told of Stop 2 for the sleep only: a chip that has been
//!    in it and is still told of it answers no new connection of the debug
//!    probe until it is reset (ADR 0036).
//!
//! The waking times declared for them (`layout.rs`) are those of the
//! emulated boards, so that the kernel decides as it does there; the chip
//! wakes faster than declared, which is the safe side. The chip can be told
//! to keep clocks on in Stop for the debug probe. The probe does so itself
//! when it connects, and the board must not: a chip that is told never gets
//! into Stop 2, with a probe or without (ADR 0036).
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
//! A temperature and humidity sensor is wired to the chip's first I2C bus,
//! on pins 8 (clock) and 9 (data) of port B; the sensor's board pulls both
//! up. The bus counts the chip's internal oscillator of 16 MHz, on which
//! its timing does not depend on the rate given to the processor, and
//! runs at 100 kHz. A task that is given the bus only reads and writes
//! through it (`boards/qemu/i2c`, ADR 0035): its clock, its pins and its
//! timing are set here.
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
const RCC_AHB1ENR: usize = RCC + 0x88;
const RCC_AHB2ENR1: usize = RCC + 0x8C;
const RCC_AHB3ENR: usize = RCC + 0x94;
const RCC_APB1ENR1: usize = RCC + 0x9C;
const RCC_APB2ENR: usize = RCC + 0xA4;
const RCC_APB3ENR: usize = RCC + 0xA8;
const RCC_SRDAMR: usize = RCC + 0xD8;
const RCC_CCIPR1: usize = RCC + 0xE0;
const RCC_CCIPR3: usize = RCC + 0xE8;
const RCC_BDCR: usize = RCC + 0xF0;
const PWR_CR1: usize = 0x4602_0800;
const PWR_VOSR: usize = 0x4602_080C;
const PWR_DBPR: usize = 0x4602_0828;
/// The supply monitor: what it compares the supply with, and that it is on.
const PWR_SVMCR: usize = 0x4602_0810;
const PVDLS: u32 = 0b111 << 5;
const PVDLS_2_8_V: u32 = 0b101 << 5;
const PVDE: u32 = 1 << 4;
/// Its line to the interrupt: which edge counts, and that it is let through.
const EXTI_RTSR1: usize = 0x4602_2000;
const EXTI_IMR1: usize = 0x4602_2080;
const SUPPLY_LINE: u32 = 1 << 16;
const FLASH_ACR: usize = 0x4002_2000;
/// The error correction of the RAM that the system uses, and the bit that
/// says that it is on (ADR 0045).
const RAMCFG_M3CR: usize = 0x4002_6080;
const ECCE: u32 = 1;
/// The option bytes as they are loaded, and the bit that says that
/// software starts the watchdog, and not the reset.
const FLASH_OPTR: usize = 0x4002_2040;
const IWDG_SW: u32 = 1 << 16;
const FLASH_ECCR: usize = 0x4002_2030;
const ICACHE_CR: usize = 0x4003_0400;
const GPIOA_MODER: usize = 0x4202_0000;
const GPIOA_AFRH: usize = 0x4202_0024;
const GPIOB_MODER: usize = 0x4202_0400;
const GPIOB_OTYPER: usize = 0x4202_0404;
const GPIOB_PUPDR: usize = 0x4202_040C;
const GPIOB_AFRH: usize = 0x4202_0424;
const I2C1_CR1: usize = 0x4000_5400;
const I2C1_TIMINGR: usize = 0x4000_5410;
const USART1_CR1: usize = 0x4001_3800;
const USART1_BRR: usize = 0x4001_380C;
const USART1_ISR: usize = 0x4001_381C;
const USART1_TDR: usize = 0x4001_3828;
const DBGMCU_APB1FZR1: usize = 0xE004_4008;
const DBGMCU_APB3FZR: usize = 0xE004_4014;
const SCB_SCR: usize = 0xE000_ED10;
const NVIC_ISER: usize = 0xE000_E100;

/// The real-time clock, which is the kernel's clock, and its interrupt
/// line.
pub const RTC: usize = 0x4600_7800;
pub const RTC_LINE: u32 = 2;
const RTC_ICSR: usize = RTC + 0x0C;
const RTC_PRER: usize = RTC + 0x10;
const RTC_CR: usize = RTC + 0x18;
const RTC_WPR: usize = RTC + 0x24;
const RTC_ALRMAR: usize = RTC + 0x40;
const RTC_ALRMASSR: usize = RTC + 0x44;
const RTC_SCR: usize = RTC + 0x5C;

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
/// Four cycles of waiting for a read of flash, which 160 MHz needs, and
/// reading ahead.
const LATENCY_4: u32 = 4 | 1 << 8;
/// The chip keeps the instructions that it has read from flash.
const ICACHE_ON: u32 = 1;
/// Port A and the UART have a clock.
const GPIOAEN: u32 = 1;
const USART1EN: u32 = 1 << 14;
/// Pins 9 and 10, on which the UART sends and hears, are each two bits,
/// which are both set after a reset: without the lower one the pin belongs
/// to a device, and of the sixteen devices it can belong to, the UART is
/// the seventh.
const PIN_9_ANALOG: u32 = 1 << 18;
const PIN_9_OF_UART: u32 = 7 << 4;
const PIN_10_ANALOG: u32 = 1 << 20;
const PIN_10_OF_UART: u32 = 7 << 8;
/// The clock of the UART is that of the processor: 160 MHz by 694 is
/// 230 400 bits a second, to a part in a thousand.
const RATE: u32 = 694;
/// The UART is on, and it sends.
const UART_SENDS: u32 = 1 | 1 << 3;
/// The UART has sent what it was given.
const UART_SENT: u32 = 1 << 6;
/// The internal oscillator of 16 MHz is on, and it runs.
const HSION: u32 = 1 << 8;
const HSIRDY: u32 = 1 << 10;
/// The clock of the first I2C bus: two bits, of which `0b10` is the
/// oscillator of 16 MHz.
const I2C1_CLOCK: u32 = 0b11 << 10;
const I2C1_FROM_HSI16: u32 = 0b10 << 10;
/// Port B and the first I2C bus have a clock.
const GPIOBEN: u32 = 1 << 1;
const I2C1EN: u32 = 1 << 21;
/// Pins 8 and 9: two bits each for what the pin is, of which `0b10` lets a
/// device have it; one bit each for being only pulled low, never driven
/// high, as a bus needs; two bits each for the chip's own pull, none; four
/// bits each for the device, of which the bus is the fifth.
const PINS_8_9_MODE: u32 = 0b1111 << 16;
const PINS_8_9_OF_A_DEVICE: u32 = 0b1010 << 16;
const PINS_8_9_OPEN_DRAIN: u32 = 0b11 << 8;
const PINS_8_9_PULL: u32 = 0b1111 << 16;
const PINS_8_9_DEVICE: u32 = 0xFF;
const PINS_8_9_OF_I2C1: u32 = 0x44;
/// 100 kHz from 16 MHz: the prescaler, the time from the clock falling to
/// data, from data to the clock rising, and the clock high and low, as
/// the reference manual gives them for that rate.
const I2C_100_KHZ: u32 = 0x3042_0F13;
/// The timer that a task may have has a clock, which is the processor's.
const TIM6EN: u32 = 1 << 4;
/// The counter that a task may have counts the watchdog's oscillator: two
/// bits, of which `0b01` is that. It has a clock on its bus, and keeps
/// counting in Stop.
const LPTIM1_CLOCK: u32 = 0b11 << 10;
const LPTIM1_FROM_LSI: u32 = 0b01 << 10;
const LPTIM1EN: u32 = 1 << 11;
const LPTIM1AMEN: u32 = 1 << 11;
/// The bus is on.
const I2C_ON: u32 = 1;
/// The watchdog waits while the processor is stopped for the debug probe,
/// and so does the timer.
const DBG_IWDG_STOP: u32 = 1 << 12;
const DBG_TIM6_STOP: u32 = 1 << 4;
/// The crystal of 32 768 Hz is on, and it runs.
const LSEON: u32 = 1;
const LSERDY: u32 = 1 << 1;
/// The slow internal oscillator, which the watchdog counts, is on, and it
/// runs.
const LSION: u32 = 1 << 26;
const LSIRDY: u32 = 1 << 27;
/// The real-time clock counts the crystal, and is on; it has a clock on
/// its bus.
const RTCSEL: u32 = 0b11 << 8;
const RTCSEL_LSE: u32 = 0b01 << 8;
const RTCEN: u32 = 1 << 15;
const RTCAPBEN: u32 = 1 << 21;
/// The real-time clock keeps its bus clock in Stop, which its alarm needs
/// to wake the chip.
const RTCAPBAMEN: u32 = 1 << 21;
/// The two keys that let the real-time clock's registers be written.
const RTC_KEYS: [u32; 2] = [0xCA, 0x53];
/// The real-time clock stops for its settings, and says when it has; it
/// counts in binary, every tick of the crystal.
const RTC_INIT: u32 = 1 << 7;
const RTC_INITF: u32 = 1 << 6;
const RTC_BINARY: u32 = 0b11 << 8;
const RTC_BINARY_ONLY: u32 = 0b01 << 8;
const RTC_BY_1: u32 = 0;
/// Its counter is read as it is, not through a copy; its alarm, which is
/// off until the kernel sets it, interrupts.
const RTC_DIRECT: u32 = 1 << 5;
const RTC_ALARM_INTERRUPTS: u32 = 1 << 12;
/// The alarm compares all 32 bits of the counter, and none of the time of
/// day; its flag is cleared.
const RTC_NO_TIME_OF_DAY: u32 = 0x8080_8080;
const RTC_ALL_32_BITS: u32 = 32 << 24;
const RTC_ALARM_CAME: u32 = 1;
/// The real-time clock waits while the processor is stopped for the debug
/// probe, and so does the counter of the watchdog's oscillator.
const DBG_RTC_STOP: u32 = 1 << 30;
const DBG_LPTIM1_STOP: u32 = 1 << 17;
/// What the processor does on `wfi`: sleep, or with this bit the deep sleep
/// that the power controller says: Stop 2, or Stop 0 if it says none.
const SLEEPDEEP: u32 = 1 << 2;
const LPMS: u32 = 0b111;
const LPMS_STOP_2: u32 = 0b010;
/// The flash is powered down while the processor sleeps.
const SLEEP_PD: u32 = 1 << 14;
/// The flash has corrected a bit; cleared by writing it.
const CORRECTED: u32 = 1 << 30;
/// The two bits that say which clock the processor has.
const SWS: u32 = 0b11 << 2;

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

/// Writes `value` to the bits `mask` of the register at `address`, and
/// leaves its other bits.
fn change(address: usize, mask: u32, value: u32) {
    // SAFETY: as in `set`.
    let old = unsafe { core::ptr::read_volatile(address as *const u32) };
    write(address, old & !mask | value);
}

/// What this module, or the first stage before it, sets once for as long as
/// the system runs, each with the bits that nothing else changes: not the
/// chip, not the kernel, not a task that has a device (ADR 0044). The clock
/// and the voltage of the processor are set again after Stop, before they
/// are looked at. A task that has the device `ram` pauses the error
/// correction only between two kernel entries (ADR 0045).
pub const SETTINGS: &[(usize, u32)] = &[
    (RCC_CFGR1, u32::MAX),
    (RCC_PLL1CFGR, u32::MAX),
    (RCC_PLL1DIVR, u32::MAX),
    (RCC_AHB1ENR, u32::MAX),
    (RCC_AHB2ENR1, u32::MAX),
    (RCC_AHB3ENR, u32::MAX),
    (RCC_APB1ENR1, u32::MAX),
    (RCC_APB2ENR, u32::MAX),
    (RCC_APB3ENR, u32::MAX),
    (RCC_SRDAMR, u32::MAX),
    (RCC_CCIPR1, u32::MAX),
    (RCC_CCIPR3, u32::MAX),
    (RCC_BDCR, LSEON | RTCSEL | RTCEN | LSION),
    (PWR_VOSR, VOS_RANGE_1 | BOOSTEN),
    (PWR_SVMCR, u32::MAX),
    (EXTI_IMR1, u32::MAX),
    (FLASH_ACR, !SLEEP_PD),
    (GPIOA_MODER, u32::MAX),
    (GPIOA_AFRH, u32::MAX),
    (GPIOB_MODER, u32::MAX),
    (GPIOB_OTYPER, u32::MAX),
    (GPIOB_PUPDR, u32::MAX),
    (GPIOB_AFRH, u32::MAX),
    (RTC_PRER, u32::MAX),
    (RAMCFG_M3CR, ECCE),
];

/// Gives the first I2C bus its clock, its pins and its rate, and turns it
/// on.
fn bus() {
    set(RCC_CR, HSION, HSIRDY);
    change(RCC_CCIPR1, I2C1_CLOCK, I2C1_FROM_HSI16);
    set(RCC_APB1ENR1, I2C1EN, I2C1EN);
    set(RCC_AHB2ENR1, GPIOBEN, GPIOBEN);
    change(GPIOB_AFRH, PINS_8_9_DEVICE, PINS_8_9_OF_I2C1);
    set(GPIOB_OTYPER, PINS_8_9_OPEN_DRAIN, PINS_8_9_OPEN_DRAIN);
    change(GPIOB_PUPDR, PINS_8_9_PULL, 0);
    change(GPIOB_MODER, PINS_8_9_MODE, PINS_8_9_OF_A_DEVICE);
    // The timing is written while the bus is off.
    write(I2C1_TIMINGR, I2C_100_KHZ);
    write(I2C1_CR1, I2C_ON);
}

/// Has the counter that a task may have count the oscillator of the
/// watchdog. Starting the watchdog turns the oscillator on, but only for
/// the watchdog (ADR 0039).
// IMPLEMENTS: REQ-WDG-002
fn counter() {
    set(RCC_BDCR, LSION, LSIRDY);
    change(RCC_CCIPR3, LPTIM1_CLOCK, LPTIM1_FROM_LSI);
    set(RCC_APB3ENR, LPTIM1EN, LPTIM1EN);
    set(RCC_SRDAMR, LPTIM1AMEN, 0);
}

/// Has the chip compare its supply with a voltage in every sleep state, and
/// raise the interrupt of the device `supply` when the supply falls below
/// it. A supply that is below it already raises it now. The voltage is far
/// enough above what the chip needs to leave time for the safe state, and
/// below what the board gives it (ADR 0042).
// IMPLEMENTS: REQ-PWR-001
fn supply() {
    set(EXTI_RTSR1, SUPPLY_LINE, SUPPLY_LINE);
    set(EXTI_IMR1, SUPPLY_LINE, SUPPLY_LINE);
    change(PWR_SVMCR, PVDLS | PVDE, PVDLS_2_8_V | PVDE);
}

/// Lets the UART send to the debug probe and hear from it, and marks where
/// what it sends begins.
fn serial() {
    set(RCC_AHB2ENR1, GPIOAEN, GPIOAEN);
    set(RCC_APB2ENR, USART1EN, USART1EN);
    set(
        GPIOA_AFRH,
        PIN_9_OF_UART | PIN_10_OF_UART,
        PIN_9_OF_UART | PIN_10_OF_UART,
    );
    change(GPIOA_MODER, PIN_9_ANALOG | PIN_10_ANALOG, 0);
    write(USART1_BRR, RATE);
    write(USART1_CR1, UART_SENDS);
    for byte in MARK {
        write(USART1_TDR, u32::from(*byte));
        wait(USART1_ISR, UART_SENT);
    }
}

/// Gives the processor 160 MHz, in the order that the reference manual
/// asks for: the voltage and the waiting for flash go up before the rate
/// does. Each step that is already done is passed at once, so this also
/// brings the processor back after Stop, where the loop stops.
fn fast() {
    set(PWR_VOSR, VOS_RANGE_1, VOSRDY);
    set(RCC_PLL1CFGR, PLL1_FROM_MSIS, PLL1_FROM_MSIS);
    set(PWR_VOSR, BOOSTEN, BOOSTRDY);
    set(FLASH_ACR, LATENCY_4, LATENCY_4);
    set(RCC_CR, PLL1ON, PLL1RDY);
    set(RCC_CFGR1, SW_PLL1, SWS_PLL1);
    // The bus's oscillator, which Stop turns off.
    set(RCC_CR, HSION, HSIRDY);
}

/// Starts the crystal and the real-time clock that counts it, with the
/// interrupt of its alarm on. Its settings outlive a reset: they are made
/// anew at every start.
fn clock() {
    backup();
    set(RCC_BDCR, LSEON, LSERDY);
    change(RCC_BDCR, RTCSEL, RTCSEL_LSE);
    set(RCC_BDCR, RTCEN, 0);
    set(RCC_SRDAMR, RTCAPBAMEN, 0);
    for key in RTC_KEYS {
        write(RTC_WPR, key);
    }
    set(RTC_ICSR, RTC_INIT, RTC_INITF);
    change(RTC_ICSR, RTC_BINARY, RTC_BINARY_ONLY);
    write(RTC_PRER, RTC_BY_1);
    change(RTC_ICSR, RTC_INIT, 0);
    write(RTC_CR, RTC_DIRECT | RTC_ALARM_INTERRUPTS);
    write(RTC_ALRMAR, RTC_NO_TIME_OF_DAY);
    write(RTC_ALRMASSR, RTC_ALL_32_BITS);
    write(RTC_SCR, RTC_ALARM_CAME);
    set(NVIC_ISER, 1 << RTC_LINE, 0);
    // Not waited for: what a chip without a probe does with it is of no
    // matter.
    set(DBGMCU_APB3FZR, DBG_RTC_STOP | DBG_LPTIM1_STOP, 0);
}

/// Lets the backup domain be written: the real-time clock, and the backup
/// registers that hold the words that a system leaves for the first stage
/// (ADR 0037). The first stage calls this before it reads them.
pub fn backup() {
    set(RCC_AHB3ENR, PWREN, PWREN);
    set(PWR_DBPR, DBP, DBP);
    set(RCC_APB3ENR, RTCAPBEN, RTCAPBEN);
}

/// Gives the processor 160 MHz, unless it has them. The first stage calls
/// this too, which at the 4 MHz that the chip starts with would take some
/// seconds (ADR 0041). It leaves the instruction cache off: the cache would
/// show the first stage what was in the flash before it wrote there.
pub fn quick() {
    if !is_quick() {
        set(RCC_AHB3ENR, PWREN, PWREN);
        // The loop is off, so its factors may be written.
        write(RCC_PLL1DIVR, PLL1_TIMES_80_BY_2);
        fast();
    }
}

/// Whether the processor runs on the loop, at 160 MHz.
fn is_quick() -> bool {
    // SAFETY: as in `set`.
    unsafe { core::ptr::read_volatile(RCC_CFGR1 as *const u32) & SWS == SWS_PLL1 }
}

/// Whether the chip starts its watchdog at every reset, which is one of
/// its option bytes (ADR 0041).
// IMPLEMENTS: REQ-WDG-003
pub fn watched() -> bool {
    // SAFETY: as in `set`.
    unsafe { core::ptr::read_volatile(FLASH_OPTR as *const u32) & IWDG_SW == 0 }
}

/// Gives the processor 160 MHz, the kernel its clock, the UART its pin and
/// its rate, the I2C bus its pins and its rate, and the timer its clock.
// IMPLEMENTS: REQ-PORT-002
// IMPLEMENTS: REQ-SLP-005
pub fn start() {
    quick();
    set(ICACHE_CR, ICACHE_ON, ICACHE_ON);
    clock();
    // Not waited for: what a chip without a probe does with it is of no
    // matter.
    set(DBGMCU_APB1FZR1, DBG_IWDG_STOP | DBG_TIM6_STOP, 0);
    set(RCC_APB1ENR1, TIM6EN, TIM6EN);
    counter();
    supply();
    serial();
    bus();
}

/// Tells the processor how deep to sleep at its next `wfi`: at depth 0 it
/// only waits, at depth 1 the flash is powered down meanwhile, at depth 2
/// and more the chip goes into Stop 2.
// IMPLEMENTS: REQ-SLP-005
pub fn sleep(depth: usize) {
    let (deep, stop, flash) = match depth {
        0 => (0, 0, 0),
        1 => (0, 0, SLEEP_PD),
        _ => (SLEEPDEEP, LPMS_STOP_2, 0),
    };
    change(SCB_SCR, SLEEPDEEP, deep);
    change(PWR_CR1, LPMS, stop);
    change(FLASH_ACR, SLEEP_PD, flash);
}

/// Gives the processor its 160 MHz again if it has woken from Stop on the
/// oscillator that it started on, and takes Stop 2 back.
// IMPLEMENTS: REQ-SLP-005
pub fn awake() {
    if !is_quick() {
        fast();
        change(PWR_CR1, LPMS, 0);
    }
}

/// Takes back the report that the flash has corrected a bit, if there is
/// one: as long as it stands, the flash reports no place that it cannot
/// read (ADR 0037).
// IMPLEMENTS: REQ-FLT-003
pub fn report_again() {
    write(FLASH_ECCR, CORRECTED);
}
