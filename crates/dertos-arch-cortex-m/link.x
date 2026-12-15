/* Linker script for DeRTOS on Cortex-M.

   The board provides `memory.x`, which defines the memory regions FLASH and
   RAM. */

INCLUDE memory.x

ENTRY(dertos_reset)

__stack_top = ORIGIN(RAM) + LENGTH(RAM);

/* An NMI is a fault, unless the program has a handler for it: a kernel
   image has one that halts (ADR 0038), and the first stage of a device has
   one that goes on (ADR 0037). */
PROVIDE(dertos_nmi = dertos_fault);

/* Most programs leave the RAM as it is after a reset. The first stage of a
   device whose chip checks its RAM clears it first (ADR 0045). */
PROVIDE(dertos_clear = dertos_cleared);

SECTIONS
{
  .vector_table ORIGIN(FLASH) :
  {
    KEEP(*(.vector_table));
  } > FLASH

  .text :
  {
    *(.text .text.*);
  } > FLASH

  .rodata : ALIGN(4)
  {
    *(.rodata .rodata.*);
    . = ALIGN(4);
  } > FLASH

  .data : ALIGN(4)
  {
    __sdata = .;
    *(.data .data.*);
    . = ALIGN(4);
    __edata = .;
  } > RAM AT > FLASH

  __sidata = LOADADDR(.data);

  .bss (NOLOAD) : ALIGN(4)
  {
    __sbss = .;
    *(.bss .bss.* COMMON);
    . = ALIGN(4);
    __ebss = .;
  } > RAM

  /* The trailer of the code region: the number of bytes of the image and
     their checksum. `cargo xtask` writes both once the program is linked
     (ADR 0022). A program that reaches the trailer fails the link. */
  .trailer ORIGIN(FLASH) + LENGTH(FLASH) - 8 :
  {
    QUAD(0);
  } > FLASH

  /DISCARD/ :
  {
    *(.ARM.exidx .ARM.exidx.* .ARM.extab .ARM.extab.*);
  }
}
