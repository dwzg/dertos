/* Linker script for DeRTOS on RISC-V.

   The board provides `memory.x`, which defines the memory regions FLASH and
   RAM. Execution starts at the beginning of FLASH. */

INCLUDE memory.x

ENTRY(dertos_reset)

__stack_top = ORIGIN(RAM) + LENGTH(RAM);

SECTIONS
{
  .text ORIGIN(FLASH) :
  {
    KEEP(*(.text.dertos_reset));
    *(.text .text.*);
  } > FLASH

  .rodata : ALIGN(4)
  {
    *(.rodata .rodata.* .srodata .srodata.*);
    . = ALIGN(4);
  } > FLASH

  .data : ALIGN(4)
  {
    __sdata = .;
    *(.data .data.* .sdata .sdata.*);
    . = ALIGN(4);
    __edata = .;
  } > RAM AT > FLASH

  __sidata = LOADADDR(.data);

  .bss (NOLOAD) : ALIGN(4)
  {
    __sbss = .;
    *(.bss .bss.* .sbss .sbss.* COMMON);
    . = ALIGN(4);
    __ebss = .;
  } > RAM

  /DISCARD/ :
  {
    *(.eh_frame .eh_frame_hdr);
  }
}
