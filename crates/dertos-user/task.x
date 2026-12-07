/* Linker script for a DeRTOS task, on every architecture.

   The system provides `memory.x`, which defines the memory regions FLASH
   and RAM of this task: its code region and its data region. A task
   without variables has no data region, and RAM is empty. Execution starts
   at the beginning of FLASH. What does not fit fails the link. */

INCLUDE memory.x

ENTRY(dertos_task_start)

SECTIONS
{
  .text ORIGIN(FLASH) :
  {
    KEEP(*(.text.dertos_task_start));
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
    *(.eh_frame .eh_frame_hdr);
  }
}
