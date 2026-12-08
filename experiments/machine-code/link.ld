ENTRY(checksum_with)
SECTIONS
{
  . = 0x20010000;
  .text : { *(.text .text.*) }
  . = ALIGN(16);
  .rodata : { *(.rodata .rodata.* .srodata .srodata.*) }
  /DISCARD/ : { *(.comment) *(.riscv.attributes) *(.eh_frame*) *(.debug*) *(.note*) }
}
