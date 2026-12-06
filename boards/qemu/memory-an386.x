/* QEMU mps2-an386 (Cortex-M4). */
MEMORY
{
  FLASH (rx) : ORIGIN = 0x00000000, LENGTH = 4M
  RAM (rw)   : ORIGIN = 0x20000000, LENGTH = 4M
}
