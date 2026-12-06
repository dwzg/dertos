/* QEMU virt (RV32). The machine has only RAM, at 0x80000000, where
   execution starts; the first part of it stands in for flash. */
MEMORY
{
  FLASH (rx) : ORIGIN = 0x80000000, LENGTH = 1M
  RAM (rw)   : ORIGIN = 0x80100000, LENGTH = 1M
}
