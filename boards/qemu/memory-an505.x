/* QEMU mps2-an505 (Cortex-M33). DeRTOS runs in the secure state, so these
   are the secure aliases of the two static RAM blocks. */
MEMORY
{
  FLASH (rx) : ORIGIN = 0x10000000, LENGTH = 4M
  RAM (rw)   : ORIGIN = 0x38000000, LENGTH = 2M
}
