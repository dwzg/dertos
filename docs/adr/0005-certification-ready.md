# ADR 0005: Certification-ready development

Date: 2026-12-06. Status: accepted.

## TL;DR

DeRTOS is developed the way the functional-safety standard IEC 61508 and the security standard IEC 62443 expect: numbered requirements, evidence for each, hazard and threat analyses kept current. No certificate is claimed.

## ELI5

It is like keeping your homework neat and showing your working from the first day, although no teacher is checking yet. When one does, nothing has to be done again.

## Decision

DeRTOS is developed so that a later assessment against IEC 61508 (functional
safety, aiming at the practices for SIL 2 to SIL 3) and IEC 62443-4-2
(security of industrial components) needs no retrofitting. No assessor is
involved yet and no certificate is claimed.

From the first commit:

- Requirements are numbered and kept in `docs/requirements/`.
- Every requirement is traced to its implementation and to evidence (proof,
  model check or test). `cargo xtask trace` fails if a link is missing.
- The hazard analysis (`docs/safety/`) and threat model (`docs/security/`)
  are changed in the same change as the feature that affects them.
- Everything trusted rather than proven, and every assumption, is written
  down in `docs/verification/`.
- `main` never contains an unfinished proof.

## Limits

- The standard texts are paid documents and are not in this repository. The
  process follows their publicly described practices. Documents here cite
  clause numbers at most, never the text.
- No safety-qualified compiler is used (see ADR 0006). The compiler is part
  of the trusted base.
