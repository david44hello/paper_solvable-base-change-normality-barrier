<!-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -->
# Solvable Base Change Core Engines (Lean 4.35.0)

Standalone, zero-custom-definition pure-Mathlib `v4.35.0` formalization of the five unconditional mathematical pillars of Sections 2–7 and Appendix A of *Langlands Base Change Breaks the Normality Barrier in Solvable Extensions* ([Concept DOI `10.5281/zenodo.25184769`](https://doi.org/10.5281/zenodo.25184769)).

## Quick Verification

From this `lean/` directory (with Lean `v4.35.0` via `elan` and Mathlib `v4.35.0` fetched):

```bash
bash scripts/check.sh
```

This checks:
1. `sha256sum -c FROZEN_STATEMENTS_SHA256SUMS` (frozen statements, proof modules, claim map, axiom probe, and comparator config).
2. `python3 -B scripts/audit.py --scan` (zero forbidden constructs across all `.lean` files; sole intentional `sorry` in `RegistryChallenge.lean`).
3. `lake build SolvableBaseChange RegistrySolution RegistryChallenge` (cold compilation in `module` mode).
4. `python3 -B scripts/audit.py` (`lake env lean PrintAxioms.lean` confirming all 20 mapped declarations depend strictly on `[propext, Classical.choice, Quot.sound]`).

## Independent Kernel Replay

To replay compiled `.olean` modules through native `leanchecker` and full-export checkers:

```bash
bash scripts/kernel_replay.sh run
bash scripts/kernel_replay.sh verify
```

## Layout

- `RegistryChallenge.lean` — Zero-custom-definition pure-Mathlib target theorem `SolvableBaseChangeTarget.solvable_base_change_core_engines` (sole intentional `sorry`).
- `RegistrySolution.lean` — Complete proof of `SolvableBaseChangeTarget.solvable_base_change_core_engines` from `SolvableBaseChange`.
- `comparator.json` — Comparator specification (`definition_names: []`, `enable_nanoda: true`, standard axioms only).
- `SolvableBaseChange/` — Unconditional pure-Mathlib library (`Defs/Core.lean` and `Proofs/{InfinitesimalAndWeil,PrimitiveAndPerm,Rank4And5,LocalPeeling,ApplicationsCore,AppendixA5}.lean`).
- `CLAIM_MAP.tsv`, `PrintAxioms.lean`, `FROZEN_STATEMENTS_SHA256SUMS`, `formalization.yaml`, `WHAT_TO_READ.md`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
