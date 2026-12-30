# Langlands Base Change Breaks the Normality Barrier in Solvable Extensions

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/TUOBS.PIMAK  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25811641  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25184769  
**Hexagon Math:** https://hexagonmath.org/2612.02004

## Abstract

For any finite solvable Galois extension L/F of totally real or CM number fields and any intermediate field E—without assuming E/F is normal, restricting the Galois group, or imposing polarization—I construct strong isobaric base change from F to E for every regular algebraic cuspidal representation of GL_n with n ≤ 5. In arbitrary rank, strong base change holds whenever each cuspidal constituent over L has at most one irreducible Galois summand of dimension greater than one at one coefficient prime, and unbounded-degree cuspidal automorphic induction holds under the same condition together with regularity of the combined infinity types above every base embedding, matching all local Langlands parameters. Without regularity, agreement at almost all places determines every local parameter, including monodromy, in all ranks for unitary base change, induction, and Artin matches. Applications yield all symmetric powers, non-regular tensors, genus-two Siegel lifts, and joint Sato–Tate and Chebotarev equidistribution.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_solvable-base-change-normality-barrier/tree/main/lean (preserved verbatim from tag `v2.01`; checked with Lean 4, lake comparator, and nanoda). This is a partial formalization covering selected unconditional algebraic and combinatorial core pillars of Sections 2–7 and Appendix A (20 mapped declarations in `SolvableBaseChange`, with no custom Lean axioms). The full automorphic and Langlands base-change theorems of the paper are not formalized here. See [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for the exact scope.

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_solvable-base-change-normality-barrier/

## Contents

- `paper/solvable_base_change_normality_barrier_v3.pdf`: the paper (v3, 38 pages).
- `paper/solvable_base_change_normality_barrier_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 22:25:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982367** (`2026-12-30 22:29:46 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
