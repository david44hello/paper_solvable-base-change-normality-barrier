# Langlands Base Change Breaks the Normality Barrier in Solvable Extensions

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 14, 2026; This version: December 17, 2026)  
**Preprint:** [Zenodo (v2): 10.5281/zenodo.25349506](https://doi.org/10.5281/zenodo.25349506) ([latest version: 10.5281/zenodo.25184769](https://doi.org/10.5281/zenodo.25184769)) | [Hexagon 2612.02004](https://hexagonmath.org/2612.02004)

## Abstract

For any finite solvable Galois extension L/F of totally real or CM number fields and any intermediate field E—without assuming E/F is normal, restricting the Galois group, or imposing polarization—I construct strong isobaric base change from F to E for every regular algebraic cuspidal representation of GL_n with n ≤ 5. In arbitrary rank, strong base change holds whenever each cuspidal constituent over L has at most one irreducible Galois summand of dimension greater than one at one coefficient prime, and unbounded-degree cuspidal automorphic induction holds under the same condition together with regularity of the combined infinity types above every base embedding, matching all local Langlands parameters. Without regularity, agreement at almost all places determines every local parameter, including monodromy, in all ranks for unitary base change, induction, and Artin matches. Applications yield all symmetric powers, non-regular tensors, genus-two Siegel lifts, and joint Sato–Tate and Chebotarev equidistribution. Selected algebraic and combinatorial steps of the proofs are verified in Lean.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_solvable-base-change-normality-barrier/tree/main/lean (preserved verbatim from tag `v2.01`; checked with Lean 4, lake comparator, and nanoda). This is a partial formalization covering selected unconditional algebraic and combinatorial core pillars of Sections 2–7 and Appendix A (20 mapped declarations in `SolvableBaseChange`, with no custom Lean axioms). The full automorphic and Langlands base-change theorems of the paper are not formalized here. See [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for the exact scope.

Theorem numbers as in version 2 of the paper.

## Files

- `paper/solvable_base_change_normality_barrier_v2.pdf` — Preprint manuscript PDF (`v2`, 38 pages; MD5 `406951a281234fe17b318c41e2a74c06`).
- `paper/solvable_base_change_normality_barrier_v2.tex` — Complete standalone public LaTeX source (`v2`; MD5 `92c1fe67fdeb74bf8b9f617a9ce7e553`).
- `lean/` — Partial Lean 4 formalization (`SolvableBaseChange`; preserved verbatim from tag `v2.01`).
- `SHA256SUMS` — SHA-256 checksums for all tracked repository files.

## Rights

- **Paper and LaTeX source (`paper/`):** Copyright (C) Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization (`lean/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).
