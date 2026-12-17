# Langlands Base Change Breaks the Normality Barrier in Solvable Extensions

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 14, 2026; This version: December 17, 2026)  
**Preprint:** [Zenodo (v2): 10.5281/zenodo.25349506](https://doi.org/10.5281/zenodo.25349506) ([latest version: 10.5281/zenodo.25184769](https://doi.org/10.5281/zenodo.25184769)) | [Hexagon 2612.02004](https://hexagonmath.org/2612.02004)

## Abstract

For any finite solvable Galois extension L/F of totally real or CM number fields and any intermediate field E—without assuming E/F is normal, restricting the Galois group, or imposing polarization—I construct strong isobaric base change from F to E for every regular algebraic cuspidal representation of GL_n with n ≤ 5. In arbitrary rank, strong base change holds whenever each cuspidal constituent over L has at most one irreducible Galois summand of dimension greater than one at one coefficient prime, and unbounded-degree cuspidal automorphic induction holds under the same condition together with regularity of the combined infinity types above every base embedding, matching all local Langlands parameters. Without regularity, agreement at almost all places determines every local parameter, including monodromy, in all ranks for unitary base change, induction, and Artin matches. Applications yield all symmetric powers, non-regular tensors, genus-two Siegel lifts, and joint Sato–Tate and Chebotarev equidistribution. Selected algebraic and combinatorial steps of the proofs are verified in Lean.

## Lean 4 Formalization

Selected algebraic and combinatorial steps of the proofs are formalized in Lean 4 (zero custom axioms; checked with `lake comparator` using `nanoda 0.4.32`) at tag `v2.01`:  
[https://github.com/david44hello/paper_solvable-base-change-normality-barrier/tree/v2.01/lean](https://github.com/david44hello/paper_solvable-base-change-normality-barrier/tree/v2.01/lean)

## Files

- `paper/solvable_base_change_normality_barrier_v2.pdf` — Preprint manuscript PDF (`v2`, 38 pages; MD5 `406951a281234fe17b318c41e2a74c06`).
- `paper/solvable_base_change_normality_barrier_v2.tex` — Complete standalone public LaTeX source (`v2`; MD5 `92c1fe67fdeb74bf8b9f617a9ce7e553`).
- `SHA256SUMS` — SHA-256 checksums for all tracked repository files.

## Rights

© 2026 Dave Goel. All rights reserved for the paper and its LaTeX source on `main`. The Lean 4 code at tag `v2.01` is licensed under the Apache License 2.0 (see `LICENSE` at that tag).
