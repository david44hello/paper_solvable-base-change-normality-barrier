<!-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -->
# Reading Guide

To audit the mathematical faithfulness and soundness of this formalization end-to-end, read the files in the following order:

1. **`RegistryChallenge.lean`** — The sole compared theorem `SolvableBaseChangeTarget.solvable_base_change_core_engines`, stated purely in Mathlib `v4.35.0` with zero custom definitions, zero custom interface structures, and zero custom axioms (`definition_names: []` in `comparator.json`), containing one intentional comparison placeholder.
2. **`RegistrySolution.lean`** — Exact signature-matched proof of `SolvableBaseChangeTarget.solvable_base_change_core_engines`, assembling all five pillars directly from the unconditional `SolvableBaseChange` library with zero open proofs and zero custom axioms.
3. **`CLAIM_MAP.tsv` & `PrintAxioms.lean`** — Complete 20-row index mapping the unified target theorem and its 19 supporting unconditional declarations to Sections 2–7 and Appendix A of *Langlands Base Change Breaks the Normality Barrier in Solvable Extensions*, together with automated `#print axioms` verification.
4. **Unconditional Proof Library (`SolvableBaseChange/`):**
   - `Defs/Core.lean` — Shared definitions for unitary generic blocks (`UGBlock`), virtual Satake spectra in `MonoidAlgebra ℤ G`, Laurent operators `laurentU`/`laurentV`, permutation/induced characters, `Sym^m`/Siegel exponents, and `A₅` projective character profiles.
   - `Proofs/InfinitesimalAndWeil.lean` — Proof of Lemma 2.2 semisimple Weil support injectivity.
   - `Proofs/LocalPeeling.lean` — Proofs of Lemma 6.1 unregularized monodromy-kernel endpoint peeling injectivity and Lemma 6.4 vertical pole progressions.
   - `Proofs/PrimitiveAndPerm.lean` — Proofs of Section 3.1 prime-cyclic orbit dichotomy, Section 4.3 primitive solvable semidirect reduction, and Section 4.4 complex permutation-character and Frobenius cycle Euler identities.
   - `Proofs/Rank4And5.lean` — Proofs of Section 5.2 rank-4 `2+2` and Section 5.3 rank-5 `2+3`/`2+2+1` virtual Satake cancellation, Laurent identities, 3-element multiset elimination, and Section 5.4 three-involution common descent.
   - `Proofs/ApplicationsCore.lean` — Proofs of Lemma 7.4 characteristic-zero unipotent subspace stabilization, Proposition 7.1 `Sym^m` exponents, and Corollary 7.5 degree-2 Siegel exponents.
   - `Proofs/AppendixA5.lean` — Proofs of Lemma 7.7 & Proposition A.1 finite central extensions of `A₅`, Klein-four commutator `κ² = 1`, `SU(2)` half-turns, `SO(4)` golden roots, and 9-type projective character-norm separation.
5. **`formalization.yaml` & `scripts/`** — Metadata, scope disclosure (clearly separating external cited Langlands results outside this comparison), `scripts/check.sh`, `scripts/audit.py`, and `scripts/kernel_replay.sh`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
