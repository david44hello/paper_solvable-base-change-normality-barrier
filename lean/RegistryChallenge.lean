-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.Count
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Unregularized Local Langlands Monodromy Peeling, Primitive Solvable Semidirect Reduction, Rank-4/5 Virtual Satake Cancellation, Unipotent Subspace Stabilization, and Central A5 Projective Classification for Solvable Base Change

Zero-custom-definition pure-Mathlib `v4.35.0` standalone target for the five
unconditional pure-Mathlib mathematical pillars backing Theorems A--D and
Appendix A (Sections 2--7 and Appendix A: Lemmas 2.2, 6.1, 6.4, 7.4, 7.7;
Propositions 7.1, A.1; Corollary 7.5; and Sections 3.1, 4.3--4.4, 5.2--5.4) of
*Langlands Base Change Breaks the Normality Barrier in Solvable Extensions*.

With zero custom definitions, zero custom interface structures, and zero custom
axioms, it establishes five coupled pure-Mathlib theorems:

1. **Local Langlands semisimple Weil support recovery and unregularized `SL₂`
   monodromy-kernel endpoint peeling (Lemmas 2.2, 6.1, 6.4):**
   - `Lemma 2.2`: equal-length uniqueness, unequal-length nesting, and full
     injectivity of pointwise semisimple Weil support multiplicity on multisets
     of unitary generic blocks `(b, h)` with `-1/2 < b < 1/2`, `h ≥ 1`.
   - `Lemma 6.1`: minimum monodromy-kernel endpoint `e = b + (h - 1)/2` on a
     nonempty paired multiset occurs at `b ≤ 0` in the unique half-open bucket
     `((h - 2)/2, (h - 1)/2]`, yielding full strong-induction peeling injectivity
     recovering exact `SL₂` monodromy lengths without regularity.
   - `Lemma 6.4`: infinite vertical progression of solutions to
     `exp(-s * log q) = z₀` along a single vertical line escaping any finite
     set of horizontal lines.

2. **Primitive solvable semidirect reduction `G = N ⋉ H`, permutation-character
   decomposition, and Frobenius cycle Euler identity (Sections 3.1, 4.3--4.4):**
   - `Section 3.1`: prime-index normal subgroup splits a transitive finite
     `G`-orbit into `1` or `p` equal-size orbits.
   - `Section 4.3`: in a finite solvable group `G` with maximal core-free
     subgroup `H` and minimal nontrivial normal subgroup `N`, `N` is elementary
     abelian, `G = N ⋉ H` with regular `N`-action on `G / H`, and any
     prime-index normal `J ⊴ H` yields `N ⋉ J ⊴ G` with strict closure-degree
     drops `|H| < |G|` and `|N| * |J| < |G|`.
   - `Section 4.4`: exact complex permutation-character decomposition
     `permChar H g = ∑_{λ ∈ N̂} (|H_λ|/|H|) Ind_{N ⋉ H_λ}^G λ̃(g)` and Frobenius
     cycle Euler polynomial `∏_{j < f} (1 - ζ^j X α) = 1 - (X α)^f` with
     exact cycle-power trace formula.

3. **Rank-4 (`2 + 2`) and rank-5 (`2 + 3`, `2 + 2 + 1`) virtual Satake
   cancellation, division-free Laurent identities, and three-CM common descent
   (Sections 5.2--5.4):**
   - `Section 5.2`: exact rank-`4` `2 + 2` exterior-square cancellation on
     4-root multisets, order-at-`1` dichotomy `x = 1 ∨ x * b = a`, and dual
     recovery.
   - `Section 5.3`: rank-`5` `2 + 3` exterior-square duality `∧² B = b B^\vee`
     and virtual cancellation; rank-`5` `2 + 2 + 1` division-free Laurent
     identities `U_k, V_k` for all `k : ℕ`, full 5-root virtual identity, and
     unconditional 3-element multiset elimination
     `{a/x, x*b, c²} = {a, b, c²y²/x} → a = x*b ∧ y² = x` (`x ≠ 1`).
   - `Section 5.4`: three freely acting involutions with pairwise compatible
     two-element fibres yield a unique common descent `ρ ∈ D₁ ∩ D₂ ∩ D₃`.

4. **Unipotent subspace stabilization, `Sym^m` exponents, and degree-2 Siegel
   spin/standard exponents (Proposition 7.1, Lemma 7.4, Corollary 7.5):**
   - `Lemma 7.4`: over any characteristic-`0` field `K`, a unipotent operator
     `T : Module.End K V` (`(T - 1)^N = 0`) with `T^k(W) ≤ W` (`k ≥ 1`)
     stabilizes `W`.
   - `Proposition 7.1`: `Sym^m` infinitesimal exponent list length `m + 1`,
     distinctness (`Nodup`), and `m/2 + ℤ` lattice membership.
   - `Corollary 7.5`: for weight `k ≥ 3`, degree-2 Siegel spin exponents
     `±(2k - 3)/2, ±1/2` (`Nodup` in `3/2 + ℤ`) and standard exponents
     `k - 1, k - 2, 0, 2 - k, 1 - k` (`Nodup` in `ℤ`) satisfy the 6-pairwise-sum
     identity.

5. **Finite central extensions of `A₅`, concrete `SU(2)` half-turns, `SO(4)`
   5-cycle golden roots, and 9-type projective character-norm separation
   (Lemma 7.7, Proposition A.1):**
   - `|A₅| = 60`, `[A₅, A₅] = A₅`, and for every finite central extension
     `π : H →* A₅`, `π(H') = A₅`, `H' ⊔ ker π = ⊤`, `H'` is perfect, and
     `H' ≤ N` whenever `H / N` is solvable.
   - Klein-four central lift commutator `κ² = 1` and concrete `SU(2)` half-turns
     `i σ₁, i σ₂` with `[i σ₁, i σ₂] = -I₂`.
   - `SO(4)` 5-cycle traces `1 + 2 cos(2π/5)` and `1 + 2 cos(6π/5)` are the
     two distinct roots of `X² - X - 1 = 0`.
   - All 9 projective irreducible `|tr|²` profiles over the five conjugacy
     classes of `A₅` (class sizes `(1, 15, 20, 12, 12)`) have class-weighted
     sum `60` (inner product `1`) and are pairwise distinct within each `κ`-row.

External cited theorems from the Langlands program (Arthur--Clozel cyclic
transfer, HLTT/Varma/AHTW Galois attachments, Rankin--Selberg/Shahidi/Belt/Takeda
analytic `L`-function properties, Newton--Thorne symmetric powers,
Ramakrishnan/Kim--Shahidi transfers, Pitale--Saha--Schmidt Siegel lifts,
Pilloni--Stroh modularity, Tate lifting, Brauer induction, and Wiener--Ikehara)
remain outside this pure-Mathlib comparison.
-/

@[expose] public section

namespace SolvableBaseChangeTarget

open scoped BigOperators

/-- Unified zero-custom-definition theorem establishing the five unconditional
pure-Mathlib mathematical pillars of Sections 2--7 and Appendix A (Lemmas 2.2,
6.1, 6.4, 7.4, 7.7; Propositions 7.1, A.1; Corollary 7.5; and Sections 3.1,
4.3--4.4, 5.2--5.4) of *Langlands Base Change Breaks the Normality Barrier in
Solvable Extensions*. -/
theorem solvable_base_change_core_engines :
    -- Pure-Mathlib local shorthands (zero custom declarations in environment)
    let UGBlock := { p : ℝ × ℕ // -(1 / 2 : ℝ) < p.1 ∧ p.1 < (1 / 2 : ℝ) ∧ 1 ≤ p.2 }
    let leftEnd : UGBlock → ℝ := fun blk => blk.1.1 - ((blk.1.2 : ℝ) - 1) / 2
    let rightEnd : UGBlock → ℝ := fun blk => blk.1.1 + ((blk.1.2 : ℝ) - 1) / 2
    let supportMultiset : UGBlock → Multiset ℝ := fun blk =>
      (((List.range blk.1.2).map fun j : ℕ => leftEnd blk + (j : ℝ)) : Multiset ℝ)
    let supportMult : Multiset UGBlock → ℝ → ℕ := fun M x =>
      letI := Classical.decEq ℝ
      (M.bind supportMultiset).count x
    let negBlock : UGBlock → UGBlock := fun blk =>
      ⟨(-blk.1.1, blk.1.2), neg_lt_neg blk.2.2.1, neg_lt.mp blk.2.1, blk.2.2.2⟩
    let isPaired : Multiset UGBlock → Prop := fun M =>
      letI := Classical.decEq UGBlock
      ∀ blk : UGBlock, M.count blk = M.count (negBlock blk)
    let ofMultiset : {M : Type} → [CommGroup M] → Multiset M → MonoidAlgebra ℤ M :=
      fun S => (S.map fun g => MonoidAlgebra.single g (1 : ℤ)).sum
    let scaleSpec : {M : Type} → [CommGroup M] → M → MonoidAlgebra ℤ M → MonoidAlgebra ℤ M :=
      fun x v => MonoidAlgebra.single x (1 : ℤ) * v
    let extSq3 : {M : Type} → [CommGroup M] → M → M → M → Multiset M :=
      fun {M} [_] r0 r1 r2 => ({r0 * r1, r0 * r2, r1 * r2} : Multiset M)
    let extSq4 : {M : Type} → [CommGroup M] → M → M → M → M → Multiset M :=
      fun {M} [_] r0 r1 r2 r3 => ({r0 * r1, r0 * r2, r0 * r3, r1 * r2, r1 * r3, r2 * r3} : Multiset M)
    let extSq5 : {M : Type} → [CommGroup M] → M → M → M → M → M → Multiset M :=
      fun {M} [_] r0 r1 r2 r3 r4 =>
        ({r0 * r1, r0 * r2, r0 * r3, r0 * r4, r1 * r2, r1 * r3, r1 * r4,
          r2 * r3, r2 * r4, r3 * r4} : Multiset M)
    let laurentU : {M : Type} → [CommGroup M] → ℕ → M → MonoidAlgebra ℤ M := fun {_} [_] => fun
      | 0, _ => MonoidAlgebra.single 1 (1 : ℤ)
      | k + 1, x => -∑ j ∈ Finset.range k, MonoidAlgebra.single (x ^ (j + 1)) (1 : ℤ)
    let laurentV : {M : Type} → [CommGroup M] → ℕ → M → MonoidAlgebra ℤ M :=
      fun {_} [_] k x => ∑ j ∈ Finset.range k, MonoidAlgebra.single (x ^ j) (1 : ℤ)
    let permChar : {G : Type} → [Group G] → Subgroup G → G → ℂ :=
      fun {G} [_] H g => (Nat.card {x : G ⧸ H // g • x = x} : ℂ)
    let indChar : {G : Type} → [Group G] → [Fintype G] → (K : Subgroup G) → (K → ℂ) → G → ℂ :=
      fun {G} [_] [_] K ψ g =>
        letI := Classical.decPred (fun y : G => y ∈ K)
        ((Nat.card K : ℂ)⁻¹) *
          ∑ x : G, if h : x⁻¹ * g * x ∈ K then ψ ⟨x⁻¹ * g * x, h⟩ else 0
    let a5ClassSize : Fin 5 → ℕ := ![1, 15, 20, 12, 12]
    let a5SqAbsTrace : ℝ → ℝ → Fin 9 → Fin 5 → ℝ := fun a5 b5 t c =>
      let a : ℝ := (![3, -1, 0, a5, b5] : Fin 5 → ℝ) c
      let b : ℝ := (![3, -1, 0, b5, a5] : Fin 5 → ℝ) c
      match t.val with
      | 0 => 1
      | 1 => a ^ 2
      | 2 => b ^ 2
      | 3 => (1 + a) * (1 + b)
      | 4 => (a ^ 2 - a - 1) ^ 2
      | 5 => 1 + a
      | 6 => 1 + b
      | 7 => (1 + a) * (a - 1) ^ 2
      | _ => (1 + a) * b ^ 2
    -- Pillar 1: Local Langlands Weil Support Recovery & Unregularized Monodromy Peeling (Lems 2.2, 6.1, 6.4)
    ((∀ blk1 blk2 : UGBlock,
        blk1.1.2 = blk2.1.2 →
        (∃ k : ℤ, leftEnd blk1 - leftEnd blk2 = k) →
        blk1 = blk2) ∧
      (∀ blk1 blk2 : UGBlock,
        blk1.1.2 ≤ blk2.1.2 →
        (∃ k : ℤ, leftEnd blk1 - leftEnd blk2 = k) →
        leftEnd blk2 ≤ leftEnd blk1 ∧ rightEnd blk1 ≤ rightEnd blk2) ∧
      (∀ M1 M2 : Multiset UGBlock,
        (∀ x : ℝ, supportMult M1 x = supportMult M2 x) →
        M1 = M2) ∧
      (∀ M : Multiset UGBlock, isPaired M → M ≠ 0 →
        ∃ blk ∈ M, blk.1.1 ≤ 0 ∧ ∀ blk' ∈ M, rightEnd blk ≤ rightEnd blk') ∧
      (∀ blk : UGBlock, blk.1.1 ≤ 0 →
        (((blk.1.2 : ℝ) - 2) / 2 < rightEnd blk ∧ rightEnd blk ≤ ((blk.1.2 : ℝ) - 1) / 2)) ∧
      (∀ blk1 blk2 : UGBlock,
        blk1.1.1 ≤ 0 → blk2.1.1 ≤ 0 → rightEnd blk1 = rightEnd blk2 → blk1 = blk2) ∧
      (∀ M1 M2 : Multiset UGBlock,
        isPaired M1 → isPaired M2 →
        M1.map rightEnd = M2.map rightEnd →
        M1 = M2) ∧
      (∀ (q : ℝ) (z0 : ℂ), 1 < q → z0 ≠ 0 →
        ∃ s0 : ℂ,
          (∀ k : ℤ,
            let sk : ℂ := s0 + ((2 * Real.pi * (k : ℝ) / Real.log q : ℝ) : ℂ) * Complex.I
            Complex.exp (-sk * ((Real.log q : ℝ) : ℂ)) = z0 ∧ sk.re = s0.re) ∧
          (∀ F : Finset ℝ, ∃ k : ℤ,
            (s0 + ((2 * Real.pi * (k : ℝ) / Real.log q : ℝ) : ℂ) * Complex.I).im ∉ F))) ∧
    -- Pillar 2: Primitive Solvable Semidirect Reduction & Permutation-Character / Cycle Euler (Secs 3.1, 4.3--4.4)
    ((∀ (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X]
        (N : Subgroup G), N.Normal → Nat.Prime N.index →
        Nonempty X → MulAction.IsPretransitive G X →
        Nat.card (MulAction.orbitRel.Quotient N X) = 1 ∨
          (Nat.card (MulAction.orbitRel.Quotient N X) = N.index ∧
            ∀ x : X, Nat.card (MulAction.orbit N x) * N.index = Nat.card X)) ∧
      (∀ (G : Type) [Group G] [Fintype G], Group.IsSolvable G →
        ∀ (H N : Subgroup G),
          IsCoatom H →
          (∀ K : Subgroup G, K.Normal → K ≤ H → K = ⊥) →
          N.Normal → N ≠ ⊥ →
          (∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N) →
          ((∀ x y : N, x * y = y * x) ∧
            ∃ p : ℕ, Nat.Prime p ∧ ∀ x : N, x ^ p = 1) ∧
          (N ⊓ H = ⊥ ∧ N ⊔ H = ⊤ ∧
            Nat.card G = Nat.card N * Nat.card H ∧
            ∀ x y : G ⧸ H, ∃! n : N, (n : G) • x = y) ∧
          (H ≠ ⊥ →
            ∃ (J : Subgroup G), J ≤ H ∧
              (∀ h ∈ H, ∀ j ∈ J, h * j * h⁻¹ ∈ J) ∧
              Nat.Prime (Nat.card H / Nat.card J) ∧
              (N ⊔ J).Normal ∧
              (N ⊔ J).index = Nat.card H / Nat.card J ∧
              Nat.card H < Nat.card G ∧
              Nat.card N * Nat.card J < Nat.card G)) ∧
      (∀ (G : Type) [Group G] [Fintype G] (N H : Subgroup G)
        (hN_norm : N.Normal), (∀ x y : N, x * y = y * x) →
        N ⊓ H = ⊥ → N ⊔ H = ⊤ →
        ∃ (chars : Finset (N →* ℂ))
          (stab : (N →* ℂ) → Subgroup G)
          (ext : ∀ lam : N →* ℂ, ↥(N ⊔ stab lam) →* ℂ),
          (∀ lam : N →* ℂ, lam ∈ chars ↔ ∀ n : N, lam n ≠ 0) ∧
          (∀ lam h, h ∈ stab lam ↔ h ∈ H ∧ ∀ n : N,
            lam ⟨h⁻¹ * n.1 * h, hN_norm.conj_mem' n.1 n.2 h⟩ = lam n) ∧
          (∀ lam (n : N) (h : stab lam),
            ext lam ⟨n.1 * h.1,
              Subgroup.mul_mem _ (Subgroup.mem_sup_left n.2) (Subgroup.mem_sup_right h.2)⟩ =
                lam n) ∧
          (∀ g : G,
            permChar H g =
              ∑ lam ∈ chars,
                ((Nat.card (stab lam) : ℂ) / (Nat.card H : ℂ)) *
                  indChar (N ⊔ stab lam) (fun y => ext lam y) g)) ∧
      (∀ (f : ℕ), 1 ≤ f → ∀ (X α : ℂ),
        (∏ j : Fin f,
          (1 - Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (f : ℂ)) * X * α) =
            1 - (X * α) ^ f) ∧
        (∀ k : ℕ,
          ∑ j : Fin f,
            (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (f : ℂ)) * α) ^ k =
              if f ∣ k then (f : ℂ) * α ^ k else 0))) ∧
    -- Pillar 3: Rank-4 & Rank-5 Virtual Satake Cancellation, Laurent Identities & 3-CM Descent (Secs 5.2--5.4)
    ((∀ (M : Type) [CommGroup M] [DecidableEq M] (a1 a2 b1 b2 x : M),
        let a := a1 * a2
        let b := b1 * b2
        let R : Multiset M := {a1, a2, b1, b2}
        let Y : Multiset M := {a1, a2, x * b1, x * b2}
        (scaleSpec x⁻¹ (ofMultiset (extSq4 a1 a2 (x * b1) (x * b2))) -
            ofMultiset (extSq4 a1 a2 b1 b2) =
          (MonoidAlgebra.single (a * x⁻¹) (1 : ℤ) - MonoidAlgebra.single a (1 : ℤ)) +
          (MonoidAlgebra.single (b * x) (1 : ℤ) - MonoidAlgebra.single b (1 : ℤ))) ∧
        (∀ ordNum ordU : ℤ,
          ordNum ≤ 0 →
          -(if a = b then (1 : ℤ) else 0) ≤ ordU →
          ordNum - ordU =
            (if x = 1 then (-1 : ℤ) else 0) + (if x * b = a then (-1 : ℤ) else 0) -
              ((-1 : ℤ) + (if a = b then (-1 : ℤ) else 0)) →
          x = 1 ∨ x * b = a) ∧
        (x * b = a → (Y.map Inv.inv).map (fun g => a * g) = R)) ∧
      (∀ (M : Type) [CommGroup M] [DecidableEq M] (a1 a2 b1 b2 b3 x : M),
        let a := a1 * a2
        let b := b1 * b2 * b3
        let R : Multiset M := {a1, a2, b1, b2, b3}
        let Y : Multiset M := {a1, a2, x * b1, x * b2, x * b3}
        (extSq3 b1 b2 b3 = (({b1, b2, b3} : Multiset M).map Inv.inv).map (fun g => b * g)) ∧
        (scaleSpec x⁻¹ (ofMultiset (extSq5 a1 a2 (x * b1) (x * b2) (x * b3))) -
            ofMultiset (extSq5 a1 a2 b1 b2 b3) +
            scaleSpec (b * x) (ofMultiset (Y.map Inv.inv) - ofMultiset (R.map Inv.inv)) =
          MonoidAlgebra.single (a * x⁻¹) (1 : ℤ) - MonoidAlgebra.single a (1 : ℤ))) ∧
      (∀ (M : Type) [CommGroup M] (a1 a2 b1 b2 c x : M) (k : ℕ),
        let a := a1 * a2
        let b := b1 * b2
        let y := x ^ k
        let R : Multiset M := {a1, a2, b1, b2, c}
        let Y : Multiset M := {a1, a2, x * b1, x * b2, y * c}
        let one : MonoidAlgebra ℤ M := MonoidAlgebra.single (1 : M) (1 : ℤ)
        ((MonoidAlgebra.single x⁻¹ (1 : ℤ) - one) * laurentU k x =
          MonoidAlgebra.single (x ^ ((k : ℤ) - 1)) (1 : ℤ) - one) ∧
        ((MonoidAlgebra.single x (1 : ℤ) - one) * laurentV k x =
          MonoidAlgebra.single (x ^ k) (1 : ℤ) - one) ∧
        ((MonoidAlgebra.single (x ^ ((k : ℤ) - 1)) (1 : ℤ) - one) * laurentU k x +
            (MonoidAlgebra.single (x ^ k) (1 : ℤ) - one) * laurentV k x =
          MonoidAlgebra.single (x ^ (2 * (k : ℤ) - 1)) (1 : ℤ) - one) ∧
        (scaleSpec x⁻¹ (ofMultiset (extSq5 a1 a2 (x * b1) (x * b2) (y * c))) -
            ofMultiset (extSq5 a1 a2 b1 b2 c) -
            (MonoidAlgebra.single c (1 : ℤ) * laurentU k x) *
              (scaleSpec x⁻¹ (ofMultiset Y) - ofMultiset R) -
            (MonoidAlgebra.single c (1 : ℤ) * laurentV k x) *
              (ofMultiset Y - ofMultiset R) =
          (MonoidAlgebra.single (a * x⁻¹) (1 : ℤ) - MonoidAlgebra.single a (1 : ℤ)) +
          (MonoidAlgebra.single (b * x) (1 : ℤ) - MonoidAlgebra.single b (1 : ℤ)) +
          (MonoidAlgebra.single (c * c) (1 : ℤ) -
            MonoidAlgebra.single (c * c * x ^ (2 * (k : ℤ) - 1)) (1 : ℤ)))) ∧
      (∀ (M : Type) [CommGroup M] (a b c x y : M),
        x ≠ 1 →
        ({a * x⁻¹, x * b, c * c} : Multiset M) = {a, b, c * c * y * y * x⁻¹} →
        a = x * b ∧ y * y = x) ∧
      (∀ (G X : Type) [CommGroup G] [MulAction G X]
        (eta1 eta2 eta3 : G) (rho1 rho2 rho3 : X),
        eta1 ^ 2 = 1 → eta2 ^ 2 = 1 → eta3 ^ 2 = 1 →
        (∀ (ρ : X) (a b c : Fin 2),
          (eta1 ^ a.val * eta2 ^ b.val * eta3 ^ c.val) • ρ = ρ → a = 0 ∧ b = 0 ∧ c = 0) →
        (∃ a b : Fin 2, rho2 = (eta1 ^ a.val * eta2 ^ b.val) • rho1) →
        (∃ a c : Fin 2, rho3 = (eta1 ^ a.val * eta3 ^ c.val) • rho1) →
        (∃ b c : Fin 2, rho3 = (eta2 ^ b.val * eta3 ^ c.val) • rho2) →
        ∃! ρ : X,
          (ρ = rho1 ∨ ρ = eta1 • rho1) ∧
          (ρ = rho2 ∨ ρ = eta2 • rho2) ∧
          (ρ = rho3 ∨ ρ = eta3 • rho3))) ∧
    -- Pillar 4: Unipotent Subspace Stabilization & Sym^m / Siegel Exponents (Prop 7.1, Lem 7.4, Cor 7.5)
    ((∀ (K V : Type) [Field K] [CharZero K] [AddCommGroup V] [Module K V]
        (T : Module.End K V) (W : Submodule K V) (k : ℕ),
        1 ≤ k →
        (∃ N : ℕ, (T - 1) ^ N = 0) →
        (∀ w ∈ W, (T ^ k) w ∈ W) →
        (∀ w ∈ W, T w ∈ W)) ∧
      (∀ (u v : ℝ) (m : ℕ), v < u → (∃ d : ℤ, u - v = d) → (∃ n : ℤ, u = (1 : ℝ) / 2 + n) →
        let L := (List.range (m + 1)).map fun j : ℕ => ((m - j : ℕ) : ℝ) * u + (j : ℝ) * v
        L.length = m + 1 ∧ L.Nodup ∧ (∀ x ∈ L, ∃ z : ℤ, x = (m : ℝ) / 2 + z)) ∧
      (∀ k : ℤ, 3 ≤ k →
        let x0 : ℝ := ((2 * k - 3 : ℤ) : ℝ) / 2
        let x1 : ℝ := (1 : ℝ) / 2
        let x2 : ℝ := -((1 : ℝ) / 2)
        let x3 : ℝ := -(((2 * k - 3 : ℤ) : ℝ) / 2)
        let spin : List ℝ := [x0, x1, x2, x3]
        let std : List ℝ := [((k - 1 : ℤ) : ℝ), ((k - 2 : ℤ) : ℝ), 0, ((2 - k : ℤ) : ℝ), ((1 - k : ℤ) : ℝ)]
        spin.Nodup ∧
        (∀ x ∈ spin, ∃ z : ℤ, x = (3 : ℝ) / 2 + z) ∧
        std.Nodup ∧
        (∀ x ∈ std, ∃ z : ℤ, x = (z : ℝ)) ∧
        ({x0 + x1, x0 + x2, x0 + x3, x1 + x2, x1 + x3, x2 + x3} : Multiset ℝ) =
          (std : Multiset ℝ) + ({(0 : ℝ)} : Multiset ℝ))) ∧
    -- Pillar 5: Central A₅ Extensions, SU(2) Half-Turns, SO(4) Golden Roots & 9-Type Character Separation (Lem 7.7, Prop A.1)
    ((Fintype.card (alternatingGroup (Fin 5)) = 60 ∧
        commutator (alternatingGroup (Fin 5)) = ⊤) ∧
      (∀ (H : Type) [Group H] [Fintype H]
        (π : H →* alternatingGroup (Fin 5)),
        Function.Surjective π →
        π.ker ≤ Subgroup.center H →
        (Subgroup.map π (commutator H) = ⊤) ∧
        (commutator H ⊔ π.ker = ⊤) ∧
        (⁅commutator H, commutator H⁆ = commutator H) ∧
        (∀ (N : Subgroup H) [N.Normal], Group.IsSolvable (H ⧸ N) → commutator H ≤ N)) ∧
      (∀ (J : Type) [Group J] (a b : J),
        a ^ 2 ∈ Subgroup.center J →
        b ^ 2 ∈ Subgroup.center J →
        a * b * a⁻¹ * b⁻¹ ∈ Subgroup.center J →
        (a * b * a⁻¹ * b⁻¹) ^ 2 = 1) ∧
      (let g1 : Matrix (Fin 2) (Fin 2) ℂ := ![![0, Complex.I], ![Complex.I, 0]]
       let g2 : Matrix (Fin 2) (Fin 2) ℂ := ![![0, -1], ![1, 0]]
       g1 ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ Matrix.det g1 = 1 ∧
       g2 ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ Matrix.det g2 = 1 ∧
       g1 ^ 2 = -1 ∧ g2 ^ 2 = -1 ∧
       g1 * g2 * g1⁻¹ * g2⁻¹ = -1) ∧
      (let a5 : ℝ := 1 + 2 * Real.cos (4 * Real.pi / 5 - 2 * Real.pi / 5)
       let b5 : ℝ := 1 + 2 * Real.cos (2 * Real.pi / 5 + 4 * Real.pi / 5)
       a5 ^ 2 - a5 - 1 = 0 ∧ b5 ^ 2 - b5 - 1 = 0 ∧
       a5 + b5 = 1 ∧ a5 * b5 = -1 ∧ a5 ≠ b5) ∧
      (∀ a5 b5 : ℝ,
        a5 ^ 2 - a5 - 1 = 0 → b5 ^ 2 - b5 - 1 = 0 →
        a5 + b5 = 1 → a5 * b5 = -1 → a5 ≠ b5 →
        (∀ t : Fin 9, ∑ c : Fin 5, (a5ClassSize c : ℝ) * a5SqAbsTrace a5 b5 t c = 60) ∧
        (∀ t1 t2 : Fin 9,
          (t1.val < 5 ↔ t2.val < 5) →
          (∀ c : Fin 5, a5SqAbsTrace a5 b5 t1 c = a5SqAbsTrace a5 b5 t2 c) →
          t1 = t2))) := by
  sorry

end SolvableBaseChangeTarget
