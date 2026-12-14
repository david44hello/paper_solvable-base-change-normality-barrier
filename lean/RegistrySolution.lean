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
import SolvableBaseChange
import Mathlib.Tactic

/-! # Solution Module for Solvable Base Change Core Engines

Proves `SolvableBaseChangeTarget.solvable_base_change_core_engines` from the
unconditional pure-Mathlib `SolvableBaseChange` library (`Defs/Core`,
`Proofs/{InfinitesimalAndWeil,PrimitiveAndPerm,Rank4And5,LocalPeeling,ApplicationsCore,AppendixA5}`)
using only Lean's three standard axioms.
-/

@[expose] public section

namespace SolvableBaseChangeTarget

open scoped BigOperators

private abbrev SubUG := { p : ℝ × ℕ // -(1 / 2 : ℝ) < p.1 ∧ p.1 < (1 / 2 : ℝ) ∧ 1 ≤ p.2 }

private def toUG (x : SubUG) : SolvableBaseChange.UGBlock :=
  ⟨x.1.1, x.1.2, x.2.1, x.2.2.1, x.2.2.2⟩

private def ofUG (b : SolvableBaseChange.UGBlock) : SubUG :=
  ⟨(b.b, b.h), b.hb_lo, b.hb_hi, b.hh⟩

private def ugEquiv : SubUG ≃ SolvableBaseChange.UGBlock where
  toFun := toUG
  invFun := ofUG
  left_inv x := by rcases x with ⟨⟨b, h⟩, h1, h2, h3⟩; rfl
  right_inv b := by rcases b with ⟨b, h, h1, h2, h3⟩; rfl

private lemma map_toUG_injective : Function.Injective (Multiset.map toUG) := by
  intro M1 M2 h
  have h' := congrArg (Multiset.map ofUG) h
  have hid : (ofUG ∘ toUG) = id := funext ugEquiv.left_inv
  rw [Multiset.map_map, Multiset.map_map, hid, Multiset.map_id, Multiset.map_id] at h'
  exact h'

private lemma count_map_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : Multiset α) (x : α) :
    (M.map e).count (e x) = M.count x := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.count_cons, ih, e.injective.eq_iff]

private lemma extSq3_eq {M : Type} [CommGroup M] (r0 r1 r2 : M) :
    ({r0 * r1, r0 * r2, r1 * r2} : Multiset M) = SolvableBaseChange.extSqList [r0, r1, r2] := by
  simp [SolvableBaseChange.extSqList]
  ac_rfl

private lemma extSq4_eq {M : Type} [CommGroup M] (r0 r1 r2 r3 : M) :
    ({r0 * r1, r0 * r2, r0 * r3, r1 * r2, r1 * r3, r2 * r3} : Multiset M) =
      SolvableBaseChange.extSqList [r0, r1, r2, r3] := by
  simp [SolvableBaseChange.extSqList]
  ac_rfl

private lemma extSq5_eq {M : Type} [CommGroup M] (r0 r1 r2 r3 r4 : M) :
    ({r0 * r1, r0 * r2, r0 * r3, r0 * r4, r1 * r2, r1 * r3, r1 * r4,
      r2 * r3, r2 * r4, r3 * r4} : Multiset M) =
      SolvableBaseChange.extSqList [r0, r1, r2, r3, r4] := by
  simp [SolvableBaseChange.extSqList]
  ac_rfl

private lemma pairwiseSums4_eq (x0 x1 x2 x3 : ℝ) :
    ({x0 + x1, x0 + x2, x0 + x3, x1 + x2, x1 + x3, x2 + x3} : Multiset ℝ) =
      SolvableBaseChange.pairwiseSums [x0, x1, x2, x3] := by
  simp [SolvableBaseChange.pairwiseSums]
  ac_rfl

private lemma a5Row_is_plus_iff (t : Fin 9) :
    SolvableBaseChange.a5TypeRow (SolvableBaseChange.a5TypeEquiv.symm t) = .plus ↔ t.val < 5 := by
  fin_cases t <;> decide

private lemma a5Row_eq_iff (t1 t2 : Fin 9) :
    SolvableBaseChange.a5TypeRow (SolvableBaseChange.a5TypeEquiv.symm t1) =
      SolvableBaseChange.a5TypeRow (SolvableBaseChange.a5TypeEquiv.symm t2) ↔
      (t1.val < 5 ↔ t2.val < 5) := by
  have h1 := a5Row_is_plus_iff t1
  have h2 := a5Row_is_plus_iff t2
  cases hr1 : SolvableBaseChange.a5TypeRow (SolvableBaseChange.a5TypeEquiv.symm t1) <;>
    cases hr2 : SolvableBaseChange.a5TypeRow (SolvableBaseChange.a5TypeEquiv.symm t2)
  · simp [h1.mp hr1, h2.mp hr2]
  · have hb : ¬ t2.val < 5 := fun h => by rw [h2.mpr h] at hr2; cases hr2
    simp [h1.mp hr1, hb]
  · have ha : ¬ t1.val < 5 := fun h => by rw [h1.mpr h] at hr1; cases hr1
    simp [ha, h2.mp hr2]
  · have ha : ¬ t1.val < 5 := fun h => by rw [h1.mpr h] at hr1; cases hr1
    have hb : ¬ t2.val < 5 := fun h => by rw [h2.mpr h] at hr2; cases hr2
    simp [ha, hb]

/-- Proof of the unified zero-custom-definition theorem for the five unconditional
pure-Mathlib mathematical pillars of Sections 2--7 and Appendix A. -/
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
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Pillar 1: Lemmas 2.2, 6.1, 6.4
    have h22 := SolvableBaseChange.lem_2_2_weil_support_nested_and_injective_proved
    have h61a := SolvableBaseChange.lem_6_1_local_peel_min_and_bucket_proved
    have h61b := SolvableBaseChange.lem_6_1_local_peel_injective_proved
    have h64 := SolvableBaseChange.lem_6_4_finite_rational_vertical_poles_proved
    have liftPair : ∀ M : Multiset SubUG,
        (∀ blk : SubUG,
          letI := Classical.decEq SubUG
          M.count blk = M.count ⟨(-blk.1.1, blk.1.2), neg_lt_neg blk.2.2.1,
            neg_lt.mp blk.2.1, blk.2.2.2⟩) →
        SolvableBaseChange.IsPaired (M.map toUG) := by
      intro M hP blk
      let _ := Classical.decEq SubUG
      let _ := Classical.decEq SolvableBaseChange.UGBlock
      have hc := hP (ofUG blk)
      have hrt : toUG (ofUG blk) = blk := ugEquiv.right_inv blk
      have h1 : (M.map toUG).count blk = M.count (ofUG blk) := by
        have h := count_map_equiv ugEquiv M (ofUG blk)
        change (M.map toUG).count (toUG (ofUG blk)) = M.count (ofUG blk) at h
        rwa [hrt] at h
      let nblk : SubUG :=
        ⟨(-(ofUG blk).1.1, (ofUG blk).1.2), neg_lt_neg (ofUG blk).2.2.1,
          neg_lt.mp (ofUG blk).2.1, (ofUG blk).2.2.2⟩
      have hneg : toUG nblk = blk.neg := by
        rcases blk with ⟨b, h, h1, h2, h3⟩; rfl
      have h2 : (M.map toUG).count blk.neg = M.count nblk := by
        have h := count_map_equiv ugEquiv M nblk
        change (M.map toUG).count (toUG nblk) = M.count nblk at h
        rwa [hneg] at h
      change (M.map toUG).count blk = (M.map toUG).count blk.neg
      rw [h1, h2]
      exact hc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h64⟩
    · intro b1 b2 hh hk
      exact ugEquiv.injective (h22.1 (toUG b1) (toUG b2) hh hk)
    · intro b1 b2 hh hk
      exact h22.2.1 (toUG b1) (toUG b2) hh hk
    · intro M1 M2 hsup
      apply map_toUG_injective
      apply h22.2.2.1
      intro x
      have hx := hsup x
      simpa [SolvableBaseChange.supportMult, SolvableBaseChange.UGBlock.supportMultiset,
        SolvableBaseChange.UGBlock.supportList, SolvableBaseChange.UGBlock.leftEnd,
        Multiset.bind_map, toUG] using hx
    · intro M hP hne
      have hne' : M.map toUG ≠ 0 := by simpa using hne
      rcases h61a.1 (M.map toUG) (liftPair M hP) hne' with ⟨blk, hmem, hb, hmin⟩
      rcases Multiset.mem_map.mp hmem with ⟨x, hxM, rfl⟩
      refine ⟨x, hxM, hb, fun y hy => hmin (toUG y) (Multiset.mem_map_of_mem _ hy)⟩
    · intro blk hb
      exact h61a.2.1 (toUG blk) hb
    · intro b1 b2 h1 h2 heq
      exact ugEquiv.injective (h61a.2.2.1 (toUG b1) (toUG b2) h1 h2 heq)
    · intro M1 M2 hP1 hP2 hmap
      apply map_toUG_injective
      apply h61b (M1.map toUG) (M2.map toUG) (liftPair M1 hP1) (liftPair M2 hP2)
      simpa [SolvableBaseChange.kernelEndpoints, SolvableBaseChange.UGBlock.rightEnd,
        Multiset.map_map, Function.comp_def, toUG] using hmap
  · -- Pillar 2: Sections 3.1, 4.3--4.4
    exact ⟨SolvableBaseChange.lem_3_1_prime_cyclic_orbit_dichotomy_proved,
      SolvableBaseChange.thm_4_3_prim_solvable_semidirect_proved,
      SolvableBaseChange.thm_4_4_perm_char_decomp_and_cycle_euler_proved.1,
      SolvableBaseChange.thm_4_4_perm_char_decomp_and_cycle_euler_proved.2⟩
  · -- Pillar 3: Sections 5.2--5.4
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro M _ _ a1 a2 b1 b2 x
      have h := SolvableBaseChange.thm_5_2_rk4_ext_sq_and_dual_proved M a1 a2 b1 b2 x
      refine ⟨?_, h.2.1, ?_⟩
      · rw [extSq4_eq, extSq4_eq]
        exact h.1
      · intro hxb
        exact h.2.2 hxb
    · intro M _ _ a1 a2 b1 b2 b3 x
      have h := SolvableBaseChange.thm_5_3_rk5_23_virtual_identity_and_cancel_proved M a1 a2 b1 b2 b3 x
      refine ⟨?_, ?_⟩
      · rw [extSq3_eq]
        exact h.1
      · rw [extSq5_eq, extSq5_eq]
        exact h.2.1
    · intro M _ a1 a2 b1 b2 c x k
      have h := SolvableBaseChange.thm_5_3_rk5_221_laurent_and_virtual_identity_proved M a1 a2 b1 b2 c x k
      refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
      rw [extSq5_eq, extSq5_eq]
      exact h.2.2.2
    · exact SolvableBaseChange.thm_5_3_rk5_221_unitarity_multiset_and_line_proved.2.1
    · intro G X _ _ e1 e2 e3 r1 r2 r3 h1 h2 h3 hfree hc12 hc13 hc23
      exact SolvableBaseChange.thm_5_4_three_aux_cm_common_descent_proved G X
        ⟨e1, e2, e3, h1, h2, h3, hfree, r1, r2, r3, hc12, hc13, hc23⟩
  · -- Pillar 4: Prop 7.1, Lem 7.4, Cor 7.5
    refine ⟨SolvableBaseChange.lem_7_4_unipotent_perm_fixes_subspace_proved, ?_, ?_⟩
    · intro u v m hvu hd hn
      have h := SolvableBaseChange.lem_7_1_sym_exponents_and_obstruction_proved.1 u v m hvu hd hn
      exact ⟨h.1, h.2.1, h.2.2.1⟩
    · intro k hk
      have h := SolvableBaseChange.lem_7_5_siegel_spin_and_std_exponents_proved k hk
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
      rw [pairwiseSums4_eq]
      exact h.2.2.2.2
  · -- Pillar 5: Lemma 7.7 & Proposition A.1
    have ha1 := SolvableBaseChange.lem_A_1_a5_central_ext_commutator_proved
    have ha2 := SolvableBaseChange.lem_A_1_klein_commutator_and_su2_proved
    have ha3 := SolvableBaseChange.lem_A_1_so4_five_cycle_golden_roots_proved
    have ha4 := SolvableBaseChange.thm_A_1_a5_nine_projective_types_complete_proved
    refine ⟨ha1.1, ha1.2, ha2.1, ha2.2.1, ha3, ?_⟩
    intro a5 b5 h1 h2 h3 h4 h5
    have htab := ha4.2.1 a5 b5 h1 h2 h3 h4 h5
    have hcs : ∀ c : Fin 5,
        (![1, 15, 20, 12, 12] : Fin 5 → ℕ) c =
          SolvableBaseChange.a5ClassSize (SolvableBaseChange.a5ClassEquiv.symm c) := by
      intro c; fin_cases c <;> rfl
    have hsq : ∀ (t : Fin 9) (c : Fin 5),
        (let a : ℝ := (![3, -1, 0, a5, b5] : Fin 5 → ℝ) c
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
         | _ => (1 + a) * b ^ 2) =
        SolvableBaseChange.a5SqAbsTrace a5 b5
          (SolvableBaseChange.a5TypeEquiv.symm t)
          (SolvableBaseChange.a5ClassEquiv.symm c) := by
      intro t c
      fin_cases t <;> fin_cases c <;> rfl
    refine ⟨?_, ?_⟩
    · intro t
      have hs := htab.1 (SolvableBaseChange.a5TypeEquiv.symm t)
      rw [← Equiv.sum_comp SolvableBaseChange.a5ClassEquiv.symm] at hs
      simpa only [hcs, hsq] using hs
    · intro t1 t2 hrow htr
      have hrow' := (a5Row_eq_iff t1 t2).mpr hrow
      have htr' : ∀ c : SolvableBaseChange.A5Class,
          SolvableBaseChange.a5SqAbsTrace a5 b5 (SolvableBaseChange.a5TypeEquiv.symm t1) c =
          SolvableBaseChange.a5SqAbsTrace a5 b5 (SolvableBaseChange.a5TypeEquiv.symm t2) c := by
        intro c
        have hc := htr (SolvableBaseChange.a5ClassEquiv c)
        simpa only [hsq, Equiv.symm_apply_apply] using hc
      exact SolvableBaseChange.a5TypeEquiv.symm.injective (htab.2 _ _ hrow' htr')

end SolvableBaseChangeTarget
