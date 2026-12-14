/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SolvableBaseChange.Defs.Core
import Mathlib.Tactic

public section

/-!
# Rank-4 and Rank-5 Exterior-Square Cancellation and Three-CM-Field Descent (§5)

Unconditional pure-Mathlib proofs of:
- `thm_5_2_rk4_ext_sq_and_dual_proved` (§5.2: rank-4 `2 + 2` cancellation & dual recovery)
- `thm_5_3_rk5_23_virtual_identity_and_cancel_proved` (§5.3 Case 1: rank-5 `2 + 3` virtual identity)
- `thm_5_3_rk5_221_laurent_and_virtual_identity_proved` (§5.3 Case 3: Laurent & `eq:rk5-221`)
- `thm_5_3_rk5_221_unitarity_multiset_and_line_proved` (§5.3 Case 3: unitarity, multiset, line)
- `thm_5_4_three_aux_cm_common_descent_proved` (§5.4: 3 auxiliary CM fields common descent)
-/

namespace SolvableBaseChange

open scoped BigOperators

private lemma ofMultiset_add {M : Type*} [CommGroup M] (S T : Multiset M) :
    ofMultiset (S + T) = ofMultiset S + ofMultiset T := by
  simp [ofMultiset, Multiset.map_add, Multiset.sum_add]

private lemma ofMultiset_cons {M : Type*} [CommGroup M] (a : M) (S : Multiset M) :
    ofMultiset (a ::ₘ S) = MonoidAlgebra.single a (1 : ℤ) + ofMultiset S := by
  simp [ofMultiset]

private lemma ofMultiset_zero {M : Type*} [CommGroup M] :
    ofMultiset (0 : Multiset M) = 0 := by
  simp [ofMultiset]

private lemma scaleSpec_single {M : Type*} [CommGroup M] (x g : M) :
    scaleSpec x (MonoidAlgebra.single g (1 : ℤ)) = MonoidAlgebra.single (x * g) (1 : ℤ) := by
  simp [scaleSpec, MonoidAlgebra.single_mul_single]

private lemma scaleSpec_add {M : Type*} [CommGroup M] (x : M) (u v : VSpec M) :
    scaleSpec x (u + v) = scaleSpec x u + scaleSpec x v := by
  simp [scaleSpec, mul_add]

private lemma single_mul_single_one {M : Type*} [CommGroup M] (a b : M) :
    MonoidAlgebra.single a (1 : ℤ) * MonoidAlgebra.single b (1 : ℤ) =
      MonoidAlgebra.single (a * b) (1 : ℤ) := by
  simp [MonoidAlgebra.single_mul_single]

theorem thm_5_2_rk4_ext_sq_and_dual_proved :
    ∀ (M : Type) [CommGroup M] [DecidableEq M] (a1 a2 b1 b2 x : M),
      let a := a1 * a2
      let b := b1 * b2
      let R := [a1, a2, b1, b2]
      let Y := [a1, a2, x * b1, x * b2]
      (scaleSpec x⁻¹ (ofMultiset (extSqList Y)) - ofMultiset (extSqList R) =
        (MonoidAlgebra.single (a * x⁻¹) (1 : ℤ) - MonoidAlgebra.single a (1 : ℤ)) +
        (MonoidAlgebra.single (b * x) (1 : ℤ) - MonoidAlgebra.single b (1 : ℤ))) ∧
      (∀ ordNum ordU : ℤ,
        ordNum ≤ 0 →
        -(if a = b then (1 : ℤ) else 0) ≤ ordU →
        ordNum - ordU =
          (if x = 1 then (-1 : ℤ) else 0) + (if x * b = a then (-1 : ℤ) else 0) -
            ((-1 : ℤ) + (if a = b then (-1 : ℤ) else 0)) →
        x = 1 ∨ x * b = a) ∧
      (x * b = a →
        scaleMultiset a (dualMultiset (Y : Multiset M)) = (R : Multiset M)) := by
  intro M _ _ a1 a2 b1 b2 x
  refine ⟨?_, ?_, ?_⟩
  · simp only [extSqList, List.map_cons, List.map_nil, Multiset.coe_nil, add_zero,
      ofMultiset_add, ← Multiset.cons_coe, ofMultiset_cons, ofMultiset_zero,
      scaleSpec_add, scaleSpec_single]
    have h1 : x⁻¹ * (a1 * a2) = a1 * a2 * x⁻¹ := mul_comm _ _
    have c1 : ∀ u v : M, x⁻¹ * (u * (x * v)) = u * v := fun u v => by
      calc x⁻¹ * (u * (x * v)) = (x⁻¹ * x) * (u * v) := by ac_rfl
        _ = u * v := by simp
    have h6 : x⁻¹ * (x * b1 * (x * b2)) = b1 * b2 * x := by
      calc x⁻¹ * (x * b1 * (x * b2)) = (x⁻¹ * x) * (b1 * b2 * x) := by ac_rfl
        _ = b1 * b2 * x := by simp
    rw [h1, c1 a1 b1, c1 a1 b2, c1 a2 b1, c1 a2 b2, h6]
    abel
  · intro ordNum ordU hnum hU heq
    by_contra h
    push Not at h
    rcases h with ⟨hx1, hxba⟩
    simp only [hx1, hxba, ↓reduceIte] at heq
    split_ifs at hU heq <;> omega
  · intro hxba
    simp only [scaleMultiset, dualMultiset, Multiset.map_coe, List.map_cons, List.map_nil]
    have h1 : a1 * a2 * a1⁻¹ = a2 := by rw [mul_comm a1 a2, mul_inv_cancel_right]
    have h2 : a1 * a2 * a2⁻¹ = a1 := mul_inv_cancel_right a1 a2
    have h3 : a1 * a2 * (x * b1)⁻¹ = b2 := by
      rw [← hxba, mul_inv]
      calc x * (b1 * b2) * (x⁻¹ * b1⁻¹) = (x * x⁻¹) * (b1 * b1⁻¹) * b2 := by ac_rfl
        _ = b2 := by simp
    have h4 : a1 * a2 * (x * b2)⁻¹ = b1 := by
      rw [← hxba, mul_inv]
      calc x * (b1 * b2) * (x⁻¹ * b2⁻¹) = (x * x⁻¹) * (b2 * b2⁻¹) * b1 := by ac_rfl
        _ = b1 := by simp
    rw [h1, h2, h3, h4]
    change (a2 ::ₘ a1 ::ₘ b2 ::ₘ b1 ::ₘ (0 : Multiset M)) = a1 ::ₘ a2 ::ₘ b1 ::ₘ b2 ::ₘ 0
    rw [Multiset.cons_swap a2 a1]
    congr 2
    exact Multiset.cons_swap b2 b1 _

theorem thm_5_3_rk5_23_virtual_identity_and_cancel_proved :
    ∀ (M : Type) [CommGroup M] [DecidableEq M] (a1 a2 b1 b2 b3 x : M),
      let a := a1 * a2
      let b := b1 * b2 * b3
      let R := [a1, a2, b1, b2, b3]
      let Y := [a1, a2, x * b1, x * b2, x * b3]
      (extSqList [b1, b2, b3] = scaleMultiset b (dualMultiset ([b1, b2, b3] : Multiset M))) ∧
      (scaleSpec x⁻¹ (ofMultiset (extSqList Y)) - ofMultiset (extSqList R) +
          scaleSpec (b * x)
            (ofMultiset (dualMultiset (Y : Multiset M)) -
              ofMultiset (dualMultiset (R : Multiset M))) =
        MonoidAlgebra.single (a * x⁻¹) (1 : ℤ) - MonoidAlgebra.single a (1 : ℤ)) ∧
      (((if x = 1 then (-1 : ℤ) else 0) - (-1 : ℤ) = 0) → x = 1) := by
  intro M _ _ a1 a2 b1 b2 b3 x
  refine ⟨?_, ?_, ?_⟩
  · simp only [extSqList, scaleMultiset, dualMultiset, Multiset.map_coe,
      List.map_cons, List.map_nil, add_zero]
    have h1 : b1 * b2 * b3 * b1⁻¹ = b2 * b3 := by
      calc b1 * b2 * b3 * b1⁻¹ = (b1 * b1⁻¹) * (b2 * b3) := by ac_rfl
        _ = b2 * b3 := by simp
    have h2 : b1 * b2 * b3 * b2⁻¹ = b1 * b3 := by
      calc b1 * b2 * b3 * b2⁻¹ = (b2 * b2⁻¹) * (b1 * b3) := by ac_rfl
        _ = b1 * b3 := by simp
    have h3 : b1 * b2 * b3 * b3⁻¹ = b1 * b2 := mul_inv_cancel_right (b1 * b2) b3
    rw [h1, h2, h3]
    change (b1 * b2 ::ₘ b1 * b3 ::ₘ b2 * b3 ::ₘ (0 : Multiset M)) =
      b2 * b3 ::ₘ b1 * b3 ::ₘ b1 * b2 ::ₘ 0
    rw [Multiset.cons_swap (b1 * b2) (b1 * b3)]
    have hswap : (b1 * b2 ::ₘ b2 * b3 ::ₘ (0 : Multiset M)) = b2 * b3 ::ₘ b1 * b2 ::ₘ 0 :=
      Multiset.cons_swap _ _ _
    rw [show (b1 * b3 ::ₘ b1 * b2 ::ₘ b2 * b3 ::ₘ (0 : Multiset M)) =
        b1 * b3 ::ₘ b2 * b3 ::ₘ b1 * b2 ::ₘ 0 from congrArg (b1 * b3 ::ₘ ·) hswap]
    exact Multiset.cons_swap _ _ _
  · simp only [extSqList, dualMultiset, Multiset.map_cons, Multiset.map_zero,
      List.map_cons, List.map_nil, add_zero, ofMultiset_add, ← Multiset.cons_coe,
      Multiset.coe_nil, ofMultiset_cons, ofMultiset_zero, scaleSpec, mul_add, mul_sub,
      single_mul_single_one]
    have c1 : ∀ u v : M, x⁻¹ * (u * (x * v)) = u * v := fun u v => by
      calc x⁻¹ * (u * (x * v)) = (x⁻¹ * x) * (u * v) := by ac_rfl
        _ = u * v := by simp
    have c2 : ∀ u v : M, x⁻¹ * (x * u * (x * v)) = u * v * x := fun u v => by
      calc x⁻¹ * (x * u * (x * v)) = (x⁻¹ * x) * (u * v * x) := by ac_rfl
        _ = u * v * x := by simp
    have e1 : x⁻¹ * (a1 * a2) = a1 * a2 * x⁻¹ := mul_comm _ _
    have d1 : b1 * b2 * b3 * x * (x * b1)⁻¹ = b2 * b3 := by
      rw [mul_inv]; calc b1 * b2 * b3 * x * (x⁻¹ * b1⁻¹) = (b1 * b1⁻¹) * (x * x⁻¹) * (b2 * b3) := by ac_rfl
        _ = b2 * b3 := by simp
    have d2 : b1 * b2 * b3 * x * (x * b2)⁻¹ = b1 * b3 := by
      rw [mul_inv]; calc b1 * b2 * b3 * x * (x⁻¹ * b2⁻¹) = (b2 * b2⁻¹) * (x * x⁻¹) * (b1 * b3) := by ac_rfl
        _ = b1 * b3 := by simp
    have d3 : b1 * b2 * b3 * x * (x * b3)⁻¹ = b1 * b2 := by
      rw [mul_inv]; calc b1 * b2 * b3 * x * (x⁻¹ * b3⁻¹) = (b3 * b3⁻¹) * (x * x⁻¹) * (b1 * b2) := by ac_rfl
        _ = b1 * b2 := by simp
    have d4 : b1 * b2 * b3 * x * b1⁻¹ = b2 * b3 * x := by
      calc b1 * b2 * b3 * x * b1⁻¹ = (b1 * b1⁻¹) * (b2 * b3 * x) := by ac_rfl
        _ = b2 * b3 * x := by simp
    have d5 : b1 * b2 * b3 * x * b2⁻¹ = b1 * b3 * x := by
      calc b1 * b2 * b3 * x * b2⁻¹ = (b2 * b2⁻¹) * (b1 * b3 * x) := by ac_rfl
        _ = b1 * b3 * x := by simp
    have d6 : b1 * b2 * b3 * x * b3⁻¹ = b1 * b2 * x := by
      calc b1 * b2 * b3 * x * b3⁻¹ = (b3 * b3⁻¹) * (b1 * b2 * x) := by ac_rfl
        _ = b1 * b2 * x := by simp
    rw [e1, c1 a1 b1, c1 a1 b2, c1 a1 b3, c1 a2 b1, c1 a2 b2, c1 a2 b3,
      c2 b1 b2, c2 b1 b3, c2 b2 b3, d1, d2, d3, d4, d5, d6]
    abel
  · intro h
    by_contra hx
    simp [hx] at h

private lemma laurentV_mul {M : Type*} [CommGroup M] (k : ℕ) (x : M) :
    (MonoidAlgebra.single x (1 : ℤ) - MonoidAlgebra.single (1 : M) (1 : ℤ)) * laurentV k x =
      MonoidAlgebra.single (x ^ k) (1 : ℤ) - MonoidAlgebra.single (1 : M) (1 : ℤ) := by
  induction k with
  | zero =>
    simp [laurentV]
  | succ n ih =>
    unfold laurentV at ih ⊢
    rw [Finset.sum_range_succ, mul_add, ih]
    rw [sub_mul, single_mul_single_one, single_mul_single_one, one_mul, pow_succ']
    abel

private lemma laurentU_mul {M : Type*} [CommGroup M] (k : ℕ) (x : M) :
    (MonoidAlgebra.single x⁻¹ (1 : ℤ) - MonoidAlgebra.single (1 : M) (1 : ℤ)) * laurentU k x =
      MonoidAlgebra.single (x ^ ((k : ℤ) - 1)) (1 : ℤ) - MonoidAlgebra.single (1 : M) (1 : ℤ) := by
  cases k with
  | zero =>
    simp [laurentU, sub_mul]
  | succ n =>
    have hstep : ∀ m : ℕ,
        (MonoidAlgebra.single x⁻¹ (1 : ℤ) - MonoidAlgebra.single (1 : M) (1 : ℤ)) *
          (-∑ j ∈ Finset.range m, MonoidAlgebra.single (x ^ (j + 1)) (1 : ℤ)) =
          MonoidAlgebra.single (x ^ m) (1 : ℤ) - MonoidAlgebra.single (1 : M) (1 : ℤ) := by
      intro m
      induction m with
      | zero => simp
      | succ r ihr =>
        rw [Finset.sum_range_succ, neg_add, mul_add, ihr]
        rw [mul_neg, sub_mul, single_mul_single_one, single_mul_single_one, one_mul]
        have hxinv : x⁻¹ * x ^ (r + 1) = x ^ r := by
          rw [pow_succ', ← mul_assoc, inv_mul_cancel, one_mul]
        rw [hxinv]
        abel
    have hcast : ((↑(n + 1) : ℤ) - 1) = (n : ℤ) := by omega
    rw [hcast, zpow_natCast]
    exact hstep n

private lemma laurentUV_combo {M : Type*} [CommGroup M] (k : ℕ) (x : M) :
    (MonoidAlgebra.single (x ^ ((k : ℤ) - 1)) (1 : ℤ) - MonoidAlgebra.single (1 : M) (1 : ℤ)) *
        laurentU k x +
      (MonoidAlgebra.single (x ^ k) (1 : ℤ) - MonoidAlgebra.single (1 : M) (1 : ℤ)) *
        laurentV k x =
      MonoidAlgebra.single (x ^ (2 * (k : ℤ) - 1)) (1 : ℤ) - MonoidAlgebra.single (1 : M) (1 : ℤ) := by
  cases k with
  | zero =>
    simp [laurentU, laurentV, sub_mul]
  | succ n =>
    cases n with
    | zero =>
      simp [laurentU, laurentV, sub_mul]
    | succ m =>
      have hU_eq : ∀ r : ℕ, laurentU (r + 1) x =
          -MonoidAlgebra.single x (1 : ℤ) * laurentV r x := by
        intro r
        rw [neg_mul]
        simp only [laurentU, laurentV, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [single_mul_single_one, pow_succ']
      rw [hU_eq (m + 1)]
      have hV1 := laurentV_mul (m + 1) x
      have hV_shift : laurentV (m + 2) x =
          MonoidAlgebra.single (1 : M) (1 : ℤ) +
            MonoidAlgebra.single x (1 : ℤ) * laurentV (m + 1) x := by
        unfold laurentV
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp only [pow_zero, single_mul_single_one, ← pow_succ']
        abel
      rw [hV_shift]
      have hz1 : ((↑(m + 2) : ℤ) - 1) = ((m + 1 : ℕ) : ℤ) := by omega
      have hz2 : (2 * (↑(m + 2) : ℤ) - 1) = ((2 * m + 3 : ℕ) : ℤ) := by omega
      rw [hz1, hz2, zpow_natCast, zpow_natCast]
      have hstep2 :
          MonoidAlgebra.single (x ^ (m + 1)) (1 : ℤ) * MonoidAlgebra.single x (1 : ℤ) =
            MonoidAlgebra.single (x ^ (m + 2)) (1 : ℤ) := by
        rw [single_mul_single_one, ← pow_succ]
      have hstep3 :
          MonoidAlgebra.single (x ^ (m + 2)) (1 : ℤ) * MonoidAlgebra.single (1 : M) (1 : ℤ) =
            MonoidAlgebra.single (x ^ (m + 2)) (1 : ℤ) := by
        rw [single_mul_single_one, mul_one]
      have hstep4 :
          MonoidAlgebra.single (1 : M) (1 : ℤ) * MonoidAlgebra.single (1 : M) (1 : ℤ) =
            MonoidAlgebra.single (1 : M) (1 : ℤ) := by
        rw [single_mul_single_one, mul_one]
      have hfactor :
          (MonoidAlgebra.single (x ^ (m + 1)) (1 : ℤ) - MonoidAlgebra.single (1 : M) (1 : ℤ)) *
            (-MonoidAlgebra.single x (1 : ℤ) * laurentV (m + 1) x) +
          (MonoidAlgebra.single (x ^ (m + 2)) (1 : ℤ) - MonoidAlgebra.single (1 : M) (1 : ℤ)) *
            (MonoidAlgebra.single (1 : M) (1 : ℤ) +
              MonoidAlgebra.single x (1 : ℤ) * laurentV (m + 1) x) =
          (MonoidAlgebra.single (x ^ (m + 2)) (1 : ℤ) - MonoidAlgebra.single (1 : M) (1 : ℤ)) +
            MonoidAlgebra.single (x ^ (m + 2)) (1 : ℤ) *
              ((MonoidAlgebra.single x (1 : ℤ) - MonoidAlgebra.single (1 : M) (1 : ℤ)) *
                laurentV (m + 1) x) := by
        calc
          _ = (MonoidAlgebra.single (x ^ (m + 2)) (1 : ℤ) - MonoidAlgebra.single (1 : M) (1 : ℤ)) *
                MonoidAlgebra.single (1 : M) (1 : ℤ) +
              (MonoidAlgebra.single (x ^ (m + 2)) (1 : ℤ) -
                MonoidAlgebra.single (x ^ (m + 1)) (1 : ℤ)) *
                (MonoidAlgebra.single x (1 : ℤ) * laurentV (m + 1) x) := by
            ring
          _ = (MonoidAlgebra.single (x ^ (m + 2)) (1 : ℤ) - MonoidAlgebra.single (1 : M) (1 : ℤ)) +
              ((MonoidAlgebra.single (x ^ (m + 2)) (1 : ℤ) -
                MonoidAlgebra.single (x ^ (m + 1)) (1 : ℤ)) *
                MonoidAlgebra.single x (1 : ℤ)) * laurentV (m + 1) x := by
            rw [sub_mul, hstep3, hstep4, mul_assoc]
          _ = (MonoidAlgebra.single (x ^ (m + 2)) (1 : ℤ) - MonoidAlgebra.single (1 : M) (1 : ℤ)) +
              (MonoidAlgebra.single (x ^ (m + 2)) (1 : ℤ) *
                (MonoidAlgebra.single x (1 : ℤ) - MonoidAlgebra.single (1 : M) (1 : ℤ))) *
                laurentV (m + 1) x := by
            rw [sub_mul, hstep2, mul_sub, hstep3]
          _ = _ := by rw [mul_assoc]
      rw [hfactor, hV1, mul_sub, single_mul_single_one, single_mul_single_one, mul_one]
      have hpow : x ^ (m + 2) * x ^ (m + 1) = x ^ (2 * m + 3) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      abel

theorem thm_5_3_rk5_221_laurent_and_virtual_identity_proved :
    ∀ (M : Type) [CommGroup M] (a1 a2 b1 b2 c x : M) (k : ℕ),
      let a := a1 * a2
      let b := b1 * b2
      let y := x ^ k
      let R := [a1, a2, b1, b2, c]
      let Y := [a1, a2, x * b1, x * b2, y * c]
      let one : VSpec M := MonoidAlgebra.single (1 : M) (1 : ℤ)
      ((MonoidAlgebra.single x⁻¹ (1 : ℤ) - one) * laurentU k x =
        MonoidAlgebra.single (x ^ ((k : ℤ) - 1)) (1 : ℤ) - one) ∧
      ((MonoidAlgebra.single x (1 : ℤ) - one) * laurentV k x =
        MonoidAlgebra.single (x ^ k) (1 : ℤ) - one) ∧
      ((MonoidAlgebra.single (x ^ ((k : ℤ) - 1)) (1 : ℤ) - one) * laurentU k x +
          (MonoidAlgebra.single (x ^ k) (1 : ℤ) - one) * laurentV k x =
        MonoidAlgebra.single (x ^ (2 * (k : ℤ) - 1)) (1 : ℤ) - one) ∧
      (scaleSpec x⁻¹ (ofMultiset (extSqList Y)) - ofMultiset (extSqList R) -
          (MonoidAlgebra.single c (1 : ℤ) * laurentU k x) *
            (scaleSpec x⁻¹ (ofMultiset (Y : Multiset M)) - ofMultiset (R : Multiset M)) -
          (MonoidAlgebra.single c (1 : ℤ) * laurentV k x) *
            (ofMultiset (Y : Multiset M) - ofMultiset (R : Multiset M)) =
        (MonoidAlgebra.single (a * x⁻¹) (1 : ℤ) - MonoidAlgebra.single a (1 : ℤ)) +
        (MonoidAlgebra.single (b * x) (1 : ℤ) - MonoidAlgebra.single b (1 : ℤ)) +
        (MonoidAlgebra.single (c * c) (1 : ℤ) -
          MonoidAlgebra.single (c * c * x ^ (2 * (k : ℤ) - 1)) (1 : ℤ))) := by
  intro M _ a1 a2 b1 b2 c x k
  have hU := laurentU_mul k x
  have hV := laurentV_mul k x
  have hUV := laurentUV_combo k x
  refine ⟨hU, hV, hUV, ?_⟩
  set one : VSpec M := MonoidAlgebra.single (1 : M) (1 : ℤ)
  set A : VSpec M := MonoidAlgebra.single a1 (1 : ℤ) + MonoidAlgebra.single a2 (1 : ℤ)
  set B : VSpec M := MonoidAlgebra.single b1 (1 : ℤ) + MonoidAlgebra.single b2 (1 : ℤ)
  set sc : VSpec M := MonoidAlgebra.single c (1 : ℤ)
  set sx : VSpec M := MonoidAlgebra.single x (1 : ℤ)
  set sxi : VSpec M := MonoidAlgebra.single x⁻¹ (1 : ℤ)
  set sxk : VSpec M := MonoidAlgebra.single (x ^ k) (1 : ℤ)
  set sxkm1 : VSpec M := MonoidAlgebra.single (x ^ ((k : ℤ) - 1)) (1 : ℤ)
  have hxkm1_eq : x⁻¹ * x ^ k = x ^ ((k : ℤ) - 1) := by
    rw [sub_eq_add_neg, zpow_add, zpow_natCast, zpow_neg_one, mul_comm]
  have hY_R_1 :
      scaleSpec x⁻¹ (ofMultiset ([a1, a2, x * b1, x * b2, x ^ k * c] : Multiset M)) -
        ofMultiset ([a1, a2, b1, b2, c] : Multiset M) =
      (sxi - one) * A + (sxkm1 - one) * sc := by
    simp only [← Multiset.cons_coe, Multiset.coe_nil, ofMultiset_cons, ofMultiset_zero,
      scaleSpec, A, sc, sxi, sxkm1, one, mul_add, sub_mul, single_mul_single_one, one_mul, add_zero]
    have h1 : x⁻¹ * (x * b1) = b1 := inv_mul_cancel_left x b1
    have h2 : x⁻¹ * (x * b2) = b2 := inv_mul_cancel_left x b2
    have h3 : x⁻¹ * (x ^ k * c) = x ^ ((k : ℤ) - 1) * c := by
      rw [← mul_assoc, hxkm1_eq]
    rw [h1, h2, h3]
    abel
  have hY_R_2 :
      ofMultiset ([a1, a2, x * b1, x * b2, x ^ k * c] : Multiset M) -
        ofMultiset ([a1, a2, b1, b2, c] : Multiset M) =
      (sx - one) * B + (sxk - one) * sc := by
    simp only [← Multiset.cons_coe, Multiset.coe_nil, ofMultiset_cons, ofMultiset_zero,
      B, sc, sx, sxk, one, mul_add, sub_mul, single_mul_single_one, one_mul, add_zero]
    abel
  have hext :
      scaleSpec x⁻¹ (ofMultiset (extSqList [a1, a2, x * b1, x * b2, x ^ k * c])) -
        ofMultiset (extSqList [a1, a2, b1, b2, c]) =
      (MonoidAlgebra.single (a1 * a2 * x⁻¹) (1 : ℤ) - MonoidAlgebra.single (a1 * a2) (1 : ℤ)) +
      (MonoidAlgebra.single (b1 * b2 * x) (1 : ℤ) - MonoidAlgebra.single (b1 * b2) (1 : ℤ)) +
      sc * ((sxkm1 - one) * A) + sc * ((sxk - one) * B) := by
    simp only [extSqList, List.map_cons, List.map_nil, Multiset.coe_nil, add_zero,
      ofMultiset_add, ← Multiset.cons_coe, ofMultiset_cons, ofMultiset_zero, scaleSpec,
      A, B, sc, sxk, sxkm1, one, mul_add, sub_mul, mul_sub, single_mul_single_one, one_mul]
    have c1 : ∀ u v : M, x⁻¹ * (u * (x * v)) = u * v := fun u v => by
      calc x⁻¹ * (u * (x * v)) = (x⁻¹ * x) * (u * v) := by ac_rfl
        _ = u * v := by simp
    have p1 : x⁻¹ * (a1 * a2) = a1 * a2 * x⁻¹ := mul_comm _ _
    have p4 : x⁻¹ * (a1 * (x ^ k * c)) = c * (x ^ ((k : ℤ) - 1) * a1) := by
      rw [← hxkm1_eq]; ac_rfl
    have p7 : x⁻¹ * (a2 * (x ^ k * c)) = c * (x ^ ((k : ℤ) - 1) * a2) := by
      rw [← hxkm1_eq]; ac_rfl
    have p8 : x⁻¹ * (x * b1 * (x * b2)) = b1 * b2 * x := by
      calc x⁻¹ * (x * b1 * (x * b2)) = (x⁻¹ * x) * (b1 * b2 * x) := by ac_rfl
        _ = b1 * b2 * x := by simp
    have p9 : x⁻¹ * (x * b1 * (x ^ k * c)) = c * (x ^ k * b1) := by
      calc x⁻¹ * (x * b1 * (x ^ k * c)) = (x⁻¹ * x) * (c * (x ^ k * b1)) := by ac_rfl
        _ = c * (x ^ k * b1) := by simp
    have p10 : x⁻¹ * (x * b2 * (x ^ k * c)) = c * (x ^ k * b2) := by
      calc x⁻¹ * (x * b2 * (x ^ k * c)) = (x⁻¹ * x) * (c * (x ^ k * b2)) := by ac_rfl
        _ = c * (x ^ k * b2) := by simp
    have q1 : a1 * c = c * a1 := mul_comm _ _
    have q2 : a2 * c = c * a2 := mul_comm _ _
    have q3 : b1 * c = c * b1 := mul_comm _ _
    have q4 : b2 * c = c * b2 := mul_comm _ _
    rw [p1, c1 a1 b1, c1 a1 b2, p4, c1 a2 b1, c1 a2 b2, p7, p8, p9, p10, q1, q2, q3, q4]
    abel
  rw [hext, hY_R_1, hY_R_2]
  have hcc : sc * sc * (MonoidAlgebra.single (x ^ (2 * (k : ℤ) - 1)) (1 : ℤ) - one) =
      MonoidAlgebra.single (c * c * x ^ (2 * (k : ℤ) - 1)) (1 : ℤ) -
        MonoidAlgebra.single (c * c) (1 : ℤ) := by
    simp only [sc, one, mul_sub, single_mul_single_one, mul_one]
  have h1 : (sc * laurentU k x) * ((sxi - one) * A) = sc * ((sxkm1 - one) * A) := by
    calc
      (sc * laurentU k x) * ((sxi - one) * A)
          = sc * (((sxi - one) * laurentU k x) * A) := by ring
      _ = sc * ((sxkm1 - one) * A) := by rw [hU]
  have h2 : (sc * laurentV k x) * ((sx - one) * B) = sc * ((sxk - one) * B) := by
    calc
      (sc * laurentV k x) * ((sx - one) * B)
          = sc * (((sx - one) * laurentV k x) * B) := by ring
      _ = sc * ((sxk - one) * B) := by rw [hV]
  have h3 :
      (sc * laurentU k x) * ((sxkm1 - one) * sc) +
        (sc * laurentV k x) * ((sxk - one) * sc) =
      MonoidAlgebra.single (c * c * x ^ (2 * (k : ℤ) - 1)) (1 : ℤ) -
        MonoidAlgebra.single (c * c) (1 : ℤ) := by
    calc
      (sc * laurentU k x) * ((sxkm1 - one) * sc) +
          (sc * laurentV k x) * ((sxk - one) * sc)
          = sc * sc * ((sxkm1 - one) * laurentU k x + (sxk - one) * laurentV k x) := by ring
      _ = sc * sc * (MonoidAlgebra.single (x ^ (2 * (k : ℤ) - 1)) (1 : ℤ) - one) := by rw [hUV]
      _ = _ := hcc
  calc
    _ = (MonoidAlgebra.single (a1 * a2 * x⁻¹) (1 : ℤ) - MonoidAlgebra.single (a1 * a2) (1 : ℤ)) +
        (MonoidAlgebra.single (b1 * b2 * x) (1 : ℤ) - MonoidAlgebra.single (b1 * b2) (1 : ℤ)) +
        sc * ((sxkm1 - one) * A) + sc * ((sxk - one) * B) -
        (sc * laurentU k x) * ((sxi - one) * A) - (sc * laurentV k x) * ((sx - one) * B) -
        ((sc * laurentU k x) * ((sxkm1 - one) * sc) +
          (sc * laurentV k x) * ((sxk - one) * sc)) := by ring
    _ = (MonoidAlgebra.single (a1 * a2 * x⁻¹) (1 : ℤ) - MonoidAlgebra.single (a1 * a2) (1 : ℤ)) +
        (MonoidAlgebra.single (b1 * b2 * x) (1 : ℤ) - MonoidAlgebra.single (b1 * b2) (1 : ℤ)) -
        (MonoidAlgebra.single (c * c * x ^ (2 * (k : ℤ) - 1)) (1 : ℤ) -
          MonoidAlgebra.single (c * c) (1 : ℤ)) := by
      rw [h1, h2, h3]; abel
    _ = _ := by abel

theorem thm_5_3_rk5_221_unitarity_multiset_and_line_proved :
    (∀ ea eb : ℝ, ea + eb = 0 → ¬(ea < 0) → ¬(eb < 0) → ea = 0 ∧ eb = 0) ∧
    (∀ (M : Type) [CommGroup M] (a b c x y : M),
      x ≠ 1 →
      ({a * x⁻¹, x * b, c * c} : Multiset M) = {a, b, c * c * y * y * x⁻¹} →
      a = x * b ∧ y * y = x) ∧
    (∀ (M : Type) [CommGroup M] [DecidableEq M] (a1 a2 b1 b2 c x y : M),
      let a := a1 * a2
      let b := b1 * b2
      let R := [a1, a2, b1, b2, c]
      let Y := [a1, a2, x * b1, x * b2, y * c]
      a = x * b →
      scaleMultiset a (dualMultiset (Y : Multiset M)) =
        ({a1, a2, b1, b2, a * (c * y)⁻¹} : Multiset M) ∧
      (((if a * (c * y)⁻¹ = c then (-1 : ℤ) else 0) - (-1 : ℤ) = 0) →
        scaleMultiset a (dualMultiset (Y : Multiset M)) = (R : Multiset M))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ea eb hsum hna hnb
    constructor <;> linarith
  · intro M _ a b c x y hx hms
    classical
    have haxb : a = x * b := by
      by_contra hne
      have h1 : a * x⁻¹ ≠ a := by
        intro h; apply hx
        have : x⁻¹ = 1 := mul_left_cancel (h.trans (mul_one a).symm)
        simpa using congrArg Inv.inv this
      have h2 : a * x⁻¹ ≠ b := by
        intro h; apply hne
        calc a = (a * x⁻¹) * x := (inv_mul_cancel_right a x).symm
          _ = b * x := by rw [h]
          _ = x * b := mul_comm _ _
      have h3 : x * b ≠ a := Ne.symm hne
      have h4 : x * b ≠ b := by
        intro h; apply hx
        exact mul_right_cancel (h.trans (one_mul b).symm)
      let P : M → Prop := fun z => z ≠ a ∧ z ≠ b
      have hcnt := congrArg (Multiset.countP P) hms
      have hlhs : 2 ≤ Multiset.countP P ({a * x⁻¹, x * b, c * c} : Multiset M) := by
        have hp1 : P (a * x⁻¹) := ⟨h1, h2⟩
        have hp2 : P (x * b) := ⟨h3, h4⟩
        change 2 ≤ Multiset.countP P ((a * x⁻¹) ::ₘ (x * b) ::ₘ (c * c) ::ₘ 0)
        rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_zero]
        simp only [hp1, hp2, ↓reduceIte]
        omega
      have hrhs : Multiset.countP P ({a, b, c * c * y * y * x⁻¹} : Multiset M) ≤ 1 := by
        have hna : ¬ P a := fun h => h.1 rfl
        have hnb : ¬ P b := fun h => h.2 rfl
        change Multiset.countP P (a ::ₘ b ::ₘ (c * c * y * y * x⁻¹) ::ₘ 0) ≤ 1
        rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_zero]
        simp only [hna, hnb, ↓reduceIte]
        split_ifs <;> omega
      omega
    refine ⟨haxb, ?_⟩
    have hax_eq : a * x⁻¹ = b := by
      rw [haxb, mul_comm x b, mul_inv_cancel_right]
    rw [hax_eq, ← haxb] at hms
    have hswap : ({b, a, c * c} : Multiset M) = {a, b, c * c} :=
      Multiset.cons_swap b a _
    rw [hswap] at hms
    have h1 : ({b, c * c} : Multiset M) = {b, c * c * y * y * x⁻¹} :=
      (Multiset.cons_inj_right a).mp hms
    have h2 : ({c * c} : Multiset M) = {c * c * y * y * x⁻¹} :=
      (Multiset.cons_inj_right b).mp h1
    have hcc : c * c = c * c * y * y * x⁻¹ := by
      simpa using h2
    calc
      y * y = (c * c)⁻¹ * ((c * c * y * y * x⁻¹) * x) := by
        calc y * y = (c * c)⁻¹ * (c * c) * (y * y) * (x⁻¹ * x) := by simp
          _ = (c * c)⁻¹ * ((c * c * y * y * x⁻¹) * x) := by ac_rfl
      _ = (c * c)⁻¹ * ((c * c) * x) := by rw [← hcc]
      _ = x := inv_mul_cancel_left (c * c) x
  · intro M _ _ a1 a2 b1 b2 c x y
    dsimp only
    intro haxb
    have hdual : scaleMultiset (a1 * a2)
        (dualMultiset ([a1, a2, x * b1, x * b2, y * c] : Multiset M)) =
        ({a1, a2, b1, b2, (a1 * a2) * (c * y)⁻¹} : Multiset M) := by
      simp only [scaleMultiset, dualMultiset, Multiset.map_coe, List.map_cons, List.map_nil]
      have h1 : a1 * a2 * a1⁻¹ = a2 := by rw [mul_comm a1 a2, mul_inv_cancel_right]
      have h2 : a1 * a2 * a2⁻¹ = a1 := mul_inv_cancel_right a1 a2
      have h3 : a1 * a2 * (x * b1)⁻¹ = b2 := by
        rw [haxb, mul_inv]
        calc x * (b1 * b2) * (x⁻¹ * b1⁻¹) = (x * x⁻¹) * (b1 * b1⁻¹) * b2 := by ac_rfl
          _ = b2 := by simp
      have h4 : a1 * a2 * (x * b2)⁻¹ = b1 := by
        rw [haxb, mul_inv]
        calc x * (b1 * b2) * (x⁻¹ * b2⁻¹) = (x * x⁻¹) * (b2 * b2⁻¹) * b1 := by ac_rfl
          _ = b1 := by simp
      have h5 : a1 * a2 * (y * c)⁻¹ = a1 * a2 * (c * y)⁻¹ := by rw [mul_comm y c]
      rw [h1, h2, h3, h4, h5]
      change (a2 ::ₘ a1 ::ₘ b2 ::ₘ b1 ::ₘ (a1 * a2 * (c * y)⁻¹) ::ₘ (0 : Multiset M)) =
        a1 ::ₘ a2 ::ₘ b1 ::ₘ b2 ::ₘ (a1 * a2 * (c * y)⁻¹) ::ₘ 0
      rw [Multiset.cons_swap a2 a1]
      congr 2
      exact Multiset.cons_swap b2 b1 _
    refine ⟨hdual, ?_⟩
    intro hline
    have hceq : a1 * a2 * (c * y)⁻¹ = c := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hline
      omega
    rw [hdual, hceq]
    rfl

/-- Free 3-involution auxiliary CM descent data (§5.4). -/
structure ThreeAuxCMInput (G : Type*) [CommGroup G] (X : Type*) [MulAction G X] where
  eta1 : G
  eta2 : G
  eta3 : G
  heta1_sq : eta1 ^ 2 = 1
  heta2_sq : eta2 ^ 2 = 1
  heta3_sq : eta3 ^ 2 = 1
  hfree : ∀ (ρ : X) (a b c : Fin 2),
    (eta1 ^ a.val * eta2 ^ b.val * eta3 ^ c.val) • ρ = ρ → a = 0 ∧ b = 0 ∧ c = 0
  rho1 : X
  rho2 : X
  rho3 : X
  hcompat12 : ∃ a b : Fin 2, rho2 = (eta1 ^ a.val * eta2 ^ b.val) • rho1
  hcompat13 : ∃ a c : Fin 2, rho3 = (eta1 ^ a.val * eta3 ^ c.val) • rho1
  hcompat23 : ∃ b c : Fin 2, rho3 = (eta2 ^ b.val * eta3 ^ c.val) • rho2

theorem thm_5_4_three_aux_cm_common_descent_proved :
    ∀ (G X : Type) [CommGroup G] [MulAction G X] (inp : ThreeAuxCMInput G X),
      ∃! ρ : X,
        (ρ = inp.rho1 ∨ ρ = inp.eta1 • inp.rho1) ∧
        (ρ = inp.rho2 ∨ ρ = inp.eta2 • inp.rho2) ∧
        (ρ = inp.rho3 ∨ ρ = inp.eta3 • inp.rho3) := by
  intro G X _ _ inp
  have hfin2_pow_sq : ∀ (g : G), g ^ 2 = 1 → ∀ (a : Fin 2), g ^ a.val * g ^ a.val = 1 := by
    intro g hg a
    fin_cases a
    · simp
    · simpa [sq] using hg
  rcases inp.hcompat12 with ⟨a12, b12, h12⟩
  rcases inp.hcompat13 with ⟨a13, c13, h13⟩
  rcases inp.hcompat23 with ⟨b23, c23, h23⟩
  let ρ : X := inp.eta1 ^ a12.val • inp.rho1
  have hρ1 : ρ = inp.rho1 ∨ ρ = inp.eta1 • inp.rho1 := by
    fin_cases a12
    · left; simp [ρ]
    · right; simp [ρ]
  have hρ2_eq : ρ = inp.eta2 ^ b12.val • inp.rho2 := by
    symm
    calc
      inp.eta2 ^ b12.val • inp.rho2
          = inp.eta2 ^ b12.val • ((inp.eta1 ^ a12.val * inp.eta2 ^ b12.val) • inp.rho1) := by
        rw [h12]
      _ = (inp.eta1 ^ a12.val * (inp.eta2 ^ b12.val * inp.eta2 ^ b12.val)) • inp.rho1 := by
        rw [smul_smul]; congr 1; ac_rfl
      _ = ρ := by
        rw [hfin2_pow_sq inp.eta2 inp.heta2_sq b12, mul_one]
  have hρ2 : ρ = inp.rho2 ∨ ρ = inp.eta2 • inp.rho2 := by
    rw [hρ2_eq]
    fin_cases b12
    · left; simp
    · right; simp
  have h13_23 :
      (inp.eta1 ^ a13.val * inp.eta3 ^ c13.val) • inp.rho1 =
      (inp.eta2 ^ b23.val * inp.eta3 ^ c23.val * (inp.eta1 ^ a12.val * inp.eta2 ^ b12.val)) •
        inp.rho1 := by
    rw [← h13, h23, h12, smul_smul]
  have hinv_pow : ∀ (g : G), g ^ 2 = 1 → ∀ (u v : Fin 2),
      g ^ u.val * g ^ v.val = g ^ ((u + v : Fin 2).val) := by
    intro g hg u v
    fin_cases u <;> fin_cases v
    · simp
    · simp
    · simp
    · simpa [sq] using hg
  have hprod_eq :
      (inp.eta1 ^ (a13 + a12 : Fin 2).val *
       inp.eta2 ^ (b23 + b12 : Fin 2).val *
       inp.eta3 ^ (c13 + c23 : Fin 2).val) • inp.rho1 = inp.rho1 := by
    have hmul := congrArg (fun z : X => (inp.eta1 ^ a13.val * inp.eta3 ^ c13.val) • z) h13_23
    rw [smul_smul, smul_smul] at hmul
    have hlhs : (inp.eta1 ^ a13.val * inp.eta3 ^ c13.val) *
        (inp.eta1 ^ a13.val * inp.eta3 ^ c13.val) = 1 := by
      calc
        _ = (inp.eta1 ^ a13.val * inp.eta1 ^ a13.val) *
            (inp.eta3 ^ c13.val * inp.eta3 ^ c13.val) := by ac_rfl
        _ = 1 := by
          rw [hfin2_pow_sq _ inp.heta1_sq, hfin2_pow_sq _ inp.heta3_sq, mul_one]
    have hrhs :
        (inp.eta1 ^ a13.val * inp.eta3 ^ c13.val) *
          (inp.eta2 ^ b23.val * inp.eta3 ^ c23.val * (inp.eta1 ^ a12.val * inp.eta2 ^ b12.val)) =
        inp.eta1 ^ (a13 + a12 : Fin 2).val *
          inp.eta2 ^ (b23 + b12 : Fin 2).val *
          inp.eta3 ^ (c13 + c23 : Fin 2).val := by
      rw [← hinv_pow _ inp.heta1_sq, ← hinv_pow _ inp.heta2_sq, ← hinv_pow _ inp.heta3_sq]
      ac_rfl
    rw [hlhs, one_smul, hrhs] at hmul
    exact hmul.symm
  have hzero := inp.hfree inp.rho1 (a13 + a12) (b23 + b12) (c13 + c23) hprod_eq
  have ha_eq : a13 = a12 := by
    have := hzero.1; fin_cases a13 <;> fin_cases a12 <;> simp_all
  have hρ3_eq : ρ = inp.eta3 ^ c13.val • inp.rho3 := by
    rw [h13, smul_smul, ha_eq]
    calc
      inp.eta1 ^ a12.val • inp.rho1
          = (inp.eta1 ^ a12.val * (inp.eta3 ^ c13.val * inp.eta3 ^ c13.val)) • inp.rho1 := by
        rw [hfin2_pow_sq _ inp.heta3_sq, mul_one]
      _ = (inp.eta3 ^ c13.val * (inp.eta1 ^ a12.val * inp.eta3 ^ c13.val)) • inp.rho1 := by
        congr 1; ac_rfl
  have hρ3 : ρ = inp.rho3 ∨ ρ = inp.eta3 • inp.rho3 := by
    rw [hρ3_eq]
    fin_cases c13
    · left; simp
    · right; simp
  refine ⟨ρ, ⟨hρ1, hρ2, hρ3⟩, ?_⟩
  intro ρ' ⟨h1', h2', _⟩
  have h1_rel : ∃ u : Fin 2, ρ' = inp.eta1 ^ u.val • ρ := by
    rcases hρ1 with hρ1 | hρ1 <;> rcases h1' with h1' | h1'
    · exact ⟨0, by simp [hρ1, h1']⟩
    · exact ⟨1, by simp [hρ1, h1']⟩
    · refine ⟨1, ?_⟩
      rw [hρ1, h1', Fin.val_one, pow_one, smul_smul, ← sq, inp.heta1_sq, one_smul]
    · exact ⟨0, by simp [hρ1, h1']⟩
  have h2_rel : ∃ v : Fin 2, ρ' = inp.eta2 ^ v.val • ρ := by
    rcases hρ2 with hρ2 | hρ2 <;> rcases h2' with h2' | h2'
    · exact ⟨0, by simp [hρ2, h2']⟩
    · exact ⟨1, by simp [hρ2, h2']⟩
    · refine ⟨1, ?_⟩
      rw [hρ2, h2', Fin.val_one, pow_one, smul_smul, ← sq, inp.heta2_sq, one_smul]
    · exact ⟨0, by simp [hρ2, h2']⟩
  rcases h1_rel with ⟨u, hu⟩
  rcases h2_rel with ⟨v, hv⟩
  have hfix : (inp.eta1 ^ u.val * inp.eta2 ^ v.val * inp.eta3 ^ (0 : Fin 2).val) • ρ = ρ := by
    have h := congrArg (fun z : X => inp.eta1 ^ u.val • z) (hu.symm.trans hv)
    rw [smul_smul, hfin2_pow_sq _ inp.heta1_sq, one_smul, smul_smul] at h
    simpa [pow_zero, mul_one] using h.symm
  have hu0 := (inp.hfree ρ u v 0 hfix).1
  rw [hu, hu0]
  simp

end SolvableBaseChange
