/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SolvableBaseChange.Defs.Core

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

public section

/-!
# Lane B Module 2: Arithmetic Applications Core Engines

Unconditional pure-Mathlib proofs for Section 7 of *Langlands Base Change Breaks the Normality
Barrier in Solvable Extensions* (`v1.02`):
- `lem_7_1_sym_exponents_and_obstruction_proved` (Proposition 7.1: `Sym^m` regular exponents,
  reverse-induction rank mismatch, even-`m` zero midpoint)
- `lem_7_3_tensor_nu_and_nonregular_weights_proved` (Proposition 7.3: adjoint twist rigidity
  `ν³ = 1 ∧ ν² = 1 → ν = 1` and non-regular elliptic-curve tensor weight lists)
- `lem_7_4_unipotent_perm_fixes_subspace_proved` (Lemma 7.4: unipotent operator stabilizing a
  subspace at a positive power stabilizes it itself over any `CharZero` field)
- `lem_7_5_siegel_spin_and_std_exponents_proved` (Corollary 7.5: degree-2 Siegel spin/standard
  regular exponents and 6-pairwise-sum identity)
- `lem_7_8_sato_tate_weyl_norm_proved` (Theorem 7.8: Sato–Tate Weyl integral normalization)
-/

namespace SolvableBaseChange

/-- Proposition 7.1 (`Sym^m` infinitesimal exponents, reverse induction rank mismatch, and even-`m`
joint regularity obstruction):
(a) For `v < u` with `u - v ∈ ℤ` and `u ∈ 1/2 + ℤ`, `symExponents u v m` has length `m + 1`, is
strictly decreasing (`Nodup`), lies in `m/2 + ℤ`, and `(1 - (m + 1))/2 = m * (-1/2)`;
(b) for `m ≥ 1` and `d > 1`, `(m + 1) * d ≠ m + 1`;
(c) for even `m = 2r` and `v = -u`, the midpoint exponent at `j = r` is `0`. -/
theorem lem_7_1_sym_exponents_and_obstruction_proved :
    (∀ (u v : ℝ) (m : ℕ), v < u → (∃ d : ℤ, u - v = d) → (∃ n : ℤ, u = (1 : ℝ) / 2 + n) →
      (symExponents u v m).length = m + 1 ∧
      (symExponents u v m).Nodup ∧
      (∀ x ∈ symExponents u v m, ∃ z : ℤ, x = (m : ℝ) / 2 + z) ∧
      (1 - ((m + 1 : ℕ) : ℝ)) / 2 = (m : ℝ) * (-(1 : ℝ) / 2)) ∧
    (∀ m d : ℕ, 1 ≤ m → 1 < d → (m + 1) * d ≠ m + 1) ∧
    (∀ (u : ℝ) (r : ℕ),
      (((2 * r - r : ℕ) : ℝ) * u + (r : ℝ) * (-u)) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v m hvu ⟨d, hd⟩ ⟨n, hn⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [symExponents]
    · simp only [symExponents]
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro j1 hj1 j2 hj2 heq
      rw [List.mem_range] at hj1 hj2
      have h1 : ((m - j1 : ℕ) : ℝ) = (m : ℝ) - (j1 : ℝ) := Nat.cast_sub (by omega)
      have h2 : ((m - j2 : ℕ) : ℝ) = (m : ℝ) - (j2 : ℝ) := Nat.cast_sub (by omega)
      rw [h1, h2] at heq
      have hdiff : ((j2 : ℝ) - (j1 : ℝ)) * (u - v) = 0 := by linarith
      have huv_ne : u - v ≠ 0 := by linarith
      have hj : (j2 : ℝ) - (j1 : ℝ) = 0 := (mul_eq_zero.mp hdiff).resolve_right huv_ne
      have hj' : (j1 : ℝ) = (j2 : ℝ) := by linarith
      exact_mod_cast hj'
    · intro x hx
      simp only [symExponents, List.mem_map, List.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      have hsub : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
      refine ⟨(m : ℤ) * n - (j : ℤ) * d, ?_⟩
      rw [hsub]
      push_cast
      have hv : v = u - (d : ℝ) := by linarith
      rw [hv, hn]
      ring
    · push_cast
      ring
  · intro m d _ hd
    nlinarith
  · intro u r
    have hsub : 2 * r - r = r := by omega
    rw [hsub]
    ring

/-- Proposition 7.3 (adjoint twist character `ν^3 = 1 ∧ ν^2 = 1 → ν = 1` and non-regularity of
elliptic-curve tensor weights `[0, 1, 1, 2]` and `[0, 1, 1, 2, 2, 3]`). -/
theorem lem_7_3_tensor_nu_and_nonregular_weights_proved :
    (∀ (G : Type) [Group G] (ν : G), ν ^ 3 = 1 → ν ^ 2 = 1 → ν = 1) ∧
    ¬([0, 1, 1, 2] : List ℤ).Nodup ∧
    ¬([0, 1, 1, 2, 2, 3] : List ℤ).Nodup := by
  refine ⟨?_, by decide, by decide⟩
  intro G _ ν h3 h2
  have h : ν ^ 2 * ν = 1 := by simpa [pow_succ] using h3
  simpa [h2] using h

private lemma poly_X_add_one_pow_sub_one (K : Type*) [CommRing K] (k : ℕ) :
    ∃ q : Polynomial K,
      (Polynomial.X + 1) ^ k - 1 =
        Polynomial.C (k : K) * Polynomial.X + Polynomial.X ^ 2 * q := by
  induction k with
  | zero =>
    exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨Polynomial.C (k : K) + q * (Polynomial.X + 1), ?_⟩
    have hstep :
        ((Polynomial.X : Polynomial K) + 1) ^ (k + 1) - 1 =
          (((Polynomial.X : Polynomial K) + 1) ^ k - 1) * ((Polynomial.X : Polynomial K) + 1) +
            (Polynomial.X : Polynomial K) := by
      ring
    rw [hstep, hq]
    push_cast
    rw [map_add, map_one]
    ring

private lemma poly_linear_plus_sq_pow (K : Type*) [CommRing K] (c : K) (q : Polynomial K)
    (m : ℕ) :
    ∃ qm : Polynomial K,
      (Polynomial.C c * Polynomial.X + Polynomial.X ^ 2 * q) ^ m =
        Polynomial.C (c ^ m) * Polynomial.X ^ m + Polynomial.X ^ (m + 1) * qm := by
  induction m with
  | zero =>
    exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨qm, hqm⟩ := ih
    refine ⟨Polynomial.C (c ^ m) * q + qm * Polynomial.C c + qm * Polynomial.X * q, ?_⟩
    rw [pow_succ, hqm, pow_succ c, map_mul, pow_succ Polynomial.X (m + 1), pow_succ Polynomial.X m]
    ring

/-- Lemma 7.4 (unipotent operator permuting subspaces fixes each subspace individually):
Over any field of characteristic `0`, if `T` is unipotent (`(T - 1)^N = 0`) and `T^k` (`k ≥ 1`)
stabilizes a subspace `W`, then `T` itself stabilizes `W`. -/
theorem lem_7_4_unipotent_perm_fixes_subspace_proved :
    ∀ (K V : Type) [Field K] [CharZero K] [AddCommGroup V] [Module K V]
      (T : Module.End K V) (W : Submodule K V) (k : ℕ),
      1 ≤ k →
      (∃ N : ℕ, (T - 1) ^ N = 0) →
      (∀ w ∈ W, (T ^ k) w ∈ W) →
      (∀ w ∈ W, T w ∈ W) := by
  intro K V _ _ _ _ T W k hk ⟨N, hN⟩ hTk
  set U : Module.End K V := T - 1
  have hTU : T = U + 1 := by simp [U]
  have hA_stab : ∀ w ∈ W, (T ^ k - 1) w ∈ W := by
    intro w hw
    simpa [LinearMap.sub_apply] using W.sub_mem (hTk w hw) hw
  have hApow_stab : ∀ m : ℕ, ∀ w ∈ W, ((T ^ k - 1) ^ m) w ∈ W := by
    intro m
    induction m with
    | zero =>
      intro w hw; simpa using hw
    | succ m ih =>
      intro w hw
      rw [pow_succ']
      exact hA_stab _ (ih w hw)
  obtain ⟨q, hq⟩ := poly_X_add_one_pow_sub_one K k
  have hA_eq :
      T ^ k - 1 = Polynomial.aeval U (Polynomial.C (k : K) * Polynomial.X + Polynomial.X ^ 2 * q) := by
    rw [← hq]
    simp [hTU]
  have hpoly_stab :
      ∀ m : ℕ, (∀ j : ℕ, m ≤ j → ∀ w ∈ W, (U ^ j) w ∈ W) →
        ∀ p : Polynomial K, ∀ w ∈ W, (U ^ m * Polynomial.aeval U p) w ∈ W := by
    intro m hm p
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 =>
      intro w hw
      rw [map_add, mul_add]
      exact W.add_mem (ih1 w hw) (ih2 w hw)
    | monomial n a =>
      intro w hw
      have hterm :
          U ^ m * Polynomial.aeval U (Polynomial.monomial n a) = a • U ^ (m + n) := by
        calc
          U ^ m * Polynomial.aeval U (Polynomial.monomial n a)
              = U ^ m * (algebraMap K (Module.End K V) a * U ^ n) := by
                rw [Polynomial.aeval_monomial]
          _ = (U ^ m * algebraMap K (Module.End K V) a) * U ^ n := (mul_assoc _ _ _).symm
          _ = (algebraMap K (Module.End K V) a * U ^ m) * U ^ n := by rw [Algebra.commutes]
          _ = algebraMap K (Module.End K V) a * U ^ (m + n) := by rw [mul_assoc, ← pow_add]
          _ = a • U ^ (m + n) := (Algebra.smul_def _ _).symm
      rw [hterm, LinearMap.smul_apply]
      exact W.smul_mem a (hm (m + n) (Nat.le_add_right m n) w hw)
  have hdown : ∀ d : ℕ, ∀ m : ℕ, 1 ≤ m → N ≤ m + d → ∀ w ∈ W, (U ^ m) w ∈ W := by
    intro d
    induction d with
    | zero =>
      intro m _ hNm w _
      have hm : m = (m - N) + N := by omega
      have hzero : U ^ m = 0 := by
        rw [hm, pow_add, hN, mul_zero]
      rw [hzero, LinearMap.zero_apply]
      exact W.zero_mem
    | succ d ih =>
      intro m hm hNm w hw
      obtain ⟨qm, hqm⟩ := poly_linear_plus_sq_pow K (k : K) q m
      have hpow_eq :
          (T ^ k - 1) ^ m =
            ((k : K) ^ m) • U ^ m + U ^ (m + 1) * Polynomial.aeval U qm := by
        rw [hA_eq, ← map_pow, hqm, map_add, map_mul, map_mul,
            Polynomial.aeval_C, Polynomial.aeval_X_pow, Polynomial.aeval_X_pow,
            ← Algebra.smul_def]
      have h1 : ((T ^ k - 1) ^ m) w ∈ W := hApow_stab m w hw
      have h2 : (U ^ (m + 1) * Polynomial.aeval U qm) w ∈ W := by
        apply hpoly_stab (m + 1)
        · intro j hj
          exact ih j (by omega) (by omega)
        · exact hw
      have h3 : (((k : K) ^ m) • U ^ m) w ∈ W := by
        have heq : (((k : K) ^ m) • U ^ m) w =
            ((T ^ k - 1) ^ m) w - (U ^ (m + 1) * Polynomial.aeval U qm) w := by
          rw [hpow_eq, LinearMap.add_apply]
          abel
        rw [heq]
        exact W.sub_mem h1 h2
      have hk_ne : ((k : K) ^ m) ≠ 0 := by
        apply pow_ne_zero
        exact Nat.cast_ne_zero.mpr (by omega)
      have hsmul : ((k : K) ^ m)⁻¹ • (((k : K) ^ m) • ((U ^ m) w)) ∈ W := by
        simpa [LinearMap.smul_apply] using W.smul_mem (((k : K) ^ m)⁻¹) h3
      rwa [inv_smul_smul₀ hk_ne] at hsmul
  intro w hw
  have hUw : U w ∈ W := by
    simpa [pow_one] using hdown N 1 le_rfl (by omega) w hw
  have hTw : T w = U w + w := by
    simp [U]
  rw [hTw]
  exact W.add_mem hUw hw

/-- Corollary 7.5 (degree-2 Siegel spin and standard lift regular algebraic exponents):
For every weight `k ≥ 3`, the 4 spin exponents `±(2k - 3)/2, ±1/2` are distinct and lie in
`3/2 + ℤ`, the 5 standard exponents `k - 1, k - 2, 0, 2 - k, 1 - k` are distinct integers, and the
6 pairwise sums of the spin list equal the standard list plus one extra `0`. -/
theorem lem_7_5_siegel_spin_and_std_exponents_proved :
    ∀ k : ℤ, 3 ≤ k →
      (siegelSpinExponents k).Nodup ∧
      (∀ x ∈ siegelSpinExponents k, ∃ z : ℤ, x = (3 : ℝ) / 2 + z) ∧
      (siegelStdExponents k).Nodup ∧
      (∀ x ∈ siegelStdExponents k, ∃ z : ℤ, x = (z : ℝ)) ∧
      pairwiseSums (siegelSpinExponents k) =
        (siegelStdExponents k : Multiset ℝ) + ({(0 : ℝ)} : Multiset ℝ) := by
  intro k hk
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [siegelSpinExponents, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, not_false_eq_true, List.nodup_nil, and_true]
    push_cast
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> (intro h; linarith)
  · intro x hx
    simp only [siegelSpinExponents, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine ⟨k - 3, ?_⟩; push_cast; ring
    · refine ⟨-1, ?_⟩; push_cast; ring
    · refine ⟨-2, ?_⟩; push_cast; ring
    · refine ⟨-k, ?_⟩; push_cast; ring
  · simp only [siegelStdExponents, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, not_false_eq_true, List.nodup_nil, and_true]
    push_cast
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> (intro h; linarith)
  · intro x hx
    simp only [siegelStdExponents, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨k - 1, by rfl⟩
    · exact ⟨k - 2, by rfl⟩
    · exact ⟨0, by simp⟩
    · exact ⟨2 - k, by rfl⟩
    · exact ⟨1 - k, by rfl⟩
  · simp only [siegelSpinExponents, siegelStdExponents, pairwiseSums, List.map_cons, List.map_nil,
      add_zero]
    have h1 : (((2 * k - 3 : ℤ) : ℝ) / 2 + (1 : ℝ) / 2) = ((k - 1 : ℤ) : ℝ) := by
      push_cast; ring
    have h2 : (((2 * k - 3 : ℤ) : ℝ) / 2 + -((1 : ℝ) / 2)) = ((k - 2 : ℤ) : ℝ) := by
      push_cast; ring
    have h3 : (((2 * k - 3 : ℤ) : ℝ) / 2 + -(((2 * k - 3 : ℤ) : ℝ) / 2)) = 0 := by ring
    have h4 : ((1 : ℝ) / 2 + -((1 : ℝ) / 2)) = 0 := by ring
    have h5 : ((1 : ℝ) / 2 + -(((2 * k - 3 : ℤ) : ℝ) / 2)) = ((2 - k : ℤ) : ℝ) := by
      push_cast; ring
    have h6 : (-((1 : ℝ) / 2) + -(((2 * k - 3 : ℤ) : ℝ) / 2)) = ((1 - k : ℤ) : ℝ) := by
      push_cast; ring
    rw [h1, h2, h3, h4, h5, h6]
    change (([((k - 1 : ℤ) : ℝ), ((k - 2 : ℤ) : ℝ), 0] ++
      ([0, ((2 - k : ℤ) : ℝ)] ++ [((1 - k : ℤ) : ℝ)]) : List ℝ) : Multiset ℝ) =
      (([((k - 1 : ℤ) : ℝ), ((k - 2 : ℤ) : ℝ), 0, ((2 - k : ℤ) : ℝ), ((1 - k : ℤ) : ℝ)] ++
        [0] : List ℝ) : Multiset ℝ)
    rw [Multiset.coe_eq_coe]
    simp only [List.cons_append, List.nil_append]
    exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
      (List.Perm.trans (List.Perm.swap _ _ _)
        (List.Perm.cons _ (List.Perm.trans (List.Perm.swap _ _ _) (List.Perm.cons _ (List.Perm.refl _)))))))

/-- Theorem 7.8 (Sato–Tate Weyl integration measure normalization):
`(2 / π) * ∫_0^π sin²(θ) dθ = 1`. -/
theorem lem_7_8_sato_tate_weyl_norm_proved :
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 2 = 1 := by
  let F : ℝ → ℝ := fun θ => θ / 2 - Real.sin (2 * θ) / 4
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt F ((Real.sin θ) ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ := by
      simpa using (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (2 * x) / 4) (Real.cos (2 * θ) * 2 / 4) θ := by
      have hm : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by
        simpa using (hasDerivAt_id θ).const_mul 2
      exact (hm.sin).div_const 4
    have hsub := h1.sub h2
    have heq : 1 / 2 - Real.cos (2 * θ) * 2 / 4 = (Real.sin θ) ^ 2 := by
      rw [Real.cos_two_mul', Real.cos_sq']
      ring
    rwa [heq] at hsub
  have hint : IntervalIntegrable (fun θ : ℝ => (Real.sin θ) ^ 2) MeasureTheory.volume 0 Real.pi := by
    exact (Real.continuous_sin.pow 2).intervalIntegrable 0 Real.pi
  have hval : ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 2 = F Real.pi - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hval]
  have hF : F Real.pi - F 0 = Real.pi / 2 := by
    simp [F, Real.sin_two_mul, Real.sin_pi]
  rw [hF]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

end SolvableBaseChange
