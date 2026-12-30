/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SolvableBaseChange.Defs.Core

import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

public section

/-!
# Lane B Module 3: Appendix A — Central Extensions of `A₅` and 9 Projective Types

Unconditional pure-Mathlib proofs for Lemma 7.7 and Appendix A (Proposition A.1) of
*Langlands Base Change Breaks the Normality Barrier in Solvable Extensions* (`v1.02`):
- `lem_A_1_a5_central_ext_commutator_proved` (`|A₅| = 60`, `[A₅, A₅] = A₅`, central extension
  commutator surjection, `H = H' Z`, `H'` perfect, `H' ≤ N` for solvable `H / N`)
- `lem_A_1_klein_commutator_and_su2_proved` (`κ² = 1`, concrete `SU(2)` half-turns
  `[i σ₁, i σ₂] = -I₂`, coprime subgroup indices `gcd(15, 20, 12) = 1`)
- `lem_A_1_so4_five_cycle_golden_roots_proved` (`SO(4)` 5-cycle traces `a₅, b₅` are the two
  distinct golden roots of `X² - X - 1 = 0`)
- `thm_A_1_a5_nine_projective_types_complete_proved` (class sizes sum to `60`, all 9 `|tr|²`
  profiles average to `1`, pairwise distinct within each `κ`-row, sum-of-squares exhaustion `60`)
-/

namespace SolvableBaseChange

open scoped BigOperators commutatorElement

private lemma a5_commutator_eq_top : commutator (alternatingGroup (Fin 5)) = ⊤ := by
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  rcases hsimple.eq_bot_or_eq_top_of_normal (commutator (alternatingGroup (Fin 5))) with hbot | htop
  · exfalso
    let g1 : alternatingGroup (Fin 5) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 1 2,
        Equiv.Perm.mem_alternatingGroup.mpr (by
          rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; rfl)⟩
    let g2 : alternatingGroup (Fin 5) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 1 3,
        Equiv.Perm.mem_alternatingGroup.mpr (by
          rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; rfl)⟩
    have hmem : ⁅g1, g2⁆ ∈ commutator (alternatingGroup (Fin 5)) :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top g1) (Subgroup.mem_top g2)
    rw [hbot, Subgroup.mem_bot] at hmem
    have h0 := congrArg (fun p : alternatingGroup (Fin 5) => (p : Equiv.Perm (Fin 5)) 0) hmem
    simp [g1, g2, commutatorElement_def] at h0
    revert h0
    decide
  · exact htop

private lemma map_derivedSeries_le {G H : Type*} [Group G] [Group H]
    (f : G →* H) (n : ℕ) :
    Subgroup.map f (derivedSeries G n) ≤ derivedSeries H n := by
  induction n with
  | zero =>
    exact le_top
  | succ n ih =>
    rw [derivedSeries_succ, derivedSeries_succ, Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih ih

/-- Lemma 7.7 & Appendix A (`A₅` order, simplicity/perfectness, and central-extension commutator
structure): (a) `|A₅| = 60` and `[A₅, A₅] = A₅`; (b) for any finite central extension
`1 → Z → H → A₅ → 1`, `H' = [H, H]` surjects onto `A₅`, `H = H' Z`, `H'` is perfect, and every
normal subgroup `N ⊴ H` with solvable quotient `H / N` contains `H'`. -/
theorem lem_A_1_a5_central_ext_commutator_proved :
    (Fintype.card (alternatingGroup (Fin 5)) = 60 ∧
      commutator (alternatingGroup (Fin 5)) = ⊤) ∧
    (∀ (H : Type) [Group H] [Fintype H]
      (π : H →* alternatingGroup (Fin 5)),
      Function.Surjective π →
      π.ker ≤ Subgroup.center H →
      (Subgroup.map π (commutator H) = ⊤) ∧
      (commutator H ⊔ π.ker = ⊤) ∧
      (⁅commutator H, commutator H⁆ = commutator H) ∧
      (∀ (N : Subgroup H) [N.Normal], Group.IsSolvable (H ⧸ N) → commutator H ≤ N)) := by
  refine ⟨⟨?_, a5_commutator_eq_top⟩, ?_⟩
  · have h2 := two_mul_card_alternatingGroup (α := Fin 5)
    have hperm : Fintype.card (Equiv.Perm (Fin 5)) = 120 := by
      rw [Fintype.card_perm, Fintype.card_fin]
      norm_num
    omega
  · intro H _ _ π hsurj hker
    have hmap : Subgroup.map π (commutator H) = ⊤ := by
      change Subgroup.map π ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆ = ⊤
      rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr hsurj]
      exact a5_commutator_eq_top
    have hdecomp : ∀ h : H, ∃ c ∈ commutator H, ∃ z ∈ π.ker, h = c * z := by
      intro h
      have hmem : π h ∈ Subgroup.map π (commutator H) := by rw [hmap]; trivial
      obtain ⟨c, hc, hce⟩ := Subgroup.mem_map.mp hmem
      refine ⟨c, hc, c⁻¹ * h, ?_, by group⟩
      rw [MonoidHom.mem_ker, map_mul, map_inv, hce, inv_mul_cancel]
    have hsup : commutator H ⊔ π.ker = ⊤ := by
      rw [eq_top_iff]
      intro h _
      obtain ⟨c, hc, z, hz, rfl⟩ := hdecomp h
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hc) (Subgroup.mem_sup_right hz)
    have hperf : ⁅commutator H, commutator H⁆ = commutator H := by
      apply le_antisymm
      · exact Subgroup.commutator_le.mpr (fun x hx y hy => by
          change x * y * x⁻¹ * y⁻¹ ∈ commutator H
          exact Subgroup.mul_mem _
            (Subgroup.mul_mem _ (Subgroup.mul_mem _ hx hy) (Subgroup.inv_mem _ hx))
            (Subgroup.inv_mem _ hy))
      · change ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆ ≤ ⁅commutator H, commutator H⁆
        rw [Subgroup.commutator_le]
        intro x _ y _
        obtain ⟨c1, hc1, z1, hz1, rfl⟩ := hdecomp x
        obtain ⟨c2, hc2, z2, hz2, rfl⟩ := hdecomp y
        have hz1c := Subgroup.mem_center_iff.mp (hker hz1)
        have hz2c := Subgroup.mem_center_iff.mp (hker hz2)
        have hcomm_eq : ⁅c1 * z1, c2 * z2⁆ = ⁅c1, c2⁆ := by
          change (c1 * z1) * (c2 * z2) * (c1 * z1)⁻¹ * (c2 * z2)⁻¹ = c1 * c2 * c1⁻¹ * c2⁻¹
          rw [mul_inv_rev, mul_inv_rev]
          have h1 : z1 * c2 = c2 * z1 := (hz1c c2).symm
          have h2 : z1 * z2 = z2 * z1 := (hz1c z2).symm
          have h4 : z2 * c1⁻¹ = c1⁻¹ * z2 := (hz2c c1⁻¹).symm
          calc
            c1 * z1 * (c2 * z2) * (z1⁻¹ * c1⁻¹) * (z2⁻¹ * c2⁻¹)
                = c1 * ((z1 * c2) * z2) * (z1⁻¹ * c1⁻¹) * (z2⁻¹ * c2⁻¹) := by group
            _ = c1 * ((c2 * z1) * z2) * (z1⁻¹ * c1⁻¹) * (z2⁻¹ * c2⁻¹) := by rw [h1]
            _ = c1 * c2 * (z1 * z2) * (z1⁻¹ * c1⁻¹) * (z2⁻¹ * c2⁻¹) := by group
            _ = c1 * c2 * (z2 * z1) * (z1⁻¹ * c1⁻¹) * (z2⁻¹ * c2⁻¹) := by rw [h2]
            _ = c1 * c2 * (z2 * c1⁻¹) * (z2⁻¹ * c2⁻¹) := by group
            _ = c1 * c2 * (c1⁻¹ * z2) * (z2⁻¹ * c2⁻¹) := by rw [h4]
            _ = c1 * c2 * c1⁻¹ * c2⁻¹ := by group
        rw [hcomm_eq]
        exact Subgroup.commutator_mem_commutator hc1 hc2
    have hsolv : ∀ (N : Subgroup H) [N.Normal], Group.IsSolvable (H ⧸ N) → commutator H ≤ N := by
      intro N _ hNsolv
      have hcomm_le_ds : ∀ n : ℕ, commutator H ≤ derivedSeries H n := by
        intro n
        induction n with
        | zero => exact le_top
        | succ n ih =>
          rw [derivedSeries_succ, ← hperf]
          exact Subgroup.commutator_mono ih ih
      obtain ⟨n, hn⟩ := hNsolv.solvable
      let q : H →* H ⧸ N := QuotientGroup.mk' N
      have hq_le : Subgroup.map q (commutator H) ≤ ⊥ := by
        calc
          Subgroup.map q (commutator H)
              ≤ Subgroup.map q (derivedSeries H n) := Subgroup.map_mono (hcomm_le_ds n)
          _ ≤ derivedSeries (H ⧸ N) n := map_derivedSeries_le q n
          _ = ⊥ := hn
      intro x hx
      have hqx : q x = 1 := Subgroup.mem_bot.mp (hq_le (Subgroup.mem_map_of_mem q hx))
      exact (QuotientGroup.eq_one_iff x).mp hqx
    exact ⟨hmap, hsup, hperf, hsolv⟩

/-- Proposition A.1 (Klein-four lift commutator `κ² = 1`, concrete non-commuting `SU(2)` half-turn
lifts `[i σ₁, i σ₂] = -I₂`, and coprime subgroup indices `gcd(15, 20, 12) = 1`). -/
theorem lem_A_1_klein_commutator_and_su2_proved :
    (∀ (J : Type) [Group J] (a b : J),
      a ^ 2 ∈ Subgroup.center J →
      b ^ 2 ∈ Subgroup.center J →
      a * b * a⁻¹ * b⁻¹ ∈ Subgroup.center J →
      (a * b * a⁻¹ * b⁻¹) ^ 2 = 1) ∧
    (su2HalfTurn1 ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      Matrix.det su2HalfTurn1 = 1 ∧
      su2HalfTurn2 ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      Matrix.det su2HalfTurn2 = 1 ∧
      su2HalfTurn1 ^ 2 = -1 ∧
      su2HalfTurn2 ^ 2 = -1 ∧
      su2HalfTurn1 * su2HalfTurn2 * su2HalfTurn1⁻¹ * su2HalfTurn2⁻¹ = -1) ∧
    (Nat.gcd (Nat.gcd 15 20) 12 = 1 ∧
      (3 : ℤ) * 12 - 15 - 20 = 1 ∧
      15 * 4 = 60 ∧ 20 * 3 = 60 ∧ 12 * 5 = 60) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro J _ a b ha2 _ hc
    set c : J := a * b * a⁻¹ * b⁻¹
    have hca : c * a = a * c := (Subgroup.mem_center_iff.mp hc a).symm
    have hcb : c * b = b * c := (Subgroup.mem_center_iff.mp hc b).symm
    have ha2b : a ^ 2 * b = b * a ^ 2 := (Subgroup.mem_center_iff.mp ha2 b).symm
    have hab : a * b = c * b * a := by
      simp only [c]
      group
    have hstep : a ^ 2 * b = c ^ 2 * (b * a ^ 2) := by
      calc
        a ^ 2 * b = a * (a * b) := by rw [pow_two, mul_assoc]
        _ = a * (c * b * a) := by rw [hab]
        _ = (a * c) * b * a := by group
        _ = (c * a) * b * a := by rw [← hca]
        _ = c * (a * b) * a := by group
        _ = c * (c * b * a) * a := by rw [hab]
        _ = c ^ 2 * (b * a ^ 2) := by rw [pow_two, pow_two]; group
    have heq : c ^ 2 * (b * a ^ 2) = 1 * (b * a ^ 2) := by
      rw [← hstep, ha2b, one_mul]
    exact mul_right_cancel heq
  · have h1sq : su2HalfTurn1 ^ 2 = -1 := by
      rw [pow_two]
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [su2HalfTurn1]
    have h2sq : su2HalfTurn2 ^ 2 = -1 := by
      rw [pow_two]
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [su2HalfTurn2]
    have h1inv : su2HalfTurn1⁻¹ = -su2HalfTurn1 := by
      apply Matrix.inv_eq_right_inv
      rw [mul_neg, ← pow_two, h1sq, neg_neg]
    have h2inv : su2HalfTurn2⁻¹ = -su2HalfTurn2 := by
      apply Matrix.inv_eq_right_inv
      rw [mul_neg, ← pow_two, h2sq, neg_neg]
    refine ⟨?_, ?_, ?_, ?_, h1sq, h2sq, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
      fin_cases i <;> fin_cases j <;> simp [su2HalfTurn1]
    · rw [Matrix.det_fin_two]; simp [su2HalfTurn1]
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
      fin_cases i <;> fin_cases j <;> simp [su2HalfTurn2]
    · rw [Matrix.det_fin_two]; simp [su2HalfTurn2]
    · rw [h1inv, h2inv]
      ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply]
      fin_cases i <;> fin_cases j <;> simp [su2HalfTurn1, su2HalfTurn2]

/-- Proposition A.1 (`SO(4)` 5-cycle self-dual / anti-self-dual rotation traces):
For `α = 2π/5`, `β = 4π/5`, the two induced `SO(3)` traces `a₅ = 1 + 2 cos(β - α)` and
`b₅ = 1 + 2 cos(α + β)` are the two distinct golden roots of `X² - X - 1 = 0`. -/
theorem lem_A_1_so4_five_cycle_golden_roots_proved :
    let α : ℝ := 2 * Real.pi / 5
    let β : ℝ := 4 * Real.pi / 5
    let a5 : ℝ := 1 + 2 * Real.cos (β - α)
    let b5 : ℝ := 1 + 2 * Real.cos (α + β)
    a5 ^ 2 - a5 - 1 = 0 ∧
    b5 ^ 2 - b5 - 1 = 0 ∧
    a5 + b5 = 1 ∧
    a5 * b5 = -1 ∧
    a5 ≠ b5 := by
  dsimp only
  set x : ℝ := Real.cos (2 * Real.pi / 5)
  set y : ℝ := Real.cos (4 * Real.pi / 5)
  have hba : 4 * Real.pi / 5 - 2 * Real.pi / 5 = 2 * Real.pi / 5 := by ring
  have hab : 2 * Real.pi / 5 + 4 * Real.pi / 5 = 2 * Real.pi - 4 * Real.pi / 5 := by ring
  have hcos_ba : Real.cos (4 * Real.pi / 5 - 2 * Real.pi / 5) = x := by rw [hba]
  have hcos_ab : Real.cos (2 * Real.pi / 5 + 4 * Real.pi / 5) = y := by
    rw [hab, Real.cos_two_pi_sub]
  rw [hcos_ba, hcos_ab]
  have hsin_pos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin_ne : Real.sin (Real.pi / 5) ≠ 0 := ne_of_gt hsin_pos
  have hps1 : 2 * Real.sin (Real.pi / 5) * x =
      Real.sin (3 * Real.pi / 5) - Real.sin (Real.pi / 5) := by
    have h1 := Real.sin_add (2 * Real.pi / 5) (Real.pi / 5)
    rw [show 2 * Real.pi / 5 + Real.pi / 5 = 3 * Real.pi / 5 by ring] at h1
    have h2 := Real.sin_sub (2 * Real.pi / 5) (Real.pi / 5)
    rw [show 2 * Real.pi / 5 - Real.pi / 5 = Real.pi / 5 by ring] at h2
    linarith
  have hps2 : 2 * Real.sin (Real.pi / 5) * y =
      Real.sin Real.pi - Real.sin (3 * Real.pi / 5) := by
    have h1 := Real.sin_add (4 * Real.pi / 5) (Real.pi / 5)
    rw [show 4 * Real.pi / 5 + Real.pi / 5 = Real.pi by ring] at h1
    have h2 := Real.sin_sub (4 * Real.pi / 5) (Real.pi / 5)
    rw [show 4 * Real.pi / 5 - Real.pi / 5 = 3 * Real.pi / 5 by ring] at h2
    linarith
  have hsum_sin : 2 * Real.sin (Real.pi / 5) * (x + y) = -Real.sin (Real.pi / 5) := by
    calc
      2 * Real.sin (Real.pi / 5) * (x + y)
          = 2 * Real.sin (Real.pi / 5) * x + 2 * Real.sin (Real.pi / 5) * y := by ring
      _ = (Real.sin (3 * Real.pi / 5) - Real.sin (Real.pi / 5)) +
            (Real.sin Real.pi - Real.sin (3 * Real.pi / 5)) := by rw [hps1, hps2]
      _ = -Real.sin (Real.pi / 5) := by rw [Real.sin_pi]; ring
  have hsum_xy : x + y = -(1 / 2 : ℝ) := by
    have hmul : Real.sin (Real.pi / 5) * (2 * (x + y) + 1) = 0 := by linarith
    have h0 : 2 * (x + y) + 1 = 0 := (mul_eq_zero.mp hmul).resolve_left hsin_ne
    linarith
  have hprod_xy : 2 * x * y = x + y := by
    have h1 : Real.cos (2 * Real.pi / 5 + 4 * Real.pi / 5) =
        x * y - Real.sin (2 * Real.pi / 5) * Real.sin (4 * Real.pi / 5) := Real.cos_add _ _
    have h2 : Real.cos (4 * Real.pi / 5 - 2 * Real.pi / 5) =
        y * x + Real.sin (4 * Real.pi / 5) * Real.sin (2 * Real.pi / 5) := Real.cos_sub _ _
    rw [hcos_ab] at h1
    rw [hcos_ba] at h2
    linarith
  have hxy : x * y = -(1 / 4 : ℝ) := by linarith
  have hsum : (1 + 2 * x) + (1 + 2 * y) = 1 := by linarith
  have hprod : (1 + 2 * x) * (1 + 2 * y) = -1 := by nlinarith
  have ha : (1 + 2 * x) ^ 2 - (1 + 2 * x) - 1 = 0 := by nlinarith
  have hb : (1 + 2 * y) ^ 2 - (1 + 2 * y) - 1 = 0 := by nlinarith
  have hne : 1 + 2 * x ≠ 1 + 2 * y := by
    intro h
    nlinarith
  exact ⟨ha, hb, hsum, hprod, hne⟩

private lemma sum_a5Class {α : Type*} [AddCommMonoid α] (f : A5Class → α) :
    ∑ c : A5Class, f c = f .id + f .order2 + f .order3 + f .order5a + f .order5b := by
  rw [← Equiv.sum_comp a5ClassEquiv.symm]
  simp [Fin.sum_univ_five, a5ClassEquiv]

/-- Proposition A.1 (complete classification arithmetic of the 9 projective irreducible types of
central extensions of `A₅`):
(a) Class sizes `(1, 15, 20, 12, 12)` sum to `60`;
(b) all 9 squared-absolute-trace profiles weighted by class sizes sum to `60` (inner product `1`,
proving irreducibility of every entry in Table (A.1));
(c) within each `κ`-row, all entries have pairwise distinct `|tr|²` profiles (distinguished up to
arbitrary scalar twists);
(d) sums of squared dimensions equal `60 = [J : C]` in BOTH rows (`1²+3²+3²+4²+5² = 60` and
`2²+2²+4²+6² = 60`), exhausting all irreducibles of `J` with any central character `ψ`. -/
theorem thm_A_1_a5_nine_projective_types_complete_proved :
    (∑ c : A5Class, a5ClassSize c = 60) ∧
    (∀ a5 b5 : ℝ,
      a5 ^ 2 - a5 - 1 = 0 → b5 ^ 2 - b5 - 1 = 0 →
      a5 + b5 = 1 → a5 * b5 = -1 → a5 ≠ b5 →
      (∀ t : A5Type,
        ∑ c : A5Class, (a5ClassSize c : ℝ) * a5SqAbsTrace a5 b5 t c = 60) ∧
      (∀ t1 t2 : A5Type,
        a5TypeRow t1 = a5TypeRow t2 →
        (∀ c : A5Class, a5SqAbsTrace a5 b5 t1 c = a5SqAbsTrace a5 b5 t2 c) →
        t1 = t2)) ∧
    ((∑ t : A5Type, if a5TypeRow t = .plus then a5TypeDim t ^ 2 else 0) = 60) ∧
    ((∑ t : A5Type, if a5TypeRow t = .minus then a5TypeDim t ^ 2 else 0) = 60) := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro a5 b5 ha hb hsum hprod hne
  have ha2 : a5 ^ 2 = a5 + 1 := by linarith
  have hb2 : b5 ^ 2 = b5 + 1 := by linarith
  have ha3 : a5 ^ 3 = 2 * a5 + 1 := by nlinarith
  have hb3 : b5 ^ 3 = 2 * b5 + 1 := by nlinarith
  have ha4 : a5 ^ 4 = 3 * a5 + 2 := by nlinarith
  have hb4 : b5 ^ 4 = 3 * b5 + 2 := by nlinarith
  constructor
  · intro t
    rw [sum_a5Class]
    cases t <;> simp only [a5ClassSize, a5SqAbsTrace, a5TraceA, a5TraceB] <;>
      push_cast <;> ring_nf <;>
      (try simp only [ha4, hb4, ha3, hb3, ha2, hb2]) <;>
      nlinarith
  · intro t1 t2 hrow htr
    cases t1 <;> cases t2
    all_goals
      first
      | rfl
      | (simp [a5TypeRow] at hrow; done)
      | (have h0 := htr .id
         simp only [a5SqAbsTrace, a5TraceA, a5TraceB] at h0
         norm_num at h0; done)
      | (have h5 := htr .order5a
         simp only [a5SqAbsTrace, a5TraceA, a5TraceB] at h5
         nlinarith)

end SolvableBaseChange
