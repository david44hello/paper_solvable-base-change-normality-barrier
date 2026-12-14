/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SolvableBaseChange.Defs.Core
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-!
# Lane B Module 1: Local Monodromy-Kernel Peeling and Vertical Pole Isolation

Unconditional pure-Mathlib proofs for Section 6 of *Langlands Base Change Breaks the Normality
Barrier in Solvable Extensions* (`v1.02`):
- `lem_6_1_local_peel_min_and_bucket_proved` (Lemma 6.1: minimum paired endpoint, half-open bucket,
  partner formula)
- `lem_6_1_local_peel_injective_proved` (Lemma 6.1: full strong-induction peeling injectivity)
- `lem_6_4_finite_rational_vertical_poles_proved` (Lemma 6.4: vertical progression of poles vs.
  finitely many horizontal gamma lines)
- `lem_6_5_real_sign_multiplicity_recovery_proved` (§6.5: real-place sign multiplicity recovery)
-/

namespace SolvableBaseChange

private lemma ugBlock_neg_neg (blk : UGBlock) : blk.neg.neg = blk := by
  ext
  · simp [UGBlock.neg]
  · rfl

private lemma ugBlock_neg_mem_of_isPaired {M : Multiset UGBlock} (hM : IsPaired M)
    {blk : UGBlock} (hblk : blk ∈ M) : blk.neg ∈ M := by
  classical
  have hpos : 0 < M.count blk := Multiset.count_pos.mpr hblk
  have heq : M.count blk = M.count blk.neg := hM blk
  exact Multiset.count_pos.mp (heq ▸ hpos)

private lemma isPaired_erase_self {M : Multiset UGBlock} (hM : IsPaired M)
    {blk : UGBlock} (hself : blk.neg = blk) :
    letI := Classical.decEq UGBlock
    IsPaired (M.erase blk) := by
  classical
  intro x
  by_cases hx : x = blk
  · subst hx
    simp [hself]
  · have hxneg : x.neg ≠ blk := by
      intro h
      apply hx
      have := congrArg UGBlock.neg h
      rw [ugBlock_neg_neg, hself] at this
      exact this
    rw [Multiset.count_erase_of_ne hx, Multiset.count_erase_of_ne hxneg]
    exact hM x

private lemma isPaired_erase_pair {M : Multiset UGBlock} (hM : IsPaired M)
    {blk : UGBlock} (hne : blk.neg ≠ blk) :
    letI := Classical.decEq UGBlock
    IsPaired ((M.erase blk).erase blk.neg) := by
  classical
  intro x
  by_cases hx : x = blk
  · subst hx
    rw [Multiset.count_erase_of_ne hne.symm, Multiset.count_erase_self,
        Multiset.count_erase_self, Multiset.count_erase_of_ne hne, hM x]
  · by_cases hx2 : x = blk.neg
    · subst hx2
      rw [ugBlock_neg_neg, Multiset.count_erase_self, Multiset.count_erase_of_ne hne,
          Multiset.count_erase_of_ne hne.symm, Multiset.count_erase_self, hM blk]
    · have hxn1 : x.neg ≠ blk := by
        intro h
        apply hx2
        have := congrArg UGBlock.neg h
        rw [ugBlock_neg_neg] at this
        exact this
      have hxn2 : x.neg ≠ blk.neg := by
        intro h
        apply hx
        have := congrArg UGBlock.neg h
        rw [ugBlock_neg_neg, ugBlock_neg_neg] at this
        exact this
      rw [Multiset.count_erase_of_ne hx2, Multiset.count_erase_of_ne hx,
          Multiset.count_erase_of_ne hxn2, Multiset.count_erase_of_ne hxn1]
      exact hM x

/-- Lemma 6.1 (monodromy-kernel endpoint minimum and half-integer bucket uniqueness):
(a) Every nonempty paired multiset of `UGBlock`s achieves its minimum endpoint at a block with
`b ≤ 0`; (b) a block with `b ≤ 0` has endpoint in the unique half-open bucket `((h-2)/2, (h-1)/2]`,
which uniquely determines `(b, h)`; (c) partner endpoint equals `h - 1 - e`. -/
theorem lem_6_1_local_peel_min_and_bucket_proved :
    (∀ M : Multiset UGBlock, IsPaired M → M ≠ 0 →
      ∃ blk ∈ M, blk.b ≤ 0 ∧ ∀ blk' ∈ M, blk.rightEnd ≤ blk'.rightEnd) ∧
    (∀ blk : UGBlock, blk.b ≤ 0 →
      (((blk.h : ℝ) - 2) / 2 < blk.rightEnd ∧ blk.rightEnd ≤ ((blk.h : ℝ) - 1) / 2)) ∧
    (∀ blk1 blk2 : UGBlock,
      blk1.b ≤ 0 → blk2.b ≤ 0 → blk1.rightEnd = blk2.rightEnd → blk1 = blk2) ∧
    (∀ blk : UGBlock, blk.neg.rightEnd = ((blk.h : ℝ) - 1) - blk.rightEnd) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M hM hne
    classical
    have hfin : (M.map UGBlock.rightEnd).toFinset.Nonempty := by
      obtain ⟨blk0, hblk0⟩ := Multiset.exists_mem_of_ne_zero hne
      exact ⟨blk0.rightEnd, Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hblk0)⟩
    set emin := (M.map UGBlock.rightEnd).toFinset.min' hfin
    have hemin_mem : emin ∈ M.map UGBlock.rightEnd :=
      Multiset.mem_toFinset.mp (Finset.min'_mem _ hfin)
    obtain ⟨blk, hblk_mem, hblk_eq⟩ := Multiset.mem_map.mp hemin_mem
    have hmin : ∀ blk' ∈ M, blk.rightEnd ≤ blk'.rightEnd := by
      intro blk' hblk'
      rw [hblk_eq]
      exact Finset.min'_le _ _ (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hblk'))
    have hb : blk.b ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have hneg_mem : blk.neg ∈ M := ugBlock_neg_mem_of_isPaired hM hblk_mem
      have hle := hmin blk.neg hneg_mem
      simp only [UGBlock.rightEnd, UGBlock.neg] at hle
      linarith
    exact ⟨blk, hblk_mem, hb, hmin⟩
  · intro blk hb
    have hlo := blk.hb_lo
    simp only [UGBlock.rightEnd]
    constructor <;> linarith
  · intro blk1 blk2 hb1 hb2 heq
    have h1lo : ((blk1.h : ℝ) - 2) / 2 < blk1.rightEnd := by
      have := blk1.hb_lo; simp only [UGBlock.rightEnd]; linarith
    have h1hi : blk1.rightEnd ≤ ((blk1.h : ℝ) - 1) / 2 := by
      simp only [UGBlock.rightEnd]; linarith
    have h2lo : ((blk2.h : ℝ) - 2) / 2 < blk2.rightEnd := by
      have := blk2.hb_lo; simp only [UGBlock.rightEnd]; linarith
    have h2hi : blk2.rightEnd ≤ ((blk2.h : ℝ) - 1) / 2 := by
      simp only [UGBlock.rightEnd]; linarith
    have hh1 : (blk1.h : ℝ) < (blk2.h : ℝ) + 1 := by linarith
    have hh2 : (blk2.h : ℝ) < (blk1.h : ℝ) + 1 := by linarith
    have hh1' : blk1.h < blk2.h + 1 := by exact_mod_cast hh1
    have hh2' : blk2.h < blk1.h + 1 := by exact_mod_cast hh2
    have hh : blk1.h = blk2.h := by omega
    have hb : blk1.b = blk2.b := by
      simp only [UGBlock.rightEnd, hh] at heq
      linarith
    ext
    · exact hb
    · exact hh
  · intro blk
    simp only [UGBlock.rightEnd, UGBlock.neg]
    ring

/-- Lemma 6.1 (full monodromy-kernel endpoint peeling injectivity):
On paired multisets of unitary generic local Langlands blocks, the multiset of monodromy-kernel
endpoints `e = b + (h - 1)/2` uniquely determines the entire multiset of blocks `(b, h)`,
including exact `SL₂` monodromy lengths without regularity. -/
theorem lem_6_1_local_peel_injective_proved :
    ∀ M1 M2 : Multiset UGBlock,
      IsPaired M1 → IsPaired M2 →
      kernelEndpoints M1 = kernelEndpoints M2 →
      M1 = M2 := by
  classical
  have hgen : ∀ n : ℕ, ∀ M1 M2 : Multiset UGBlock,
      M1.card ≤ n → IsPaired M1 → IsPaired M2 →
      kernelEndpoints M1 = kernelEndpoints M2 → M1 = M2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro M1 M2 hcard hP1 hP2 hker
      by_cases hM1 : M1 = 0
      · subst hM1
        have hc2 : M2.card = 0 := by
          have := congrArg Multiset.card hker
          simpa [kernelEndpoints] using this.symm
        exact (Multiset.card_eq_zero.mp hc2).symm
      · have hM2 : M2 ≠ 0 := by
          intro h
          subst h
          have := congrArg Multiset.card hker
          simp [kernelEndpoints] at this
          exact hM1 this
        obtain ⟨blk1, hmem1, hb1, hmin1⟩ :=
          lem_6_1_local_peel_min_and_bucket_proved.1 M1 hP1 hM1
        obtain ⟨blk2, hmem2, hb2, hmin2⟩ :=
          lem_6_1_local_peel_min_and_bucket_proved.1 M2 hP2 hM2
        have h1_in_2 : blk1.rightEnd ∈ kernelEndpoints M2 := by
          rw [← hker]; exact Multiset.mem_map_of_mem _ hmem1
        have h2_in_1 : blk2.rightEnd ∈ kernelEndpoints M1 := by
          rw [hker]; exact Multiset.mem_map_of_mem _ hmem2
        obtain ⟨b2', hb2'_mem, hb2'_eq⟩ := Multiset.mem_map.mp h1_in_2
        obtain ⟨b1', hb1'_mem, hb1'_eq⟩ := Multiset.mem_map.mp h2_in_1
        have hle1 : blk2.rightEnd ≤ blk1.rightEnd := by
          rw [← hb2'_eq]; exact hmin2 b2' hb2'_mem
        have hle2 : blk1.rightEnd ≤ blk2.rightEnd := by
          rw [← hb1'_eq]; exact hmin1 b1' hb1'_mem
        have heq_end : blk1.rightEnd = blk2.rightEnd := le_antisymm hle2 hle1
        have hblk : blk1 = blk2 :=
          lem_6_1_local_peel_min_and_bucket_proved.2.2.1 blk1 blk2 hb1 hb2 heq_end
        subst hblk
        by_cases hb0 : blk1.b = 0
        · have hself : blk1.neg = blk1 := by
            ext
            · simp [UGBlock.neg, hb0]
            · rfl
          set M1' := M1.erase blk1
          set M2' := M2.erase blk1
          have hcons1 : blk1 ::ₘ M1' = M1 := Multiset.cons_erase hmem1
          have hcons2 : blk1 ::ₘ M2' = M2 := Multiset.cons_erase hmem2
          have hker' : kernelEndpoints M1' = kernelEndpoints M2' := by
            have h1 : kernelEndpoints M1 = blk1.rightEnd ::ₘ kernelEndpoints M1' := by
              rw [← hcons1]; simp [kernelEndpoints]
            have h2 : kernelEndpoints M2 = blk1.rightEnd ::ₘ kernelEndpoints M2' := by
              rw [← hcons2]; simp [kernelEndpoints]
            rw [h1, h2] at hker
            exact (Multiset.cons_inj_right _).mp hker
          have hcard' : M1'.card < M1.card := by
            rw [← hcons1, Multiset.card_cons]; omega
          have heq' : M1' = M2' :=
            ih M1'.card (by omega) M1' M2' le_rfl
              (isPaired_erase_self hP1 hself) (isPaired_erase_self hP2 hself) hker'
          rw [← hcons1, ← hcons2, heq']
        · have hlt : blk1.b < 0 := lt_of_le_of_ne hb1 hb0
          have hne : blk1.neg ≠ blk1 := by
            intro h
            have hb_eq : (-blk1.b : ℝ) = blk1.b := congrArg UGBlock.b h
            linarith
          have hneg1 : blk1.neg ∈ M1.erase blk1 := by
            rw [Multiset.mem_erase_of_ne hne]
            exact ugBlock_neg_mem_of_isPaired hP1 hmem1
          have hneg2 : blk1.neg ∈ M2.erase blk1 := by
            rw [Multiset.mem_erase_of_ne hne]
            exact ugBlock_neg_mem_of_isPaired hP2 hmem2
          set M1' := (M1.erase blk1).erase blk1.neg
          set M2' := (M2.erase blk1).erase blk1.neg
          have hcons1 : blk1 ::ₘ blk1.neg ::ₘ M1' = M1 := by
            rw [Multiset.cons_erase hneg1, Multiset.cons_erase hmem1]
          have hcons2 : blk1 ::ₘ blk1.neg ::ₘ M2' = M2 := by
            rw [Multiset.cons_erase hneg2, Multiset.cons_erase hmem2]
          have hker' : kernelEndpoints M1' = kernelEndpoints M2' := by
            have h1 : kernelEndpoints M1 =
                blk1.rightEnd ::ₘ blk1.neg.rightEnd ::ₘ kernelEndpoints M1' := by
              rw [← hcons1]; simp [kernelEndpoints]
            have h2 : kernelEndpoints M2 =
                blk1.rightEnd ::ₘ blk1.neg.rightEnd ::ₘ kernelEndpoints M2' := by
              rw [← hcons2]; simp [kernelEndpoints]
            rw [h1, h2] at hker
            exact (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp hker)
          have hcard' : M1'.card < M1.card := by
            rw [← hcons1, Multiset.card_cons, Multiset.card_cons]; omega
          have heq' : M1' = M2' :=
            ih M1'.card (by omega) M1' M2' le_rfl
              (isPaired_erase_pair hP1 hne) (isPaired_erase_pair hP2 hne) hker'
          rw [← hcons1, ← hcons2, heq']
  intro M1 M2 hP1 hP2 hker
  exact hgen M1.card M1 M2 le_rfl hP1 hP2 hker

/-- Lemma 6.4 (vertical progression of finite-place rational singularities vs. horizontal gamma lines):
For `q > 1` and `z₀ ≠ 0`, `exp(-s * log q) = z₀` has an infinite vertical progression of solutions
`s_k` along a single vertical line `Re(s_k) = σ₀` with pairwise distinct imaginary parts, so it
cannot be contained in any finite union of horizontal lines `{s | Im(s) ∈ F}`. -/
theorem lem_6_4_finite_rational_vertical_poles_proved :
    ∀ (q : ℝ) (z0 : ℂ), 1 < q → z0 ≠ 0 →
      ∃ s0 : ℂ,
        (∀ k : ℤ,
          let sk : ℂ := s0 + ((2 * Real.pi * (k : ℝ) / Real.log q : ℝ) : ℂ) * Complex.I
          Complex.exp (-sk * ((Real.log q : ℝ) : ℂ)) = z0 ∧ sk.re = s0.re) ∧
        (∀ F : Finset ℝ, ∃ k : ℤ,
          (s0 + ((2 * Real.pi * (k : ℝ) / Real.log q : ℝ) : ℂ) * Complex.I).im ∉ F) := by
  intro q z0 hq hz0
  have hlog_pos : 0 < Real.log q := Real.log_pos hq
  have hlog_ne : Real.log q ≠ 0 := ne_of_gt hlog_pos
  have hlog_cne : ((Real.log q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_ne
  refine ⟨-(Complex.log z0) / ((Real.log q : ℝ) : ℂ), ?_, ?_⟩
  · intro k
    constructor
    · have hexp_arg :
          -((-(Complex.log z0) / ((Real.log q : ℝ) : ℂ) +
              ((2 * Real.pi * (k : ℝ) / Real.log q : ℝ) : ℂ) * Complex.I) *
            ((Real.log q : ℝ) : ℂ)) =
          Complex.log z0 + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hlog_cne]
        ring
      rw [neg_mul]
      rw [hexp_arg, Complex.exp_add, Complex.exp_log hz0, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · simp
  · intro F
    let f : ℤ → ℝ := fun k =>
      (-(Complex.log z0) / ((Real.log q : ℝ) : ℂ) +
        ((2 * Real.pi * (k : ℝ) / Real.log q : ℝ) : ℂ) * Complex.I).im
    have hstep_pos : 0 < 2 * Real.pi / Real.log q := by positivity
    have hstep_ne : 2 * Real.pi / Real.log q ≠ 0 := ne_of_gt hstep_pos
    have hinj : Function.Injective f := by
      intro k1 k2 h
      have h1 : f k1 = (-(Complex.log z0) / ((Real.log q : ℝ) : ℂ)).im +
          (2 * Real.pi / Real.log q) * (k1 : ℝ) := by
        simp [f]; ring
      have h2 : f k2 = (-(Complex.log z0) / ((Real.log q : ℝ) : ℂ)).im +
          (2 * Real.pi / Real.log q) * (k2 : ℝ) := by
        simp [f]; ring
      rw [h1, h2] at h
      have hmul : (2 * Real.pi / Real.log q) * (k1 : ℝ) =
          (2 * Real.pi / Real.log q) * (k2 : ℝ) := add_left_cancel h
      have hk : (k1 : ℝ) = (k2 : ℝ) := mul_left_cancel₀ hstep_ne hmul
      exact_mod_cast hk
    have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hinj
    obtain ⟨y, ⟨k, rfl⟩, hy⟩ := hinf.exists_notMem_finset F
    exact ⟨k, hy⟩

/-- Section 6.5 (real-place sign multiplicity recovery): Knowing the sum `m_+ + m_-` (from
`W_ℂ`-restriction) and the difference `m_+ - m_-` (from untwisted minus twisted gamma pole order
at `s = -b`) uniquely determines both `m_+` and `m_-`. -/
theorem lem_6_5_real_sign_multiplicity_recovery_proved :
    ∀ mPlus mMinus mPlus' mMinus' : ℕ,
      mPlus + mMinus = mPlus' + mMinus' →
      (mPlus : ℤ) - (mMinus : ℤ) = (mPlus' : ℤ) - (mMinus' : ℤ) →
      mPlus = mPlus' ∧ mMinus = mMinus' := by
  intro mPlus mMinus mPlus' mMinus' hsum hdiff
  omega

end SolvableBaseChange
