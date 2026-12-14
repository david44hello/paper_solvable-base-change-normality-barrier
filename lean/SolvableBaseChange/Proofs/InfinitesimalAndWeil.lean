/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SolvableBaseChange.Defs.Core
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

public section

/-!
# Infinitesimal Temperedness, Semisimple Weil Support Recovery, and Satake Bounds (§2)

Unconditional pure-Mathlib proofs of:
- `lem_2_1_inf_tempered_and_lattice_proved` (Lemma 2.1)
- `lem_2_2_weil_support_nested_and_injective_proved` (Lemma 2.2)
- `lem_2_4_satake_root_product_bound_proved` (Lemma 2.4 unramified factor bound)
-/

namespace SolvableBaseChange

open scoped BigOperators

theorem lem_2_1_inf_tempered_and_lattice_proved :
    (∀ b : ℝ, |b| < (1 : ℝ) / 2 → (∃ k : ℤ, 2 * b = k) → b = 0) ∧
    (∀ (m : ℕ) (s0 u0 : ℝ),
      (∃ k : ℤ, 2 * u0 = k) →
      (∃ n0 : ℤ, u0 + s0 = ((m : ℝ) - 1) / 2 + n0) →
      (∃ j : ℤ, 2 * s0 = j) ∧
      (∃ j' : ℤ, 2 * (s0 + (1 - (m : ℝ)) / 2) = j') ∧
      (∀ u : ℝ, (∃ n : ℤ, u + s0 = ((m : ℝ) - 1) / 2 + n) →
        ∃ z : ℤ, u + (s0 + (1 - (m : ℝ)) / 2) = z)) ∧
    (∀ L S : List ℝ, L.Nodup → S.Sublist L → (∀ x ∈ S, x = 0) → S.length ≤ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb ⟨k, hk⟩
    have hlt : |(k : ℝ)| < 1 := by
      rw [← hk, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hk_lt : -1 < (k : ℝ) ∧ (k : ℝ) < 1 := abs_lt.mp hlt
    have hk0 : k = 0 := by
      have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_lt.1
      have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt.2
      omega
    rw [hk0, Int.cast_zero] at hk
    linarith
  · intro m s0 u0 ⟨k, hk⟩ ⟨n0, hn0⟩
    refine ⟨⟨(m : ℤ) - 1 + 2 * n0 - k, ?_⟩, ⟨2 * n0 - k, ?_⟩, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith
    · intro u ⟨n, hn⟩
      exact ⟨n, by linarith⟩
  · intro L S hL hSL hzero
    have hS : S.Nodup := hL.sublist hSL
    cases S with
    | nil => simp
    | cons a tl =>
      cases tl with
      | nil => simp
      | cons b rest =>
        have ha : a = 0 := hzero a (by simp)
        have hb : b = 0 := hzero b (by simp)
        rw [List.nodup_cons] at hS
        exfalso
        exact hS.1 (by simp [ha, hb])

private lemma ugblock_mem_supportMultiset_iff (blk : UGBlock) (x : ℝ) :
    x ∈ blk.supportMultiset ↔ ∃ j : ℕ, j < blk.h ∧ x = blk.leftEnd + (j : ℝ) := by
  simp [UGBlock.supportMultiset, UGBlock.supportList, eq_comm]

private lemma ugblock_leftEnd_mem (blk : UGBlock) : blk.leftEnd ∈ blk.supportMultiset := by
  rw [ugblock_mem_supportMultiset_iff]
  exact ⟨0, by have := blk.hh; omega, by simp⟩

private lemma ugblock_rightEnd_mem (blk : UGBlock) : blk.rightEnd ∈ blk.supportMultiset := by
  rw [ugblock_mem_supportMultiset_iff]
  refine ⟨blk.h - 1, by have := blk.hh; omega, ?_⟩
  have hh : (1 : ℕ) ≤ blk.h := blk.hh
  have hcast : ((blk.h - 1 : ℕ) : ℝ) = (blk.h : ℝ) - 1 := by
    simpa using (Nat.cast_sub (R := ℝ) hh)
  rw [hcast]
  unfold UGBlock.leftEnd UGBlock.rightEnd
  ring

private lemma ugblock_eq_of_same_h_and_translate (blk1 blk2 : UGBlock)
    (hh : blk1.h = blk2.h) (ht : ∃ k : ℤ, blk1.leftEnd - blk2.leftEnd = k) :
    blk1 = blk2 := by
  rcases ht with ⟨k, hk⟩
  have hdiff : blk1.b - blk2.b = (k : ℝ) := by
    unfold UGBlock.leftEnd at hk
    rw [hh] at hk
    linarith
  have hlt : |(k : ℝ)| < 1 := by
    rw [← hdiff, abs_lt]
    constructor <;> linarith [blk1.hb_lo, blk1.hb_hi, blk2.hb_lo, blk2.hb_hi]
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast (abs_lt.mp hlt).1
    have h2 : k < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hlt).2
    omega
  rw [hk0, Int.cast_zero] at hdiff
  have hb : blk1.b = blk2.b := by linarith
  exact UGBlock.ext hb hh

private lemma ugblock_nested_of_le_h (blk1 blk2 : UGBlock)
    (hh : blk1.h ≤ blk2.h) (ht : ∃ k : ℤ, blk1.leftEnd - blk2.leftEnd = k) :
    blk2.leftEnd ≤ blk1.leftEnd ∧ blk1.rightEnd ≤ blk2.rightEnd := by
  rcases ht with ⟨k, hk⟩
  have hdiff_b : blk1.b - blk2.b = (k : ℝ) + ((blk1.h : ℝ) - (blk2.h : ℝ)) / 2 := by
    unfold UGBlock.leftEnd at hk
    linarith
  have h2b : 2 * (blk1.b - blk2.b) = 2 * (k : ℝ) + ((blk1.h : ℝ) - (blk2.h : ℝ)) := by linarith
  have hbound : -2 < 2 * (blk1.b - blk2.b) ∧ 2 * (blk1.b - blk2.b) < 2 := by
    constructor <;> linarith [blk1.hb_lo, blk1.hb_hi, blk2.hb_lo, blk2.hb_hi]
  have hz : ((-2 : ℤ) : ℝ) < ((2 * k + ((blk1.h : ℤ) - (blk2.h : ℤ)) : ℤ) : ℝ) ∧
      ((2 * k + ((blk1.h : ℤ) - (blk2.h : ℤ)) : ℤ) : ℝ) < (2 : ℤ) := by
    push_cast
    constructor <;> linarith
  have hz_int : (-2 : ℤ) < 2 * k + ((blk1.h : ℤ) - (blk2.h : ℤ)) ∧
      2 * k + ((blk1.h : ℤ) - (blk2.h : ℤ)) < 2 :=
    ⟨by exact_mod_cast hz.1, by exact_mod_cast hz.2⟩
  -- So |2*k + (h1 - h2)| <= 1, i.e. |b1 - b2| <= 1/2, while (h2 - h1)/2 >= 0!
  have hsub_le : (blk1.h : ℤ) ≤ (blk2.h : ℤ) := Int.ofNat_le.mpr hh
  have hk_ge : (0 : ℤ) ≤ k := by omega
  have hright_int : k + (blk1.h : ℤ) ≤ (blk2.h : ℤ) := by omega
  have hleft : blk2.leftEnd ≤ blk1.leftEnd := by
    have hk_real : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    linarith
  have hright : blk1.rightEnd ≤ blk2.rightEnd := by
    have hr : (k : ℝ) + (blk1.h : ℝ) ≤ (blk2.h : ℝ) := by exact_mod_cast hright_int
    unfold UGBlock.leftEnd at hk
    unfold UGBlock.rightEnd
    linarith
  exact ⟨hleft, hright⟩

private lemma supportMult_add (M1 M2 : Multiset UGBlock) (x : ℝ) :
    supportMult (M1 + M2) x = supportMult M1 x + supportMult M2 x := by
  classical
  simp [supportMult, Multiset.count_add]

private lemma supportMult_singleton_pos_iff (blk : UGBlock) (x : ℝ) :
    0 < supportMult ({blk} : Multiset UGBlock) x ↔ x ∈ blk.supportMultiset := by
  classical
  simp [supportMult, Multiset.count_pos]

private lemma supportMult_pos_iff (M : Multiset UGBlock) (x : ℝ) :
    0 < supportMult M x ↔ ∃ blk ∈ M, x ∈ blk.supportMultiset := by
  classical
  simp [supportMult, Multiset.count_pos, Multiset.mem_bind]

private lemma supportMult_injective_aux :
    ∀ n : ℕ, ∀ M1 M2 : Multiset UGBlock,
      M1.card + M2.card = n →
      (∀ x : ℝ, supportMult M1 x = supportMult M2 x) →
      M1 = M2 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M1 M2 hcard heq
    by_cases hM1 : M1 = 0
    · subst hM1
      by_contra hM2
      obtain ⟨blk, hblk⟩ := Multiset.exists_mem_of_ne_zero (Ne.symm hM2)
      have hpos : 0 < supportMult M2 blk.leftEnd :=
        (supportMult_pos_iff M2 blk.leftEnd).mpr ⟨blk, hblk, ugblock_leftEnd_mem blk⟩
      have h0 : supportMult (0 : Multiset UGBlock) blk.leftEnd = 0 := by
        simp [supportMult]
      rw [← heq blk.leftEnd, h0] at hpos
      exact Nat.lt_irrefl 0 hpos
    · by_cases hM2 : M2 = 0
      · subst hM2
        obtain ⟨blk, hblk⟩ := Multiset.exists_mem_of_ne_zero hM1
        have hpos : 0 < supportMult M1 blk.leftEnd :=
          (supportMult_pos_iff M1 blk.leftEnd).mpr ⟨blk, hblk, ugblock_leftEnd_mem blk⟩
        have h0 : supportMult (0 : Multiset UGBlock) blk.leftEnd = 0 := by
          simp [supportMult]
        rw [heq blk.leftEnd, h0] at hpos
        exfalso
        exact Nat.lt_irrefl 0 hpos
      · -- Both M1 and M2 are nonempty; pick a block of maximum h in M1 + M2.
        have hne : (M1 + M2).toFinset.Nonempty := by
          obtain ⟨blk, hblk⟩ := Multiset.exists_mem_of_ne_zero hM1
          exact ⟨blk, Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hblk))⟩
        obtain ⟨bmax, hbmax_fin, hbmax_ge⟩ := Finset.exists_max_image _ (fun b : UGBlock => b.h) hne
        have hbmax_mem : bmax ∈ M1 + M2 := Multiset.mem_toFinset.mp hbmax_fin
        have hmax_all : ∀ b ∈ M1 + M2, b.h ≤ bmax.h := fun b hb =>
          hbmax_ge b (Multiset.mem_toFinset.mpr hb)
        -- Helper: if bmax ∈ A and supportMult A = supportMult B and ∀ b ∈ B, b.h ≤ bmax.h, then bmax ∈ B.
        have htransfer : ∀ A B : Multiset UGBlock,
            bmax ∈ A →
            (∀ b ∈ B, b.h ≤ bmax.h) →
            (∀ x : ℝ, supportMult A x = supportMult B x) →
            bmax ∈ B := by
          intro A B hA hle hAB
          by_cases hbpos : 0 ≤ bmax.b
          · have hposA : 0 < supportMult A bmax.rightEnd :=
              (supportMult_pos_iff A bmax.rightEnd).mpr ⟨bmax, hA, ugblock_rightEnd_mem bmax⟩
            rw [hAB] at hposA
            obtain ⟨b2, hb2B, hb2_mem⟩ := (supportMult_pos_iff B bmax.rightEnd).mp hposA
            obtain ⟨j, hj, hxj⟩ := (ugblock_mem_supportMultiset_iff b2 bmax.rightEnd).mp hb2_mem
            have htranslate : ∃ k : ℤ, b2.leftEnd - bmax.leftEnd = k := by
              refine ⟨(bmax.h : ℤ) - 1 - (j : ℤ), ?_⟩
              unfold UGBlock.leftEnd UGBlock.rightEnd at hxj
              unfold UGBlock.leftEnd
              push_cast
              linarith
            have hnest := ugblock_nested_of_le_h b2 bmax (hle b2 hb2B) htranslate
            have hj_le : (j : ℝ) ≤ (b2.h : ℝ) - 1 := by
              have : j ≤ b2.h - 1 := by omega
              have hcast : ((b2.h - 1 : ℕ) : ℝ) = (b2.h : ℝ) - 1 := by
                simpa using (Nat.cast_sub (R := ℝ) b2.hh)
              rw [← hcast]
              exact_mod_cast this
            have hright_ge : bmax.rightEnd ≤ b2.rightEnd := by
              unfold UGBlock.leftEnd at hxj
              unfold UGBlock.rightEnd at hxj ⊢
              linarith
            have hright_eq : b2.rightEnd = bmax.rightEnd := le_antisymm hnest.2 hright_ge
            have hheq : b2.h = bmax.h := by
              by_contra hne_h
              have hlt_h : b2.h < bmax.h := lt_of_le_of_ne (hle b2 hb2B) hne_h
              have hstep : (1 : ℝ) ≤ (bmax.h : ℝ) - (b2.h : ℝ) := by
                have : (b2.h : ℤ) + 1 ≤ (bmax.h : ℤ) := by omega
                have : (b2.h : ℝ) + 1 ≤ (bmax.h : ℝ) := by exact_mod_cast this
                linarith
              unfold UGBlock.rightEnd at hright_eq
              linarith [b2.hb_hi]
            have hbeq : b2 = bmax := ugblock_eq_of_same_h_and_translate b2 bmax hheq htranslate
            simpa [hbeq] using hb2B
          · have hbneg : bmax.b ≤ 0 := le_of_not_ge hbpos
            have hposA : 0 < supportMult A bmax.leftEnd :=
              (supportMult_pos_iff A bmax.leftEnd).mpr ⟨bmax, hA, ugblock_leftEnd_mem bmax⟩
            rw [hAB] at hposA
            obtain ⟨b2, hb2B, hb2_mem⟩ := (supportMult_pos_iff B bmax.leftEnd).mp hposA
            obtain ⟨j, hj, hxj⟩ := (ugblock_mem_supportMultiset_iff b2 bmax.leftEnd).mp hb2_mem
            have htranslate : ∃ k : ℤ, b2.leftEnd - bmax.leftEnd = k :=
              ⟨-(j : ℤ), by push_cast; linarith⟩
            have hnest := ugblock_nested_of_le_h b2 bmax (hle b2 hb2B) htranslate
            have hleft_le : b2.leftEnd ≤ bmax.leftEnd := by
              have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
              linarith
            have hleft_eq : b2.leftEnd = bmax.leftEnd := le_antisymm hleft_le hnest.1
            have hheq : b2.h = bmax.h := by
              by_contra hne_h
              have hlt_h : b2.h < bmax.h := lt_of_le_of_ne (hle b2 hb2B) hne_h
              have hstep : (1 : ℝ) ≤ (bmax.h : ℝ) - (b2.h : ℝ) := by
                have : (b2.h : ℤ) + 1 ≤ (bmax.h : ℤ) := by omega
                have : (b2.h : ℝ) + 1 ≤ (bmax.h : ℝ) := by exact_mod_cast this
                linarith
              unfold UGBlock.leftEnd at hleft_eq
              linarith [b2.hb_lo]
            have hbeq : b2 = bmax := ugblock_eq_of_same_h_and_translate b2 bmax hheq htranslate
            simpa [hbeq] using hb2B
        have hboth : bmax ∈ M1 ∧ bmax ∈ M2 := by
          rcases Multiset.mem_add.mp hbmax_mem with h1 | h2
          · exact ⟨h1, htransfer M1 M2 h1 (fun b hb => hmax_all b (Multiset.mem_add.mpr (Or.inr hb))) heq⟩
          · exact ⟨htransfer M2 M1 h2 (fun b hb => hmax_all b (Multiset.mem_add.mpr (Or.inl hb)))
              (fun x => (heq x).symm), h2⟩
        obtain ⟨M1', rfl⟩ := Multiset.exists_cons_of_mem hboth.1
        obtain ⟨M2', rfl⟩ := Multiset.exists_cons_of_mem hboth.2
        have heq' : ∀ x : ℝ, supportMult M1' x = supportMult M2' x := by
          intro x
          have hx := heq x
          have h1 : bmax ::ₘ M1' = ({bmax} : Multiset UGBlock) + M1' := by simp
          have h2 : bmax ::ₘ M2' = ({bmax} : Multiset UGBlock) + M2' := by simp
          rw [h1, h2, supportMult_add, supportMult_add] at hx
          omega
        have hlt_card : M1'.card + M2'.card < n := by
          simp only [Multiset.card_cons] at hcard
          omega
        have hsub := ih (M1'.card + M2'.card) hlt_card M1' M2' rfl heq'
        rw [hsub]

theorem lem_2_2_weil_support_nested_and_injective_proved :
    (∀ blk1 blk2 : UGBlock,
      blk1.h = blk2.h →
      (∃ k : ℤ, blk1.leftEnd - blk2.leftEnd = k) →
      blk1 = blk2) ∧
    (∀ blk1 blk2 : UGBlock,
      blk1.h ≤ blk2.h →
      (∃ k : ℤ, blk1.leftEnd - blk2.leftEnd = k) →
      blk2.leftEnd ≤ blk1.leftEnd ∧ blk1.rightEnd ≤ blk2.rightEnd) ∧
    (∀ M1 M2 : Multiset UGBlock,
      (∀ x : ℝ, supportMult M1 x = supportMult M2 x) →
      M1 = M2) ∧
    (({-(1 / 2 : ℝ), (1 / 2 : ℝ)} : Multiset ℝ) =
      ({-(1 / 2 : ℝ)} : Multiset ℝ) + ({(1 / 2 : ℝ)} : Multiset ℝ)) := by
  refine ⟨ugblock_eq_of_same_h_and_translate, ugblock_nested_of_le_h, ?_, ?_⟩
  · intro M1 M2 heq
    exact supportMult_injective_aux (M1.card + M2.card) M1 M2 rfl heq
  · simp

theorem lem_2_4_satake_root_product_bound_proved :
    ∀ (q b1 b2 : ℝ), 1 < q → |b1| < (1 : ℝ) / 2 → |b2| < (1 : ℝ) / 2 →
      q ^ b1 * q ^ b2 < q := by
  intro q b1 b2 hq hb1 hb2
  have hqpos : 0 < q := by linarith
  rw [← Real.rpow_add hqpos]
  have hsum : b1 + b2 < 1 := by
    linarith [(abs_lt.mp hb1).2, (abs_lt.mp hb2).2]
  calc
    q ^ (b1 + b2) < q ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hq hsum
    _ = q := Real.rpow_one q

end SolvableBaseChange
