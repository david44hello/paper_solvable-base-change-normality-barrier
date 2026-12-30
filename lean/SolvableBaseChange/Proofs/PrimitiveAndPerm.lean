/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SolvableBaseChange.Defs.Core
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

public section

/-!
# Primitive Non-Normal Solvable Reduction, Orbit Cancellation, and Permutation Characters (§§3–4)

Unconditional pure-Mathlib proofs of:
- `lem_3_1_prime_cyclic_orbit_dichotomy_proved` (§3.1: prime-index normal subgroup orbit splitting)
- `lem_4_1_orbit_pole_cancel_empty_proved` (Lemma 4.1: orbitwise Rankin–Selberg pole cancellation)
- `thm_4_3_prim_solvable_semidirect_proved` (§4.3: primitive non-normal solvable `G = N ⋉ H`)
- `lem_4_3_lex_ind_strict_drop_proved` (§4.3: lexicographic induction drop `([P:F], [E:F])`)
- `thm_4_4_perm_char_decomp_and_cycle_euler_proved` (§4.4: `eq:perm-rep` & `eq:perm-euler`)
-/

namespace SolvableBaseChange

open scoped BigOperators

/-! ### §3.1 Prime-Cyclic Orbit Splitting Dichotomy -/

theorem lem_3_1_prime_cyclic_orbit_dichotomy_proved :
    ∀ (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X]
      (N : Subgroup G) (_hN : N.Normal) (_hp : Nat.Prime N.index)
      (_hX : Nonempty X) (_htrans : MulAction.IsPretransitive G X),
      Nat.card (MulAction.orbitRel.Quotient N X) = 1 ∨
        (Nat.card (MulAction.orbitRel.Quotient N X) = N.index ∧
          ∀ x : X, Nat.card (MulAction.orbit N x) * N.index = Nat.card X) := by
  intro G X _ _ _ _ N hN hp hX htrans
  classical
  let Q := MulAction.orbitRel.Quotient N X
  have hwell : ∀ (g : G) (x y : X),
      (MulAction.orbitRel N X) x y → (MulAction.orbitRel N X) (g • x) (g • y) := by
    intro g x y ⟨n, hn⟩
    refine ⟨⟨g * n.1 * g⁻¹, hN.conj_mem n.1 n.2 g⟩, ?_⟩
    change (g * n.1 * g⁻¹) • (g • y) = g • x
    rw [← hn]
    change (g * n.1 * g⁻¹) • (g • y) = g • (n.1 • y)
    rw [mul_smul, mul_smul, inv_smul_smul]
  let actQ : G → Q → Q := fun g =>
    Quotient.lift (fun x => Quotient.mk'' (g • x))
      (fun _ _ h => Quotient.sound (hwell g _ _ h))
  let _instActQ : MulAction G Q :=
    { smul := actQ
      one_smul := fun q => Quotient.inductionOn' q fun x => by
        change Quotient.mk'' ((1 : G) • x) = Quotient.mk'' x; rw [one_smul]
      mul_smul := fun g1 g2 q => Quotient.inductionOn' q fun x => by
        change Quotient.mk'' ((g1 * g2) • x) = Quotient.mk'' (g1 • (g2 • x)); rw [mul_smul] }
  have hQ_trans : MulAction.IsPretransitive G Q :=
    ⟨fun q1 q2 => Quotient.inductionOn₂' q1 q2 fun x1 x2 => by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x1 x2
      exact ⟨g, by change Quotient.mk'' (g • x1) = Quotient.mk'' x2; rw [hg]⟩⟩
  obtain ⟨x0⟩ := hX
  let q0 : Q := Quotient.mk'' x0
  have hN_le_stab : N ≤ MulAction.stabilizer G q0 := by
    intro n hn
    change Quotient.mk'' (n • x0) = Quotient.mk'' x0
    exact Quotient.sound ⟨⟨n, hn⟩, rfl⟩
  have hQ_eq_idx : Nat.card Q = (MulAction.stabilizer G q0).index := by
    have heq : MulAction.orbit G q0 = Set.univ := by
      ext q; simp only [Set.mem_univ, iff_true]; exact MulAction.exists_smul_eq G q0 q
    have hcard1 : Nat.card Q = Nat.card (MulAction.orbit G q0) := by
      rw [heq]; exact (Nat.card_congr (Equiv.Set.univ Q)).symm
    rw [hcard1]
    exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G q0)
  have hdvd : Nat.card Q ∣ N.index := by
    rw [hQ_eq_idx]
    exact Subgroup.index_dvd_of_le hN_le_stab
  rcases hp.eq_one_or_self_of_dvd (Nat.card Q) hdvd with h1 | hcardp
  · exact Or.inl h1
  · refine Or.inr ⟨hcardp, ?_⟩
    intro x
    have heq_orb : ∀ y : X, Nat.card (MulAction.orbit N y) = Nat.card (MulAction.orbit N x) := by
      intro y
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
      refine Nat.card_congr
        { toFun := fun z => ⟨g⁻¹ • z.1, by
            rcases z.2 with ⟨n, hn⟩
            refine ⟨⟨g⁻¹ * n.1 * g, hN.conj_mem' n.1 n.2 g⟩, ?_⟩
            change (g⁻¹ * n.1 * g) • x = g⁻¹ • z.1
            rw [← hn]
            change (g⁻¹ * n.1 * g) • x = g⁻¹ • (n.1 • y)
            rw [← hg, mul_smul, mul_smul]⟩
          invFun := fun z => ⟨g • z.1, by
            rcases z.2 with ⟨n, hn⟩
            refine ⟨⟨g * n.1 * g⁻¹, hN.conj_mem n.1 n.2 g⟩, ?_⟩
            change (g * n.1 * g⁻¹) • y = g • z.1
            rw [← hn, ← hg]
            change (g * n.1 * g⁻¹) • (g • x) = g • (n.1 • x)
            rw [mul_smul, mul_smul, inv_smul_smul]⟩
          left_inv := fun z => Subtype.ext (smul_inv_smul g z.1)
          right_inv := fun z => Subtype.ext (inv_smul_smul g z.1) }
    let f : X → Q := Quotient.mk''
    have hfib : ∀ q : Q, Nat.card {y : X // f y = q} = Nat.card (MulAction.orbit N x) := by
      intro q
      refine Quotient.inductionOn' q fun y => ?_
      rw [← heq_orb y]
      refine Nat.card_congr
        { toFun := fun z => ⟨z.1, by
            have hz : (MulAction.orbitRel N X) z.1 y := Quotient.exact' z.2
            rcases hz with ⟨n, hn⟩
            exact ⟨n, hn⟩⟩
          invFun := fun z => ⟨z.1, Quotient.sound' z.2⟩
          left_inv := fun z => Subtype.ext rfl
          right_inv := fun z => Subtype.ext rfl }
    have _fQ : Fintype Q := Fintype.ofFinite Q
    have hsum : Nat.card X = ∑ q : Q, Nat.card {y : X // f y = q} := by
      rw [Nat.card_eq_fintype_card,
        Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm, Fintype.card_sigma]
      congr 1; ext q; exact (Nat.card_eq_fintype_card).symm
    rw [hsum]
    calc Nat.card (MulAction.orbit N x) * N.index
        = Nat.card (MulAction.orbit N x) * Nat.card Q := by rw [hcardp]
      _ = Nat.card Q * Nat.card (MulAction.orbit N x) := mul_comm _ _
      _ = ∑ _q : Q, Nat.card (MulAction.orbit N x) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
      _ = ∑ q : Q, Nat.card {y : X // f y = q} := by
          congr 1; ext q; exact (hfib q).symm

/-! ### Lemma 4.1: Orbitwise Rankin–Selberg Pole Cancellation -/

theorem lem_4_1_orbit_pole_cancel_empty_proved :
    ∀ (α : Type) [DecidableEq α]
      (I_all J : Finset α) (cover : Finset (Finset α)),
      J ⊆ I_all →
      (∀ o ∈ I_all, ∃ I ∈ cover, o ∈ I) →
      (∀ I ∈ cover, (J ∩ I).card = 0) →
      J = ∅ := by
  intro α _ I_all J cover hsub hcov hzero
  rw [Finset.eq_empty_iff_forall_notMem]
  intro o hoJ
  obtain ⟨I, hIcov, hoI⟩ := hcov o (hsub hoJ)
  have hmem : o ∈ J ∩ I := Finset.mem_inter.mpr ⟨hoJ, hoI⟩
  have hpos : 0 < (J ∩ I).card := Finset.card_pos.mpr ⟨o, hmem⟩
  have hz := hzero I hIcov
  omega

/-! ### §4.3 Primitive Non-Normal Solvable Semidirect Reduction & Lexicographic Drop -/

private lemma exists_prime_index_normal_of_solvable {H : Type*} [Group H] [Fintype H]
    (hsolv : Group.IsSolvable H) (hH : Nontrivial H) :
    ∃ K : Subgroup H, K.Normal ∧ Nat.Prime K.index := by
  classical
  have hcomm_lt : commutator H < ⊤ := by
    by_contra h
    rw [lt_top_iff_ne_top, not_not] at h
    have hder : ∀ n : ℕ, derivedSeries H n = ⊤ := by
      intro n
      induction n with
      | zero => exact derivedSeries_zero H
      | succ n ih => rw [derivedSeries_succ, ih]; exact h
    obtain ⟨n, hn⟩ := hsolv.solvable
    rw [hder n] at hn
    obtain ⟨x, y, hxy⟩ := hH
    have hx : x = 1 := Subgroup.mem_bot.mp (hn ▸ Subgroup.mem_top x)
    have hy : y = 1 := Subgroup.mem_bot.mp (hn ▸ Subgroup.mem_top y)
    exact hxy (hx.trans hy.symm)
  let A := H ⧸ commutator H
  have hA_comm : ∀ a b : A, a * b = b * a := fun a b =>
    QuotientGroup.induction_on a fun x => QuotientGroup.induction_on b fun y => by
      change QuotientGroup.mk (x * y) = QuotientGroup.mk (y * x)
      rw [QuotientGroup.eq]
      have hcomm : (x * y)⁻¹ * (y * x) ∈ commutator H := by
        have h1 := Subgroup.commutator_mem_commutator (Subgroup.mem_top y⁻¹) (Subgroup.mem_top x⁻¹)
        have heq : (x * y)⁻¹ * (y * x) = y⁻¹ * x⁻¹ * (y⁻¹)⁻¹ * (x⁻¹)⁻¹ := by group
        rw [heq]
        exact h1
      exact hcomm
  have hA_nontriv : Nontrivial A := by
    have hex : ∃ x : H, x ∉ commutator H := by
      by_contra h; push Not at h
      exact ne_of_lt hcomm_lt (eq_top_iff.mpr fun x _ => h x)
    rcases hex with ⟨x, hx⟩
    exact ⟨⟨QuotientGroup.mk x, 1, fun heq => hx ((QuotientGroup.eq_one_iff x).mp heq)⟩⟩
  have hbot_lt : (⊥ : Subgroup A) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    obtain ⟨x, y, hxy⟩ := hA_nontriv
    have hx : x = 1 := Subgroup.mem_bot.mp (h.symm ▸ Subgroup.mem_top x)
    have hy : y = 1 := Subgroup.mem_bot.mp (h.symm ▸ Subgroup.mem_top y)
    exact hxy (hx.trans hy.symm)
  have _fSubA : Fintype (Subgroup A) := Fintype.ofFinite (Subgroup A)
  let properA : Finset (Subgroup A) := Finset.univ.filter (fun S : Subgroup A => S < ⊤)
  have hproper_ne : properA.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbot_lt⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image properA (fun S : Subgroup A => Nat.card S) hproper_ne
  have hM_lt : M < ⊤ := (Finset.mem_filter.mp hM_mem).2
  have hM_norm : M.Normal := ⟨fun m hm a => by rw [hA_comm a m, mul_inv_cancel_right]; exact hm⟩
  have hM_coatom : IsCoatom M := by
    refine ⟨ne_of_lt hM_lt, fun K hMK => ?_⟩
    by_contra hK_ne
    have hK_lt : K < ⊤ := lt_top_iff_ne_top.mpr hK_ne
    have hK_card_le : Nat.card K ≤ Nat.card M :=
      hM_max K (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK_lt⟩)
    have hK_card_gt : Nat.card M < Nat.card K := Set.ncard_lt_ncard hMK (Set.toFinite _)
    omega
  have hQ_nontriv : Nontrivial (A ⧸ M) := by
    have hex : ∃ a : A, a ∉ M := by
      by_contra h; push Not at h
      exact ne_of_lt hM_lt (eq_top_iff.mpr fun a _ => h a)
    rcases hex with ⟨a, ha⟩
    exact ⟨⟨QuotientGroup.mk a, 1, fun heq => ha ((QuotientGroup.eq_one_iff a).mp heq)⟩⟩
  have hM_idx_gt1 : 1 < M.index := by
    rw [Subgroup.index]
    exact Finite.one_lt_card
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hM_idx_gt1)
  have _hp_fact : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hp_dvd_card : p ∣ Fintype.card (A ⧸ M) := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨q, hq_ord⟩ := exists_prime_orderOf_dvd_card p hp_dvd_card
  let P : Subgroup (A ⧸ M) := Subgroup.zpowers q
  have hP_card : Nat.card P = p := by rw [Nat.card_zpowers, hq_ord]
  let πM := QuotientGroup.mk' M
  let P' : Subgroup A := P.comap πM
  have hM_le_P' : M ≤ P' := by
    intro a ha
    show πM a ∈ P
    have : πM a = 1 := (QuotientGroup.eq_one_iff a).mpr ha
    rw [this]; exact P.one_mem
  have hP'_gt_M : M < P' := by
    refine lt_of_le_of_ne hM_le_P' ?_
    intro heq
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective M q
    have haP' : a ∈ P' := by show πM a ∈ P; rw [ha]; exact Subgroup.mem_zpowers q
    have haM : a ∈ M := heq ▸ haP'
    have hq1 : q = 1 := by rw [← ha]; exact (QuotientGroup.eq_one_iff a).mpr haM
    rw [hq1, orderOf_one] at hq_ord
    exact hp_prime.ne_one hq_ord.symm
  have hP'_top : P' = ⊤ := hM_coatom.2 P' hP'_gt_M
  have hP_top : P = ⊤ := by
    ext z
    simp only [Subgroup.mem_top, iff_true]
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective M z
    have ha : a ∈ P' := hP'_top.symm ▸ Subgroup.mem_top a
    exact ha
  have hM_idx_eq_p : M.index = p := by
    rw [Subgroup.index, ← hP_card, hP_top]
    exact (Nat.card_congr (Subgroup.topEquiv (G := A ⧸ M)).toEquiv).symm
  let πC := QuotientGroup.mk' (commutator H)
  let K : Subgroup H := M.comap πC
  have hK_norm : K.Normal := Subgroup.Normal.comap hM_norm πC
  have hK_idx : K.index = p := by
    rw [← hM_idx_eq_p]
    exact Subgroup.index_comap_of_surjective M (QuotientGroup.mk'_surjective (commutator H))
  exact ⟨K, hK_norm, hK_idx ▸ hp_prime⟩

theorem thm_4_3_prim_solvable_semidirect_proved :
    ∀ (G : Type) [Group G] [Fintype G] (_hsolv : Group.IsSolvable G)
      (H N : Subgroup G)
      (_hH_max : IsCoatom H)
      (_hH_corefree : ∀ K : Subgroup G, K.Normal → K ≤ H → K = ⊥)
      (_hN_norm : N.Normal) (_hN_nontriv : N ≠ ⊥)
      (_hN_min : ∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N),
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
          Nat.card N * Nat.card J < Nat.card G) := by
  intro G _ _ hsolv H N hH_max hH_corefree hN_norm hN_nontriv hN_min
  classical
  have hN_comm_norm : ⁅N, N⁆.Normal := Subgroup.commutator_normal N N
  have hN_comm_le : ⁅N, N⁆ ≤ N := Subgroup.commutator_le.mpr (fun _ hx _ hy =>
    N.mul_mem (N.mul_mem (N.mul_mem hx hy) (N.inv_mem hx)) (N.inv_mem hy))
  have hN_comm_ne : ⁅N, N⁆ ≠ N := by
    intro heq
    have hN_solv : Group.IsSolvable N :=
      Group.isSolvable_of_isSolvable_injective N.subtype_injective
    have hcomm_top : commutator N = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : (x : G) ∈ ⁅N, N⁆ := heq.symm ▸ x.2
      have hmap : (commutator N).map N.subtype = ⁅N, N⁆ := by
        change (⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆).map N.subtype = ⁅N, N⁆
        rw [Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype]
      rw [← hmap] at hx
      rcases hx with ⟨y, hy, hyx⟩
      exact Subtype.ext hyx ▸ hy
    have hder : ∀ n : ℕ, derivedSeries N n = ⊤ := by
      intro n
      induction n with
      | zero => exact derivedSeries_zero N
      | succ n ih => rw [derivedSeries_succ, ih]; exact hcomm_top
    obtain ⟨n, hn⟩ := hN_solv.solvable
    rw [hder n] at hn
    apply hN_nontriv
    rw [eq_bot_iff]
    intro x hx
    have h1 : (⟨x, hx⟩ : N) = 1 := Subgroup.mem_bot.mp (hn ▸ Subgroup.mem_top _)
    exact congrArg Subtype.val h1
  have hN_comm_bot : ⁅N, N⁆ = ⊥ :=
    (hN_min ⁅N, N⁆ hN_comm_norm hN_comm_le).resolve_right hN_comm_ne
  have hN_ab : ∀ x y : N, x * y = y * x := by
    intro x y
    have hmem : x.1 * y.1 * x.1⁻¹ * y.1⁻¹ ∈ ⁅N, N⁆ :=
      Subgroup.commutator_mem_commutator x.2 y.2
    rw [hN_comm_bot, Subgroup.mem_bot] at hmem
    apply Subtype.ext
    change x.1 * y.1 = y.1 * x.1
    calc x.1 * y.1 = (x.1 * y.1 * x.1⁻¹ * y.1⁻¹) * (y.1 * x.1) := by group
      _ = 1 * (y.1 * x.1) := by rw [hmem]
      _ = y.1 * x.1 := one_mul _
  have hN_card_gt1 : 1 < Nat.card N := by
    have hne : ∃ x ∈ N, x ≠ (1 : G) := by
      by_contra h
      push Not at h
      exact hN_nontriv (eq_bot_iff.mpr fun x hx => h x hx)
    rcases hne with ⟨x, hx, hx1⟩
    have : Nontrivial N := ⟨⟨⟨x, hx⟩, 1, fun h => hx1 (congrArg Subtype.val h)⟩⟩
    exact Finite.one_lt_card
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hN_card_gt1)
  have _hp_fact : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hp_dvd_fin : p ∣ Fintype.card N := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨x0, hx0_ord⟩ := exists_prime_orderOf_dvd_card p hp_dvd_fin
  let Np : Subgroup G :=
    { carrier := {x : G | x ∈ N ∧ x ^ p = 1}
      one_mem' := ⟨N.one_mem, one_pow p⟩
      mul_mem' := fun {a b} ha hb => by
        refine ⟨N.mul_mem ha.1 hb.1, ?_⟩
        have hcomm : Commute a b := congrArg Subtype.val (hN_ab ⟨a, ha.1⟩ ⟨b, hb.1⟩)
        rw [hcomm.mul_pow, ha.2, hb.2, mul_one]
      inv_mem' := fun {a} ha => ⟨N.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hNp_norm : Np.Normal :=
    { conj_mem := fun a ha g =>
        ⟨hN_norm.conj_mem a ha.1 g, by rw [conj_pow, ha.2, mul_one, mul_inv_cancel]⟩ }
  have hNp_le : Np ≤ N := fun _ hx => hx.1
  have hNp_ne_bot : Np ≠ ⊥ := by
    intro hbot
    have hx0_mem : x0.1 ∈ Np := ⟨x0.2, by
      have : x0 ^ p = 1 := by rw [← hx0_ord]; exact pow_orderOf_eq_one x0
      exact congrArg Subtype.val this⟩
    rw [hbot, Subgroup.mem_bot] at hx0_mem
    have : x0 = 1 := Subtype.ext hx0_mem
    rw [this, orderOf_one] at hx0_ord
    exact hp_prime.ne_one hx0_ord.symm
  have hNp_eq : Np = N := (hN_min Np hNp_norm hNp_le).resolve_left hNp_ne_bot
  have hN_exp : ∀ x : N, x ^ p = 1 := fun x => by
    have hx : x.1 ∈ Np := hNp_eq.symm ▸ x.2
    exact Subtype.ext hx.2
  have hN_not_le_H : ¬ N ≤ H := fun h => hN_nontriv (hH_corefree N hN_norm h)
  have hNH_top : N ⊔ H = ⊤ :=
    hH_max.2 (N ⊔ H) (lt_of_le_of_ne le_sup_right fun heq => hN_not_le_H (heq ▸ le_sup_left))
  have hNH_norm : (N ⊓ H).Normal := by
    refine ⟨fun x hx g => ?_⟩
    have hg : g ∈ N ⊔ H := hNH_top.symm ▸ Subgroup.mem_top g
    obtain ⟨n, hn, h, hh, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg
    have hconj_h : h * x * h⁻¹ ∈ N ⊓ H :=
      ⟨hN_norm.conj_mem x hx.1 h, H.mul_mem (H.mul_mem hh hx.2) (H.inv_mem hh)⟩
    have hcomm_n : n * (h * x * h⁻¹) = (h * x * h⁻¹) * n :=
      congrArg Subtype.val (hN_ab ⟨n, hn⟩ ⟨h * x * h⁻¹, hconj_h.1⟩)
    have heq : (n * h) * x * (n * h)⁻¹ = h * x * h⁻¹ := by
      calc (n * h) * x * (n * h)⁻¹ = n * (h * x * h⁻¹) * n⁻¹ := by group
        _ = (h * x * h⁻¹) * n * n⁻¹ := by rw [hcomm_n]
        _ = h * x * h⁻¹ := by group
    rw [heq]
    exact hconj_h
  have hNH_bot : N ⊓ H = ⊥ := hH_corefree (N ⊓ H) hNH_norm inf_le_right
  have hfactor : ∀ g : G, ∃! p : N × H, p.1.1 * p.2.1 = g := by
    intro g
    have hg : g ∈ N ⊔ H := hNH_top.symm ▸ Subgroup.mem_top g
    obtain ⟨n, hn, h, hh, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg
    refine ⟨(⟨n, hn⟩, ⟨h, hh⟩), rfl, ?_⟩
    rintro ⟨⟨n', hn'⟩, ⟨h', hh'⟩⟩ heq
    have hinv : n'⁻¹ * n ∈ N ⊓ H := by
      refine ⟨N.mul_mem (N.inv_mem hn') hn, ?_⟩
      have : n'⁻¹ * n = h' * h⁻¹ := by
        calc n'⁻¹ * n = n'⁻¹ * (n * h) * h⁻¹ := by group
          _ = n'⁻¹ * (n' * h') * h⁻¹ := by rw [heq]
          _ = h' * h⁻¹ := by group
      rw [this]
      exact H.mul_mem hh' (H.inv_mem hh)
    rw [hNH_bot, Subgroup.mem_bot] at hinv
    have hn_eq : n' = n := by
      calc n' = n' * (n'⁻¹ * n) := by rw [hinv, mul_one]
        _ = n := by group
    have hh_eq : h' = h := by
      dsimp only at heq
      rw [hn_eq] at heq
      exact mul_left_cancel heq
    exact Prod.ext (Subtype.ext hn_eq) (Subtype.ext hh_eq)
  have hcard_prod : Nat.card G = Nat.card N * Nat.card H := by
    rw [← Nat.card_prod]
    refine Nat.card_congr
      { toFun := fun g => (hfactor g).choose
        invFun := fun p => p.1.1 * p.2.1
        left_inv := fun g => (hfactor g).choose_spec.1
        right_inv := fun p => ((hfactor (p.1.1 * p.2.1)).choose_spec.2 p rfl).symm }
  have hreg : ∀ x y : G ⧸ H, ∃! n : N, (n : G) • x = y := by
    intro x y
    refine QuotientGroup.induction_on x fun g1 => QuotientGroup.induction_on y fun g2 => ?_
    obtain ⟨⟨n1, h1⟩, h1eq, _⟩ := hfactor g1
    obtain ⟨⟨n2, h2⟩, h2eq, _⟩ := hfactor g2
    refine ⟨n2 * n1⁻¹, ?_, ?_⟩
    · show QuotientGroup.mk ((n2.1 * n1.1⁻¹) * g1) = QuotientGroup.mk g2
      rw [QuotientGroup.eq, ← h1eq, ← h2eq]
      have : (n2.1 * n1.1⁻¹ * (n1.1 * h1.1))⁻¹ * (n2.1 * h2.1) = h1.1⁻¹ * h2.1 := by group
      rw [this]
      exact H.mul_mem (H.inv_mem h1.2) h2.2
    · intro n hn
      have hn' : (n.1 * g1)⁻¹ * g2 ∈ H := QuotientGroup.eq.mp hn
      rw [← h1eq, ← h2eq] at hn'
      have hmem : n2.1⁻¹ * n.1 * n1.1 ∈ N ⊓ H := by
        refine ⟨N.mul_mem (N.mul_mem (N.inv_mem n2.2) n.2) n1.2, ?_⟩
        have hmid : n1.1⁻¹ * n.1⁻¹ * n2.1 ∈ H := by
          have := H.mul_mem (H.mul_mem h1.2 hn') (H.inv_mem h2.2)
          have hrew : h1.1 * ((n.1 * (n1.1 * h1.1))⁻¹ * (n2.1 * h2.1)) * h2.1⁻¹ =
              n1.1⁻¹ * n.1⁻¹ * n2.1 := by group
          rw [← hrew]
          exact this
        have hinv_mid : (n1.1⁻¹ * n.1⁻¹ * n2.1)⁻¹ = n2.1⁻¹ * n.1 * n1.1 := by group
        rw [← hinv_mid]
        exact H.inv_mem hmid
      rw [hNH_bot, Subgroup.mem_bot] at hmem
      apply Subtype.ext
      change n.1 = n2.1 * n1.1⁻¹
      calc n.1 = n2.1 * (n2.1⁻¹ * n.1 * n1.1) * n1.1⁻¹ := by group
        _ = n2.1 * 1 * n1.1⁻¹ := by rw [hmem]
        _ = n2.1 * n1.1⁻¹ := by group
  refine ⟨⟨hN_ab, p, hp_prime, hN_exp⟩, ⟨hNH_bot, hNH_top, hcard_prod, hreg⟩, ?_⟩
  intro hH_ne
  have hH_nontriv : Nontrivial H := by
    have hne : ∃ h ∈ H, h ≠ (1 : G) := by
      by_contra h
      push Not at h
      exact hH_ne (eq_bot_iff.mpr fun x hx => h x hx)
    rcases hne with ⟨h, hh, hh1⟩
    exact ⟨⟨⟨h, hh⟩, 1, fun heq => hh1 (congrArg Subtype.val heq)⟩⟩
  have hH_solv : Group.IsSolvable H :=
    Group.isSolvable_of_isSolvable_injective H.subtype_injective
  obtain ⟨J0, hJ0_norm, hJ0_prime⟩ := exists_prime_index_normal_of_solvable hH_solv hH_nontriv
  let J : Subgroup G := J0.map H.subtype
  have hJ_le_H : J ≤ H := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hJ_card_eq : Nat.card J = Nat.card J0 := by
    refine Nat.card_congr
      { toFun := fun x => ⟨⟨x.1, hJ_le_H x.2⟩, by
          rcases x.2 with ⟨y, hy, hyx⟩
          have hyx' : y = ⟨x.1, hJ_le_H x.2⟩ := Subtype.ext hyx
          exact hyx' ▸ hy⟩
        invFun := fun y => ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  have hH_div_J : Nat.card H / Nat.card J = J0.index := by
    rw [hJ_card_eq]
    have hlag := Subgroup.card_mul_index J0
    have hpos : 0 < Nat.card J0 := Nat.card_pos
    rw [← hlag, Nat.mul_div_cancel_left _ hpos]
  have hJ_norm_H : ∀ h ∈ H, ∀ j ∈ J, h * j * h⁻¹ ∈ J := by
    intro h hh j hj
    rcases hj with ⟨j0, hj0, rfl⟩
    refine ⟨⟨h, hh⟩ * j0 * ⟨h, hh⟩⁻¹, hJ0_norm.conj_mem j0 hj0 ⟨h, hh⟩, rfl⟩
  have hNJ_norm : (N ⊔ J).Normal := by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨⟨n, h⟩, hnh, _⟩ := hfactor g
    rw [← hnh]
    have hconj_h : ∀ y ∈ N ⊔ J, h.1 * y * h.1⁻¹ ∈ N ⊔ J := by
      intro y hy
      obtain ⟨ny, hny, jy, hjy, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hy
      have : h.1 * (ny * jy) * h.1⁻¹ = (h.1 * ny * h.1⁻¹) * (h.1 * jy * h.1⁻¹) := by group
      rw [this]
      exact Subgroup.mul_mem _
        (Subgroup.mem_sup_left (hN_norm.conj_mem ny hny h.1))
        (Subgroup.mem_sup_right (hJ_norm_H h.1 h.2 jy hjy))
    have hconj_n : ∀ y ∈ N ⊔ J, n.1 * y * n.1⁻¹ ∈ N ⊔ J := by
      intro y hy
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mem_sup_left n.2) hy)
        (Subgroup.mem_sup_left (N.inv_mem n.2))
    have : (n.1 * h.1) * x * (n.1 * h.1)⁻¹ = n.1 * (h.1 * x * h.1⁻¹) * n.1⁻¹ := by group
    rw [this]
    exact hconj_n _ (hconj_h x hx)
  have hNJ_card : Nat.card ↥(N ⊔ J) = Nat.card N * Nat.card J := by
    rw [← Nat.card_prod]
    refine Nat.card_congr
      { toFun := fun x =>
          let p := (hfactor x.1).choose
          (p.1, ⟨p.2.1, by
            obtain ⟨ny, hny, jy, hjy, hxy⟩ := Subgroup.mem_sup_of_normal_left.mp x.2
            have hp_eq := (hfactor x.1).choose_spec.2 (⟨ny, hny⟩, ⟨jy, hJ_le_H hjy⟩) hxy
            have hp2 : p.2 = ⟨jy, hJ_le_H hjy⟩ := congrArg Prod.snd hp_eq.symm
            rw [hp2]; exact hjy⟩)
        invFun := fun p => ⟨p.1.1 * p.2.1,
          Subgroup.mul_mem _ (Subgroup.mem_sup_left p.1.2) (Subgroup.mem_sup_right p.2.2)⟩
        left_inv := fun x => Subtype.ext (hfactor x.1).choose_spec.1
        right_inv := fun p => by
          have hp_eq := (hfactor (p.1.1 * p.2.1)).choose_spec.2 (p.1, ⟨p.2.1, hJ_le_H p.2.2⟩) rfl
          have h1 : (hfactor (p.1.1 * p.2.1)).choose.1 = p.1 := congrArg Prod.fst hp_eq.symm
          have h2 : (hfactor (p.1.1 * p.2.1)).choose.2.1 = p.2.1 :=
            congrArg (fun q : N × H => q.2.1) hp_eq.symm
          exact Prod.ext h1 (Subtype.ext h2) }
  have hNJ_idx : (N ⊔ J).index = Nat.card H / Nat.card J := by
    rw [hH_div_J]
    have hlag1 := Subgroup.card_mul_index (N ⊔ J)
    have hlag2 := Subgroup.card_mul_index J0
    rw [hNJ_card, hcard_prod, hJ_card_eq] at hlag1
    have hN_pos : 0 < Nat.card N := Nat.card_pos
    have hJ0_pos : 0 < Nat.card J0 := Nat.card_pos
    have : Nat.card N * (Nat.card J0 * (N ⊔ J).index) = Nat.card N * (Nat.card J0 * J0.index) := by
      rw [← mul_assoc, hlag1, hlag2]
    exact mul_left_cancel₀ (Nat.ne_of_gt hJ0_pos) (mul_left_cancel₀ (Nat.ne_of_gt hN_pos) this)
  have hH_lt_G : Nat.card H < Nat.card G := by
    rw [hcard_prod]
    have hH_pos : 0 < Nat.card H := Nat.card_pos
    nlinarith
  have hNJ_lt_G : Nat.card N * Nat.card J < Nat.card G := by
    rw [hcard_prod]
    have hJ_lt_H : Nat.card J < Nat.card H := by
      rw [hJ_card_eq]
      have hlag := Subgroup.card_mul_index J0
      have hJ0_pos : 0 < Nat.card J0 := Nat.card_pos
      have hidx_gt1 : 1 < J0.index := hJ0_prime.one_lt
      nlinarith
    have hN_pos : 0 < Nat.card N := Nat.card_pos
    exact Nat.mul_lt_mul_of_pos_left hJ_lt_H hN_pos
  exact ⟨J, hJ_le_H, hJ_norm_H, hH_div_J.symm ▸ hJ0_prime, hNJ_norm, hNJ_idx, hH_lt_G, hNJ_lt_G⟩

theorem lem_4_3_lex_ind_strict_drop_proved :
    (∀ pDeg eDeg dDeg p1Deg p2Deg : ℕ,
      1 < dDeg → dDeg < eDeg → p1Deg ≤ pDeg → p2Deg * dDeg ≤ pDeg →
      Prod.Lex (· < ·) (· < ·) (p1Deg, dDeg) (pDeg, eDeg) ∧
      Prod.Lex (· < ·) (· < ·) (p2Deg, eDeg / dDeg) (pDeg, eDeg)) ∧
    (∀ nCard hCard jCard : ℕ,
      1 < nCard → 1 < hCard → 0 < jCard → jCard < hCard →
      hCard < nCard * hCard ∧ nCard * jCard < nCard * hCard) := by
  constructor
  · intro pDeg eDeg dDeg p1Deg p2Deg hd1 hde hp1 hp2
    constructor
    · rcases eq_or_lt_of_le hp1 with rfl | hlt
      · exact Prod.Lex.right _ hde
      · exact Prod.Lex.left _ _ hlt
    · by_cases hp0 : pDeg = 0
      · subst hp0
        have hp2_0 : p2Deg = 0 := by nlinarith
        subst hp2_0
        exact Prod.Lex.right _ (Nat.div_lt_self (by omega) hd1)
      · have hp2_lt : p2Deg < pDeg := by
          cases p2Deg with
          | zero => omega
          | succ k => nlinarith
        exact Prod.Lex.left _ _ hp2_lt
  · intro nCard hCard jCard hn hh hj hjh
    exact ⟨by nlinarith, Nat.mul_lt_mul_of_pos_left hjh (by omega)⟩

/-! ### §4.4 Exact Semidirect Permutation Character Decomposition & Frobenius Cycle Euler Polynomial -/

private lemma finite_monoidHom_complex {N : Type*} [Group N] [Fintype N] :
    Finite (N →* ℂ) := by
  have _hnz : NeZero (Fintype.card N) := ⟨Fintype.card_ne_zero⟩
  let toRoots : (N →* ℂ) → (N → rootsOfUnity (Fintype.card N) ℂ) := fun f n =>
    ⟨Units.mk0 (f n) (by
      intro h0
      have h1 : f n * f n⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1),
      by
        rw [mem_rootsOfUnity]
        apply Units.ext
        change (f n) ^ Fintype.card N = 1
        rw [← map_pow, pow_card_eq_one, map_one]⟩
  have hinj : Function.Injective toRoots := by
    intro f g hfg
    ext n
    have := congrFun hfg n
    exact congrArg (fun u : rootsOfUnity (Fintype.card N) ℂ => ((u : ℂˣ) : ℂ)) this
  exact Finite.of_injective toRoots hinj

private lemma exists_char_extension {N : Type*} [CommGroup N] [Fintype N] :
    ∀ n : ℕ, ∀ (K : Subgroup N), Fintype.card N - Nat.card K ≤ n →
      ∀ χ : K →* ℂ, ∃ ψ : N →* ℂ, ∀ k : K, ψ k.1 = χ k := by
  classical
  intro n
  induction n with
  | zero =>
    intro K hle χ
    have hK_top : K = ⊤ := by
      have h1 : Nat.card K ≤ Fintype.card N := by
        rw [← Nat.card_eq_fintype_card]
        exact Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card K)
      have hcard : Nat.card K = Fintype.card N := by omega
      exact Subgroup.eq_top_of_card_eq K (hcard.trans (Nat.card_eq_fintype_card).symm)
    refine ⟨{ toFun := fun x => χ ⟨x, hK_top.symm ▸ Subgroup.mem_top x⟩
              map_one' := map_one χ
              map_mul' := fun x y => map_mul χ ⟨x, hK_top.symm ▸ Subgroup.mem_top x⟩
                ⟨y, hK_top.symm ▸ Subgroup.mem_top y⟩ }, fun _ => rfl⟩
  | succ m ih =>
    intro K hle χ
    by_cases hK_top : K = ⊤
    · refine ⟨{ toFun := fun x => χ ⟨x, hK_top.symm ▸ Subgroup.mem_top x⟩
                map_one' := map_one χ
                map_mul' := fun x y => map_mul χ ⟨x, hK_top.symm ▸ Subgroup.mem_top x⟩
                  ⟨y, hK_top.symm ▸ Subgroup.mem_top y⟩ }, fun _ => rfl⟩
    · have hex : ∃ g : N, g ∉ K := by
        by_contra h; push Not at h
        exact hK_top (eq_top_iff.mpr fun x _ => h x)
      rcases hex with ⟨g, hg⟩
      let q : N ⧸ K := QuotientGroup.mk g
      let d : ℕ := orderOf q
      have hd_pos : 0 < d := orderOf_pos q
      have hgd_mem : g ^ d ∈ K := by
        have hq : q ^ d = 1 := pow_orderOf_eq_one q
        exact (QuotientGroup.eq_one_iff (g ^ d)).mp (by simpa [q] using hq)
      have hgd_ne0 : χ ⟨g ^ d, hgd_mem⟩ ≠ 0 := by
        intro h0
        have h1 : χ ⟨g ^ d, hgd_mem⟩ * χ ⟨g ^ d, hgd_mem⟩⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel, map_one]
        rw [h0, zero_mul] at h1
        exact zero_ne_one h1
      let w : ℂ := Complex.exp (Complex.log (χ ⟨g ^ d, hgd_mem⟩) / (d : ℂ))
      have hw_pow : w ^ d = χ ⟨g ^ d, hgd_mem⟩ := by
        rw [← Complex.exp_nat_mul]
        have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
        rw [mul_div_cancel₀ _ hd0, Complex.exp_log hgd_ne0]
      have hw_ne0 : w ≠ 0 := Complex.exp_ne_zero _
      let K' : Subgroup N := K ⊔ Subgroup.zpowers g
      have hK'_decomp : ∀ x ∈ K', ∃ (k : K) (r : ℤ), x = k.1 * g ^ r := by
        intro x hx
        obtain ⟨k, hk, y, hy, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
        rcases hy with ⟨r, rfl⟩
        exact ⟨⟨k, hk⟩, r, rfl⟩
      have hwell : ∀ (k1 k2 : K) (r1 r2 : ℤ),
          k1.1 * g ^ r1 = k2.1 * g ^ r2 → χ k1 * w ^ r1 = χ k2 * w ^ r2 := by
        intro k1 k2 r1 r2 heq
        have hgr : g ^ (r1 - r2) ∈ K := by
          have : g ^ (r1 - r2) = k1.1⁻¹ * k2.1 := by
            rw [zpow_sub]
            calc g ^ r1 * (g ^ r2)⁻¹ = k1.1⁻¹ * (k1.1 * g ^ r1) * (g ^ r2)⁻¹ := by
                  rw [inv_mul_cancel_left]
              _ = k1.1⁻¹ * (k2.1 * g ^ r2) * (g ^ r2)⁻¹ := by rw [heq]
              _ = k1.1⁻¹ * k2.1 := by rw [mul_assoc, mul_inv_cancel_right]
          rw [this]; exact K.mul_mem (K.inv_mem k1.2) k2.2
        have hqr : q ^ (r1 - r2) = 1 := by
          change (QuotientGroup.mk g : N ⧸ K) ^ (r1 - r2) = 1
          rw [← QuotientGroup.mk_zpow, QuotientGroup.eq_one_iff]
          exact hgr
        have hd_dvd : (d : ℤ) ∣ (r1 - r2) := orderOf_dvd_iff_zpow_eq_one.mpr hqr
        rcases hd_dvd with ⟨t, ht⟩
        have hk_rel : k2 = k1 * (⟨g ^ d, hgd_mem⟩ : K) ^ t := by
          apply Subtype.ext
          change k2.1 = k1.1 * (g ^ d) ^ t
          rw [← zpow_natCast, ← zpow_mul, ← ht, zpow_sub]
          calc k2.1 = (k2.1 * g ^ r2) * (g ^ r2)⁻¹ := (mul_inv_cancel_right _ _).symm
            _ = (k1.1 * g ^ r1) * (g ^ r2)⁻¹ := by rw [← heq]
            _ = k1.1 * (g ^ r1 * (g ^ r2)⁻¹) := mul_assoc _ _ _
        have hwt : w ^ (r1 - r2) = χ ⟨g ^ d, hgd_mem⟩ ^ t := by
          rw [ht, zpow_mul, zpow_natCast, hw_pow]
        rw [hk_rel, map_mul, map_zpow, ← hwt, mul_assoc, ← zpow_add₀ hw_ne0, sub_add_cancel]
      let χ' : K' →* ℂ :=
        { toFun := fun x =>
            let kr := hK'_decomp x.1 x.2
            χ kr.choose * w ^ kr.choose_spec.choose
          map_one' := by
            have h0 := hwell (hK'_decomp 1 K'.one_mem).choose 1
              (hK'_decomp 1 K'.one_mem).choose_spec.choose 0
              (by simpa using (hK'_decomp 1 K'.one_mem).choose_spec.choose_spec.symm)
            simpa using h0
          map_mul' := fun x y => by
            let kx := (hK'_decomp x.1 x.2).choose
            let rx := (hK'_decomp x.1 x.2).choose_spec.choose
            have hxeq : x.1 = kx.1 * g ^ rx := (hK'_decomp x.1 x.2).choose_spec.choose_spec
            let ky := (hK'_decomp y.1 y.2).choose
            let ry := (hK'_decomp y.1 y.2).choose_spec.choose
            have hyeq : y.1 = ky.1 * g ^ ry := (hK'_decomp y.1 y.2).choose_spec.choose_spec
            let kxy := (hK'_decomp (x.1 * y.1) (K'.mul_mem x.2 y.2)).choose
            let rxy := (hK'_decomp (x.1 * y.1) (K'.mul_mem x.2 y.2)).choose_spec.choose
            have hxyeq : x.1 * y.1 = kxy.1 * g ^ rxy :=
              (hK'_decomp (x.1 * y.1) (K'.mul_mem x.2 y.2)).choose_spec.choose_spec
            have heq : kxy.1 * g ^ rxy = (kx * ky).1 * g ^ (rx + ry) := by
              rw [← hxyeq, hxeq, hyeq, zpow_add]
              change kx.1 * g ^ rx * (ky.1 * g ^ ry) = kx.1 * ky.1 * (g ^ rx * g ^ ry)
              ac_rfl
            have hw := hwell kxy (kx * ky) rxy (rx + ry) heq
            show χ kxy * w ^ rxy = (χ kx * w ^ rx) * (χ ky * w ^ ry)
            rw [hw, map_mul, zpow_add₀ hw_ne0]
            ring }
      have hχ'_ext : ∀ k : K, χ' ⟨k.1, Subgroup.mem_sup_left k.2⟩ = χ k := by
        intro k
        let kk := (hK'_decomp k.1 (Subgroup.mem_sup_left k.2)).choose
        let rk := (hK'_decomp k.1 (Subgroup.mem_sup_left k.2)).choose_spec.choose
        have hkeq : k.1 = kk.1 * g ^ rk :=
          (hK'_decomp k.1 (Subgroup.mem_sup_left k.2)).choose_spec.choose_spec
        have hw := hwell kk k rk 0 (by simpa using hkeq.symm)
        simpa [χ', kk, rk] using hw
      have hK_lt_K' : Nat.card K < Nat.card K' := by
        have hle' : K ≤ K' := le_sup_left
        have hne' : K ≠ K' := fun h => hg (h ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers g))
        have hlt' : K < K' := lt_of_le_of_ne hle' hne'
        exact Set.ncard_lt_ncard hlt' (Set.toFinite _)
      have hle_next : Fintype.card N - Nat.card K' ≤ m := by omega
      obtain ⟨ψ, hψ⟩ := ih K' hle_next χ'
      exact ⟨ψ, fun k => (hψ ⟨k.1, Subgroup.mem_sup_left k.2⟩).trans (hχ'_ext k)⟩

private lemma abelian_char_orthogonality {Q : Type*} [CommGroup Q] [Fintype Q] [DecidableEq Q]
    [Fintype (Q →* ℂ)] (q : Q) :
    ∑ lam : Q →* ℂ, lam q = if q = 1 then (Fintype.card Q : ℂ) else 0 := by
  classical
  have hvanish : ∀ x : Q, x ≠ 1 → ∑ lam : Q →* ℂ, lam x = 0 := by
    intro x hx
    let K := Subgroup.zpowers x
    let d := orderOf x
    have hd_pos : 0 < d := orderOf_pos x
    have hd_ne1 : d ≠ 1 := fun h => hx (orderOf_eq_one_iff.mp h)
    have hd_gt1 : 1 < d := by omega
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
    have hζ_pow : ζ ^ d = 1 := by
      rw [← Complex.exp_nat_mul]
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_div_cancel₀ _ hd0, Complex.exp_two_pi_mul_I]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiv : (1 : ℂ) / (d : ℂ) = (n : ℂ) := by
        have hmul : (2 * (Real.pi : ℂ) * Complex.I) * ((1 : ℂ) / (d : ℂ)) =
            (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by
          calc _ = 2 * (Real.pi : ℂ) * Complex.I / (d : ℂ) := by ring
            _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
            _ = _ := by ring
        exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI) hmul
      have h1_eq : (1 : ℂ) = (n : ℂ) * (d : ℂ) := by
        have := congrArg (· * (d : ℂ)) hdiv
        rwa [div_mul_cancel₀ _ hd0] at this
      have h1_int : (1 : ℤ) = n * (d : ℤ) := by exact_mod_cast h1_eq
      have hdvd : (d : ℤ) ∣ 1 := ⟨n, by linarith⟩
      have hd1 : d ≤ 1 := by
        have := Int.le_of_dvd (by norm_num) hdvd
        omega
      omega
    have hζ_ne0 : ζ ≠ 0 := Complex.exp_ne_zero _
    have hwell_x : ∀ r1 r2 : ℤ, x ^ r1 = x ^ r2 → ζ ^ r1 = ζ ^ r2 := by
      intro r1 r2 heq
      have hr : x ^ (r1 - r2) = 1 := by rw [zpow_sub, heq, mul_inv_cancel]
      rcases orderOf_dvd_iff_zpow_eq_one.mpr hr with ⟨t, ht⟩
      have hsub : ζ ^ (r1 - r2) = 1 := by
        rw [ht, zpow_mul, zpow_natCast, hζ_pow, one_zpow]
      calc ζ ^ r1 = ζ ^ (r1 - r2 + r2) := by ring_nf
        _ = ζ ^ (r1 - r2) * ζ ^ r2 := zpow_add₀ hζ_ne0 _ _
        _ = ζ ^ r2 := by rw [hsub, one_mul]
    let χ0 : K →* ℂ :=
      { toFun := fun y => ζ ^ y.2.choose
        map_one' := by
          have h1 : x ^ (K.one_mem).choose = (1 : Q) := (K.one_mem).choose_spec
          have := hwell_x (K.one_mem).choose 0 (by simpa using h1)
          simpa using this
        map_mul' := fun y1 y2 => by
          have hy1 : x ^ y1.2.choose = y1.1 := y1.2.choose_spec
          have hy2 : x ^ y2.2.choose = y2.1 := y2.2.choose_spec
          have h12 : x ^ (K.mul_mem y1.2 y2.2).choose = y1.1 * y2.1 := (K.mul_mem y1.2 y2.2).choose_spec
          have hpow : x ^ (K.mul_mem y1.2 y2.2).choose = x ^ (y1.2.choose + y2.2.choose) := by
            rw [h12, zpow_add, hy1, hy2]
          rw [hwell_x _ _ hpow, zpow_add₀ hζ_ne0] }
    obtain ⟨χ, hχ⟩ := exists_char_extension (Fintype.card Q) K (Nat.sub_le _ _) χ0
    have hχx : χ x ≠ 1 := by
      have h1 : χ x = χ0 ⟨x, Subgroup.mem_zpowers x⟩ := hχ ⟨x, Subgroup.mem_zpowers x⟩
      have hspec : x ^ (Subgroup.mem_zpowers x).choose = x := (Subgroup.mem_zpowers x).choose_spec
      have h2 : χ0 ⟨x, Subgroup.mem_zpowers x⟩ = ζ := by
        change ζ ^ (Subgroup.mem_zpowers x).choose = ζ
        simpa using hwell_x (Subgroup.mem_zpowers x).choose 1 (by simpa using hspec)
      rw [h1, h2]
      exact hζ_ne1
    have hshift : χ x * ∑ lam : Q →* ℂ, lam x = ∑ lam : Q →* ℂ, lam x := by
      rw [Finset.mul_sum]
      let mulχ : (Q →* ℂ) ≃ (Q →* ℂ) :=
        { toFun := fun f =>
            { toFun := fun y => χ y * f y
              map_one' := by simp
              map_mul' := fun a b => by simp [map_mul]; ring }
          invFun := fun f =>
            { toFun := fun y => χ y⁻¹ * f y
              map_one' := by simp
              map_mul' := fun a b => by rw [mul_inv, map_mul, map_mul]; ring }
          left_inv := fun f => by
            ext y; change χ y⁻¹ * (χ y * f y) = f y
            rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
          right_inv := fun f => by
            ext y; change χ y * (χ y⁻¹ * f y) = f y
            rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] }
      exact Fintype.sum_equiv mulχ _ _ fun _ => rfl
    have hmul0 : (χ x - 1) * ∑ lam : Q →* ℂ, lam x = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hχx)
  have hcard_dual : (Fintype.card (Q →* ℂ) : ℂ) = (Fintype.card Q : ℂ) := by
    have htriv : ∀ lam : Q →* ℂ, ∑ x : Q, lam x = if lam = 1 then (Fintype.card Q : ℂ) else 0 := by
      intro lam
      split_ifs with h1
      · subst h1; simp
      · have hex : ∃ y : Q, lam y ≠ 1 := by
          by_contra h; push Not at h
          apply h1; ext y; exact h y
        rcases hex with ⟨y, hy⟩
        have hshift : lam y * ∑ x : Q, lam x = ∑ x : Q, lam x := by
          rw [Finset.mul_sum]
          refine Fintype.sum_equiv (Equiv.mulLeft y) _ _ fun x => ?_
          simp [map_mul]
        have hmul0 : (lam y - 1) * ∑ x : Q, lam x = 0 := by
          rw [sub_mul, one_mul, hshift, sub_self]
        exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hy)
    have h1 : ∑ lam : Q →* ℂ, ∑ x : Q, lam x = (Fintype.card Q : ℂ) := by
      simp [htriv]
    have h2 : ∑ x : Q, ∑ lam : Q →* ℂ, lam x = (Fintype.card (Q →* ℂ) : ℂ) := by
      rw [Finset.sum_eq_single (1 : Q)]
      · simp
      · intro x _ hx; exact hvanish x hx
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← h2, Finset.sum_comm, h1]
  split_ifs with hq
  · subst hq
    simp [hcard_dual]
  · exact hvanish q hq

theorem thm_4_4_perm_char_decomp_and_cycle_euler_proved :
    (∀ (G : Type) [Group G] [Fintype G] (N H : Subgroup G)
      (hN_norm : N.Normal) (_hN_ab : ∀ x y : N, x * y = y * x)
      (_hNH_bot : N ⊓ H = ⊥) (_hNH_top : N ⊔ H = ⊤),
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
            if f ∣ k then (f : ℂ) * α ^ k else 0)) := by
  constructor
  · intro G _ _ N H hN_norm hN_ab hNH_bot hNH_top
    classical
    let _commN : CommGroup N := { (inferInstance : Group N) with mul_comm := hN_ab }
    have _finN : Finite (N →* ℂ) := finite_monoidHom_complex
    let _fintN : Fintype (N →* ℂ) := Fintype.ofFinite (N →* ℂ)
    have hfactor : ∀ g : G, ∃! p : N × H, p.1.1 * p.2.1 = g := by
      intro g
      have hg : g ∈ N ⊔ H := hNH_top.symm ▸ Subgroup.mem_top g
      obtain ⟨n, hn, h, hh, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg
      refine ⟨(⟨n, hn⟩, ⟨h, hh⟩), rfl, ?_⟩
      rintro ⟨⟨n', hn'⟩, ⟨h', hh'⟩⟩ heq
      have hinv : n'⁻¹ * n ∈ N ⊓ H := by
        refine ⟨N.mul_mem (N.inv_mem hn') hn, ?_⟩
        have : n'⁻¹ * n = h' * h⁻¹ := by
          calc n'⁻¹ * n = n'⁻¹ * (n * h) * h⁻¹ := by group
            _ = n'⁻¹ * (n' * h') * h⁻¹ := by rw [heq]
            _ = h' * h⁻¹ := by group
        rw [this]; exact H.mul_mem hh' (H.inv_mem hh)
      rw [hNH_bot, Subgroup.mem_bot] at hinv
      have hn_eq : n' = n := by
        calc n' = n' * (n'⁻¹ * n) := by rw [hinv, mul_one]
          _ = n := by group
      have hh_eq : h' = h := by
        dsimp only at heq
        rw [hn_eq] at heq
        exact mul_left_cancel heq
      exact Prod.ext (Subtype.ext hn_eq) (Subtype.ext hh_eq)
    have hcard_G : Nat.card G = Nat.card N * Nat.card H := by
      rw [← Nat.card_prod]
      exact Nat.card_congr
        { toFun := fun g => (hfactor g).choose
          invFun := fun p => p.1.1 * p.2.1
          left_inv := fun g => (hfactor g).choose_spec.1
          right_inv := fun p => ((hfactor (p.1.1 * p.2.1)).choose_spec.2 p rfl).symm }
    let chars : Finset (N →* ℂ) := Finset.univ
    let stab : (N →* ℂ) → Subgroup G := fun lam =>
      { carrier := {h : G | h ∈ H ∧ ∀ n : N, lam ⟨h⁻¹ * n.1 * h, hN_norm.conj_mem' n.1 n.2 h⟩ = lam n}
        one_mem' := ⟨H.one_mem, fun n => by simp⟩
        mul_mem' := fun {h1 h2} hh1 hh2 => by
          refine ⟨H.mul_mem hh1.1 hh2.1, fun n => ?_⟩
          let m : N := ⟨h1⁻¹ * n.1 * h1, hN_norm.conj_mem' n.1 n.2 h1⟩
          have hstep : (⟨(h1 * h2)⁻¹ * n.1 * (h1 * h2), hN_norm.conj_mem' n.1 n.2 (h1 * h2)⟩ : N) =
              ⟨h2⁻¹ * m.1 * h2, hN_norm.conj_mem' m.1 m.2 h2⟩ := by
            apply Subtype.ext; change (h1 * h2)⁻¹ * n.1 * (h1 * h2) = h2⁻¹ * (h1⁻¹ * n.1 * h1) * h2; group
          rw [hstep, hh2.2 m, hh1.2 n]
        inv_mem' := fun {h} hh => by
          refine ⟨H.inv_mem hh.1, fun n => ?_⟩
          let m : N := ⟨h * n.1 * h⁻¹, hN_norm.conj_mem n.1 n.2 h⟩
          have hm : (⟨h⁻¹⁻¹ * n.1 * h⁻¹, hN_norm.conj_mem' n.1 n.2 h⁻¹⟩ : N) = m := by
            apply Subtype.ext; change h⁻¹⁻¹ * n.1 * h⁻¹ = h * n.1 * h⁻¹; group
          have hback : (⟨h⁻¹ * m.1 * h, hN_norm.conj_mem' m.1 m.2 h⟩ : N) = n := by
            apply Subtype.ext; change h⁻¹ * (h * n.1 * h⁻¹) * h = n.1; group
          rw [hm, ← hh.2 m, hback] }
    have hstab_le_H : ∀ lam, stab lam ≤ H := fun _ _ hh => hh.1
    let ext : ∀ lam : N →* ℂ, ↥(N ⊔ stab lam) →* ℂ := fun lam =>
      { toFun := fun y => lam (hfactor y.1).choose.1
        map_one' := by
          have h1 : (hfactor (1 : G)).choose = (1, 1) :=
            ((hfactor 1).choose_spec.2 (1, 1) (mul_one 1)).symm
          change lam (hfactor (1 : G)).choose.1 = 1
          rw [h1]
          exact map_one lam
        map_mul' := fun y1 y2 => by
          let p1 := (hfactor y1.1).choose
          let p2 := (hfactor y2.1).choose
          have hp1 : p1.1.1 * p1.2.1 = y1.1 := (hfactor y1.1).choose_spec.1
          have hp2 : p2.1.1 * p2.2.1 = y2.1 := (hfactor y2.1).choose_spec.1
          have hp1_stab : p1.2.1 ∈ stab lam := by
            obtain ⟨n1, hn1, h1, hh1, hy1⟩ := Subgroup.mem_sup_of_normal_left.mp y1.2
            have hpeq := (hfactor y1.1).choose_spec.2 (⟨n1, hn1⟩, ⟨h1, hstab_le_H lam hh1⟩) hy1
            have : p1.2.1 = h1 := congrArg (fun q : N × H => q.2.1) hpeq.symm
            rw [this]; exact hh1
          let nconj : N := ⟨p1.2.1 * p2.1.1 * p1.2.1⁻¹, hN_norm.conj_mem p2.1.1 p2.1.2 p1.2.1⟩
          have hmul_eq : (p1.1 * nconj).1 * (p1.2 * p2.2).1 = y1.1 * y2.1 := by
            rw [← hp1, ← hp2]
            change p1.1.1 * (p1.2.1 * p2.1.1 * p1.2.1⁻¹) * (p1.2.1 * p2.2.1) =
              p1.1.1 * p1.2.1 * (p2.1.1 * p2.2.1)
            group
          have hch := ((hfactor (y1.1 * y2.1)).choose_spec.2 (p1.1 * nconj, p1.2 * p2.2) hmul_eq).symm
          change lam (hfactor (y1.1 * y2.1)).choose.1 = lam p1.1 * lam p2.1
          rw [hch, map_mul]
          have hconj_eq : lam nconj = lam p2.1 := by
            have hstab_inv := (stab lam).inv_mem hp1_stab
            have := hstab_inv.2 p2.1
            convert this using 2
            apply Subtype.ext; change p1.2.1 * p2.1.1 * p1.2.1⁻¹ = p1.2.1⁻¹⁻¹ * p2.1.1 * p1.2.1⁻¹; group
          rw [hconj_eq] }
    have hchars_iff : ∀ lam : N →* ℂ, lam ∈ chars ↔ ∀ n : N, lam n ≠ 0 := by
      intro lam
      simp only [chars, Finset.mem_univ, true_iff]
      intro n h0
      have h1 : lam n * lam n⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    have hstab_iff : ∀ lam h, h ∈ stab lam ↔ h ∈ H ∧ ∀ n : N,
        lam ⟨h⁻¹ * n.1 * h, hN_norm.conj_mem' n.1 n.2 h⟩ = lam n := fun _ _ => Iff.rfl
    have hext_val : ∀ lam (n : N) (h : stab lam),
        ext lam ⟨n.1 * h.1,
          Subgroup.mul_mem _ (Subgroup.mem_sup_left n.2) (Subgroup.mem_sup_right h.2)⟩ = lam n := by
      intro lam n h
      change lam (hfactor (n.1 * h.1)).choose.1 = lam n
      have hch := ((hfactor (n.1 * h.1)).choose_spec.2 (n, ⟨h.1, hstab_le_H lam h.2⟩) rfl).symm
      rw [hch]
    have hcard_Nstab : ∀ lam : N →* ℂ, Nat.card ↥(N ⊔ stab lam) = Nat.card N * Nat.card (stab lam) := by
      intro lam
      rw [← Nat.card_prod]
      exact Nat.card_congr
        { toFun := fun y =>
            let p := (hfactor y.1).choose
            (p.1, ⟨p.2.1, by
              obtain ⟨ny, hny, hy, hhy, heq⟩ := Subgroup.mem_sup_of_normal_left.mp y.2
              have hpeq := (hfactor y.1).choose_spec.2 (⟨ny, hny⟩, ⟨hy, hstab_le_H lam hhy⟩) heq
              have : p.2.1 = hy := congrArg (fun q : N × H => q.2.1) hpeq.symm
              rw [this]; exact hhy⟩)
          invFun := fun p => ⟨p.1.1 * p.2.1,
            Subgroup.mul_mem _ (Subgroup.mem_sup_left p.1.2) (Subgroup.mem_sup_right p.2.2)⟩
          left_inv := fun y => Subtype.ext (hfactor y.1).choose_spec.1
          right_inv := fun p => by
            have hpeq := (hfactor (p.1.1 * p.2.1)).choose_spec.2 (p.1, ⟨p.2.1, hstab_le_H lam p.2.2⟩) rfl
            have h1 : (hfactor (p.1.1 * p.2.1)).choose.1 = p.1 := congrArg Prod.fst hpeq.symm
            have h2 : (hfactor (p.1.1 * p.2.1)).choose.2.1 = p.2.1 :=
              congrArg (fun q : N × H => q.2.1) hpeq.symm
            exact Prod.ext h1 (Subtype.ext h2) }
    have hmem_Nstab : ∀ (lam : N →* ℂ) (y : G),
        y ∈ N ⊔ stab lam ↔ (hfactor y).choose.2.1 ∈ stab lam := by
      intro lam y
      constructor
      · intro hy
        obtain ⟨ny, hny, hst, hhst, heq⟩ := Subgroup.mem_sup_of_normal_left.mp hy
        have hpeq := (hfactor y).choose_spec.2 (⟨ny, hny⟩, ⟨hst, hstab_le_H lam hhst⟩) heq
        have : (hfactor y).choose.2.1 = hst := congrArg (fun q : N × H => q.2.1) hpeq.symm
        rw [this]; exact hhst
      · intro hst
        have h := (hfactor y).choose_spec.1
        rw [← h]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (hfactor y).choose.1.2)
          (Subgroup.mem_sup_right hst)
    refine ⟨chars, stab, ext, hchars_iff, hstab_iff, hext_val, ?_⟩
    intro g
    have hinner : ∀ y : G,
        (∑ lam : N →* ℂ, if (hfactor y).choose.2.1 ∈ stab lam then lam (hfactor y).choose.1 else 0) =
          permChar H y := by
      intro y
      let ny : N := (hfactor y).choose.1
      let hy : H := (hfactor y).choose.2
      have hy_eq : ny.1 * hy.1 = y := (hfactor y).choose_spec.1
      let φ : N →* N :=
        { toFun := fun m => m * ⟨hy.1 * m.1⁻¹ * hy.1⁻¹, hN_norm.conj_mem m.1⁻¹ (N.inv_mem m.2) hy.1⟩
          map_one' := by apply Subtype.ext; change 1 * (hy.1 * 1⁻¹ * hy.1⁻¹) = 1; group
          map_mul' := fun m1 m2 => by
            apply Subtype.ext
            have hcomm : (⟨hy.1 * m1.1⁻¹ * hy.1⁻¹, hN_norm.conj_mem _ (N.inv_mem m1.2) hy.1⟩ : N) * m2 =
                m2 * ⟨hy.1 * m1.1⁻¹ * hy.1⁻¹, hN_norm.conj_mem _ (N.inv_mem m1.2) hy.1⟩ := hN_ab _ _
            have hcomm' : (hy.1 * m1.1⁻¹ * hy.1⁻¹) * m2.1 = m2.1 * (hy.1 * m1.1⁻¹ * hy.1⁻¹) :=
              congrArg Subtype.val hcomm
            change (m1.1 * m2.1) * (hy.1 * (m1.1 * m2.1)⁻¹ * hy.1⁻¹) =
              m1.1 * (hy.1 * m1.1⁻¹ * hy.1⁻¹) * (m2.1 * (hy.1 * m2.1⁻¹ * hy.1⁻¹))
            have h2 : m1.1 * (hy.1 * m1.1⁻¹ * hy.1⁻¹) * (m2.1 * (hy.1 * m2.1⁻¹ * hy.1⁻¹)) =
                m1.1 * m2.1 * (hy.1 * m1.1⁻¹ * hy.1⁻¹) * (hy.1 * m2.1⁻¹ * hy.1⁻¹) := by
              calc _ = m1.1 * ((hy.1 * m1.1⁻¹ * hy.1⁻¹) * m2.1) * (hy.1 * m2.1⁻¹ * hy.1⁻¹) := by group
                _ = m1.1 * (m2.1 * (hy.1 * m1.1⁻¹ * hy.1⁻¹)) * (hy.1 * m2.1⁻¹ * hy.1⁻¹) := by rw [hcomm']
                _ = _ := by group
            rw [h2]
            have h3 : (m1.1 * m2.1)⁻¹ = m1.1⁻¹ * m2.1⁻¹ := by
              have hval : m1.1 * m2.1 = m2.1 * m1.1 := congrArg Subtype.val (hN_ab m1 m2)
              rw [hval, mul_inv_rev]
            rw [h3]; group }
      have hstab_iff_ker : ∀ lam : N →* ℂ,
          hy.1 ∈ stab lam ↔ ∀ m : N, lam (φ m) = 1 := by
        intro lam
        constructor
        · intro hst m
          have hconj := hst.2 ⟨hy.1 * m.1 * hy.1⁻¹, hN_norm.conj_mem m.1 m.2 hy.1⟩
          have hback : (⟨hy.1⁻¹ * (hy.1 * m.1 * hy.1⁻¹) * hy.1,
              hN_norm.conj_mem' _ (hN_norm.conj_mem m.1 m.2 hy.1) hy.1⟩ : N) = m := by
            apply Subtype.ext; change hy.1⁻¹ * (hy.1 * m.1 * hy.1⁻¹) * hy.1 = m.1; group
          rw [hback] at hconj
          change lam (m * ⟨hy.1 * m.1⁻¹ * hy.1⁻¹, _⟩) = 1
          have hinv_eq : (⟨hy.1 * m.1⁻¹ * hy.1⁻¹, hN_norm.conj_mem _ (N.inv_mem m.2) hy.1⟩ : N) =
              (⟨hy.1 * m.1 * hy.1⁻¹, hN_norm.conj_mem m.1 m.2 hy.1⟩ : N)⁻¹ := by
            apply Subtype.ext; change hy.1 * m.1⁻¹ * hy.1⁻¹ = (hy.1 * m.1 * hy.1⁻¹)⁻¹; group
          have hm0 : lam ⟨hy.1 * m.1 * hy.1⁻¹, hN_norm.conj_mem m.1 m.2 hy.1⟩ ≠ 0 :=
            (hchars_iff lam).mp (Finset.mem_univ lam) _
          rw [hinv_eq, map_mul, map_inv, hconj, mul_inv_cancel₀ hm0]
        · intro hφ
          refine ⟨hy.2, fun n => ?_⟩
          let m : N := ⟨hy.1⁻¹ * n.1 * hy.1, hN_norm.conj_mem' n.1 n.2 hy.1⟩
          have hφm := hφ m
          have hconj_m : (⟨hy.1 * m.1⁻¹ * hy.1⁻¹, hN_norm.conj_mem _ (N.inv_mem m.2) hy.1⟩ : N) = n⁻¹ := by
            apply Subtype.ext; change hy.1 * (hy.1⁻¹ * n.1 * hy.1)⁻¹ * hy.1⁻¹ = n.1⁻¹; group
          change lam (m * ⟨hy.1 * m.1⁻¹ * hy.1⁻¹, _⟩) = 1 at hφm
          rw [hconj_m, map_mul, map_inv] at hφm
          have hn0 : lam n ≠ 0 := (hchars_iff lam).mp (Finset.mem_univ lam) n
          calc lam m = lam m * (lam n)⁻¹ * lam n := by rw [mul_assoc, inv_mul_cancel₀ hn0, mul_one]
            _ = 1 * lam n := by rw [hφm]
            _ = lam n := one_mul _
      let Q := N ⧸ φ.range
      let _commQ : CommGroup Q := QuotientGroup.Quotient.commGroup φ.range
      have _finQ : Finite (Q →* ℂ) := finite_monoidHom_complex
      let _fintQ : Fintype (Q →* ℂ) := Fintype.ofFinite (Q →* ℂ)
      let liftEquiv : (Q →* ℂ) ≃ {lam : N →* ℂ // hy.1 ∈ stab lam} :=
        { toFun := fun ψ =>
            ⟨ψ.comp (QuotientGroup.mk' φ.range), (hstab_iff_ker _).mpr fun m => by
              change ψ (QuotientGroup.mk (φ m)) = 1
              have hmem : φ m ∈ φ.range := ⟨m, rfl⟩
              rw [(QuotientGroup.eq_one_iff (φ m)).mpr hmem, map_one]⟩
          invFun := fun lam =>
            QuotientGroup.lift φ.range lam.1 fun z hz => by
              rcases hz with ⟨m, rfl⟩
              exact (hstab_iff_ker lam.1).mp lam.2 m
          left_inv := fun ψ => by
            apply MonoidHom.ext
            intro q
            refine QuotientGroup.induction_on q fun n => rfl
          right_inv := fun lam => by ext n; rfl }
      have hlhs : (∑ lam : N →* ℂ, if hy.1 ∈ stab lam then lam ny else 0) =
          if ny ∈ φ.range then (Fintype.card Q : ℂ) else 0 := by
        rw [← Finset.sum_filter]
        have h1 : (∑ lam ∈ Finset.univ.filter (fun lam : N →* ℂ => hy.1 ∈ stab lam), lam ny) =
            ∑ lam : {lam : N →* ℂ // hy.1 ∈ stab lam}, lam.1 ny := by
          rw [← Finset.sum_coe_sort (Finset.univ.filter (fun lam : N →* ℂ => hy.1 ∈ stab lam)) (fun lam => lam ny)]
          exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => by simp) _ _ fun _ => rfl
        rw [h1]
        have h2 : (∑ lam : {lam : N →* ℂ // hy.1 ∈ stab lam}, lam.1 ny) =
            ∑ ψ : Q →* ℂ, ψ (QuotientGroup.mk ny) :=
          (Fintype.sum_equiv liftEquiv _ _ fun _ => rfl).symm
        rw [h2, abelian_char_orthogonality (QuotientGroup.mk ny)]
        by_cases hmem : ny ∈ φ.range
        · have h1 : (QuotientGroup.mk ny : Q) = 1 := (QuotientGroup.eq_one_iff ny).mpr hmem
          simp only [hmem, h1, ↓reduceIte]
          congr 1
        · have h1 : (QuotientGroup.mk ny : Q) ≠ 1 := fun h => hmem ((QuotientGroup.eq_one_iff ny).mp h)
          simp [hmem, h1]
      rw [hlhs]
      have hcoset_equiv : {x : G ⧸ H // y • x = x} ≃ {m : N // φ m = ny} :=
        { toFun := fun x =>
            ⟨(hfactor x.1.out).choose.1, by
              let m := (hfactor x.1.out).choose.1
              let hm := (hfactor x.1.out).choose.2
              have hmeq : m.1 * hm.1 = x.1.out := (hfactor x.1.out).choose_spec.1
              have hfix : QuotientGroup.mk (s := H) (y * x.1.out) = QuotientGroup.mk x.1.out := by
                have hx2 : y • QuotientGroup.mk (s := H) x.1.out = QuotientGroup.mk x.1.out := by
                  rw [QuotientGroup.out_eq' x.1]; exact x.2
                exact hx2
              have hHmem0 : (y * x.1.out)⁻¹ * x.1.out ∈ H := QuotientGroup.eq.mp hfix
              have hHmem : (ny.1 * hy.1 * (m.1 * hm.1))⁻¹ * (m.1 * hm.1) ∈ H := by
                have hrew : (ny.1 * hy.1 * (m.1 * hm.1))⁻¹ * (m.1 * hm.1) = (y * x.1.out)⁻¹ * x.1.out := by
                  rw [hy_eq, hmeq]
                rw [hrew]; exact hHmem0
              have hmid : (m.1⁻¹ * ny.1 * (hy.1 * m.1 * hy.1⁻¹)) ∈ H := by
                have h1 := H.mul_mem (H.mul_mem hm.2 hHmem) (H.inv_mem hm.2)
                have h2 := H.mul_mem (H.inv_mem h1) (H.inv_mem hy.2)
                have h3 : (hm.1 * ((ny.1 * hy.1 * (m.1 * hm.1))⁻¹ * (m.1 * hm.1)) * hm.1⁻¹)⁻¹ * hy.1⁻¹ =
                    m.1⁻¹ * ny.1 * (hy.1 * m.1 * hy.1⁻¹) := by group
                rw [← h3]; exact h2
              have hNmem : m.1⁻¹ * ny.1 * (hy.1 * m.1 * hy.1⁻¹) ∈ N :=
                N.mul_mem (N.mul_mem (N.inv_mem m.2) ny.2) (hN_norm.conj_mem m.1 m.2 hy.1)
              have hbot : m.1⁻¹ * ny.1 * (hy.1 * m.1 * hy.1⁻¹) = 1 :=
                Subgroup.mem_bot.mp (hNH_bot ▸ ⟨hNmem, hmid⟩)
              apply Subtype.ext
              change m.1 * (hy.1 * m.1⁻¹ * hy.1⁻¹) = ny.1
              have hcomm1 : ny.1 * (hy.1 * m.1 * hy.1⁻¹) = (hy.1 * m.1 * hy.1⁻¹) * ny.1 :=
                congrArg Subtype.val (hN_ab ny ⟨hy.1 * m.1 * hy.1⁻¹, hN_norm.conj_mem m.1 m.2 hy.1⟩)
              have hcomm2 : m.1 * (hy.1 * m.1⁻¹ * hy.1⁻¹) = (hy.1 * m.1⁻¹ * hy.1⁻¹) * m.1 :=
                congrArg Subtype.val (hN_ab m ⟨hy.1 * m.1⁻¹ * hy.1⁻¹, hN_norm.conj_mem _ (N.inv_mem m.2) hy.1⟩)
              have hbot' : m.1⁻¹ * (hy.1 * m.1 * hy.1⁻¹) * ny.1 = 1 := by
                calc m.1⁻¹ * (hy.1 * m.1 * hy.1⁻¹) * ny.1
                    = m.1⁻¹ * ((hy.1 * m.1 * hy.1⁻¹) * ny.1) := by group
                  _ = m.1⁻¹ * (ny.1 * (hy.1 * m.1 * hy.1⁻¹)) := by rw [← hcomm1]
                  _ = m.1⁻¹ * ny.1 * (hy.1 * m.1 * hy.1⁻¹) := by group
                  _ = 1 := hbot
              calc m.1 * (hy.1 * m.1⁻¹ * hy.1⁻¹)
                  = (hy.1 * m.1⁻¹ * hy.1⁻¹) * m.1 := hcomm2
                _ = ((hy.1 * m.1⁻¹ * hy.1⁻¹) * m.1) * (m.1⁻¹ * (hy.1 * m.1 * hy.1⁻¹) * ny.1) := by
                    rw [hbot', mul_one]
                _ = ny.1 := by group⟩
          invFun := fun m =>
            ⟨QuotientGroup.mk m.1.1, by
              show QuotientGroup.mk (y * m.1.1) = QuotientGroup.mk m.1.1
              rw [QuotientGroup.eq, ← hy_eq]
              have hφval : m.1.1 * (hy.1 * m.1.1⁻¹ * hy.1⁻¹) = ny.1 := congrArg Subtype.val m.2
              have : (ny.1 * hy.1 * m.1.1)⁻¹ * m.1.1 = hy.1⁻¹ := by
                rw [← hφval]; group
              rw [this]; exact H.inv_mem hy.2⟩
          left_inv := fun x => by
            rcases x with ⟨q, hq⟩
            apply Subtype.ext
            let g0 : G := Quotient.out q
            show QuotientGroup.mk (hfactor g0).choose.1.1 = q
            have hq0 : QuotientGroup.mk (s := H) g0 = q := QuotientGroup.out_eq' q
            rw [← hq0, QuotientGroup.eq]
            have hmeq : (hfactor g0).choose.1.1 * (hfactor g0).choose.2.1 = g0 :=
              (hfactor g0).choose_spec.1
            have hmul : (hfactor g0).choose.1.1⁻¹ * g0 = (hfactor g0).choose.2.1 := by
              calc (hfactor g0).choose.1.1⁻¹ * g0
                  = (hfactor g0).choose.1.1⁻¹ *
                      ((hfactor g0).choose.1.1 * (hfactor g0).choose.2.1) := by
                    rw [hmeq]
                _ = (hfactor g0).choose.2.1 := inv_mul_cancel_left _ _
            rw [hmul]
            exact (hfactor g0).choose.2.2
          right_inv := fun m => by
            apply Subtype.ext
            show (hfactor (QuotientGroup.mk (s := H) m.1.1).out).choose.1 = m.1
            have hmk : (QuotientGroup.mk (s := H) m.1.1).out =
                m.1.1 * (m.1.1⁻¹ * (QuotientGroup.mk (s := H) m.1.1).out) := by group
            have hHout : m.1.1⁻¹ * (QuotientGroup.mk (s := H) m.1.1).out ∈ H :=
              QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk m.1.1)).symm
            have hch := ((hfactor (QuotientGroup.mk (s := H) m.1.1).out).choose_spec.2
              (m.1, ⟨_, hHout⟩) hmk.symm).symm
            exact congrArg Prod.fst hch }
      unfold permChar
      rw [Nat.card_congr hcoset_equiv]
      split_ifs with hmem
      · rcases hmem with ⟨m0, hm0⟩
        have hfib_ker : {m : N // φ m = ny} ≃ φ.ker :=
          { toFun := fun m => ⟨m.1 * m0⁻¹, by
              rw [MonoidHom.mem_ker, map_mul, map_inv, m.2, hm0, mul_inv_cancel]⟩
            invFun := fun k => ⟨k.1 * m0, by
              rw [map_mul, MonoidHom.mem_ker.mp k.2, one_mul, hm0]⟩
            left_inv := fun m => Subtype.ext (by group)
            right_inv := fun k => Subtype.ext (by group) }
        rw [Nat.card_congr hfib_ker]
        have hcard_eq : Nat.card φ.ker = Fintype.card Q := by
          have h1 := Subgroup.card_mul_index φ.range
          have h2 : Nat.card (N ⧸ φ.ker) = Nat.card φ.range :=
            Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
          have h3 := Subgroup.card_mul_index φ.ker
          rw [Subgroup.index, h2] at h3
          rw [Subgroup.index] at h1
          have hpos : 0 < Nat.card φ.range := Nat.card_pos
          have heq : Nat.card φ.ker * Nat.card φ.range = Nat.card Q * Nat.card φ.range := by
            rw [h3, ← h1, mul_comm]
          rw [← Nat.card_eq_fintype_card]
          exact mul_right_cancel₀ (Nat.ne_of_gt hpos) heq
        rw [hcard_eq]
      · have : IsEmpty {m : N // φ m = ny} := ⟨fun m => hmem ⟨m.1, m.2⟩⟩
        simp
    have hperm_conj : ∀ x : G, permChar H (x⁻¹ * g * x) = permChar H g := by
      intro x
      unfold permChar
      congr 1
      refine Nat.card_congr
        { toFun := fun z => ⟨x • z.1, by
            have hz := z.2
            calc g • (x • z.1) = (x * (x⁻¹ * g * x)) • z.1 := by rw [← mul_smul]; congr 1; group
              _ = x • ((x⁻¹ * g * x) • z.1) := mul_smul _ _ _
              _ = x • z.1 := by rw [hz]⟩
          invFun := fun z => ⟨x⁻¹ • z.1, by
            have hz := z.2
            calc (x⁻¹ * g * x) • (x⁻¹ • z.1) = (x⁻¹ * g) • z.1 := by
                  rw [← mul_smul]; congr 1; group
              _ = x⁻¹ • (g • z.1) := mul_smul _ _ _
              _ = x⁻¹ • z.1 := by rw [hz]⟩
          left_inv := fun z => Subtype.ext (inv_smul_smul x z.1)
          right_inv := fun z => Subtype.ext (smul_inv_smul x z.1) }
    have hH_ne0 : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
    have hN_ne0 : (Nat.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
    have hG_ne0 : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
    have hrhs_simpl :
        (∑ lam ∈ chars, ((Nat.card (stab lam) : ℂ) / (Nat.card H : ℂ)) *
          indChar (N ⊔ stab lam) (fun y => ext lam y) g) =
        ((Nat.card G : ℂ)⁻¹) * ∑ x : G,
          ∑ lam : N →* ℂ,
            if (hfactor (x⁻¹ * g * x)).choose.2.1 ∈ stab lam then
              lam (hfactor (x⁻¹ * g * x)).choose.1
            else 0 := by
      have hterm : ∀ lam : N →* ℂ,
          ((Nat.card (stab lam) : ℂ) / (Nat.card H : ℂ)) *
            indChar (N ⊔ stab lam) (fun y => ext lam y) g =
          ((Nat.card G : ℂ)⁻¹) *
            ∑ x : G,
              if (hfactor (x⁻¹ * g * x)).choose.2.1 ∈ stab lam then
                lam (hfactor (x⁻¹ * g * x)).choose.1
              else 0 := by
        intro lam
        unfold indChar
        rw [hcard_Nstab lam, Nat.cast_mul, mul_inv, ← mul_assoc]
        have hst_ne0 : (Nat.card (stab lam) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
        have hcoeff : ((Nat.card (stab lam) : ℂ) / (Nat.card H : ℂ)) *
            ((Nat.card N : ℂ)⁻¹ * (Nat.card (stab lam) : ℂ)⁻¹) = (Nat.card G : ℂ)⁻¹ := by
          rw [hcard_G, Nat.cast_mul]
          field_simp [hH_ne0, hN_ne0, hst_ne0]
        rw [hcoeff]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hmem : x⁻¹ * g * x ∈ N ⊔ stab lam
        · have hst : (hfactor (x⁻¹ * g * x)).choose.2.1 ∈ stab lam := (hmem_Nstab lam _).mp hmem
          simp only [hmem, hst, ↓reduceDIte, ↓reduceIte]
          rfl
        · have hnst : (hfactor (x⁻¹ * g * x)).choose.2.1 ∉ stab lam :=
            fun h => hmem ((hmem_Nstab lam _).mpr h)
          simp only [hmem, hnst, ↓reduceDIte, ↓reduceIte]
      calc _ = ∑ lam : N →* ℂ, ((Nat.card G : ℂ)⁻¹) *
            ∑ x : G,
              if (hfactor (x⁻¹ * g * x)).choose.2.1 ∈ stab lam then
                lam (hfactor (x⁻¹ * g * x)).choose.1
              else 0 := Finset.sum_congr rfl fun lam _ => hterm lam
        _ = ((Nat.card G : ℂ)⁻¹) * ∑ lam : N →* ℂ, ∑ x : G,
              if (hfactor (x⁻¹ * g * x)).choose.2.1 ∈ stab lam then
                lam (hfactor (x⁻¹ * g * x)).choose.1
              else 0 := (Finset.mul_sum _ _ _).symm
        _ = _ := by rw [Finset.sum_comm]
    rw [hrhs_simpl]
    have hsum_eq :
        (∑ x : G, ∑ lam : N →* ℂ,
          if (hfactor (x⁻¹ * g * x)).choose.2.1 ∈ stab lam then
            lam (hfactor (x⁻¹ * g * x)).choose.1
          else 0) = (Nat.card G : ℂ) * permChar H g := by
      calc _ = ∑ x : G, permChar H (x⁻¹ * g * x) :=
            Finset.sum_congr rfl fun x _ => hinner (x⁻¹ * g * x)
        _ = ∑ _x : G, permChar H g :=
            Finset.sum_congr rfl fun x _ => hperm_conj x
        _ = (Nat.card G : ℂ) * permChar H g := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    rw [hsum_eq, ← mul_assoc, inv_mul_cancel₀ hG_ne0, one_mul]
  · -- Part (b): Frobenius cycle Euler polynomial & trace formula!
    intro f hf X α
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (f : ℂ))
    have hζ_pow_j : ∀ j : Fin f,
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (f : ℂ)) = ζ ^ (j : ℕ) := by
      intro j
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    have hζ_pow_f : ζ ^ f = 1 := by
      rw [← Complex.exp_nat_mul]
      have hf0 : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_div_cancel₀ _ hf0, Complex.exp_two_pi_mul_I]
    have hζ_prim : IsPrimitiveRoot ζ f := by
      rw [IsPrimitiveRoot.iff_def]
      refine ⟨hζ_pow_f, fun l hl => ?_⟩
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hl
      rcases hl with ⟨n, hn⟩
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hf0 : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiv : (l : ℂ) / (f : ℂ) = (n : ℂ) := by
        have hmul : (2 * (Real.pi : ℂ) * Complex.I) * ((l : ℂ) / (f : ℂ)) =
            (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by
          calc _ = (l : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (f : ℂ)) := by ring
            _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
            _ = _ := by ring
        exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI) hmul
      have hl_eq : (l : ℂ) = (n : ℂ) * (f : ℂ) := by
        have := congrArg (· * (f : ℂ)) hdiv
        rwa [div_mul_cancel₀ _ hf0] at this
      have hl_int : (l : ℤ) = n * (f : ℤ) := by exact_mod_cast hl_eq
      have hdvd : (f : ℤ) ∣ (l : ℤ) := ⟨n, by linarith⟩
      exact Int.ofNat_dvd.mp hdvd
    constructor
    · have hrew : (∏ j : Fin f, (1 - Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (f : ℂ)) * X * α)) =
          ∏ j : Fin f, (1 - ζ ^ (j : ℕ) * (X * α)) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [hζ_pow_j j, mul_assoc]
      rw [hrew]
      by_cases hXa : X * α = 0
      · rw [hXa]
        have hf0 : f ≠ 0 := by omega
        simp [zero_pow hf0]
      · -- Polynomial factorization: ∏_{j < f} (Y - ζ^j) = Y^f - 1!
        have hpoly_eq : (∏ j ∈ Finset.range f, (Polynomial.X - Polynomial.C (ζ ^ j))) =
            Polynomial.X ^ f - (1 : Polynomial ℂ) := by
          have hinj : Set.InjOn (fun j : ℕ => ζ ^ j) (Finset.range f : Set ℕ) :=
            hζ_prim.injOn_pow
          have hdvd : (∏ j ∈ Finset.range f, (Polynomial.X - Polynomial.C (ζ ^ j))) ∣
              (Polynomial.X ^ f - (1 : Polynomial ℂ)) := by
            rw [← Finset.prod_image (f := fun z : ℂ => Polynomial.X - Polynomial.C z) hinj]
            refine Finset.prod_dvd_of_coprime ?_ ?_
            · intro z1 _ z2 _ hne
              exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit
            · intro z hz
              rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
              rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub,
                Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
                ← pow_mul, mul_comm j f, pow_mul, hζ_pow_f, one_pow, sub_self]
          have hmonic_L : (∏ j ∈ Finset.range f, (Polynomial.X - Polynomial.C (ζ ^ j))).Monic :=
            Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
          have hmonic_R : (Polynomial.X ^ f - (1 : Polynomial ℂ)).Monic :=
            Polynomial.monic_X_pow_sub_C 1 (by omega)
          have hdeg_L : (∏ j ∈ Finset.range f, (Polynomial.X - Polynomial.C (ζ ^ j))).natDegree = f := by
            rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
            simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range,
              smul_eq_mul, mul_one]
          have hdeg_R : (Polynomial.X ^ f - (1 : Polynomial ℂ)).natDegree = f :=
            Polynomial.natDegree_X_pow_sub_C
          rcases hdvd with ⟨r, hr⟩
          have hr_ne0 : r ≠ 0 := by
            intro hr0
            rw [hr0, mul_zero] at hr
            exact hmonic_R.ne_zero hr
          have hr_deg : r.natDegree = 0 := by
            have hmul_deg := Polynomial.natDegree_mul hmonic_L.ne_zero hr_ne0
            rw [← hr, hdeg_L, hdeg_R] at hmul_deg
            omega
          have hr_lc : r.leadingCoeff = 1 := by
            have hlc := congrArg Polynomial.leadingCoeff hr
            rw [Polynomial.leadingCoeff_mul, hmonic_L.leadingCoeff, hmonic_R.leadingCoeff, one_mul] at hlc
            exact hlc.symm
          have hr_eq1 : r = 1 := by
            rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg]
            have : r.coeff 0 = 1 := by
              rw [← hr_deg]; exact hr_lc
            rw [this, map_one]
          rw [hr, hr_eq1, mul_one]
        have hpoly : ∀ z : ℂ, ∏ j ∈ Finset.range f, (z - ζ ^ j) = z ^ f - 1 := by
          intro z
          have h1 := congrArg (Polynomial.eval z) hpoly_eq
          simpa [Polynomial.eval_prod] using h1
        have hfin : (∏ j : Fin f, (1 - ζ ^ (j : ℕ) * (X * α))) =
            (X * α) ^ f * ∏ j ∈ Finset.range f, ((X * α)⁻¹ - ζ ^ j) := by
          rw [Fin.prod_univ_eq_prod_range (fun j => 1 - ζ ^ j * (X * α)) f]
          have hpow : (X * α) ^ f = ∏ _j ∈ Finset.range f, (X * α) := by
            rw [Finset.prod_const, Finset.card_range]
          rw [hpow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [mul_sub, mul_inv_cancel₀ hXa, mul_comm]
        rw [hfin, hpoly ((X * α)⁻¹), mul_sub, inv_pow, mul_inv_cancel₀ (pow_ne_zero f hXa), mul_one]
    · intro k
      have hrew : (∑ j : Fin f, (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (f : ℂ)) * α) ^ k) =
          (∑ j ∈ Finset.range f, (ζ ^ k) ^ j) * α ^ k := by
        rw [Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j =>
          (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (f : ℂ)) * α) ^ k) f]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hpow_j : Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (f : ℂ)) = ζ ^ j := by
          rw [← Complex.exp_nat_mul]; congr 1; ring
        rw [hpow_j, mul_pow, ← pow_mul, ← pow_mul, mul_comm j k]
      rw [hrew]
      split_ifs with hdvd
      · have hζk : ζ ^ k = 1 := (hζ_prim.pow_eq_one_iff_dvd k).mpr hdvd
        simp [hζk]
      · have hζk : ζ ^ k ≠ 1 := fun h => hdvd ((hζ_prim.pow_eq_one_iff_dvd k).mp h)
        have hgeom : ∑ j ∈ Finset.range f, (ζ ^ k) ^ j = 0 := by
          have h := geom_sum_mul (ζ ^ k) f
          rw [← pow_mul, mul_comm k f, pow_mul, hζ_pow_f, one_pow, sub_self] at h
          exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hζk)
        rw [hgeom, zero_mul]

end SolvableBaseChange
