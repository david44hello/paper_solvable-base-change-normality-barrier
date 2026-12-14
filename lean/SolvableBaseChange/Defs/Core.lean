/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-!
# Core Definitions for Solvable Base Change

Shared pure-Mathlib types and definitions for *Langlands Base Change Breaks the Normality Barrier
in Solvable Extensions* (`v1.02`), covering:
- Unitary generic local Langlands blocks `UGBlock`, their arithmetic-progression Weil supports,
  pairing symmetry, and monodromy-kernel endpoints (§2.4, §6.1).
- Formal virtual spectra in `MonoidAlgebra ℤ G`, exterior squares of Satake root lists, and the
  rank-5 (`2 + 2 + 1`) Laurent operators `laurentU`, `laurentV` (§5.2–§5.3).
- Finite-group permutation and induced character formulas for semidirect products `G = N ⋉ H` (§4.4).
- Symmetric power and degree-2 Siegel spin/standard infinitesimal exponent lists (§7.1, §7.3).
- Conjugacy classes, rows, dimensions, and squared-absolute-trace profiles for the 9 projective
  irreducible types of finite central extensions of `A₅` (Appendix A).
-/

namespace SolvableBaseChange

open scoped BigOperators

/-! ### Unitary Generic Local Langlands Blocks (§2.4, §6.1) -/

/-- A unitary generic local Langlands block `U |·|^b ⊗ Sp(h)` on a fixed irreducible unitary Weil
representation `U`, with strict centre bound `-1/2 < b < 1/2` and monodromy length `h ≥ 1`. -/
@[ext]
structure UGBlock where
  b : ℝ
  h : ℕ
  hb_lo : -(1 / 2 : ℝ) < b
  hb_hi : b < (1 / 2 : ℝ)
  hh : 1 ≤ h

/-- Left endpoint `b - (h - 1)/2` of the semisimple Weil support arithmetic progression. -/
noncomputable def UGBlock.leftEnd (blk : UGBlock) : ℝ :=
  blk.b - ((blk.h : ℝ) - 1) / 2

/-- Right endpoint `b + (h - 1)/2` of the semisimple Weil support arithmetic progression, which is
also the monodromy-kernel endpoint `e = b + (h - 1)/2` in Lemma 6.1. -/
noncomputable def UGBlock.rightEnd (blk : UGBlock) : ℝ :=
  blk.b + ((blk.h : ℝ) - 1) / 2

/-- Arithmetic progression `{b - (h - 1)/2 + j | 0 ≤ j < h}` contributed to the semisimple Weil
support by a single unitary generic block. -/
noncomputable def UGBlock.supportList (blk : UGBlock) : List ℝ :=
  (List.range blk.h).map (fun j : ℕ => blk.leftEnd + (j : ℝ))

/-- Multiset of real twist exponents contributed to the semisimple Weil support by one block. -/
noncomputable def UGBlock.supportMultiset (blk : UGBlock) : Multiset ℝ :=
  (blk.supportList : Multiset ℝ)

/-- Conjugate-contragredient partner block `U |·|^{-b} ⊗ Sp(h)`. -/
def UGBlock.neg (blk : UGBlock) : UGBlock where
  b := -blk.b
  h := blk.h
  hb_lo := neg_lt_neg blk.hb_hi
  hb_hi := neg_lt.mp blk.hb_lo
  hh := blk.hh

/-- Pointwise multiplicity `m(x)` of a real twist exponent `x` in the semisimple Weil support of a
multiset of unitary generic blocks. -/
noncomputable def supportMult (M : Multiset UGBlock) (x : ℝ) : ℕ :=
  letI := Classical.decEq ℝ
  (M.bind UGBlock.supportMultiset).count x

/-- Pairing symmetry from unitarity (§6.1): blocks with centres `b` and `-b` and the same length `h`
occur with equal multiplicity. -/
def IsPaired (M : Multiset UGBlock) : Prop :=
  letI := Classical.decEq UGBlock
  ∀ blk : UGBlock, M.count blk = M.count blk.neg

/-- Multiset of monodromy-kernel endpoints `e = b + (h - 1)/2` observed in `D(R)`. -/
noncomputable def kernelEndpoints (M : Multiset UGBlock) : Multiset ℝ :=
  M.map UGBlock.rightEnd

/-! ### Formal Virtual Spectra and Exterior Squares (§5.2–§5.3) -/

/-- Formal virtual spectrum (element of the group ring `ℤ[G]` over a commutative group `G` of
nonzero Satake roots / characters). -/
abbrev VSpec (G : Type*) [CommGroup G] := MonoidAlgebra ℤ G

/-- Embed a multiset of Satake roots into `VSpec G`. -/
noncomputable def ofMultiset {G : Type*} [CommGroup G] (S : Multiset G) : VSpec G :=
  (S.map (fun g => MonoidAlgebra.single g (1 : ℤ))).sum

/-- Twist a multiset of Satake roots by a character `x`. -/
def scaleMultiset {G : Type*} [CommGroup G] (x : G) (S : Multiset G) : Multiset G :=
  S.map (fun g => x * g)

/-- Dual (inverse) multiset of Satake roots. -/
def dualMultiset {G : Type*} [CommGroup G] (S : Multiset G) : Multiset G :=
  S.map Inv.inv

/-- Twist a formal virtual spectrum by a character `x`. -/
noncomputable def scaleSpec {G : Type*} [CommGroup G] (x : G) (v : VSpec G) : VSpec G :=
  MonoidAlgebra.single x (1 : ℤ) * v

/-- Exterior square `∧²` of an ordered list of Satake roots, yielding the multiset of all
`n(n-1)/2` pairwise products `r_i * r_j` (`i < j`). -/
def extSqList {G : Type*} [CommGroup G] : List G → Multiset G
  | [] => 0
  | x :: xs => (xs.map (fun y => x * y) : Multiset G) + extSqList xs

/-- Exact Laurent operator `U_k(T) = (T^{k-1} - 1)/(T^{-1} - 1)` in `VSpec G`, evaluated cleanly
without division by zero for all `k : ℕ`. -/
noncomputable def laurentU {G : Type*} [CommGroup G] : ℕ → G → VSpec G
  | 0, _ => MonoidAlgebra.single (1 : G) (1 : ℤ)
  | k + 1, x => -∑ j ∈ Finset.range k, MonoidAlgebra.single (x ^ (j + 1)) (1 : ℤ)

/-- Exact Laurent operator `V_k(T) = (T^k - 1)/(T - 1)` in `VSpec G` for all `k : ℕ`. -/
noncomputable def laurentV {G : Type*} [CommGroup G] (k : ℕ) (x : G) : VSpec G :=
  ∑ j ∈ Finset.range k, MonoidAlgebra.single (x ^ j) (1 : ℤ)

/-! ### Semidirect Permutation Character Helpers (§4.4) -/

/-- Character of the permutation representation `ℂ[G/H]` evaluated at `g : G`. -/
noncomputable def permChar {G : Type*} [Group G] (H : Subgroup G) (g : G) : ℂ :=
  (Nat.card {x : G ⧸ H // g • x = x} : ℂ)

/-- Induced character `(Ind_K^G ψ)(g)` of a subgroup character `ψ : K → ℂ`. -/
noncomputable def indChar {G : Type*} [Group G] [Fintype G] (K : Subgroup G)
    (ψ : K → ℂ) (g : G) : ℂ :=
  letI := Classical.decPred (fun y : G => y ∈ K)
  ((Nat.card K : ℂ)⁻¹) *
    ∑ x : G, if h : x⁻¹ * g * x ∈ K then ψ ⟨x⁻¹ * g * x, h⟩ else 0

/-! ### Infinitesimal Exponent Lists (§7.1, §7.3) -/

/-- Infinitesimal exponent list `{(m - j) u + j v | 0 ≤ j ≤ m}` for `Sym^m` of a rank-2 form. -/
def symExponents (u v : ℝ) (m : ℕ) : List ℝ :=
  (List.range (m + 1)).map (fun j : ℕ => ((m - j : ℕ) : ℝ) * u + (j : ℝ) * v)

/-- Degree-4 spin lift infinitesimal exponents `±(2k - 3)/2, ±1/2` of a weight-`k` Siegel cusp form. -/
noncomputable def siegelSpinExponents (k : ℤ) : List ℝ :=
  [((2 * k - 3 : ℤ) : ℝ) / 2, (1 : ℝ) / 2, -((1 : ℝ) / 2), -(((2 * k - 3 : ℤ) : ℝ) / 2)]

/-- Degree-5 standard lift infinitesimal exponents `k - 1, k - 2, 0, 2 - k, 1 - k`. -/
def siegelStdExponents (k : ℤ) : List ℝ :=
  [((k - 1 : ℤ) : ℝ), ((k - 2 : ℤ) : ℝ), 0, ((2 - k : ℤ) : ℝ), ((1 - k : ℤ) : ℝ)]

/-- Multiset of all `n(n-1)/2` pairwise sums `x_i + x_j` (`i < j`) of a list of real numbers. -/
def pairwiseSums : List ℝ → Multiset ℝ
  | [] => 0
  | x :: xs => (xs.map (fun y => x + y) : Multiset ℝ) + pairwiseSums xs

/-! ### Concrete `SU(2)` Half-Turn Matrices and `A₅` Projective Types (Appendix A) -/

/-- First concrete `SU(2)` lift `i σ₁` of a Klein-four half-turn in `SO(3) = PU₂`. -/
def su2HalfTurn1 : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![0, Complex.I], ![Complex.I, 0]]

/-- Second concrete `SU(2)` lift `i σ₂` of an orthogonal Klein-four half-turn in `SO(3) = PU₂`. -/
def su2HalfTurn2 : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![0, -1], ![1, 0]]

/-- The five conjugacy classes of `A₅` (`1, 2, 3, 5, 5'`). -/
inductive A5Class : Type
  | id
  | order2
  | order3
  | order5a
  | order5b
  deriving DecidableEq

/-- Explicit equivalence `A5Class ≃ Fin 5`. -/
def a5ClassEquiv : A5Class ≃ Fin 5 where
  toFun
    | .id => ⟨0, Nat.zero_lt_succ 4⟩
    | .order2 => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 3)⟩
    | .order3 => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))⟩
    | .order5a => ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))⟩
    | .order5b => ⟨4, Nat.lt_succ_self 4⟩
  invFun
    | ⟨0, _⟩ => .id
    | ⟨1, _⟩ => .order2
    | ⟨2, _⟩ => .order3
    | ⟨3, _⟩ => .order5a
    | ⟨4, _⟩ => .order5b
  left_inv
    | .id => rfl
    | .order2 => rfl
    | .order3 => rfl
    | .order5a => rfl
    | .order5b => rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl

instance : Fintype A5Class := Fintype.ofEquiv (Fin 5) a5ClassEquiv.symm

/-- Cardinality of each conjugacy class of `A₅`: `(1, 15, 20, 12, 12)`. -/
def a5ClassSize : A5Class → ℕ
  | .id => 1
  | .order2 => 15
  | .order3 => 20
  | .order5a => 12
  | .order5b => 12

/-- Scalar action sign `κ ∈ {+1, -1}` grouping the nine projective types of `A₅`. -/
inductive A5Row : Type
  | plus
  | minus
  deriving DecidableEq

/-- Explicit equivalence `A5Row ≃ Fin 2`. -/
def a5RowEquiv : A5Row ≃ Fin 2 where
  toFun
    | .plus => ⟨0, Nat.zero_lt_succ 1⟩
    | .minus => ⟨1, Nat.lt_succ_self 1⟩
  invFun
    | ⟨0, _⟩ => .plus
    | ⟨1, _⟩ => .minus
  left_inv
    | .plus => rfl
    | .minus => rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

instance : Fintype A5Row := Fintype.ofEquiv (Fin 2) a5RowEquiv.symm

/-- The nine irreducible projective types of a finite central extension of `A₅` (Proposition A.1). -/
inductive A5Type : Type
  | triv
  | adU
  | adV
  | uTensorV
  | sym4U
  | u
  | v
  | sym3U
  | uTensorAdV
  deriving DecidableEq

/-- Explicit equivalence `A5Type ≃ Fin 9`. -/
def a5TypeEquiv : A5Type ≃ Fin 9 where
  toFun
    | .triv => 0
    | .adU => 1
    | .adV => 2
    | .uTensorV => 3
    | .sym4U => 4
    | .u => 5
    | .v => 6
    | .sym3U => 7
    | .uTensorAdV => 8
  invFun
    | ⟨0, _⟩ => .triv
    | ⟨1, _⟩ => .adU
    | ⟨2, _⟩ => .adV
    | ⟨3, _⟩ => .uTensorV
    | ⟨4, _⟩ => .sym4U
    | ⟨5, _⟩ => .u
    | ⟨6, _⟩ => .v
    | ⟨7, _⟩ => .sym3U
    | ⟨8, _⟩ => .uTensorAdV
  left_inv
    | .triv => rfl
    | .adU => rfl
    | .adV => rfl
    | .uTensorV => rfl
    | .sym4U => rfl
    | .u => rfl
    | .v => rfl
    | .sym3U => rfl
    | .uTensorAdV => rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl
    | ⟨5, _⟩ => rfl
    | ⟨6, _⟩ => rfl
    | ⟨7, _⟩ => rfl
    | ⟨8, _⟩ => rfl

instance : Fintype A5Type := Fintype.ofEquiv (Fin 9) a5TypeEquiv.symm

/-- Row (`κ = +1` or `κ = -1`) of each projective type in Table (A.1). -/
def a5TypeRow : A5Type → A5Row
  | .triv => .plus
  | .adU => .plus
  | .adV => .plus
  | .uTensorV => .plus
  | .sym4U => .plus
  | .u => .minus
  | .v => .minus
  | .sym3U => .minus
  | .uTensorAdV => .minus

/-- Dimension of each of the nine projective types of `A₅`. -/
def a5TypeDim : A5Type → ℕ
  | .triv => 1
  | .adU => 3
  | .adV => 3
  | .uTensorV => 4
  | .sym4U => 5
  | .u => 2
  | .v => 2
  | .sym3U => 4
  | .uTensorAdV => 6

/-- Trace `a` of `Ad U` on the five conjugacy classes of `A₅`, given the two golden roots `a₅, b₅`. -/
def a5TraceA (a₅ b₅ : ℝ) : A5Class → ℝ
  | .id => 3
  | .order2 => -1
  | .order3 => 0
  | .order5a => a₅
  | .order5b => b₅

/-- Trace `b` of `Ad V` on the five conjugacy classes of `A₅` (swapping `a₅` and `b₅` on order-5 classes). -/
def a5TraceB (a₅ b₅ : ℝ) : A5Class → ℝ
  | .id => 3
  | .order2 => -1
  | .order3 => 0
  | .order5a => b₅
  | .order5b => a₅

/-- Squared absolute trace `|tr|²` of each of the nine types on the five conjugacy classes of `A₅`,
using the determinant-one symmetric-power recursion (Appendix A). -/
def a5SqAbsTrace (a₅ b₅ : ℝ) (t : A5Type) (c : A5Class) : ℝ :=
  let a := a5TraceA a₅ b₅ c
  let b := a5TraceB a₅ b₅ c
  match t with
  | .triv => 1
  | .adU => a ^ 2
  | .adV => b ^ 2
  | .uTensorV => (1 + a) * (1 + b)
  | .sym4U => (a ^ 2 - a - 1) ^ 2
  | .u => 1 + a
  | .v => 1 + b
  | .sym3U => (1 + a) * (a - 1) ^ 2
  | .uTensorAdV => (1 + a) * b ^ 2

end SolvableBaseChange
