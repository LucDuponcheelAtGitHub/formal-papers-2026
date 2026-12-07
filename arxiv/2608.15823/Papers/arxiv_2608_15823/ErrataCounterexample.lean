module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Reza Haj Saeedi Sadegh, Jody Trout,
   "Fredholm Δ-Filtrations of Fredholm Groups", arXiv:2608.15823,
   https://arxiv.org/abs/2608.15823. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GammaRadonifying.SchattenSquareFunction
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Counterexamples to the Schatten-Norm Tail Identity

This module constructs genuine-carrier counterexamples on the separable infinite-dimensional
real Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ with its canonical orthonormal basis
$\{e_i\}_{i \in \mathbb{N}}$ and orthogonal projection $P_1$ onto $\mathrm{span}\{e_0\}$ to the
identity
$$\|T(I - P_n)\|_q = \Bigl(\sum_{i \ge n} \|T e_i\|^q\Bigr)^{1/q}$$
claimed for a positive operator $T \in \mathcal{P}_q(E)$ and an arbitrary orthonormal basis
$\{e_i\}$ in the proof of Proposition 4(b) of `arXiv:2608.15823`.

1. **Disproof for every $1 \le q < \infty$ with $q \ne 2$ (`schatten_tail_identity_false`)**:
   Taking $u = \frac{1}{\sqrt{2}}(e_1 + e_2)$ and the rank-one orthogonal projection
   $T = \langle u, \,\cdot\, \rangle u$, we have $T \ge 0$, $T \in \mathcal{P}_q(\ell^2)$,
   $T(I - P_1) = T$, and $\|T(I - P_1)\|_q = 1$, whereas both the full sum and the $i \ge 1$ tail
   sum evaluate to $2^{1/q - 1/2} \ne 1$.
2. **Divergence of the right-hand series for $q = 1$ (`schatten_tail_series_diverges_one`)**:
   Taking the normalized harmonic vector $u_{\mathrm{harm}} = v / \|v\|$ with $v_0 = 0$ and
   $v_k = 1/k$ for $k \ge 1$, the positive trace-class projection
   $T_{\mathrm{harm}} = \langle u_{\mathrm{harm}}, \,\cdot\, \rangle u_{\mathrm{harm}}$ satisfies
   $T_{\mathrm{harm}}(I - P_1) = T_{\mathrm{harm}}$ and $\|T_{\mathrm{harm}}(I - P_1)\|_1 = 1$,
   while $\sum_i \|T_{\mathrm{harm}} e_i\|$ diverges both over $\mathbb{N}$ and over $i \ge 1$.

All results in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_15823

open scoped InnerProductSpace

/-! ### Canonical Separable Infinite-Dimensional Real Hilbert Space -/

/-- The canonical separable infinite-dimensional real Hilbert space `ℓ²(ℕ, ℝ)`. -/
abbrev RealL2 : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- The canonical countable orthonormal basis of `RealL2`. -/
def stdL2Basis : HilbertBasis ℕ ℝ RealL2 :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ RealL2)

/-- Definitional characterization of `stdL2Basis`. -/
theorem stdL2Basis_def :
    stdL2Basis = HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ RealL2) := by
  rfl

/-- The representation isometry of `stdL2Basis` is the identity on `RealL2`. -/
theorem stdL2Basis_repr :
    stdL2Basis.repr = LinearIsometryEquiv.refl ℝ RealL2 := by
  rw [stdL2Basis_def]

/-- Taking the inner product with `stdL2Basis i` extracts the `i`-th coordinate in `RealL2`. -/
@[simp]
theorem inner_stdL2Basis_left (i : ℕ) (x : RealL2) :
    ⟪stdL2Basis i, x⟫_ℝ = x i := by
  rw [← stdL2Basis.repr_apply_apply, stdL2Basis_repr]
  rfl

/-- Taking the inner product with `stdL2Basis i` on the right extracts the `i`-th coordinate. -/
@[simp]
theorem inner_stdL2Basis_right (x : RealL2) (i : ℕ) :
    ⟪x, stdL2Basis i⟫_ℝ = x i := by
  rw [real_inner_comm, inner_stdL2Basis_left]

/-- Each canonical basis vector of `RealL2` has norm `1`. -/
@[simp]
theorem norm_stdL2Basis (i : ℕ) : ‖stdL2Basis i‖ = 1 :=
  stdL2Basis.orthonormal.1 i

/-- Orthonormality relation for `stdL2Basis`. -/
theorem inner_stdL2Basis (i j : ℕ) :
    ⟪stdL2Basis i, stdL2Basis j⟫_ℝ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp stdL2Basis.orthonormal i j

/-- Coordinate evaluation of the canonical basis vector `stdL2Basis i`. -/
@[simp]
theorem stdL2Basis_apply (i j : ℕ) :
    stdL2Basis i j = if i = j then 1 else 0 := by
  rw [← inner_stdL2Basis_right, inner_stdL2Basis]

/-- `RealL2` is separable. -/
theorem separable_realL2 : TopologicalSpace.SeparableSpace RealL2 :=
  lp.separableSpace (by norm_num : (2 : ENNReal) ≠ ⊤)

/-- `RealL2` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_realL2 : ¬ FiniteDimensional ℝ RealL2 := by
  intro hfin
  have hli : LinearIndependent ℝ stdL2Basis := stdL2Basis.orthonormal.linearIndependent
  have hfinNat : Finite ℕ := LinearIndependent.finite hli
  exact not_finite ℕ

/-- The first basis projection `proj 1` maps `x` to `⟪e_0, x⟫ • e_0`. -/
theorem proj_one_apply (x : RealL2) :
    stdL2Basis.toSchauderBasis.proj 1 x = ⟪stdL2Basis 0, x⟫_ℝ • stdL2Basis 0 := by
  rw [SchauderBasis.proj_apply]
  simp [HilbertBasis.toSchauderBasis]

/-! ### Private Helpers for Rank-One Projections -/

section RankOneHelpers

private def rankOneProj (u : RealL2) : RealL2 →L[ℝ] RealL2 :=
  (innerSL ℝ u).smulRight u

private theorem rankOneProj_apply (u x : RealL2) :
    rankOneProj u x = ⟪u, x⟫_ℝ • u := by
  simp [rankOneProj]

private theorem isSymmetric_rankOneProj (u : RealL2) :
    (rankOneProj u : RealL2 →ₗ[ℝ] RealL2).IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, rankOneProj_apply, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [real_inner_comm x u]
  ring

private theorem isSelfAdjoint_rankOneProj (u : RealL2) :
    IsSelfAdjoint (rankOneProj u) :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mpr (isSymmetric_rankOneProj u)

private theorem adjoint_rankOneProj (u : RealL2) :
    ContinuousLinearMap.adjoint (rankOneProj u) = rankOneProj u := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact isSelfAdjoint_rankOneProj u

private theorem inner_rankOneProj_nonneg (u x : RealL2) :
    0 ≤ ⟪x, rankOneProj u x⟫_ℝ := by
  rw [rankOneProj_apply, inner_smul_right, real_inner_comm x u]
  exact mul_self_nonneg ⟪x, u⟫_ℝ

private theorem isPositive_rankOneProj (u : RealL2) :
    (rankOneProj u).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨isSymmetric_rankOneProj u, fun x ↦ ?_⟩
  rw [real_inner_comm]
  exact inner_rankOneProj_nonneg u x

private theorem rankOneProj_nonneg (u : RealL2) :
    0 ≤ rankOneProj u :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_rankOneProj u)

private theorem gauge_schatten_rankOneProj (u : RealL2) (q : ℝ) (hq : 1 ≤ q) :
    (TauCeti.OperatorIdealFamily.schatten ℝ q hq).gauge (rankOneProj u) = ‖u‖ₑ * ‖u‖ₑ :=
  TauCeti.gauge_schatten_smulRight q hq u u

private theorem gauge_schatten_rankOneProj_of_norm_one {u : RealL2} (hu : ‖u‖ = 1)
    (q : ℝ) (hq : 1 ≤ q) :
    (TauCeti.OperatorIdealFamily.schatten ℝ q hq).gauge (rankOneProj u) = 1 := by
  rw [gauge_schatten_rankOneProj, ← ofReal_norm, hu, ENNReal.ofReal_one, one_mul]

private theorem isSchatten_rankOneProj (u : RealL2) (q : ℝ) (hq : 1 ≤ q) :
    TauCeti.IsSchatten q hq (rankOneProj u) := by
  refine TauCeti.OperatorGauge.mem_finiteSubmodule.mpr ?_
  rw [TauCeti.OperatorIdealFamily.operatorGauge_apply, gauge_schatten_rankOneProj]
  exact ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top

private theorem rankOneProj_comp_one_sub_proj_one {u : RealL2} (hu0 : u 0 = 0) :
    (rankOneProj u).comp (1 - stdL2Basis.toSchauderBasis.proj 1) = rankOneProj u := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, proj_one_apply,
    rankOneProj_apply, inner_sub_right, inner_smul_right, inner_stdL2Basis_right, hu0, mul_zero,
    sub_zero]

private theorem norm_rankOneProj_basis {u : RealL2} (hu : ‖u‖ = 1) (i : ℕ) :
    ‖rankOneProj u (stdL2Basis i)‖ = |u i| := by
  rw [rankOneProj_apply, norm_smul, Real.norm_eq_abs, hu, mul_one, inner_stdL2Basis_right]

end RankOneHelpers

/-! ### Counterexample 1: Failure of the Schatten Tail Identity for `q ≠ 2` -/

/-- The unit vector `(√2)⁻¹ • (e_1 + e_2)` in `RealL2`, orthogonal to `e_0`. -/
def diagUnitVec : RealL2 :=
  (Real.sqrt 2)⁻¹ • (stdL2Basis 1 + stdL2Basis 2)

/-- Definitional formula for `diagUnitVec`. -/
theorem diagUnitVec_def :
    diagUnitVec = (Real.sqrt 2)⁻¹ • (stdL2Basis 1 + stdL2Basis 2) := by
  rfl

/-- Coordinate evaluation of `diagUnitVec`. -/
@[simp]
theorem diagUnitVec_apply (i : ℕ) :
    diagUnitVec i =
      (Real.sqrt 2)⁻¹ *
        ((if (1 : ℕ) = i then (1 : ℝ) else 0) + if (2 : ℕ) = i then 1 else 0) := by
  rw [diagUnitVec_def, lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    stdL2Basis_apply, stdL2Basis_apply]

/-- `diagUnitVec` is a unit vector. -/
@[simp]
theorem norm_diagUnitVec : ‖diagUnitVec‖ = 1 := by
  have hsq : ‖stdL2Basis 1 + stdL2Basis 2‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, norm_stdL2Basis, norm_stdL2Basis, inner_stdL2Basis]
    norm_num
  have hnorm : ‖stdL2Basis 1 + stdL2Basis 2‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [diagUnitVec_def, norm_smul, Real.norm_eq_abs, hnorm,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
  exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))

/-- `diagUnitVec` vanishes at coordinate `0` (hence is orthogonal to `e_0`). -/
theorem diagUnitVec_zero : diagUnitVec 0 = 0 := by
  simp

/-- The rank-one orthogonal projection onto `span {diagUnitVec}`. -/
def diagRankOneOp : RealL2 →L[ℝ] RealL2 :=
  (innerSL ℝ diagUnitVec).smulRight diagUnitVec

/-- Definitional formula for `diagRankOneOp`. -/
theorem diagRankOneOp_def :
    diagRankOneOp = (innerSL ℝ diagUnitVec).smulRight diagUnitVec := by
  rfl

/-- Action of `diagRankOneOp` on a vector `x : RealL2`. -/
@[simp]
theorem diagRankOneOp_apply (x : RealL2) :
    diagRankOneOp x = ⟪diagUnitVec, x⟫_ℝ • diagUnitVec := by
  rw [diagRankOneOp_def]
  simp

/-- `diagRankOneOp` is self-adjoint. -/
theorem isSelfAdjoint_diagRankOneOp : IsSelfAdjoint diagRankOneOp :=
  isSelfAdjoint_rankOneProj diagUnitVec

/-- The Hilbert-space adjoint of `diagRankOneOp` equals itself. -/
theorem adjoint_diagRankOneOp :
    ContinuousLinearMap.adjoint diagRankOneOp = diagRankOneOp :=
  adjoint_rankOneProj diagUnitVec

/-- `diagRankOneOp` is a positive operator in the sense of `ContinuousLinearMap.IsPositive`. -/
theorem isPositive_diagRankOneOp : diagRankOneOp.IsPositive :=
  isPositive_rankOneProj diagUnitVec

/-- `diagRankOneOp` is nonnegative in the Loewner operator order. -/
theorem diagRankOneOp_nonneg : 0 ≤ diagRankOneOp :=
  rankOneProj_nonneg diagUnitVec

/-- The quadratic form of `diagRankOneOp` is everywhere nonnegative. -/
theorem inner_diagRankOneOp_nonneg (x : RealL2) : 0 ≤ ⟪x, diagRankOneOp x⟫_ℝ :=
  inner_rankOneProj_nonneg diagUnitVec x

/-- `diagRankOneOp` belongs to the Schatten `q`-class for every `q ≥ 1`. -/
theorem isSchatten_diagRankOneOp (q : ℝ) (hq : 1 ≤ q) :
    TauCeti.IsSchatten q hq diagRankOneOp :=
  isSchatten_rankOneProj diagUnitVec q hq

/-- Composing `diagRankOneOp` on the right with `1 - P₁` leaves it unchanged. -/
theorem diagRankOneOp_comp_one_sub_proj_one :
    diagRankOneOp.comp (1 - stdL2Basis.toSchauderBasis.proj 1) = diagRankOneOp :=
  rankOneProj_comp_one_sub_proj_one diagUnitVec_zero

/-- The Schatten `q`-norm of `diagRankOneOp ∘ (1 - P₁)` equals `1` for every `q ≥ 1`. -/
theorem schatten_norm_diagRankOneOp_tail (q : ℝ) (hq : 1 ≤ q) :
    ((TauCeti.OperatorIdealFamily.schatten ℝ q hq).gauge
      (diagRankOneOp.comp (1 - stdL2Basis.toSchauderBasis.proj 1))).toReal = 1 := by
  rw [diagRankOneOp_comp_one_sub_proj_one,
    show diagRankOneOp = rankOneProj diagUnitVec from rfl,
    gauge_schatten_rankOneProj_of_norm_one norm_diagUnitVec q hq, ENNReal.toReal_one]

private theorem norm_diagRankOneOp_basis (i : ℕ) :
    ‖diagRankOneOp (stdL2Basis i)‖ =
      if i = 1 ∨ i = 2 then (Real.sqrt 2)⁻¹ else 0 := by
  rw [show diagRankOneOp = rankOneProj diagUnitVec from rfl,
    norm_rankOneProj_basis norm_diagUnitVec i]
  by_cases h1 : i = 1
  · subst h1
    simp [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
  · by_cases h2 : i = 2
    · subst h2
      simp [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
    · have h1' : (1 : ℕ) ≠ i := Ne.symm h1
      have h2' : (2 : ℕ) ≠ i := Ne.symm h2
      simp [h1, h2, h1', h2']

private theorem two_mul_inv_sqrt_two_rpow (q : ℝ) (hq : 1 ≤ q) :
    (2 * (Real.sqrt 2)⁻¹ ^ q) ^ (1 / q) = (2 : ℝ) ^ (1 / q - 1 / 2) := by
  have hq0 : q ≠ 0 := by linarith
  have h2pos : (0 : ℝ) < 2 := by norm_num
  calc
    (2 * (Real.sqrt 2)⁻¹ ^ q) ^ (1 / q)
        = ((2 : ℝ) ^ (1 : ℝ) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ q) ^ (1 / q) := by
          rw [Real.rpow_one, Real.sqrt_eq_rpow, ← Real.rpow_neg h2pos.le]
    _ = ((2 : ℝ) ^ (1 + -(1 / 2 : ℝ) * q)) ^ (1 / q) := by
          rw [← Real.rpow_mul h2pos.le, ← Real.rpow_add h2pos]
    _ = (2 : ℝ) ^ ((1 + -(1 / 2 : ℝ) * q) * (1 / q)) := by
          rw [← Real.rpow_mul h2pos.le]
    _ = (2 : ℝ) ^ (1 / q - 1 / 2) := by
          congr 1
          field_simp
          ring

private theorem two_rpow_inv_sub_half_ne_one {q : ℝ} (hq : 1 ≤ q) (hq2 : q ≠ 2) :
    (1 : ℝ) ≠ (2 : ℝ) ^ (1 / q - 1 / 2) := by
  intro heq
  have hzero : (1 / q - 1 / 2 : ℝ) = 0 := by
    have h1 : (2 : ℝ) ^ (1 / q - 1 / 2) = (2 : ℝ) ^ (0 : ℝ) := by
      simpa [Real.rpow_zero] using heq.symm
    exact (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).mp h1
  have hq0 : q ≠ 0 := by linarith
  have : q = 2 := by
    field_simp at hzero
    linarith
  exact hq2 this

/-- The full basis `ℓ^q`-norm of `diagRankOneOp` equals `2^(1/q - 1/2)`. -/
theorem tsum_norm_diagRankOneOp_rpow (q : ℝ) (hq : 1 ≤ q) :
    (∑' i : ℕ, ‖diagRankOneOp (stdL2Basis i)‖ ^ q) ^ (1 / q) =
      (2 : ℝ) ^ (1 / q - 1 / 2) := by
  have hq0 : q ≠ 0 := by linarith
  have hsum :
      (∑' i : ℕ, ‖diagRankOneOp (stdL2Basis i)‖ ^ q) =
        ∑ i ∈ ({1, 2} : Finset ℕ), ‖diagRankOneOp (stdL2Basis i)‖ ^ q := by
    refine tsum_eq_sum fun i hi ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [norm_diagRankOneOp_basis, ite_eq_right_iff.mpr (by tauto), Real.zero_rpow hq0]
  rw [hsum, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), norm_diagRankOneOp_basis,
    norm_diagRankOneOp_basis]
  simp only [true_or, or_true, ↓reduceIte, ← two_mul]
  exact two_mul_inv_sqrt_two_rpow q hq

/-- The tail basis `ℓ^q`-norm (`i ≥ 1`) of `diagRankOneOp` also equals `2^(1/q - 1/2)`. -/
theorem tsum_tail_norm_diagRankOneOp_rpow (q : ℝ) (hq : 1 ≤ q) :
    (∑' i : {i : ℕ // 1 ≤ i}, ‖diagRankOneOp (stdL2Basis i.1)‖ ^ q) ^ (1 / q) =
      (2 : ℝ) ^ (1 / q - 1 / 2) := by
  have hq0 : q ≠ 0 := by linarith
  let s : Finset {i : ℕ // 1 ≤ i} := {⟨1, le_rfl⟩, ⟨2, by decide⟩}
  have hsum :
      (∑' i : {i : ℕ // 1 ≤ i}, ‖diagRankOneOp (stdL2Basis i.1)‖ ^ q) =
        ∑ i ∈ s, ‖diagRankOneOp (stdL2Basis i.1)‖ ^ q := by
    refine tsum_eq_sum fun i hi ↦ ?_
    have h12 : ¬ (i.1 = 1 ∨ i.1 = 2) := by
      simp only [s, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hi
      exact hi
    rw [norm_diagRankOneOp_basis, ite_eq_right_iff.mpr fun h ↦ (h12 h).elim, Real.zero_rpow hq0]
  rw [hsum, Finset.sum_pair (by decide : (⟨1, le_rfl⟩ : {i : ℕ // 1 ≤ i}) ≠ ⟨2, by decide⟩),
    norm_diagRankOneOp_basis, norm_diagRankOneOp_basis]
  simp only [true_or, or_true, ↓reduceIte, ← two_mul]
  exact two_mul_inv_sqrt_two_rpow q hq

/-- For every `1 ≤ q < ∞` with `q ≠ 2`, there is a positive self-adjoint Schatten `q`-class
operator on `RealL2` whose Schatten `q`-norm after right-composition with `1 - P₁` disagrees with
both the tail (`i ≥ 1`) and full (`i ≥ 0`) basis `ℓ^q`-norms of `T e_i`. -/
theorem schatten_tail_identity_false {q : ℝ} (hq : 1 ≤ q) (hq2 : q ≠ 2) :
    ∃ (T : RealL2 →L[ℝ] RealL2),
      ContinuousLinearMap.adjoint T = T ∧
      (∀ x : RealL2, 0 ≤ ⟪x, T x⟫_ℝ) ∧
      TauCeti.IsSchatten q hq T ∧
      ((TauCeti.OperatorIdealFamily.schatten ℝ q hq).gauge
        (T.comp (1 - stdL2Basis.toSchauderBasis.proj 1))).toReal ≠
        (∑' i : {i : ℕ // 1 ≤ i}, ‖T (stdL2Basis i.1)‖ ^ q) ^ (1 / q) ∧
      ((TauCeti.OperatorIdealFamily.schatten ℝ q hq).gauge
        (T.comp (1 - stdL2Basis.toSchauderBasis.proj 1))).toReal ≠
        (∑' i : ℕ, ‖T (stdL2Basis i)‖ ^ q) ^ (1 / q) := by
  refine ⟨diagRankOneOp, adjoint_diagRankOneOp, inner_diagRankOneOp_nonneg,
    isSchatten_diagRankOneOp q hq, ?_, ?_⟩
  · rw [schatten_norm_diagRankOneOp_tail q hq, tsum_tail_norm_diagRankOneOp_rpow q hq]
    exact two_rpow_inv_sub_half_ne_one hq hq2
  · rw [schatten_norm_diagRankOneOp_tail q hq, tsum_norm_diagRankOneOp_rpow q hq]
    exact two_rpow_inv_sub_half_ne_one hq hq2

/-! ### Counterexample 2: Divergence of the Basis Series for `q = 1` -/

/-- The harmonic sequence vanishing at `0` and taking value `n⁻¹` for `n ≥ 1`. -/
def harmonicSeq (n : ℕ) : ℝ :=
  if n = 0 then 0 else (n : ℝ)⁻¹

/-- Definitional characterization of `harmonicSeq`. -/
theorem harmonicSeq_def :
    harmonicSeq = fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (n : ℝ)⁻¹ := by
  rfl

/-- Evaluation of `harmonicSeq` at `0`. -/
@[simp]
theorem harmonicSeq_zero : harmonicSeq 0 = 0 := by
  simp [harmonicSeq_def]

/-- Evaluation of `harmonicSeq` at positive indices. -/
@[simp]
theorem harmonicSeq_succ (k : ℕ) : harmonicSeq (k + 1) = ((k + 1 : ℕ) : ℝ)⁻¹ := by
  simp [harmonicSeq_def]

private theorem harmonicSeq_nonneg (n : ℕ) : 0 ≤ harmonicSeq n := by
  rw [harmonicSeq_def]
  dsimp only
  split_ifs <;> positivity

private theorem memℓp_harmonicSeq : Memℓp harmonicSeq 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal), ENNReal.toReal_ofNat]
  refine (summable_nat_add_iff 1).1 ?_
  have hsum : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.mpr (by norm_num))
  refine hsum.congr fun k ↦ ?_
  rw [harmonicSeq_succ, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
    Real.rpow_two, inv_pow]

/-- The harmonic vector in `RealL2` with coordinates `0, 1, 1/2, 1/3, …`. -/
def harmonicVec : RealL2 :=
  ⟨harmonicSeq, memℓp_harmonicSeq⟩

/-- Coordinate evaluation of `harmonicVec`. -/
@[simp]
theorem harmonicVec_apply (n : ℕ) : harmonicVec n = harmonicSeq n := by
  rfl

/-- `harmonicVec` is nonzero. -/
theorem harmonicVec_ne_zero : harmonicVec ≠ 0 := by
  intro h
  have h1 : harmonicVec 1 = 0 := by simp [h]
  simp at h1

/-- The normalized harmonic unit vector in `RealL2`, orthogonal to `e_0`. -/
def harmonicUnitVec : RealL2 :=
  ‖harmonicVec‖⁻¹ • harmonicVec

/-- Definitional formula for `harmonicUnitVec`. -/
theorem harmonicUnitVec_def :
    harmonicUnitVec = ‖harmonicVec‖⁻¹ • harmonicVec := by
  rfl

/-- Coordinate evaluation of `harmonicUnitVec`. -/
@[simp]
theorem harmonicUnitVec_apply (n : ℕ) :
    harmonicUnitVec n = ‖harmonicVec‖⁻¹ * harmonicSeq n := by
  rw [harmonicUnitVec_def, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, harmonicVec_apply]

/-- `harmonicUnitVec` is a unit vector. -/
@[simp]
theorem norm_harmonicUnitVec : ‖harmonicUnitVec‖ = 1 := by
  rw [harmonicUnitVec_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr harmonicVec_ne_zero)

/-- `harmonicUnitVec` vanishes at coordinate `0`. -/
theorem harmonicUnitVec_zero : harmonicUnitVec 0 = 0 := by
  simp

/-- The rank-one orthogonal projection onto `span {harmonicUnitVec}`. -/
def harmonicRankOneOp : RealL2 →L[ℝ] RealL2 :=
  (innerSL ℝ harmonicUnitVec).smulRight harmonicUnitVec

/-- Definitional formula for `harmonicRankOneOp`. -/
theorem harmonicRankOneOp_def :
    harmonicRankOneOp = (innerSL ℝ harmonicUnitVec).smulRight harmonicUnitVec := by
  rfl

/-- Action of `harmonicRankOneOp` on a vector `x : RealL2`. -/
@[simp]
theorem harmonicRankOneOp_apply (x : RealL2) :
    harmonicRankOneOp x = ⟪harmonicUnitVec, x⟫_ℝ • harmonicUnitVec := by
  rw [harmonicRankOneOp_def]
  simp

/-- `harmonicRankOneOp` is self-adjoint. -/
theorem isSelfAdjoint_harmonicRankOneOp : IsSelfAdjoint harmonicRankOneOp :=
  isSelfAdjoint_rankOneProj harmonicUnitVec

/-- The Hilbert-space adjoint of `harmonicRankOneOp` equals itself. -/
theorem adjoint_harmonicRankOneOp :
    ContinuousLinearMap.adjoint harmonicRankOneOp = harmonicRankOneOp :=
  adjoint_rankOneProj harmonicUnitVec

/-- `harmonicRankOneOp` is positive in the sense of `ContinuousLinearMap.IsPositive`. -/
theorem isPositive_harmonicRankOneOp : harmonicRankOneOp.IsPositive :=
  isPositive_rankOneProj harmonicUnitVec

/-- `harmonicRankOneOp` is nonnegative in the Loewner operator order. -/
theorem harmonicRankOneOp_nonneg : 0 ≤ harmonicRankOneOp :=
  rankOneProj_nonneg harmonicUnitVec

/-- The quadratic form of `harmonicRankOneOp` is everywhere nonnegative. -/
theorem inner_harmonicRankOneOp_nonneg (x : RealL2) : 0 ≤ ⟪x, harmonicRankOneOp x⟫_ℝ :=
  inner_rankOneProj_nonneg harmonicUnitVec x

/-- `harmonicRankOneOp` is trace-class (Schatten `1`-class). -/
theorem isSchatten_one_harmonicRankOneOp :
    TauCeti.IsSchatten 1 le_rfl harmonicRankOneOp :=
  isSchatten_rankOneProj harmonicUnitVec 1 le_rfl

/-- Composing `harmonicRankOneOp` on the right with `1 - P₁` leaves it unchanged. -/
theorem harmonicRankOneOp_comp_one_sub_proj_one :
    harmonicRankOneOp.comp (1 - stdL2Basis.toSchauderBasis.proj 1) = harmonicRankOneOp :=
  rankOneProj_comp_one_sub_proj_one harmonicUnitVec_zero

/-- The trace-class norm of `harmonicRankOneOp ∘ (1 - P₁)` equals `1`. -/
theorem schatten_one_norm_harmonicRankOneOp_tail :
    ((TauCeti.OperatorIdealFamily.schatten ℝ 1 le_rfl).gauge
      (harmonicRankOneOp.comp (1 - stdL2Basis.toSchauderBasis.proj 1))).toReal = 1 := by
  rw [harmonicRankOneOp_comp_one_sub_proj_one,
    show harmonicRankOneOp = rankOneProj harmonicUnitVec from rfl,
    gauge_schatten_rankOneProj_of_norm_one norm_harmonicUnitVec 1 le_rfl, ENNReal.toReal_one]

/-- Norm of `harmonicRankOneOp` applied to the `i`-th canonical basis vector. -/
theorem norm_harmonicRankOneOp_basis (i : ℕ) :
    ‖harmonicRankOneOp (stdL2Basis i)‖ = ‖harmonicVec‖⁻¹ * harmonicSeq i := by
  rw [show harmonicRankOneOp = rankOneProj harmonicUnitVec from rfl,
    norm_rankOneProj_basis norm_harmonicUnitVec i, harmonicUnitVec_apply,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (harmonicSeq_nonneg i))]

/-- Norm of `harmonicRankOneOp` applied to the `i`-th canonical basis vector for `i ≥ 1`. -/
theorem norm_harmonicRankOneOp_basis_pos {i : ℕ} (hi : 1 ≤ i) :
    ‖harmonicRankOneOp (stdL2Basis i)‖ = ‖harmonicVec‖⁻¹ * (i : ℝ)⁻¹ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [norm_harmonicRankOneOp_basis, harmonicSeq_succ]

/-- The full series `∑_i ‖harmonicRankOneOp e_i‖` diverges. -/
theorem not_summable_norm_harmonicRankOneOp_basis :
    ¬ Summable (fun i : ℕ ↦ ‖harmonicRankOneOp (stdL2Basis i)‖) := by
  intro hsum
  have hshift : Summable (fun k : ℕ ↦ ‖harmonicRankOneOp (stdL2Basis (k + 1))‖) :=
    (summable_nat_add_iff 1).2 hsum
  have hmul : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) := by
    have h := hshift.mul_left ‖harmonicVec‖
    refine h.congr fun k ↦ ?_
    rw [norm_harmonicRankOneOp_basis_pos (Nat.succ_pos k), ← mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr harmonicVec_ne_zero), one_mul]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 hmul)

/-- The tail series `∑_{i ≥ 1} ‖harmonicRankOneOp e_i‖` diverges. -/
theorem not_summable_tail_norm_harmonicRankOneOp_basis :
    ¬ Summable (fun i : {i : ℕ // 1 ≤ i} ↦ ‖harmonicRankOneOp (stdL2Basis i.1)‖) := by
  intro hsum
  let e : ℕ ≃ {i : ℕ // 1 ≤ i} :=
    { toFun := fun n ↦ ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n)⟩
      invFun := fun i ↦ i.1 - 1
      left_inv := fun n ↦ Nat.add_sub_cancel n 1
      right_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Nat.sub_add_cancel hi) }
  have hshift : Summable (fun n : ℕ ↦ ‖harmonicRankOneOp (stdL2Basis (n + 1))‖) :=
    e.summable_iff.mpr hsum
  exact not_summable_norm_harmonicRankOneOp_basis ((summable_nat_add_iff 1).mp hshift)

/-- For `q = 1`, there exists a positive self-adjoint trace-class operator on `RealL2` with
`T (1 - P₁) = T` and trace-class norm `1`, for which the basis series `∑_i ‖T e_i‖` diverges both
over `ℕ` and over `{i : ℕ // 1 ≤ i}`. -/
theorem schatten_tail_series_diverges_one :
    ∃ (T : RealL2 →L[ℝ] RealL2),
      ContinuousLinearMap.adjoint T = T ∧
      0 ≤ T ∧
      (∀ x : RealL2, 0 ≤ ⟪x, T x⟫_ℝ) ∧
      TauCeti.IsSchatten 1 le_rfl T ∧
      T.comp (1 - stdL2Basis.toSchauderBasis.proj 1) = T ∧
      ((TauCeti.OperatorIdealFamily.schatten ℝ 1 le_rfl).gauge
        (T.comp (1 - stdL2Basis.toSchauderBasis.proj 1))).toReal = 1 ∧
      ¬ Summable (fun i : ℕ ↦ ‖T (stdL2Basis i)‖) ∧
      ¬ Summable (fun i : {i : ℕ // 1 ≤ i} ↦ ‖T (stdL2Basis i.1)‖) :=
  ⟨harmonicRankOneOp, adjoint_harmonicRankOneOp, harmonicRankOneOp_nonneg,
    inner_harmonicRankOneOp_nonneg, isSchatten_one_harmonicRankOneOp,
    harmonicRankOneOp_comp_one_sub_proj_one, schatten_one_norm_harmonicRankOneOp_tail,
    not_summable_norm_harmonicRankOneOp_basis, not_summable_tail_norm_harmonicRankOneOp_basis⟩

end Papers.arxiv_2608_15823

end

end
