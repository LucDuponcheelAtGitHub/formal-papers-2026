module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziang Chen, Paata Ivanisvili, Jose Madrid,
   Haozhu Wang, "Carbery's inequality in the Schatten--von Neumann classes", arXiv:2606.04116v1,
   https://arxiv.org/abs/2606.04116v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04116.Defs

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Spectrum
import Papers.arxiv_2606_04116.PositiveApprox
import Papers.arxiv_2606_04116.PositiveDilation
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Modulus

/-!
# Carbery's Inequality in the Schatten--von Neumann Classes

Complete formalization of the main results of Chen, Ivanisvili, Madrid, and Wang,
*Carbery's inequality in the Schatten--von Neumann classes* (`arXiv:2606.04116`):
- **Theorem 1.1 (`\label{mainthm}`)**: sharp sharpened triangle inequality in $S_p(\mathcal{H})$
  for all $p \ge 2$ and arbitrary (not necessarily positive or self-adjoint) operators, proved
  via the $2 \times 2$ positive dilation reduction (Subsection 2.3).
- **Remark 1.2**: Schur-norm comparison corollary with $\|(\alpha_{ij})\|_1^{1/p'}$.
- **Remark 1.3**: optimality of the exponent $p'$ for every $p \ge 2$.
- **Section 2.4.1 (`\label{count1}`)**: extension to countable families $(T_j)_{j \ge 0}$ in
  $S_p(\mathcal{H})$ ($2 \le p$).
- **Non-vacuity witnesses**: explicit non-self-adjoint, non-commuting operators on
  $\ell^2(\mathbb{N}; \mathbb{C})$ with non-trivial almost-orthogonality coefficients
  $0 < \alpha_{ij} < 1$.

## Main declarations

- `Papers.«arxiv-2606.04116».carbery_schatten_sum_le`
- `Papers.«arxiv-2606.04116».carbery_schatten_fin_sum_le`
- `Papers.«arxiv-2606.04116».carbery_schatten_sum_le_schur`
- `Papers.«arxiv-2606.04116».carbery_schatten_fin_sum_le_schur`
- `Papers.«arxiv-2606.04116».exists_carbery_exponent_counterexample`
- `Papers.«arxiv-2606.04116».RepresentsL2Matrix`
- `Papers.«arxiv-2606.04116».summable_of_isCarberyOrthogonal_nat`
- `Papers.«arxiv-2606.04116».carbery_schatten_tsum_le`
- `Papers.«arxiv-2606.04116».exists_nontrivial_carbery_noncommuting_witness`

## Source correspondence

- `SchatennG.tex`, Theorem 1.1 (`\label{mainthm}`, lines 107--115)
  and Subsection 2.3 (`\label{subsec:general}`, lines 347--496): `carbery_schatten_sum_le`,
  `carbery_schatten_fin_sum_le`.
- `SchatennG.tex`, Remark 1.2 (lines 118--127):
  `carbery_schatten_sum_le_schur`, `carbery_schatten_fin_sum_le_schur`.
- `SchatennG.tex`, Remark 1.3 (lines 129--132):
  `exists_carbery_exponent_counterexample`.
- `SchatennG.tex`, Section 2.4.1 (`\label{count1}`, lines 498--533):
  `RepresentsL2Matrix`, `summable_of_isCarberyOrthogonal_nat`, `carbery_schatten_tsum_le`.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_04116

open scoped BigOperators ENNReal NNReal InnerProduct InnerProductSpace ComplexOrder Matrix
open InnerProductSpace (rankOne rankOne_apply)

section MainTheorem

private lemma toContinuousLinearMap_sum_positiveDilationSchatten {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {p : ℝ} (hp1 : 1 ≤ p)
    (T : ι → TauCeti.SchattenEnd ℂ H p hp1) :
    (∑ j, positiveDilationSchatten hp1 (T j)).toContinuousLinearMap =
      block2x2 (∑ j, ((T j).toContinuousLinearMap†).modulus)
        (∑ j, (T j).toContinuousLinearMap)
        ((∑ j, (T j).toContinuousLinearMap)†)
        (∑ j, (T j).toContinuousLinearMap.modulus) := by
  have h1 : (∑ j, positiveDilationSchatten hp1 (T j)).toContinuousLinearMap =
      ∑ j, (positiveDilationSchatten hp1 (T j)).toContinuousLinearMap := by
    simpa only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
      map_sum (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _)
        (fun j ↦ positiveDilationSchatten hp1 (T j)) Finset.univ
  rw [h1]
  simp only [toContinuousLinearMap_positiveDilationSchatten]
  rw [positiveDilation_sum, map_sum]

private lemma two_mul_norm_sum_le_norm_sum_positiveDilation {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : ℝ} (hp1 : 1 ≤ p) (T : ι → TauCeti.SchattenEnd ℂ H p hp1)
    (P : ι → TauCeti.SchattenEnd ℂ (WithLp 2 (H × H)) p hp1)
    (hP_eq : ∀ j, P j = positiveDilationSchatten hp1 (T j)) :
    2 * ‖∑ j, T j‖ ≤ ‖∑ j, P j‖ := by
  have hP_pos : ∀ j, (P j).toContinuousLinearMap.IsPositive := fun j ↦ by
    rw [hP_eq j, toContinuousLinearMap_positiveDilationSchatten]
    exact isPositive_positiveDilation (T j).toContinuousLinearMap
  have hsum_clm : (∑ j, T j).toContinuousLinearMap = ∑ j, (T j).toContinuousLinearMap := by
    simpa only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
      map_sum (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _) T Finset.univ
  set A : H →L[ℂ] H := ∑ j, ((T j).toContinuousLinearMap†).modulus
  set B : H →L[ℂ] H := ∑ j, (T j).toContinuousLinearMap
  set C : H →L[ℂ] H := ∑ j, (T j).toContinuousLinearMap.modulus
  have hsumP_clm : (∑ j, P j).toContinuousLinearMap = block2x2 A B (B†) C := by
    have hPe : P = fun j ↦ positiveDilationSchatten hp1 (T j) := funext hP_eq
    rw [hPe]; exact toContinuousLinearMap_sum_positiveDilationSchatten hp1 T
  have hsumP_pos : (∑ j, P j).toContinuousLinearMap.IsPositive := by
    have hsum_eq : (∑ j, P j).toContinuousLinearMap = ∑ j, (P j).toContinuousLinearMap := by
      simpa only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
        map_sum (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _) P Finset.univ
    rw [hsum_eq]
    exact Finset.sum_induction (fun j ↦ (P j).toContinuousLinearMap) (fun X ↦ X.IsPositive)
      (fun _ _ hX hY ↦ hX.add hY) ContinuousLinearMap.isPositive_zero (fun j _ ↦ hP_pos j)
  rw [hsumP_clm] at hsumP_pos
  have hoff_gauge := offDiag_schatten_le A B C hsumP_pos hp1
  have hgaugeP : (TauCeti.OperatorIdealFamily.schatten ℂ p hp1).gauge
      (∑ j, P j).toContinuousLinearMap =
      (TauCeti.OperatorIdealFamily.schatten ℂ p hp1).gauge (block2x2 A B (B†) C) :=
    congrArg _ hsumP_clm
  have hgaugeT : (TauCeti.OperatorIdealFamily.schatten ℂ p hp1).gauge
      (∑ j, T j).toContinuousLinearMap =
      (TauCeti.OperatorIdealFamily.schatten ℂ p hp1).gauge B :=
    congrArg _ hsum_clm
  rw [← hgaugeT, ← hgaugeP] at hoff_gauge
  have hsumP_lt : (TauCeti.OperatorIdealFamily.schatten ℂ p hp1).gauge
      (∑ j, P j).toContinuousLinearMap ≠ ∞ := by
    have hlt := TauCeti.OperatorGauge.mem_finiteSubmodule.mp (∑ j, P j).mem_finiteSubmodule
    simpa [TauCeti.OperatorIdealFamily.operatorGauge_apply] using hlt.ne
  have hnorm_sumT : ‖∑ j, T j‖ =
      ((TauCeti.OperatorIdealFamily.schatten ℂ p hp1).gauge
        (∑ j, T j).toContinuousLinearMap).toReal := by
    rw [TauCeti.SchattenSpace.norm_def]
  have hnorm_sumP : ‖∑ j, P j‖ =
      ((TauCeti.OperatorIdealFamily.schatten ℂ p hp1).gauge
        (∑ j, P j).toContinuousLinearMap).toReal := by
    rw [TauCeti.SchattenSpace.norm_def]
  rw [hnorm_sumT, hnorm_sumP]
  have hmono := ENNReal.toReal_mono hsumP_lt hoff_gauge
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hmono

open scoped Matrix.Norms.L2Operator in
/-- **Theorem 1.1 (`\label{mainthm}`)**: for any finite family `T : ι → S_p(H)` (`2 ≤ p`) of
arbitrary bounded operators in the Schatten--von Neumann class `S_p(H)` and any symmetric matrix
`α : Matrix ι ι ℝ` with entries in `[0, 1]` satisfying Carbery's almost-orthogonality bounds,
`‖∑ j, T j‖_{S_p} ≤ ‖(α_{ij}^{p'})‖_{ℓ_2 → ℓ_2}^{1/p'} * (∑ j, ‖T j‖_{S_p}^p)^{1/p}`. -/
theorem carbery_schatten_sum_le {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : ℝ} (hp : 2 ≤ p) (T : ι → TauCeti.SchattenEnd ℂ H p (by linarith))
    {α : Matrix ι ι ℝ} (hα : IsCarberyOrthogonal hp T α) :
    ‖∑ j, T j‖ ≤ ‖alphaPowMatrix α p.conjExponent‖ ^ (1 / p.conjExponent) *
      (∑ j, ‖T j‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨P, hP_eq⟩ : ∃ P : ι → TauCeti.SchattenEnd ℂ (WithLp 2 (H × H)) p hp1,
      ∀ j, P j = positiveDilationSchatten hp1 (T j) := ⟨_, fun _ ↦ rfl⟩
  have hP_pos : ∀ j, (P j).toContinuousLinearMap.IsPositive := fun j ↦ by
    rw [hP_eq j, toContinuousLinearMap_positiveDilationSchatten]
    exact isPositive_positiveDilation (T j).toContinuousLinearMap
  have hP_orth : IsCarberyOrthogonal hp P α := by
    have hPe : P = fun j ↦ positiveDilationSchatten hp1 (T j) := funext hP_eq
    rw [hPe]; exact isCarberyOrthogonal_positiveDilation hp hα
  have hP_bound := carbery_schatten_of_isPositive hp P hP_pos hP_orth
  have hoff := two_mul_norm_sum_le_norm_sum_positiveDilation hp1 T P hP_eq
  have hP_norm : ∀ j, ‖P j‖ = 2 * ‖T j‖ := fun j ↦ by
    rw [hP_eq j, norm_positiveDilationSchatten]
  have hP_rhs : (∑ j, ‖P j‖ ^ p) ^ (1 / p) = 2 * (∑ j, ‖T j‖ ^ p) ^ (1 / p) := by
    simp_rw [hP_norm, Real.mul_rpow zero_le_two (norm_nonneg _)]
    rw [← Finset.mul_sum, Real.mul_rpow (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
      ← Real.rpow_mul zero_le_two, mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [hP_rhs] at hP_bound
  linarith

open scoped Matrix.Norms.L2Operator in
/-- **Theorem 1.1 (`\label{mainthm}`, finite-tuple form)**: for `N` operators
`T : Fin N → S_p(H)` (`2 ≤ p`) and symmetric `α : Matrix (Fin N) (Fin N) ℝ` with entries in
`[0, 1]` satisfying `IsCarberyOrthogonal hp T α`,
`‖∑ j, T j‖_{S_p} ≤ ‖(α_{ij}^{p'})‖_2^{1/p'} * (∑ j, ‖T j‖_{S_p}^p)^{1/p}`. -/
theorem carbery_schatten_fin_sum_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : ℕ) {p : ℝ} (hp : 2 ≤ p)
    (T : Fin N → TauCeti.SchattenEnd ℂ H p (by linarith))
    {α : Matrix (Fin N) (Fin N) ℝ} (hα : IsCarberyOrthogonal hp T α) :
    ‖∑ j, T j‖ ≤ ‖alphaPowMatrix α p.conjExponent‖ ^ (1 / p.conjExponent) *
      (∑ j, ‖T j‖ ^ p) ^ (1 / p) :=
  carbery_schatten_sum_le hp T hα

open scoped Matrix.Norms.L2Operator in
/-- **Remark 1.2 (Schur-norm corollary)**: combining Theorem 1.1 with the matrix norm bound
`‖(α_{ij}^{p'})‖_2 ≤ ‖(α_{ij}^{p'})‖_1 ≤ ‖(α_{ij})‖_1` recovers and extends Carbery's
even-integer Schur bound to all real `p ≥ 2`. -/
theorem carbery_schatten_sum_le_schur {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : ℝ} (hp : 2 ≤ p) (T : ι → TauCeti.SchattenEnd ℂ H p (by linarith))
    {α : Matrix ι ι ℝ} (hα : IsCarberyOrthogonal hp T α) :
    ‖∑ j, T j‖ ≤ (Matrix.maxColL1Norm α) ^ (1 / p.conjExponent) *
      (∑ j, ‖T j‖ ^ p) ^ (1 / p) := by
  classical
  have hp'0 : 0 < p.conjExponent := by linarith [one_lt_conjExponent_of_two_le hp]
  have hsum_nn : 0 ≤ (∑ j, ‖T j‖ ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _
  exact (carbery_schatten_sum_le hp T hα).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (norm_nonneg (alphaPowMatrix α p.conjExponent))
      (l2_opNorm_alphaPowMatrix_conjExponent_le_maxColL1Norm hα.isSymm hα.mem_Icc hp)
      (one_div_nonneg.mpr hp'0.le)) hsum_nn)

/-- **Remark 1.2 (Schur-norm corollary, finite-tuple form)**. -/
theorem carbery_schatten_fin_sum_le_schur {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : ℕ) {p : ℝ} (hp : 2 ≤ p)
    (T : Fin N → TauCeti.SchattenEnd ℂ H p (by linarith))
    {α : Matrix (Fin N) (Fin N) ℝ} (hα : IsCarberyOrthogonal hp T α) :
    ‖∑ j, T j‖ ≤ (Matrix.maxColL1Norm α) ^ (1 / p.conjExponent) *
      (∑ j, ‖T j‖ ^ p) ^ (1 / p) :=
  carbery_schatten_sum_le_schur hp T hα

end MainTheorem

section RankOneHelpers

private lemma adjoint_rankOne_clm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u v : H) :
    ContinuousLinearMap.adjoint (rankOne ℂ u v) = rankOne ℂ v u := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, rankOne_apply, rankOne_apply,
    inner_smul_left, inner_smul_right]
  exact (mul_comm ⟪v, y⟫_ℂ ⟪x, u⟫_ℂ).trans
    (congrArg (· * ⟪v, y⟫_ℂ) (inner_conj_symm x u).symm)

private lemma innerSL_smulRight_eq_rankOne {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u v : H) :
    (innerSL ℂ u).smulRight v = rankOne ℂ v u := rfl

end RankOneHelpers

section ExponentOptimality

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_allOnes_finTwo :
    ‖(Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ))‖ = 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)
  have hle : ‖M‖ ≤ 2 := by
    have hsym : M.IsSymm := by ext i j; rfl
    refine (Matrix.l2_opNorm_le_maxRowL1_of_isSymm hsym).trans ?_
    exact (Matrix.maxRowL1Norm_le_iff M).mpr ⟨zero_le_two, fun i ↦ by
      rw [Matrix.rowL1Norm_def, Fin.sum_univ_two]; norm_num [M]⟩
  have hge : 2 ≤ ‖M‖ := by
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ : Fin 2 ↦ (Real.sqrt 2)⁻¹
    have hu_norm : ‖u‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      dsimp only [u]
      simp only [Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt zero_le_two]
      norm_num
    have hMu : M.toEuclideanLin u = WithLp.toLp 2 fun _ : Fin 2 ↦ 2 * (Real.sqrt 2)⁻¹ := by
      ext i
      change ∑ j : Fin 2, M i j * (Real.sqrt 2)⁻¹ = 2 * (Real.sqrt 2)⁻¹
      simp only [Fin.sum_univ_two, M, Matrix.of_apply, one_mul]
      ring
    have hMu_norm : ‖M.toEuclideanLin u‖ = 2 := by
      rw [hMu, ← sq_eq_sq₀ (norm_nonneg _) zero_le_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt zero_le_two]
      norm_num
    rw [Matrix.l2_opNorm_def]
    have hbound := M.toEuclideanLin.toContinuousLinearMap.le_opNorm u
    change ‖M.toEuclideanLin u‖ ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ * ‖u‖ at hbound
    rw [hu_norm, mul_one, hMu_norm] at hbound
    exact hbound
  exact le_antisymm hle hge

open scoped Matrix.Norms.L2Operator in
/-- **Remark 1.3 (Optimality of exponent `p'`)**: for every `p ≥ 2` and every `q > p'`, no
estimate of the form `‖∑_j T_j‖_{S_p} ≤ ‖(α_{ij}^q)‖_2^{1/q} (∑_j ‖T_j‖_{S_p}^p)^{1/p}` holds in
general on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem exists_carbery_exponent_counterexample {p : ℝ} (hp : 2 ≤ p)
    {q : ℝ} (hq : p.conjExponent < q) :
    ∃ (N : ℕ) (_ : 2 ≤ N)
      (T : Fin N → TauCeti.SchattenEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2) p (by linarith))
      (α : Matrix (Fin N) (Fin N) ℝ),
      IsCarberyOrthogonal hp T α ∧
      ‖alphaPowMatrix α q‖ ^ (1 / q) * (∑ j, ‖T j‖ ^ p) ^ (1 / p) < ‖∑ j, T j‖ := by
  have hp0 : 0 < p := by linarith
  have hp'0 : 0 < p.conjExponent := by linarith [one_lt_conjExponent_of_two_le hp]
  have hq0 : 0 < q := hp'0.trans hq
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single]
  let P₀ : TauCeti.SchattenEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2) p (by linarith) :=
    TauCeti.SchattenSpace.rankOne p (by linarith) e₀ e₀
  have hP₀_norm : ‖P₀‖ = 1 := by
    rw [TauCeti.SchattenSpace.norm_rankOne, he₀, mul_one]
  have hP₀_adj : P₀.adjoint = P₀ := by
    ext1; rw [TauCeti.SchattenSpace.toContinuousLinearMap_adjoint,
      TauCeti.SchattenSpace.toContinuousLinearMap_rankOne,
      innerSL_smulRight_eq_rankOne, adjoint_rankOne_clm]
  have hP₀_comp : compSchattenHalf hp P₀ P₀ =
      TauCeti.SchattenSpace.rankOne (p / 2) (by linarith) e₀ e₀ := by
    ext1
    rw [toContinuousLinearMap_compSchattenHalf,
      TauCeti.SchattenSpace.toContinuousLinearMap_rankOne,
      TauCeti.SchattenSpace.toContinuousLinearMap_rankOne,
      innerSL_smulRight_eq_rankOne]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, rankOne_apply, inner_smul_right,
      inner_self_eq_norm_sq_to_K, he₀]
    norm_num
  let T : Fin 2 → TauCeti.SchattenEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2) p (by linarith) := fun _ ↦ P₀
  let α : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  refine ⟨2, le_rfl, T, α, ?_, ?_⟩
  · rw [isCarberyOrthogonal_iff]
    refine ⟨by ext i j; rfl, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
    · dsimp only [T]
      rw [hP₀_adj, hP₀_comp, TauCeti.SchattenSpace.norm_rankOne, he₀, hP₀_norm]
      simp only [α, Matrix.of_apply]; norm_num
    · dsimp only [T]
      rw [hP₀_adj, hP₀_comp, TauCeti.SchattenSpace.norm_rankOne, he₀, hP₀_norm]
      simp only [α, Matrix.of_apply]; norm_num
  · have hsum_lhs : ‖∑ j : Fin 2, T j‖ = 2 := by
      rw [Fin.sum_univ_two]; dsimp only [T]; rw [← two_smul ℂ P₀, norm_smul, Complex.norm_ofNat,
        hP₀_norm, mul_one]
    have hsum_rhs : (∑ j : Fin 2, ‖T j‖ ^ p) ^ (1 / p) = (2 : ℝ) ^ (1 / p) := by
      rw [Fin.sum_univ_two]; simp only [T, hP₀_norm, Real.one_rpow]; norm_num
    have hαq : alphaPowMatrix α q = Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ) := by
      ext i j; simp [alphaPowMatrix_apply, α]
    rw [hsum_lhs, hsum_rhs, hαq, l2_opNorm_allOnes_finTwo,
      ← Real.rpow_add zero_lt_two]
    have hconj := Real.HolderConjugate.conjExponent (by linarith : 1 < p)
    have hinv_add : 1 / p + 1 / p.conjExponent = 1 := by
      simpa only [one_div] using hconj.inv_add_inv_eq_one
    have hq_lt : 1 / q < 1 / p.conjExponent := one_div_lt_one_div_of_lt hp'0 hq
    calc (2 : ℝ) ^ (1 / q + 1 / p) < (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      _ = 2 := Real.rpow_one 2

end ExponentOptimality

section CountableFamily

/-- `A_op : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2` represents the infinite real
matrix `M : Matrix ℕ ℕ ℝ` in the standard orthonormal basis `{lp.single 2 j 1}` of `ℓ_2(ℕ)`. -/
def RepresentsL2Matrix (A_op : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
    (M : Matrix ℕ ℕ ℝ) : Prop :=
  ∀ i j : ℕ, (A_op (lp.single 2 j 1)) i = M i j

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_submatrix_le_of_representsL2Matrix
    {A_op : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2} {M : Matrix ℕ ℕ ℝ}
    (hrep : RepresentsL2Matrix A_op M) {k : ℕ} (f : Fin k ↪ ℕ) :
    ‖M.submatrix f f‖ ≤ ‖A_op‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A_op) fun v ↦ ?_
  let emb : lp (fun _ : ℕ ↦ ℝ) 2 := ∑ r : Fin k, (v.ofLp r) • lp.single 2 (f r) 1
  have hemb_coord (n : ℕ) :
      emb n = if h : ∃ r : Fin k, f r = n then v.ofLp (Classical.choose h) else 0 := by
    simp only [emb, lp.coeFn_sum, lp.coeFn_smul, lp.single_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    split_ifs with hex
    · rcases hex with ⟨r₀, hr₀⟩
      have hch : Classical.choose (⟨r₀, hr₀⟩ : ∃ r : Fin k, f r = n) = r₀ :=
        f.injective ((Classical.choose_spec (⟨r₀, hr₀⟩ : ∃ r : Fin k, f r = n)).trans hr₀.symm)
      rw [hch, Finset.sum_eq_single r₀]
      · rw [hr₀, Pi.single_eq_same, mul_one]
      · intro r _ hr
        rw [Pi.single_eq_of_ne (fun h : n = f r ↦ hr (f.injective (h.symm.trans hr₀.symm))),
          mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ r₀) hnot
    · exact Finset.sum_eq_zero fun r _ ↦ by
        rw [Pi.single_eq_of_ne (fun h : n = f r ↦ hex ⟨r, h.symm⟩), mul_zero]
  have hemb_sq : ‖emb‖ ^ 2 = ∑' n : ℕ, ‖emb n‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat] using lp.norm_rpow_eq_tsum (by norm_num) emb
  have hemb_norm : ‖emb‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hemb_sq, EuclideanSpace.norm_sq_eq]
    have hzero : ∀ n ∉ Finset.univ.image f, ‖emb n‖ ^ 2 = 0 := by
      intro n hn
      rw [Real.norm_eq_abs, sq_abs, hemb_coord, dite_eq_right]
      · simp
      · rintro ⟨r, rfl⟩
        exact hn (Finset.mem_image_of_mem f (Finset.mem_univ r))
    rw [tsum_eq_sum hzero, Finset.sum_image (fun _ _ _ _ h ↦ f.injective h)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [hemb_coord]
    have hex : ∃ s : Fin k, f s = f r := ⟨r, rfl⟩
    rw [dite_eq_left hex, f.injective (Classical.choose_spec hex)]
  let proj : lp (fun _ : ℕ ↦ ℝ) 2 → EuclideanSpace ℝ (Fin k) :=
    fun w ↦ WithLp.toLp 2 fun s : Fin k ↦ w (f s)
  have hproj_norm (w : lp (fun _ : ℕ ↦ ℝ) 2) : ‖proj w‖ ≤ ‖w‖ := by
    have hw_sq : ‖w‖ ^ 2 = ∑' n : ℕ, ‖w n‖ ^ 2 := by
      simpa [ENNReal.toReal_ofNat] using lp.norm_rpow_eq_tsum (by norm_num) w
    have hproj_sq : ∑ i : Fin k, ‖(proj w).ofLp i‖ ^ 2 = ∑ i ∈ Finset.univ.image f, (w i) ^ 2 := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ f.injective h)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [proj]
      simp [Real.norm_eq_abs, sq_abs]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, hproj_sq, hw_sq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    have hsumm_w : Summable fun n : ℕ ↦ (w n) ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using (lp.memℓp w).summable (by norm_num)
    exact hsumm_w.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  have hproj_eq : (M.submatrix f f).toEuclideanLin v = proj (A_op emb) := by
    ext s
    change ∑ r : Fin k, M (f s) (f r) * v.ofLp r = (A_op emb) (f s)
    simp only [emb, map_sum, map_smul, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hrep, mul_comm]
  calc ‖(M.submatrix f f).toEuclideanLin.toContinuousLinearMap v‖
      = ‖proj (A_op emb)‖ := by change ‖(M.submatrix f f).toEuclideanLin v‖ = _; rw [hproj_eq]
    _ ≤ ‖A_op emb‖ := hproj_norm _
    _ ≤ ‖A_op‖ * ‖emb‖ := A_op.le_opNorm emb
    _ = ‖A_op‖ * ‖v‖ := by rw [hemb_norm]

open scoped Matrix.Norms.L2Operator in
private lemma interval_bound_of_representsL2Matrix {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {p : ℝ} (hp : 2 ≤ p)
    (T : ℕ → TauCeti.SchattenEnd ℂ H p (by linarith))
    {α : Matrix ℕ ℕ ℝ} (hα : IsCarberyOrthogonal hp T α)
    {A_op : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2}
    (hA : RepresentsL2Matrix A_op (alphaPowMatrix α p.conjExponent))
    {m n : ℕ} (hmn : m ≤ n) :
    ‖∑ j ∈ Finset.Ico m n, T j‖ ≤
      ‖A_op‖ ^ (1 / p.conjExponent) * (∑ j ∈ Finset.Ico m n, ‖T j‖ ^ p) ^ (1 / p) := by
  have hp'0 : 0 < p.conjExponent := by linarith [one_lt_conjExponent_of_two_le hp]
  let f : Fin (n - m) ↪ ℕ := ⟨fun r ↦ m + r.1, fun _ _ h ↦ Fin.ext (by dsimp only at h; omega)⟩
  have hsum_eq : ∑ j ∈ Finset.Ico m n, T j = ∑ r : Fin (n - m), T (f r) := by
    rw [← Finset.sum_image (fun _ _ _ _ h ↦ f.injective h)]
    congr 1; ext x
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hm, hn⟩ ↦ ⟨⟨x - m, by omega⟩, ?_⟩, fun ⟨r, hr⟩ ↦ ?_⟩
    · change m + (x - m) = x; omega
    · change m + r.1 = x at hr; exact ⟨by omega, by omega⟩
  have hsum_norm_eq : ∑ j ∈ Finset.Ico m n, ‖T j‖ ^ p = ∑ r : Fin (n - m), ‖T (f r)‖ ^ p := by
    rw [← Finset.sum_image (f := fun j ↦ ‖T j‖ ^ p) (fun _ _ _ _ h ↦ f.injective h)]
    congr 1; ext x
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hm, hn⟩ ↦ ⟨⟨x - m, by omega⟩, ?_⟩, fun ⟨r, hr⟩ ↦ ?_⟩
    · change m + (x - m) = x; omega
    · change m + r.1 = x at hr; exact ⟨by omega, by omega⟩
  have hsubmat : alphaPowMatrix (α.submatrix f f) p.conjExponent =
      (alphaPowMatrix α p.conjExponent).submatrix f f := by
    ext r s; simp [alphaPowMatrix_apply]
  have hfin_bd := carbery_schatten_sum_le hp (T ∘ f) (hα.comp_embedding f)
  rw [hsum_eq, hsum_norm_eq]
  refine hfin_bd.trans (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _))
  rw [hsubmat]
  exact Real.rpow_le_rpow (norm_nonneg ((alphaPowMatrix α p.conjExponent).submatrix f f))
    (l2_opNorm_submatrix_le_of_representsL2Matrix hA f) (one_div_nonneg.mpr hp'0.le)

open scoped Matrix.Norms.L2Operator in
/-- **Section 2.4.1 (`\label{count1}`, summability)**: for `2 ≤ p`, if
`T : ℕ → S_p(H)` has `Summable (fun j ↦ ‖T j‖ ^ p)`, `IsCarberyOrthogonal hp T α`, and
`alphaPowMatrix α p.conjExponent` represents a bounded operator `A_op` on `ℓ_2(ℕ)`, then
`∑' j, T j` converges unconditionally in `S_p(H)`. -/
theorem summable_of_isCarberyOrthogonal_nat {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {p : ℝ} (hp : 2 ≤ p)
    (T : ℕ → TauCeti.SchattenEnd ℂ H p (by linarith))
    (hT_summ : Summable fun j : ℕ ↦ ‖T j‖ ^ p)
    {α : Matrix ℕ ℕ ℝ} (hα : IsCarberyOrthogonal hp T α)
    {A_op : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2}
    (hA : RepresentsL2Matrix A_op (alphaPowMatrix α p.conjExponent)) :
    Summable T := by
  classical
  have hp0 : 0 < p := by linarith
  have hp'0 : 0 < p.conjExponent := by linarith [one_lt_conjExponent_of_two_le hp]
  rw [summable_iff_cauchySeq_finset, Metric.cauchySeq_iff]
  intro ε hε
  let C : ℝ := ‖A_op‖ ^ (1 / p.conjExponent) + 1
  have hC : 0 < C := by positivity
  have hδ : 0 < (ε / (2 * C)) ^ p := Real.rpow_pos_of_pos (by positivity) p
  obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.1 hT_summ.hasSum ((ε / (2 * C)) ^ p) hδ
  refine ⟨s₀, fun s hs t ht ↦ ?_⟩
  let N : ℕ := (s ∪ t ∪ s₀).sup id + 1
  have hs_sub : s ⊆ Finset.range N := fun x hx ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f := id)
      (Finset.mem_union_left _ (Finset.mem_union_left _ hx))))
  have ht_sub : t ⊆ Finset.range N := fun x hx ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f := id)
      (Finset.mem_union_left _ (Finset.mem_union_right _ hx))))
  have hs₀_sub : s₀ ⊆ Finset.range N := fun x hx ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_right _ hx)))
  have htail_bound : ∀ u : Finset ℕ, s₀ ⊆ u → u ⊆ Finset.range N →
      ‖∑ j ∈ Finset.range N, T j - ∑ j ∈ u, T j‖ < ε / 2 := by
    intro u hsu huN
    let diff := Finset.range N \ u
    have hdiff_sum : ∑ j ∈ Finset.range N, T j - ∑ j ∈ u, T j = ∑ j ∈ diff, T j :=
      (Finset.sum_sdiff_eq_sub huN).symm
    have hdiff_norm : ∑ j ∈ diff, ‖T j‖ ^ p < (ε / (2 * C)) ^ p := by
      have h1 := hs₀ u hsu
      have h2 := hs₀ (Finset.range N) hs₀_sub
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2
        (hT_summ.sum_le_tsum u fun _ _ ↦ by positivity))] at h1
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2
        (hT_summ.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity))] at h2
      have hdiff_real : ∑ j ∈ Finset.range N, ‖T j‖ ^ p - ∑ j ∈ u, ‖T j‖ ^ p =
          ∑ j ∈ diff, ‖T j‖ ^ p := (Finset.sum_sdiff_eq_sub huN).symm
      rw [← hdiff_real]
      have hle2 := hT_summ.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
      linarith
    let g : Fin (Fintype.card diff) ↪ ℕ :=
      (Fintype.equivFin diff).symm.toEmbedding.trans (Function.Embedding.subtype _)
    have hdiff_eq : ∑ j ∈ diff, T j = ∑ r : Fin (Fintype.card diff), T (g r) := by
      rw [← Finset.sum_coe_sort diff T]
      exact (Fintype.sum_equiv (Fintype.equivFin diff).symm _ _ fun _ ↦ rfl).symm
    have hdiff_norm_eq : ∑ j ∈ diff, ‖T j‖ ^ p = ∑ r : Fin (Fintype.card diff), ‖T (g r)‖ ^ p := by
      rw [← Finset.sum_coe_sort diff (fun j ↦ ‖T j‖ ^ p)]
      exact (Fintype.sum_equiv (Fintype.equivFin diff).symm _ _ fun _ ↦ rfl).symm
    have hsubmat : alphaPowMatrix (α.submatrix g g) p.conjExponent =
        (alphaPowMatrix α p.conjExponent).submatrix g g := by
      ext r s; simp [alphaPowMatrix_apply]
    have hfin_bd := carbery_schatten_sum_le hp (T ∘ g) (hα.comp_embedding g)
    rw [hdiff_sum, hdiff_eq]
    have hpow_lt : (∑ j ∈ diff, ‖T j‖ ^ p) ^ (1 / p) < ε / (2 * C) := by
      calc (∑ j ∈ diff, ‖T j‖ ^ p) ^ (1 / p) < ((ε / (2 * C)) ^ p) ^ (1 / p) :=
            Real.rpow_lt_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
              hdiff_norm (one_div_pos.mpr hp0)
        _ = ε / (2 * C) := by rw [one_div]; exact Real.rpow_rpow_inv (by positivity) hp0.ne'
    have hA_le : ‖alphaPowMatrix (α.submatrix g g) p.conjExponent‖ ^ (1 / p.conjExponent) ≤ C := by
      rw [hsubmat]
      exact (Real.rpow_le_rpow (norm_nonneg ((alphaPowMatrix α p.conjExponent).submatrix g g))
        (l2_opNorm_submatrix_le_of_representsL2Matrix hA g)
        (one_div_nonneg.mpr hp'0.le)).trans (by dsimp [C]; linarith)
    calc ‖∑ r : Fin (Fintype.card diff), T (g r)‖
        ≤ ‖alphaPowMatrix (α.submatrix g g) p.conjExponent‖ ^ (1 / p.conjExponent) *
            (∑ r : Fin (Fintype.card diff), ‖T (g r)‖ ^ p) ^ (1 / p) := hfin_bd
      _ ≤ C * (∑ j ∈ diff, ‖T j‖ ^ p) ^ (1 / p) := by
          rw [← hdiff_norm_eq]
          exact mul_le_mul_of_nonneg_right hA_le
            (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _)
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hpow_lt hC
      _ = ε / 2 := by field_simp [hC.ne']
  rw [dist_eq_norm]
  calc ‖∑ j ∈ s, T j - ∑ j ∈ t, T j‖
      = ‖(∑ j ∈ Finset.range N, T j - ∑ j ∈ t, T j) -
          (∑ j ∈ Finset.range N, T j - ∑ j ∈ s, T j)‖ := by congr 1; abel
    _ ≤ ‖∑ j ∈ Finset.range N, T j - ∑ j ∈ t, T j‖ +
          ‖∑ j ∈ Finset.range N, T j - ∑ j ∈ s, T j‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (htail_bound t ht ht_sub) (htail_bound s hs hs_sub)
    _ = ε := add_halves ε

open scoped Matrix.Norms.L2Operator in
/-- **Section 2.4.1 (`\label{count1}`, countable Carbery inequality)**: for `2 ≤ p` and a
countable sequence `(T_j)_{j : ℕ} ⊂ S_p(H)` with `∑_{j=0}^∞ ‖T_j‖_{S_p}^p < ∞`,
`‖∑_{j=0}^∞ T_j‖_{S_p} ≤
  ‖(α_{ij}^{p'})‖_{ℓ_2(ℕ) → ℓ_2(ℕ)}^{1/p'} (∑_{j=0}^∞ ‖T_j‖_{S_p}^p)^{1/p}`. -/
theorem carbery_schatten_tsum_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {p : ℝ} (hp : 2 ≤ p)
    (T : ℕ → TauCeti.SchattenEnd ℂ H p (by linarith))
    (hT_summ : Summable fun j : ℕ ↦ ‖T j‖ ^ p)
    {α : Matrix ℕ ℕ ℝ} (hα : IsCarberyOrthogonal hp T α)
    {A_op : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2}
    (hA : RepresentsL2Matrix A_op (alphaPowMatrix α p.conjExponent)) :
    ‖∑' j : ℕ, T j‖ ≤
      ‖A_op‖ ^ (1 / p.conjExponent) * (∑' j : ℕ, ‖T j‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hsumm := summable_of_isCarberyOrthogonal_nat hp T hT_summ hα hA
  have hlhs : Filter.Tendsto (fun n : ℕ ↦ ‖∑ j ∈ Finset.range n, T j‖)
      Filter.atTop (nhds ‖∑' j : ℕ, T j‖) :=
    hsumm.hasSum.tendsto_sum_nat.norm
  have hrhs : Filter.Tendsto
      (fun n : ℕ ↦ ‖A_op‖ ^ (1 / p.conjExponent) *
        (∑ j ∈ Finset.range n, ‖T j‖ ^ p) ^ (1 / p))
      Filter.atTop
      (nhds (‖A_op‖ ^ (1 / p.conjExponent) * (∑' j : ℕ, ‖T j‖ ^ p) ^ (1 / p))) := by
    refine tendsto_const_nhds.mul ?_
    exact ((Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).continuousAt.tendsto).comp
      hT_summ.hasSum.tendsto_sum_nat
  refine le_of_tendsto_of_tendsto' hlhs hrhs fun n ↦ ?_
  simpa using interval_bound_of_representsL2Matrix hp T hα hA (Nat.zero_le n)

end CountableFamily

section NonVacuity

private lemma rankOne_lpSingle_apply {i j k : ℕ} :
    (rankOne ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 i (1 : ℂ))
      (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)))
      (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) =
      if j = k then lp.single (E := fun _ : ℕ ↦ ℂ) 2 i (1 : ℂ) else 0 := by
  rw [rankOne_apply, lp.inner_single_left]
  split_ifs with h
  · subst h
    simp [Pi.single_eq_same]
  · simp only [RCLike.inner_apply, lp.single_apply]
    rw [Pi.single_eq_of_ne h, zero_mul, zero_smul]

private lemma adjoint_rankOne_lpSingle_apply {i j k : ℕ} :
    ContinuousLinearMap.adjoint
      (rankOne ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 i (1 : ℂ))
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)))
      (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) =
      if i = k then lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ) else 0 := by
  rw [adjoint_rankOne_clm, rankOne_lpSingle_apply]

/-- **Intended-domain non-vacuity witness**: on the infinite-dimensional separable complex Hilbert
space `lp (fun _ : ℕ ↦ ℂ) 2`, there exist `N ≥ 2` and non-self-adjoint, non-commuting operators
`T_0, ..., T_{N-1} ∈ S_p` (`p = 3 ≥ 2`) satisfying `IsCarberyOrthogonal` with non-trivial
off-diagonal coefficients `0 < α_{ij} < 1` and strictly positive sum norm. -/
theorem exists_nontrivial_carbery_noncommuting_witness :
    ∃ (N : ℕ) (_ : 2 ≤ N)
      (T : Fin N → TauCeti.SchattenEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2) 3 (by norm_num))
      (α : Matrix (Fin N) (Fin N) ℝ),
      IsCarberyOrthogonal (by norm_num : (2 : ℝ) ≤ 3) T α ∧
      (∀ i, (T i).adjoint ≠ T i) ∧
      (∃ i j, (T i).toContinuousLinearMap ∘L (T j).toContinuousLinearMap ≠
        (T j).toContinuousLinearMap ∘L (T i).toContinuousLinearMap) ∧
      (∃ i j, i ≠ j ∧ 0 < α i j ∧ α i j < 1) ∧
      0 < ‖∑ j, T j‖ := by
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
  let e₁ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ)
  let e₂ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 2 (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, lp.norm_single]
  have he₂ : ‖e₂‖ = 1 := by simp [e₂, lp.norm_single]
  have h01 : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, lp.inner_single_left]
  have h10 : ⟪e₁, e₀⟫_ℂ = 0 := inner_eq_zero_symm.mp h01
  have h12 : ⟪e₁, e₂⟫_ℂ = 0 := by simp [e₁, e₂, lp.inner_single_left]
  have h21 : ⟪e₂, e₁⟫_ℂ = 0 := inner_eq_zero_symm.mp h12
  let T₀ : TauCeti.SchattenEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2) 3 (by norm_num) :=
    TauCeti.SchattenSpace.rankOne 3 (by norm_num) e₀ e₁
  let T₁ : TauCeti.SchattenEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2) 3 (by norm_num) :=
    TauCeti.SchattenSpace.rankOne 3 (by norm_num) e₁ e₂
  let T : Fin 2 → TauCeti.SchattenEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2) 3 (by norm_num) := ![T₀, T₁]
  let α : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 1 / 2
  have hT₀_norm : ‖T₀‖ = 1 := by rw [TauCeti.SchattenSpace.norm_rankOne, he₀, he₁, mul_one]
  have hT₁_norm : ‖T₁‖ = 1 := by rw [TauCeti.SchattenSpace.norm_rankOne, he₁, he₂, mul_one]
  refine ⟨2, le_rfl, T, α, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isCarberyOrthogonal_iff]
    refine ⟨by ext i j; simp [α, eq_comm], fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · dsimp only [α, Matrix.of_apply]; split_ifs <;> norm_num
    · fin_cases i <;> fin_cases j <;>
        simp only [T, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
          ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, hT₀_norm, hT₁_norm]
      · have h00 : compSchattenHalf (by norm_num : (2 : ℝ) ≤ 3) T₀ T₀.adjoint =
            TauCeti.SchattenSpace.rankOne (3 / 2) (by norm_num) e₁ e₁ := by
          ext1; rw [toContinuousLinearMap_compSchattenHalf,
            TauCeti.SchattenSpace.toContinuousLinearMap_adjoint]
          dsimp only [T₀]
          rw [TauCeti.SchattenSpace.toContinuousLinearMap_rankOne,
            innerSL_smulRight_eq_rankOne, adjoint_rankOne_clm,
            TauCeti.SchattenSpace.toContinuousLinearMap_rankOne, innerSL_smulRight_eq_rankOne]
          ext x; simp [rankOne_apply, inner_self_eq_norm_sq_to_K, he₀]
        rw [h00, TauCeti.SchattenSpace.norm_rankOne, he₁]; norm_num
      · have h01' : compSchattenHalf (by norm_num : (2 : ℝ) ≤ 3) T₀ T₁.adjoint = 0 := by
          ext1; rw [toContinuousLinearMap_compSchattenHalf,
            TauCeti.SchattenSpace.toContinuousLinearMap_adjoint]
          dsimp only [T₀, T₁]
          rw [TauCeti.SchattenSpace.toContinuousLinearMap_rankOne,
            TauCeti.SchattenSpace.toContinuousLinearMap_rankOne,
            innerSL_smulRight_eq_rankOne, innerSL_smulRight_eq_rankOne, adjoint_rankOne_clm]
          ext x; simp [rankOne_apply, h01]
        rw [h01', norm_zero]; norm_num
      · have h10' : compSchattenHalf (by norm_num : (2 : ℝ) ≤ 3) T₁ T₀.adjoint = 0 := by
          ext1; rw [toContinuousLinearMap_compSchattenHalf,
            TauCeti.SchattenSpace.toContinuousLinearMap_adjoint]
          dsimp only [T₀, T₁]
          rw [TauCeti.SchattenSpace.toContinuousLinearMap_rankOne,
            TauCeti.SchattenSpace.toContinuousLinearMap_rankOne,
            innerSL_smulRight_eq_rankOne, innerSL_smulRight_eq_rankOne, adjoint_rankOne_clm]
          ext x; simp [rankOne_apply, h10]
        rw [h10', norm_zero]; norm_num
      · have h11 : compSchattenHalf (by norm_num : (2 : ℝ) ≤ 3) T₁ T₁.adjoint =
            TauCeti.SchattenSpace.rankOne (3 / 2) (by norm_num) e₂ e₂ := by
          ext1; rw [toContinuousLinearMap_compSchattenHalf,
            TauCeti.SchattenSpace.toContinuousLinearMap_adjoint]
          dsimp only [T₁]
          rw [TauCeti.SchattenSpace.toContinuousLinearMap_rankOne,
            innerSL_smulRight_eq_rankOne, adjoint_rankOne_clm,
            TauCeti.SchattenSpace.toContinuousLinearMap_rankOne, innerSL_smulRight_eq_rankOne]
          ext x; simp [rankOne_apply, inner_self_eq_norm_sq_to_K, he₁]
        rw [h11, TauCeti.SchattenSpace.norm_rankOne, he₂]; norm_num
    · fin_cases i <;> fin_cases j <;>
        simp only [T, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
          ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, hT₀_norm, hT₁_norm]
      · have h00 : compSchattenHalf (by norm_num : (2 : ℝ) ≤ 3) T₀.adjoint T₀ =
            TauCeti.SchattenSpace.rankOne (3 / 2) (by norm_num) e₀ e₀ := by
          ext1; rw [toContinuousLinearMap_compSchattenHalf,
            TauCeti.SchattenSpace.toContinuousLinearMap_adjoint]
          dsimp only [T₀]
          rw [TauCeti.SchattenSpace.toContinuousLinearMap_rankOne,
            innerSL_smulRight_eq_rankOne, adjoint_rankOne_clm,
            TauCeti.SchattenSpace.toContinuousLinearMap_rankOne, innerSL_smulRight_eq_rankOne]
          ext x; simp [rankOne_apply, inner_self_eq_norm_sq_to_K, he₁]
        rw [h00, TauCeti.SchattenSpace.norm_rankOne, he₀]; norm_num
      · have h01' : compSchattenHalf (by norm_num : (2 : ℝ) ≤ 3) T₀.adjoint T₁ = 0 := by
          ext1; rw [toContinuousLinearMap_compSchattenHalf,
            TauCeti.SchattenSpace.toContinuousLinearMap_adjoint]
          dsimp only [T₀, T₁]
          rw [TauCeti.SchattenSpace.toContinuousLinearMap_rankOne,
            TauCeti.SchattenSpace.toContinuousLinearMap_rankOne,
            innerSL_smulRight_eq_rankOne, innerSL_smulRight_eq_rankOne, adjoint_rankOne_clm]
          ext x; simp [rankOne_apply, h12]
        rw [h01', norm_zero]; norm_num
      · have h10' : compSchattenHalf (by norm_num : (2 : ℝ) ≤ 3) T₁.adjoint T₀ = 0 := by
          ext1; rw [toContinuousLinearMap_compSchattenHalf,
            TauCeti.SchattenSpace.toContinuousLinearMap_adjoint]
          dsimp only [T₀, T₁]
          rw [TauCeti.SchattenSpace.toContinuousLinearMap_rankOne,
            TauCeti.SchattenSpace.toContinuousLinearMap_rankOne,
            innerSL_smulRight_eq_rankOne, innerSL_smulRight_eq_rankOne, adjoint_rankOne_clm]
          ext x; simp [rankOne_apply, h21]
        rw [h10', norm_zero]; norm_num
      · have h11 : compSchattenHalf (by norm_num : (2 : ℝ) ≤ 3) T₁.adjoint T₁ =
            TauCeti.SchattenSpace.rankOne (3 / 2) (by norm_num) e₁ e₁ := by
          ext1; rw [toContinuousLinearMap_compSchattenHalf,
            TauCeti.SchattenSpace.toContinuousLinearMap_adjoint]
          dsimp only [T₁]
          rw [TauCeti.SchattenSpace.toContinuousLinearMap_rankOne,
            innerSL_smulRight_eq_rankOne, adjoint_rankOne_clm,
            TauCeti.SchattenSpace.toContinuousLinearMap_rankOne, innerSL_smulRight_eq_rankOne]
          ext x; simp [rankOne_apply, inner_self_eq_norm_sq_to_K, he₂]
        rw [h11, TauCeti.SchattenSpace.norm_rankOne, he₁]; norm_num
  · intro i; fin_cases i
    · intro h
      have h1 := congrArg (fun S : TauCeti.SchattenEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2) 3 (by norm_num) ↦
        S.toContinuousLinearMap e₀) h
      have hT_0 : T ((fun i ↦ i) ⟨0, by norm_num⟩) = T₀ := rfl
      rw [hT_0, TauCeti.SchattenSpace.toContinuousLinearMap_adjoint,
        TauCeti.SchattenSpace.toContinuousLinearMap_rankOne, innerSL_smulRight_eq_rankOne] at h1
      dsimp only [e₀, e₁] at h1
      simp only [adjoint_rankOne_lpSingle_apply, rankOne_lpSingle_apply, one_ne_zero, ↓reduceIte]
        at h1
      have hcoord := congrArg (fun w : lp (fun _ : ℕ ↦ ℂ) 2 ↦ w 1) h1
      simp at hcoord
    · intro h
      have h1 := congrArg (fun S : TauCeti.SchattenEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2) 3 (by norm_num) ↦
        S.toContinuousLinearMap e₁) h
      have hT_1 : T ((fun i ↦ i) ⟨1, by norm_num⟩) = T₁ := rfl
      rw [hT_1, TauCeti.SchattenSpace.toContinuousLinearMap_adjoint,
        TauCeti.SchattenSpace.toContinuousLinearMap_rankOne, innerSL_smulRight_eq_rankOne] at h1
      dsimp only [e₁, e₂] at h1
      simp only [adjoint_rankOne_lpSingle_apply, rankOne_lpSingle_apply,
        show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte] at h1
      have hcoord := congrArg (fun w : lp (fun _ : ℕ ↦ ℂ) 2 ↦ w 2) h1
      simp at hcoord
  · refine ⟨0, 1, fun h ↦ ?_⟩
    have h1 := congrArg (fun L : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦ L e₀) h
    have hT0_eq : T 0 = T₀ := rfl
    have hT1_eq : T 1 = T₁ := rfl
    rw [hT0_eq, hT1_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      TauCeti.SchattenSpace.toContinuousLinearMap_rankOne,
      TauCeti.SchattenSpace.toContinuousLinearMap_rankOne,
      innerSL_smulRight_eq_rankOne, innerSL_smulRight_eq_rankOne] at h1
    dsimp only [e₀, e₁, e₂] at h1
    simp only [rankOne_lpSingle_apply, ↓reduceIte] at h1
    have hcoord := congrArg (fun w : lp (fun _ : ℕ ↦ ℂ) 2 ↦ w 2) h1
    simp at hcoord
  · exact ⟨0, 1, zero_ne_one, by simp [α], by simp [α]; norm_num⟩
  · refine norm_pos_iff.mpr fun hsum ↦ ?_
    have h1 := congrArg (fun S : TauCeti.SchattenEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2) 3 (by norm_num) ↦
      S.toContinuousLinearMap e₀) hsum
    rw [Fin.sum_univ_two] at h1
    have hT0_eq : T 0 = T₀ := rfl
    have hT1_eq : T 1 = T₁ := rfl
    rw [hT0_eq, hT1_eq, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_zero,
      add_apply, zero_apply,
      TauCeti.SchattenSpace.toContinuousLinearMap_rankOne,
      TauCeti.SchattenSpace.toContinuousLinearMap_rankOne,
      innerSL_smulRight_eq_rankOne, innerSL_smulRight_eq_rankOne] at h1
    dsimp only [e₀, e₁, e₂] at h1
    simp only [rankOne_lpSingle_apply, ↓reduceIte] at h1
    have hcoord := congrArg (fun w : lp (fun _ : ℕ ↦ ℂ) 2 ↦ w 1) h1
    simp at hcoord

end NonVacuity

end Papers.arxiv_2606_04116
