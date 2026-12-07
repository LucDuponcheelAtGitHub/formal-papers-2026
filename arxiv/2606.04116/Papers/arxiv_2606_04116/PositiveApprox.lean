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

import Papers.arxiv_2606_04116.FiniteRankPositive
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Finite-Rank Positive Approximation and Carbery's Inequality for Positive Operators ($p \ge 2$)

Formalization of the finite-rank approximation argument at the end of Subsection 2.2
(`\label{subsec:positive-pgtwo}`, lines 320--346 of `SchatennG.tex`):
- Density of finite-rank positive operators in the positive cone of $S_p(\mathcal{H})$.
- Bilinear Schatten--H\"older stability of $T_i T_j^*$ in $S_{p/2}(\mathcal{H})$ and perturbed
  Carbery coefficients $\beta_{ij}^{(\varepsilon)} = \min\{1, \alpha_{ij} + \varepsilon\}$.
- Carbery's sharpened triangle inequality for arbitrary positive operators in $S_p(\mathcal{H})$
  ($p \ge 2$).

## Main declarations

- `Papers.«arxiv-2606.04116».exists_isPositive_finiteRank_norm_sub_lt`
- `Papers.«arxiv-2606.04116».norm_compSchattenHalf_sub_le`
- `Papers.«arxiv-2606.04116».perturbedCarberyMatrix`
- `Papers.«arxiv-2606.04116».carbery_schatten_of_isPositive`

## Source correspondence

- `SchatennG.tex`, Subsection 2.2 (`\label{subsec:positive-pgtwo}`),
  lines 320--346.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_04116

open scoped BigOperators ENNReal NNReal InnerProduct InnerProductSpace ComplexOrder Matrix
open InnerProductSpace (rankOne rankOne_apply)

private lemma tendsto_sum_finset {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) (f : ι → ℕ → E) (a : ι → E)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert x s hx ih =>
      simp only [Finset.sum_insert hx]
      exact (hf x (Finset.mem_insert_self x s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section PositiveDensity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma isPositive_real_smul_rankOne_self {c : ℝ} (hc : 0 ≤ c) (u : H) :
    ((c : ℂ) • rankOne ℂ u u).IsPositive := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [ContinuousLinearMap.coe_coe, smul_apply, rankOne_apply, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, ← inner_conj_symm x u]
    ring
  · simp only [ContinuousLinearMap.reApplyInnerSelf_apply, smul_apply, rankOne_apply,
      inner_smul_left, Complex.conj_ofReal, RCLike.re_eq_complex_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    refine mul_nonneg hc ?_
    simp only [Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (⟪u, x⟫_ℂ).re, sq_nonneg (⟪u, x⟫_ℂ).im]

/-- **Finite-rank positive density in `S_p(H)` (`1 ≤ p`)**: every positive operator
`A : TauCeti.SchattenEnd ℂ H p hp` can be approximated arbitrarily closely in `S_p` norm by a
finite-rank positive operator `R : TauCeti.SchattenEnd ℂ H p hp`. -/
theorem exists_isPositive_finiteRank_norm_sub_lt {p : ℝ} {hp : 1 ≤ p}
    (A : TauCeti.SchattenEnd ℂ H p hp) (hA : A.toContinuousLinearMap.IsPositive)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : TauCeti.SchattenEnd ℂ H p hp,
      R.toContinuousLinearMap.IsPositive ∧
      Module.Finite ℂ (LinearMap.range (R.toContinuousLinearMap : H →ₗ[ℂ] H)) ∧
      ‖A - R‖ < ε := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set T : H →L[ℂ] H := A.toContinuousLinearMap
  have hT_lt : (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge T < ∞ := by
    simpa [TauCeti.OperatorIdealFamily.operatorGauge_apply] using
      TauCeti.OperatorGauge.mem_finiteSubmodule.mp A.mem_finiteSubmodule
  have hTc : IsCompactOperator T := TauCeti.isCompactOperator_of_gauge_schatten_lt_top hp hT_lt
  obtain ⟨s, b, nu, hb_coe, hnu⟩ := T.exists_hilbertBasis_forall_hasEigenvector hTc hA.isSymmetric
  have hTb (i : s) : T (b i) = nu i • b i := by
    have h1 := (hnu i).1
    simpa only [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe, hb_coe] using h1
  have hnu_inner (i : s) : nu i = ⟪b i, T (b i)⟫_ℂ := by
    rw [hTb i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
  have hnu_re (i : s) : 0 ≤ (nu i).re := by
    rw [hnu_inner i]; exact hA.re_inner_nonneg_right (b i)
  have hnu_im (i : s) : (nu i).im = 0 := by
    have hsym : starRingEnd ℂ ⟪b i, T (b i)⟫_ℂ = ⟪b i, T (b i)⟫_ℂ := by
      rw [inner_conj_symm]; exact hA.isSymmetric (b i) (b i)
    rw [hnu_inner i]; exact RCLike.conj_eq_iff_im.mp hsym
  have hnu_eq (i : s) : ((nu i).re : ℂ) = nu i := Complex.ext rfl (hnu_im i).symm
  have hTpair : Pairwise fun i j : s ↦ ⟪T (b i), T (b j)⟫_ℂ = 0 := fun i j hij ↦ by
    dsimp only
    rw [hTb i, hTb j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij, mul_zero, mul_zero]
  have hnull : Filter.Tendsto (fun i : s ↦ ‖T (b i)‖) Filter.cofinite (nhds 0) :=
    b.orthonormal.tendsto_norm_apply_cofinite hTc
  have htsum_ne_top : (∑' i : s, ‖T (b i)‖ₑ ^ p) ≠ ∞ := fun htop ↦ by
    rw [TauCeti.gauge_schatten_eq_tsum_of_pairwise_inner_eq_zero p hp b hTpair hnull, htop,
      ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)] at hT_lt
    exact lt_irrefl _ hT_lt
  have hsumm : Summable (fun i : s ↦ ‖T (b i)‖ ^ p) :=
    (ENNReal.summable_toReal htsum_ne_top).congr fun i ↦ by
      rw [← ENNReal.toReal_rpow, toReal_eNorm]
  obtain ⟨F₀, hF₀⟩ := Metric.tendsto_atTop.1 hsumm.hasSum (ε ^ p) (Real.rpow_pos_of_pos hε p)
  let R₀ : H →L[ℂ] H := ∑ i ∈ F₀, ((nu i).re : ℂ) • rankOne ℂ (b i) (b i)
  have hR₀_pos : R₀.IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (Finset.sum_nonneg fun i _ ↦
      ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (isPositive_real_smul_rankOne_self (hnu_re i) (b i)))
  have hR₀_b (i : s) : R₀ (b i) = if i ∈ F₀ then T (b i) else 0 := by
    simp only [R₀, sum_apply, smul_apply, rankOne_apply]
    by_cases hi : i ∈ F₀
    · rw [Finset.sum_eq_single i]
      · simp [hi, b.orthonormal.1 i, hnu_eq, hTb]
      · intro j _ hji; rw [b.orthonormal.2 hji]; simp
      · intro hnot; exact absurd hi hnot
    · rw [ite_eq_right hi]; exact Finset.sum_eq_zero fun j hj ↦ by
        have hji : j ≠ i := fun hji ↦ hi (hji ▸ hj)
        rw [b.orthonormal.2 hji]; simp
  have hR₀_fin : Module.Finite ℂ (LinearMap.range (R₀ : H →ₗ[ℂ] H)) :=
    Module.Finite.iff_fg.mpr (LinearMap.hasFiniteRange_iff_range.mp
      (b.hasFiniteRange_of_apply_eq_zero R₀ F₀ fun i hi ↦ by rw [hR₀_b, ite_eq_right hi]))
  refine ⟨⟨R₀, TauCeti.mem_schatten_of_finiteRank p hp hR₀_fin⟩, hR₀_pos, hR₀_fin, ?_⟩
  have hdiff_b (i : s) : (T - R₀) (b i) = if i ∈ F₀ then 0 else T (b i) := by
    rw [sub_apply, hR₀_b]; split_ifs <;> simp
  let tail : s → ℝ := fun i ↦ if i ∈ F₀ then 0 else ‖T (b i)‖ ^ p
  have htail_nn : 0 ≤ ∑' i : s, tail i :=
    tsum_nonneg fun i ↦ by dsimp [tail]; split_ifs <;> positivity
  have htail_lt : (∑' i : s, tail i) < ε ^ p := by
    let U : Set ↑s := (↑F₀ : Set ↑s)ᶜ
    have h2 : (∑' i : U, ‖T (b i.1)‖ ^ p) = ∑' i : s, tail i := by
      rw [← tsum_subtype_eq_of_support_subset (s := U)]
      · exact tsum_congr fun i ↦ by simp [tail, show i.1 ∉ F₀ from i.2]
      · intro i hi hmem; exact hi (by simp [tail, show i ∈ F₀ from by simpa [U] using hmem])
    have hdist := hF₀ F₀ le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2
      (hsumm.sum_le_tsum F₀ (fun _ _ ↦ by positivity)))] at hdist
    linarith [h2 ▸ hsumm.sum_add_tsum_compl (s := F₀)]
  rw [TauCeti.SchattenSpace.norm_def, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
    TauCeti.gauge_schatten_eq_tsum_of_pairwise_inner_eq_zero p hp b
      (fun i j hij ↦ by dsimp only; rw [hdiff_b i, hdiff_b j]; split_ifs <;> simp [hTpair hij])
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ by rw [hdiff_b]; split_ifs <;> simp) hnull),
    show (∑' i : s, ‖(T - R₀) (b i)‖ₑ ^ p) = ENNReal.ofReal (∑' i : s, tail i) by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by dsimp [tail]; split_ifs <;> positivity)
        (hsumm.of_nonneg_of_le (fun i ↦ by dsimp [tail]; split_ifs <;> positivity)
          (fun i ↦ by dsimp [tail]; split_ifs <;> simp [Real.rpow_nonneg (norm_nonneg _)]))]
      exact tsum_congr fun i ↦ by
        rw [hdiff_b]; dsimp [tail]; split_ifs
        · simp [hp0]
        · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le],
    ENNReal.ofReal_rpow_of_nonneg htail_nn (one_div_nonneg.mpr hp0.le),
    ENNReal.toReal_ofReal (Real.rpow_nonneg htail_nn _)]
  calc (∑' i : s, tail i) ^ (1 / p) < (ε ^ p) ^ (1 / p) :=
        Real.rpow_lt_rpow htail_nn htail_lt (one_div_pos.mpr hp0)
    _ = ε := by rw [one_div]; exact Real.rpow_rpow_inv hε.le hp0.ne'

/-- Bilinear Schatten--Hölder perturbation estimate in `S_{p/2}(H)` for `2 ≤ p`:
`‖A' B' - A B‖_{S_{p/2}} ≤ ‖A' - A‖_{S_p} ‖B'‖_{S_p} + ‖A‖_{S_p} ‖B' - B‖_{S_p}`. -/
theorem norm_compSchattenHalf_sub_le {p : ℝ} (hp : 2 ≤ p)
    (A A' B B' : TauCeti.SchattenEnd ℂ H p (by linarith)) :
    ‖compSchattenHalf hp A' B' - compSchattenHalf hp A B‖ ≤
      ‖A' - A‖ * ‖B'‖ + ‖A‖ * ‖B' - B‖ := by
  have hsplit : compSchattenHalf hp A' B' - compSchattenHalf hp A B =
      compSchattenHalf hp (A' - A) B' + compSchattenHalf hp A (B' - B) := by
    ext1
    simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      toContinuousLinearMap_compSchattenHalf]
    ext x
    simp
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_compSchattenHalf_le hp (A' - A) B')
    (norm_compSchattenHalf_le hp A (B' - B)))

end PositiveDensity

section PositiveApproximation

/-- Perturbed Carbery coefficient matrix `β_{ij}^{(ε)} = min(1, α_{ij} + ε)`. -/
@[expose] def perturbedCarberyMatrix {ι : Type*} (α : Matrix ι ι ℝ) (ε : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ min 1 (α i j + ε)

@[simp, grind =]
theorem perturbedCarberyMatrix_apply {ι : Type*} (α : Matrix ι ι ℝ) (ε : ℝ) (i j : ι) :
    perturbedCarberyMatrix α ε i j = min 1 (α i j + ε) := rfl

theorem perturbedCarberyMatrix_isSymm {ι : Type*} {α : Matrix ι ι ℝ} (hα : α.IsSymm) (ε : ℝ) :
    (perturbedCarberyMatrix α ε).IsSymm := by
  ext i j; simp [hα.apply j i]

theorem perturbedCarberyMatrix_mem_Icc {ι : Type*} {α : Matrix ι ι ℝ}
    (hα : ∀ i j, α i j ∈ Set.Icc 0 1) {ε : ℝ} (hε : 0 ≤ ε) (i j : ι) :
    perturbedCarberyMatrix α ε i j ∈ Set.Icc 0 1 :=
  ⟨le_min zero_le_one (by linarith [(hα i j).1]), min_le_left _ _⟩

private lemma eventually_compSchattenHalf_perturbed_le {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {p : ℝ} (hp : 2 ≤ p)
    {A : ι → TauCeti.SchattenEnd ℂ H p (by linarith)}
    {B : ι → TauCeti.SchattenEnd ℂ H p (by linarith)}
    {Aseq : ℕ → ι → TauCeti.SchattenEnd ℂ H p (by linarith)}
    {Bseq : ℕ → ι → TauCeti.SchattenEnd ℂ H p (by linarith)}
    (hAzero : ∀ i, A i = 0 → ∀ n, Aseq n i = 0)
    (hBzero : ∀ j, B j = 0 → ∀ n, Bseq n j = 0)
    (hAtend : ∀ i, Filter.Tendsto (fun n ↦ Aseq n i) Filter.atTop (nhds (A i)))
    (hBtend : ∀ j, Filter.Tendsto (fun n ↦ Bseq n j) Filter.atTop (nhds (B j)))
    {α : Matrix ι ι ℝ} (hα_nn : ∀ i j, 0 ≤ α i j)
    (hα_bd : ∀ i j, ‖compSchattenHalf hp (A i) (B j)‖ ≤ α i j ^ 2 * ‖A i‖ * ‖B j‖)
    {ε : ℝ} (hε : 0 < ε) (i j : ι) :
    ∀ᶠ n in Filter.atTop,
      ‖compSchattenHalf hp (Aseq n i) (Bseq n j)‖ ≤
        perturbedCarberyMatrix α ε i j ^ 2 * ‖Aseq n i‖ * ‖Bseq n j‖ := by
  by_cases hAi : A i = 0
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    have h0 : compSchattenHalf hp (Aseq n i) (Bseq n j) = 0 := by ext1; simp [hAzero i hAi n]
    rw [h0, norm_zero]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  by_cases hBj : B j = 0
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    have h0 : compSchattenHalf hp (Aseq n i) (Bseq n j) = 0 := by ext1; simp [hBzero j hBj n]
    rw [h0, norm_zero]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  by_cases hge1 : 1 ≤ α i j + ε
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    rw [perturbedCarberyMatrix_apply, min_eq_left hge1, one_pow, one_mul]
    exact norm_compSchattenHalf_le hp (Aseq n i) (Bseq n j)
  · push Not at hge1
    have hmin : perturbedCarberyMatrix α ε i j = α i j + ε := min_eq_right hge1.le
    have hAi_pos : 0 < ‖A i‖ := norm_pos_iff.mpr hAi
    have hBj_pos : 0 < ‖B j‖ := norm_pos_iff.mpr hBj
    have hstrict : α i j ^ 2 * ‖A i‖ * ‖B j‖ < (α i j + ε) ^ 2 * ‖A i‖ * ‖B j‖ := by
      have hsq_lt : α i j ^ 2 < (α i j + ε) ^ 2 := by nlinarith [hα_nn i j]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hsq_lt hAi_pos) hBj_pos
    have hcomp_tend : Filter.Tendsto
        (fun n ↦ ‖compSchattenHalf hp (Aseq n i) (Bseq n j)‖) Filter.atTop
        (nhds ‖compSchattenHalf hp (A i) (B j)‖) := by
      refine Filter.Tendsto.norm ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (hAtend i)
      have h2 := tendsto_iff_norm_sub_tendsto_zero.mp (hBtend j)
      have hzero_lim : Filter.Tendsto
          (fun n ↦ ‖Aseq n i - A i‖ * ‖Bseq n j‖ + ‖A i‖ * ‖Bseq n j - B j‖)
          Filter.atTop (nhds 0) := by
        simpa using (h1.mul (hBtend j).norm).add (tendsto_const_nhds.mul h2)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hzero_lim
      exact norm_compSchattenHalf_sub_le hp (A i) (Aseq n i) (B j) (Bseq n j)
    have hrhs_tend : Filter.Tendsto
        (fun n ↦ (α i j + ε) ^ 2 * ‖Aseq n i‖ * ‖Bseq n j‖) Filter.atTop
        (nhds ((α i j + ε) ^ 2 * ‖A i‖ * ‖B j‖)) :=
      ((tendsto_const_nhds.mul (hAtend i).norm).mul (hBtend j).norm)
    have hlt_ev := Filter.Tendsto.eventually_lt hcomp_tend hrhs_tend
      ((hα_bd i j).trans_lt hstrict)
    filter_upwards [hlt_ev] with n hn
    rw [hmin]; exact hn.le

private lemma eventually_isCarberyOrthogonal_perturbed {ι H : Type*} [Finite ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {p : ℝ} (hp : 2 ≤ p)
    {T : ι → TauCeti.SchattenEnd ℂ H p (by linarith)}
    {Tseq : ℕ → ι → TauCeti.SchattenEnd ℂ H p (by linarith)}
    (hzero : ∀ j, T j = 0 → ∀ n, Tseq n j = 0)
    (htend : ∀ j, Filter.Tendsto (fun n ↦ Tseq n j) Filter.atTop (nhds (T j)))
    {α : Matrix ι ι ℝ} (hα : IsCarberyOrthogonal hp T α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, IsCarberyOrthogonal hp (Tseq n) (perturbedCarberyMatrix α ε) := by
  cases nonempty_fintype ι
  have hadj_zero : ∀ j, (T j).adjoint = 0 → ∀ n, (Tseq n j).adjoint = 0 := by
    intro j hj n
    have h1 : (T j).adjoint.toContinuousLinearMap =
        (0 : TauCeti.SchattenEnd ℂ H p (by linarith)).toContinuousLinearMap :=
      congrArg TauCeti.OperatorGauge.Carrier.toContinuousLinearMap hj
    rw [TauCeti.SchattenSpace.toContinuousLinearMap_adjoint,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_zero] at h1
    have hTj0 : (T j).toContinuousLinearMap = 0 := by
      simpa using congrArg ContinuousLinearMap.adjoint h1
    have hTj : T j = 0 := by ext1; exact hTj0
    ext1; simp [hzero j hTj n]
  have hadj_tend : ∀ j, Filter.Tendsto (fun n ↦ (Tseq n j).adjoint) Filter.atTop
      (nhds (T j).adjoint) := by
    intro j; rw [tendsto_iff_norm_sub_tendsto_zero]
    have hj := tendsto_iff_norm_sub_tendsto_zero.mp (htend j)
    have hsub (n : ℕ) : (Tseq n j).adjoint - (T j).adjoint = (Tseq n j - T j).adjoint := by
      ext1; simp [TauCeti.SchattenSpace.toContinuousLinearMap_adjoint, map_sub]
    simp_rw [hsub, TauCeti.SchattenSpace.norm_adjoint]
    exact hj
  have h1 : ∀ᶠ n in Filter.atTop, ∀ i j,
      ‖compSchattenHalf hp (Tseq n i) (Tseq n j).adjoint‖ ≤
        perturbedCarberyMatrix α ε i j ^ 2 * ‖Tseq n i‖ * ‖Tseq n j‖ :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ by
      simpa only [TauCeti.SchattenSpace.norm_adjoint] using
        eventually_compSchattenHalf_perturbed_le hp hzero hadj_zero htend hadj_tend hα.nonneg
          (fun a b ↦ by
            simpa only [TauCeti.SchattenSpace.norm_adjoint] using hα.norm_comp_adjoint_le a b)
          hε i j
  have h2 : ∀ᶠ n in Filter.atTop, ∀ i j,
      ‖compSchattenHalf hp (Tseq n i).adjoint (Tseq n j)‖ ≤
        perturbedCarberyMatrix α ε i j ^ 2 * ‖Tseq n i‖ * ‖Tseq n j‖ :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ by
      simpa only [TauCeti.SchattenSpace.norm_adjoint] using
        eventually_compSchattenHalf_perturbed_le hp hadj_zero hzero hadj_tend htend hα.nonneg
          (fun a b ↦ by
            simpa only [TauCeti.SchattenSpace.norm_adjoint] using hα.norm_adjoint_comp_le a b)
          hε i j
  filter_upwards [h1, h2] with n hn1 hn2
  rw [isCarberyOrthogonal_iff]
  exact ⟨perturbedCarberyMatrix_isSymm hα.isSymm ε,
    perturbedCarberyMatrix_mem_Icc hα.mem_Icc hε.le, hn1, hn2⟩

open scoped Matrix.Norms.L2Operator in
private lemma tendsto_l2_opNorm_alphaPowMatrix_perturbed {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Matrix ι ι ℝ} (hα : α.IsSymm ∧ ∀ i j, α i j ∈ Set.Icc 0 1)
    {q : ℝ} (hq : 0 < q) :
    Filter.Tendsto
      (fun k : ℕ ↦ ‖alphaPowMatrix (perturbedCarberyMatrix α (1 / ((k : ℝ) + 1))) q‖)
      Filter.atTop (nhds ‖alphaPowMatrix α q‖) := by
  let D : ℕ → Matrix ι ι ℝ := fun k ↦
    alphaPowMatrix (perturbedCarberyMatrix α (1 / ((k : ℝ) + 1))) q - alphaPowMatrix α q
  have hD_symm (k : ℕ) : (D k).IsSymm := by
    ext i j
    simp only [D, Matrix.transpose_apply, Matrix.sub_apply, alphaPowMatrix_apply,
      perturbedCarberyMatrix_apply, hα.1.apply j i]
  have hD_row_tend (i : ι) :
      Filter.Tendsto (fun k : ℕ ↦ Matrix.rowL1Norm (D k) i) Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∑ _j : ι, (0 : ℝ) by simp]
    simp_rw [Matrix.rowL1Norm_def]
    refine tendsto_sum_finset Finset.univ _ _ fun j _ ↦ ?_
    have hentry : Filter.Tendsto
        (fun k : ℕ ↦
          alphaPowMatrix (perturbedCarberyMatrix α (1 / ((k : ℝ) + 1))) q i j -
            alphaPowMatrix α q i j) Filter.atTop (nhds 0) := by
      rw [← sub_self (alphaPowMatrix α q i j)]
      refine Filter.Tendsto.sub ?_ tendsto_const_nhds
      simp only [alphaPowMatrix_apply, perturbedCarberyMatrix_apply]
      have h1 : Filter.Tendsto (fun k : ℕ ↦ min 1 (α i j + 1 / ((k : ℝ) + 1)))
          Filter.atTop (nhds (min 1 (α i j + 0))) :=
        tendsto_const_nhds.min (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
      rw [add_zero, min_eq_right (hα.2 i j).2] at h1
      exact (Real.continuous_rpow_const hq.le).continuousAt.tendsto.comp h1
    simpa [D, Matrix.sub_apply] using hentry.norm
  have hD_norm_tend : Filter.Tendsto (fun k : ℕ ↦ ‖D k‖) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ Matrix.l2_opNorm_le_maxRowL1_of_isSymm (hD_symm k)) ?_
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hev_i : ∀ i : ι, ∀ᶠ k in Filter.atTop, Matrix.rowL1Norm (D k) i < δ / 2 := fun i ↦
      (hD_row_tend i).eventually (gt_mem_nhds (half_pos hδ))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr hev_i)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Matrix.maxRowL1Norm_nonneg _),
      Matrix.maxRowL1Norm_lt_iff]
    exact ⟨hδ, fun i ↦ (hN k hk i).trans (half_lt_self hδ)⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hD_norm_tend
  rw [Real.norm_eq_abs]
  exact abs_norm_sub_norm_le _ _

open scoped Matrix.Norms.L2Operator in
/-- **Carbery's sharpened triangle inequality for arbitrary positive operators in `S_p(H)`
(`2 ≤ p`)**: `‖∑_j T_j‖_{S_p} ≤ ‖(α_{ij}^{p'})‖_2^{1/p'} * (∑_j ‖T_j‖_{S_p}^p)^{1/p}`. -/
theorem carbery_schatten_of_isPositive {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : ℝ} (hp : 2 ≤ p) (T : ι → TauCeti.SchattenEnd ℂ H p (by linarith))
    (hpos : ∀ j, (T j).toContinuousLinearMap.IsPositive)
    {α : Matrix ι ι ℝ} (hα : IsCarberyOrthogonal hp T α) :
    ‖∑ j, T j‖ ≤ ‖alphaPowMatrix α p.conjExponent‖ ^ (1 / p.conjExponent) *
      (∑ j, ‖T j‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp'0 : 0 < p.conjExponent := by linarith [one_lt_conjExponent_of_two_le hp]
  have hex : ∀ (n : ℕ) (j : ι), ∃ R : TauCeti.SchattenEnd ℂ H p _,
      (T j = 0 → R = 0) ∧
      R.toContinuousLinearMap.IsPositive ∧
      Module.Finite ℂ (LinearMap.range (R.toContinuousLinearMap : H →ₗ[ℂ] H)) ∧
      ‖T j - R‖ < 1 / ((n : ℝ) + 1) := by
    intro n j
    by_cases hTj : T j = 0
    · refine ⟨0, fun _ ↦ rfl, ContinuousLinearMap.nonneg_iff_isPositive.mp le_rfl, ?_,
        by rw [hTj, sub_self, norm_zero]; positivity⟩
      have h0 :
          ((0 : TauCeti.SchattenEnd ℂ H p (by linarith)).toContinuousLinearMap : H →ₗ[ℂ] H) = 0 :=
        rfl
      rw [h0, LinearMap.range_zero]; infer_instance
    · obtain ⟨R, hR_pos, hR_fin, hR_lt⟩ :=
        exists_isPositive_finiteRank_norm_sub_lt (T j) (hpos j) (ε := 1 / ((n : ℝ) + 1))
          (by positivity)
      exact ⟨R, fun h ↦ absurd h hTj, hR_pos, hR_fin, hR_lt⟩
  choose Tseq hzero hseq_pos hseq_fin hseq_lt using hex
  have htend : ∀ j, Filter.Tendsto (fun n ↦ Tseq n j) Filter.atTop (nhds (T j)) := by
    intro j; rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [norm_sub_rev]; exact (hseq_lt n j).le
  have hstep : ∀ k : ℕ, ‖∑ j, T j‖ ≤
      ‖alphaPowMatrix (perturbedCarberyMatrix α (1 / ((k : ℝ) + 1))) p.conjExponent‖ ^
        (1 / p.conjExponent) * (∑ j, ‖T j‖ ^ p) ^ (1 / p) := by
    intro k
    have hev := eventually_isCarberyOrthogonal_perturbed hp (fun j hTj n ↦ hzero n j hTj) htend hα
      (ε := 1 / ((k : ℝ) + 1)) (by positivity)
    have hbound_ev : ∀ᶠ n in Filter.atTop,
        ‖∑ j, Tseq n j‖ ≤
          ‖alphaPowMatrix (perturbedCarberyMatrix α (1 / ((k : ℝ) + 1))) p.conjExponent‖ ^
            (1 / p.conjExponent) * (∑ j, ‖Tseq n j‖ ^ p) ^ (1 / p) := by
      filter_upwards [hev] with n hn
      exact carbery_schatten_of_isPositive_of_hasFiniteRange hp (Tseq n) (hseq_fin n)
        (hseq_pos n) hn
    have hlhs_tend : Filter.Tendsto (fun n ↦ ‖∑ j, Tseq n j‖) Filter.atTop (nhds ‖∑ j, T j‖) :=
      (tendsto_sum_finset Finset.univ _ _ fun j _ ↦ htend j).norm
    have hrhs_tend : Filter.Tendsto
        (fun n ↦ ‖alphaPowMatrix (perturbedCarberyMatrix α (1 / ((k : ℝ) + 1))) p.conjExponent‖ ^
          (1 / p.conjExponent) * (∑ j, ‖Tseq n j‖ ^ p) ^ (1 / p)) Filter.atTop
        (nhds (‖alphaPowMatrix (perturbedCarberyMatrix α (1 / ((k : ℝ) + 1))) p.conjExponent‖ ^
          (1 / p.conjExponent) * (∑ j, ‖T j‖ ^ p) ^ (1 / p))) := by
      refine tendsto_const_nhds.mul ?_
      refine ((Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).continuousAt.tendsto).comp ?_
      refine tendsto_sum_finset Finset.univ _ _ fun j _ ↦ ?_
      exact ((Real.continuous_rpow_const hp0.le).continuousAt.tendsto).comp (htend j).norm
    exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend hbound_ev
  have hlim : Filter.Tendsto
      (fun k : ℕ ↦ ‖alphaPowMatrix (perturbedCarberyMatrix α (1 / ((k : ℝ) + 1))) p.conjExponent‖ ^
        (1 / p.conjExponent) * (∑ j, ‖T j‖ ^ p) ^ (1 / p)) Filter.atTop
      (nhds (‖alphaPowMatrix α p.conjExponent‖ ^ (1 / p.conjExponent) *
        (∑ j, ‖T j‖ ^ p) ^ (1 / p))) := by
    refine Filter.Tendsto.mul_const _ ?_
    exact ((Real.continuous_rpow_const (one_div_nonneg.mpr hp'0.le)).continuousAt.tendsto).comp
      (tendsto_l2_opNorm_alphaPowMatrix_perturbed ⟨hα.isSymm, hα.mem_Icc⟩ hp'0)
  exact ge_of_tendsto' hlim hstep

end PositiveApproximation

end Papers.arxiv_2606_04116
