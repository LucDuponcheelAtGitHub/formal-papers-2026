module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Boutoille, Gilles Pagès, "Zador
   Theorem for optimal quantization with respect to Bregman divergences", arXiv:2604.02354,
   https://arxiv.org/abs/2604.02354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.VectorQuantization.CubeApproximation
public import PaperLib.InformationTheory.VectorQuantization.Defs
public import PaperLib.InformationTheory.VectorQuantization.HypercubeConstant
public import PaperLib.InformationTheory.VectorQuantization.HypercubeExact1D
public import PaperLib.InformationTheory.VectorQuantization.Mahalanobis
public import Papers.arxiv_2604_02354.BregmanDefs
public import Papers.arxiv_2604_02354.Examples
public import Papers.arxiv_2604_02354.Firewall
public import Papers.arxiv_2604_02354.OptimalQuantizersRgt2Existence
public import Papers.arxiv_2604_02354.VoronoiHessian
public import Papers.arxiv_2604_02354.ZadorBregmanProxy
public import Papers.arxiv_2604_02354.ZadorMatrixField

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Counterexamples and Non-Vacuity Witnesses for Source Discrepancies

Proves standalone, fully machine-checked counterexample theorems (using standard Lean axioms only)
together with standing-hypothesis non-vacuity witnesses documenting the six repairable mathematical
discrepancies in `arXiv:2604.02354v1` (`Zador_Article.tex`); see `README.md#formalization-notes`
for detailed mathematical context and references to the repaired theorems:

1. **Matrix-field Zador Theorem (`thm:ZadorFields`, `Zador_Article.tex:2466-2502`)**:
   pointwise `S(x).PosDef` without boundary/infinity escape control fails both `(a)` (under `(i)`
   and `(ii)`) and `(b)` on `U = ℝ` (`counterexample_zadorFields_unbounded_without_ellipticity`) and
   on bounded `U = (0, 2)` (`counterexample_zadorFields_bounded_without_ellipticity`), alongside the
   literal-hypothesis non-vacuity witness `nonvacuity_zadorFields_literal_hypotheses`.
2. **Radial `δ = 0` remark after `thm:reg_zador(a)` (`Zador_Article.tex:399`)**:
   an `O(1)`-radial dyadic atomic probability measure with finite `r`-th moment (`r = 1, δ = 0`)
   whose normalized quantization error stays bounded away from `0` while Zador's right-hand side
   vanishes (`counterexample_regularZador_radial_delta_zero`).
3. **1D unit-interval codebook indexing and `Q_r([0, 1])` exponent (`Zador_Article.tex:408-417`)**:
   `k = 0, ..., n` yields `n + 1` points with `-1/(2n) ∉ [0, 1]`, and
   `1 / (2^r * (r + 1)^(1/r)) ≠ Q_r([0, 1])` (`counterexample_unitInterval_k_zero_and_Qr_exponent`).
4. **Quotient master equation denominator for `r > 2` (`thm:Existence-r-bis(b)`,
   `Zador_Article.tex:703`)**: on an atomic probability measure satisfying every hypothesis of
   `thm:Existence-r-bis`, the Voronoi cell denominator vanishes and the literal quotient formula
   fails (`counterexample_masterEq_r_gt_two_atomic_zero_denom`).
5. **Higher-dimensional multiplicative `f`-marginal & softmax display (`Zador_Article.tex:826, 829,
   1104-1108`)**: non-convexity of `x_0^2 x_1^2`, missing cross-term in both displayed formulas for
   `F(x) = f(x_1) f(x_2)`, and extraneous `λ` factor in line 829's softmax display
   (`counterexample_multiplicative_marginal_and_softmax_typos`).
6. **Firewall contraction ratio (`Zador_Article.tex:1451, 2526`)**: homothety ratio `1 - ϖ` versus
   the true ratio `1 - 2 * ϖ / s` (`counterexample_firewall_contraction_ratio_one_sub_varpi`).
-/

public section

open Filter Function InformationTheory MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

noncomputable section

namespace Papers.arxiv_2604_02354

/-! ### 1. Matrix-Field Zador Theorem Without Escape Control (`thm:ZadorFields`) -/

section MatrixFieldEllipticityCounterexamples

private lemma measurable_finset_inf'_ennreal {α β : Type*} [MeasurableSpace α]
    {Γ : Finset β} (hΓ : Γ.Nonempty) {f : α → β → ℝ≥0∞}
    (hf : ∀ b, Measurable (fun ξ ↦ f ξ b)) :
    Measurable fun ξ ↦ Γ.inf' hΓ (fun b ↦ f ξ b) := by
  induction Γ using Finset.cons_induction_on with
  | empty => exact (Finset.not_nonempty_empty hΓ).elim
  | cons b s hbs ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have h1 : (fun ξ ↦ (Finset.cons b ∅ hbs).inf' hΓ (fun c ↦ f ξ c)) = fun ξ ↦ f ξ b :=
        funext fun ξ ↦ by simp
      rw [h1]; exact hf b
    · have h1 : (fun ξ ↦ (Finset.cons b s hbs).inf' hΓ (fun c ↦ f ξ c)) =
          fun ξ ↦ min (f ξ b) (s.inf' hs fun c ↦ f ξ c) :=
        funext fun ξ ↦ Finset.inf'_cons (H := hs) (hb := hbs) (f := fun c ↦ f ξ c)
      rw [h1]; exact (hf b).min (ih hs)

private lemma norm_fin1_eq_abs (ξ : EuclideanSpace ℝ (Fin 1)) : ‖ξ‖ = |ξ 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma det_smul_one_fin1 (c : ℝ) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = c := by
  rw [Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one]

private lemma norm_toEuclideanCLM_smul_one_fin1 (c : ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))‖ = |c| := by
  rw [map_smul, map_one, norm_smul, Real.norm_eq_abs]
  have hid : ‖(1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))‖ = 1 :=
    le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp)
      (by
        have h := ContinuousLinearMap.le_opNorm
          (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) (pt1D 1)
        rwa [one_apply_eq_self, norm_pt1D, abs_one, mul_one] at h)
  rw [hid, mul_one]

private lemma matrixFieldCost_scalar_fin1 (f : ℝ → ℝ) (ξ a : EuclideanSpace ℝ (Fin 1)) :
    matrixFieldCost (fun x ↦ f (x 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ξ a =
      f (a 0) * (ξ 0 - a 0) ^ 2 := by
  rw [matrixFieldCost_def, map_smul,
    show (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin = LinearMap.id by simp,
    LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_fin1_eq_abs, PiLp.sub_apply, sq_abs]

private lemma realMatrixFieldOptQuantError_eq_zero_of_seq
    {U K : Set (EuclideanSpace ℝ (Fin 1))}
    {S : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    (hPos : ∀ x ∈ U, (S x).PosDef)
    (P : Measure (EuclideanSpace ℝ (Fin 1))) [IsFiniteMeasure P] (hPK : P Kᶜ = 0)
    {a : ℕ → EuclideanSpace ℝ (Fin 1)} (haU : ∀ k, a k ∈ U)
    {B : ℕ → ℝ} (hBtend : Tendsto B atTop (𝓝 0))
    (hcost : ∀ k, ∀ ξ ∈ K, matrixFieldCost S ξ (a k) ≤ B k)
    {n : ℕ} (hn : 1 ≤ n) :
    realMatrixFieldOptQuantError S P U 2 n = 0 := by
  have hdist0 : matrixFieldOptQuantDistortion S P U 2 n = 0 := by
    refine nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hBtend)
        (Or.inr (measure_ne_top P Set.univ)) |>.trans_eq (by simp)) fun k ↦ ?_)
    have hsub : (({a k} : Finset _) : Set _) ⊆ U := by simpa using haU k
    refine (matrixFieldOptQuantDistortion_le_of_subset S P U 2 hsub
      (Finset.singleton_nonempty (a k)) (by simpa using hn)).trans ?_
    rw [matrixFieldQuantDistortion_eq_lintegral_rpow_div_two
      (fun x hx ↦ (hPos x hx).posSemidef) P zero_lt_two hsub (Finset.singleton_nonempty (a k))]
    refine (lintegral_mono_ae ((ae_iff.mpr hPK).mono fun ξ hξ ↦ ?_)).trans_eq
      (lintegral_const (ENNReal.ofReal (B k)))
    simp only [Finset.inf'_singleton, div_self (two_ne_zero' ℝ), Real.rpow_one]
    exact ENNReal.ofReal_le_ofReal (hcost k ξ hξ)
  rw [realMatrixFieldOptQuantError_def, matrixFieldOptQuantError_def, optQuantizationError_def,
    ← matrixFieldOptQuantDistortion_def, hdist0, ENNReal.zero_rpow_of_pos (by positivity),
    ENNReal.toReal_zero]

private lemma realMatrixFieldZadorConst_pos_on_box1D
    {U : Set (EuclideanSpace ℝ (Fin 1))}
    {S : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ} (hS_cont : ContinuousOn S U)
    (x0 : EuclideanSpace ℝ (Fin 1)) (hsub : boxClosed x0 1 ⊆ U)
    {c_det : ℝ} (hc_det : 0 < c_det) (hdet : ∀ ξ ∈ box x0 1, c_det ≤ (S ξ).det) :
    0 < realMatrixFieldZadorConst S (boxUniformMeasure x0 1) 2 ^ (1 / (2 : ℝ)) := by
  let P := boxUniformMeasure x0 1
  refine Real.rpow_pos_of_pos ?_ _
  rw [realMatrixFieldZadorConst_def]
  have hQ_pos : 0 < hypercubeConstant 1 (normSeminorm ℝ (EuclideanSpace ℝ (Fin 1))) 2 :=
    hypercubeConstant_pos le_rfl _ (fun _ h ↦ norm_eq_zero.mp h) zero_lt_two
  refine mul_pos hQ_pos (Real.rpow_pos_of_pos ?_ _)
  have hP_wd : P = volume.withDensity ((box x0 1).indicator 1) := by
    dsimp only [P]
    rw [boxUniformMeasure_eq_smul_volume_restrict x0 zero_lt_one, one_pow, inv_one,
      ENNReal.ofReal_one, one_smul, withDensity_indicator (measurableSet_box x0 1),
      withDensity_one, Measure.restrict_congr_set (box_ae_eq_boxClosed x0 1)]
  have hrn : P.rnDeriv volume =ᵐ[volume] (box x0 1).indicator 1 := by
    rw [hP_wd]
    exact Measure.rnDeriv_withDensity volume (measurable_one.indicator (measurableSet_box x0 1))
  let d_r : ℝ := ((1 : ℕ) : ℝ)
  let p : ℝ := d_r / (d_r + 2)
  have hp : 0 < p := by dsimp [p, d_r]; positivity
  let g_int := fun ξ : EuclideanSpace ℝ (Fin 1) ↦
    ((S ξ).det ^ ((2 : ℝ) / (2 * d_r)) * (P.rnDeriv volume ξ).toReal) ^ p
  have hg_ae : g_int =ᵐ[volume] (box x0 1).indicator
      (fun ξ ↦ ((S ξ).det ^ ((2 : ℝ) / (2 * d_r))) ^ p) := hrn.mono fun ξ hξ ↦ by
    dsimp only [g_int]; rw [hξ]
    by_cases hm : ξ ∈ box x0 1
    · simp [hm]
    · simp [hm, Real.zero_rpow hp.ne']
  change 0 < ∫ ξ, g_int ξ
  rw [integral_congr_ae hg_ae, integral_indicator (measurableSet_box x0 1)]
  have hge : ∀ ξ ∈ box x0 1, c_det ^ p ≤ ((S ξ).det ^ ((2 : ℝ) / (2 * d_r))) ^ p :=
    fun ξ hξ ↦ by
      have hd1 : (2 : ℝ) / (2 * d_r) = 1 := by dsimp [d_r]; norm_num
      rw [hd1, Real.rpow_one]
      exact Real.rpow_le_rpow hc_det.le (hdet ξ hξ) hp.le
  have hint_on : IntegrableOn
      (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ ((S ξ).det ^ ((2 : ℝ) / (2 * d_r))) ^ p)
      (box x0 1) volume := by
    have hcont : ContinuousOn
        (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ ((S ξ).det ^ ((2 : ℝ) / (2 * d_r))) ^ p)
        (boxClosed x0 1) :=
      (((Continuous.matrix_det continuous_id).comp_continuousOn (hS_cont.mono hsub)).rpow_const
        fun _ _ ↦ Or.inr (by positivity : (0 : ℝ) ≤ (2 : ℝ) / (2 * d_r))).rpow_const
          fun _ _ ↦ Or.inr hp.le
    exact (hcont.integrableOn_compact (isCompact_boxClosed x0 1)).mono_set
      (box_subset_boxClosed x0 1)
  have hvol_pos : (0 : ℝ) < ∫ _ξ in box x0 1, c_det ^ p := by
    rw [setIntegral_const, Measure.real, volume_box x0 zero_le_one, one_pow, ENNReal.ofReal_one,
      ENNReal.toReal_one, one_smul]
    exact Real.rpow_pos_of_pos hc_det p
  exact hvol_pos.trans_le (setIntegral_mono_on
    (integrableOn_const (by
      rw [volume_box x0 zero_le_one, one_pow, ENNReal.ofReal_one]; exact ENNReal.one_lt_top.ne))
    hint_on (measurableSet_box x0 1) hge)

private lemma boxUniformMeasure_moment_lt_top (x0 : EuclideanSpace ℝ (Fin 1)) :
    ∫⁻ ξ, ‖ξ‖ₑ ^ ((2 : ℝ) + 1) ∂(boxUniformMeasure x0 1) < ⊤ := by
  let P := boxUniformMeasure x0 1
  have hsupp : P (boxClosed x0 1)ᶜ = 0 := by
    dsimp only [P]
    rw [boxUniformMeasure_eq_smul_volume_restrict x0 zero_lt_one, smul_apply,
      Measure.restrict_apply' (measurableSet_boxClosed x0 1), Set.compl_inter_self, measure_empty,
      smul_zero]
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ ‖ξ‖ ^ ((2 : ℝ) + 1)) :=
    continuous_norm.rpow_const fun _ ↦ Or.inr (by positivity)
  obtain ⟨ξ₁, _, hmax⟩ := (isCompact_boxClosed x0 1).exists_isMaxOn
    ⟨x0, fun _ ↦ ⟨le_rfl, by linarith⟩⟩ hcont.continuousOn
  refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal (‖ξ₁‖ ^ ((2 : ℝ) + 1)))
    ((ae_iff.mpr hsupp).mono fun ξ hξ ↦ ?_)).trans_lt ?_
  · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg ξ) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hmax hξ)
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P _)

/-- **Standing-Hypothesis Non-Vacuity (`thm:ZadorFields`, `Zador_Article.tex:2466-2502`)**:
the literal standing and local hypotheses of `thm:ZadorFields(a)` (both `(i)` and `(ii)`) and
`thm:ZadorFields(b)` are jointly satisfiable with strictly positive Zador constant (`S = 1`,
`P = unitCubeMeasure 1`). -/
theorem nonvacuity_zadorFields_literal_hypotheses :
    let U : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let S : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let P : Measure (EuclideanSpace ℝ (Fin 1)) := unitCubeMeasure 1
    IsOpen U ∧ Convex ℝ U ∧ U.Nonempty ∧
      ContinuousOn S U ∧ (∀ x ∈ U, (S x).PosDef) ∧
      IsProbabilityMeasure P ∧ P Uᶜ = 0 ∧
      (∃ K, IsCompact K ∧ K ⊆ U ∧ P Kᶜ = 0) ∧
      (∀ x ∈ U, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S x)‖ ≤ 1) ∧
      ∫⁻ ξ, ‖ξ‖ₑ ^ ((2 : ℝ) + 1) ∂P < ⊤ ∧
      0 < realMatrixFieldZadorConst S P 2 ^ (1 / (2 : ℝ)) := by
  intro U S P
  have hbox_supp : P (boxClosed 0 1)ᶜ = 0 := by
    dsimp only [P]
    rw [← boxUniformMeasure_zero_one 1,
      boxUniformMeasure_eq_smul_volume_restrict 0 zero_lt_one, smul_apply,
      Measure.restrict_apply' (measurableSet_boxClosed 0 1), Set.compl_inter_self, measure_empty,
      smul_zero]
  refine ⟨isOpen_univ, convex_univ, ⟨0, trivial⟩, continuousOn_const,
    fun _ _ ↦ Matrix.PosDef.one, inferInstance, by simp [U],
    ⟨boxClosed 0 1, isCompact_boxClosed 0 1, Set.subset_univ _, hbox_supp⟩,
    fun _ _ ↦ by simp [S],
    by
      rw [show P = boxUniformMeasure 0 1 from (boxUniformMeasure_zero_one 1).symm]
      exact boxUniformMeasure_moment_lt_top 0,
    ?_⟩
  rw [show P = boxUniformMeasure 0 1 from (boxUniformMeasure_zero_one 1).symm]
  exact realMatrixFieldZadorConst_pos_on_box1D continuousOn_const 0 (Set.subset_univ _)
    zero_lt_one fun _ _ ↦ by simp

/-- **Counterexample 1A (`thm:ZadorFields`, Unbounded `U = ℝ`, `Zador_Article.tex:2466-2502`)**:
`S(x) = (1 + x^4)⁻¹ • 1` on `U = ℝ` with `P = unitCubeMeasure 1` (`r = 2, δ = 1`) satisfies EVERY
literal hypothesis of `thm:ZadorFields(a)` (both `(i)` compact support and `(ii)` global operator
norm bound `≤ 1`) and `thm:ZadorFields(b)` with `0 < realMatrixFieldZadorConst S P 2 ^ (1 / 2)`,
yet `realMatrixFieldOptQuantError S P U 2 n = 0` for every `n ≥ 1`, refuting both `(a)` and `(b)`
without boundary/infinity escape control. -/
theorem counterexample_zadorFields_unbounded_without_ellipticity :
    let U : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let S : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun x ↦ ((1 + (x 0) ^ 4)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let P : Measure (EuclideanSpace ℝ (Fin 1)) := unitCubeMeasure 1
    IsOpen U ∧ Convex ℝ U ∧ U.Nonempty ∧
      ContinuousOn S U ∧ (∀ x ∈ U, (S x).PosDef) ∧
      IsProbabilityMeasure P ∧ P Uᶜ = 0 ∧
      (∃ K, IsCompact K ∧ K ⊆ U ∧ P Kᶜ = 0) ∧
      (∀ x ∈ U, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S x)‖ ≤ 1) ∧
      ∫⁻ ξ, ‖ξ‖ₑ ^ ((2 : ℝ) + 1) ∂P < ⊤ ∧
      0 < realMatrixFieldZadorConst S P 2 ^ (1 / (2 : ℝ)) ∧
      (∀ n ≥ 1, realMatrixFieldOptQuantError S P U 2 n = 0) ∧
      ¬ Tendsto (fun n : ℕ ↦
          (n : ℝ) ^ ((1 : ℝ) / (1 : ℝ)) * realMatrixFieldOptQuantError S P U 2 n)
          atTop (𝓝 (realMatrixFieldZadorConst S P 2 ^ (1 / (2 : ℝ)))) ∧
      Filter.liminf (fun n : ℕ ↦
        (n : ℝ) ^ ((1 : ℝ) / (1 : ℝ)) * realMatrixFieldOptQuantError S P U 2 n) atTop <
        realMatrixFieldZadorConst S P 2 ^ (1 / (2 : ℝ)) := by
  intro U S P
  have hS_pos : ∀ x : EuclideanSpace ℝ (Fin 1), 0 < 1 + (x 0) ^ 4 := fun x ↦ by
    nlinarith [sq_nonneg ((x 0) ^ 2)]
  have hS_cont : ContinuousOn S U :=
    ((((continuous_const (y := (1 : ℝ))).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.pow 4)).inv₀
        fun x ↦ (hS_pos x).ne').smul continuous_const).continuousOn
  have hPos : ∀ x ∈ U, (S x).PosDef := fun x _ ↦
    Matrix.PosDef.one.smul (inv_pos.mpr (by positivity))
  have hbox_supp : P (boxClosed 0 1)ᶜ = 0 := by
    dsimp only [P]
    rw [← boxUniformMeasure_zero_one 1,
      boxUniformMeasure_eq_smul_volume_restrict 0 zero_lt_one, smul_apply,
      Measure.restrict_apply' (measurableSet_boxClosed 0 1), Set.compl_inter_self, measure_empty,
      smul_zero]
  have hnorm_S : ∀ x ∈ U, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S x)‖ ≤ 1 := fun x _ ↦ by
    dsimp only [S]
    rw [norm_toEuclideanCLM_smul_one_fin1, abs_of_pos (inv_pos.mpr (by positivity))]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have hZ_pos : 0 < realMatrixFieldZadorConst S P 2 ^ (1 / (2 : ℝ)) := by
    rw [show P = boxUniformMeasure 0 1 from (boxUniformMeasure_zero_one 1).symm]
    refine realMatrixFieldZadorConst_pos_on_box1D hS_cont 0 (Set.subset_univ _)
      (c_det := 1 / 2) (by norm_num) fun ξ hξ ↦ ?_
    dsimp only [S]
    rw [det_smul_one_fin1]
    have h0 := hξ 0
    simp only [PiLp.zero_apply, zero_add, Set.mem_Ico] at h0
    have hpow4 : (ξ 0) ^ 4 ≤ 1 := pow_le_one₀ h0.1 h0.2.le
    rw [one_div]
    exact inv_anti₀ (hS_pos ξ) (by linarith)
  have herr0 : ∀ n ≥ 1, realMatrixFieldOptQuantError S P U 2 n = 0 := fun n hn ↦ by
    refine realMatrixFieldOptQuantError_eq_zero_of_seq hPos P hbox_supp
      (a := fun k : ℕ ↦ pt1D ((k : ℝ) + 2)) (fun _ ↦ trivial)
      (B := fun k : ℕ ↦ 4 / ((k : ℝ) + 2) ^ 2) ?_ ?_ hn
    · have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
      have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) ^ 2) atTop atTop :=
        (h1.atTop_mul_atTop₀ h1).congr fun k ↦ by ring
      exact tendsto_const_nhds.div_atTop h0
    · intro k ξ hξ
      have h0 := hξ 0
      simp only [PiLp.zero_apply, zero_add, Set.mem_Icc] at h0
      dsimp only [S]
      rw [matrixFieldCost_scalar_fin1 (fun t ↦ (1 + t ^ 4)⁻¹)]
      simp only [pt1D_apply]
      have hdiff : (ξ 0 - ((k : ℝ) + 2)) ^ 2 ≤ 4 * ((k : ℝ) + 2) ^ 2 := by
        nlinarith [h0.1, h0.2, Nat.cast_nonneg (α := ℝ) k]
      have hden : ((k : ℝ) + 2) ^ 4 ≤ 1 + ((k : ℝ) + 2) ^ 4 := by linarith
      calc (1 + ((k : ℝ) + 2) ^ 4)⁻¹ * (ξ 0 - ((k : ℝ) + 2)) ^ 2
        _ ≤ (((k : ℝ) + 2) ^ 4)⁻¹ * (4 * ((k : ℝ) + 2) ^ 2) :=
          mul_le_mul (inv_anti₀ (by positivity) hden) hdiff (sq_nonneg _) (by positivity)
        _ = 4 / ((k : ℝ) + 2) ^ 2 := by
          field_simp [(by positivity : (k : ℝ) + 2 ≠ 0)]
  have htend0 : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ ((1 : ℝ) / (1 : ℝ)) * realMatrixFieldOptQuantError S P U 2 n) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [herr0 n hn]
  refine ⟨isOpen_univ, convex_univ, ⟨0, trivial⟩, hS_cont, hPos, inferInstance, by simp [U],
    ⟨boxClosed 0 1, isCompact_boxClosed 0 1, Set.subset_univ _, hbox_supp⟩, hnorm_S,
    by
      rw [show P = boxUniformMeasure 0 1 from (boxUniformMeasure_zero_one 1).symm]
      exact boxUniformMeasure_moment_lt_top 0,
    hZ_pos, herr0, fun ht ↦ hZ_pos.ne' (tendsto_nhds_unique ht htend0), ?_⟩
  rw [htend0.liminf_eq]
  exact hZ_pos

/-- **Counterexample 1B (`thm:ZadorFields`, Bounded `U = (0, 2)`, `Zador_Article.tex:2466-2502`)**:
even on a bounded open convex domain `U = (0, 2) ⊂ ℝ^1`, `S(x) = x^4 • 1` with
`P = boxUniformMeasure (pt1D (1 / 2)) 1` satisfies every literal hypothesis of `thm:ZadorFields(a)`
(both `(i)` and `(ii)`) and `(b)` with `0 < realMatrixFieldZadorConst S P 2 ^ (1 / 2)`, yet
`realMatrixFieldOptQuantError S P U 2 n = 0` for all `n ≥ 1` by placing codewords near `0 ∈ ∂U`. -/
theorem counterexample_zadorFields_bounded_without_ellipticity :
    let U : Set (EuclideanSpace ℝ (Fin 1)) := dom1D (Set.Ioo 0 2)
    let S : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun x ↦ ((x 0) ^ 4) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let P : Measure (EuclideanSpace ℝ (Fin 1)) := boxUniformMeasure (pt1D (1 / 2)) 1
    Bornology.IsBounded U ∧ IsOpen U ∧ Convex ℝ U ∧ U.Nonempty ∧
      ContinuousOn S U ∧ (∀ x ∈ U, (S x).PosDef) ∧
      IsProbabilityMeasure P ∧ P Uᶜ = 0 ∧
      (∃ K, IsCompact K ∧ K ⊆ U ∧ P Kᶜ = 0) ∧
      (∀ x ∈ U, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S x)‖ ≤ 16) ∧
      ∫⁻ ξ, ‖ξ‖ₑ ^ ((2 : ℝ) + 1) ∂P < ⊤ ∧
      0 < realMatrixFieldZadorConst S P 2 ^ (1 / (2 : ℝ)) ∧
      (∀ n ≥ 1, realMatrixFieldOptQuantError S P U 2 n = 0) ∧
      ¬ Tendsto (fun n : ℕ ↦
          (n : ℝ) ^ ((1 : ℝ) / (1 : ℝ)) * realMatrixFieldOptQuantError S P U 2 n)
          atTop (𝓝 (realMatrixFieldZadorConst S P 2 ^ (1 / (2 : ℝ)))) ∧
      Filter.liminf (fun n : ℕ ↦
        (n : ℝ) ^ ((1 : ℝ) / (1 : ℝ)) * realMatrixFieldOptQuantError S P U 2 n) atTop <
        realMatrixFieldZadorConst S P 2 ^ (1 / (2 : ℝ)) := by
  intro U S P
  have hU_bdd : Bornology.IsBounded U :=
    Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨2, fun x hx ↦ by
      have hx0 : 0 < x 0 ∧ x 0 < 2 := by simpa [U] using hx
      rw [mem_closedBall_zero_iff, norm_fin1_eq_abs, abs_of_pos hx0.1]
      exact hx0.2.le⟩
  have hS_cont : ContinuousOn S U :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.pow 4).smul
      continuous_const).continuousOn
  have hPos : ∀ x ∈ U, (S x).PosDef := fun x hx ↦ by
    have hx0 : 0 < x 0 ∧ x 0 < 2 := by simpa [U] using hx
    exact Matrix.PosDef.one.smul (pow_pos hx0.1 4)
  have hK_sub : boxClosed (pt1D (1 / 2)) 1 ⊆ U := fun ξ hξ ↦ by
    have h0 := hξ 0
    simp only [pt1D_apply, Set.mem_Icc] at h0
    dsimp only [U]
    rw [mem_dom1D_iff, Set.mem_Ioo]
    exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
  have hbox_supp : P (boxClosed (pt1D (1 / 2)) 1)ᶜ = 0 := by
    dsimp only [P]
    rw [boxUniformMeasure_eq_smul_volume_restrict _ zero_lt_one, smul_apply,
      Measure.restrict_apply' (measurableSet_boxClosed _ 1), Set.compl_inter_self, measure_empty,
      smul_zero]
  have hPU : P Uᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hK_sub) hbox_supp
  have hnorm_S : ∀ x ∈ U, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S x)‖ ≤ 16 := fun x hx ↦ by
    have hx0 : 0 < x 0 ∧ x 0 < 2 := by simpa [U] using hx
    dsimp only [S]
    rw [norm_toEuclideanCLM_smul_one_fin1, abs_of_pos (pow_pos hx0.1 4)]
    exact (pow_le_pow_left₀ hx0.1.le hx0.2.le 4).trans_eq (by norm_num : (2 : ℝ) ^ 4 = 16)
  have hZ_pos : 0 < realMatrixFieldZadorConst S P 2 ^ (1 / (2 : ℝ)) := by
    refine realMatrixFieldZadorConst_pos_on_box1D hS_cont (pt1D (1 / 2)) hK_sub
      (c_det := 1 / 16) (by norm_num) fun ξ hξ ↦ ?_
    dsimp only [S]
    rw [det_smul_one_fin1]
    have h0 := hξ 0
    simp only [pt1D_apply, Set.mem_Ico] at h0
    exact (by norm_num : (1 / 16 : ℝ) = (1 / 2) ^ 4).trans_le
      (pow_le_pow_left₀ (by norm_num) h0.1 4)
  have herr0 : ∀ n ≥ 1, realMatrixFieldOptQuantError S P U 2 n = 0 := fun n hn ↦ by
    refine realMatrixFieldOptQuantError_eq_zero_of_seq hPos P hbox_supp
      (a := fun k : ℕ ↦ pt1D (1 / ((k : ℝ) + 2)))
      (fun k ↦ by
        rw [mem_dom1D_iff, pt1D_apply]
        exact ⟨by positivity, by
          rw [div_lt_iff₀ (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) k]⟩)
      (B := fun k : ℕ ↦ 4 / ((k : ℝ) + 2) ^ 4) ?_ ?_ hn
    · have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) ^ 4) atTop atTop := by
        have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        exact ((h1.atTop_mul_atTop₀ h1).atTop_mul_atTop₀ (h1.atTop_mul_atTop₀ h1)).congr
          fun k ↦ by ring
      exact tendsto_const_nhds.div_atTop h0
    · intro k ξ hξ
      have h0 := hξ 0
      simp only [pt1D_apply, Set.mem_Icc] at h0
      dsimp only [S]
      rw [matrixFieldCost_scalar_fin1 (fun t ↦ t ^ 4)]
      simp only [pt1D_apply]
      have ha_bounds : 0 ≤ 1 / ((k : ℝ) + 2) ∧ 1 / ((k : ℝ) + 2) ≤ 1 :=
        ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
          (by positivity)⟩
      have hdiff : (ξ 0 - 1 / ((k : ℝ) + 2)) ^ 2 ≤ 4 := by
        nlinarith [h0.1, h0.2, ha_bounds.1, ha_bounds.2]
      calc (1 / ((k : ℝ) + 2)) ^ 4 * (ξ 0 - 1 / ((k : ℝ) + 2)) ^ 2
        _ ≤ (1 / ((k : ℝ) + 2)) ^ 4 * 4 := mul_le_mul_of_nonneg_left hdiff (by positivity)
        _ = 4 / ((k : ℝ) + 2) ^ 4 := by rw [div_pow, one_pow]; ring
  have htend0 : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ ((1 : ℝ) / (1 : ℝ)) * realMatrixFieldOptQuantError S P U 2 n) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [herr0 n hn]
  refine ⟨hU_bdd, isOpen_dom1D isOpen_Ioo, convex_dom1D (convex_Ioo 0 2),
    ⟨pt1D 1, by dsimp only [U]; rw [mem_dom1D_iff, pt1D_apply, Set.mem_Ioo]; norm_num⟩,
    hS_cont, hPos, inferInstance, hPU,
    ⟨boxClosed (pt1D (1 / 2)) 1, isCompact_boxClosed _ 1, hK_sub, hbox_supp⟩,
    hnorm_S, boxUniformMeasure_moment_lt_top (pt1D (1 / 2)), hZ_pos, herr0,
    fun ht ↦ hZ_pos.ne' (tendsto_nhds_unique ht htend0), ?_⟩
  rw [htend0.liminf_eq]
  exact hZ_pos

end MatrixFieldEllipticityCounterexamples

/-! ### 2. Radial `δ = 0` Remark After `thm:reg_zador(a)` (`Zador_Article.tex:399`) -/

section RadialDeltaZeroCounterexample

/-- **Counterexample 2 (`thm:reg_zador(a)` radial `δ = 0` remark, `Zador_Article.tex:399`)**:
on `EuclideanSpace ℝ (Fin 1)` (`d = 1, r = 1, N = normSeminorm`), there exists a symmetric
(`O(1)`-radial) probability measure `P` with finite `1`-st moment (`∫⁻ ξ, ‖ξ‖ₑ^1 ∂P < ⊤`, `δ = 0`)
and `P.rnDeriv volume =ᵐ[volume] 0` (so Zador's asymptotic limit constant is `0`), yet for every
`n ≥ 5`, `1 / 252 ≤ n * realOptQuantizationError (seminormDist N) P Set.univ 1 n`, refuting
convergence to Zador's constant when `δ = 0`. -/
theorem counterexample_regularZador_radial_delta_zero :
    let N := normSeminorm ℝ (EuclideanSpace ℝ (Fin 1))
    ∃ P : Measure (EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure P ∧
      (∀ U_iso : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1), P.map U_iso = P) ∧
      ∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (1 : ℝ) ∂P < ⊤ ∧
      (hypercubeConstant 1 N 1) ^ (1 / (1 : ℝ)) *
        (∫ ξ, (P.rnDeriv volume ξ).toReal ^ ((1 : ℝ) / ((1 : ℝ) + 1))) ^
          (((1 : ℝ) + 1) / ((1 : ℝ) * 1)) = 0 ∧
      (∀ n : ℕ, 5 ≤ n → (1 / 252 : ℝ) ≤
        (n : ℝ) * realOptQuantizationError (seminormDist N) P Set.univ 1 n) ∧
      ¬ Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ ((1 : ℝ) / (1 : ℝ)) *
          realOptQuantizationError (seminormDist N) P Set.univ 1 n)
        atTop (𝓝 ((hypercubeConstant 1 N 1) ^ (1 / (1 : ℝ)) *
          (∫ ξ, (P.rnDeriv volume ξ).toReal ^ ((1 : ℝ) / ((1 : ℝ) + 1))) ^
            (((1 : ℝ) + 1) / ((1 : ℝ) * 1)))) := by
  intro N
  let a : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2
  let w_half : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 2))
  let μ_term : ℕ → Measure (EuclideanSpace ℝ (Fin 1)) := fun m ↦
    w_half m • Measure.dirac (pt1D (a m)) + w_half m • Measure.dirac (pt1D (-a m))
  let P : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.sum μ_term
  have ha_pos : ∀ m : ℕ, 0 < a m := fun m ↦ by dsimp only [a]; positivity
  have hprob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm : ∀ m : ℕ, μ_term m Set.univ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) := fun m ↦ by
      simp only [μ_term, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
      dsimp only [w_half]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    simp_rw [hterm]
    have hof : ∀ m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) =
        ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (1 / 2)) ^ m := fun m ↦ by
      rw [pow_succ', ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num)]
    simp_rw [hof, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hsub : 1 - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
      have h1 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      conv_lhs => rw [← h1]
      exact ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top
    rw [hsub, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      ENNReal.ofReal_ne_top]
  have hradial : ∀ U_iso : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1),
      P.map U_iso = P := fun U_iso ↦ by
    have hpt_smul : ∀ t : ℝ, pt1D t = t • pt1D 1 := fun t ↦ by
      ext i; fin_cases i; simp
    have hu_abs : |(U_iso (pt1D 1)) 0| = 1 := by
      rw [← norm_fin1_eq_abs, U_iso.norm_map, norm_fin1_eq_abs, pt1D_apply, abs_one]
    have hu_cases : (U_iso (pt1D 1)) 0 = 1 ∨ (U_iso (pt1D 1)) 0 = -1 :=
      abs_eq (zero_le_one' ℝ) |>.mp hu_abs
    refine Measure.ext fun s hs ↦ ?_
    have hpre : MeasurableSet (U_iso ⁻¹' s) := U_iso.continuous.measurable hs
    rw [Measure.map_apply U_iso.continuous.measurable hs, Measure.sum_apply _ hpre,
      Measure.sum_apply _ hs]
    refine tsum_congr fun m ↦ ?_
    simp only [μ_term, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hpre, Measure.dirac_apply' _ hs]
    have hind : ∀ t : ℝ,
        (⇑U_iso ⁻¹' s).indicator (1 : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞) (pt1D t) =
          s.indicator 1 (U_iso (pt1D t)) := fun t ↦ by
      by_cases ht : U_iso (pt1D t) ∈ s <;> simp [ht]
    rcases hu_cases with h1 | hneg1
    · have hU_eq : ∀ t : ℝ, U_iso (pt1D t) = pt1D t := fun t ↦ by
        rw [hpt_smul t, U_iso.map_smul]
        ext i; fin_cases i; simp [h1]
      rw [hind, hind, hU_eq (a m), hU_eq (-a m)]
    · have hU_eq : ∀ t : ℝ, U_iso (pt1D t) = pt1D (-t) := fun t ↦ by
        rw [hpt_smul t, U_iso.map_smul]
        ext i; fin_cases i; simp [hneg1]
      rw [hind, hind, hU_eq (a m), hU_eq (-a m), neg_neg, add_comm]
  have hmom : ∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (1 : ℝ) ∂P < ⊤ := by
    dsimp only [P]
    rw [lintegral_sum_measure]
    have hm_val : ∀ m : ℕ, ∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (1 : ℝ) ∂(μ_term m) =
        ENNReal.ofReal (1 / (2 * ((m : ℝ) + 1) ^ 2)) := fun m ↦ by
      have hmeas : Measurable (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
          ENNReal.ofReal (N ξ) ^ (1 : ℝ)) :=
        (continuous_norm.measurable.ennreal_ofReal).pow_const 1
      dsimp only [μ_term]
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac' _ hmeas, lintegral_dirac' _ hmeas]
      simp only [N, smul_eq_mul, ENNReal.rpow_one, coe_normSeminorm, norm_pt1D, abs_neg,
        abs_of_pos (ha_pos m)]
      dsimp only [w_half, a]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
        (by positivity)]
      congr 1
      have hpow : (1 / 2 : ℝ) ^ (m + 2) * (2 : ℝ) ^ m = 1 / 4 := by
        rw [pow_add, mul_assoc, mul_comm ((1 / 2 : ℝ) ^ 2), ← mul_assoc, ← mul_pow]; norm_num
      calc (1 / 2 : ℝ) ^ (m + 2) * ((2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2) +
            (1 / 2 : ℝ) ^ (m + 2) * ((2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2)
        _ = 2 * ((1 / 2 : ℝ) ^ (m + 2) * (2 : ℝ) ^ m) / ((m : ℝ) + 1) ^ 2 := by ring
        _ = 1 / (2 * ((m : ℝ) + 1) ^ 2) := by
          rw [hpow, div_eq_div_iff (by positivity) (by positivity)]; ring
    simp_rw [hm_val]
    refine (ENNReal.tsum_le_of_sum_range_le (c := ENNReal.ofReal 1) fun K ↦ ?_).trans_lt
      ENNReal.ofReal_lt_top
    rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    have htele : ∀ m : ℕ,
        1 / (2 * ((m : ℝ) + 1) ^ 2) ≤ 1 / ((m : ℝ) + 1) - 1 / (((m : ℝ) + 1) + 1) := fun m ↦ by
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2 : (0 : ℝ) < ((m : ℝ) + 1) + 1 := by positivity
      rw [div_sub_div _ _ hm1.ne' hm2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    refine (Finset.sum_le_sum fun m _ ↦ htele m).trans ?_
    have hsum_eq := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) K
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, div_one] at hsum_eq
    rw [hsum_eq]
    linarith [show (0 : ℝ) ≤ 1 / ((K : ℝ) + 1) by positivity]
  have hZ_zero : (hypercubeConstant 1 N 1) ^ (1 / (1 : ℝ)) *
      (∫ ξ, (P.rnDeriv volume ξ).toReal ^ ((1 : ℝ) / ((1 : ℝ) + 1))) ^
        (((1 : ℝ) + 1) / ((1 : ℝ) * 1)) = 0 := by
    let S_atoms : Set (EuclideanSpace ℝ (Fin 1)) :=
      ⋃ m : ℕ, ({pt1D (a m), pt1D (-a m)} : Set (EuclideanSpace ℝ (Fin 1)))
    have hS_cnt : S_atoms.Countable :=
      Set.countable_iUnion fun _ ↦ ((Set.finite_singleton _).insert _).countable
    have hvol0 : volume S_atoms = 0 := hS_cnt.measure_zero volume
    have hP_compl : P S_atomsᶜ = 0 := by
      rw [Measure.sum_apply _ hS_cnt.measurableSet.compl]
      refine tsum_eq_zero_iff.mpr fun m ↦ ?_
      have hm1 : pt1D (a m) ∉ S_atomsᶜ :=
        Set.notMem_compl_iff.mpr (Set.mem_iUnion.mpr ⟨m, Or.inl rfl⟩)
      have hm2 : pt1D (-a m) ∉ S_atomsᶜ :=
        Set.mem_iUnion.mpr ⟨m, Or.inr rfl⟩ |> Set.notMem_compl_iff.mpr
      simp [μ_term, Measure.dirac_apply' _ hS_cnt.measurableSet.compl, hm1, hm2]
    have hrn0 : P.rnDeriv volume =ᵐ[volume] 0 := by
      have hlint0 : ∫⁻ ξ, P.rnDeriv volume ξ ∂volume = 0 := by
        rw [← lintegral_add_compl _ hS_cnt.measurableSet]
        have h1 : ∫⁻ ξ in S_atoms, P.rnDeriv volume ξ ∂volume = 0 := by
          rw [Measure.restrict_eq_zero.mpr hvol0, lintegral_zero_measure]
        have h2 : ∫⁻ ξ in S_atomsᶜ, P.rnDeriv volume ξ ∂volume = 0 := by
          rw [← withDensity_apply _ hS_cnt.measurableSet.compl]
          exact nonpos_iff_eq_zero.mp
            ((Measure.withDensity_rnDeriv_le P volume S_atomsᶜ).trans_eq hP_compl)
        rw [h1, h2, add_zero]
      exact (lintegral_eq_zero_iff (Measure.measurable_rnDeriv P volume)).mp hlint0
    have hint0 : (∫ ξ, (P.rnDeriv volume ξ).toReal ^ ((1 : ℝ) / ((1 : ℝ) + 1))) = 0 :=
      integral_eq_zero_of_ae (hrn0.mono fun ξ hξ ↦ by
        rw [Pi.zero_apply] at hξ
        simp [hξ])
    rw [hint0, Real.zero_rpow (by positivity), mul_zero]
  have ha_step : ∀ m ≥ 5, (72 / 49 : ℝ) * a m ≤ a (m + 1) := fun m hm ↦ by
    dsimp only [a]
    rw [pow_succ (2 : ℝ) m, Nat.cast_add, Nat.cast_one]
    have hm_r : (5 : ℝ) ≤ m := by exact_mod_cast hm
    have hden : 36 * ((m : ℝ) + 1 + 1) ^ 2 ≤ 49 * ((m : ℝ) + 1) ^ 2 := by nlinarith
    rw [div_mul_div_comm,
      show (2 : ℝ) ^ m * 2 / ((m : ℝ) + 1 + 1) ^ 2 =
        (72 * (2 : ℝ) ^ m) / (36 * ((m : ℝ) + 1 + 1) ^ 2) by
          rw [div_eq_div_iff (by positivity) (by positivity)]; ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have ha_mono : ∀ {j k : ℕ}, 5 ≤ j → j ≤ k → a j ≤ a k := by
    intro j k hj hjk
    induction hjk with
    | refl => exact le_rfl
    | @step l hjl ih =>
      have hl5 : 5 ≤ l := hj.trans hjl
      exact ih.trans ((le_mul_of_one_le_left (ha_pos l).le (by norm_num)).trans (ha_step l hl5))
  have ha_gap : ∀ {j k : ℕ}, 5 ≤ j → j < k → (72 / 49 : ℝ) * a j ≤ a k := fun {j} {k} hj hjk ↦
    (ha_step j hj).trans (ha_mono (by omega) hjk)
  have hlow_n : ∀ n : ℕ, 5 ≤ n → (1 / 252 : ℝ) ≤
      (n : ℝ) * realOptQuantizationError (seminormDist N) P Set.univ 1 n := by
    intro n hn5
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hfin_opt : optQuantizationError (seminormDist N) P Set.univ 1 n < ⊤ := by
      rw [optQuantizationError_def, div_one, ENNReal.rpow_one]
      refine (optQuantizationDistortion_le_of_subset _ P Set.univ 1 (Set.subset_univ _)
        (Finset.singleton_nonempty 0) (by simpa using (by omega : 1 ≤ n))).trans_lt ?_
      rw [quantizationDistortion_singleton]
      simpa [seminormDist_apply, sub_zero] using hmom
    have hopt_enn : ENNReal.ofReal (1 / (252 * (n : ℝ))) ≤
        optQuantizationError (seminormDist N) P Set.univ 1 n := by
      rw [optQuantizationError_def, div_one, ENNReal.rpow_one, optQuantizationDistortion_def]
      refine le_iInf fun Γ ↦ le_iInf fun _ ↦ le_iInf fun hΓne ↦ le_iInf fun hcard ↦ ?_
      classical
      let I : Finset ℕ := Finset.Icc 5 (2 * n + 4)
      have hI_card : I.card = 2 * n := by
        dsimp only [I]; rw [Nat.card_Icc]; omega
      let hit : Finset ℕ := I.filter fun m ↦ ∃ c ∈ Γ, |a m - c 0| < (1 / 7) * a m
      let miss : Finset ℕ := I.filter fun m ↦ ¬ ∃ c ∈ Γ, |a m - c 0| < (1 / 7) * a m
      have hdisj : Disjoint hit miss := Finset.disjoint_left.mpr fun m hm1 hm2 ↦
        (Finset.mem_filter.mp hm2).2 (Finset.mem_filter.mp hm1).2
      have hunion : hit ∪ miss = I := by
        ext m; simp only [hit, miss, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left,
          fun hmI ↦ (em _).elim (fun h ↦ Or.inl ⟨hmI, h⟩) (fun h ↦ Or.inr ⟨hmI, h⟩)⟩
      have hpart_card : hit.card + miss.card = 2 * n := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, hI_card]
      have hhit_le : hit.card ≤ Γ.card := by
        let pick : ℕ → EuclideanSpace ℝ (Fin 1) := fun m ↦
          if hm : ∃ c ∈ Γ, |a m - c 0| < (1 / 7) * a m then Classical.choose hm else 0
        refine Finset.card_le_card_of_injOn pick
          (fun m hm ↦ by
            have hex := (Finset.mem_filter.mp hm).2
            simp only [pick, hex, ↓reduceDIte]
            exact (Classical.choose_spec hex).1)
          fun j hj k hk hEq ↦ ?_
        by_contra hne
        have hsep : ∀ {u v : ℕ}, u ∈ (hit : Set ℕ) → v ∈ (hit : Set ℕ) → u < v →
            pick u = pick v → False := fun {u} {v} hu hv huv hp_eq ↦ by
          have huI := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1
          have hex_u := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
          have hex_v := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
          have hu_bd : |a u - (pick u) 0| < (1 / 7) * a u := by
            simp only [pick, hex_u, ↓reduceDIte]; exact (Classical.choose_spec hex_u).2
          have hv_bd : |a v - (pick v) 0| < (1 / 7) * a v := by
            simp only [pick, hex_v, ↓reduceDIte]; exact (Classical.choose_spec hex_v).2
          rw [← hp_eq] at hv_bd
          have hu5 : 5 ≤ u := (Finset.mem_Icc.mp huI).1
          have hgap := ha_gap hu5 huv
          have htri : a v - a u ≤ |a v - (pick u) 0| + |a u - (pick u) 0| :=
            (le_abs_self (a v - a u)).trans
              ((abs_sub_le (a v) ((pick u) 0) (a u)).trans_eq
                (by rw [abs_sub_comm ((pick u) 0) (a u)]))
          linarith [ha_pos v]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hsep hj hk hlt hEq
        · exact hsep hk hj hgt hEq.symm
      have hmiss_card : n ≤ miss.card := by omega
      rw [quantizationDistortion_of_nonempty _ _ _ hΓne]
      dsimp only [P]
      rw [lintegral_sum_measure]
      refine (?_ : ENNReal.ofReal (1 / (252 * (n : ℝ))) ≤
          ∑ m ∈ miss, ∫⁻ ξ, (Γ.inf' hΓne fun c ↦ seminormDist N ξ c) ^ (1 : ℝ) ∂(μ_term m)).trans
        (sum_le_tsum miss)
      have hterm_ge : ∀ m ∈ miss,
          ENNReal.ofReal (1 / (252 * (n : ℝ) ^ 2)) ≤
            ∫⁻ ξ, (Γ.inf' hΓne fun c ↦ seminormDist N ξ c) ^ (1 : ℝ) ∂(μ_term m) := by
        intro m hm
        obtain ⟨hmI, hnot_hit⟩ := Finset.mem_filter.mp hm
        push Not at hnot_hit
        have hm_hi : m ≤ 2 * n + 4 := (Finset.mem_Icc.mp hmI).2
        have hmeas_g : Measurable (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
            (Γ.inf' hΓne fun c ↦ seminormDist N ξ c) ^ (1 : ℝ)) :=
          (measurable_finset_inf'_ennreal hΓne fun c ↦ by
            have heq : (fun ξ ↦ seminormDist N ξ c) = fun ξ ↦ ENNReal.ofReal ‖ξ - c‖ :=
              funext fun ξ ↦ by dsimp only [N]; rw [seminormDist_apply, coe_normSeminorm]
            rw [heq]
            exact (continuous_id.sub continuous_const).norm.measurable.ennreal_ofReal).pow_const 1
        dsimp only [μ_term]
        rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
          lintegral_dirac' _ hmeas_g, lintegral_dirac' _ hmeas_g]
        simp only [smul_eq_mul, ENNReal.rpow_one]
        have hinf_ge : ENNReal.ofReal ((1 / 7) * a m) ≤
            Γ.inf' hΓne fun c ↦ seminormDist N (pt1D (a m)) c :=
          Finset.le_inf' hΓne _ fun c hc ↦ by
            dsimp only [N]
            rw [seminormDist_apply, coe_normSeminorm, norm_fin1_eq_abs, PiLp.sub_apply, pt1D_apply]
            exact ENNReal.ofReal_le_ofReal (hnot_hit c hc)
        refine (?_ : ENNReal.ofReal (1 / (252 * (n : ℝ) ^ 2)) ≤
            w_half m * ENNReal.ofReal ((1 / 7) * a m)).trans
          ((mul_le_mul_right hinf_ge (w_half m)).trans le_self_add)
        dsimp only [w_half, a]
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow : (1 / 2 : ℝ) ^ (m + 2) * ((1 / 7) * ((2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2)) =
            1 / (28 * ((m : ℝ) + 1) ^ 2) := by
          have hp : (1 / 2 : ℝ) ^ (m + 2) * (2 : ℝ) ^ m = 1 / 4 := by
            rw [pow_add, mul_assoc, mul_comm ((1 / 2 : ℝ) ^ 2), ← mul_assoc, ← mul_pow]; norm_num
          calc (1 / 2 : ℝ) ^ (m + 2) * ((1 / 7) * ((2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2))
            _ = (1 / 7) * ((1 / 2 : ℝ) ^ (m + 2) * (2 : ℝ) ^ m) / ((m : ℝ) + 1) ^ 2 := by ring
            _ = 1 / (28 * ((m : ℝ) + 1) ^ 2) := by
              rw [hp, div_eq_div_iff (by positivity) (by positivity)]; ring
        rw [hpow]
        have hm3n : (m : ℝ) + 1 ≤ 3 * (n : ℝ) := by
          have hm_le : (m : ℝ) ≤ 2 * (n : ℝ) + 4 := by exact_mod_cast hm_hi
          have hn5_r : (5 : ℝ) ≤ n := by exact_mod_cast hn5
          linarith
        have hsq_le : 28 * ((m : ℝ) + 1) ^ 2 ≤ 252 * (n : ℝ) ^ 2 := by
          nlinarith [hm3n, Nat.cast_nonneg (α := ℝ) m]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) hsq_le
      calc ENNReal.ofReal (1 / (252 * (n : ℝ)))
        _ = ENNReal.ofReal ((n : ℝ) * (1 / (252 * (n : ℝ) ^ 2))) := by
          congr 1; field_simp [hn_pos.ne']
        _ = (n : ℝ≥0∞) * ENNReal.ofReal (1 / (252 * (n : ℝ) ^ 2)) := by
          rw [ENNReal.ofReal_mul hn_pos.le, ENNReal.ofReal_natCast]
        _ ≤ (miss.card : ℝ≥0∞) * ENNReal.ofReal (1 / (252 * (n : ℝ) ^ 2)) :=
          mul_le_mul_left (Nat.cast_le.mpr hmiss_card) _
        _ = ∑ _m ∈ miss, ENNReal.ofReal (1 / (252 * (n : ℝ) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ m ∈ miss, ∫⁻ ξ, (Γ.inf' hΓne fun c ↦ seminormDist N ξ c) ^ (1 : ℝ) ∂(μ_term m) :=
          Finset.sum_le_sum hterm_ge
    have hreal : 1 / (252 * (n : ℝ)) ≤
        realOptQuantizationError (seminormDist N) P Set.univ 1 n := by
      rw [realOptQuantizationError_def]
      exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
        (ENNReal.toReal_mono hfin_opt.ne hopt_enn)
    calc (1 / 252 : ℝ)
      _ = (n : ℝ) * (1 / (252 * (n : ℝ))) := by field_simp [hn_pos.ne']
      _ ≤ (n : ℝ) * realOptQuantizationError (seminormDist N) P Set.univ 1 n :=
        mul_le_mul_of_nonneg_left hreal hn_pos.le
  refine ⟨P, hprob, hradial, hmom, hZ_zero, hlow_n, fun ht ↦ ?_⟩
  rw [hZ_zero] at ht
  have hev_lt := ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 252))
  obtain ⟨n, hn5, hlt⟩ := (eventually_ge_atTop 5 |>.and hev_lt).exists
  simp only [div_one, Real.rpow_one] at hlt
  linarith [hlow_n n hn5]

end RadialDeltaZeroCounterexample

/-! ### 3. 1D Unit-Interval Codebook Indexing & `Q_r([0, 1])` Exponent (`thm:reg_zador(c)`) -/

section UnitIntervalErrata

/-- **Counterexample 3 (`thm:reg_zador(c)` & `Zador_Article.tex:408-417`)**:
1. Indexing `{(2k - 1) / (2n) | k = 0, ..., n}` over `Finset.Icc 0 n` produces `n + 1` points
   (violating `card ≤ n`) and includes `-1 / (2n) ∉ unitCube 1` at `k = 0`, whereas `k ∈ [1, n]`
   coincides with `stdQuantizerFin1 n` (the unique optimal `n`-quantizer in `unitCube 1`).
2. At `r = 2`, the literal expression `1 / (2^r * (r + 1)^(1/r))` in `Zador_Article.tex:415` does
   not equal `hypercubeConstant 1 absSeminorm1 2 = 1 / 12` (whereas `1 / (2^r * (r + 1)) = 1 / 12`).
-/
theorem counterexample_unitInterval_k_zero_and_Qr_exponent :
    (∀ {n : ℕ}, 1 ≤ n →
      let Γ_lit := (Finset.Icc 0 n).image
        (fun k : ℕ ↦ pt1D ((2 * (k : ℝ) - 1) / (2 * (n : ℝ))))
      Γ_lit.card = n + 1 ∧ ¬ (Γ_lit.card ≤ n) ∧
        pt1D (-1 / (2 * (n : ℝ))) ∈ Γ_lit ∧ pt1D (-1 / (2 * (n : ℝ))) ∉ unitCube 1 ∧
        (Finset.Icc 1 n).image (fun k : ℕ ↦ pt1D ((2 * (k : ℝ) - 1) / (2 * (n : ℝ)))) =
          stdQuantizerFin1 n) ∧
    hypercubeConstant 1 absSeminorm1 2 = 1 / 12 ∧
    (1 : ℝ) / ((2 : ℝ) ^ (2 : ℝ) * ((2 : ℝ) + 1) ^ (1 / (2 : ℝ))) ≠
      hypercubeConstant 1 absSeminorm1 2 := by
  refine ⟨fun {n} hn ↦ ?_, ?_, ?_⟩
  · intro Γ_lit
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hinj : Function.Injective (fun k : ℕ ↦ pt1D ((2 * (k : ℝ) - 1) / (2 * (n : ℝ)))) :=
      fun j k hEq ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hEq
        simp only [pt1D_apply] at h0
        have hmul := congrArg (fun t ↦ t * (2 * (n : ℝ))) h0
        simp only [div_mul_cancel₀ _ (by positivity : (2 * (n : ℝ)) ≠ 0)] at hmul
        exact Nat.cast_injective (by linarith : (j : ℝ) = (k : ℝ))
    have hcard : Γ_lit.card = n + 1 := by
      dsimp only [Γ_lit]
      rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]; omega
    have hmem0 : pt1D (-1 / (2 * (n : ℝ))) ∈ Γ_lit := by
      refine Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩, ?_⟩
      congr 1; norm_num
    have hnot_cube : pt1D (-1 / (2 * (n : ℝ))) ∉ unitCube 1 := fun hmem ↦ by
      rw [unitCube_eq_boxClosed] at hmem
      have h0 := (hmem 0).1
      simp only [PiLp.zero_apply, pt1D_apply] at h0
      have hneg : -1 / (2 * (n : ℝ)) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
      linarith
    have hIcc1 : (Finset.Icc 1 n).image (fun k : ℕ ↦ pt1D ((2 * (k : ℝ) - 1) / (2 * (n : ℝ)))) =
        stdQuantizerFin1 n := by
      ext v
      simp only [Finset.mem_image, Finset.mem_Icc, stdQuantizerFin1_def, stdQuantizer1D_def,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
        refine ⟨_, ⟨⟨k - 1, by omega⟩, rfl⟩, ?_⟩
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
        ext i; fin_cases i
        dsimp only
        simp only [hcast, pt1D_apply]
        ring
      · rintro ⟨t, ⟨j, rfl⟩, rfl⟩
        refine ⟨(j : ℕ) + 1, ⟨by omega, by omega⟩, ?_⟩
        ext i; fin_cases i
        simp only [pt1D_apply]
        push_cast; ring
    exact ⟨hcard, by omega, hmem0, hnot_cube, hIcc1⟩
  · rw [hypercubeConstant_one_abs zero_lt_two]; norm_num
  · rw [hypercubeConstant_one_abs zero_lt_two]
    intro hEq
    have hsq3 : (((3 : ℝ) ^ (1 / (2 : ℝ))) ^ 2) = 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hne : (2 : ℝ) ^ (2 : ℝ) * ((2 : ℝ) + 1) ^ (1 / (2 : ℝ)) ≠ 0 := by positivity
    have hinv : (2 : ℝ) ^ (2 : ℝ) * ((2 : ℝ) + 1) ^ (1 / (2 : ℝ)) = 12 := by
      field_simp [hne] at hEq
      linarith
    have hp2 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    have h3 : (2 : ℝ) + 1 = 3 := by norm_num
    rw [hp2, h3] at hinv
    have hsq := congrArg (· ^ 2) hinv
    rw [mul_pow, hsq3] at hsq
    norm_num at hsq

end UnitIntervalErrata

/-! ### 4. Quotient Master Equation Denominator for `r > 2` (`thm:Existence-r-bis(b)`) -/

section MasterEquationAtomicDenominator

/-- **Counterexample 4 (`thm:Existence-r-bis(b)`, `eq:rMastereqbis`, `Zador_Article.tex:703`)**:
for `d = 1, r = 3 > 2, n = 2, U = ℝ, F(x) = ‖x‖^2` and the two-atom probability measure
`P = (1/2) δ_0 + (1/2) δ_2`, every hypothesis of `thm:Existence-r-bis` holds (including
`2 ≤ (P.support ∩ U).encard`), and `α = ![pt1D 0, pt1D 2]` is an optimal `2`-quantizer with
`Function.Injective α` and `0 < P (interior (bregmanVoronoiCell F U α 1))`, yet the denominator
`∫_{C_1(α)} φ_F(ξ, α_1)^(r/2 - 1) ∂P` vanishes and the literal quotient formula fails (`α 1 ≠ 0`).
-/
theorem counterexample_masterEq_r_gt_two_atomic_zero_denom :
    let U : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
    let c_half : ℝ≥0∞ := ENNReal.ofReal (1 / 2)
    let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
      c_half • Measure.dirac (pt1D 0) + c_half • Measure.dirac (pt1D 2)
    let α : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![pt1D 0, pt1D 2]
    IsOpen U ∧ Convex ℝ U ∧ ContDiffOn ℝ 2 F U ∧ (∀ x ∈ U, (hessianMatrix F x).PosDef) ∧
      (∀ z ∈ frontier U, HasPosDefHessianLimitAt F U z ∨ HasBregmanSupAt F U (𝓝[U] z)) ∧
      (¬ Bornology.IsBounded U → HasBregmanSupAt F U (Filter.cocompact _ ⊓ 𝓟 U)) ∧
      IsProbabilityMeasure P ∧ P Uᶜ = 0 ∧
      ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ ((3 : ℝ) / 2) ∂P < ⊤ ∧
      ((2 : ℕ∞) ≤ (P.support ∩ U).encard) ∧
      (∀ i, α i ∈ U) ∧ Function.Injective α ∧
      (∀ y : Fin 2 → EuclideanSpace ℝ (Fin 1), (∀ i, y i ∈ U) →
        realBregmanTupleDistortion F P 3 α ≤ realBregmanTupleDistortion F P 3 y) ∧
      0 < P (interior (bregmanVoronoiCell F U α 1)) ∧
      (∫ ξ in bregmanVoronoiCell F U α 1, bregmanDiv F ξ (α 1) ^ ((3 : ℝ) / 2 - 1) ∂P) = 0 ∧
      α 1 ≠ (∫ ξ in bregmanVoronoiCell F U α 1, bregmanDiv F ξ (α 1) ^ ((3 : ℝ) / 2 - 1) ∂P)⁻¹ •
        ∫ ξ in bregmanVoronoiCell F U α 1,
          bregmanDiv F ξ (α 1) ^ ((3 : ℝ) / 2 - 1) • ξ ∂P := by
  intro U F c_half P α
  have hF_c2 : ContDiffOn ℝ 2 F U :=
    ((contDiff_norm_sq ℝ).of_le (le_top : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffOn
  have hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef := fun x _ ↦
    (exampleHD_quadratic x x P 3 ∅ 1).2.2.1
  have hdiv : ∀ ξ x, bregmanDiv F ξ x = ‖ξ - x‖ ^ 2 := fun ξ x ↦
    (exampleHD_quadratic ξ x P 3 ∅ 1).1
  have hsup : HasBregmanSupAt F U (Filter.cocompact _ ⊓ 𝓟 U) := by
    rw [hasBregmanSupAt_iff]
    intro ξ _ y _
    simp only [U, principal_univ, inf_top_eq]
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    refine Filter.mem_cocompact.mpr ⟨Metric.closedBall 0 (‖ξ‖ + ‖ξ - y‖ + 1),
      isCompact_closedBall _ _, fun x hx ↦ ?_⟩
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have htri : ‖ξ - y‖ < ‖ξ - x‖ := by
      have h1 := norm_sub_norm_le x ξ
      rw [norm_sub_rev] at h1; linarith
    simp only [Set.mem_ofPred_eq]
    rw [hdiv ξ y, hdiv ξ x]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) htri.le 2)
  have hch_pos : 0 < c_half := ENNReal.ofReal_pos.mpr (by norm_num)
  have hprob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, c_half, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ ((3 : ℝ) / 2) ∂P < ⊤ := by
    have hm : Measurable (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ ((3 : ℝ) / 2)) :=
      (((continuous_norm.pow 2).abs.max continuous_norm).measurable.ennreal_ofReal).pow_const _
    simp only [P, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul,
      lintegral_dirac' _ hm]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
        ENNReal.ofReal_ne_top),
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
        ENNReal.ofReal_ne_top)⟩
  have h0_ne_2 : pt1D 0 ≠ pt1D 2 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    norm_num at this
  have hinj : Function.Injective α := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij h0_ne_2
    · exact absurd hij.symm h0_ne_2
    · rfl
  have hsupp_0 : pt1D 0 ∈ P.support := by
    by_contra hnot
    have h0 : P {pt1D 0} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hnot) P.measure_compl_support
    have hdir : Measure.dirac (pt1D 0) {pt1D 0} = 1 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem rfl,
        Pi.one_apply]
    simp only [P, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul, hdir, mul_one] at h0
    exact hch_pos.ne' (nonpos_iff_eq_zero.mp (le_self_add.trans_eq h0))
  have hsupp_2 : pt1D 2 ∈ P.support := by
    by_contra hnot
    have h0 : P {pt1D 2} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hnot) P.measure_compl_support
    have hdir : Measure.dirac (pt1D 2) {pt1D 2} = 1 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem rfl,
        Pi.one_apply]
    simp only [P, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul, hdir, mul_one] at h0
    exact hch_pos.ne' (nonpos_iff_eq_zero.mp (le_add_self.trans_eq h0))
  have hencard : (2 : ℕ∞) ≤ (P.support ∩ U).encard := by
    refine (Set.le_encard_iff_exists_fin_injective (P.support ∩ U) 2).mpr
      ⟨α, fun i ↦ ?_, hinj⟩
    fin_cases i
    · exact ⟨hsupp_0, trivial⟩
    · exact ⟨hsupp_2, trivial⟩
  have hdist0 : realBregmanTupleDistortion F P 3 α = 0 := by
    have henn0 : bregmanTupleDistortion F P 3 α = 0 := by
      rw [bregmanTupleDistortion_def, bregmanQuantDistortion_def]
      let Γ := Finset.univ.image α
      have hΓne : Γ.Nonempty := Finset.univ_nonempty.image α
      rw [quantizationDistortion_of_nonempty _ _ _ hΓne]
      have hsq : bregmanSqrtDist F = edist := by
        ext u v
        rw [bregmanSqrtDist_def, hdiv, Real.sqrt_sq (norm_nonneg _), edist_dist, dist_eq_norm]
      have hm_g : Measurable (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
          (Γ.inf' hΓne fun a ↦ bregmanSqrtDist F ξ a) ^ (3 : ℝ)) := by
        rw [hsq]
        exact (measurable_finset_inf'_ennreal hΓne fun a ↦
          (Continuous.edist continuous_id continuous_const).measurable).pow_const 3
      simp only [P, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul,
        lintegral_dirac' _ hm_g]
      have h0_mem : pt1D 0 ∈ Γ := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
      have h2_mem : pt1D 2 ∈ Γ := Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩
      have hinf0 : (Γ.inf' hΓne fun a ↦ bregmanSqrtDist F (pt1D 0) a) = 0 :=
        nonpos_iff_eq_zero.mp ((Finset.inf'_le _ h0_mem).trans_eq
          (by rw [bregmanSqrtDist_def, bregmanDiv_self, Real.sqrt_zero, ENNReal.ofReal_zero]))
      have hinf2 : (Γ.inf' hΓne fun a ↦ bregmanSqrtDist F (pt1D 2) a) = 0 :=
        nonpos_iff_eq_zero.mp ((Finset.inf'_le _ h2_mem).trans_eq
          (by rw [bregmanSqrtDist_def, bregmanDiv_self, Real.sqrt_zero, ENNReal.ofReal_zero]))
      rw [hinf0, hinf2, ENNReal.zero_rpow_of_pos (by positivity), mul_zero, add_zero]
    rw [realBregmanTupleDistortion_def, henn0, ENNReal.toReal_zero]
  have hopt : ∀ y : Fin 2 → EuclideanSpace ℝ (Fin 1), (∀ i, y i ∈ U) →
      realBregmanTupleDistortion F P 3 α ≤ realBregmanTupleDistortion F P 3 y := fun y _ ↦ by
    rw [hdist0, realBregmanTupleDistortion_def]; exact ENNReal.toReal_nonneg
  have h2_open : pt1D 2 ∈ bregmanVoronoiOpen F U α 1 := by
    rw [mem_bregmanVoronoiOpen_iff]
    refine ⟨trivial, fun j hj ↦ ?_⟩
    fin_cases j
    · simp only [α, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, hdiv,
        sub_self, norm_zero]
      rw [norm_fin1_eq_abs, PiLp.sub_apply, pt1D_apply, pt1D_apply]
      norm_num
    · exact absurd rfl hj
  have hstrict := strictConvexOn_of_hessianMatrix_posDef isOpen_univ convex_univ hF_c2 hPos
  have hopen_isOpen : IsOpen (bregmanVoronoiOpen F U α 1) := by
    rw [← interior_bregmanVoronoiClosed_eq hstrict isOpen_univ
      (hF_c2.differentiableOn two_ne_zero) (fun _ ↦ trivial) 1]
    exact isOpen_interior
  have hopen_sub : bregmanVoronoiOpen F U α 1 ⊆ interior (bregmanVoronoiCell F U α 1) :=
    interior_maximal (bregmanVoronoiOpen_subset_cell_of_ne_lt F U α fun j hji hEq ↦
      hji.ne (hinj hEq)) hopen_isOpen
  have h2_int : pt1D 2 ∈ interior (bregmanVoronoiCell F U α 1) := hopen_sub h2_open
  have hpos_int : 0 < P (interior (bregmanVoronoiCell F U α 1)) := by
    have hdir : Measure.dirac (pt1D 2) (interior (bregmanVoronoiCell F U α 1)) = 1 := by
      rw [Measure.dirac_apply' _ isOpen_interior.measurableSet, Set.indicator_of_mem h2_int,
        Pi.one_apply]
    simp only [P, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul, hdir, mul_one]
    exact lt_of_lt_of_le hch_pos le_add_self
  have h0_not_C1 : pt1D 0 ∉ bregmanVoronoiCell F U α 1 := fun hmem ↦ by
    have hcl := (mem_bregmanVoronoiClosed_iff.mp
      (bregmanVoronoiCell_subset_closed F U α 1 hmem)).2 0
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, hdiv,
      sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hcl
    rw [norm_fin1_eq_abs] at hcl
    simp at hcl
  have h2_C1 : pt1D 2 ∈ bregmanVoronoiCell F U α 1 := interior_subset h2_int
  have hrestr : P.restrict (bregmanVoronoiCell F U α 1) = c_half • Measure.dirac (pt1D 2) := by
    have hCM : MeasurableSet (bregmanVoronoiCell F U α 1) :=
      measurableSet_bregmanVoronoiCell F MeasurableSet.univ α 1
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.restrict_apply hs]
    have hsm : MeasurableSet (s ∩ bregmanVoronoiCell F U α 1) := hs.inter hCM
    have h0_not : pt1D 0 ∉ s ∩ bregmanVoronoiCell F U α 1 := fun h ↦ h0_not_C1 h.2
    have h2_iff : pt1D 2 ∈ s ∩ bregmanVoronoiCell F U α 1 ↔ pt1D 2 ∈ s :=
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, h2_C1⟩⟩
    simp only [P, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hsm, Measure.dirac_apply' _ hs, Set.indicator_of_notMem h0_not,
      mul_zero, zero_add]
    by_cases h2s : pt1D 2 ∈ s
    · simp [h2s, h2_iff.mpr h2s]
    · simp [h2s, mt h2_iff.mp h2s]
  have hden0 : (∫ ξ in bregmanVoronoiCell F U α 1,
      bregmanDiv F ξ (α 1) ^ ((3 : ℝ) / 2 - 1) ∂P) = 0 := by
    rw [hrestr, integral_smul_measure,
      integral_dirac' (fun ξ ↦ bregmanDiv F ξ (α 1) ^ ((3 : ℝ) / 2 - 1)) (pt1D 2) (by
        simp_rw [hdiv]
        exact ((continuous_id.sub continuous_const).norm.pow 2 |>.rpow_const
          fun _ ↦ Or.inr (by norm_num)).stronglyMeasurable)]
    simp [α, bregmanDiv_self, Real.zero_rpow (by norm_num : (3 : ℝ) / 2 - 1 ≠ 0)]
  refine ⟨isOpen_univ, convex_univ, hF_c2, hPos, by simp [U, frontier_univ], fun _ ↦ hsup,
    hprob, by simp [U], hmom, hencard, fun _ ↦ trivial, hinj, hopt, hpos_int, hden0, ?_⟩
  rw [hden0, inv_zero, zero_smul]
  intro hEq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hEq
  simp [α] at h0

end MasterEquationAtomicDenominator

/-! ### 5. Multiplicative `f`-Marginal & Softmax Typos (`Zador_Article.tex:826, 829, 1104-1108`) -/

section MultiplicativeAndSoftmaxCounterexamples

/-- **Counterexample 5 (`Zador_Article.tex:826, 829, 1104-1108`)**:
1. Although `f(t) = t^2` is strictly convex on `ℝ`, `F(x_0, x_1) = x_0^2 * x_1^2` is NOT convex on
   `ℝ^2` and `(hessianMatrix F ![1, 1]).PosDef` is false.
2. Even for the strictly convex `(0, ∞)^2` witness `f(t) = t⁻¹` (`F(x_0, x_1) = (x_0 x_1)⁻¹`), at
   `ξ = ![2, 2], x = ![1, 1]` the true Bregman divergence `bregmanDiv F ξ x` disagrees with BOTH
   active formulas in `Zador_Article.tex:826` (`∑_i φ_f(ξ_i, x_i) ∏_{j ≠ i} φ_f(ξ_i, x_j)`) and
   `Zador_Article.tex:1106` (`∑_i φ_f(ξ_i, x_i) ∏_{j ≠ i} f(x_j)`).
3. For softmax `F_λ` (`λ = 2, d = 1`) with the strictly convex generator `f(t) = t^2` at
   `ξ = pt1D 1, x = pt1D (1 / 2)`, the extra `λ` factor in `Zador_Article.tex:829` disagrees with
   `bregmanDiv F_λ ξ x` (`1 / 4 ≠ -1 / 4`). -/
theorem counterexample_multiplicative_marginal_and_softmax_typos :
    (StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) ∧
      ¬ ConvexOn ℝ Set.univ
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 * (x 1) ^ 2) ∧
      ¬ (hessianMatrix (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 * (x 1) ^ 2)
        (WithLp.toLp 2 ![1, 1])).PosDef) ∧
    (let f := fun t : ℝ ↦ t⁻¹
     let f' := fun t : ℝ ↦ -(t ^ 2)⁻¹
     let F := fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0) * f (y 1)
     let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
     let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
     bregmanDiv F ξ x ≠
       (f (ξ 0) - f (x 0) - f' (x 0) * (ξ 0 - x 0)) *
           (f (ξ 0) - f (x 1) - f' (x 1) * (ξ 0 - x 1)) +
         (f (ξ 1) - f (x 1) - f' (x 1) * (ξ 1 - x 1)) *
           (f (ξ 1) - f (x 0) - f' (x 0) * (ξ 1 - x 0)) ∧
     bregmanDiv F ξ x ≠
       (f (ξ 0) - f (x 0) - f' (x 0) * (ξ 0 - x 0)) * f (x 1) +
         (f (ξ 1) - f (x 1) - f' (x 1) * (ξ 1 - x 1)) * f (x 0)) ∧
    (let lam : ℝ := 2
     let f : ℝ → ℝ := fun t ↦ t ^ 2
     let f' : ℝ → ℝ := fun t ↦ 2 * t
     let F_lam := fun y : EuclideanSpace ℝ (Fin 1) ↦
       lam⁻¹ * Real.log (∑ i : Fin 1, Real.exp (lam * f (y i)))
     StrictConvexOn ℝ Set.univ f ∧
       bregmanDiv F_lam (pt1D 1) (pt1D (1 / 2)) ≠
         F_lam (pt1D 1) - F_lam (pt1D (1 / 2)) -
           lam * ((∑ i : Fin 1, f' ((pt1D (1 / 2)) i) *
             Real.exp (lam * f ((pt1D (1 / 2)) i)) *
               ((pt1D 1) i - (pt1D (1 / 2)) i)) /
                 (∑ i : Fin 1, Real.exp (lam * f ((pt1D (1 / 2)) i))))) := by
  have hsq_strict : StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) := by
    refine ⟨convex_univ, fun a _ b _ hab t s ht hs hts ↦ ?_⟩
    dsimp only
    simp only [smul_eq_mul]
    have hdiff : (t * a + s * b) ^ 2 - (t * a ^ 2 + s * b ^ 2) = -t * s * (a - b) ^ 2 := by
      calc (t * a + s * b) ^ 2 - (t * a ^ 2 + s * b ^ 2)
        _ = (t * a + s * b) ^ 2 - (t + s) * (t * a ^ 2 + s * b ^ 2) := by
          rw [hts, one_mul]
        _ = -t * s * (a - b) ^ 2 := by ring
    have hpos : 0 < t * s * (a - b) ^ 2 :=
      mul_pos (mul_pos ht hs) (sq_pos_of_ne_zero (sub_ne_zero.mpr hab))
    linarith
  refine ⟨⟨hsq_strict, ?_, ?_⟩, ?_, ?_⟩
  · intro hconv
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
    have hpq := hconv.2 (Set.mem_univ p) (Set.mem_univ q)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [p, q, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul] at hpq
    norm_num at hpq
  · intro hpos_def
    let F2 := fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 * (x 1) ^ 2
    have hFc2 : ContDiffOn ℝ 2 F2 Set.univ :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)).contDiffOn
    have hgrad : ∀ y : EuclideanSpace ℝ (Fin 2),
        gradient F2 y = WithLp.toLp 2 ![2 * y 0 * (y 1) ^ 2, 2 * (y 0) ^ 2 * y 1] := fun y ↦ by
      have hd0 := (hasDerivAt_pow 2 (y 0)).hasFDerivAt.comp y
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      have hd1 := (hasDerivAt_pow 2 (y 1)).hasFDerivAt.comp y
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
      have hg : HasGradientAt F2
          (WithLp.toLp 2 ![2 * y 0 * (y 1) ^ 2, 2 * (y 0) ^ 2 * y 1]) y := by
        rw [hasGradientAt_iff_hasFDerivAt]
        refine (hd0.fun_mul hd1).congr_fderiv ?_
        ext v
        rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, add_apply]
        simp
        ring
      exact hg.gradient
    let x1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single 1 (1 : ℝ))
    have he00 : e0.ofLp 0 = 1 := by simp [e0]
    have he01 : e0.ofLp 1 = 0 := by simp [e0]
    have he10 : e1.ofLp 0 = 0 := by simp [e1]
    have he11 : e1.ofLp 1 = 1 := by simp [e1]
    have hev : gradient F2 =ᶠ[𝓝 x1] fun y ↦
        ((2 * y 0) * (y 1) ^ 2) • e0 + ((y 0) ^ 2 * (2 * y 1)) • e1 :=
      Eventually.of_forall fun y ↦ by
        rw [hgrad y, PiLp.ext_iff, Fin.forall_fin_two]
        constructor
        · change 2 * y 0 * (y 1) ^ 2 =
            (((2 * y 0) * (y 1) ^ 2) • e0 + ((y 0) ^ 2 * (2 * y 1)) • e1).ofLp 0
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he00, he10]
          ring
        · change 2 * (y 0) ^ 2 * y 1 =
            (((2 * y 0) * (y 1) ^ 2) • e0 + ((y 0) ^ 2 * (2 * y 1)) • e1).ofLp 1
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he01, he11]
          ring
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x1)
    have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x1)
    have h2y0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y 0)
        ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0) x1 := hp0.const_mul (2 : ℝ)
    have h2y1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y 1)
        ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1) x1 := hp1.const_mul (2 : ℝ)
    have hsq0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2)
        ((2 * x1 0) • EuclideanSpace.proj (𝕜 := ℝ) 0) x1 := by
      have hc := (hasDerivAt_pow 2 (x1 0)).hasFDerivAt.comp x1 hp0
      exact hc.congr_fderiv (by ext v; simp [mul_comm])
    have hsq1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2)
        ((2 * x1 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) x1 := by
      have hc := (hasDerivAt_pow 2 (x1 1)).hasFDerivAt.comp x1 hp1
      exact hc.congr_fderiv (by ext v; simp [mul_comm])
    have hfd_tot : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ((2 * y 0) * (y 1) ^ 2) • e0 + ((y 0) ^ 2 * (2 * y 1)) • e1) _ x1 :=
      ((h2y0.fun_mul hsq1).smul_const e0).add ((hsq0.fun_mul h2y1).smul_const e1)
    have hpos_op := (posDef_hessianMatrix_iff isOpen_univ (hFc2.differentiableOn two_ne_zero)
      (Set.mem_univ x1) (differentiableAt_gradient_of_contDiffOn isOpen_univ hFc2
        (Set.mem_univ x1))).mp hpos_def
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    have hv_ne : v ≠ 0 := fun h ↦ by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
      simp [v] at this
    have hv_pos := hpos_op v hv_ne
    rw [hessianOp_def, hev.fderiv_eq] at hv_pos
    change 0 < ⟪(fderiv ℝ (fun y ↦
      ((2 * y 0) * (y 1) ^ 2) • e0 + ((y 0) ^ 2 * (2 * y 1)) • e1) x1) v, v⟫_ℝ at hv_pos
    rw [hfd_tot.fderiv, PiLp.inner_apply, Fin.sum_univ_two] at hv_pos
    simp only [Fin.isValue, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      PiLp.proj_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, RCLike.inner_apply,
      conj_trivial] at hv_pos
    have hx10 : x1.ofLp 0 = 1 := by simp [x1]
    have hx11 : x1.ofLp 1 = 1 := by simp [x1]
    have hv0 : v.ofLp 0 = 1 := by simp [v]
    have hv1 : v.ofLp 1 = -1 := by simp [v]
    rw [he00, he01, he10, he11, hx10, hx11, hv0, hv1] at hv_pos
    norm_num at hv_pos
  · intro f f' F ξ x
    have hf' : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' t) t := fun t ht ↦ by
      simpa [f, f'] using hasDerivAt_inv (ne_of_gt ht)
    have hval := exampleHD_multiplicativeMarginal_repaired.1 isOpen_Ioi hf' ξ x
      (by simp [x]) (by simp [x])
    dsimp only [F] at hval ⊢
    rw [hval]
    simp only [f, f', ξ, x, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · intro lam f f' F_lam
    refine ⟨hsq_strict, ?_⟩
    have hf' : ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt f (f' t) t := fun t _ ↦ by
      simpa [f, f'] using hasDerivAt_pow 2 t
    have hval := exampleHD_softmaxMarginal (d := 1) le_rfl (lam := lam) (by norm_num) isOpen_univ
      hf' (pt1D 1) (x := pt1D (1 / 2)) (fun _ ↦ trivial)
    have h1 : (∑ i : Fin 1, f' ((pt1D (1 / 2)) i) *
          Real.exp (lam * f ((pt1D (1 / 2)) i)) * ((pt1D 1) i - (pt1D (1 / 2)) i)) /
        (∑ i : Fin 1, Real.exp (lam * f ((pt1D (1 / 2)) i))) = 1 / 2 := by
      simp [f, f']
      norm_num
    dsimp only [F_lam] at hval ⊢
    rw [hval, h1]
    dsimp only [lam]
    intro hEq
    linarith

end MultiplicativeAndSoftmaxCounterexamples

/-! ### 6. Firewall Contraction Ratio `1 - ϖ` vs `1 - 2 * ϖ / s` (`Zador_Article.tex:1451, 2526`) -/

section FirewallRatioCounterexample

/-- **Counterexample 6 (`Zador_Article.tex:1451, 2526`)**:
1. On `boxClosed 0 4 = [0, 4] ⊂ ℝ^1` with center `c = pt1D 2` and `ϖ = 1 / 2`, the homothety of
   ratio `1 - ϖ = 1 / 2` gives `[1, 3]`, which strictly misses `pt1D (3 / 4) ∈ contractedBox 0 4
   (1 / 2) = [1 / 2, 7 / 2]`.
2. For every `d`, `x0`, `s > 0`, and `0 ≤ ϖ ≤ s / 2`, the homothety of `boxClosed x0 s` centered at
   `x0 + (s / 2) • 1` with ratio `1 - 2 * ϖ / s` equals `contractedBox x0 s ϖ`. -/
theorem counterexample_firewall_contraction_ratio_one_sub_varpi :
    (let x0 : EuclideanSpace ℝ (Fin 1) := 0
     let s : ℝ := 4
     let ϖ : ℝ := 1 / 2
     let c : EuclideanSpace ℝ (Fin 1) := pt1D 2
     {z | ∃ y ∈ boxClosed x0 s, z = c + (1 - ϖ) • (y - c)} ≠ contractedBox x0 s ϖ) ∧
    (∀ {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) {s ϖ : ℝ}, 0 < s → 0 ≤ ϖ → ϖ ≤ s / 2 →
      let c : EuclideanSpace ℝ (Fin d) := x0 + WithLp.toLp 2 (fun _ ↦ s / 2)
      {z | ∃ y ∈ boxClosed x0 s, z = c + (1 - 2 * ϖ / s) • (y - c)} =
        contractedBox x0 s ϖ) := by
  constructor
  · intro x0 s ϖ c hEq
    have hmem : pt1D (3 / 4) ∈ contractedBox x0 s ϖ := by
      rw [mem_contractedBox_iff]
      intro i; fin_cases i
      dsimp only [x0, s, ϖ]
      rw [PiLp.zero_apply, pt1D_apply]
      norm_num
    rw [← hEq] at hmem
    rcases hmem with ⟨y, hy, hz⟩
    have hy0 := hy 0
    have hz0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hz
    simp only [x0, s, ϖ, c, PiLp.zero_apply, zero_add, Set.mem_Icc, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, pt1D_apply, smul_eq_mul] at hy0 hz0
    linarith [hy0.1]
  · intro d x0 s ϖ hs hϖ0 hϖs c
    have hratio_nn : 0 ≤ 1 - 2 * ϖ / s := by
      rw [sub_nonneg, div_le_one hs]; linarith
    ext z
    rw [Set.mem_ofPred_eq, mem_contractedBox_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      have hyi := hy i
      simp only [c, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, Set.mem_Icc] at hyi ⊢
      have hlo : x0 i + s / 2 + (1 - 2 * ϖ / s) * (x0 i - (x0 i + s / 2)) = x0 i + ϖ := by
        field_simp [hs.ne']; ring
      have hhi : x0 i + s / 2 + (1 - 2 * ϖ / s) * (x0 i + s - (x0 i + s / 2)) =
          x0 i + s - ϖ := by
        field_simp [hs.ne']; ring
      exact ⟨hlo ▸ add_le_add_right (mul_le_mul_of_nonneg_left (by linarith [hyi.1]) hratio_nn) _,
        hhi ▸ add_le_add_right (mul_le_mul_of_nonneg_left (by linarith [hyi.2]) hratio_nn) _⟩
    · intro hz
      by_cases hcol : ϖ = s / 2
      · refine ⟨c, fun i ↦ ?_, ?_⟩
        · simp only [c, PiLp.add_apply, Set.mem_Icc]
          exact ⟨by linarith, by linarith⟩
        · have hr0 : 1 - 2 * ϖ / s = 0 := by rw [hcol]; field_simp [hs.ne']; ring
          rw [hr0, zero_smul, add_zero]
          ext i
          have hzi := hz i
          simp only [c, hcol, PiLp.add_apply, Set.mem_Icc] at hzi ⊢
          linarith [hzi.1, hzi.2]
      · have hϖ_lt : ϖ < s / 2 := lt_of_le_of_ne hϖs hcol
        have hr_pos : 0 < 1 - 2 * ϖ / s := by
          rw [sub_pos, div_lt_one hs]; linarith
        let y : EuclideanSpace ℝ (Fin d) := c + (1 - 2 * ϖ / s)⁻¹ • (z - c)
        refine ⟨y, fun i ↦ ?_, ?_⟩
        · have hzi := hz i
          simp only [y, c, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
            smul_eq_mul, Set.mem_Icc] at hzi ⊢
          have hlo : x0 i + s / 2 + (1 - 2 * ϖ / s)⁻¹ * (x0 i + ϖ - (x0 i + s / 2)) = x0 i := by
            have h1 : x0 i + ϖ - (x0 i + s / 2) = -(s / 2) * (1 - 2 * ϖ / s) := by
              field_simp [hs.ne']; ring
            rw [h1, mul_comm (-(s / 2)), ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]; ring
          have hhi : x0 i + s / 2 + (1 - 2 * ϖ / s)⁻¹ * (x0 i + s - ϖ - (x0 i + s / 2)) =
              x0 i + s := by
            have h1 : x0 i + s - ϖ - (x0 i + s / 2) = (s / 2) * (1 - 2 * ϖ / s) := by
              field_simp [hs.ne']; ring
            rw [h1, mul_comm (s / 2), ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]; ring
          exact ⟨hlo.symm.trans_le (add_le_add_right
              (mul_le_mul_of_nonneg_left (by linarith [hzi.1]) (inv_nonneg.mpr hr_pos.le)) _),
            (add_le_add_right
              (mul_le_mul_of_nonneg_left (by linarith [hzi.2]) (inv_nonneg.mpr hr_pos.le))
              _).trans_eq hhi⟩
        · simp [y, smul_smul, mul_inv_cancel₀ hr_pos.ne']

end FirewallRatioCounterexample

end Papers.arxiv_2604_02354

end
