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
public import PaperLib.InformationTheory.VectorQuantization.Mahalanobis
public import PaperLib.InformationTheory.VectorQuantization.ZadorLower
public import Papers.arxiv_2604_02354.VoronoiHessian
public import Papers.arxiv_2604_02354.ZadorBregmanProxy
public import Papers.arxiv_2604_02354.ZadorBregmanProxyAsymptotics
public import Papers.arxiv_2604_02354.ZadorBregmanStep5

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Papers.arxiv_2604_02354.BregmanDefs
import Papers.arxiv_2604_02354.Firewall

/-!
# Matrix-Field Proxy Asymptotics and Uniform Firewall (`Section 6`, `Steps 1–5`)

Develops the hypercube proxy machinery, operator-norm continuity modulus
(`continuous_toEuclideanCLM_matrix`), compact-escape matrix-field firewall, and `P` versus `P_m`
normalized distortion control for the quadratic matrix-field dissimilarity `H_S(ξ, a) =
⟪ξ - a, S(a)(ξ - a)⟫` of Section 6 (`thm:ZadorFields`, `Zador_Article.tex:2446-2512`) of Boutoille
and Pagès (*Zador Theorem for optimal quantization with respect to Bregman divergences*,
`arXiv:2604.02354`).
-/

public section

open Filter Function InformationTheory MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

noncomputable section

namespace Papers.arxiv_2604_02354

/-! ### 1. Real Wrappers, Operator-Norm Modulus, and Quadratic Comparisons -/

section MatrixFieldComparison

variable {d : ℕ}

/-- Real-valued `r`-th power matrix-field quantization distortion. -/
def realMatrixFieldQuantDistortion (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (matrixFieldQuantDistortion S P r Γ).toReal

theorem realMatrixFieldQuantDistortion_def
    (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) :
    realMatrixFieldQuantDistortion S P r Γ =
      (matrixFieldQuantDistortion S P r Γ).toReal := by rfl

/-- Real-valued optimal `n`-point `r`-th power matrix-field quantization distortion over `U`. -/
def realMatrixFieldOptQuantDistortion (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (n : ℕ) : ℝ :=
  (matrixFieldOptQuantDistortion S P U r n).toReal

theorem realMatrixFieldOptQuantDistortion_def
    (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (n : ℕ) :
    realMatrixFieldOptQuantDistortion S P U r n =
      (matrixFieldOptQuantDistortion S P U r n).toReal := by rfl

theorem realMatrixFieldOptQuantDistortion_nonneg
    (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (n : ℕ) :
    0 ≤ realMatrixFieldOptQuantDistortion S P U r n :=
  ENNReal.toReal_nonneg

theorem matrixFieldOptQuantDistortion_le_of_subset
    (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    {Γ : Finset (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    (hΓU : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ U) (hΓne : Γ.Nonempty) (hcard : Γ.card ≤ n) :
    matrixFieldOptQuantDistortion S P U r n ≤ matrixFieldQuantDistortion S P r Γ := by
  rw [matrixFieldOptQuantDistortion_def, matrixFieldQuantDistortion_def]
  exact optQuantizationDistortion_le_of_subset (matrixFieldSqrtDist S) P U r hΓU hΓne hcard

theorem matrixFieldQuantDistortion_singleton
    (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) (a : EuclideanSpace ℝ (Fin d)) :
    matrixFieldQuantDistortion S P r {a} =
      ∫⁻ ξ, (matrixFieldSqrtDist S ξ a) ^ r ∂P := by
  rw [matrixFieldQuantDistortion_def, quantizationDistortion_singleton]

/-- Continuity of `Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)` on finite-dimensional matrices. -/
theorem continuous_toEuclideanCLM_matrix :
    Continuous (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) :=
  LinearMap.continuous_of_finiteDimensional
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearMap

private lemma dotProduct_mulVec_eq_inner_toEuclideanLin (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    dotProduct (star v.ofLp) (A.mulVec v.ofLp) = ⟪v, A.toEuclideanLin v⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inner_toEuclideanLin_add_smul_one (A : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (A + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v⟫_ℝ =
      ⟪v, A.toEuclideanLin v⟫_ℝ + ε * ‖v‖ ^ 2 := by
  rw [map_add, map_smul,
    show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin = LinearMap.id by simp,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]

private lemma inner_toEuclideanLin_sub_smul_one (A : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (A - ε • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v⟫_ℝ =
      ⟪v, A.toEuclideanLin v⟫_ℝ - ε * ‖v‖ ^ 2 := by
  rw [sub_eq_add_neg, ← neg_smul, inner_toEuclideanLin_add_smul_one, neg_mul, sub_eq_add_neg]

/-- `matrixFieldCost S ξ a ≥ 0` whenever `(S a).PosSemidef`. -/
theorem matrixFieldCost_nonneg_of_posSemidef
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {a : EuclideanSpace ℝ (Fin d)} (hSa : (S a).PosSemidef) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ matrixFieldCost S ξ a := by
  rw [matrixFieldCost_def, ← dotProduct_mulVec_eq_inner_toEuclideanLin]
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hSa).2 (ξ - a).ofLp

/-- Integral representation of `matrixFieldQuantDistortion S P r Γ` when `S` is positive
semidefinite on `U` and `Γ ⊆ U`. -/
theorem matrixFieldQuantDistortion_eq_lintegral_rpow_div_two
    {U : Set (EuclideanSpace ℝ (Fin d))}
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hPos : ∀ x ∈ U, (S x).PosSemidef)
    (P : Measure (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 < r)
    {Γ : Finset (EuclideanSpace ℝ (Fin d))} (hΓU : (Γ : Set _) ⊆ U) (hΓne : Γ.Nonempty) :
    matrixFieldQuantDistortion S P r Γ =
      ∫⁻ ξ, ENNReal.ofReal ((Γ.inf' hΓne fun a ↦ matrixFieldCost S ξ a) ^ (r / 2)) ∂P := by
  rw [matrixFieldQuantDistortion_def, quantizationDistortion_of_nonempty _ _ _ hΓne]
  refine lintegral_congr fun ξ ↦ ?_
  obtain ⟨a₀, ha₀, ha₀_eq⟩ := Finset.exists_mem_eq_inf' hΓne fun a ↦ matrixFieldCost S ξ a
  have hinf_sqrt : (Γ.inf' hΓne fun a ↦ matrixFieldSqrtDist S ξ a) =
      ENNReal.ofReal (Real.sqrt (Γ.inf' hΓne fun a ↦ matrixFieldCost S ξ a)) := by
    refine le_antisymm ?_ ?_
    · rw [ha₀_eq, ← matrixFieldSqrtDist_def]
      exact Finset.inf'_le (fun a ↦ matrixFieldSqrtDist S ξ a) ha₀
    · refine Finset.le_inf' hΓne _ fun a ha ↦ ?_
      rw [matrixFieldSqrtDist_def]
      exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (Finset.inf'_le _ ha))
  have hnn : 0 ≤ Γ.inf' hΓne fun a ↦ matrixFieldCost S ξ a :=
    Finset.le_inf' hΓne _ fun a ha ↦ matrixFieldCost_nonneg_of_posSemidef (hPos a (hΓU ha)) ξ
  rw [hinf_sqrt, ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hr.le, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hnn, one_div_mul_eq_div]

/-- Cellwise decomposition of `matrixFieldQuantDistortion S (proxyMeasure P x0 L m) r Γ`. -/
theorem matrixFieldQuantDistortion_proxyMeasure_eq_sum
    (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (m : ℕ)
    (r : ℝ) {Γ : Finset (EuclideanSpace ℝ (Fin d))} (hΓ : Γ.Nonempty) :
    matrixFieldQuantDistortion S (proxyMeasure P x0 L m) r Γ =
      ∑ j ∈ posIdx P x0 L m, P (boxCell x0 L m j) *
        matrixFieldQuantDistortion S (boxUniformMeasure (cellCorner x0 L m j) (L / m)) r Γ := by
  rw [matrixFieldQuantDistortion_def, quantizationDistortion_of_nonempty _ _ _ hΓ,
    proxyMeasure_def, lintegral_finsetSum_measure]
  have hsum_all : (∑ j : Fin d → Fin m, ∫⁻ ξ, (Γ.inf' hΓ fun a ↦ matrixFieldSqrtDist S ξ a) ^ r ∂
        (P (boxCell x0 L m j) • boxUniformMeasure (cellCorner x0 L m j) (L / m))) =
      ∑ j : Fin d → Fin m, P (boxCell x0 L m j) *
        matrixFieldQuantDistortion S (boxUniformMeasure (cellCorner x0 L m j) (L / m)) r Γ :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [lintegral_smul_measure, smul_eq_mul, matrixFieldQuantDistortion_def,
        quantizationDistortion_of_nonempty _ _ _ hΓ]
  rw [hsum_all]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_).symm
  rw [mem_posIdx_iff, not_lt, nonpos_iff_eq_zero] at hj_not; simp [hj_not]

/-- Finiteness of optimal matrix-field quantization distortion for any finite measure supported on
a nonempty compact subset `K_env ⊆ U`. -/
theorem matrixFieldOptQuantDistortion_proxy_lt_top
    {U K_env : Set (EuclideanSpace ℝ (Fin d))}
    (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hKenv_comp : IsCompact K_env) (hKenv_sub : K_env ⊆ U) (hKenv_ne : K_env.Nonempty)
    {P_m : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P_m]
    (hPm_supp : P_m K_envᶜ = 0) {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 1 ≤ n) :
    matrixFieldOptQuantDistortion S P_m U r n < ⊤ := by
  obtain ⟨a₀, ha₀⟩ := hKenv_ne
  refine (matrixFieldOptQuantDistortion_le_of_subset S P_m U r (by simpa using hKenv_sub ha₀)
    (Finset.singleton_nonempty a₀) (by simpa using hn)).trans_lt ?_
  rw [matrixFieldQuantDistortion_singleton]
  have hcont : Continuous (fun ξ ↦ matrixFieldCost S ξ a₀) := by
    simp_rw [matrixFieldCost_def, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact (continuous_id.sub continuous_const).inner
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (S a₀)).continuous.comp
        (continuous_id.sub continuous_const))
  obtain ⟨ξ₁, _, hξ₁_max⟩ := hKenv_comp.exists_isMaxOn ⟨a₀, ha₀⟩ hcont.continuousOn
  have hconst : ∫⁻ _ : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (Real.sqrt (max 0 (matrixFieldCost S ξ₁ a₀)) ^ r) ∂P_m < ⊤ := by
    rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P_m _)
  refine (lintegral_mono_ae ?_).trans_lt hconst
  filter_upwards [ae_iff.mpr hPm_supp] with ξ hξ
  rw [matrixFieldSqrtDist_def, ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hr]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt ((hξ₁_max hξ).trans (le_max_right _ _))) hr)

/-- Operator-norm continuity modulus `w(S, A, δ)` of a matrix field `S` on `A`. -/
def matrixFieldModulus (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) : ℝ :=
  sSup { t : ℝ | ∃ x ∈ A, ∃ y ∈ A, ‖x - y‖ ≤ δ ∧
    t = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S x - S y)‖ }

theorem matrixFieldModulus_def (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    matrixFieldModulus S A δ = sSup { t : ℝ | ∃ x ∈ A, ∃ y ∈ A, ‖x - y‖ ≤ δ ∧
      t = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S x - S y)‖ } := by rfl

private lemma bddAbove_matrixFieldModulus_set {U A : Set (EuclideanSpace ℝ (Fin d))}
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hS_cont : ContinuousOn S U) (hAcomp : IsCompact A) (hAU : A ⊆ U) (δ : ℝ) :
    BddAbove { t : ℝ | ∃ x ∈ A, ∃ y ∈ A, ‖x - y‖ ≤ δ ∧
      t = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S x - S y)‖ } := by
  by_cases hAne : A.Nonempty
  · obtain ⟨y₀, _, hy₀_max⟩ := hAcomp.exists_isMaxOn hAne
      (continuous_norm.comp_continuousOn
        (continuous_toEuclideanCLM_matrix.comp_continuousOn (hS_cont.mono hAU)))
    refine ⟨2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S y₀)‖, ?_⟩
    rintro t ⟨x, hx, y, hy, _, rfl⟩
    rw [map_sub]
    exact (norm_sub_le _ _).trans
      ((add_le_add (hy₀_max hx) (hy₀_max hy)).trans_eq (two_mul _).symm)
  · rw [Set.not_nonempty_iff_eq_empty] at hAne; subst hAne; simp

theorem matrixFieldModulus_nonneg (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    0 ≤ matrixFieldModulus S A δ :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, ht⟩ ↦ ht ▸ norm_nonneg _

theorem norm_toEuclideanCLM_sub_le_matrixFieldModulus {U A : Set (EuclideanSpace ℝ (Fin d))}
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hS_cont : ContinuousOn S U) (hAcomp : IsCompact A) (hAU : A ⊆ U)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ A) (hy : y ∈ A) {δ : ℝ} (hxy : ‖x - y‖ ≤ δ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S x - S y)‖ ≤ matrixFieldModulus S A δ :=
  le_csSup (bddAbove_matrixFieldModulus_set hS_cont hAcomp hAU δ) ⟨x, hx, y, hy, hxy, rfl⟩

/-- Uniform continuity of `S` on compact `A ⊆ U` gives
`matrixFieldModulus S A (√d * (L / m)) → 0` as `m → ∞`. -/
theorem tendsto_matrixFieldModulus_zero {U A : Set (EuclideanSpace ℝ (Fin d))}
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hS_cont : ContinuousOn S U) (hAcomp : IsCompact A) (hAU : A ⊆ U) (L : ℝ) :
    Tendsto (fun m : ℕ ↦ matrixFieldModulus S A (Real.sqrt d * (L / m))) atTop (𝓝 0) := by
  let opS := fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (S x)
  have hunif : UniformContinuousOn opS A :=
    hAcomp.uniformContinuousOn_of_continuous
      (continuous_toEuclideanCLM_matrix.comp_continuousOn (hS_cont.mono hAU))
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨η, hη, hη_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.sqrt d * L / η)
  refine ⟨max 1 M, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (le_max_left 1 M).trans hm
  have h1 : Real.sqrt d * L / η < m := hM.trans_le (Nat.cast_le.mpr ((le_max_right 1 M).trans hm))
  have hdiam_lt : Real.sqrt d * (L / m) < η := by
    rw [show Real.sqrt d * (L / m) = Real.sqrt d * L / m by ring, div_lt_iff₀ hm_pos]
    exact ((div_mul_cancel₀ _ hη.ne').symm.trans_lt (mul_lt_mul_of_pos_right h1 hη)).trans_eq
      (mul_comm _ _)
  have hle : matrixFieldModulus S A (Real.sqrt d * (L / m)) ≤ ε / 2 := by
    refine Real.sSup_le ?_ (half_pos hε).le
    rintro t ⟨x, hx, y, hy, hxy, rfl⟩
    rw [map_sub, ← dist_eq_norm]
    exact (hη_unif x hx y hy (by rw [dist_eq_norm]; exact hxy.trans_lt hdiam_lt)).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (matrixFieldModulus_nonneg S A _)]
  exact hle.trans_lt (half_lt_self hε)

/-- `A + ε • 1` is positive definite whenever `A.PosDef` and `0 ≤ ε`. -/
theorem posDef_matrix_add_smul {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (A + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨hA.1.add (Matrix.isHermitian_one.smul rfl), fun {w} hw ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w
  rw [show w = v.ofLp from rfl, dotProduct_mulVec_eq_inner_toEuclideanLin,
    inner_toEuclideanLin_add_smul_one, ← dotProduct_mulVec_eq_inner_toEuclideanLin]
  linarith [hA.2 hw, mul_nonneg hε (sq_nonneg ‖v‖)]

/-- `A - ε • 1` is positive definite whenever `A.PosDef`, `A` has lower ellipticity `c₀ > 0`, and
`ε ≤ c₀ / 2`. -/
theorem posDef_matrix_sub_smul {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {c₀ ε : ℝ} (hc₀ : 0 < c₀) (hellip : ∀ v, c₀ * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ)
    (hε : ε ≤ c₀ / 2) :
    (A - ε • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hA.isHermitian.sub (Matrix.isHermitian_one.smul rfl), fun {w} hw ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w
  have hv : v ≠ 0 := fun h ↦ hw (by simpa [v] using congrArg (WithLp.ofLp (p := 2)) h)
  rw [show w = v.ofLp from rfl, dotProduct_mulVec_eq_inner_toEuclideanLin,
    inner_toEuclideanLin_sub_smul_one]
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  nlinarith [hellip v, mul_le_mul_of_nonneg_right (by linarith : c₀ / 2 ≤ c₀ - ε) hv_sq.le,
    mul_pos (half_pos hc₀) hv_sq]

/-- Quadratic comparison on `boxClosed (cellCorner x0 L m j) (L / m)`: for any `ξ` and any
`a ∈ boxClosed (cellCorner x0 L m j) (L / m)`, `matrixFieldCost S ξ a` is sandwiched between the
Mahalanobis forms of `S (cellCenter x0 L m j) ± matrixFieldModulus S A (√d * (L / m)) • 1`. -/
theorem mahalanobis_sub_and_add_matrixFieldCost {U A : Set (EuclideanSpace ℝ (Fin d))}
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hS_cont : ContinuousOn S U) (hAcomp : IsCompact A) (hAU : A ⊆ U)
    {x0 : EuclideanSpace ℝ (Fin d)} {L : ℝ} (hL : 0 ≤ L) {m : ℕ} (hm : 1 ≤ m)
    {j : Fin d → Fin m} (hboxA : boxClosed (cellCorner x0 L m j) (L / m) ⊆ A)
    (ξ : EuclideanSpace ℝ (Fin d))
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ boxClosed (cellCorner x0 L m j) (L / m)) :
    ⟪ξ - a, (S (cellCenter x0 L m j) - matrixFieldModulus S A (Real.sqrt d * (L / m)) •
        (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (ξ - a)⟫_ℝ ≤ matrixFieldCost S ξ a ∧
      matrixFieldCost S ξ a ≤
        ⟪ξ - a, (S (cellCenter x0 L m j) + matrixFieldModulus S A (Real.sqrt d * (L / m)) •
          (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (ξ - a)⟫_ℝ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hc_box := cellCenter_mem_boxClosed x0 hL hm j
  let S_c := S (cellCenter x0 L m j)
  let ε := matrixFieldModulus S A (Real.sqrt d * (L / m))
  have hop := norm_toEuclideanCLM_sub_le_matrixFieldModulus hS_cont hAcomp hAU
    (hboxA ha) (hboxA hc_box)
    (norm_sub_le_sqrt_mul_of_mem_boxClosed (div_nonneg hL hm_pos.le) ha hc_box)
  have habs : |matrixFieldCost S ξ a - ⟪ξ - a, S_c.toEuclideanLin (ξ - a)⟫_ℝ| ≤
      ε * ‖ξ - a‖ ^ 2 := by
    rw [matrixFieldCost_def, ← inner_sub_right, ← LinearMap.sub_apply, ← map_sub,
      ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    have h1 := (abs_real_inner_le_norm (ξ - a)
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (S a - S_c)) (ξ - a))).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ (ξ - a)) (norm_nonneg _))
    exact h1.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hop (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring))
  have hlo := inner_toEuclideanLin_sub_smul_one S_c ε (ξ - a)
  have hhi := inner_toEuclideanLin_add_smul_one S_c ε (ξ - a)
  rcases abs_le.mp habs with ⟨h1, h2⟩
  exact ⟨by linarith, by linarith⟩

end MatrixFieldComparison

/-! ### 2. Uniform Firewall and Proxy Asymptotics (`Steps 1–4`) -/

section MatrixFieldProxyAsymptotics

variable {d : ℕ}

private lemma boxUniformMeasure_compl_eq_zero (x0 : EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hs : 0 < s) : boxUniformMeasure x0 s (boxClosed x0 s)ᶜ = 0 := by
  rw [boxUniformMeasure_eq_smul_volume_restrict x0 hs, smul_apply,
    Measure.restrict_apply' (measurableSet_boxClosed x0 s), Set.compl_inter_self,
    measure_empty, smul_zero]

private lemma sum_active_eq_sum_pos {d m : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    {P : Measure (EuclideanSpace ℝ (Fin d))}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hPK : P Kᶜ = 0)
    (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (M : (Fin d → Fin m) → Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ j ∈ posIdx P x0 L m, (M j).PosDef) :
    ∑ j ∈ activeIdx K x0 L m, (P.real (boxCell x0 L m j)) ^ ((d : ℝ) / ((d : ℝ) + r)) *
        (M j).det ^ (r / (2 * ((d : ℝ) + r))) =
      ∑ j ∈ posIdx P x0 L m, (P.real (boxCell x0 L m j) *
        (M j).det ^ (r / (2 * (d : ℝ)))) ^ ((d : ℝ) / ((d : ℝ) + r)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hp0 : (d : ℝ) / ((d : ℝ) + r) ≠ 0 := (div_pos hd_pos (add_pos hd_pos hr)).ne'
  rw [← Finset.sum_subset (posIdx_subset_activeIdx hPK x0 L m) fun j _ hj_not ↦ by
    rw [mem_posIdx_iff, not_lt, nonpos_iff_eq_zero] at hj_not
    rw [measureReal_def, hj_not, ENNReal.toReal_zero, Real.zero_rpow hp0, zero_mul]]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hdet := (hM j hj).det_pos
  rw [Real.mul_rpow measureReal_nonneg (Real.rpow_nonneg hdet.le _), ← Real.rpow_mul hdet.le,
    show (r / (2 * (d : ℝ))) * ((d : ℝ) / ((d : ℝ) + r)) = r / (2 * ((d : ℝ) + r)) by
      field_simp [hd_pos.ne', (add_pos hd_pos hr).ne']]

/-- Covering `boxClosed x0 L` by `k^d` subcubes of side `L / k` with center distance at most
`√d * (L / (2 * k))`. -/
theorem exists_cell_cover_of_mem_boxClosed' (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ boxClosed x0 L) :
    ∃ j : Fin d → Fin k, ξ ∈ boxClosed (cellCorner x0 L k j) (L / k) ∧
      ‖ξ - cellCenter x0 L k j‖ ≤ Real.sqrt d * (L / (2 * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hcoord : ∀ i : Fin d, ∃ ji : Fin k,
      ξ i ∈ Set.Icc (x0 i + ((ji : ℕ) : ℝ) * (L / k))
        (x0 i + ((ji : ℕ) : ℝ) * (L / k) + L / k) ∧
      |ξ i - (x0 i + ((ji : ℕ) : ℝ) * (L / k) + L / (2 * (k : ℝ)))| ≤ L / (2 * (k : ℝ)) := by
    intro i
    have hξi := hξ i; simp only [Set.mem_Icc] at hξi
    let u : ℝ := (ξ i - x0 i) / L
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hξi.1) hL.le
    have hu1 : u ≤ 1 := (div_le_one hL).mpr (by linarith [hξi.2])
    let n0 : ℕ := min (k - 1) (Nat.floor (u * (k : ℝ)))
    refine ⟨⟨n0, lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hk zero_lt_one)⟩, ?_⟩
    have hbounds : (n0 : ℝ) ≤ u * (k : ℝ) ∧ u * (k : ℝ) ≤ (n0 : ℝ) + 1 := by
      by_cases hfl : Nat.floor (u * (k : ℝ)) ≤ k - 1
      · have hn0 : n0 = Nat.floor (u * (k : ℝ)) := min_eq_right hfl
        exact ⟨hn0 ▸ Nat.floor_le (mul_nonneg hu0 hk_pos.le),
          (hn0 ▸ Nat.lt_floor_add_one (u * (k : ℝ))).le⟩
      · have hn0 : n0 = k - 1 := min_eq_left (le_of_not_ge hfl)
        have hcast : (n0 : ℝ) = (k : ℝ) - 1 := by rw [hn0, Nat.cast_sub hk, Nat.cast_one]
        have hge : (k : ℝ) ≤ u * (k : ℝ) :=
          (Nat.cast_le (α := ℝ).mpr (by omega : k ≤ Nat.floor (u * (k : ℝ)))).trans
            (Nat.floor_le (mul_nonneg hu0 hk_pos.le))
        exact ⟨by linarith, by nlinarith⟩
    have hlo : x0 i + (n0 : ℝ) * (L / k) ≤ ξ i := by
      have := (div_le_iff₀ hk_pos).mpr hbounds.1
      have huL : u * L = ξ i - x0 i := div_mul_cancel₀ _ hL.ne'
      calc x0 i + (n0 : ℝ) * (L / k) = x0 i + ((n0 : ℝ) / k) * L := by ring
        _ ≤ x0 i + u * L := by nlinarith
        _ = ξ i := by linarith
    have hhi : ξ i ≤ x0 i + (n0 : ℝ) * (L / k) + L / k := by
      have := (le_div_iff₀ hk_pos).mpr hbounds.2
      have huL : u * L = ξ i - x0 i := div_mul_cancel₀ _ hL.ne'
      calc ξ i = x0 i + u * L := by linarith
        _ ≤ x0 i + (((n0 : ℝ) + 1) / k) * L := by nlinarith
        _ = x0 i + (n0 : ℝ) * (L / k) + L / k := by ring
    refine ⟨⟨hlo, hhi⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
      have hhalf : 2 * (L / (2 * (k : ℝ))) = L / (k : ℝ) := by ring
    · linarith
    · linarith
  choose j hj_mem hj_abs using hcoord
  refine ⟨j, fun i ↦ by simpa [cellCorner_apply] using hj_mem i, ?_⟩
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin d, ‖(ξ - cellCenter x0 L k j) i‖ ^ 2 ≤
      ∑ _i : Fin d, (L / (2 * (k : ℝ))) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
    have hi : |(ξ - cellCenter x0 L k j) i| ≤ L / (2 * (k : ℝ)) := by
      simpa [cellCenter_apply, PiLp.sub_apply] using hj_abs i
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  calc Real.sqrt (∑ i : Fin d, ‖(ξ - cellCenter x0 L k j) i‖ ^ 2)
    _ ≤ Real.sqrt ((d : ℝ) * (L / (2 * (k : ℝ))) ^ 2) :=
      Real.sqrt_le_sqrt (hsq.trans_eq (by simp))
    _ = Real.sqrt d * (L / (2 * (k : ℝ))) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]

/-- **Uniform Lower Ellipticity on Compact Subsets**: since `S` is continuous and pointwise
positive definite on `U`, `S` automatically satisfies uniform lower ellipticity on every compact
subset `K ⊆ U`. -/
theorem exists_uniform_ellipticity_on_compact {U K : Set (EuclideanSpace ℝ (Fin d))}
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hS_cont : ContinuousOn S U) (hPos : ∀ x ∈ U, (S x).PosDef)
    (hKcomp : IsCompact K) (hKU : K ⊆ U) :
    ∃ c_K : ℝ, 0 < c_K ∧ ∀ x ∈ K, ∀ v : EuclideanSpace ℝ (Fin d),
      c_K * ‖v‖ ^ 2 ≤ ⟪v, (S x).toEuclideanLin v⟫_ℝ := by
  by_cases hKne : K.Nonempty
  · by_cases hd : 0 < d
    · let S₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
      let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single ⟨0, hd⟩ (1 : ℝ))
      have he₀_mem : e₀ ∈ S₁ := by
        rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
        simp [e₀, Pi.single_apply]
      have hS₁_comp : IsCompact S₁ := isCompact_sphere 0 1
      let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
        fun p ↦ ⟪p.2, (S p.1).toEuclideanLin p.2⟫_ℝ
      have hf_cont : ContinuousOn f (K ×ˢ S₁) := by
        have h1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            Matrix.toEuclideanCLM (𝕜 := ℝ) (S p.1)) (K ×ˢ S₁) :=
          continuous_toEuclideanCLM_matrix.comp_continuousOn
            ((hS_cont.mono hKU).comp continuousOn_fst fun _ h ↦ h.1)
        have h2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (S p.1).toEuclideanLin p.2) (K ×ˢ S₁) :=
          (h1.clm_apply continuousOn_snd).congr fun _ _ ↦ by simp
        exact continuousOn_snd.inner h2
      obtain ⟨⟨x₀, v₀⟩, hx₀v₀, hmin⟩ :=
        (hKcomp.prod hS₁_comp).exists_isMinOn ⟨(hKne.some, e₀), hKne.some_mem, he₀_mem⟩ hf_cont
      have hv₀_norm : ‖v₀‖ = 1 := by simpa [S₁, Metric.mem_sphere, dist_zero_right] using hx₀v₀.2
      have hv₀_ne : v₀ ≠ 0 := fun h ↦ by simp [h] at hv₀_norm
      have hcK_pos : 0 < f (x₀, v₀) := by
        dsimp only [f]
        rw [← dotProduct_mulVec_eq_inner_toEuclideanLin]
        exact (Matrix.posDef_iff_dotProduct_mulVec.mp (hPos x₀ (hKU hx₀v₀.1))).2
          (fun h ↦ hv₀_ne (WithLp.ofLp_injective 2 h))
      refine ⟨f (x₀, v₀), hcK_pos, fun x hx v ↦ ?_⟩
      by_cases hv : v = 0
      · simp [hv]
      · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let w : EuclideanSpace ℝ (Fin d) := (‖v‖⁻¹) • v
        have hw_mem : w ∈ S₁ := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ hvn.ne']
        have hle : f (x₀, v₀) ≤ f (x, w) := hmin (Set.mk_mem_prod hx hw_mem)
        dsimp only [f, w] at hle
        rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc] at hle
        have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)
        have hcancel : ‖v‖⁻¹ * ‖v‖⁻¹ * ⟪v, (S x).toEuclideanLin v⟫_ℝ * ‖v‖ ^ 2 =
            ⟪v, (S x).toEuclideanLin v⟫_ℝ := by
          field_simp [hvn.ne']
        exact hmul.trans_eq hcancel
    · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
      subst hd0
      refine ⟨1, zero_lt_one, fun _ _ v ↦ ?_⟩
      have hv0 : v = 0 := Subsingleton.elim v 0
      simp [hv0]
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨1, zero_lt_one, fun _ hx ↦ absurd (hKne ▸ hx) (Set.notMem_empty _)⟩

/-- Uniform lower ellipticity on an open set `U` implies boundary/infinity escape control for
`matrixFieldCost S` outside compact subsets of `U`. -/
theorem matrixFieldEscapeControl_of_elliptic {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {c_ell : ℝ} (hc_ell : 0 < c_ell)
    (hellip : ∀ x ∈ U, ∀ v : EuclideanSpace ℝ (Fin d),
      c_ell * ‖v‖ ^ 2 ≤ ⟪v, (S x).toEuclideanLin v⟫_ℝ) :
    ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ U →
      ∃ K' : Set (EuclideanSpace ℝ (Fin d)), IsCompact K' ∧ K' ⊆ U ∧
        ∃ c : ℝ, 0 < c ∧ ∀ ξ ∈ K, ∀ x ∈ U \ K', c ≤ matrixFieldCost S ξ x := by
  intro K hKcomp hKU
  by_cases hKne : K.Nonempty
  · obtain ⟨ρ, hρ_pos, hKthick_U⟩ : ∃ ρ : ℝ, 0 < ρ ∧ Metric.cthickening ρ K ⊆ U := by
      by_cases hUc : Uᶜ.Nonempty
      · obtain ⟨x_m, hx_m, hmin⟩ :=
          hKcomp.exists_isMinOn hKne (Metric.continuous_infDist_pt Uᶜ).continuousOn
        have hinf_pos : 0 < Metric.infDist x_m Uᶜ :=
          (hU.isClosed_compl.notMem_iff_infDist_pos hUc).mp
            (Set.notMem_compl_iff.mpr (hKU hx_m))
        refine ⟨Metric.infDist x_m Uᶜ / 3, by positivity, fun y hy ↦ ?_⟩
        have hinf_lt : Metric.infEDist y K < ENNReal.ofReal (2 * (Metric.infDist x_m Uᶜ / 3)) :=
          (Metric.mem_cthickening_iff.mp hy).trans_lt
            ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
        obtain ⟨ξ, hξK, hed⟩ := Metric.infEDist_lt_iff.mp hinf_lt
        rw [edist_dist] at hed
        have hdist : dist y ξ < 2 * (Metric.infDist x_m Uᶜ / 3) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hed
        by_contra hyU
        have hle : Metric.infDist ξ Uᶜ ≤ dist ξ y := Metric.infDist_le_dist_of_mem hyU
        have h1 : Metric.infDist x_m Uᶜ ≤ Metric.infDist ξ Uᶜ := hmin hξK
        rw [dist_comm] at hle
        linarith
      · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc
        exact ⟨1, zero_lt_one, by simp [hUc]⟩
    refine ⟨Metric.cthickening ρ K, hKcomp.cthickening, hKthick_U, c_ell * ρ ^ 2,
      by positivity, fun ξ hξK x ⟨hxU, hxK'⟩ ↦ ?_⟩
    have hlt : ρ < ‖ξ - x‖ := by
      by_contra hle; push Not at hle
      exact hxK' (Metric.closedBall_subset_cthickening hξK ρ
        (by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hle))
    rw [matrixFieldCost_def]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_pos.le hlt.le 2) hc_ell.le).trans
      (hellip x hxU (ξ - x))
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨∅, isCompact_empty, Set.empty_subset U, 1, zero_lt_one,
      fun _ hξ ↦ absurd (hKne ▸ hξ) (Set.notMem_empty _)⟩

/-- **Uniform Matrix-Field Firewall Lemma**: for continuous pointwise positive-definite `S` on `U`,
every compact `K_env ⊆ U` satisfying boundary/infinity escape control outside some compact
`K' ⊆ U`, and `0 < ϖ < s / 2`, there is a uniform cardinality bound `ν` and finite codebooks
`γ(c) ⊆ boxClosed c s` such that points in `contractedBox c s ϖ` always prefer a codeword in
`γ(c)` over any point in `U \ interior (boxClosed c s)`. -/
theorem exists_uniform_matrixField_firewall {U K_env : Set (EuclideanSpace ℝ (Fin d))}
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hS_cont : ContinuousOn S U) (hPos : ∀ x ∈ U, (S x).PosDef)
    (hKenv_comp : IsCompact K_env) (hKenv_sub : K_env ⊆ U)
    (hesc_Kenv : ∃ K' : Set (EuclideanSpace ℝ (Fin d)), IsCompact K' ∧ K' ⊆ U ∧
      ∃ c : ℝ, 0 < c ∧ ∀ ξ ∈ K_env, ∀ x ∈ U \ K', c ≤ matrixFieldCost S ξ x)
    {s ϖ : ℝ} (hϖ : 0 < ϖ) (hϖs : ϖ < s / 2) :
    ∃ (γ : EuclideanSpace ℝ (Fin d) → Finset (EuclideanSpace ℝ (Fin d))) (ν : ℕ),
      ∀ c : EuclideanSpace ℝ (Fin d), boxClosed c s ⊆ K_env →
        (γ c).Nonempty ∧ (γ c).card ≤ ν ∧ (γ c : Set _) ⊆ boxClosed c s ∧
          ∀ ξ ∈ contractedBox c s ϖ, ∀ x ∈ U \ interior (boxClosed c s),
            ∃ a ∈ γ c, matrixFieldCost S ξ a ≤ matrixFieldCost S ξ x := by
  classical
  have hs_ϖ : 0 < s - 2 * ϖ := by linarith
  obtain ⟨K', hK'_comp, hK'_sub, c_esc, hc_esc, hesc⟩ := hesc_Kenv
  obtain ⟨c_K', hc_K', hK'_ellip⟩ :=
    exists_uniform_ellipticity_on_compact hS_cont hPos hK'_comp hK'_sub
  let c_fw : ℝ := min (c_K' * ϖ ^ 2) c_esc
  have hc_fw : 0 < c_fw := lt_min (mul_pos hc_K' (pow_pos hϖ 2)) hc_esc
  obtain ⟨M_K, hMK_pos, hMK_le⟩ : ∃ M_K : ℝ, 0 < M_K ∧
      ∀ y ∈ K_env, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S y)‖ ≤ M_K := by
    by_cases hne : K_env.Nonempty
    · obtain ⟨y₀, _, hmax⟩ := hKenv_comp.exists_isMaxOn hne
        (continuous_norm.comp_continuousOn
          (continuous_toEuclideanCLM_matrix.comp_continuousOn (hS_cont.mono hKenv_sub)))
      exact ⟨‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S y₀)‖ + 1, by positivity,
        fun y hy ↦ (hmax hy).trans (le_add_of_nonneg_right zero_le_one)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun _ hy ↦ absurd (hne ▸ hy) (Set.notMem_empty _)⟩
  let R_num : ℝ := Real.sqrt M_K * (Real.sqrt d * ((s - 2 * ϖ) / 2)) /
    Real.sqrt c_fw
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt R_num
  let k_w : ℕ := max 1 k₀
  have hkw1 : 1 ≤ k_w := le_max_left 1 k₀
  have hkw_pos : (0 : ℝ) < k_w := by exact_mod_cast hkw1
  have hrad_le : M_K * (Real.sqrt d * ((s - 2 * ϖ) / (2 * (k_w : ℝ)))) ^ 2 ≤ c_fw := by
    have hgt : R_num < k_w := hk₀.trans_le (Nat.cast_le.mpr (le_max_right 1 k₀))
    have h1 : Real.sqrt M_K * (Real.sqrt d * ((s - 2 * ϖ) / 2)) ≤
        (k_w : ℝ) * Real.sqrt c_fw :=
      ((div_lt_iff₀ (by positivity)).mp hgt).le
    have hdiv : Real.sqrt M_K * (Real.sqrt d * ((s - 2 * ϖ) / (2 * (k_w : ℝ)))) ≤
        Real.sqrt c_fw := by
      rw [show Real.sqrt M_K * (Real.sqrt d * ((s - 2 * ϖ) / (2 * (k_w : ℝ)))) =
          Real.sqrt M_K * (Real.sqrt d * ((s - 2 * ϖ) / 2)) / (k_w : ℝ) by ring,
        div_le_iff₀ hkw_pos]
      exact h1.trans_eq (mul_comm _ _)
    calc M_K * (Real.sqrt d * ((s - 2 * ϖ) / (2 * (k_w : ℝ)))) ^ 2
      _ = (Real.sqrt M_K * (Real.sqrt d * ((s - 2 * ϖ) / (2 * (k_w : ℝ))))) ^ 2 := by
          conv_rhs => rw [mul_pow, Real.sq_sqrt hMK_pos.le]
      _ ≤ (Real.sqrt c_fw) ^ 2 := pow_le_pow_left₀ (by positivity) hdiv 2
      _ = c_fw := Real.sq_sqrt hc_fw.le
  let γ : EuclideanSpace ℝ (Fin d) → Finset (EuclideanSpace ℝ (Fin d)) := fun c ↦
    let c_ϖ := c + WithLp.toLp 2 (fun _ ↦ ϖ)
    (Finset.univ : Finset (Fin d → Fin k_w)).image (cellCenter c_ϖ (s - 2 * ϖ) k_w)
  refine ⟨γ, k_w ^ d, fun c hc_Kenv ↦ ?_⟩
  let c_ϖ := c + WithLp.toLp 2 (fun _ ↦ ϖ)
  have hj₀ : Fin d → Fin k_w := fun _ ↦ ⟨0, hkw1⟩
  have hsub_box : (γ c : Set _) ⊆ boxClosed c s := by
    intro a ha
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨idx, _, rfl⟩
    exact contractedBox_subset_boxClosed c s hϖ.le (by
      rw [contractedBox_def]
      exact boxClosed_cellCorner_subset c_ϖ hs_ϖ.le hkw1 idx
        (cellCenter_mem_boxClosed c_ϖ hs_ϖ.le hkw1 idx))
  refine ⟨⟨cellCenter c_ϖ (s - 2 * ϖ) k_w hj₀, Finset.mem_image_of_mem _ (Finset.mem_univ hj₀)⟩,
    (Finset.card_image_le.trans (Finset.card_le_univ _)).trans_eq
      (by simp [Fintype.card_pi, Fintype.card_fin]),
    hsub_box, fun ξ hξ x ⟨hxU, hx_not_int⟩ ↦ ?_⟩
  obtain ⟨idx, _, hdist⟩ := exists_cell_cover_of_mem_boxClosed' c_ϖ hs_ϖ hkw1 hξ
  let a := cellCenter c_ϖ (s - 2 * ϖ) k_w idx
  have ha_mem : a ∈ γ c := Finset.mem_image_of_mem _ (Finset.mem_univ idx)
  have ha_Kenv : a ∈ K_env := hc_Kenv (hsub_box ha_mem)
  have hξ_Kenv : ξ ∈ K_env :=
    hc_Kenv (contractedBox_subset_boxClosed c s hϖ.le hξ)
  have hcost_a : matrixFieldCost S ξ a ≤ c_fw := by
    have h1 : matrixFieldCost S ξ a ≤ M_K * ‖ξ - a‖ ^ 2 := by
      rw [matrixFieldCost_def, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)).trans
          ((mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hMK_le a ha_Kenv) (norm_nonneg _))
            (norm_nonneg _)).trans_eq (by ring))))
    exact h1.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hdist 2) hMK_pos.le).trans hrad_le)
  have hcost_x : c_fw ≤ matrixFieldCost S ξ x := by
    by_cases hxK' : x ∈ K'
    · have hnorm_ge : ϖ ≤ ‖ξ - x‖ := by
        rw [interior_boxClosed_eq] at hx_not_int
        have hex_out : ∃ i : Fin d, x i ≤ c i ∨ c i + s ≤ x i := by
          by_contra hall; push Not at hall
          exact hx_not_int fun i ↦ hall i
        obtain ⟨i, hi_out⟩ := hex_out
        have hξi := hξ i
        simp only [Set.mem_Icc, PiLp.add_apply] at hξi
        have habs_ge : ϖ ≤ |ξ i - x i| := by
          rcases hi_out with hle | hge
          · exact (le_abs_self _).trans' (by linarith [hξi.1])
          · rw [abs_sub_comm]; exact (le_abs_self _).trans' (by linarith [hξi.2])
        have hi_norm : |ξ i - x i| ≤ ‖ξ - x‖ := by
          simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (ξ - x) i
        exact habs_ge.trans hi_norm
      have hcost_K' : c_K' * ϖ ^ 2 ≤ matrixFieldCost S ξ x := by
        rw [matrixFieldCost_def]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hϖ.le hnorm_ge 2) hc_K'.le).trans
          (hK'_ellip x hxK' (ξ - x))
      exact (min_le_left _ _).trans hcost_K'
    · exact (min_le_right _ _).trans (hesc ξ hξ_Kenv x ⟨hxU, hxK'⟩)
  exact ⟨a, ha_mem, hcost_a.trans hcost_x⟩

private lemma step1_cell_matrixField_le_mahalanobis {U K_env : Set (EuclideanSpace ℝ (Fin d))}
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hS_cont : ContinuousOn S U) (hKenv_comp : IsCompact K_env) (hKenv_sub : K_env ⊆ U)
    {x0 : EuclideanSpace ℝ (Fin d)} {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m)
    {j : Fin d → Fin m} (hbox : boxClosed (cellCorner x0 L m j) (L / m) ⊆ K_env)
    {r : ℝ} (hr : 0 < r) {S_j : Matrix (Fin d) (Fin d) ℝ}
    (hS_eq : S_j = S (cellCenter x0 L m j) +
      matrixFieldModulus S K_env (Real.sqrt d * (L / m)) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hSj : S_j.PosDef) {Γ_j Γ : Finset (EuclideanSpace ℝ (Fin d))}
    (hΓj_ne : Γ_j.Nonempty) (hΓj_sub : (Γ_j : Set _) ⊆ boxClosed (cellCorner x0 L m j) (L / m))
    (hΓj_Γ : Γ_j ⊆ Γ) :
    matrixFieldQuantDistortion S (boxUniformMeasure (cellCorner x0 L m j) (L / m)) r Γ ≤
      quantizationDistortion (mahalanobisDist S_j hSj.posSemidef)
        (boxUniformMeasure (cellCorner x0 L m j) (L / m)) r Γ_j := by
  rw [matrixFieldQuantDistortion_def]
  refine (quantizationDistortion_mono_finset (matrixFieldSqrtDist S) _ hr.le hΓj_ne hΓj_Γ).trans ?_
  rw [quantizationDistortion_of_nonempty _ _ _ hΓj_ne,
    quantizationDistortion_of_nonempty _ _ _ hΓj_ne]
  refine lintegral_mono fun ξ ↦ ENNReal.rpow_le_rpow ?_ hr.le
  obtain ⟨a, ha, ha_min⟩ := Finset.exists_mem_eq_inf' hΓj_ne
    fun a ↦ mahalanobisDist S_j hSj.posSemidef ξ a
  rw [ha_min]
  refine (Finset.inf'_le (fun b ↦ matrixFieldSqrtDist S ξ b) ha).trans ?_
  have hcmp := (mahalanobis_sub_and_add_matrixFieldCost hS_cont hKenv_comp hKenv_sub
    hL.le hm hbox ξ (hΓj_sub ha)).2
  rw [← hS_eq] at hcmp
  rw [matrixFieldSqrtDist_def, mahalanobisDist_eq_ofReal_sqrt_inner]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hcmp)

private lemma step1_matrixField_eventually_le_rhs {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    {U K K_env : Set (EuclideanSpace ℝ (Fin d))}
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hS_cont : ContinuousOn S U) (hPos : ∀ x ∈ U, (S x).PosDef)
    (hKenv_comp : IsCompact K_env) (hKenv_sub : K_env ⊆ U)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] (hPac : P ≪ volume)
    (hPK : P Kᶜ = 0) (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (hKbox : K ⊆ boxClosed x0 L) {m : ℕ} (hm : 1 ≤ m)
    (hsub : ∀ j ∈ activeIdx K x0 L m, boxClosed (cellCorner x0 L m j) (L / m) ⊆ K_env) :
    let ε_m := matrixFieldModulus S K_env (Real.sqrt d * (L / m))
    let S_plus := fun j : Fin d → Fin m ↦
      S (cellCenter x0 L m j) + ε_m • (1 : Matrix (Fin d) (Fin d) ℝ)
    let rhs := hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
      (L / (m : ℝ)) ^ r *
      (∑ j ∈ activeIdx K x0 L m, (P.real (boxCell x0 L m j)) ^ ((d : ℝ) / ((d : ℝ) + r)) *
        (S_plus j).det ^ (r / (2 * ((d : ℝ) + r)))) ^ (((d : ℝ) + r) / (d : ℝ))
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (r / (d : ℝ)) *
        realMatrixFieldOptQuantDistortion S (proxyMeasure P x0 L m) U r n ≤ rhs + η := by
  classical
  intro ε_m S_plus rhs η hη
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hs_pos : 0 < L / m := div_pos hL (by exact_mod_cast hm)
  have hPbox : P (boxClosed x0 L)ᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hKbox) hPK
  let I_pos := posIdx P x0 L m
  have hIpos_ne : I_pos.Nonempty := posIdx_nonempty hPac hL hPbox hm
  have hIpos_sub : I_pos ⊆ activeIdx K x0 L m := posIdx_subset_activeIdx hPK x0 L m
  have hS_pos : ∀ j ∈ I_pos, (S_plus j).PosDef := fun j hj ↦ by
    have hc_mem := hKenv_sub (hsub j (hIpos_sub hj) (cellCenter_mem_boxClosed x0 hL.le hm j))
    exact posDef_matrix_add_smul (hPos _ hc_mem) (matrixFieldModulus_nonneg S K_env _)
  have hP_pos : ∀ j ∈ I_pos, 0 < P.real (boxCell x0 L m j) := fun j hj ↦ by
    rw [measureReal_def]; exact ENNReal.toReal_pos (mem_posIdx_iff.mp hj).ne' (measure_ne_top P _)
  let dist_S (j : Fin d → Fin m) (hj : j ∈ I_pos) :=
    mahalanobisDist (S_plus j) (hS_pos j hj).posSemidef
  let μ_j (j : Fin d → Fin m) := boxUniformMeasure (cellCorner x0 L m j) (L / m)
  let Q_r := hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r
  let Q_scale : ℝ := (L / (m : ℝ)) ^ r * Q_r
  let y (j : Fin d → Fin m) : ℝ :=
    P.real (boxCell x0 L m j) * (S_plus j).det ^ (r / (2 * (d : ℝ)))
  have hy_pos : ∀ j ∈ I_pos, 0 < y j := fun j hj ↦
    mul_pos (hP_pos j hj) (Real.rpow_pos_of_pos (hS_pos j hj).det_pos _)
  let p_exp : ℝ := (d : ℝ) / ((d : ℝ) + r); let q_exp : ℝ := ((d : ℝ) + r) / (d : ℝ)
  let Z : ℝ := ∑ j ∈ I_pos, (y j) ^ p_exp
  have hZ_pos : 0 < Z := Finset.sum_pos (fun j hj ↦ Real.rpow_pos_of_pos (hy_pos j hj) _) hIpos_ne
  let x (j : Fin d → Fin m) : ℝ := (y j) ^ p_exp / Z
  have hx_pos : ∀ j ∈ I_pos, 0 < x j := fun j hj ↦
    div_pos (Real.rpow_pos_of_pos (hy_pos j hj) _) hZ_pos
  have hx_sum : ∑ j ∈ I_pos, x j = 1 := by
    simp only [x, ← Finset.sum_div]; exact div_self hZ_pos.ne'
  let c₀ : ℝ := ∑ j ∈ I_pos, (x j) ^ (-r / (d : ℝ)) * P.real (boxCell x0 L m j)
  have hc₀_pos : 0 < c₀ :=
    Finset.sum_pos (fun j hj ↦ mul_pos (Real.rpow_pos_of_pos (hx_pos j hj) _) (hP_pos j hj))
      hIpos_ne
  let δ₀ : ℝ := η / (2 * c₀)
  have hδ₀_pos : 0 < δ₀ := div_pos hη (mul_pos zero_lt_two hc₀_pos)
  have hcell_tend : ∀ j (hj : j ∈ I_pos), Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (r / (d : ℝ)) *
      realOptQuantizationDistortion (dist_S j hj) (μ_j j) Set.univ r k)
      atTop (𝓝 (Q_scale * (S_plus j).det ^ (r / (2 * (d : ℝ))))) := fun j hj ↦
    tendsto_realOptQuantizationDistortion_mahalanobis_boxUniformMeasure hd (hS_pos j hj)
      (cellCorner x0 L m j) hs_pos hr
  have hZ_eq : ∑ j ∈ I_pos, (x j) ^ (-r / (d : ℝ)) * y j = Z ^ q_exp := by
    have hterm : ∀ j ∈ I_pos,
        (x j) ^ (-r / (d : ℝ)) * y j = Z ^ (r / (d : ℝ)) * (y j) ^ p_exp := fun j hj ↦ by
      have hyj := hy_pos j hj
      have hdiv : (x j) ^ (-r / (d : ℝ)) = (y j) ^ (-r / ((d : ℝ) + r)) * Z ^ (r / (d : ℝ)) := by
        simp only [x]; rw [Real.div_rpow (Real.rpow_nonneg hyj.le _) hZ_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hZ_pos.le, ← Real.rpow_mul hyj.le, neg_div, neg_neg]
        congr 2; simp only [p_exp]; field_simp [hd_pos.ne', (add_pos hd_pos hr).ne']
      rw [hdiv, mul_assoc, mul_comm (Z ^ (r / (d : ℝ))) (y j), ← mul_assoc,
        ← Real.rpow_add_one hyj.ne', show -r / ((d : ℝ) + r) + 1 = p_exp by
          simp only [p_exp]; field_simp [(add_pos hd_pos hr).ne']; ring, mul_comm]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    change Z ^ (r / (d : ℝ)) * Z = Z ^ q_exp
    rw [← Real.rpow_add_one hZ_pos.ne',
      show r / (d : ℝ) + 1 = q_exp by simp only [q_exp]; field_simp [hd_pos.ne']; ring]
  have hsum_active_eq : (∑ j ∈ activeIdx K x0 L m, (P.real (boxCell x0 L m j)) ^ p_exp *
      (S_plus j).det ^ (r / (2 * ((d : ℝ) + r)))) = Z :=
    sum_active_eq_sum_pos hd hr hPK x0 L S_plus hS_pos
  let n_fl (n : ℕ) (j : Fin d → Fin m) : ℕ := Nat.floor ((n : ℝ) * x j)
  let upper (n : ℕ) : ℝ := ∑ j ∈ I_pos.attach,
    ((n : ℝ) / ((n_fl n j.1 : ℕ) : ℝ)) ^ (r / (d : ℝ)) *
      (P.real (boxCell x0 L m j.1) * (((n_fl n j.1 : ℕ) : ℝ) ^ (r / (d : ℝ)) *
        realOptQuantizationDistortion (dist_S j.1 j.2) (μ_j j.1) Set.univ r (n_fl n j.1) + δ₀))
  have hfloor_tend_nat : ∀ j ∈ I_pos, Tendsto (fun n : ℕ ↦ n_fl n j) atTop atTop := fun j hj ↦
    tendsto_nat_floor_atTop.comp
      (Tendsto.atTop_mul_const (hx_pos j hj) tendsto_natCast_atTop_atTop)
  have hupper_tend : Tendsto upper atTop (𝓝 (rhs + η / 2)) := by
    let lim_term : {j // j ∈ I_pos} → ℝ := fun j ↦ (x j.1) ^ (-r / (d : ℝ)) *
      (P.real (boxCell x0 L m j.1) * (Q_scale * (S_plus j.1).det ^ (r / (2 * (d : ℝ))) + δ₀))
    have hterm_tend : ∀ j ∈ I_pos.attach, Tendsto (fun n : ℕ ↦
        ((n : ℝ) / ((n_fl n j.1 : ℕ) : ℝ)) ^ (r / (d : ℝ)) *
          (P.real (boxCell x0 L m j.1) * (((n_fl n j.1 : ℕ) : ℝ) ^ (r / (d : ℝ)) *
            realOptQuantizationDistortion (dist_S j.1 j.2) (μ_j j.1) Set.univ r (n_fl n j.1) +
            δ₀))) atTop (𝓝 (lim_term j)) := fun j _ ↦ by
      dsimp only [lim_term]
      have hpow := tendsto_nat_div_floor_rpow (c := r / (d : ℝ)) (hx_pos j.1 j.2)
      rw [← neg_div] at hpow
      exact hpow.mul (tendsto_const_nhds.mul
        (((hcell_tend j.1 j.2).comp (hfloor_tend_nat j.1 j.2)).add tendsto_const_nhds))
    have hlim_eq : ∑ j ∈ I_pos.attach, lim_term j = rhs + η / 2 := by
      have hsplit : ∑ j ∈ I_pos.attach, lim_term j =
          (Q_scale * ∑ j ∈ I_pos, (x j) ^ (-r / (d : ℝ)) * y j) +
          δ₀ * ∑ j ∈ I_pos, (x j) ^ (-r / (d : ℝ)) * P.real (boxCell x0 L m j) := by
        simp only [lim_term, mul_add, Finset.sum_add_distrib]
        rw [Finset.sum_attach I_pos (fun j ↦ (x j) ^ (-r / (d : ℝ)) *
            (P.real (boxCell x0 L m j) * (Q_scale * (S_plus j).det ^ (r / (2 * (d : ℝ)))))),
          Finset.sum_attach I_pos (fun j ↦ (x j) ^ (-r / (d : ℝ)) *
            (P.real (boxCell x0 L m j) * δ₀)), Finset.mul_sum, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [y]; ring
        · exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsplit, hZ_eq]; congr 1
      · dsimp only [rhs, Q_scale, Q_r, q_exp]
        rw [show (∑ j ∈ activeIdx K x0 L m, (P.real (boxCell x0 L m j)) ^ ((d : ℝ) /
            ((d : ℝ) + r)) * (S_plus j).det ^ (r / (2 * ((d : ℝ) + r)))) = Z from hsum_active_eq]
        ring
      · rw [show δ₀ * ∑ j ∈ I_pos, (x j) ^ (-r / (d : ℝ)) * P.real (boxCell x0 L m j) =
            δ₀ * c₀ from rfl]
        dsimp only [δ₀]; field_simp [hc₀_pos.ne']
    have hsum := tendsto_finsetSum I_pos.attach hterm_tend
    rwa [hlim_eq] at hsum
  have hev_floor_ge1 : ∀ᶠ n : ℕ in atTop, ∀ j ∈ I_pos, 1 ≤ n_fl n j := by
    rw [Finset.eventually_all]; exact fun j hj ↦ (hfloor_tend_nat j hj).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hev_floor_ge1, hupper_tend.eventually
    (Iio_mem_nhds (by linarith : rhs + η / 2 < rhs + η))] with n hn_floor hn_ult
  refine le_trans ?_ hn_ult.le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr <| Nat.pos_iff_ne_zero.mpr fun hn0 ↦ by
    obtain ⟨j₀, hj₀⟩ := hIpos_ne; have hfl1 := hn_floor j₀ hj₀; simp [n_fl, hn0] at hfl1
  have hcode : ∀ j (hj : j ∈ I_pos), ∃ Γ_j : Finset (EuclideanSpace ℝ (Fin d)),
      (Γ_j : Set _) ⊆ boxClosed (cellCorner x0 L m j) (L / m) ∧ Γ_j.Nonempty ∧
      Γ_j.card ≤ n_fl n j ∧ quantizationDistortion (dist_S j hj) (μ_j j) r Γ_j <
        optQuantizationDistortion (dist_S j hj) (μ_j j) Set.univ r (n_fl n j) +
        ENNReal.ofReal (δ₀ * (n_fl n j : ℝ) ^ (-r / (d : ℝ))) := fun j hj ↦ by
    have hnj_pos : (0 : ℝ) < n_fl n j := by exact_mod_cast hn_floor j hj
    have hopt_fin := optQuantizationDistortion_mahalanobis_lt_top (hS_pos j hj)
      (cellCorner x0 L m j) hs_pos hr.le (hn_floor j hj)
    have hlt := ENNReal.lt_add_right hopt_fin.ne
      (ENNReal.ofReal_pos.mpr (mul_pos hδ₀_pos
        (Real.rpow_pos_of_pos hnj_pos (-r / (d : ℝ))))).ne'
    have hlt' : (⨅ (Γ : Finset (EuclideanSpace ℝ (Fin d))),
        ⨅ (_ : (Γ : Set _) ⊆ boxClosed (cellCorner x0 L m j) (L / m)),
        ⨅ (_ : Γ.Nonempty), ⨅ (_ : Γ.card ≤ n_fl n j),
        quantizationDistortion (dist_S j hj) (μ_j j) r Γ) <
        optQuantizationDistortion (dist_S j hj) (μ_j j) Set.univ r (n_fl n j) +
        ENNReal.ofReal (δ₀ * (n_fl n j : ℝ) ^ (-r / (d : ℝ))) := by
      rw [← optQuantizationDistortion_def, optQuantizationDistortion_mahalanobis_boxClosed_eq_univ
        (hS_pos j hj) (cellCorner x0 L m j) hs_pos hr.le (n_fl n j)]
      exact hlt
    by_contra hnone; push Not at hnone
    exact not_lt_of_ge (le_iInf fun Γ ↦ le_iInf fun h1 ↦ le_iInf fun h2 ↦
      le_iInf fun h3 ↦ hnone Γ h1 h2 h3) hlt'
  choose Γ_j hΓ_sub hΓ_ne hΓ_card hΓ_lt using hcode
  let Γ : Finset (EuclideanSpace ℝ (Fin d)) :=
    I_pos.biUnion fun j ↦ if hj : j ∈ I_pos then Γ_j j hj else ∅
  have hΓ_j_sub : ∀ j (hj : j ∈ I_pos), Γ_j j hj ⊆ Γ := fun j hj a ha ↦
    Finset.mem_biUnion.mpr ⟨j, hj, by simpa [hj] using ha⟩
  have hΓ_ne_all : Γ.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := hIpos_ne; exact (hΓ_ne j₀ hj₀).mono (hΓ_j_sub j₀ hj₀)
  have hΓ_U : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ U := fun a ha ↦ by
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp ha) with ⟨j, hj, ha'⟩
    simp only [hj, ↓reduceDIte] at ha'
    exact hKenv_sub (hsub j (hIpos_sub hj) (hΓ_sub j hj ha'))
  have hΓ_card : Γ.card ≤ n := by
    have hle : ((∑ j ∈ I_pos, n_fl n j : ℕ) : ℝ) ≤ (n : ℝ) := by
      rw [Nat.cast_sum]
      exact (Finset.sum_le_sum fun j hj ↦ Nat.floor_le (mul_nonneg hn_pos.le
        (hx_pos j hj).le)).trans_eq (by rw [← Finset.mul_sum, hx_sum, mul_one])
    exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun j hj ↦ by
      simpa [hj] using hΓ_card j hj).trans (by exact_mod_cast hle))
  have hΓ_bound : matrixFieldQuantDistortion S (proxyMeasure P x0 L m) r Γ ≤
      ∑ j ∈ I_pos.attach, P (boxCell x0 L m j.1) *
        quantizationDistortion (dist_S j.1 j.2) (μ_j j.1) r (Γ_j j.1 j.2) := by
    rw [matrixFieldQuantDistortion_proxyMeasure_eq_sum S P x0 L m r hΓ_ne_all,
      ← Finset.sum_attach I_pos]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_right
      (step1_cell_matrixField_le_mahalanobis hS_cont hKenv_comp hKenv_sub hL hm
        (hsub j.1 (hIpos_sub j.2)) hr rfl (hS_pos j.1 j.2) (hΓ_ne j.1 j.2)
        (hΓ_sub j.1 j.2) (hΓ_j_sub j.1 j.2)) _
  let cell_hi (j : {j // j ∈ I_pos}) : ℝ := P.real (boxCell x0 L m j.1) *
    (realOptQuantizationDistortion (dist_S j.1 j.2) (μ_j j.1) Set.univ r (n_fl n j.1) +
      δ₀ * (n_fl n j.1 : ℝ) ^ (-r / (d : ℝ)))
  have hcell_nn : ∀ j : {j // j ∈ I_pos}, 0 ≤ cell_hi j := fun j ↦
    mul_nonneg measureReal_nonneg (add_nonneg (realOptQuantizationDistortion_nonneg _ _ _ _ _)
      (mul_nonneg hδ₀_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  have hcell_le : ∀ j ∈ I_pos.attach, P (boxCell x0 L m j.1) *
      quantizationDistortion (dist_S j.1 j.2) (μ_j j.1) r (Γ_j j.1 j.2) ≤
      ENNReal.ofReal (cell_hi j) := fun j _ ↦ by
    have hopt_fin := optQuantizationDistortion_mahalanobis_lt_top (hS_pos j.1 j.2)
      (cellCorner x0 L m j.1) hs_pos hr.le (hn_floor j.1 j.2)
    refine (mul_le_mul_right (hΓ_lt j.1 j.2).le (P (boxCell x0 L m j.1))).trans_eq ?_
    conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top P (boxCell x0 L m j.1)),
      ← measureReal_def, ← ENNReal.ofReal_toReal hopt_fin.ne, ← realOptQuantizationDistortion_def]
    rw [← ENNReal.ofReal_add (realOptQuantizationDistortion_nonneg _ _ _ _ _)
        (mul_nonneg hδ₀_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)),
      ← ENNReal.ofReal_mul measureReal_nonneg]
  have hreal_le : realMatrixFieldOptQuantDistortion S (proxyMeasure P x0 L m) U r n ≤
      ∑ j ∈ I_pos.attach, cell_hi j := by
    rw [realMatrixFieldOptQuantDistortion_def]
    refine ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun j _ ↦ hcell_nn j)
      ((matrixFieldOptQuantDistortion_le_of_subset S (proxyMeasure P x0 L m) U r hΓ_U hΓ_ne_all
        hΓ_card).trans (hΓ_bound.trans ((Finset.sum_le_sum hcell_le).trans_eq
          (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hcell_nn j).symm)))
  have hscale : (n : ℝ) ^ (r / (d : ℝ)) * ∑ j ∈ I_pos.attach, cell_hi j = upper n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnj_pos : (0 : ℝ) < (n_fl n j.1 : ℕ) := by exact_mod_cast hn_floor j.1 j.2
    dsimp only [cell_hi]
    rw [neg_div, Real.rpow_neg hnj_pos.le, Real.div_rpow hn_pos.le hnj_pos.le]
    field_simp [(Real.rpow_pos_of_pos hnj_pos (r / (d : ℝ))).ne']
  exact (mul_le_mul_of_nonneg_left hreal_le (Real.rpow_nonneg hn_pos.le _)).trans_eq hscale

/-- **Step 1 (Matrix-Field Proxy Upper Bound)**: asymptotic `limsup` upper bound for
`proxyMeasure P x0 L m` in terms of `S_j^+ = S(cellCenter j) + ε_m • 1`. -/
theorem tendsto_limsup_proxy_matrixFieldOptQuantDistortion_le {d : ℕ} (hd : 1 ≤ d)
    {r : ℝ} (hr : 0 < r) {U K K_env : Set (EuclideanSpace ℝ (Fin d))}
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hS_cont : ContinuousOn S U) (hPos : ∀ x ∈ U, (S x).PosDef)
    (hKenv_comp : IsCompact K_env) (hKenv_sub : K_env ⊆ U)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] (hPac : P ≪ volume)
    (hPK : P Kᶜ = 0) (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (hKbox : K ⊆ boxClosed x0 L) {m : ℕ} (hm : 1 ≤ m)
    (hsub : ∀ j ∈ activeIdx K x0 L m, boxClosed (cellCorner x0 L m j) (L / m) ⊆ K_env) :
    let ε_m := matrixFieldModulus S K_env (Real.sqrt d * (L / m))
    let S_plus := fun j : Fin d → Fin m ↦
      S (cellCenter x0 L m j) + ε_m • (1 : Matrix (Fin d) (Fin d) ℝ)
    Filter.limsup (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
        realMatrixFieldOptQuantDistortion S (proxyMeasure P x0 L m) U r n) atTop ≤
      hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
        (L / (m : ℝ)) ^ r * (∑ j ∈ activeIdx K x0 L m,
          (P.real (boxCell x0 L m j)) ^ ((d : ℝ) / ((d : ℝ) + r)) *
            (S_plus j).det ^ (r / (2 * ((d : ℝ) + r)))) ^ (((d : ℝ) + r) / (d : ℝ)) := by
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
      realMatrixFieldOptQuantDistortion S (proxyMeasure P x0 L m) U r n) :=
    Filter.IsBoundedUnder.isCoboundedUnder_le ⟨0, Filter.eventually_map.mpr (Eventually.of_forall
      fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (realMatrixFieldOptQuantDistortion_nonneg _ _ _ _ _))⟩
  exact le_of_forall_pos_le_add fun η hη ↦ Filter.limsup_le_of_le hcobdd
    (step1_matrixField_eventually_le_rhs hd hr hS_cont hPos hKenv_comp hKenv_sub P hPac hPK
      x0 hL hKbox hm hsub η hη)

private lemma contractedBox_mahalanobis_le_matrixField {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    {U K_env : Set (EuclideanSpace ℝ (Fin d))}
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hS_cont : ContinuousOn S U) (hKenv_comp : IsCompact K_env) (hKenv_sub : K_env ⊆ U)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    {x0 : EuclideanSpace ℝ (Fin d)} {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m)
    {j : Fin d → Fin m} (hbox : boxClosed (cellCorner x0 L m j) (L / m) ⊆ K_env)
    {S_j : Matrix (Fin d) (Fin d) ℝ}
    (hS_eq : S_j = S (cellCenter x0 L m j) -
      matrixFieldModulus S K_env (Real.sqrt d * (L / m)) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hSj : S_j.PosDef) {ϖ η : ℝ} (hϖ : 0 < ϖ) (hs_ϖ : 0 < L / m - 2 * ϖ)
    (hη1 : η < 1) {γ_j : Finset (EuclideanSpace ℝ (Fin d))} (hγ_ne : γ_j.Nonempty)
    (hγ_box : (γ_j : Set _) ⊆ boxClosed (cellCorner x0 L m j) (L / m))
    (hfw : ∀ ξ ∈ contractedBox (cellCorner x0 L m j) (L / m) ϖ,
      ∀ x ∈ U \ interior (boxClosed (cellCorner x0 L m j) (L / m)),
        ∃ a ∈ γ_j, matrixFieldCost S ξ a ≤ matrixFieldCost S ξ x)
    {Γ : Finset (EuclideanSpace ℝ (Fin d))} (hΓU : (Γ : Set _) ⊆ U) (hΓ_ne : Γ.Nonempty)
    [DecidablePred (· ∈ interior (boxClosed (cellCorner x0 L m j) (L / m)))]
    {β_j : ℕ} (hβ1 : 1 ≤ β_j)
    (hcard_le : (Γ.filter (· ∈ interior (boxClosed (cellCorner x0 L m j) (L / m))) ∪ γ_j).card ≤
      β_j)
    (hbd : (1 - η) * hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
        S_j.det ^ (r / (2 * (d : ℝ))) ≤
      (β_j : ℝ) ^ (r / (d : ℝ)) * realOptQuantizationDistortion
        (mahalanobisDist S_j hSj.posSemidef) (unitCubeMeasure d) Set.univ r β_j) :
    ENNReal.ofReal ((1 - η) * ((L / (m : ℝ)) ^ d)⁻¹ * (L / m - 2 * ϖ) ^ ((d : ℝ) + r) *
        hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r) *
        ENNReal.ofReal (P.real (boxCell x0 L m j) * S_j.det ^ (r / (2 * (d : ℝ))) *
          (β_j : ℝ) ^ (-r / (d : ℝ))) ≤
      P (boxCell x0 L m j) *
        matrixFieldQuantDistortion S (boxUniformMeasure (cellCorner x0 L m j) (L / m)) r Γ := by
  let s : ℝ := L / m; let s_ϖ : ℝ := s - 2 * ϖ
  have hs_pos : 0 < s := div_pos hL (by exact_mod_cast hm)
  have h1η : 0 ≤ 1 - η := by linarith
  let Q_r := hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r
  have hQ_pos : 0 < Q_r := hypercubeConstant_pos hd
    (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) (fun _ h ↦ norm_eq_zero.mp h) hr
  let dist_S := mahalanobisDist S_j hSj.posSemidef
  let c_ϖ := cellCorner x0 L m j + WithLp.toLp 2 fun _ ↦ ϖ
  let μ_ϖ := boxUniformMeasure c_ϖ s_ϖ; let μ_j := boxUniformMeasure (cellCorner x0 L m j) s
  let Γ_j := Γ.filter (· ∈ interior (boxClosed (cellCorner x0 L m j) s)) ∪ γ_j
  have hΓj_ne : Γ_j.Nonempty := hγ_ne.mono Finset.subset_union_right
  have hΓj_box : (Γ_j : Set _) ⊆ boxClosed (cellCorner x0 L m j) s := fun a ha ↦ by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp ha) with ha_f | ha_γ
    · exact interior_subset (Finset.mem_filter.mp ha_f).2
    · exact hγ_box ha_γ
  have hpt_le : ∀ ξ ∈ contractedBox (cellCorner x0 L m j) s ϖ,
      (Γ_j.inf' hΓj_ne fun a ↦ dist_S ξ a) ^ r ≤
        (Γ.inf' hΓ_ne fun a ↦ matrixFieldSqrtDist S ξ a) ^ r := fun ξ hξ_con ↦ by
    refine ENNReal.rpow_le_rpow ?_ hr.le
    obtain ⟨b, hb, hb_min⟩ := Finset.exists_mem_eq_inf' hΓj_ne (fun x ↦ matrixFieldCost S ξ x)
    obtain ⟨a, ha, ha_min⟩ := Finset.exists_mem_eq_inf' hΓ_ne (fun x ↦ matrixFieldSqrtDist S ξ x)
    have hinf_le : (Γ_j.inf' hΓj_ne fun x ↦ matrixFieldCost S ξ x) ≤ matrixFieldCost S ξ a := by
      by_cases ha_int : a ∈ interior (boxClosed (cellCorner x0 L m j) s)
      · exact Finset.inf'_le _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, ha_int⟩))
      · obtain ⟨w, hw, hw_le⟩ := hfw ξ hξ_con a ⟨hΓU ha, ha_int⟩
        exact (Finset.inf'_le _ (Finset.mem_union_right _ hw)).trans hw_le
    have hcost_le : matrixFieldCost S ξ b ≤ matrixFieldCost S ξ a := hb_min ▸ hinf_le
    have hmah_le := (mahalanobis_sub_and_add_matrixFieldCost hS_cont hKenv_comp hKenv_sub
      hL.le hm hbox ξ (hΓj_box hb)).1
    rw [← hS_eq] at hmah_le
    refine (Finset.inf'_le (fun x ↦ dist_S ξ x) hb).trans ?_
    dsimp only [dist_S]
    rw [mahalanobisDist_eq_ofReal_sqrt_inner, ha_min, matrixFieldSqrtDist_def]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hmah_le.trans hcost_le))
  have h1 : ENNReal.ofReal (s_ϖ ^ d) * quantizationDistortion dist_S μ_ϖ r Γ_j =
      ∫⁻ ξ in contractedBox (cellCorner x0 L m j) s ϖ,
        (Γ_j.inf' hΓj_ne fun a ↦ dist_S ξ a) ^ r ∂volume := by
    dsimp only [μ_ϖ, s_ϖ, s]
    rw [quantizationDistortion_of_nonempty _ _ _ hΓj_ne,
      boxUniformMeasure_eq_smul_volume_restrict c_ϖ hs_ϖ, lintegral_smul_measure, smul_eq_mul,
      ← contractedBox_def, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hs_ϖ.le d),
      mul_inv_cancel₀ (pow_ne_zero d hs_ϖ.ne'), ENNReal.ofReal_one, one_mul]
  have h2 : ∫⁻ ξ in contractedBox (cellCorner x0 L m j) s ϖ,
        (Γ_j.inf' hΓj_ne fun a ↦ dist_S ξ a) ^ r ∂volume ≤
      ∫⁻ ξ in boxClosed (cellCorner x0 L m j) s,
        (Γ.inf' hΓ_ne fun a ↦ matrixFieldSqrtDist S ξ a) ^ r ∂volume :=
    (setLIntegral_mono' (isClosed_contractedBox _ _ _).measurableSet hpt_le).trans
      (lintegral_mono_set (contractedBox_subset_boxClosed _ s hϖ.le))
  have hint_con : ENNReal.ofReal ((s ^ d)⁻¹ * s_ϖ ^ d) *
      quantizationDistortion dist_S μ_ϖ r Γ_j ≤ matrixFieldQuantDistortion S μ_j r Γ := by
    calc ENNReal.ofReal ((s ^ d)⁻¹ * s_ϖ ^ d) * quantizationDistortion dist_S μ_ϖ r Γ_j
      _ = ENNReal.ofReal (s ^ d)⁻¹ *
          (ENNReal.ofReal (s_ϖ ^ d) * quantizationDistortion dist_S μ_ϖ r Γ_j) := by
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ ENNReal.ofReal (s ^ d)⁻¹ * ∫⁻ ξ in boxClosed (cellCorner x0 L m j) s,
          (Γ.inf' hΓ_ne fun a ↦ matrixFieldSqrtDist S ξ a) ^ r ∂volume := by
        rw [h1]; exact mul_le_mul_right h2 _
      _ = matrixFieldQuantDistortion S μ_j r Γ := by
        dsimp only [μ_j, s]
        rw [matrixFieldQuantDistortion_def, quantizationDistortion_of_nonempty _ _ _ hΓ_ne,
          boxUniformMeasure_eq_smul_volume_restrict (cellCorner x0 L m j) hs_pos,
          lintegral_smul_measure, smul_eq_mul]
  have hβ_pos : (0 : ℝ) < β_j := by exact_mod_cast hβ1
  have hopt_low : ENNReal.ofReal ((1 - η) * Q_r * S_j.det ^ (r / (2 * (d : ℝ))) *
      (β_j : ℝ) ^ (-r / (d : ℝ))) ≤
      optQuantizationDistortion dist_S (unitCubeMeasure d) Set.univ r β_j := by
    have hmul : (1 - η) * Q_r * S_j.det ^ (r / (2 * (d : ℝ))) * (β_j : ℝ) ^ (-r / (d : ℝ)) ≤
        realOptQuantizationDistortion dist_S (unitCubeMeasure d) Set.univ r β_j := by
      have h1_eq : ((β_j : ℝ) ^ (r / (d : ℝ)) *
          realOptQuantizationDistortion dist_S (unitCubeMeasure d) Set.univ r β_j) *
          (β_j : ℝ) ^ (-r / (d : ℝ)) =
          realOptQuantizationDistortion dist_S (unitCubeMeasure d) Set.univ r β_j := by
        rw [mul_comm ((β_j : ℝ) ^ (r / (d : ℝ))), mul_assoc, ← Real.rpow_add hβ_pos,
          neg_div, add_neg_cancel, Real.rpow_zero, mul_one]
      exact (mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg hβ_pos.le _)).trans_eq h1_eq
    rw [realOptQuantizationDistortion_def] at hmul
    exact (ENNReal.ofReal_le_ofReal hmul).trans ENNReal.ofReal_toReal_le
  have hq_ge : ENNReal.ofReal (s_ϖ ^ r) *
      optQuantizationDistortion dist_S (unitCubeMeasure d) Set.univ r β_j ≤
      quantizationDistortion dist_S μ_ϖ r Γ_j := by
    rw [← optQuantizationDistortion_mahalanobisDist_boxUniformMeasure
      S_j hSj.posSemidef c_ϖ hs_ϖ hr.le β_j]
    exact optQuantizationDistortion_le_of_subset _ _ _ r (Set.subset_univ _) hΓj_ne hcard_le
  have hcomb := (mul_le_mul_right ((mul_le_mul_right hopt_low _).trans hq_ge)
    (ENNReal.ofReal ((s ^ d)⁻¹ * s_ϖ ^ d))).trans hint_con
  refine le_trans ?_ (mul_le_mul_right hcomb (P (boxCell x0 L m j)))
  conv_rhs =>
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (boxCell x0 L m j)), ← measureReal_def]
  have hSdet_nn : 0 ≤ S_j.det := hSj.det_pos.le
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul measureReal_nonneg]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  rw [Real.rpow_add hs_ϖ, Real.rpow_natCast]; ring

/-- **Steps 2–4 (Matrix-Field Proxy Lower Bound)**: asymptotic `liminf` lower bound for
`proxyMeasure P x0 L m` under boundary/infinity escape control for `K_env`. -/
theorem le_liminf_proxy_matrixFieldOptQuantDistortion {d : ℕ} (hd : 1 ≤ d)
    {r : ℝ} (hr : 0 < r) {U K K_env : Set (EuclideanSpace ℝ (Fin d))}
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hS_cont : ContinuousOn S U) (hPos : ∀ x ∈ U, (S x).PosDef)
    (hKenv_comp : IsCompact K_env) (hKenv_sub : K_env ⊆ U)
    (hesc_Kenv : ∃ K' : Set (EuclideanSpace ℝ (Fin d)), IsCompact K' ∧ K' ⊆ U ∧
      ∃ c : ℝ, 0 < c ∧ ∀ ξ ∈ K_env, ∀ x ∈ U \ K', c ≤ matrixFieldCost S ξ x)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] (hPac : P ≪ volume)
    (hPK : P Kᶜ = 0) (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (hKbox : K ⊆ boxClosed x0 L) {m : ℕ} (hm : 1 ≤ m)
    (hsub : ∀ j ∈ activeIdx K x0 L m, boxClosed (cellCorner x0 L m j) (L / m) ⊆ K_env)
    (hS_sub_pos : ∀ j ∈ activeIdx K x0 L m, (S (cellCenter x0 L m j) -
      matrixFieldModulus S K_env (Real.sqrt d * (L / m)) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef) :
    let ε_m := matrixFieldModulus S K_env (Real.sqrt d * (L / m))
    let S_minus := fun j : Fin d → Fin m ↦
      S (cellCenter x0 L m j) - ε_m • (1 : Matrix (Fin d) (Fin d) ℝ)
    hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
        (L / (m : ℝ)) ^ r * (∑ j ∈ activeIdx K x0 L m,
          (P.real (boxCell x0 L m j)) ^ ((d : ℝ) / ((d : ℝ) + r)) *
            (S_minus j).det ^ (r / (2 * ((d : ℝ) + r)))) ^ (((d : ℝ) + r) / (d : ℝ)) ≤
      Filter.liminf (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
        realMatrixFieldOptQuantDistortion S (proxyMeasure P x0 L m) U r n) atTop := by
  classical
  intro ε_m S_minus
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let s : ℝ := L / m; have hs_pos : 0 < s := div_pos hL (by exact_mod_cast hm)
  have hPbox : P (boxClosed x0 L)ᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hKbox) hPK
  have : IsFiniteMeasure (proxyMeasure P x0 L m) := by
    have := isProbabilityMeasure_proxyMeasure hPac hL hPbox hm; infer_instance
  let I_pos := posIdx P x0 L m
  have hIpos_ne : I_pos.Nonempty := posIdx_nonempty hPac hL hPbox hm
  have hIpos_sub : I_pos ⊆ activeIdx K x0 L m := posIdx_subset_activeIdx hPK x0 L m
  have hS_pos : ∀ j ∈ I_pos, (S_minus j).PosDef := fun j hj ↦ hS_sub_pos j (hIpos_sub hj)
  have hP_pos : ∀ j ∈ I_pos, 0 < P.real (boxCell x0 L m j) := fun j hj ↦ by
    rw [measureReal_def]; exact ENNReal.toReal_pos (mem_posIdx_iff.mp hj).ne' (measure_ne_top P _)
  let dist_S (j : Fin d → Fin m) (hj : j ∈ I_pos) :=
    mahalanobisDist (S_minus j) (hS_pos j hj).posSemidef
  let μ_j (j : Fin d → Fin m) := boxUniformMeasure (cellCorner x0 L m j) s
  let p_exp : ℝ := (d : ℝ) / ((d : ℝ) + r); let q_exp : ℝ := ((d : ℝ) + r) / (d : ℝ)
  let Q_r := hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r
  have hQ_pos : 0 < Q_r := hypercubeConstant_pos hd
    (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) (fun _ h ↦ norm_eq_zero.mp h) hr
  let sum_det : ℝ := ∑ j ∈ activeIdx K x0 L m,
    (P.real (boxCell x0 L m j)) ^ p_exp * (S_minus j).det ^ (r / (2 * ((d : ℝ) + r)))
  have hsum_eq_pos : sum_det = ∑ j ∈ I_pos,
      (P.real (boxCell x0 L m j) * (S_minus j).det ^ (r / (2 * (d : ℝ)))) ^ p_exp :=
    sum_active_eq_sum_pos hd hr hPK x0 L S_minus hS_pos
  have hsum_nn : 0 ≤ sum_det := by
    rw [hsum_eq_pos]
    exact Finset.sum_nonneg fun j hj ↦ Real.rpow_nonneg
      (mul_nonneg (hP_pos j hj).le (Real.rpow_nonneg (hS_pos j hj).det_pos.le _)) _
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
      realMatrixFieldOptQuantDistortion S (proxyMeasure P x0 L m) U r n) :=
    Filter.IsCoboundedUnder.of_frequently_le (step1_matrixField_eventually_le_rhs hd hr hS_cont hPos
      hKenv_comp hKenv_sub P hPac hPK x0 hL hKbox hm hsub 1 zero_lt_one).frequently
  have hvarpi_bound : ∀ ϖ : ℝ, 0 < ϖ → ϖ < s / 2 → ∀ η : ℝ, 0 < η → η < 1 →
      (1 - η) * (s ^ d)⁻¹ * (s - 2 * ϖ) ^ ((d : ℝ) + r) * Q_r * sum_det ^ q_exp ≤
      Filter.liminf (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
        realMatrixFieldOptQuantDistortion S (proxyMeasure P x0 L m) U r n) atTop := by
    intro ϖ hϖ hϖs η _ hη1
    have h1η : 0 ≤ 1 - η := by linarith
    let s_ϖ : ℝ := s - 2 * ϖ; have hs_ϖ : 0 < s_ϖ := by linarith
    obtain ⟨γ, ν, hγ_spec⟩ := exists_uniform_matrixField_firewall hS_cont hPos hKenv_comp hKenv_sub
      hesc_Kenv hϖ hϖs
    have hK0_ex : ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ j (hj : j ∈ I_pos), ∀ k ≥ K₀,
        (1 - η) * Q_r * (S_minus j).det ^ (r / (2 * (d : ℝ))) ≤ (k : ℝ) ^ (r / (d : ℝ)) *
          realOptQuantizationDistortion (dist_S j hj) (unitCubeMeasure d) Set.univ r k := by
      have hev_all : ∀ᶠ k : ℕ in atTop, ∀ j ∈ I_pos.attach,
          (1 - η) * (Q_r * (S_minus j.1).det ^ (r / (2 * (d : ℝ)))) ≤ (k : ℝ) ^ (r / (d : ℝ)) *
            realOptQuantizationDistortion (dist_S j.1 j.2) (unitCubeMeasure d) Set.univ r k := by
        rw [Finset.eventually_all]; intro j _
        exact (tendsto_realOptQuantizationDistortion_mahalanobis_unitCube hd (hS_pos j.1 j.2)
          hr).eventually (Ici_mem_nhds (mul_lt_of_lt_one_left (mul_pos hQ_pos
            (Real.rpow_pos_of_pos (hS_pos j.1 j.2).det_pos _)) (by linarith)))
      obtain ⟨K₀, hK₀⟩ := (hev_all.and (eventually_ge_atTop 1)).exists_forall_of_atTop
      exact ⟨max 1 K₀, le_max_left 1 _, fun j hj k hk ↦ by
        simpa only [mul_assoc] using (hK₀ k ((le_max_right 1 K₀).trans hk)).1 ⟨j, hj⟩
          (Finset.mem_attach _ _)⟩
    obtain ⟨K₀, hK0_1, hK0_bound⟩ := hK0_ex
    let C_pts : ℝ := (I_pos.card : ℝ) * ((K₀ : ℝ) + (ν : ℝ))
    have hC_nn : 0 ≤ C_pts := by positivity
    let pre_c : ℝ := (1 - η) * (s ^ d)⁻¹ * s_ϖ ^ ((d : ℝ) + r) * Q_r * sum_det ^ q_exp
    have hpre_nn : 0 ≤ pre_c := by positivity
    have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + C_pts)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 + C_pts / (n : ℝ))⁻¹) atTop (𝓝 (1 + 0)⁻¹) :=
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          tendsto_natCast_atTop_atTop)).inv₀ (by norm_num)
      rw [add_zero, inv_one] at h1
      refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      field_simp [hn_pos.ne']
    have htend_factor : Tendsto (fun n : ℕ ↦
        ((n : ℝ) / ((n : ℝ) + C_pts)) ^ (r / (d : ℝ)) * pre_c) atTop (𝓝 pre_c) := by
      simpa using (hdiv.rpow_const (p := r / (d : ℝ)) (Or.inl one_ne_zero)).mul_const pre_c
    have hev_g_le : ∀ᶠ n : ℕ in atTop,
        ((n : ℝ) / ((n : ℝ) + C_pts)) ^ (r / (d : ℝ)) * pre_c ≤ (n : ℝ) ^ (r / (d : ℝ)) *
          realMatrixFieldOptQuantDistortion S (proxyMeasure P x0 L m) U r n := by
      filter_upwards [Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ hn⟩] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hlow_opt : ENNReal.ofReal (((n : ℝ) + C_pts) ^ (-r / (d : ℝ)) * pre_c) ≤
          matrixFieldOptQuantDistortion S (proxyMeasure P x0 L m) U r n := by
        rw [matrixFieldOptQuantDistortion_def, optQuantizationDistortion_def]
        refine le_iInf fun Γ ↦ le_iInf fun hΓU ↦ le_iInf fun hΓ_ne ↦ le_iInf fun hΓ_card ↦ ?_
        let F_cell (j : Fin d → Fin m) :=
          Γ.filter (· ∈ interior (boxClosed (cellCorner x0 L m j) s))
        let β_j (j : Fin d → Fin m) : ℕ := max K₀ ((F_cell j).card + ν)
        have hint_sub : ∀ j, interior (boxClosed (cellCorner x0 L m j) s) ⊆ boxCell x0 L m j := by
          intro j ξ hξ i; rw [interior_boxClosed_eq] at hξ; have hξi := hξ i
          simp only [cellCorner_apply, s, Set.mem_Ioo, Set.mem_Ico] at hξi ⊢; push_cast
          exact ⟨hξi.1.le, by linarith [hξi.2]⟩
        have hsum_β_le : ∑ j ∈ I_pos, (β_j j : ℝ) ≤ (n : ℝ) + C_pts := by
          have hdisj : (I_pos : Set (Fin d → Fin m)).PairwiseDisjoint F_cell := by
            intro j₁ _ j₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro a ha1 ha2
            simp only [F_cell, Finset.mem_filter] at ha1 ha2
            exact Set.disjoint_left.mp (pairwiseDisjoint_boxCell x0 L m
              (Set.mem_univ j₁) (Set.mem_univ j₂) hne) (hint_sub j₁ ha1.2) (hint_sub j₂ ha2.2)
          have hfilt_le : ∑ j ∈ I_pos, (F_cell j).card ≤ n := by
            rw [← Finset.card_biUnion hdisj]
            exact (Finset.card_le_card fun a ha ↦ by
              rcases Finset.mem_biUnion.mp ha with ⟨j, _, ha'⟩
              exact (Finset.mem_filter.mp ha').1).trans hΓ_card
          have hnat : ∑ j ∈ I_pos, β_j j ≤ n + I_pos.card * (K₀ + ν) := by
            have hβ_le : ∀ j, β_j j ≤ (F_cell j).card + (K₀ + ν) := fun j ↦
              max_le (by omega) (by omega)
            refine (Finset.sum_le_sum fun j _ ↦ hβ_le j).trans ?_
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
            exact Nat.add_le_add_right hfilt_le _
          dsimp only [C_pts]; exact_mod_cast hnat
        let a (j : Fin d → Fin m) : ℝ :=
          P.real (boxCell x0 L m j) * (S_minus j).det ^ (r / (2 * (d : ℝ)))
        let b (j : Fin d → Fin m) : ℝ := (β_j j : ℝ)
        have ha_nn : ∀ j ∈ I_pos, 0 ≤ a j := fun j hj ↦
          mul_nonneg (hP_pos j hj).le (Real.rpow_nonneg (hS_pos j hj).det_pos.le _)
        have hb_pos : ∀ j ∈ I_pos, 0 < b j := fun j _ ↦
          Nat.cast_pos.mpr (hK0_1.trans (le_max_left _ _))
        have hrev := finset_sum_rpow_le_reverse_holder I_pos ha_nn hb_pos hd_pos hr
        rw [show ∑ j ∈ I_pos, a j ^ p_exp = sum_det from hsum_eq_pos.symm] at hrev
        have hB_pos : 0 < (n : ℝ) + C_pts := add_pos_of_pos_of_nonneg hn_pos hC_nn
        have hrev2 : ((n : ℝ) + C_pts) ^ (-r / (d : ℝ)) * sum_det ^ q_exp ≤
            ∑ j ∈ I_pos, a j * b j ^ (-r / (d : ℝ)) := by
          have h2 := mul_le_mul_of_nonneg_left (hrev.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Finset.sum_nonneg fun j hj ↦ (hb_pos j hj).le) hsum_β_le
              (div_nonneg hr.le hd_pos.le))
            (Finset.sum_nonneg fun j hj ↦ mul_nonneg (ha_nn j hj)
              (Real.rpow_nonneg (hb_pos j hj).le _))))
            (Real.rpow_nonneg hB_pos.le (-r / (d : ℝ)))
          rwa [mul_left_comm, show ((n : ℝ) + C_pts) ^ (-r / (d : ℝ)) *
            ((n : ℝ) + C_pts) ^ (r / (d : ℝ)) = 1 by
              rw [← Real.rpow_add hB_pos, neg_div, neg_add_cancel, Real.rpow_zero], mul_one] at h2
        let const_pref : ℝ := (1 - η) * (s ^ d)⁻¹ * s_ϖ ^ ((d : ℝ) + r) * Q_r
        have hpref_nn : 0 ≤ const_pref := by positivity
        rw [← matrixFieldQuantDistortion_def,
          matrixFieldQuantDistortion_proxyMeasure_eq_sum S P x0 L m r hΓ_ne]
        calc ENNReal.ofReal (((n : ℝ) + C_pts) ^ (-r / (d : ℝ)) * pre_c)
          _ = ENNReal.ofReal (const_pref * (((n : ℝ) + C_pts) ^ (-r / (d : ℝ)) *
              sum_det ^ q_exp)) :=
            congrArg ENNReal.ofReal (by dsimp only [pre_c, const_pref]; ring)
          _ ≤ ENNReal.ofReal (const_pref * ∑ j ∈ I_pos, a j * b j ^ (-r / (d : ℝ))) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrev2 hpref_nn)
          _ = ∑ j ∈ I_pos.attach, ENNReal.ofReal const_pref *
              ENNReal.ofReal (a j.1 * b j.1 ^ (-r / (d : ℝ))) := by
            rw [ENNReal.ofReal_mul hpref_nn, ENNReal.ofReal_sum_of_nonneg fun j hj ↦
                mul_nonneg (ha_nn j hj) (Real.rpow_nonneg (hb_pos j hj).le _),
              Finset.mul_sum, ← Finset.sum_attach I_pos]
          _ ≤ ∑ j ∈ I_pos.attach,
              P (boxCell x0 L m j.1) * matrixFieldQuantDistortion S (μ_j j.1) r Γ :=
            Finset.sum_le_sum fun j _ ↦ by
              obtain ⟨hγ_ne, hγ_card, hγ_box, hfw⟩ :=
                hγ_spec (cellCorner x0 L m j.1) (hsub j.1 (hIpos_sub j.2))
              exact contractedBox_mahalanobis_le_matrixField hd hr hS_cont hKenv_comp hKenv_sub
                P hL hm (hsub j.1 (hIpos_sub j.2)) rfl (hS_pos j.1 j.2) hϖ hs_ϖ hη1
                hγ_ne hγ_box hfw hΓU hΓ_ne (hK0_1.trans (le_max_left _ _))
                ((Finset.card_union_le _ _).trans
                  ((Nat.add_le_add_left hγ_card _).trans (le_max_right _ _)))
                (hK0_bound j.1 j.2 (β_j j.1) (le_max_left _ _))
          _ = ∑ j ∈ I_pos, P (boxCell x0 L m j) * matrixFieldQuantDistortion S (μ_j j) r Γ :=
            Finset.sum_attach I_pos (fun j ↦
              P (boxCell x0 L m j) * matrixFieldQuantDistortion S (μ_j j) r Γ)
      have htop_mf := matrixFieldOptQuantDistortion_proxy_lt_top S hKenv_comp hKenv_sub
        ⟨cellCenter x0 L m hIpos_ne.choose, hsub _ (hIpos_sub hIpos_ne.choose_spec)
          (cellCenter_mem_boxClosed x0 hL.le hm _)⟩
        (proxyMeasure_compl_eq_zero hPK x0 hL hm hsub) hr.le hn
      have hreal_low : ((n : ℝ) + C_pts) ^ (-r / (d : ℝ)) * pre_c ≤
          realMatrixFieldOptQuantDistortion S (proxyMeasure P x0 L m) U r n := by
        rw [realMatrixFieldOptQuantDistortion_def]
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
          (hlow_opt.trans_eq (ENNReal.ofReal_toReal htop_mf.ne).symm)
      have hfac : ((n : ℝ) / ((n : ℝ) + C_pts)) ^ (r / (d : ℝ)) =
          (n : ℝ) ^ (r / (d : ℝ)) * ((n : ℝ) + C_pts) ^ (-r / (d : ℝ)) := by
        rw [Real.div_rpow hn_pos.le (add_pos_of_pos_of_nonneg hn_pos hC_nn).le, div_eq_mul_inv,
          ← Real.rpow_neg (add_pos_of_pos_of_nonneg hn_pos hC_nn).le, neg_div]
      rw [hfac, mul_assoc]
      exact mul_le_mul_of_nonneg_left hreal_low (Real.rpow_nonneg hn_pos.le (r / (d : ℝ)))
    have hbdd_g : Filter.IsBoundedUnder (· ≥ ·) atTop
        (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + C_pts)) ^ (r / (d : ℝ)) * pre_c) :=
      ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg
        (div_nonneg (Nat.cast_nonneg n) (add_nonneg (Nat.cast_nonneg n) hC_nn)) _) hpre_nn)⟩
    exact htend_factor.liminf_eq.symm.trans_le (Filter.liminf_le_liminf hev_g_le hbdd_g hcobdd)
  have hϖ_only : ∀ ϖ : ℝ, 0 < ϖ → ϖ < s / 2 →
      (s ^ d)⁻¹ * (s - 2 * ϖ) ^ ((d : ℝ) + r) * Q_r * sum_det ^ q_exp ≤
      Filter.liminf (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
        realMatrixFieldOptQuantDistortion S (proxyMeasure P x0 L m) U r n) atTop := by
    intro ϖ hϖ hϖs
    have h1 : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hη_tend : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * (s ^ d)⁻¹ *
        (s - 2 * ϖ) ^ ((d : ℝ) + r) * Q_r * sum_det ^ q_exp)
        atTop (𝓝 ((s ^ d)⁻¹ * (s - 2 * ϖ) ^ ((d : ℝ) + r) * Q_r * sum_det ^ q_exp)) := by
      simpa using (((h1.mul_const _).mul_const _).mul_const _).mul_const _
    exact le_of_tendsto hη_tend (Eventually.of_forall fun k ↦
      hvarpi_bound ϖ hϖ hϖs (1 / ((k : ℝ) + 2)) (by positivity)
        (by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]))
  have h_lim_ϖ : Tendsto (fun k : ℕ ↦ (s ^ d)⁻¹ * (s - 2 * ((s / 2) / ((k : ℝ) + 2))) ^
      ((d : ℝ) + r) * Q_r * sum_det ^ q_exp)
      atTop (𝓝 (Q_r * s ^ r * sum_det ^ q_exp)) := by
    have h0 : Tendsto (fun k : ℕ ↦ s - 2 * ((s / 2) / ((k : ℝ) + 2))) atTop (𝓝 (s - 2 * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
    rw [mul_zero, sub_zero] at h0
    have hrpow := h0.rpow_const (p := (d : ℝ) + r) (Or.inl hs_pos.ne')
    have hlim_val : (s ^ d)⁻¹ * s ^ ((d : ℝ) + r) * Q_r * sum_det ^ q_exp =
        Q_r * s ^ r * sum_det ^ q_exp := by
      rw [Real.rpow_add hs_pos, Real.rpow_natCast,
        show (s ^ d)⁻¹ * (s ^ d * s ^ r) = s ^ r by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d hs_pos.ne'), one_mul]]; ring
    rw [← hlim_val]
    exact ((tendsto_const_nhds.mul hrpow).mul_const _).mul_const _
  exact le_of_tendsto h_lim_ϖ (Eventually.of_forall fun k ↦
    hϖ_only ((s / 2) / ((k : ℝ) + 2)) (by positivity)
      (div_lt_self (half_pos hs_pos) (by linarith [Nat.cast_nonneg (α := ℝ) k])))

end MatrixFieldProxyAsymptotics

end Papers.arxiv_2604_02354

end
