module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zetai Cen, Chenfei Gu, Jin Zhu, Ting Li,
   Yunxiao Chen, Chengchun Shi, "Learning Perturbations to Extrapolate Your LLM",
   arXiv:2605.13284 (v1), https://arxiv.org/abs/2605.13284. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13284.Model
public import Papers.arxiv_2605_13284.FisherConsistency
public import Papers.arxiv_2605_13284.UniformConvergence
public import Papers.arxiv_2605_13284.EmpiricalProcessBounds
public import Papers.arxiv_2605_13284.StochasticEquicontinuity
public import Papers.arxiv_2605_13284.OverparametrizedConsistency
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import TauCeti.Analysis.Matrix.EuclideanLin
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Over-Parameterized Convergence Rate and Tubular Hessian Utilities

Formalizes `thm: consistency_2_rate` (Section 3, lines 553–558; proof in Appendix C, lines
1644–1711) of Cen et al. (`arXiv:2605.13284v1`) together with shared tubular-neighborhood,
averaged-Hessian, measurability, and score-CLT lemmas reused in `OverparametrizedNormality.lean`:

* `tendsto_proj_diff_notMem_range_of_rel_interior`: bridges relative-interior projection stability
  w.p.a.1 to the projection-range alignment condition `γ̂_n - Π_{Γ*}(γ̂_n) ∈ range Q` w.p.a.1.
* `overparametrized_convergence_rate`, `overparametrized_convergence_rate_of_tendsto_norm`:
  repaired rate theorem `d(γ̂_n, Γ*) = O_P(n^{-1/2} + ‖Ψ_n(γ̂_n)‖)`.

See `README.md#formalization-notes` for the Lemma 1 alignment and range-membership repairs.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology InnerProductSpace

namespace Papers.arxiv_2605_13284

/-! ### 1. Probability, Matrix, and Tubular Neighborhood Utilities -/

section Helpers

/-- Union bound on real measures for `S ⊆ A ∪ B`. -/
theorem measureReal_sub_union2_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {S A B : Set Ω} (h : S ⊆ A ∪ B) : P.real S ≤ P.real A + P.real B :=
  (measureReal_mono h (measure_ne_top P _)).trans (measureReal_union_le A B)

/-- Convergence to `0` of `P.real (S n)` when `S n ⊆ A n ∪ B n` and both pieces vanish. -/
theorem tendsto_probReal_of_sub_union2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {S A B : ℕ → Set Ω} (h : ∀ n, S n ⊆ A n ∪ B n)
    (hA : Tendsto (fun n ↦ P.real (A n)) atTop (𝓝 0))
    (hB : Tendsto (fun n ↦ P.real (B n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P.real (S n)) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_sub_union2_le (h n))
    (by simpa only [add_zero] using hA.add hB)

private lemma measureReal_sub_union4_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {S A B C D : Set Ω} (h : S ⊆ (A ∪ B) ∪ (C ∪ D)) :
    P.real S ≤ P.real A + P.real B + P.real C + P.real D := by
  have h1 := measureReal_sub_union2_le (P := P) h
  have h2 := measureReal_union_le (μ := P) A B
  have h3 := measureReal_union_le (μ := P) C D; linarith

/-- Five-event union bound on real measures. -/
theorem measureReal_sub_union5_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {S A B C D E : Set Ω} (h : S ⊆ ((A ∪ B) ∪ C) ∪ (D ∪ E)) :
    P.real S ≤ P.real A + P.real B + P.real C + P.real D + P.real E := by
  have h1 := measureReal_sub_union2_le (P := P) h
  have h2 := measureReal_union_le (μ := P) (A ∪ B) C
  have h3 := measureReal_union_le (μ := P) A B
  have h4 := measureReal_union_le (μ := P) D E; linarith

/-- Conjugation identity `Matrix.toEuclideanCLM (Qᵀ M_T Q) = Qᵀ ∘ T ∘ Q`. -/
theorem toEuclideanCLM_conj {p r₀ : ℕ} (Q : Matrix (Fin p) (Fin r₀) ℝ)
    (T : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Qᵀ * (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm T * Q) =
      Qᵀ.toEuclideanLin.toContinuousLinearMap.comp
        (T.comp Q.toEuclideanLin.toContinuousLinearMap) := by
  let M_T := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm T; ext u i
  have hT : T (Q.toEuclideanLin.toContinuousLinearMap u) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) M_T (Q.toEuclideanLin.toContinuousLinearMap u) := by
    simp [M_T]
  change (Matrix.toEuclideanCLM (𝕜 := ℝ) (Qᵀ * M_T * Q) u) i = _
  simp only [ContinuousLinearMap.comp_apply]
  rw [hT]; simp only [Matrix.toEuclideanCLM_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply]
  change ((Qᵀ * M_T * Q) *ᵥ u.ofLp) i = (Qᵀ *ᵥ (M_T *ᵥ (Q *ᵥ u.ofLp))) i
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma dist_convexComb_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ₁ γ₂ p₁ p₂ : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (a • γ₁ + b • γ₂) (a • p₁ + b • p₂) ≤ a * dist γ₁ p₁ + b * dist γ₂ p₂ := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show (a • γ₁ + b • γ₂) - (a • p₁ + b • p₂) = a • (γ₁ - p₁) + b • (γ₂ - p₂) by module]
  exact (norm_add_le _ _).trans (add_le_add
    (by rw [norm_smul, Real.norm_of_nonneg ha]) (by rw [norm_smul, Real.norm_of_nonneg hb]))

private lemma convex_paramSetDist_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hne : S.Nonempty) (hconv : Convex ℝ S) (r : ℝ) :
    Convex ℝ {γ : E | paramSetDist γ S < r} := by
  intro γ₁ hγ₁ γ₂ hγ₂ a b ha hb hab
  simp only [mem_ofPred_eq, paramSetDist_def] at hγ₁ hγ₂ ⊢
  obtain ⟨p₁, hp₁, hd₁⟩ := (Metric.infDist_lt_iff hne).mp hγ₁
  obtain ⟨p₂, hp₂, hd₂⟩ := (Metric.infDist_lt_iff hne).mp hγ₂
  refine (Metric.infDist_lt_iff hne).mpr ⟨a • p₁ + b • p₂, hconv hp₁ hp₂ ha hb hab,
    (dist_convexComb_le γ₁ γ₂ p₁ p₂ ha hb).trans_lt ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa [show b = 1 by linarith] using hd₂
  · calc a * dist γ₁ p₁ + b * dist γ₂ p₂ < a * r + b * r := add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left hd₁ ha_pos) (mul_le_mul_of_nonneg_left hd₂.le hb)
      _ = r := by linear_combination r * hab

private lemma convex_paramSetDist_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {S : Set E} (hne : S.Nonempty) (hclosed : IsClosed S) (hconv : Convex ℝ S)
    (r : ℝ) : Convex ℝ {γ : E | paramSetDist γ S ≤ r} := by
  intro γ₁ hγ₁ γ₂ hγ₂ a b ha hb hab
  simp only [mem_ofPred_eq] at hγ₁ hγ₂ ⊢
  let p₁ := Optimization.convexProj S γ₁; let p₂ := Optimization.convexProj S γ₂
  refine (paramSetDist_le_dist_of_mem (hconv (Optimization.convexProj_mem hne hclosed hconv γ₁)
    (Optimization.convexProj_mem hne hclosed hconv γ₂) ha hb hab)).trans
    ((dist_convexComb_le γ₁ γ₂ p₁ p₂ ha hb).trans ?_)
  have hd₁ : dist γ₁ p₁ ≤ r := by rwa [dist_convexProj_eq_paramSetDist S hne hclosed hconv]
  have hd₂ : dist γ₂ p₂ ≤ r := by rwa [dist_convexProj_eq_paramSetDist S hne hclosed hconv]
  nlinarith [show a * r + b * r = r by linear_combination r * hab]

private lemma isCompact_paramSetDist_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] {S : Set E}
    (hne : S.Nonempty) (hclosed : IsClosed S) (hconv : Convex ℝ S) (hS_comp : IsCompact S)
    (r : ℝ) : IsCompact {γ : E | paramSetDist γ S ≤ r} := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_le
    (by simpa only [paramSetDist_def] using Metric.continuous_infDist_pt S) continuous_const, ?_⟩
  obtain ⟨R, hR⟩ := hS_comp.isBounded.subset_closedBall (0 : E)
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := r + R)).subset fun γ hγ ↦ ?_
  exact Metric.mem_closedBall.mpr ((dist_triangle γ (Optimization.convexProj S γ) 0).trans
    (add_le_add ((dist_convexProj_eq_paramSetDist S hne hclosed hconv γ).trans_le hγ)
      (Metric.mem_closedBall.mp (hR (Optimization.convexProj_mem hne hclosed hconv γ)))))

/-- Existence of a positive radius `δ₀` giving compact convex `δ₀`- and open convex
`(2 * δ₀)`-tubular neighborhoods around a closed convex subset `ΓStar ⊆ Γ₀ ∩ interior Γ`. -/
theorem exists_tubularNbhd_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    {Γ Γ₀ ΓStar : Set E} (hΓ_comp : IsCompact Γ) (hΓ₀_open : IsOpen Γ₀)
    (hne : ΓStar.Nonempty) (hclosed : IsClosed ΓStar) (hconv : Convex ℝ ΓStar)
    (hsub_Γ₀ : ΓStar ⊆ Γ₀) (hsub_int : ΓStar ⊆ interior Γ) :
    ∃ δ₀ > 0, IsCompact {γ : E | paramSetDist γ ΓStar ≤ δ₀} ∧
      Convex ℝ {γ : E | paramSetDist γ ΓStar ≤ δ₀} ∧
      IsOpen {γ : E | paramSetDist γ ΓStar < 2 * δ₀} ∧
      Convex ℝ {γ : E | paramSetDist γ ΓStar < 2 * δ₀} ∧
      {γ : E | paramSetDist γ ΓStar < 2 * δ₀} ⊆ Γ₀ ∩ interior Γ := by
  classical
  have hstat_comp : IsCompact ΓStar :=
    hΓ_comp.of_isClosed_subset hclosed (hsub_int.trans interior_subset)
  have hballs : ∀ c ∈ ΓStar, ∃ r > 0, Metric.ball c r ⊆ Γ₀ ∩ interior Γ :=
    fun c hc ↦ Metric.isOpen_iff.mp (hΓ₀_open.inter isOpen_interior) c ⟨hsub_Γ₀ hc, hsub_int hc⟩
  let r_of : E → ℝ := fun c ↦ if hc : c ∈ ΓStar then (hballs c hc).choose / 2 else 1
  have hr_pos : ∀ c, 0 < r_of c := fun c ↦ by
    dsimp only [r_of]; split_ifs with hc; exacts [half_pos (hballs c hc).choose_spec.1, zero_lt_one]
  obtain ⟨F, hFsub, hFfin, hFcov⟩ := hstat_comp.elim_finite_subcover_image
    (fun c _ ↦ Metric.isOpen_ball) (fun c hc ↦ Set.mem_biUnion hc (Metric.mem_ball_self (hr_pos c)))
  have hFne : hFfin.toFinset.Nonempty := by
    have ⟨γ₀, hγ₀⟩ := hne; obtain ⟨c, hcF, _⟩ := Set.mem_iUnion₂.mp (hFcov hγ₀)
    exact ⟨c, hFfin.mem_toFinset.mpr hcF⟩
  let δ_open : ℝ := hFfin.toFinset.inf' hFne r_of
  refine ⟨δ_open / 2, half_pos ((Finset.lt_inf'_iff hFne).mpr fun c _ ↦ hr_pos c),
    isCompact_paramSetDist_le hne hclosed hconv hstat_comp _,
    convex_paramSetDist_le hne hclosed hconv _,
    isOpen_lt (by simpa only [paramSetDist_def] using Metric.continuous_infDist_pt ΓStar)
      continuous_const,
    convex_paramSetDist_lt hne hconv _, fun γ hγ ↦ ?_⟩
  change paramSetDist γ ΓStar < 2 * (δ_open / 2) at hγ
  rw [mul_div_cancel₀ _ two_ne_zero, paramSetDist_def] at hγ
  obtain ⟨y, hy_mem, hy_dist⟩ := (Metric.infDist_lt_iff hne).mp hγ
  obtain ⟨c, hcF, hcy⟩ := Set.mem_iUnion₂.mp (hFcov hy_mem)
  have hc_stat : c ∈ ΓStar := hFsub hcF
  have hδ_le : δ_open ≤ r_of c := Finset.inf'_le r_of (hFfin.mem_toFinset.mpr hcF)
  have h2r : 2 * r_of c = (hballs c hc_stat).choose := by
    simp only [r_of, hc_stat, ↓reduceDIte]; ring
  exact (hballs c hc_stat).choose_spec.2
    (Metric.mem_ball.mpr (by linarith [dist_triangle γ y c, Metric.mem_ball.mp hcy]))

/-- Mean-value Lipschitz bound on a convex subset `K ⊆ Γ₀` from bounded Fréchet derivatives. -/
theorem lipschitz_of_hasFDerivAt_on_convex {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {K Γ₀ : Set E}
    (hK_conv : Convex ℝ K) (hK_sub : K ⊆ Γ₀) {f : E → F} {f' : E → E →L[ℝ] F} {C : ℝ}
    (hf : ∀ γ ∈ Γ₀, HasFDerivAt f (f' γ) γ) (hbd : ∀ γ ∈ Γ₀, ‖f' γ‖ ≤ C) :
    ∀ γ₁ ∈ K, ∀ γ₂ ∈ K, ‖f γ₁ - f γ₂‖ ≤ C * dist γ₁ γ₂ := fun γ₁ h₁ γ₂ h₂ ↦ by
  rw [dist_eq_norm]
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun γ hγ ↦ (hf γ (hK_sub hγ)).hasFDerivWithinAt)
    (fun γ hγ ↦ hbd γ (hK_sub hγ)) hK_conv h₂ h₁

/-- Invertibility (`det ≠ 0`) of a matrix whose negation is positive definite. -/
theorem det_ne_zero_of_neg_posDef {r₀ : ℕ} {HStar : Matrix (Fin r₀) (Fin r₀) ℝ}
    (hpd : (-HStar).PosDef) : HStar.det ≠ 0 := by
  have h := hpd.det_pos.ne'; rw [Matrix.det_neg] at h; exact right_ne_zero_of_mul h

private lemma exists_pos_mul_norm_le_toEuclideanLin {r₀ : ℕ}
    {HStar : Matrix (Fin r₀) (Fin r₀) ℝ} (hdet : HStar.det ≠ 0) :
    ∃ c > 0, ∀ u : EuclideanSpace ℝ (Fin r₀), c * ‖u‖ ≤ ‖HStar.toEuclideanLin u‖ := by
  let e := HStar.toEuclideanCLE hdet
  let eInv : EuclideanSpace ℝ (Fin r₀) →L[ℝ] EuclideanSpace ℝ (Fin r₀) := e.symm
  refine ⟨(‖eInv‖ + 1)⁻¹, inv_pos.mpr (by positivity), fun u ↦ ?_⟩
  rw [inv_mul_le_iff₀ (by positivity : 0 < ‖eInv‖ + 1)]
  calc ‖u‖ = ‖eInv (e u)‖ := by simp [eInv]
    _ ≤ ‖eInv‖ * ‖e u‖ := eInv.le_opNorm (e u)
    _ ≤ (‖eInv‖ + 1) * ‖HStar.toEuclideanLin u‖ := mul_le_mul (by linarith)
        (by rw [Matrix.toEuclideanCLE_apply]) (norm_nonneg _) (by positivity)

private lemma toEuclideanLin_transpose_mul_hessMat {Θ B : Type*} {d L K r p r₀ : ℕ}
    (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Q : Matrix (Fin p) (Fin r₀) ℝ)
    (HStar : Matrix (Fin r₀) (Fin r₀) ℝ) {γStar : EuclideanSpace ℝ (Fin p)}
    (hsymm : (hessMat M μ γStar).IsSymm) (halign : (1 - Q * Qᵀ) * hessMat M μ γStar = 0)
    (hconstH : Qᵀ * hessMat M μ γStar * Q = HStar) (v : EuclideanSpace ℝ (Fin p)) :
    Qᵀ.toEuclideanLin (popHessian M μ γStar v) = HStar.toEuclideanLin (Qᵀ.toEuclideanLin v) := by
  have htr := congrArg Matrix.transpose halign
  rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
    Matrix.transpose_transpose, hsymm.eq, Matrix.transpose_zero, Matrix.mul_sub,
    Matrix.mul_one] at htr
  have hcomm : Qᵀ * hessMat M μ γStar = HStar * Qᵀ := by
    conv_lhs => rw [sub_eq_zero.mp htr]; simp only [← Matrix.mul_assoc, hconstH]
  rw [← show (hessMat M μ γStar).toEuclideanLin v = popHessian M μ γStar v from
    by rw [hessMat_def, ← Matrix.toEuclideanCLM_apply]; simp]
  simp only [Matrix.toLpLin_apply]; ext i
  change (Qᵀ *ᵥ (hessMat M μ γStar *ᵥ v.ofLp)) i = (HStar *ᵥ (Qᵀ *ᵥ v.ofLp)) i
  rw [Matrix.mulVec_mulVec, hcomm, Matrix.mulVec_mulVec]

/-- Projection recovery `Q (Qᵀ v) = v` for vectors `v ∈ range Q`. -/
theorem range_Q_eq_Q_mul_transpose {p r₀ : ℕ} (Q : Matrix (Fin p) (Fin r₀) ℝ)
    (hQ : Qᵀ * Q = 1) {v : EuclideanSpace ℝ (Fin p)} (hv : v ∈ LinearMap.range Q.toEuclideanLin) :
    Q.toEuclideanLin (Qᵀ.toEuclideanLin v) = v := by
  obtain ⟨u, rfl⟩ := hv; congr 1; simp only [Matrix.toLpLin_apply]; ext i
  change (Qᵀ *ᵥ (Q *ᵥ u.ofLp)) i = u.ofLp i; rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

/-- `AEMeasurable` closure for `if ω ∈ s then f ω else g ω` on a null-measurable set `s`. -/
theorem aemeasurable_ite_of_null {Ω F : Type*} [MeasurableSpace Ω] [TopologicalSpace F]
    [MeasurableSpace F] [BorelSpace F] [TopologicalSpace.PseudoMetrizableSpace F]
    [SecondCountableTopology F] {P : Measure Ω} {s : Set Ω} [∀ ω, Decidable (ω ∈ s)]
    (hs : NullMeasurableSet s P) {f g : Ω → F} (hf : AEMeasurable f P)
    (hg : AEMeasurable g P) : AEMeasurable (fun ω ↦ if ω ∈ s then f ω else g ω) P :=
  (AEStronglyMeasurable.piecewise hs
    (hf.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
    (hg.aestronglyMeasurable.mono_measure Measure.restrict_le_self)).aemeasurable.congr
    (ae_of_all P fun ω ↦ by by_cases h : ω ∈ s <;> simp [Set.piecewise, h])

/-- `AEMeasurable` of sample averages evaluated at an a.e.-measurable estimator in `K`. -/
theorem aemeasurable_empAvg_compact {Ω Θ F : Type*} {d L K' r : ℕ} [MeasurableSpace Ω]
    [MetricSpace Θ] [SecondCountableTopology Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F] {P : Measure Ω} {K : Set Θ}
    {Z : ℕ → Ω → PerturbTrainingObs d L K' r} (hZ : ∀ i, AEMeasurable (Z i) P)
    {f : Θ → PerturbTrainingObs d L K' r → F} (hf_cont : ∀ z, ContinuousOn (fun γ ↦ f γ z) K)
    (hf_meas : ∀ γ ∈ K, Measurable (fun z ↦ f γ z))
    {γ_hat : Ω → Θ} (hγ_mem : ∀ ω, γ_hat ω ∈ K) (hγ_meas : AEMeasurable γ_hat P) (n : ℕ) :
    AEMeasurable (fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, f (γ_hat ω) (Z i.1 ω)) P := by
  have hunc : Measurable (Function.uncurry fun γ : ↥K ↦ fun z ↦ f γ.1 z) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun z ↦ continuousOn_iff_continuous_domRestrict.mp (hf_cont z)) (fun γ ↦ hf_meas γ.1 γ.2)
  have hsum : AEMeasurable (fun ω ↦ ∑ i : Fin n, f (γ_hat ω) (Z i.1 ω)) P :=
    (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      hunc.comp_aemeasurable ((hγ_meas.subtype_mk (hfs := hγ_mem)).prodMk (hZ i.1))).congr
      (ae_of_all P fun ω ↦ rfl)
  exact (hsum.const_smul (n : ℝ)⁻¹).congr (ae_of_all P fun ω ↦ rfl)

/-- `BddAbove` of empirical-vs-expectation norms over `K` under an integrable envelope `D`. -/
theorem bddAbove_empDiff_range {Ω 𝓏 Θ F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Measure Ω} {K : Set Θ} {Z : ℕ → Ω → 𝓏}
    {g : Θ → 𝓏 → F} {D : 𝓏 → ℝ} (hD_ω : Integrable (fun ω' ↦ D (Z 0 ω')) P)
    (hg_bd : ∀ γ ∈ K, ∀ z, ‖g γ z‖ ≤ D z) (n : ℕ) (ω : Ω) : BddAbove ((fun γ ↦
      ‖(n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, g γ (Z i ω)) - ∫ ω', g γ (Z 0 ω') ∂P‖) '' K) := by
  refine ⟨(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, D (Z i ω)) + ∫ ω', D (Z 0 ω') ∂P, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  have h1 : ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g γ (Z i ω)‖ ≤
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, D (Z i ω) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hg_bd γ hγ (Z i ω))) (inv_nonneg.mpr (Nat.cast_nonneg n))
  exact (norm_sub_le _ _).trans (add_le_add h1 ((norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (ae_of_all P fun _ ↦ norm_nonneg _) hD_ω
      (ae_of_all P fun ω' ↦ hg_bd γ hγ (Z 0 ω')))))

/-- Line-segment averaged empirical Hessian operator on the `δ₀`-tubular neighborhood of `ΓStar`,
clamped to `popHessian M μ (Π_{ΓStar}(γ̂_n))` outside the tube. -/
def avgHessianTubular {Θ B Ω : Type*} {p d L K r : ℕ}
    (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (ΓStar : Set (EuclideanSpace ℝ (Fin p))) (δ₀ : ℝ)
    (ψ' : EuclideanSpace ℝ (Fin p) → PerturbTrainingObs d L K r →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)))
    (Z : ℕ → Ω → PerturbTrainingObs d L K r) (γ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  let p₀ := Optimization.convexProj ΓStar (γ_hat n ω)
  if paramSetDist (γ_hat n ω) ΓStar < δ₀ then
    ∫ t in (0 : ℝ)..1, (n : ℝ)⁻¹ • ∑ i : Fin n, ψ' (p₀ + t • (γ_hat n ω - p₀)) (Z i.1 ω)
  else popHessian M μ p₀

/-- Definitional unfolding of `avgHessianTubular`. -/
theorem avgHessianTubular_def {Θ B Ω : Type*} {p d L K r : ℕ}
    (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (ΓStar : Set (EuclideanSpace ℝ (Fin p))) (δ₀ : ℝ)
    (ψ' : EuclideanSpace ℝ (Fin p) → PerturbTrainingObs d L K r →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)))
    (Z : ℕ → Ω → PerturbTrainingObs d L K r) (γ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (n : ℕ) (ω : Ω) :
    avgHessianTubular M μ ΓStar δ₀ ψ' Z γ_hat n ω =
      let p₀ := Optimization.convexProj ΓStar (γ_hat n ω)
      if paramSetDist (γ_hat n ω) ΓStar < δ₀ then
        ∫ t in (0 : ℝ)..1, (n : ℝ)⁻¹ • ∑ i : Fin n, ψ' (p₀ + t • (γ_hat n ω - p₀)) (Z i.1 ω)
      else popHessian M μ p₀ := by rfl

/-- Integral Taylor expansion `Ψ_n(γ̂_n) - Ψ_n(Π_{Γ*}(γ̂_n)) = H̄_n (γ̂_n - Π_{Γ*}(γ̂_n))` on the
convex tubular neighborhood `S_open ⊆ Γ₀`. -/
theorem empAvg_taylor_on_tubular {Θ B Ω : Type*} {p d L K r : ℕ}
    (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) {Γ₀ ΓStar S_open : Set (EuclideanSpace ℝ (Fin p))}
    (hne : ΓStar.Nonempty) (hclosed : IsClosed ΓStar) (hconv : Convex ℝ ΓStar) {δ₀ : ℝ}
    (hS_conv : Convex ℝ S_open) (hS_sub : S_open ⊆ Γ₀) (hstat_S : ΓStar ⊆ S_open)
    (ψ' : EuclideanSpace ℝ (Fin p) → PerturbTrainingObs d L K r →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)))
    (hψ'_diff : ∀ γ ∈ Γ₀, ∀ z, HasFDerivAt (fun x ↦ sampleScoreDiff M x z) (ψ' γ z) γ)
    (hψ'_cont : ∀ z, ContinuousOn (fun γ ↦ ψ' γ z) Γ₀)
    {Z : ℕ → Ω → PerturbTrainingObs d L K r} {γ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {n : ℕ} {ω : Ω} (hdist : paramSetDist (γ_hat n ω) ΓStar < δ₀) (hmem_S : γ_hat n ω ∈ S_open) :
    empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω) -
        empiricalEstimatingEq M (Optimization.convexProj ΓStar (γ_hat n ω))
          (fun i : Fin n ↦ Z i.1 ω) =
      avgHessianTubular M μ ΓStar δ₀ ψ' Z γ_hat n ω
        (γ_hat n ω - Optimization.convexProj ΓStar (γ_hat n ω)) := by
  have hH_emp_cont : ContinuousOn (fun γ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, ψ' γ (Z i.1 ω)) S_open :=
    ((continuousOn_finsetSum Finset.univ fun i _ ↦ hψ'_cont (Z i.1 ω)).const_smul
      (n : ℝ)⁻¹).mono hS_sub
  have htaylor := sub_eq_integral_fderiv_smul hS_conv
    (fun γ hγ ↦ (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      hψ'_diff γ (hS_sub hγ) (Z i.1 ω)).const_smul (n : ℝ)⁻¹)
    hH_emp_cont hmem_S (hstat_S (Optimization.convexProj_mem hne hclosed hconv (γ_hat n ω)))
  rw [empiricalEstimatingEq_def, empiricalEstimatingEq_def, avgHessianTubular_def]
  simp only [hdist, ↓reduceIte]; exact htaylor

/-- `AEMeasurable` of `avgHessianTubular` under measurable observations and estimators. -/
theorem aemeasurable_avgHessianTubular {Θ B Ω : Type*} {p d L K r : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω}
    {M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r}
    {μ : Measure (PerturbTrainingObs d L K r)} {Γ₀ ΓStar : Set (EuclideanSpace ℝ (Fin p))}
    (hne : ΓStar.Nonempty) (hclosed : IsClosed ΓStar) (hconv : Convex ℝ ΓStar) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hK₀_Γ₀ : {γ | paramSetDist γ ΓStar ≤ δ₀} ⊆ Γ₀)
    (hH_cont : ContinuousOn (popHessian M μ) Γ₀)
    (ψ' : EuclideanSpace ℝ (Fin p) → PerturbTrainingObs d L K r →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)))
    (hψ'_cont : ∀ z, ContinuousOn (fun γ ↦ ψ' γ z) Γ₀)
    (hψ'_meas : ∀ γ ∈ Γ₀, Measurable (fun z ↦ ψ' γ z))
    {Z : ℕ → Ω → PerturbTrainingObs d L K r} {γ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hZ : ∀ i, AEMeasurable (Z i) P) (hγ_meas : ∀ n, AEMeasurable (γ_hat n) P) (n : ℕ) :
    AEMeasurable (avgHessianTubular M μ ΓStar δ₀ ψ' Z γ_hat n) P := by
  let E := EuclideanSpace ℝ (Fin p); have ⟨γ₀, hγ₀⟩ := hne
  have hγ₀_mem : γ₀ ∈ Γ₀ := hK₀_Γ₀ (by
    change paramSetDist γ₀ ΓStar ≤ δ₀; rw [paramSetDist_eq_zero_of_mem hγ₀]; exact hδ₀.le)
  let p_proj : E → E := Optimization.convexProj ΓStar
  have hp_cont : Continuous p_proj := Optimization.continuous_convexProj hne hclosed hconv
  have hH_proj_cont : Continuous (fun γ : E ↦ popHessian M μ (p_proj γ)) :=
    hH_cont.comp_continuous hp_cont fun γ ↦ hK₀_Γ₀ (by
      change paramSetDist (p_proj γ) ΓStar ≤ δ₀
      rw [paramSetDist_eq_zero_of_mem (Optimization.convexProj_mem hne hclosed hconv γ)]
      exact hδ₀.le)
  let u : ↥Γ₀ → PerturbTrainingObs d L K r → (E →L[ℝ] E) := fun γ z ↦ ψ' γ.1 z
  have hunc : Measurable (Function.uncurry u) := measurable_uncurry_of_continuous_of_measurable
    (fun z ↦ continuousOn_iff_continuous_domRestrict.mp (hψ'_cont z)) (fun γ ↦ hψ'_meas γ.1 γ.2)
  let pt_raw : ℝ × E → E := fun q ↦
    if paramSetDist q.2 ΓStar < δ₀ ∧ q.1 ∈ Set.Icc (0 : ℝ) 1 then
      p_proj q.2 + q.1 • (q.2 - p_proj q.2)
    else γ₀
  have hpt_raw_mem (q : ℝ × E) : pt_raw q ∈ Γ₀ := by
    dsimp only [pt_raw]; split_ifs with h
    · refine hK₀_Γ₀ ((paramSetDist_le_dist_of_mem
        (Optimization.convexProj_mem hne hclosed hconv q.2)).trans ?_)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) h.2.2).trans
        (by rw [← dist_eq_norm, dist_convexProj_eq_paramSetDist ΓStar hne hclosed hconv]
            exact h.1.le)
    · exact hγ₀_mem
  let pt : ℝ × E → ↥Γ₀ := fun q ↦ ⟨pt_raw q, hpt_raw_mem q⟩
  have hdist_cont : Continuous (fun γ : E ↦ paramSetDist γ ΓStar) := by
    simpa only [paramSetDist_def] using Metric.continuous_infDist_pt ΓStar
  have hpt_meas : Measurable pt := (Measurable.ite
    ((measurableSet_lt (hdist_cont.comp continuous_snd).measurable measurable_const).inter
      (measurableSet_Icc.preimage measurable_fst))
    ((hp_cont.comp continuous_snd).measurable.add (measurable_fst.smul
      (measurable_snd.sub (hp_cont.comp continuous_snd).measurable)))
    measurable_const).subtype_mk
  let γt := (hγ_meas n).mk (γ_hat n); let Zt : Fin n → Ω → _ := fun i ↦ (hZ i.1).mk (Z i.1)
  let Ft : Ω × ℝ → (E →L[ℝ] E) := fun q ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, u (pt (q.2, γt q.1)) (Zt i q.1)
  have hFt_meas : Measurable Ft := (Finset.measurable_sum Finset.univ fun i _ ↦ hunc.comp
    ((hpt_meas.comp (measurable_snd.prodMk
      ((hγ_meas n).measurable_mk.comp measurable_fst))).prodMk
      ((hZ i.1).measurable_mk.comp measurable_fst))).const_smul (n : ℝ)⁻¹
  have hdist_null : NullMeasurableSet {ω | paramSetDist (γt ω) ΓStar < δ₀} P :=
    (measurableSet_lt (hdist_cont.measurable.comp (hγ_meas n).measurable_mk)
      measurable_const).nullMeasurableSet
  refine (aemeasurable_ite_of_null hdist_null
    ((hFt_meas.stronglyMeasurable.aestronglyMeasurable
      (μ := P.prod (volume.restrict (Set.Ioc (0 : ℝ) 1)))).integral_prod_right').aemeasurable
    (hH_proj_cont.measurable.comp (hγ_meas n).measurable_mk).aemeasurable).congr ?_
  filter_upwards [(hγ_meas n).ae_eq_mk, ae_all_iff.mpr fun i : Fin n ↦ (hZ i.1).ae_eq_mk]
    with ω hγω hZω
  by_cases hdist : paramSetDist (γt ω) ΓStar < δ₀
  · have hdist' : paramSetDist (γ_hat n ω) ΓStar < δ₀ := by simpa only [γt, ← hγω] using hdist
    have hmem : ω ∈ {ω | paramSetDist (γt ω) ΓStar < δ₀} := hdist
    change (if ω ∈ {ω | paramSetDist (γt ω) ΓStar < δ₀} then
        ∫ t in Set.Ioc (0 : ℝ) 1, Ft (ω, t) else popHessian M μ (p_proj (γt ω))) =
      avgHessianTubular M μ ΓStar δ₀ ψ' Z γ_hat n ω
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot, avgHessianTubular_def]
    dsimp only
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hdist' hnot,
      intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hpt_raw_eq : pt_raw (t, γt ω) =
        p_proj (γ_hat n ω) + t • (γ_hat n ω - p_proj (γ_hat n ω)) := by
      have hcond : paramSetDist (γt ω) ΓStar < δ₀ ∧ t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨hdist, Set.Ioc_subset_Icc_self ht⟩
      change (if paramSetDist (γt ω) ΓStar < δ₀ ∧ t ∈ Set.Icc (0 : ℝ) 1 then
          p_proj (γt ω) + t • (γt ω - p_proj (γt ω)) else γ₀) = _
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hcond hnot]
      dsimp only [γt]; rw [← hγω]
    have hpt_eq : pt (t, γt ω) = ⟨_, hpt_raw_eq ▸ hpt_raw_mem (t, γt ω)⟩ := Subtype.ext hpt_raw_eq
    dsimp only [Ft]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [u]; rw [hpt_eq, hZω i]
  · have hdist' : ¬paramSetDist (γ_hat n ω) ΓStar < δ₀ := fun h ↦
      hdist (by simpa only [γt, ← hγω] using h)
    have hnmem : ω ∉ {ω | paramSetDist (γt ω) ΓStar < δ₀} := hdist
    change (if ω ∈ {ω | paramSetDist (γt ω) ΓStar < δ₀} then
        ∫ t in Set.Ioc (0 : ℝ) 1, Ft (ω, t) else popHessian M μ (p_proj (γt ω))) =
      avgHessianTubular M μ ΓStar δ₀ ψ' Z γ_hat n ω
    rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hnmem, avgHessianTubular_def]
    dsimp only
    rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hdist', hγω]

/-- Convergence in probability of `avgHessianTubular` to `popHessian M μ (Π_{ΓStar}(γ̂_n))`. -/
theorem tendsto_probReal_avgHessianTubular {Θ B Ω : Type*} {p d L K r : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r}
    {μ : Measure (PerturbTrainingObs d L K r)} {Γ₀ ΓStar : Set (EuclideanSpace ℝ (Fin p))}
    (hne : ΓStar.Nonempty) (hclosed : IsClosed ΓStar) (hconv : Convex ℝ ΓStar) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hK₀_comp : IsCompact {γ | paramSetDist γ ΓStar ≤ δ₀})
    (hK₀_Γ₀ : {γ | paramSetDist γ ΓStar ≤ δ₀} ⊆ Γ₀)
    (ψ' : EuclideanSpace ℝ (Fin p) → PerturbTrainingObs d L K r →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)))
    (hψ'_diff : ∀ γ ∈ Γ₀, ∀ z, HasFDerivAt (fun x ↦ sampleScoreDiff M x z) (ψ' γ z) γ)
    (hψ'_cont : ∀ z, ContinuousOn (fun γ ↦ ψ' γ z) Γ₀)
    (hψ'_meas : ∀ γ ∈ Γ₀, Measurable (fun z ↦ ψ' γ z))
    {D' : PerturbTrainingObs d L K r → ℝ} (hD'_int : Integrable D' μ)
    (hψ'_bd : ∀ γ ∈ Γ₀, ∀ z, ‖ψ' γ z‖ ≤ D' z) (hH_cont : ContinuousOn (popHessian M μ) Γ₀)
    {Z : ℕ → Ω → PerturbTrainingObs d L K r} (hindep : iIndepFun Z P)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P) (hmap : P.map (Z 0) = μ)
    {γ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hcons : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ paramSetDist (γ_hat n ω) ΓStar})
      atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      ‖avgHessianTubular M μ ΓStar δ₀ ψ' Z γ_hat n ω -
        popHessian M μ (Optimization.convexProj ΓStar (γ_hat n ω))‖}) atTop (𝓝 0) := by
  let K₀ : Set (EuclideanSpace ℝ (Fin p)) := {γ | paramSetDist γ ΓStar ≤ δ₀}
  have hZ0 : AEMeasurable (Z 0) P := (hident 0).aemeasurable_fst
  have hD'_map : Integrable D' (P.map (Z 0)) := hmap ▸ hD'_int
  have hU_tend := ulln_tendstoInMeasure_clm_fin hK₀_comp (fun _ _ hij ↦ hindep.indepFun hij)
    hident (fun z ↦ (hψ'_cont z).mono hK₀_Γ₀) (fun γ hγ ↦ hψ'_meas γ (hK₀_Γ₀ hγ))
    hD'_map (fun γ hγ z ↦ hψ'_bd γ (hK₀_Γ₀ hγ) z)
  have hD'_ω : Integrable (fun ω' ↦ D' (Z 0 ω')) P :=
    (integrable_map_measure hD'_map.aestronglyMeasurable hZ0).mp hD'_map
  have hpop_eq : ∀ γ ∈ K₀, popHessian M μ γ = ∫ ω', ψ' γ (Z 0 ω') ∂P := fun γ hγ ↦ by
    rw [popHessian_def, integral_congr_ae (ae_of_all _ fun z ↦ (hψ'_diff γ (hK₀_Γ₀ hγ) z).fderiv),
      ← hmap, integral_map hZ0 (hψ'_meas γ (hK₀_Γ₀ hγ)).aestronglyMeasurable]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    (hK₀_comp.uniformContinuousOn_of_continuous (hH_cont.mono hK₀_Γ₀)) (ε / 2) (half_pos hε)
  let δ := min δ₀ δ₁
  let U : ℕ → Ω → ℝ := fun n ω ↦ sSup ((fun γ ↦
    ‖(n : ℝ)⁻¹ • (∑ i : Fin n, ψ' γ (Z i.1 ω)) - ∫ ω', ψ' γ (Z 0 ω') ∂P‖) '' K₀)
  have hsub (n : ℕ) : {ω | ε ≤
      ‖avgHessianTubular M μ ΓStar δ₀ ψ' Z γ_hat n ω -
        popHessian M μ (Optimization.convexProj ΓStar (γ_hat n ω))‖} ⊆
      {ω | δ ≤ paramSetDist (γ_hat n ω) ΓStar} ∪ {ω | ε / 2 ≤ U n ω} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢; by_contra! hnot
    obtain ⟨hdist_lt, hU_lt⟩ := hnot
    have hdist_δ₀ : paramSetDist (γ_hat n ω) ΓStar < δ₀ := hdist_lt.trans_le (min_le_left _ _)
    let p₀ := Optimization.convexProj ΓStar (γ_hat n ω)
    have hp₀_mem : p₀ ∈ ΓStar := Optimization.convexProj_mem hne hclosed hconv (γ_hat n ω)
    have hp₀_K₀ : p₀ ∈ K₀ := by
      change paramSetDist p₀ ΓStar ≤ δ₀; rw [paramSetDist_eq_zero_of_mem hp₀_mem]; exact hδ₀.le
    rw [avgHessianTubular_def] at hω; dsimp only at hω
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hdist_δ₀ hnot] at hω
    let seg : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ p₀ + t • (γ_hat n ω - p₀)
    have hseg_dist : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        dist (seg t) p₀ ≤ paramSetDist (γ_hat n ω) ΓStar := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, ← dist_eq_norm,
        ← dist_convexProj_eq_paramSetDist ΓStar hne hclosed hconv]
      exact mul_le_of_le_one_left dist_nonneg ht.2
    have hseg_K₀ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, seg t ∈ K₀ := fun t ht ↦
      (paramSetDist_le_dist_of_mem hp₀_mem).trans ((hseg_dist t ht).trans hdist_δ₀.le)
    let H_emp : EuclideanSpace ℝ (Fin p) →
        (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :=
      fun γ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, ψ' γ (Z i.1 ω)
    have hseg_cont : Continuous seg := continuous_const.add (continuous_id.smul continuous_const)
    have hH_emp_cont : ContinuousOn H_emp Γ₀ :=
      (continuousOn_finsetSum Finset.univ fun i _ ↦ hψ'_cont (Z i.1 ω)).const_smul (n : ℝ)⁻¹
    have h_int1 : IntervalIntegrable (fun t ↦ H_emp (seg t)) volume 0 1 :=
      (hH_emp_cont.comp hseg_cont.continuousOn fun t ht ↦ hK₀_Γ₀ (hseg_K₀ t ht)).intervalIntegrable
    have h_int2 : IntervalIntegrable (fun t ↦ popHessian M μ (seg t)) volume 0 1 :=
      (hH_cont.comp hseg_cont.continuousOn fun t ht ↦ hK₀_Γ₀ (hseg_K₀ t ht)).intervalIntegrable
    have hsplit : (∫ t in (0 : ℝ)..1, H_emp (seg t)) - popHessian M μ p₀ =
        (∫ t in (0 : ℝ)..1, (H_emp (seg t) - popHessian M μ (seg t))) +
        (∫ t in (0 : ℝ)..1, (popHessian M μ (seg t) - popHessian M μ p₀)) := by
      rw [intervalIntegral.integral_sub h_int1 h_int2,
        intervalIntegral.integral_sub h_int2 intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, one_smul]; abel
    have hbdd_U : BddAbove ((fun γ ↦ ‖(n : ℝ)⁻¹ • (∑ i : Fin n, ψ' γ (Z i.1 ω)) -
        ∫ ω', ψ' γ (Z 0 ω') ∂P‖) '' K₀) := by
      simp_rw [fun γ ↦ Fin.sum_univ_eq_sum_range (fun i ↦ ψ' γ (Z i ω)) n]
      exact bddAbove_empDiff_range hD'_ω (fun γ hγ z ↦ hψ'_bd γ (hK₀_Γ₀ hγ) z) n ω
    have hnorm1 : ‖∫ t in (0 : ℝ)..1, (H_emp (seg t) - popHessian M μ (seg t))‖ ≤ U n ω :=
      (intervalIntegral.norm_integral_le_of_norm_le_const (C := U n ω) fun t ht ↦ by
        have htk := hseg_K₀ t (Set.uIoc_subset_uIcc ht)
        rw [hpop_eq (seg t) htk]; exact le_csSup hbdd_U ⟨seg t, htk, rfl⟩).trans_eq (by simp)
    have hnorm2 : ‖∫ t in (0 : ℝ)..1, (popHessian M μ (seg t) - popHessian M μ p₀)‖ ≤ ε / 2 :=
      (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun t ht ↦ by
        have hd := hδ₁ (seg t) (hseg_K₀ t (Set.uIoc_subset_uIcc ht)) p₀ hp₀_K₀
          ((hseg_dist t (Set.uIoc_subset_uIcc ht)).trans_lt (hdist_lt.trans_le (min_le_right _ _)))
        rw [dist_eq_norm] at hd; exact hd.le).trans_eq (by simp)
    have hlt : ‖(∫ t in (0 : ℝ)..1, H_emp (seg t)) - popHessian M μ p₀‖ < ε := by
      rw [hsplit]; exact (norm_add_le _ _).trans_lt (by linarith)
    exact not_le_of_gt hlt hω
  refine squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ (measureReal_mono (hsub n) (measure_ne_top P _)).trans (measureReal_union_le _ _)) ?_
  simpa only [add_zero] using
    (hcons δ (lt_min hδ₀ hδ₁_pos)).add (hU_tend (ε / 2) (half_pos hε))

/-- Multivariate central limit theorem for `√n • Ψ_n(γ₀)` at a zero `γ₀` of `popGrad M μ`. -/
theorem tendstoInDistribution_scoreAvg {Θ B Ω : Type*} {p d L K r : ℕ} [MeasurableSpace Ω]
    {M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r}
    {μ : Measure (PerturbTrainingObs d L K r)} {γ₀ : EuclideanSpace ℝ (Fin p)}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → PerturbTrainingObs d L K r}
    (hψ_meas : Measurable (fun z ↦ sampleScoreDiff M γ₀ z))
    (hψ₀_Lp : MemLp (sampleScoreDiff M γ₀) 2 μ) (hmean : popGrad M μ γ₀ = 0)
    (hindep : iIndepFun Z P) (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hmap : P.map (Z 0) = μ) : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • empiricalEstimatingEq M γ₀ (fun i : Fin n ↦ Z i.1 ω))
      atTop (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (fun _ ↦ P)
      (multivariateGaussian 0 (TauCeti.covMatrix (μ.map (sampleScoreDiff M γ₀)))) := by
  have hZ0 : AEMeasurable (Z 0) P := (hident 0).aemeasurable_fst
  have hmean_Z0 : ∫ ω', sampleScoreDiff M γ₀ (Z 0 ω') ∂P = 0 := by
    rw [← integral_map hZ0 hψ_meas.aestronglyMeasurable, hmap, ← popGrad_def]; exact hmean
  have hS_eq : (fun (n : ℕ) ω ↦ √(n : ℝ) • empiricalEstimatingEq M γ₀ (fun i : Fin n ↦ Z i.1 ω)) =
      fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, sampleScoreDiff M γ₀ (Z k ω) -
        (n : ℝ) • ∫ ω', sampleScoreDiff M γ₀ (Z 0 ω') ∂P) := by
    ext n ω i; refine congrFun (congrArg WithLp.ofLp ?_) i
    rw [hmean_Z0, smul_zero, sub_zero, empiricalEstimatingEq_def, smul_smul,
      Fin.sum_univ_eq_sum_range (fun k ↦ sampleScoreDiff M γ₀ (Z k ω)) n]
    rcases eq_or_ne n 0 with rfl | hn; · simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      congr 1; exact eq_inv_of_mul_eq_one_left
        (by rw [mul_right_comm, Real.mul_self_sqrt hn_pos.le, mul_inv_cancel₀ hn_pos.ne'])
  have hcov : TauCeti.covMatrix (P.map (fun ω ↦ sampleScoreDiff M γ₀ (Z 0 ω))) =
      TauCeti.covMatrix (μ.map (sampleScoreDiff M γ₀)) := by
    change TauCeti.covMatrix (P.map ((sampleScoreDiff M γ₀) ∘ Z 0)) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hψ_meas.aemeasurable hZ0, hmap]
  rw [hS_eq]; exact tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (hindep.comp (fun _ ↦ sampleScoreDiff M γ₀) (fun _ ↦ hψ_meas))
    (fun k ↦ (hident k).comp hψ_meas)
    ((memLp_map_measure_iff hψ_meas.aestronglyMeasurable hZ0).mp (hmap ▸ hψ₀_Lp))
    (hcov ▸ HasLaw.id)

end Helpers

/-! ### 2. Repaired Over-Parameterized Convergence Rate (`thm: consistency_2_rate`) -/

section ConvergenceRate

/-- Helper bridging relative-interior projection stability w.p.a.1 to the projection-range
alignment condition in `overparametrized_convergence_rate`. -/
theorem tendsto_proj_diff_notMem_range_of_rel_interior
    {Ω : Type*} {p r₀ : ℕ} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (ΓStar : Set (EuclideanSpace ℝ (Fin p))) (hne : ΓStar.Nonempty)
    (hclosed : IsClosed ΓStar) (hconv : Convex ℝ ΓStar)
    (Q : Matrix (Fin p) (Fin r₀) ℝ) (hQ : Qᵀ * Q = 1) (γ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (hrel : Tendsto (fun n : ℕ ↦ P.real {ω | ¬ ∃ δ > 0, ∀ v : EuclideanSpace ℝ (Fin p),
      Qᵀ *ᵥ v.ofLp = 0 → ‖v‖ < δ → Optimization.convexProj ΓStar (γ_hat n ω) + v ∈ ΓStar})
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      γ_hat n ω - Optimization.convexProj ΓStar (γ_hat n ω) ∉
        LinearMap.range Q.toEuclideanLin}) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono
    (s₂ := {ω | ¬ ∃ δ > 0, ∀ v : EuclideanSpace ℝ (Fin p),
      Qᵀ *ᵥ v.ofLp = 0 → ‖v‖ < δ → Optimization.convexProj ΓStar (γ_hat n ω) + v ∈ ΓStar})
    (fun ω hω hex ↦ hω (unique_identifiable_component_part2_of_rel_interior
      ΓStar hne hclosed hconv Q hQ (γ_hat n ω) hex).1)
    (measure_ne_top P _)) hrel

/-- **Repaired Theorem `thm: consistency_2_rate` (Over-parameterized convergence rate,
Section 3, lines 553–558; proof in Appendix C, lines 1644–1711)**:
`d(γ̂_n, Γ*) = O_P(n^{-1/2} + ‖Ψ_n(γ̂_n)‖)`. -/
theorem overparametrized_convergence_rate
    {Θ B Ω : Type*} {p r₀ d L K r : ℕ} [MeasurableSpace Ω]
    (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Γ Γ₀ : Set (EuclideanSpace ℝ (Fin p)))
    (Q : Matrix (Fin p) (Fin r₀) ℝ) (HStar : Matrix (Fin r₀) (Fin r₀) ℝ)
    (hComp : AssCompact M μ Γ) (hSmooth : AssSmoothJ M μ Γ Γ₀) (hHess : AssHessian M μ Γ Q)
    (hne : (stationarySet M μ Γ).Nonempty)
    (hsymm : ∀ γStar ∈ stationarySet M μ Γ, (hessMat M μ γStar).IsSymm)
    (halign : ∀ γStar ∈ stationarySet M μ Γ, (1 - Q * Qᵀ) * hessMat M μ γStar = 0)
    (hconstH : ∀ γStar ∈ stationarySet M μ Γ, Qᵀ * hessMat M μ γStar * Q = HStar)
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → PerturbTrainingObs d L K r}
    (hindep : iIndepFun Z P) (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hmap : P.map (Z 0) = μ) (γ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (hcons : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω |
      ε ≤ paramSetDist (γ_hat n ω) (stationarySet M μ Γ)}) atTop (𝓝 0))
    (hproj_range : Tendsto (fun n : ℕ ↦ P.real {ω |
      γ_hat n ω - Optimization.convexProj (stationarySet M μ Γ) (γ_hat n ω) ∉
        LinearMap.range Q.toEuclideanLin})
      atTop (𝓝 0)) :
    ∀ η > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop, P.real {ω |
      C * ((√(n : ℝ))⁻¹ +
        ‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖) ≤
        paramSetDist (γ_hat n ω) (stationarySet M μ Γ)} < η := by
  classical
  let E := EuclideanSpace ℝ (Fin p); let ΓStar := stationarySet M μ Γ
  obtain ⟨hclosed, hconv, _, _, hQ_orth, hH_neg_pd⟩ := assHessian_iff.mp hHess
  have hZ0 : AEMeasurable (Z 0) P := (hident 0).aemeasurable_fst
  have : IsProbabilityMeasure μ :=
    hmap ▸ (Measure.isProbabilityMeasure_map_iff hZ0).mpr inferInstance
  obtain ⟨hΓ_comp, hstat_int⟩ := assCompact_iff.mp hComp
  obtain ⟨hΓ₀_open, hstat_Γ₀, _, hψ_meas, ⟨D, hD_int, hψ_bd⟩, hψ_lp,
    ⟨ψ', hψ'_diff, hψ'_cont, hψ'_meas, ⟨D', hD'_lp, hψ'_bd⟩⟩⟩ := assSmoothJ_iff.mp hSmooth
  obtain ⟨δ₀, hδ₀_pos, hK₀_comp, hK₀_conv, _, hS_conv, hS_sub⟩ :=
    exists_tubularNbhd_subset hΓ_comp hΓ₀_open hne hclosed hconv hstat_Γ₀ hstat_int
  have hK₀_S : {γ | paramSetDist γ ΓStar ≤ δ₀} ⊆
      {γ | paramSetDist γ ΓStar < 2 * δ₀} := fun γ hγ ↦ by
    change paramSetDist γ ΓStar < 2 * δ₀; linarith [show paramSetDist γ ΓStar ≤ δ₀ from hγ]
  have hK₀_Γ₀ := hK₀_S.trans (hS_sub.trans Set.inter_subset_left)
  have hK₀_Γ := hK₀_S.trans (hS_sub.trans (Set.inter_subset_right.trans interior_subset))
  have hS_Γ₀ := hS_sub.trans Set.inter_subset_left
  have hstat_S : ΓStar ⊆ {γ | paramSetDist γ ΓStar < 2 * δ₀} := fun γ hγ ↦ by
    change paramSetDist γ ΓStar < 2 * δ₀; rw [paramSetDist_eq_zero_of_mem hγ]; positivity
  have hstat_K₀ : ΓStar ⊆ {γ | paramSetDist γ ΓStar ≤ δ₀} := fun γ hγ ↦ by
    change paramSetDist γ ΓStar ≤ δ₀; rw [paramSetDist_eq_zero_of_mem hγ]; exact hδ₀_pos.le
  have hψ_cont_K₀ : ∀ z, ContinuousOn (fun γ ↦ sampleScoreDiff M γ z)
      {γ | paramSetDist γ ΓStar ≤ δ₀} := fun z γ hγ ↦
    (hψ'_diff γ (hK₀_Γ₀ hγ) z).continuousAt.continuousWithinAt
  have hψ_lip_K₀ : ∀ γ₁ ∈ {γ | paramSetDist γ ΓStar ≤ δ₀},
      ∀ γ₂ ∈ {γ | paramSetDist γ ΓStar ≤ δ₀}, ∀ z,
      ‖sampleScoreDiff M γ₁ z - sampleScoreDiff M γ₂ z‖ ≤ D' z * dist γ₁ γ₂ :=
    fun γ₁ h₁ γ₂ h₂ z ↦ lipschitz_of_hasFDerivAt_on_convex hK₀_conv hK₀_Γ₀
      (fun γ hγ ↦ hψ'_diff γ hγ z) (fun γ hγ ↦ hψ'_bd γ hγ z) γ₁ h₁ γ₂ h₂
  have hH_cont := continuousOn_popHessian_of_assSmoothJ M hSmooth
  have ⟨γStar₀, hγStar₀⟩ := hne
  obtain ⟨c, hc_pos, hc_lower⟩ := exists_pos_mul_norm_le_toEuclideanLin (det_ne_zero_of_neg_posDef
    (by simpa only [hconstH γStar₀ hγStar₀] using hH_neg_pd γStar₀ hγStar₀))
  have hpop_eq : ∀ γ ∈ {γ | paramSetDist γ ΓStar ≤ δ₀},
      popGrad M μ γ = ∫ ω', sampleScoreDiff M γ (Z 0 ω') ∂P := fun γ hγ ↦ by
    rw [popGrad_def, ← hmap, integral_map hZ0 (hψ_meas γ (hK₀_Γ hγ)).aestronglyMeasurable]
  have hD_map : Integrable D (P.map (Z 0)) := hmap ▸ hD_int
  have hD_ω : Integrable (fun ω' ↦ D (Z 0 ω')) P :=
    (integrable_map_measure hD_map.aestronglyMeasurable hZ0).mp hD_map
  let QT_clm : E →L[ℝ] EuclideanSpace ℝ (Fin r₀) := Qᵀ.toEuclideanLin.toContinuousLinearMap
  let M_QT : ℝ := ‖QT_clm‖ + 1; have hM_QT_pos : 0 < M_QT := by positivity
  let ε_H : ℝ := c / (2 * M_QT)
  have hHbar_tend := tendsto_probReal_avgHessianTubular hne hclosed hconv hδ₀_pos hK₀_comp
    hK₀_Γ₀ ψ' hψ'_diff hψ'_cont hψ'_meas (hD'_lp.integrable one_le_two)
    hψ'_bd hH_cont hindep hident hmap hcons ε_H (by positivity)
  let U_ψ : ℕ → Ω → ℝ := fun n ω ↦ sSup ((fun γ ↦
    ‖(n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, sampleScoreDiff M γ (Z i ω)) -
      ∫ ω', sampleScoreDiff M γ (Z 0 ω') ∂P‖) '' {γ | paramSetDist γ ΓStar ≤ δ₀})
  intro η hη; have hη4 : 0 < η / 4 := by positivity
  obtain ⟨C_ψ, hC_ψ_pos, hev_ψ⟩ := empiricalProcess_sup_tight hK₀_comp hindep hident
    hψ_cont_K₀ (fun γ hγ ↦ hψ_meas γ (hK₀_Γ hγ)) (hmap ▸ hD'_lp) hψ_lip_K₀
    (hstat_K₀ hγStar₀) (hmap ▸ hψ_lp γStar₀ (interior_subset (hstat_int hγStar₀)))
    (η / 4) hη4
  let C : ℝ := 2 * M_QT * max 1 C_ψ / c; refine ⟨C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, (hcons δ₀ hδ₀_pos).eventually (gt_mem_nhds hη4),
    hproj_range.eventually (gt_mem_nhds hη4), hHbar_tend.eventually (gt_mem_nhds hη4),
    hev_ψ] with n hn h1 h2 h3 h4
  let Hbar := avgHessianTubular M μ ΓStar δ₀ ψ' Z γ_hat
  let p_of : Ω → E := fun ω ↦ Optimization.convexProj ΓStar (γ_hat n ω)
  have hsub : {ω | C * ((√(n : ℝ))⁻¹ +
      ‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖) ≤
      paramSetDist (γ_hat n ω) ΓStar} ⊆
      ({ω | δ₀ ≤ paramSetDist (γ_hat n ω) ΓStar} ∪
        {ω | γ_hat n ω - p_of ω ∉ LinearMap.range Q.toEuclideanLin}) ∪
      ({ω | ε_H ≤ ‖Hbar n ω - popHessian M μ (p_of ω)‖} ∪
        {ω | C_ψ ≤ √(n : ℝ) * U_ψ n ω}) := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hnot; obtain ⟨⟨hdist_lt, hrange⟩, hH_lt, hψ_lt⟩ := hnot
    have hmem_S : γ_hat n ω ∈ {γ | paramSetDist γ ΓStar < 2 * δ₀} := by
      change paramSetDist (γ_hat n ω) ΓStar < 2 * δ₀; linarith [hδ₀_pos]
    have hp₀_mem : p_of ω ∈ ΓStar := Optimization.convexProj_mem hne hclosed hconv (γ_hat n ω)
    have htaylor := empAvg_taylor_on_tubular M μ hne hclosed hconv hS_conv hS_Γ₀
      hstat_S ψ' hψ'_diff hψ'_cont (Z := Z) hdist_lt hmem_S
    let Ψ_hat := empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)
    let Ψ_p := empiricalEstimatingEq M (p_of ω) (fun i : Fin n ↦ Z i.1 ω)
    have hsplit : QT_clm (popHessian M μ (p_of ω) (γ_hat n ω - p_of ω)) = QT_clm (Ψ_hat - Ψ_p) -
        QT_clm ((Hbar n ω - popHessian M μ (p_of ω)) (γ_hat n ω - p_of ω)) := by
      dsimp only [Hbar, p_of, Ψ_hat, Ψ_p, ΓStar]; rw [htaylor]; simp
    have hHstar_norm : c * paramSetDist (γ_hat n ω) ΓStar ≤
        ‖QT_clm (popHessian M μ (p_of ω) (γ_hat n ω - p_of ω))‖ := by
      rw [unique_identifiable_component_part2 ΓStar hne hclosed hconv Q hQ_orth (γ_hat n ω) hrange]
      change c * ‖Qᵀ.toEuclideanLin (γ_hat n ω - p_of ω)‖ ≤
        ‖Qᵀ.toEuclideanLin (popHessian M μ (p_of ω) (γ_hat n ω - p_of ω))‖
      rw [toEuclideanLin_transpose_mul_hessMat M μ Q HStar (hsymm (p_of ω) hp₀_mem)
        (halign (p_of ω) hp₀_mem) (hconstH (p_of ω) hp₀_mem)]; exact hc_lower _
    have hbdd_ψ := bddAbove_empDiff_range hD_ω (fun γ hγ z ↦ hψ_bd γ (hK₀_Γ hγ) z) n ω
    have hΨ_p_eq : Ψ_p = (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, sampleScoreDiff M (p_of ω) (Z i ω) -
        ∫ ω', sampleScoreDiff M (p_of ω) (Z 0 ω') ∂P := by
      rw [← hpop_eq (p_of ω) (hstat_K₀ hp₀_mem), (mem_stationarySet_iff.mp hp₀_mem).2, sub_zero]
      simp only [Ψ_p, empiricalEstimatingEq_def,
        Fin.sum_univ_eq_sum_range (fun i ↦ sampleScoreDiff M (p_of ω) (Z i ω)) n]
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hΨ_p_le : ‖Ψ_p‖ < C_ψ * (√(n : ℝ))⁻¹ := by
      rw [lt_mul_inv_iff₀' hsqrt_pos]
      have hsup : ‖Ψ_p‖ ≤ U_ψ n ω := by
        rw [hΨ_p_eq]; exact le_csSup hbdd_ψ ⟨p_of ω, hstat_K₀ hp₀_mem, rfl⟩
      exact (mul_le_mul_of_nonneg_left hsup hsqrt_pos.le).trans_lt hψ_lt
    have hub1 : ‖QT_clm (Ψ_hat - Ψ_p)‖ ≤ M_QT * (‖Ψ_hat‖ + ‖Ψ_p‖) :=
      (QT_clm.le_opNorm _).trans (mul_le_mul (by dsimp [M_QT]; linarith) (norm_sub_le _ _)
        (norm_nonneg _) hM_QT_pos.le)
    have hub2 : ‖QT_clm ((Hbar n ω - popHessian M μ (p_of ω)) (γ_hat n ω - p_of ω))‖ ≤
        (c / 2) * paramSetDist (γ_hat n ω) ΓStar := by
      have hle := (QT_clm.le_opNorm _).trans (mul_le_mul (by dsimp [M_QT]; linarith)
        ((Hbar n ω - popHessian M μ (p_of ω)).le_opNorm (γ_hat n ω - p_of ω))
        (norm_nonneg _) hM_QT_pos.le)
      rw [show ‖γ_hat n ω - p_of ω‖ = paramSetDist (γ_hat n ω) ΓStar by
        rw [← dist_eq_norm, dist_convexProj_eq_paramSetDist ΓStar hne hclosed hconv]] at hle
      have hε : M_QT * (‖Hbar n ω - popHessian M μ (p_of ω)‖ * paramSetDist (γ_hat n ω) ΓStar) ≤
          M_QT * (ε_H * paramSetDist (γ_hat n ω) ΓStar) := by
        gcongr; exact paramSetDist_nonneg _ _
      exact hle.trans (hε.trans_eq (by dsimp only [ε_H]; field_simp [hM_QT_pos.ne']))
    have hupper := (hHstar_norm.trans_eq (congrArg norm hsplit)).trans
      ((norm_sub_le _ _).trans (add_le_add hub1 hub2))
    have h1 : ‖Ψ_hat‖ + ‖Ψ_p‖ < max 1 C_ψ * ((√(n : ℝ))⁻¹ + ‖Ψ_hat‖) := by
      nlinarith [norm_nonneg Ψ_hat, inv_pos.mpr hsqrt_pos, le_max_left 1 C_ψ, le_max_right 1 C_ψ]
    have hcontr : paramSetDist (γ_hat n ω) ΓStar < C * ((√(n : ℝ))⁻¹ + ‖Ψ_hat‖) := by
      dsimp only [C]; rw [div_mul_eq_mul_div, lt_div_iff₀ hc_pos]
      linarith [mul_lt_mul_of_pos_left h1 hM_QT_pos]
    exact not_le_of_gt hcontr hω
  exact (measureReal_sub_union4_le hsub).trans_lt (by linarith)

/-- Measurable-residual corollary of `overparametrized_convergence_rate` obtaining consistency
`d(γ̂_n, Γ*) →p 0` automatically from `overparametrized_consistency`. -/
theorem overparametrized_convergence_rate_of_tendsto_norm
    {Θ B Ω : Type*} {p r₀ d L K r : ℕ} [MeasurableSpace Ω]
    (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Γ Γ₀ : Set (EuclideanSpace ℝ (Fin p)))
    (Q : Matrix (Fin p) (Fin r₀) ℝ) (HStar : Matrix (Fin r₀) (Fin r₀) ℝ)
    (hComp : AssCompact M μ Γ) (hSmooth : AssSmoothJ M μ Γ Γ₀) (hHess : AssHessian M μ Γ Q)
    (hne : (stationarySet M μ Γ).Nonempty)
    (hsymm : ∀ γStar ∈ stationarySet M μ Γ, (hessMat M μ γStar).IsSymm)
    (halign : ∀ γStar ∈ stationarySet M μ Γ, (1 - Q * Qᵀ) * hessMat M μ γStar = 0)
    (hconstH : ∀ γStar ∈ stationarySet M μ Γ, Qᵀ * hessMat M μ γStar * Q = HStar)
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → PerturbTrainingObs d L K r}
    (hindep : iIndepFun Z P) (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hmap : P.map (Z 0) = μ) (γ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (hmem : ∀ n ω, γ_hat n ω ∈ Γ)
    (hzero : ∀ c > 0, Tendsto (fun n : ℕ ↦ P.real {ω | c ≤
      ‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖}) atTop (𝓝 0))
    (hproj_range : Tendsto (fun n : ℕ ↦ P.real {ω |
      γ_hat n ω - Optimization.convexProj (stationarySet M μ Γ) (γ_hat n ω) ∉
        LinearMap.range Q.toEuclideanLin})
      atTop (𝓝 0)) :
    ∀ η > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop, P.real {ω |
      C * ((√(n : ℝ))⁻¹ +
        ‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖) ≤
        paramSetDist (γ_hat n ω) (stationarySet M μ Γ)} < η :=
  overparametrized_convergence_rate M μ Γ Γ₀ Q HStar hComp hSmooth hHess hne hsymm halign hconstH
    hindep hident hmap γ_hat
    (fun ε hε ↦ (overparametrized_consistency M μ Γ Γ₀ hComp hSmooth hne
      (fun _ _ hij ↦ hindep.indepFun hij) hident hmap γ_hat hmem hzero ε hε).1)
    hproj_range

end ConvergenceRate

end Papers.arxiv_2605_13284
