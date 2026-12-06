module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Jalil Ahmad, Animikh Biswas,
   Kathleen Hoffman, "A Data-Assimilation-Augmented Optimization Framework for Parameter
   Estimation in Dynamical Systems", arXiv:2606.29291, https://arxiv.org/abs/2606.29291. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.NumericalAnalysis.Approximation.LeastSquares
public import Papers.arxiv_2606_29291.NudgedSmoothness

import PaperLib.Analysis.ODE.AnalyticSystem
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.ContinuousMap.Basic

/-!
# Normalized Mismatch Map, Sensitivity Gram Matrix, and Coercivity Bounds

Observation mismatch map on `[τ, τ + T]`, `3 × 3` parameter sensitivity Gram matrix, quadratic-form
identities, positive-definite chaotic-regime instantiation, and sharp `1 / √T`-normalized Fréchet
derivative lower bounds for the `x`-nudged Lorenz-63 system in `arXiv:2606.29291v1` (Muhammad Jalil
Ahmad, Animikh Biswas, and Kathleen Hoffman) under standard Lean axioms.

## Main declarations

- `l2WindowNorm`, `extendWindow`, `obsMismatchPath`,
  `l2WindowNorm_obsMismatchPath_sq_eq_delayedCost`, `contDiffOn_obsMismatchPath`: normalized
  `L²(τ, τ + T)` norm (`dt / T`), window path extension, and `C¹` Fréchet differentiability of
  the observation mismatch map `ℱ(θ̃)(t) = x_obs(t) - x̃(t; θ̃)`.
- `nudgedSensitivityGramMatrix`, `nudgedSensitivityGramMatrix_isHermitian`,
  `nudgedSensitivityGramMatrix_posSemidef`, `integral_sq_fderiv_obsMismatchPath_eq_dotProduct`,
  `sq_l2WindowNorm_fderiv_obsMismatchPath_eq`: sensitivity Gram matrix `G_{τ, T}` and quadratic-form
  identities for `Dℱ(θ*) h`.
- `norm_fderiv_obsMismatch_ge_of_posDef`, `unnormalized_norm_fderiv_obsMismatch_ge_of_posDef`,
  `posDef_nudgedSensitivityGramMatrix_of_init_nonDegenerate`,
  `exists_counterexample_unnormalized_gram_lower_bound`: coercivity lower bounds, real-analytic
  non-degeneracy proof of `G_{τ, T}.PosDef`, and chaotic witness at `T = 4`.

## Source correspondence

- `arXiv:2606.29291v1`, Section 4.3 and Appendix A.1 Proposition 6
  (`\label{prop:partial_derivative_equations}` (ii)).

## Formalization Notes

In `arXiv:2606.29291v1`, Section 4.3 (`main.tex` L1358–1361) defines the `L²(τ, τ + T)` norm via
the normalized measure `dt / T`, `‖f‖²_{L²(τ, τ + T)} = (1 / T) ∫_τ^{τ + T} |f(t)|² dt` (so
`C(θ) = ‖ℱ(θ)‖²_{L²(τ, τ + T)}`), whereas Proposition 6(ii)
(`\label{prop:partial_derivative_equations}`, L1719–1748) and its proof (L3352–3418) define the
Gram entries via the unnormalized integral `⟨f, g⟩_{τ, T} = ∫_τ^{τ + T} f(t) g(t) dt` and write
`‖Dℱ(θ*) h‖²_{L²(τ, τ + T)} = hᵀ G_{τ, T} h`, omitting the factor `1 / T` before taking square
roots (`√(λ_min(G_{τ, T}) / T) ‖h‖` vs `√(λ_min(G_{τ, T})) ‖h‖`, which agree when `T = 1` or under
the unnormalized `L²` norm). Both the sharp `1 / √T`-normalized bound
`norm_fderiv_obsMismatch_ge_of_posDef` (alongside
`unnormalized_norm_fderiv_obsMismatch_ge_of_posDef`) and the chaotic witness
`exists_counterexample_unnormalized_gram_lower_bound` at `θ* = (10, 30, 8/3)`, `x₀ = (1, 2, 1)`,
`τ = 1`, `T = 4` are proved below.
-/

public section
namespace Papers.arxiv_2606_29291

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Matrix NNReal RealInnerProductSpace
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Normalized `L²(τ, τ + T)` Mismatch Map and `C¹` Differentiability -/

private lemma vec3_eq_sum_single' (a b c : ℝ) : vec3 a b c = a • EuclideanSpace.single 0 1 +
    b • EuclideanSpace.single 1 1 + c • EuclideanSpace.single 2 1 := by
  refine ext_coords ?_ ?_ ?_ <;> simp

private lemma coord_abs_le_norm (u : ℝ³) (i : Fin 3) : |u i| ≤ ‖u‖ := by
  have hi := PiLp.norm_apply_le u i; rwa [Real.norm_eq_abs] at hi

/-- Normalized `L²(τ, τ + T)` norm with respect to `dt / T`. -/
noncomputable def l2WindowNorm (τ T : ℝ) (f : ℝ → ℝ) : ℝ :=
  Real.sqrt ((1 / T) * ∫ t in τ..(τ + T), (f t) ^ 2)

lemma l2WindowNorm_def (τ T : ℝ) (f : ℝ → ℝ) :
    l2WindowNorm τ T f = Real.sqrt ((1 / T) * ∫ t in τ..(τ + T), (f t) ^ 2) := by rfl

lemma l2WindowNorm_nonneg (τ T : ℝ) (f : ℝ → ℝ) : 0 ≤ l2WindowNorm τ T f := by
  exact Real.sqrt_nonneg _

lemma sq_l2WindowNorm {τ T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) :
    l2WindowNorm τ T f ^ 2 = (1 / T) * ∫ t in τ..(τ + T), (f t) ^ 2 := by
  exact Real.sq_sqrt (mul_nonneg (one_div_nonneg.mpr hT)
    (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _))

/-- Total `ℝ → ℝ` extension of a path in `C(Set.Icc τ (τ + T), ℝ)` via `projIcc`. -/
noncomputable def extendWindow (τ T : ℝ) (hT : 0 ≤ T) (g : C(Icc τ (τ + T), ℝ)) (t : ℝ) : ℝ :=
  g (projIcc τ (τ + T) (by linarith) t)

lemma extendWindow_def (τ T : ℝ) (hT : 0 ≤ T) (g : C(Icc τ (τ + T), ℝ)) (t : ℝ) :
    extendWindow τ T hT g t = g (projIcc τ (τ + T) (by linarith) t) := by rfl

@[simp, grind =] lemma extendWindow_of_mem {τ T : ℝ} (hT : 0 ≤ T) (g : C(Icc τ (τ + T), ℝ))
    {t : ℝ} (ht : t ∈ Icc τ (τ + T)) : extendWindow τ T hT g t = g ⟨t, ht⟩ := by
  simp [extendWindow_def, projIcc_of_mem (by linarith) ht]

theorem continuous_extendWindow {τ T : ℝ} (hT : 0 ≤ T) (g : C(Icc τ (τ + T), ℝ)) :
    Continuous (extendWindow τ T hT g) := by
  exact g.continuous.comp (continuous_projIcc (h := by linarith))

/-- Normalized `L²(τ, τ + T)` norm of a continuous path bounded by its uniform norm `‖g‖`. -/
theorem l2WindowNorm_extendWindow_le_norm {τ T : ℝ} (hT : 0 ≤ T) (g : C(Icc τ (τ + T), ℝ)) :
    l2WindowNorm τ T (extendWindow τ T hT g) ≤ ‖g‖ := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp [l2WindowNorm_def, norm_nonneg]
  · rw [l2WindowNorm_def, Real.sqrt_le_iff]; refine ⟨norm_nonneg g, ?_⟩
    have hle : ∫ t in τ..(τ + T), (extendWindow τ T hT g t) ^ 2 ≤ ∫ _ in τ..(τ + T), ‖g‖ ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith)
        (((continuous_extendWindow hT g).pow 2).intervalIntegrable _ _)
        continuousOn_const.intervalIntegrable fun t _ ↦ by
          have hn : |extendWindow τ T hT g t| ≤ ‖g‖ := by
            rw [extendWindow_def]; simpa [Real.norm_eq_abs] using g.norm_coe_le_norm _
          simpa [sq_abs] using sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg g)])
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hle
    calc (1 / T) * ∫ t in τ..(τ + T), (extendWindow τ T hT g t) ^ 2
        ≤ (1 / T) * (T * ‖g‖ ^ 2) := mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hT)
      _ = ‖g‖ ^ 2 := by field_simp [hT_pos.ne']

/-- Observation mismatch path `ℱ(θ̃)(t) = x_obs(t) - x̃(t; θ̃)` in `C(Set.Icc τ (τ + T), ℝ)`. -/
noncomputable def obsMismatchPath (xObs : ℝ → ℝ) (τ T μ : ℝ) (hτ : 0 ≤ τ) (_hT : 0 ≤ T)
    (hxObs : ContinuousOn xObs (Icc τ (τ + T))) (xTilde₀ θTilde : ℝ³) :
    C(Icc τ (τ + T), ℝ) :=
  ⟨fun t ↦ xObs t.1 - (nudgedLorenzPath xObs τ T μ xTilde₀ θTilde
      ⟨t.1, hτ.trans t.2.1, t.2.2⟩) 0,
    ContinuousOn.domRestrict hxObs |>.sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
        ((nudgedLorenzPath xObs τ T μ xTilde₀ θTilde).continuous.comp
          (continuous_subtype_val.subtype_mk fun t ↦ ⟨hτ.trans t.2.1, t.2.2⟩)))⟩

@[simp, grind =] lemma obsMismatchPath_apply (xObs : ℝ → ℝ) (τ T μ : ℝ) (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (hxObs : ContinuousOn xObs (Icc τ (τ + T))) (xTilde₀ θTilde : ℝ³) (t : Icc τ (τ + T)) :
    obsMismatchPath xObs τ T μ hτ hT hxObs xTilde₀ θTilde t =
      xObs t.1 - (nudgedLorenzPath xObs τ T μ xTilde₀ θTilde
        ⟨t.1, hτ.trans t.2.1, t.2.2⟩) 0 := by rfl

lemma l2WindowNorm_obsMismatchPath_sq_eq_delayedCost {xObs : ℝ → ℝ} {τ T μ : ℝ}
    (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hxObs : ContinuousOn xObs (Icc τ (τ + T)))
    (xTilde₀ θTilde : ℝ³) :
    l2WindowNorm τ T (extendWindow τ T hT
        (obsMismatchPath xObs τ T μ hτ hT hxObs xTilde₀ θTilde)) ^ 2 =
      lorenzDelayedCost xObs (fun t ↦ nudgedLorenzFunc xObs τ T μ xTilde₀ θTilde t 0) τ T := by
  rw [sq_l2WindowNorm hT, lorenzDelayedCost_def]; congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le (by linarith)] at ht
  rw [extendWindow_of_mem hT _ ht, obsMismatchPath_apply,
    nudgedLorenzFunc_of_mem xObs μ xTilde₀ θTilde ⟨hτ.trans ht.1, ht.2⟩]
  ring

/-- `C¹` smoothness of `obsMismatchPath` on `nudgedAdmissibleOpen K μ` and exact formula for its
Fréchet derivative `Dℱ(η) h`. -/
theorem contDiffOn_obsMismatchPath {xObs : ℝ → ℝ} {τ T K μ : ℝ} (hτ : 0 ≤ τ) (hT : 0 < T)
    (hxObs : ContinuousOn xObs (Icc 0 (τ + T)))
    (hObs_bd : ∀ t ∈ Icc 0 (τ + T), |xObs t| ≤ K) (xTilde₀ : ℝ³) :
    let hxObs_win : ContinuousOn xObs (Icc τ (τ + T)) := hxObs.mono (Icc_subset_Icc_left hτ)
    ContDiffOn ℝ 1 (obsMismatchPath xObs τ T μ hτ hT.le hxObs_win xTilde₀)
      (nudgedAdmissibleOpen K μ) ∧
    ∀ η ∈ nudgedAdmissibleOpen K μ, ∀ h : ℝ³, ∀ t : Icc τ (τ + T),
      (fderiv ℝ (obsMismatchPath xObs τ T μ hτ hT.le hxObs_win xTilde₀) η h) t =
        -((fderiv ℝ (nudgedLorenzPath xObs τ T μ xTilde₀) η h)
          ⟨t.1, hτ.trans t.2.1, t.2.2⟩) 0 := by
  intro hxObs_win
  let inc : C(Icc τ (τ + T), Icc 0 (τ + T)) :=
    ⟨fun t ↦ ⟨t.1, hτ.trans t.2.1, t.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  let rProj : C(Icc 0 (τ + T), ℝ³) →L[ℝ] C(Icc τ (τ + T), ℝ) :=
    (ContinuousMap.compCLM ℝ ℝ inc).comp (ContinuousMap.applyContinuousLinearMap
      (ContinuousMap.const (Icc 0 (τ + T)) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))))
  let hobs : C(Icc τ (τ + T), ℝ) := ⟨fun t ↦ xObs t.1, hxObs_win.domRestrict⟩
  have heq : obsMismatchPath xObs τ T μ hτ hT.le hxObs_win xTilde₀ =
      fun θ ↦ hobs - rProj (nudgedLorenzPath xObs τ T μ xTilde₀ θ) := by
    ext θ t; simp [obsMismatchPath_apply, rProj, inc]; rfl
  have hc1 := contDiffOn_nudgedLorenzPath_admissibleOpen (μ := μ) (add_nonneg hτ hT.le)
    hxObs hObs_bd xTilde₀
  refine ⟨by rw [heq]; exact contDiffOn_const.sub (rProj.contDiff.comp_contDiffOn hc1),
    fun η hη h t ↦ ?_⟩
  have hd := (hc1.contDiffAt ((isOpen_nudgedAdmissibleOpen K μ).mem_nhds hη)).differentiableAt
    one_ne_zero
  have hf : HasFDerivAt (obsMismatchPath xObs τ T μ hτ hT.le hxObs_win xTilde₀)
      (-(rProj.comp (fderiv ℝ (nudgedLorenzPath xObs τ T μ xTilde₀) η))) η := by
    rw [heq]; exact ((hasFDerivAt_const hobs η).sub (rProj.hasFDerivAt.comp η
      hd.hasFDerivAt)).congr_fderiv (by simp)
  simpa [rProj, inc] using congrArg (fun L : ℝ³ →L[ℝ] C(Icc τ (τ + T), ℝ) ↦ (L h) t) hf.fderiv

/-! ### 2. Sensitivity Gram Matrix, Coercivity Bounds, and Chaotic Witness
(`\label{prop:partial_derivative_equations}` (ii)) -/

/-- The `3 × 3` sensitivity Gram matrix `G_{τ, T}` built from `p_j(t) = P_j(t) 0`. -/
noncomputable def nudgedSensitivityGramMatrix (xObs : ℝ → ℝ) (τ T μ : ℝ)
    (xTilde₀ θStar : ℝ³) : Matrix (Fin 3) (Fin 3) ℝ :=
  MeasureTheory.gramMatrix τ (τ + T)
    (fun j t ↦ nudgedSensitivityFunc xObs τ T μ xTilde₀ θStar j t 0)

lemma nudgedSensitivityGramMatrix_def (xObs : ℝ → ℝ) (τ T μ : ℝ) (xTilde₀ θStar : ℝ³) :
    nudgedSensitivityGramMatrix xObs τ T μ xTilde₀ θStar =
      MeasureTheory.gramMatrix τ (τ + T)
        (fun j t ↦ nudgedSensitivityFunc xObs τ T μ xTilde₀ θStar j t 0) := by rfl

lemma nudgedSensitivityGramMatrix_isHermitian (xObs : ℝ → ℝ) (τ T μ : ℝ)
    (xTilde₀ θStar : ℝ³) :
    (nudgedSensitivityGramMatrix xObs τ T μ xTilde₀ θStar).IsHermitian := by
  exact MeasureTheory.gramMatrix_isHermitian τ (τ + T) _

lemma nudgedSensitivityGramMatrix_posSemidef (xObs : ℝ → ℝ) {τ T : ℝ} (hT : 0 ≤ T) (μ : ℝ)
    (xTilde₀ θStar : ℝ³) :
    (nudgedSensitivityGramMatrix xObs τ T μ xTilde₀ θStar).PosSemidef := by
  exact MeasureTheory.gramMatrix_posSemidef (by linarith) fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
      (continuous_nudgedSensitivityFunc xObs τ T μ xTilde₀ θStar j)).continuousOn

/-- Unnormalized `L²(τ, τ + T)` quadratic-form identity `∫_τ^{τ+T} (Dℱ(θ*) h)² = hᵀ G_{τ,T} h`. -/
theorem integral_sq_fderiv_obsMismatchPath_eq_dotProduct {xObs : ℝ → ℝ} {τ T K μ : ℝ}
    (hτ : 0 ≤ τ) (hT : 0 < T) (hxObs : ContinuousOn xObs (Icc 0 (τ + T)))
    (hObs_bd : ∀ t ∈ Icc 0 (τ + T), |xObs t| ≤ K) (xTilde₀ : ℝ³) {θStar : ℝ³}
    (hθ : θStar ∈ nudgedAdmissibleOpen K μ) (h : ℝ³) :
    let hxObs_win : ContinuousOn xObs (Icc τ (τ + T)) := hxObs.mono (Icc_subset_Icc_left hτ)
    let dF := fderiv ℝ (obsMismatchPath xObs τ T μ hτ hT.le hxObs_win xTilde₀) θStar h
    ∫ t in τ..(τ + T), (extendWindow τ T hT.le dF t) ^ 2 =
      dotProduct h.ofLp (nudgedSensitivityGramMatrix xObs τ T μ xTilde₀ θStar *ᵥ h.ofLp) := by
  intro hxObs_win dF
  let φ : Fin 3 → ℝ → ℝ := fun j t ↦ nudgedSensitivityFunc xObs τ T μ xTilde₀ θStar j t 0
  have hφ : ∀ j : Fin 3, ContinuousOn (φ j) (Icc τ (τ + T)) := fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
      (continuous_nudgedSensitivityFunc xObs τ T μ xTilde₀ θStar j)).continuousOn
  rw [nudgedSensitivityGramMatrix_def,
    MeasureTheory.dotProduct_gramMatrix_mulVec_self (by linarith) hφ h.ofLp]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le (by linarith)] at ht
  have ht_Icc : t ∈ Icc 0 (τ + T) := ⟨hτ.trans ht.1, ht.2⟩
  have hDF := (contDiffOn_obsMismatchPath hτ hT hxObs hObs_bd xTilde₀).2 θStar hθ h ⟨t, ht⟩
  have hh : h = ∑ j : Fin 3, h j • EuclideanSpace.single (𝕜 := ℝ) j (1 : ℝ) := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_three]
  have hlin : (fderiv ℝ (nudgedLorenzPath xObs τ T μ xTilde₀) θStar h) ⟨t, ht_Icc⟩ 0 =
      ∑ j : Fin 3, h j * φ j t := by
    have h1 : (fderiv ℝ (nudgedLorenzPath xObs τ T μ xTilde₀) θStar h) ⟨t, ht_Icc⟩ =
        ∑ j : Fin 3, h j • (fderiv ℝ (nudgedLorenzPath xObs τ T μ xTilde₀) θStar
          (EuclideanSpace.single j 1)) ⟨t, ht_Icc⟩ := by
      conv_lhs => rw [hh]
      simp only [map_sum, map_smul, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply]
    change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))
      ((fderiv ℝ (nudgedLorenzPath xObs τ T μ xTilde₀) θStar h) ⟨t, ht_Icc⟩) = _
    rw [h1, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [φ, nudgedSensitivityFunc_of_mem xObs μ xTilde₀ θStar j ht_Icc,
      nudgedSensitivityPath_def, smul_eq_mul]
  rw [extendWindow_of_mem hT.le _ ht]
  change ((fderiv ℝ (obsMismatchPath xObs τ T μ hτ hT.le hxObs_win xTilde₀) θStar h) ⟨t, ht⟩) ^ 2
    = _
  rw [hDF, hlin, neg_sq]; simp [MeasureTheory.l2Approx_def, φ]

/-- Normalized `L²(τ, τ + T)` quadratic-form identity:
`l2WindowNorm τ T (Dℱ(θ*) h) ^ 2 = (1 / T) * (h ⬝ᵥ G_{τ, T} *ᵥ h)`. -/
theorem sq_l2WindowNorm_fderiv_obsMismatchPath_eq {xObs : ℝ → ℝ} {τ T K μ : ℝ}
    (hτ : 0 ≤ τ) (hT : 0 < T) (hxObs : ContinuousOn xObs (Icc 0 (τ + T)))
    (hObs_bd : ∀ t ∈ Icc 0 (τ + T), |xObs t| ≤ K) (xTilde₀ : ℝ³) {θStar : ℝ³}
    (hθ : θStar ∈ nudgedAdmissibleOpen K μ) (h : ℝ³) :
    let hxObs_win : ContinuousOn xObs (Icc τ (τ + T)) := hxObs.mono (Icc_subset_Icc_left hτ)
    let dF := fderiv ℝ (obsMismatchPath xObs τ T μ hτ hT.le hxObs_win xTilde₀) θStar h
    l2WindowNorm τ T (extendWindow τ T hT.le dF) ^ 2 = (1 / T) * dotProduct h.ofLp
      (nudgedSensitivityGramMatrix xObs τ T μ xTilde₀ θStar *ᵥ h.ofLp) := by
  intro hxObs_win dF
  rw [sq_l2WindowNorm hT.le, integral_sq_fderiv_obsMismatchPath_eq_dotProduct hτ hT hxObs hObs_bd
    xTilde₀ hθ h]

private lemma dotProduct_self_eq_norm_sq (h : ℝ³) : dotProduct h.ofLp h.ofLp = ‖h‖ ^ 2 := by
  rw [norm_sq_eq_sum_coords, dotProduct, Fin.sum_univ_three]; ring

/-- Coercivity lower bound for the Fréchet derivative of the observation mismatch map in the
normalized `L²(τ, τ + T)` norm (`dt / T`):
`√(λ_min(G_{τ, T}) / T) * ‖h‖ ≤ l2WindowNorm τ T (Dℱ(θ*) h)`. -/
theorem norm_fderiv_obsMismatch_ge_of_posDef {xObs : ℝ → ℝ} {τ T K μ : ℝ}
    (hτ : 0 ≤ τ) (hT : 0 < T) (hxObs : ContinuousOn xObs (Icc 0 (τ + T)))
    (hObs_bd : ∀ t ∈ Icc 0 (τ + T), |xObs t| ≤ K) (xTilde₀ : ℝ³) {θStar : ℝ³}
    (hθ : θStar ∈ nudgedAdmissibleOpen K μ)
    (hG : (nudgedSensitivityGramMatrix xObs τ T μ xTilde₀ θStar).PosDef) (h : ℝ³) :
    let hxObs_win : ContinuousOn xObs (Icc τ (τ + T)) := hxObs.mono (Icc_subset_Icc_left hτ)
    let dF := fderiv ℝ (obsMismatchPath xObs τ T μ hτ hT.le hxObs_win xTilde₀) θStar h
    Real.sqrt (hG.isHermitian.minEigenvalue / T) * ‖h‖ ≤
      l2WindowNorm τ T (extendWindow τ T hT.le dF) := by
  intro hxObs_win dF
  have heig := hG.isHermitian.minEigenvalue_mul_dotProduct_le h.ofLp
  rw [dotProduct_self_eq_norm_sq] at heig
  refine le_of_sq_le_sq ?_ (l2WindowNorm_nonneg _ _ _)
  rw [mul_pow, Real.sq_sqrt (div_pos hG.minEigenvalue_pos hT).le,
    sq_l2WindowNorm_fderiv_obsMismatchPath_eq hτ hT hxObs hObs_bd xTilde₀ hθ h]
  calc hG.isHermitian.minEigenvalue / T * ‖h‖ ^ 2
      = (1 / T) * (hG.isHermitian.minEigenvalue * ‖h‖ ^ 2) := by ring
    _ ≤ (1 / T) * dotProduct h.ofLp
          (nudgedSensitivityGramMatrix xObs τ T μ xTilde₀ θStar *ᵥ h.ofLp) :=
        mul_le_mul_of_nonneg_left heig (one_div_nonneg.mpr hT.le)

/-- Coercivity lower bound for the Fréchet derivative of the observation mismatch map with respect
to the unnormalized `∫_τ^{τ + T} |·|² dt` norm:
`√(λ_min(G_{τ, T})) * ‖h‖ ≤ √(∫_τ^{τ + T} |Dℱ(θ*) h|² dt)`. -/
theorem unnormalized_norm_fderiv_obsMismatch_ge_of_posDef {xObs : ℝ → ℝ} {τ T K μ : ℝ}
    (hτ : 0 ≤ τ) (hT : 0 < T) (hxObs : ContinuousOn xObs (Icc 0 (τ + T)))
    (hObs_bd : ∀ t ∈ Icc 0 (τ + T), |xObs t| ≤ K) (xTilde₀ : ℝ³) {θStar : ℝ³}
    (hθ : θStar ∈ nudgedAdmissibleOpen K μ)
    (hG : (nudgedSensitivityGramMatrix xObs τ T μ xTilde₀ θStar).PosDef) (h : ℝ³) :
    let hxObs_win : ContinuousOn xObs (Icc τ (τ + T)) := hxObs.mono (Icc_subset_Icc_left hτ)
    let dF := fderiv ℝ (obsMismatchPath xObs τ T μ hτ hT.le hxObs_win xTilde₀) θStar h
    Real.sqrt hG.isHermitian.minEigenvalue * ‖h‖ ≤
      Real.sqrt (∫ t in τ..(τ + T), (extendWindow τ T hT.le dF t) ^ 2) := by
  intro hxObs_win dF
  have heig := hG.isHermitian.minEigenvalue_mul_dotProduct_le h.ofLp
  rw [dotProduct_self_eq_norm_sq] at heig
  rw [← Real.sqrt_sq (norm_nonneg h), ← Real.sqrt_mul hG.minEigenvalue_pos.le]
  refine Real.sqrt_le_sqrt ?_
  rwa [integral_sq_fderiv_obsMismatchPath_eq_dotProduct hτ hT hxObs hObs_bd xTilde₀ hθ h]

private lemma hasDerivWithinAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {f' : E} {g : ℝ → F} {g' : F}
    {s : Set ℝ} {x : ℝ} (hf : HasDerivWithinAt f f' s x) (hg : HasDerivWithinAt g g' s x) :
    HasDerivWithinAt (fun t ↦ (f t, g t)) (f', g') s x := by
  simpa using (hf.hasFDerivWithinAt.prodMk hg.hasFDerivWithinAt).hasDerivWithinAt

private lemma analyticAt_vec3_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E} {f₀ f₁ f₂ : E → ℝ} (h0 : AnalyticAt ℝ f₀ q) (h1 : AnalyticAt ℝ f₁ q)
    (h2 : AnalyticAt ℝ f₂ q) : AnalyticAt ℝ (fun z ↦ vec3 (f₀ z) (f₁ z) (f₂ z)) q := by
  simp_rw [vec3_eq_sum_single']
  exact ((h0.smul analyticAt_const).add (h1.smul analyticAt_const)).add (h2.smul analyticAt_const)

private lemma analyticAt_proj_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℝ³} {x : F} (hg : AnalyticAt ℝ g x) (i : Fin 3) :
    AnalyticAt ℝ (fun z ↦ g z i) x :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt (g x)).comp hg

/-- Positive definiteness of `G_{τ, T}` for any non-degenerate Lorenz trajectory `X` with
`X 0 = x̃₀`, `x̃₀ 0 ≠ 0`, `x̃₀ 1 ≠ x̃₀ 0`, `x̃₀ 2 ≠ 0`, `0 < σ*`, `0 < β*`, and admissible `μ`. -/
theorem posDef_nudgedSensitivityGramMatrix_of_init_nonDegenerate {θStar : ℝ³}
    (hσ : 0 < θStar 0) (hβ : 0 < θStar 2) {τ T K μ : ℝ} (hτ : 0 ≤ τ) (hT : 0 < T)
    {X : ℝ → ℝ³} (hX : IsLorenzTrajectory θStar (Icc 0 (τ + T)) X)
    (hObs_bd : ∀ t ∈ Icc 0 (τ + T), |X t 0| ≤ K) (hμ : lorenzMuThreshold K θStar < μ)
    (hx0 : X 0 0 ≠ 0) (hyx : X 0 1 ≠ X 0 0) (hz0 : X 0 2 ≠ 0) :
    (nudgedSensitivityGramMatrix (fun t ↦ X t 0) τ T μ (X 0) θStar).PosDef := by
  let hab : 0 ≤ τ + T := add_nonneg hτ hT.le
  let hxObs_cont : ContinuousOn (fun t ↦ X t 0) (Icc 0 (τ + T)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
      fun t ht ↦ (hX t ht).continuousWithinAt
  have huniq := (existsUnique_nudgedLorenz_Icc hτ hT hxObs_cont hObs_bd (U := {θStar})
    (by rintro θ rfl; exact ⟨hσ, hβ⟩) (by rintro θ rfl; exact hμ) (X 0) rfl).2 X rfl
    fun t ht ↦ by simpa only [nudgedLorenzField_eq_lorenzField_add, sub_self, mul_zero,
      vec3_zero, add_zero] using hX t ht
  let P : Fin 3 → ℝ → ℝ³ := fun j ↦ nudgedSensitivityFunc (fun t ↦ X t 0) τ T μ (X 0) θStar j
  have hP0 (j : Fin 3) : P j 0 = 0 := nudgedSensitivityFunc_zero _ τ T μ (X 0) θStar j
  have hP_deriv (j : Fin 3) (t : ℝ) (ht : t ∈ Icc 0 (τ + T)) :
      HasDerivWithinAt (P j)
        (nudgedSensitivityRHS θStar μ (fun _ ↦ X t) j 0 (P j t)) (Icc 0 (τ + T)) t := by
    have hraw := (hasDerivWithinAt_nudgedSensitivityFunc hab hxObs_cont hObs_bd (X 0)
      (mem_nudgedAdmissibleOpen_iff.mpr ⟨hσ, hβ, hμ⟩) j).2 t ht
    refine hraw.congr_deriv (ext_coords ?_ ?_ ?_) <;>
      simp [P, nudgedSensitivityRHS_def, nudgedDirectionalRHS_def, (huniq ht).symm]
  let E12 := ℝ³ × (ℝ³ × ℝ³ × ℝ³)
  let V12 : E12 → E12 := fun q ↦
    (lorenzField θStar q.1, nudgedSensitivityRHS θStar μ (fun _ ↦ q.1) 0 0 q.2.1,
      nudgedSensitivityRHS θStar μ (fun _ ↦ q.1) 1 0 q.2.2.1,
      nudgedSensitivityRHS θStar μ (fun _ ↦ q.1) 2 0 q.2.2.2)
  let π0 : E12 →L[ℝ] ℝ³ := ContinuousLinearMap.fst ℝ ℝ³ (ℝ³ × ℝ³ × ℝ³)
  let πsnd : E12 →L[ℝ] (ℝ³ × ℝ³ × ℝ³) := ContinuousLinearMap.snd ℝ ℝ³ (ℝ³ × ℝ³ × ℝ³)
  let π1 : E12 →L[ℝ] ℝ³ := (ContinuousLinearMap.fst ℝ ℝ³ (ℝ³ × ℝ³)).comp πsnd
  let π2 : E12 →L[ℝ] ℝ³ := (ContinuousLinearMap.fst ℝ ℝ³ ℝ³).comp
    ((ContinuousLinearMap.snd ℝ ℝ³ (ℝ³ × ℝ³)).comp πsnd)
  let π3 : E12 →L[ℝ] ℝ³ := (ContinuousLinearMap.snd ℝ ℝ³ ℝ³).comp
    ((ContinuousLinearMap.snd ℝ ℝ³ (ℝ³ × ℝ³)).comp πsnd)
  have hV12_an : ∀ q : E12, AnalyticAt ℝ V12 q := fun q ↦ by
    have hSens (h : ℝ³) (πp : E12 →L[ℝ] ℝ³) :
        AnalyticAt ℝ (fun z : E12 ↦ nudgedDirectionalRHS θStar μ (fun _ ↦ z.1) h 0 (πp z)) q := by
      have px := analyticAt_proj_comp (analyticAt_fst (p := q))
      have pp := analyticAt_proj_comp (πp.analyticAt q)
      simp_rw [nudgedDirectionalRHS_def]
      exact analyticAt_vec3_of
        (((analyticAt_const.mul (pp 0)).add (analyticAt_const.mul (pp 1))).add
          (analyticAt_const.mul ((px 1).sub (px 0))))
        (((((analyticAt_const.sub (px 2)).mul (pp 0)).sub ((px 0).mul (pp 2))).sub
          (pp 1)).add (analyticAt_const.mul (px 0)))
        (((((px 1).mul (pp 0)).add ((px 0).mul (pp 1))).sub
          (analyticAt_const.mul (pp 2))).sub (analyticAt_const.mul (px 2)))
    simp_rw [V12, nudgedSensitivityRHS_def]
    exact ((analyticAt_lorenzField θStar q.1).comp analyticAt_fst).prod
      ((hSens _ π1).prod ((hSens _ π2).prod (hSens _ π3)))
  let Z : ℝ → E12 := fun t ↦ (X t, P 0 t, P 1 t, P 2 t)
  have hZ_cont : ContinuousOn Z (Icc 0 (τ + T)) :=
    (show ContinuousOn X (Icc 0 (τ + T)) from fun t ht ↦ (hX t ht).continuousWithinAt).prodMk
      ((continuous_nudgedSensitivityFunc _ τ T μ (X 0) θStar 0).continuousOn.prodMk
      ((continuous_nudgedSensitivityFunc _ τ T μ (X 0) θStar 1).continuousOn.prodMk
      (continuous_nudgedSensitivityFunc _ τ T μ (X 0) θStar 2).continuousOn))
  obtain ⟨ε, hε_pos, Z_ext, hZ_ext_an, hZ_ext_eq, hZ_ext_deriv⟩ :=
    ODE.exists_analyticOnNhd_Ioo_sub_add_of_hasDerivWithinAt_Icc (by linarith : (0 : ℝ) < τ + T)
      hZ_cont (fun t ht ↦ hasDerivWithinAt_prodMk (hX t ht)
        (hasDerivWithinAt_prodMk (hP_deriv 0 t ht)
          (hasDerivWithinAt_prodMk (hP_deriv 1 t ht) (hP_deriv 2 t ht))))
      fun t _ ↦ hV12_an (Z t)
  have hli := MeasureTheory.posDef_gramMatrix_iff_linearIndependent (by linarith : τ < τ + T)
    (fun j ↦ ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
      (continuous_nudgedSensitivityFunc (fun t ↦ X t 0) τ T μ (X 0) θStar j)).continuousOn)
  rw [nudgedSensitivityGramMatrix_def]
  refine hli.mpr (Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_)
  let Iext := Ioo (0 - ε) (τ + T + ε)
  have h0_ext : (0 : ℝ) ∈ Iext := ⟨by linarith, by linarith⟩
  let xE : ℝ → ℝ³ := fun t ↦ π0 (Z_ext t); let pE0 : ℝ → ℝ³ := fun t ↦ π1 (Z_ext t)
  let pE1 : ℝ → ℝ³ := fun t ↦ π2 (Z_ext t); let pE2 : ℝ → ℝ³ := fun t ↦ π3 (Z_ext t)
  have hπ1 (q : E12) : π1 q = q.2.1 := rfl
  have hπ2 (q : E12) : π2 q = q.2.2.1 := rfl
  have hπ3 (q : E12) : π3 q = q.2.2.2 := rfl
  have hxE0 : xE 0 = X 0 := congrArg π0 (hZ_ext_eq ⟨le_rfl, hab⟩)
  have hpE0_0 : pE0 0 = 0 := (congrArg π1 (hZ_ext_eq ⟨le_rfl, hab⟩)).trans (hP0 0)
  have hpE1_0 : pE1 0 = 0 := (congrArg π2 (hZ_ext_eq ⟨le_rfl, hab⟩)).trans (hP0 1)
  have hpE2_0 : pE2 0 = 0 := (congrArg π3 (hZ_ext_eq ⟨le_rfl, hab⟩)).trans (hP0 2)
  have hcoord (π : E12 →L[ℝ] ℝ³) (i : Fin 3) {t : ℝ} (ht : t ∈ Iext) :
      HasDerivAt (fun s ↦ π (Z_ext s) i) (π (V12 (Z_ext t)) i) t :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp π).hasFDerivAt.comp_hasDerivAt t (hZ_ext_deriv t ht)
  let g : ℝ → ℝ := fun t ↦ c 0 * pE0 t 0 + c 1 * pE1 t 0 + c 2 * pE2 t 0
  have hg_an : AnalyticOnNhd ℝ g Iext := fun t ht ↦ by
    have hZ := hZ_ext_an t ht
    have hp (π : E12 →L[ℝ] ℝ³) := analyticAt_proj_comp ((π.analyticAt (Z_ext t)).comp hZ) 0
    exact ((analyticAt_const.mul (hp π1)).add (analyticAt_const.mul (hp π2))).add
      (analyticAt_const.mul (hp π3))
  have hg_zero : EqOn g 0 Iext := by
    refine hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo
      (z₀ := τ + T / 2) ⟨by linarith, by linarith⟩ ?_
    filter_upwards [Ioo_mem_nhds (by linarith : τ < τ + T / 2)
      (by linarith : τ + T / 2 < τ + T)] with t ht
    have hZ_pt : Z_ext t = Z t := hZ_ext_eq ⟨hτ.trans ht.1.le, ht.2.le⟩
    have hct := congrFun hc ⟨t, ⟨ht.1.le, ht.2.le⟩⟩
    simp only [Pi.zero_apply, Fin.sum_univ_three] at hct
    simpa [g, pE0, pE1, pE2, hπ1, hπ2, hπ3, hZ_pt, Z, P] using hct
  have hZ0 (t : ℝ) : (Z_ext t).1 = xE t := rfl
  have hZ1 (t : ℝ) : (Z_ext t).2.1 = pE0 t := rfl
  have hZ2 (t : ℝ) : (Z_ext t).2.2.1 = pE1 t := rfl
  have hZ3 (t : ℝ) : (Z_ext t).2.2.2 = pE2 t := rfl
  have hder0 {f v : ℝ → ℝ} (hf : ∀ t ∈ Iext, HasDerivAt f (v t) t) (h0 : EqOn f 0 Iext) :
      EqOn v 0 Iext := fun t ht ↦ (hf t ht).unique
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun _ hs ↦ h0 hs))
  have hg1 : EqOn (fun t ↦ c 0 * (xE t 1 - xE t 0 - (θStar 0 + μ) * pE0 t 0 + θStar 0 * pE0 t 1) +
      c 1 * (-(θStar 0 + μ) * pE1 t 0 + θStar 0 * pE1 t 1) +
      c 2 * (-(θStar 0 + μ) * pE2 t 0 + θStar 0 * pE2 t 1)) 0 Iext :=
    hder0 (fun t ht ↦ by
      have d0 := hcoord π1 0 ht; have d1 := hcoord π2 0 ht; have d2 := hcoord π3 0 ht
      simp only [V12, hπ1, hπ2, hπ3, hZ0, hZ1, hZ2, hZ3, nudgedSensitivityRHS_sigma,
        nudgedSensitivityRHS_rho, nudgedSensitivityRHS_beta, vec3_zero_idx] at d0 d1 d2
      exact ((d0.const_mul _).add (d1.const_mul _)).add (d2.const_mul _)) hg_zero
  have hc0 : c 0 = 0 := by
    have h0 := hg1 h0_ext
    simp only [hxE0, hpE0_0, hpE1_0, hpE2_0, PiLp.zero_apply, Pi.zero_apply, mul_zero,
      sub_zero, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hyx)
  have hf1 : EqOn (fun t ↦ c 1 * pE1 t 1 + c 2 * pE2 t 1) 0 Iext := fun t ht ↦ by
    have h0 := hg_zero ht; have h1 := hg1 ht
    simp only [g, hc0, Pi.zero_apply, zero_mul, zero_add] at h0 h1
    have hsig : θStar 0 * (c 1 * pE1 t 1 + c 2 * pE2 t 1) = 0 := by
      calc θStar 0 * (c 1 * pE1 t 1 + c 2 * pE2 t 1) =
            (c 1 * (-(θStar 0 + μ) * pE1 t 0 + θStar 0 * pE1 t 1) +
              c 2 * (-(θStar 0 + μ) * pE2 t 0 + θStar 0 * pE2 t 1)) +
            (θStar 0 + μ) * (c 1 * pE1 t 0 + c 2 * pE2 t 0) := by ring
        _ = 0 := by rw [h1, h0]; ring
    exact (mul_eq_zero.mp hsig).resolve_left hσ.ne'
  have hf1' := hder0 (fun t ht ↦ by
    have d1 := hcoord π2 1 ht; have d2 := hcoord π3 1 ht
    simp only [V12, hπ2, hπ3, hZ0, hZ2, hZ3, nudgedSensitivityRHS_rho, nudgedSensitivityRHS_beta,
      vec3_one_idx] at d1 d2
    exact (d1.const_mul _).add (d2.const_mul _)) hf1
  have hc1 : c 1 = 0 := by
    have h0 := hf1' h0_ext
    simp only [hxE0, hpE1_0, hpE2_0, PiLp.zero_apply, Pi.zero_apply, mul_zero, sub_zero,
      add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right hx0
  have hprod_zero : ∀ t ∈ Iext, xE t 0 * (c 2 * pE2 t 2) = 0 := fun t ht ↦ by
    have h0 := hg_zero ht; have h1 := hf1 ht; have h1' := hf1' ht
    simp only [g, hc0, hc1, Pi.zero_apply, zero_mul, zero_add] at h0 h1 h1'
    calc xE t 0 * (c 2 * pE2 t 2) = (θStar 1 - xE t 2) * (c 2 * pE2 t 0) - (c 2 * pE2 t 1) -
          (c 2 * ((θStar 1 - xE t 2) * pE2 t 0 - xE t 0 * pE2 t 2 - pE2 t 1)) := by ring
      _ = 0 := by rw [h0, h1, h1']; ring
  have hp22_ev : (fun t ↦ c 2 * pE2 t 2) =ᶠ[𝓝 0] 0 := by
    have hx_ne : ∀ᶠ t in 𝓝 (0 : ℝ), xE t 0 ≠ 0 :=
      (hcoord π0 0 h0_ext).continuousAt.eventually_ne (by simpa [xE, hxE0] using hx0)
    filter_upwards [isOpen_Ioo.mem_nhds h0_ext, hx_ne] with t ht hne
    exact (mul_eq_zero.mp (hprod_zero t ht)).resolve_left hne
  have hz_eq := ((hcoord π3 2 h0_ext).const_mul (c 2)).unique
    ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hp22_ev)
  simp only [V12, hπ3, hZ0, hZ3, nudgedSensitivityRHS_beta, vec3_two_idx, hxE0, hpE2_0,
    PiLp.zero_apply, mul_zero, zero_add, neg_zero, zero_sub] at hz_eq
  have hc2 : c 2 = 0 := (mul_eq_zero.mp hz_eq).resolve_right (neg_ne_zero.mpr hz0)
  intro i; fin_cases i <;> assumption

/-- Chaotic-regime witness at `θ* = (10, 30, 8/3)`, `x₀ = (1, 2, 1)`, `τ = 1`, `T = 4` showing
that `G_{1, 4}` is positive definite while, for a nonzero minimum-eigenvalue eigenvector `h` of
`G_{1, 4}`,
`l2WindowNorm 1 4 (Dℱ(θ*) h) = (1/2) √(λ_min(G_{1, 4})) ‖h‖ < √(λ_min(G_{1, 4})) ‖h‖`. -/
theorem exists_counterexample_unnormalized_gram_lower_bound :
    ∃ (μ : ℝ) (U : Set ℝ³) (hG : (nudgedSensitivityGramMatrix
        (fun t ↦ lorenzSemigroup lorenzChaoticParam t (vec3 1 2 1) 0)
        1 4 μ (vec3 1 2 1) lorenzChaoticParam).PosDef)
      (h : ℝ³),
      IsCompact U ∧ lorenzChaoticParam ∈ interior U ∧
      (∀ θ ∈ U, 0 < θ 0 ∧ 0 < θ 2) ∧
      (∀ θ ∈ U, lorenzMuThreshold (lorenzAbsorbingRadius lorenzChaoticParam) θ < μ) ∧
      h ≠ 0 ∧
      let hxObs : ContinuousOn
          (fun t ↦ lorenzSemigroup lorenzChaoticParam t (vec3 1 2 1) 0) (Icc 1 (1 + 4)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
          (fun _ hs ↦ ((hasDerivWithinAt_lorenzSemigroup (by rw [lorenzChaoticParam_def]; norm_num)
            (by rw [lorenzChaoticParam_def]; norm_num) (vec3 1 2 1) (zero_le_one.trans hs.1)).mono
            (fun _ (hr : _ ∈ Icc 1 (1 + 4)) ↦ zero_le_one.trans hr.1)).continuousWithinAt)
      let dF := fderiv ℝ (obsMismatchPath
          (fun t ↦ lorenzSemigroup lorenzChaoticParam t (vec3 1 2 1) 0) 1 4 μ zero_le_one
          (by norm_num) hxObs (vec3 1 2 1)) lorenzChaoticParam h
      l2WindowNorm 1 4 (extendWindow 1 4 (by norm_num) dF) =
        (1 / 2) * Real.sqrt hG.isHermitian.minEigenvalue * ‖h‖ ∧
      l2WindowNorm 1 4 (extendWindow 1 4 (by norm_num) dF) <
        Real.sqrt hG.isHermitian.minEigenvalue * ‖h‖ := by
  have hσ_star : 0 < lorenzChaoticParam 0 := by rw [lorenzChaoticParam_def]; norm_num
  have hβ_star : 0 < lorenzChaoticParam 2 := by rw [lorenzChaoticParam_def]; norm_num
  let x₀ := vec3 1 2 1; let θStar := lorenzChaoticParam; let K := lorenzAbsorbingRadius θStar
  have hx₀_ball : x₀ ∈ lorenzAbsorbingBall θStar := by
    rw [lorenzAbsorbingBall_def, mem_closedBall, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [norm_sq_eq_sum_coords]; simp [x₀, θStar, lorenzChaoticParam_def]; norm_num
  let X : ℝ → ℝ³ := fun t ↦ lorenzSemigroup θStar t x₀
  have hX_traj : IsLorenzTrajectory θStar (Icc 0 (1 + 4)) X := fun t ht ↦
    (hasDerivWithinAt_lorenzSemigroup hσ_star hβ_star x₀ ht.1).mono Icc_subset_Ici_self
  have hX_bd : ∀ t ∈ Icc 0 (1 + 4), |X t 0| ≤ K := fun t ht ↦ (coord_abs_le_norm (X t) 0).trans
    (mem_closedBall_zero_iff.mp (lorenzAbsorbingBall_subset_closedBall θStar
      (isForwardInvariant_lorenzAbsorbingBall hσ_star hβ_star ht.1 hx₀_ball)))
  let U : Set ℝ³ := closedBall θStar (1 / 2)
  have hU_pos : ∀ θ ∈ U, 0 < θ 0 ∧ 0 < θ 2 := fun θ hθ ↦ by
    rw [mem_closedBall, dist_eq_norm] at hθ
    have hc0 : |θ 0 - θStar 0| ≤ 1 / 2 := by
      simpa only [PiLp.sub_apply] using (coord_abs_le_norm (θ - θStar) 0).trans hθ
    have hc2 : |θ 2 - θStar 2| ≤ 1 / 2 := by
      simpa only [PiLp.sub_apply] using (coord_abs_le_norm (θ - θStar) 2).trans hθ
    have h0 := abs_sub_le_iff.mp hc0
    have h2 := abs_sub_le_iff.mp hc2
    have hθ0 : θStar 0 = 10 := by dsimp [θStar]; rw [lorenzChaoticParam_def]; norm_num
    have hθ2 : θStar 2 = 8 / 3 := by dsimp [θStar]; rw [lorenzChaoticParam_def]; norm_num
    exact ⟨by linarith, by linarith⟩
  have hcont_mu : ContinuousOn (lorenzMuThreshold K) U := by
    have hc (i : Fin 3) : ContinuousOn (fun θ : ℝ³ ↦ θ i) U :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousOn
    refine ((((((hc 0).add (hc 1)).abs.add continuousOn_const).pow 2).add
      (continuousOn_const.div (hc 2) fun θ hθ ↦ (hU_pos θ hθ).2.ne')).add
        continuousOn_const).sub (hc 0) |>.congr fun θ _ ↦ lorenzMuThreshold_def K θ
  obtain ⟨M_mu, hM_mu⟩ :=
    (isCompact_closedBall θStar (1 / 2)).exists_bound_of_continuousOn hcont_mu
  let μ : ℝ := M_mu + 1
  have hU_mu : ∀ θ ∈ U, lorenzMuThreshold K θ < μ := fun θ hθ ↦
    ((le_abs_self _).trans (hM_mu θ hθ)).trans_lt (lt_add_one M_mu)
  have hμ_star : lorenzMuThreshold K θStar < μ := hU_mu θStar (mem_closedBall_self (by norm_num))
  have hG : (nudgedSensitivityGramMatrix (fun t ↦ X t 0) 1 4 μ x₀ θStar).PosDef := by
    have := posDef_nudgedSensitivityGramMatrix_of_init_nonDegenerate hσ_star hβ_star zero_le_one
      (by norm_num) hX_traj hX_bd hμ_star (by simp [X, lorenzSemigroup_zero, x₀])
      (by simp [X, lorenzSemigroup_zero, x₀]) (by simp [X, lorenzSemigroup_zero, x₀])
    simpa [X, lorenzSemigroup_zero] using this
  obtain ⟨⟨i, hi_eig⟩, _⟩ := hG.isHermitian.isLeast_range_eigenvalues_minEigenvalue
  let h : ℝ³ := hG.isHermitian.eigenvectorBasis i
  have hh_norm : ‖h‖ = 1 := hG.isHermitian.eigenvectorBasis.norm_eq_one i
  have hh_ne : h ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hh_norm; exact zero_ne_one hh_norm
  have hdot : dotProduct h.ofLp (nudgedSensitivityGramMatrix (fun t ↦ X t 0) 1 4 μ x₀ θStar *ᵥ
      h.ofLp) = hG.isHermitian.minEigenvalue * ‖h‖ ^ 2 := by
    have hmul : nudgedSensitivityGramMatrix (fun t ↦ X t 0) 1 4 μ x₀ θStar *ᵥ h.ofLp =
        hG.isHermitian.eigenvalues i • h.ofLp := by
      simpa [h] using hG.isHermitian.mulVec_eigenvectorBasis i
    rw [hmul, dotProduct_smul, smul_eq_mul, hi_eig, dotProduct_self_eq_norm_sq]
  have hxObs_full : ContinuousOn (fun t ↦ X t 0) (Icc 0 (1 + 4)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
      fun s hs ↦ (hX_traj s hs).continuousWithinAt
  have hsq := sq_l2WindowNorm_fderiv_obsMismatchPath_eq (K := K) zero_le_one (by norm_num)
    hxObs_full hX_bd x₀ (mem_nudgedAdmissibleOpen_iff.mpr ⟨hσ_star, hβ_star, hμ_star⟩) h
  dsimp only at hsq; rw [hdot] at hsq
  have heq_norm : l2WindowNorm 1 4 (extendWindow 1 4 (by norm_num)
      (fderiv ℝ (obsMismatchPath (fun t ↦ X t 0) 1 4 μ zero_le_one (by norm_num)
        (hxObs_full.mono (Icc_subset_Icc_left zero_le_one)) x₀) θStar h)) =
      (1 / 2) * Real.sqrt hG.isHermitian.minEigenvalue * ‖h‖ := by
    refine (sq_eq_sq₀ (l2WindowNorm_nonneg _ _ _) (by positivity)).mp ?_
    rw [hsq, mul_pow, mul_pow, Real.sq_sqrt hG.minEigenvalue_pos.le]; norm_num; ring
  refine ⟨μ, U, hG, h, isCompact_closedBall _ _,
    (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds θStar (by norm_num))), hU_pos, hU_mu,
    hh_ne, heq_norm, ?_⟩
  rw [heq_norm]; nlinarith [Real.sqrt_pos.mpr hG.minEigenvalue_pos, hh_norm]

end Papers.arxiv_2606_29291
