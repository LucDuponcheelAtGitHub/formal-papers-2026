module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Kaiser, Tobias Sutter, "A Recursive
   Domain- and Objective-Adaptive Frank-Wolfe Algorithm", arXiv:2606.03383 (v2),
   https://arxiv.org/abs/2606.03383. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03383.GelbrichBase
public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.MeasureTheory.OptimalTransport.GelbrichBall
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Restricted Gelbrich Balls, Hausdorff Stability, and LQG Formulation

Formalizes the Gelbrich-ball geometry, measurability, Hausdorff stability, and LQG objective
setup of Kaiser–Sutter (`arXiv:2606.03383`) under standard Lean axioms.

## Main declarations
- `gelbrichBall`, `gelbrichBallBody`, `gelbrichBall_eq_commonSublevelSet`,
  `measurable_gelbrichBallBody`, `isWeaklyMeasurable_gelbrichBall`,
  `isClosedMeasurable_gelbrichBall`, `generalGelbrichHausdorff`.
- `CovSpace`, `lqgDims`, `prodGelbrichBall`, `prodGelbrichBallBody`,
  `dist_prodGelbrichBallBody_le`, `gelbrichDomainProc`, `isWeaklyMeasurable_prodGelbrichBall`,
  `measurable_gelbrichDomainProc`, `convergenceOfGelbrichBalls`.
- `lqgRiccati`, `posSemidef_lqgRiccati`, `kalmanPrior`, `kalmanPost`, `lqgBlockState`,
  `lqgBlockMeas`, `lqgObjective`.

## Source correspondence
- `arXiv:2606.03383`: `EQ:restrictedGelbrich`, `EQ:gelbricgDomainApproximation`,
  `EQ:objectiveFunctionLQG`, `THM:convergenceOfGelbrichBalls`, `LEM:gelbrichBallSublevelSet`,
  `LEM:DG:stochastic:process`, `LEM:generalGelbrichHausdorff`. Statement discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_03383

open Matrix MeasureTheory ProbabilityTheory Set TopologicalSpace Filter
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal

/-! ### 1. Restricted Gelbrich Ball (`EQ:restrictedGelbrich`) and `LEM:gelbrichBallSublevelSet` -/

section RestrictedGelbrichBall

/-- `EQ:restrictedGelbrich`: the restricted Gelbrich ball
$\mathbb{G}(X, \rho) = \{Y \in \mathbb{S}_+^d \mid d_G(X, Y)^2 \le \rho^2 \text{ and }
Y \succeq \lambda_{\min}(X) I\}$ around `X` with radius `ρ`. -/
def gelbrichBall {d : ℕ} (X : Matrix.SymmFrobenius (Fin d)) (ρ : ℝ) :
    Set (Matrix.SymmFrobenius (Fin d)) :=
  {Y ∈ ProperCone.psdCone (Fin d) | gelbrichDist X Y ^ 2 ≤ ρ ^ 2 ∧
    (Y.toMatrix - Matrix.minEig X.toMatrix • 1).PosSemidef}

/-- Definitional unfolding of `gelbrichBall`. -/
theorem gelbrichBall_def {d : ℕ} (X : Matrix.SymmFrobenius (Fin d)) (ρ : ℝ) :
    gelbrichBall X ρ = {Y ∈ ProperCone.psdCone (Fin d) |
      gelbrichDist X Y ^ 2 ≤ ρ ^ 2 ∧ (Y.toMatrix - Matrix.minEig X.toMatrix • 1).PosSemidef} := by
        rfl

/-- Membership characterization for `gelbrichBall`. -/
@[simp] theorem mem_gelbrichBall_iff {d : ℕ} {X Y : Matrix.SymmFrobenius (Fin d)} {ρ : ℝ} :
    Y ∈ gelbrichBall X ρ ↔ Y ∈ ProperCone.psdCone (Fin d) ∧
      gelbrichDist X Y ^ 2 ≤ ρ ^ 2 ∧ (Y.toMatrix - Matrix.minEig X.toMatrix • 1).PosSemidef := by
        rfl

/-- Compatibility of `gelbrichBall` with canonical `MeasureTheory.gelbrichCovBallLowerBound`
when `X ∈ ProperCone.psdCone (Fin d)` and `0 ≤ ρ`. -/
theorem toMatrix_mem_gelbrichCovBallLowerBound_iff {d : ℕ}
    {X Y : Matrix.SymmFrobenius (Fin d)} (hX : X ∈ ProperCone.psdCone (Fin d))
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Y.toMatrix ∈ MeasureTheory.gelbrichCovBallLowerBound X.toMatrix ρ
      (Matrix.minEig X.toMatrix) ↔ Y ∈ gelbrichBall X ρ := by
  simp only [MeasureTheory.mem_gelbrichCovBallLowerBound_iff,
    MeasureTheory.mem_gelbrichCovBall_iff, mem_gelbrichBall_iff, ProperCone.mem_psdCone_iff,
    Algebra.algebraMap_eq_smul_one, Matrix.le_iff]
  constructor
  · rintro ⟨⟨hY, hsqrt⟩, hloew⟩
    refine ⟨hY, ?_, hloew⟩
    rw [gelbrichDist_sq_eq hX (ProperCone.mem_psdCone_iff.mpr hY),
      MeasureTheory.gaussianWassersteinSq_comm hX hY]
    exact (Real.sqrt_le_iff.mp hsqrt).2
  · rintro ⟨hY, hsq, hloew⟩
    refine ⟨⟨hY, ?_⟩, hloew⟩
    rw [MeasureTheory.gaussianWassersteinSq_comm hY hX,
      ← gelbrichDist_sq_eq hX (ProperCone.mem_psdCone_iff.mpr hY)]
    exact Real.sqrt_le_iff.mpr ⟨hρ, hsq⟩

private def gelbrichSublevelFuns (d : ℕ) (ρ : ℝ) :
    Fin 2 → Matrix.SymmFrobenius (Fin d) → Matrix.SymmFrobenius (Fin d) → ℝ :=
  ![fun Y Z ↦ gelbrichDist Y Z ^ 2 - ρ ^ 2, fun Y Z ↦ Matrix.minEig Y.toMatrix -
    Matrix.minEig Z.toMatrix]

/-- Representation of `gelbrichBall X ρ` as the `0`-common sublevel set of `g₁, g₂` on
`ProperCone.psdCone (Fin d)`
(proof of `LEM:gelbrichBallSublevelSet`). -/
theorem gelbrichBall_eq_commonSublevelSet {d : ℕ} (hd : 0 < d)
    (X : Matrix.SymmFrobenius (Fin d)) (ρ : ℝ) :
    gelbrichBall X ρ =
      commonSublevelSet (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d)))
        ![fun Y Z ↦ gelbrichDist Y Z ^ 2 - ρ ^ 2, fun Y Z ↦ Matrix.minEig Y.toMatrix -
          Matrix.minEig Z.toMatrix] X 0 := by
  ext Y
  simp only [mem_gelbrichBall_iff, mem_commonSublevelSet_iff, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_nonpos,
    symm_posSemidef_sub_smul_one_iff_le_minEig hd, SetLike.mem_coe]

private lemma gelbrichDist_sq_coercive {d : ℕ} (hd : 0 < d)
    {X : Matrix.SymmFrobenius (Fin d)} (hX : X ∈ ProperCone.psdCone (Fin d)) (ρ : ℝ) :
    ∀ M : ℝ, ∃ R : ℝ, ∀ Z ∈ (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d))),
      R < ‖Z‖ → M < gelbrichDist X Z ^ 2 - ρ ^ 2 := by
  intro M; have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  set C : ℝ := Real.sqrt (max (M + ρ ^ 2) 0) + 1; have hC : 0 < C := by positivity
  refine ⟨(Real.sqrt d * C + Real.sqrt ‖X‖) ^ 2, fun Z hZ hR ↦ ?_⟩
  have hnorm : Real.sqrt d * C + Real.sqrt ‖X‖ < Real.sqrt ‖Z‖ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt d * C + Real.sqrt ‖X‖)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hR
  have hdiff : ‖Z‖ - ‖X‖ ≤ ‖X - Z‖ := by
    have := norm_sub_norm_le Z X; rwa [norm_sub_rev] at this
  have hmb := matrixBounds_frobenius_le hX hZ
  have hpos_sum : 0 < Real.sqrt ‖X‖ + Real.sqrt ‖Z‖ := by
    linarith [mul_pos hsd hC, Real.sqrt_nonneg ‖X‖]
  have hsq_diff :
      ‖Z‖ - ‖X‖ = (Real.sqrt ‖Z‖ - Real.sqrt ‖X‖) * (Real.sqrt ‖X‖ + Real.sqrt ‖Z‖) := by
    nlinarith [Real.sq_sqrt (norm_nonneg Z), Real.sq_sqrt (norm_nonneg X)]
  have hlb : Real.sqrt ‖Z‖ - Real.sqrt ‖X‖ ≤ Real.sqrt d * gelbrichDist X Z :=
    le_of_mul_le_mul_right (by rw [← hsq_diff]; exact hdiff.trans (by linarith)) hpos_sum
  have hCg : C < gelbrichDist X Z := by nlinarith
  have hMlt : M + ρ ^ 2 < C ^ 2 := (le_max_left _ _).trans_lt <| by
    nlinarith [Real.sq_sqrt (le_max_right (M + ρ ^ 2) 0), Real.sqrt_nonneg (max (M + ρ ^ 2) 0)]
  nlinarith [gelbrichDist_nonneg X Z]

private lemma gelbrichSublevelFuns_cont_fst {d : ℕ} (ρ : ℝ) (i : Fin 2)
    {Z : Matrix.SymmFrobenius (Fin d)} (hZ : Z ∈ ProperCone.psdCone (Fin d)) :
    ContinuousOn (fun Y ↦ gelbrichSublevelFuns d ρ i Y Z)
      (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d))) := by
  fin_cases i
  · exact (((continuousOn_gelbrichDist d).comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hY ↦ ⟨hY, hZ⟩).pow 2).sub continuousOn_const
  · exact (continuous_symm_minEig d).continuousOn.sub continuousOn_const

private lemma gelbrichSublevelFuns_cont_snd {d : ℕ} (ρ : ℝ) (i : Fin 2)
    {Y : Matrix.SymmFrobenius (Fin d)} (hY : Y ∈ ProperCone.psdCone (Fin d)) :
    ContinuousOn (gelbrichSublevelFuns d ρ i Y)
      (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d))) := by
  fin_cases i
  · exact (((continuousOn_gelbrichDist d).comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hZ ↦ ⟨hY, hZ⟩).pow 2).sub continuousOn_const
  · exact continuousOn_const.sub (continuous_symm_minEig d).continuousOn

private lemma gelbrichSublevelFuns_diag {d : ℕ} (ρ : ℝ) (i : Fin 2)
    {Y : Matrix.SymmFrobenius (Fin d)} (hY : Y ∈ ProperCone.psdCone (Fin d)) :
    gelbrichSublevelFuns d ρ i Y Y ≤ 0 := by
  fin_cases i
  · change gelbrichDist Y Y ^ 2 - ρ ^ 2 ≤ 0; rw [gelbrichDist_self hY]; nlinarith
  · change Matrix.minEig Y.toMatrix - Matrix.minEig Y.toMatrix ≤ 0; linarith

private lemma gelbrichSublevelFuns_conv {d : ℕ} (ρ : ℝ) (i : Fin 2)
    {Y : Matrix.SymmFrobenius (Fin d)} (hY : Y ∈ ProperCone.psdCone (Fin d)) :
    ConvexOn ℝ (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d)))
      (gelbrichSublevelFuns d ρ i Y) := by
  fin_cases i
  · refine ⟨(ProperCone.psdCone (Fin d)).convex, fun X₁ hX₁ X₂ hX₂ a b ha hb hab ↦ ?_⟩
    have h := (convexOn_gelbrichDist_sq hY).2 hX₁ hX₂ ha hb hab
    change gelbrichDist Y (a • X₁ + b • X₂) ^ 2 - ρ ^ 2 ≤
      a • (gelbrichDist Y X₁ ^ 2 - ρ ^ 2) + b • (gelbrichDist Y X₂ ^ 2 - ρ ^ 2)
    simp only [smul_eq_mul] at h ⊢; nlinarith
  · refine ⟨(ProperCone.psdCone (Fin d)).convex, fun X₁ _ X₂ _ a b ha hb hab ↦ ?_⟩
    have h := (concaveOn_symm_minEig d).2 (mem_univ X₁) (mem_univ X₂) ha hb hab
    change Matrix.minEig Y.toMatrix - Matrix.minEig (a • X₁ + b • X₂).toMatrix ≤
      a • (Matrix.minEig Y.toMatrix - Matrix.minEig X₁.toMatrix) +
        b • (Matrix.minEig Y.toMatrix - Matrix.minEig X₂.toMatrix)
    simp only [smul_eq_mul] at h ⊢; linear_combination h - Matrix.minEig Y.toMatrix * hab

section GelbrichBallProps
variable {d : ℕ} (hd : 0 < d) {X : Matrix.SymmFrobenius (Fin d)}
  (hX : X ∈ ProperCone.psdCone (Fin d))
include hd hX

/-- The center `X` lies in `gelbrichBall X ρ` whenever `X ∈ ProperCone.psdCone (Fin d)` and
`0 < d`. -/
theorem self_mem_gelbrichBall (ρ : ℝ) : X ∈ gelbrichBall X ρ := by
  rw [mem_gelbrichBall_iff, gelbrichDist_self hX, symm_posSemidef_sub_smul_one_iff_le_minEig hd]
  exact ⟨hX, by simp [sq_nonneg], le_rfl⟩

/-- Nonemptiness of `gelbrichBall X ρ`. -/
theorem nonempty_gelbrichBall (ρ : ℝ) : (gelbrichBall X ρ).Nonempty :=
  ⟨X, self_mem_gelbrichBall hd hX ρ⟩

/-- Convexity of `gelbrichBall X ρ`. -/
theorem convex_gelbrichBall (ρ : ℝ) : Convex ℝ (gelbrichBall X ρ) := by
  rw [gelbrichBall_eq_commonSublevelSet hd]
  exact convex_commonSublevelSet ((ProperCone.psdCone (Fin d)).convex)
    (fun i ↦ gelbrichSublevelFuns_conv ρ i hX)

/-- Compactness of `gelbrichBall X ρ`. -/
theorem isCompact_gelbrichBall (ρ : ℝ) : IsCompact (gelbrichBall X ρ) := by
  rw [gelbrichBall_eq_commonSublevelSet hd]
  exact isCompact_commonSublevelSet ((ProperCone.psdCone (Fin d)).isClosed)
    (fun i ↦ gelbrichSublevelFuns_cont_snd ρ i hX)
    (fun M ↦ by
      simpa only [Matrix.cons_val_zero, SetLike.mem_coe] using gelbrichDist_sq_coercive hd hX ρ M)

/-- The restricted Gelbrich ball `gelbrichBall X ρ` bundled as a
`ConvexBody (Matrix.SymmFrobenius (Fin d))`. -/
def gelbrichBallBody (ρ : ℝ) : ConvexBody (Matrix.SymmFrobenius (Fin d)) where
  carrier := gelbrichBall X ρ
  convex' := convex_gelbrichBall hd hX ρ
  isCompact' := isCompact_gelbrichBall hd hX ρ
  nonempty' := nonempty_gelbrichBall hd hX ρ

/-- Underlying set of `gelbrichBallBody` is `gelbrichBall X ρ`. -/
@[simp] theorem coe_gelbrichBallBody (ρ : ℝ) :
    ((gelbrichBallBody hd hX ρ : ConvexBody (Matrix.SymmFrobenius (Fin d))) :
        Set (Matrix.SymmFrobenius (Fin d))) = gelbrichBall X ρ := by rfl

end GelbrichBallProps

section GelbrichBallMeasurable
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 0 < d)
  [MeasurableSpace (Matrix.SymmFrobenius (Fin d))] [BorelSpace (Matrix.SymmFrobenius (Fin d))]
  {Y : Ω → Matrix.SymmFrobenius (Fin d)} (hY : Measurable Y)
  (hYpsd : ∀ ω, Y ω ∈ ProperCone.psdCone (Fin d)) (ρ : ℝ)
include hd hY hYpsd

/-- `LEM:gelbrichBallSublevelSet` (Borel measurability into `ConvexBody`): for a measurable map
`Y : Ω → Matrix.SymmFrobenius (Fin d)` in `ProperCone.psdCone (Fin d)` and `ρ : ℝ`, the random
restricted Gelbrich ball `ω ↦ gelbrichBallBody hd (hYpsd ω) ρ` is Borel measurable. -/
theorem measurable_gelbrichBallBody
    [MeasurableSpace (ConvexBody (Matrix.SymmFrobenius (Fin d)))]
    [BorelSpace (ConvexBody (Matrix.SymmFrobenius (Fin d)))] :
    Measurable (fun ω ↦ gelbrichBallBody hd (hYpsd ω) ρ) := by
  have hcoerc : ∀ y ∈ ProperCone.psdCone (Fin d), ∀ M : ℝ, ∃ R : ℝ,
      ∀ x ∈ ProperCone.psdCone (Fin d), R < ‖x‖ → M < gelbrichSublevelFuns d ρ 0 y x :=
        fun y hy M ↦ by
    simpa only [gelbrichSublevelFuns, Matrix.cons_val_zero, SetLike.mem_coe] using
      gelbrichDist_sq_coercive hd hy ρ M
  have hmeas := measurable_commonSublevelBody_of_continuousOn
    (A := (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d)))) (g :=
      gelbrichSublevelFuns d ρ) (Y := Y) (ρ := fun _ ↦ (0 : ℝ))
    ((ProperCone.psdCone (Fin d)).isClosed)
      ((ProperCone.psdCone (Fin d)).convex) hY hYpsd (fun _ ↦ le_rfl) measurable_const
    (fun i _ hx ↦ gelbrichSublevelFuns_cont_fst ρ i hx)
    (fun i _ hy ↦ gelbrichSublevelFuns_cont_snd ρ i hy)
    (fun i _ hy ↦ gelbrichSublevelFuns_diag ρ i hy)
    (fun i _ hy ↦ gelbrichSublevelFuns_conv ρ i hy) hcoerc
  have heq : (fun ω ↦ gelbrichBallBody hd (hYpsd ω) ρ) =
      (fun ω ↦ commonSublevelBody ((ProperCone.psdCone (Fin d)).isClosed)
        ((ProperCone.psdCone (Fin d)).convex) (hYpsd ω)
        (le_rfl : (0 : ℝ) ≤ 0)
        (fun i ↦ gelbrichSublevelFuns_diag ρ i (hYpsd ω))
        (fun i ↦ gelbrichSublevelFuns_conv ρ i (hYpsd ω))
        (fun i ↦ gelbrichSublevelFuns_cont_snd ρ i (hYpsd ω))
        (hcoerc (Y ω) (hYpsd ω))) := by
    funext ω; ext Z
    simpa [coe_gelbrichBallBody, coe_commonSublevelBody, gelbrichSublevelFuns] using
      Set.ext_iff.mp (gelbrichBall_eq_commonSublevelSet hd (Y ω) ρ) Z
  rwa [heq]

/-- `LEM:gelbrichBallSublevelSet` (weak measurability): `ω ↦ gelbrichBall (Y ω) ρ` is weakly
measurable as a correspondence. -/
theorem isWeaklyMeasurable_gelbrichBall : IsWeaklyMeasurable (fun ω ↦ gelbrichBall (Y ω) ρ) := by
  let _ : MeasurableSpace (ConvexBody (Matrix.SymmFrobenius (Fin d))) :=
    borel (ConvexBody (Matrix.SymmFrobenius (Fin d)))
  have : BorelSpace (ConvexBody (Matrix.SymmFrobenius (Fin d))) := ⟨rfl⟩
  exact (measurable_convexBody_iff_isWeaklyMeasurable
    (fun ω ↦ gelbrichBallBody hd (hYpsd ω) ρ)).mp
    (measurable_gelbrichBallBody hd hY hYpsd ρ)

/-- `LEM:gelbrichBallSublevelSet` (closed measurability): `ω ↦ gelbrichBall (Y ω) ρ` is
closed-measurable as a correspondence. -/
theorem isClosedMeasurable_gelbrichBall : IsClosedMeasurable (fun ω ↦ gelbrichBall (Y ω) ρ) :=
  isClosedMeasurable_of_isWeaklyMeasurable_of_isCompact
    (fun ω ↦ isCompact_gelbrichBall hd (hYpsd ω) ρ)
    (isWeaklyMeasurable_gelbrichBall hd hY hYpsd ρ)

end GelbrichBallMeasurable

end RestrictedGelbrichBall

/-! ### 2. Quantitative Hausdorff Stability (`LEM:generalGelbrichHausdorff`) -/

section GelbrichHausdorff

private lemma sqrt_norm_le_of_mem_gelbrichBall {d : ℕ}
    {X Xt : Matrix.SymmFrobenius (Fin d)} (hX : X ∈ ProperCone.psdCone (Fin d)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hXt : Xt ∈ gelbrichBall X ρ) :
    Real.sqrt ‖Xt‖ ≤ ρ + Real.sqrt (Real.sqrt d) * Real.sqrt ‖X‖ := by
  have hdist : gelbrichDist Xt X ≤ ρ := by
    rw [gelbrichDist_comm hXt.1 hX]
    exact (sq_le_sq₀ (gelbrichDist_nonneg X Xt) hρ).mp hXt.2.1
  have htri := gelbrichDist_triangle hXt.1 hX ((zero_mem (ProperCone.psdCone (Fin d))))
  rw [gelbrichDist_zero_right Xt, gelbrichDist_zero_right X] at htri
  calc Real.sqrt ‖Xt‖
      ≤ Real.sqrt Xt.toMatrix.trace := Real.sqrt_le_sqrt (norm_le_trace_of_mem_psdCone hXt.1)
    _ ≤ gelbrichDist Xt X + Real.sqrt X.toMatrix.trace := htri
    _ ≤ ρ + Real.sqrt (Real.sqrt d * ‖X‖) :=
        add_le_add hdist (Real.sqrt_le_sqrt (trace_le_sqrt_mul_norm_of_mem_psdCone hX))
    _ = ρ + Real.sqrt (Real.sqrt d) * Real.sqrt ‖X‖ := by rw [Real.sqrt_mul (Real.sqrt_nonneg d)]

private lemma gelbrichBall_oneSided_infDist {d : ℕ} (hd : 0 < d)
    {X Y Xt : Matrix.SymmFrobenius (Fin d)} (hX : X ∈ ProperCone.psdCone (Fin d))
      (hY : Y ∈ ProperCone.psdCone (Fin d))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hXt : Xt ∈ gelbrichBall X ρ) :
    Metric.infDist Xt (gelbrichBall Y ρ) ≤
      (d : ℝ) * ((d : ℝ) + 2) * (2 * ρ + Real.sqrt ‖X‖ + Real.sqrt ‖Y‖) * Real.sqrt ‖X - Y‖ := by
  have hXt_psd : Xt ∈ ProperCone.psdCone (Fin d) := hXt.1; have hd1 : (1 : ℝ) ≤ d := by
    exact_mod_cast hd
  set t : ℝ := |Matrix.minEig Y.toMatrix - Matrix.minEig X.toMatrix|; have ht : 0 ≤ t :=
    abs_nonneg _
  set ε : ℝ := gelbrichDist X Y + Real.sqrt (d * t)
  have hε : 0 ≤ ε := add_nonneg (gelbrichDist_nonneg X Y) (Real.sqrt_nonneg _)
  set Xshift : Matrix.SymmFrobenius (Fin d) := Xt + t • symmOne d
  have hXshift_psd : Xshift ∈ ProperCone.psdCone (Fin d) := ProperCone.mem_psdCone_iff.mpr <| by
    rw [map_add, map_smul, toMatrix_symmOne]
    exact (ProperCone.mem_psdCone_iff.mp hXt_psd).add (Matrix.PosSemidef.one.smul ht)
  have hXshift_loewner : (Xshift.toMatrix - Matrix.minEig Y.toMatrix • 1).PosSemidef := by
    have hdiff_nn : 0 ≤ Matrix.minEig X.toMatrix + t - Matrix.minEig Y.toMatrix := by
      linarith [le_abs_self (Matrix.minEig Y.toMatrix - Matrix.minEig X.toMatrix)]
    have hEq : Xshift.toMatrix - Matrix.minEig Y.toMatrix • 1 =
        (Xt.toMatrix - Matrix.minEig X.toMatrix • 1) +
          (Matrix.minEig X.toMatrix +
            t - Matrix.minEig Y.toMatrix) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      simp only [Xshift, map_add, map_smul, toMatrix_symmOne]; ext i j; simp; ring
    rw [hEq]; exact hXt.2.2.add (Matrix.PosSemidef.one.smul hdiff_nn)
  have hXtX : gelbrichDist Xt X ≤ ρ := by
    rw [gelbrichDist_comm hXt_psd hX]; exact (sq_le_sq₀ (gelbrichDist_nonneg X Xt) hρ).mp hXt.2.1
  have hshift_dist : gelbrichDist Xshift Xt ≤ Real.sqrt (d * t) := by
    rw [gelbrichDist_comm hXshift_psd hXt_psd]; exact gelbrichShiftBound hXt_psd ht
  have hstep : gelbrichDist Xshift Y ≤ ρ + ε := by
    linarith [gelbrichDist_triangle hXshift_psd hXt_psd hY, gelbrichDist_triangle hXt_psd hX hY]
  have hex : ∃ Yt ∈ gelbrichBall Y ρ,
      gelbrichDist Xt Yt ≤ gelbrichDist X Y + 2 * Real.sqrt (d * t) := by
    by_cases hsum : ρ + ε = 0
    · have hXshiftY0 : gelbrichDist Xshift Y = 0 :=
        le_antisymm (by linarith) (gelbrichDist_nonneg _ _)
      refine ⟨Y, self_mem_gelbrichBall hd hY ρ, ?_⟩
      have htri := gelbrichDist_triangle hXt_psd hXshift_psd hY
      rw [gelbrichDist_comm hXt_psd hXshift_psd, hXshiftY0, add_zero] at htri
      linarith [gelbrichDist_nonneg X Y, Real.sqrt_nonneg (d * t)]
    · have hsum_pos : 0 < ρ + ε := lt_of_le_of_ne (add_nonneg hρ hε) (Ne.symm hsum)
      set s : ℝ := ε / (ρ + ε)
      have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hε hsum_pos.le, (div_le_one hsum_pos).mpr (by linarith)⟩
      have hgeo : ∃ γ : ℝ → Matrix.SymmFrobenius (Fin d),
          γ 0 = Xshift ∧ γ 1 = Y ∧
            (γ s ∈ ProperCone.psdCone (Fin d) ∧
              ((γ s).toMatrix - Matrix.minEig Y.toMatrix • 1).PosSemidef) ∧
            ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
              gelbrichDist (γ a) (γ b) = |a - b| * gelbrichDist Xshift Y := by
        rcases eq_or_lt_of_le ((symm_posSemidef_sub_smul_one_iff_le_minEig hd Y 0).mp
            (by simpa using ProperCone.mem_psdCone_iff.mp hY)) with hminY0 | hminYpos
        · obtain ⟨γ, h0, h1, hpsd, hdist⟩ := exists_gelbrich_geodesic_psd hXshift_psd hY
          refine ⟨γ, h0, h1, ⟨hpsd s hs, ?_⟩, hdist⟩
          rw [← hminY0, zero_smul, sub_zero]; exact ProperCone.mem_psdCone_iff.mp (hpsd s hs)
        · obtain ⟨γ, h0, h1, hloew, hdist⟩ := exists_gelbrich_geodesic_loewner hminYpos
            hXshift_loewner
            ((symm_posSemidef_sub_smul_one_iff_le_minEig hd Y
              (Matrix.minEig Y.toMatrix)).mpr le_rfl)
          exact ⟨γ, h0, h1, hloew s hs, hdist⟩
      obtain ⟨γ, hγ0, hγ1, ⟨hγs_psd, hγs_loew⟩, hγdist⟩ := hgeo
      refine ⟨γ s, ⟨hγs_psd, ?_, hγs_loew⟩, ?_⟩
      · have hdistY : gelbrichDist Y (γ s) ≤ ρ := by
          rw [gelbrichDist_comm hY hγs_psd, ← hγ1, hγdist s hs 1 ⟨zero_le_one, le_rfl⟩,
            show |s - 1| = ρ / (ρ + ε) by
              rw [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
              dsimp only [s]; field_simp [hsum_pos.ne']; ring]
          exact (mul_le_mul_of_nonneg_left hstep (div_nonneg hρ hsum_pos.le)).trans_eq
            (div_mul_cancel₀ ρ hsum_pos.ne')
        exact (sq_le_sq₀ (gelbrichDist_nonneg Y (γ s)) hρ).mpr hdistY
      · have hdist0 : gelbrichDist Xshift (γ s) ≤ ε := by
          rw [← hγ0, hγdist 0 ⟨le_rfl, zero_le_one⟩ s hs, zero_sub, abs_neg, abs_of_nonneg hs.1]
          exact (mul_le_mul_of_nonneg_left hstep hs.1).trans_eq (div_mul_cancel₀ ε hsum_pos.ne')
        have htri := gelbrichDist_triangle hXt_psd hXshift_psd hγs_psd
        rw [gelbrichDist_comm hXt_psd hXshift_psd] at htri; linarith
  obtain ⟨Yt, hYt, hdXYt⟩ := hex
  set u : ℝ := Real.sqrt (Real.sqrt d)
  have hu1 : 1 ≤ u := by
    have hsd1 : 1 ≤ Real.sqrt d := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hd1
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hsd1
  have hu2 : u ^ 2 = Real.sqrt d := Real.sq_sqrt (Real.sqrt_nonneg d)
  have hu4 : u ^ 4 = (d : ℝ) := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2, Real.sq_sqrt (Nat.cast_nonneg d)]
  have hdGXY : gelbrichDist X Y ≤ u * Real.sqrt ‖X - Y‖ := by
    rw [← Real.sqrt_sq (gelbrichDist_nonneg X Y), ← Real.sqrt_mul (Real.sqrt_nonneg d)]
    exact Real.sqrt_le_sqrt (gelbrichDist_sq_le_sqrt_mul_norm hX hY)
  have hdt : Real.sqrt (d * t) ≤ Real.sqrt d * Real.sqrt ‖X - Y‖ := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg d)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (by simpa [t, norm_sub_rev] using symm_abs_minEig_sub_le_norm Y X) (Nat.cast_nonneg d))
  have hsum_bd : Real.sqrt ‖Xt‖ + Real.sqrt ‖Yt‖ ≤
      u * (2 * ρ + Real.sqrt ‖X‖ + Real.sqrt ‖Y‖) := by
    nlinarith [sqrt_norm_le_of_mem_gelbrichBall hX hρ hXt,
      sqrt_norm_le_of_mem_gelbrichBall hY hρ hYt, hρ]
  have hdG_bd : gelbrichDist Xt Yt ≤ (u + 2 * u ^ 2) * Real.sqrt ‖X - Y‖ := by
    nlinarith [hdXYt, hdGXY, hdt, hu2]
  have hpoly : u ^ 2 * u * (u + 2 * u ^ 2) ≤ (d : ℝ) * ((d : ℝ) + 2) := by
    rw [← hu4]; have : 0 ≤ u ^ 2 - 1 := by nlinarith
    have hnn : 0 ≤ u ^ 4 * (u ^ 2 * (u ^ 2 - 1) + (u - 1) ^ 2) := (by positivity); linarith
  have hfro : ‖Xt - Yt‖ ≤
      (d : ℝ) * ((d : ℝ) + 2) * (2 * ρ + Real.sqrt ‖X‖ + Real.sqrt ‖Y‖) * Real.sqrt ‖X - Y‖ :=
    calc ‖Xt - Yt‖
        ≤ Real.sqrt d * (Real.sqrt ‖Xt‖ + Real.sqrt ‖Yt‖) * gelbrichDist Xt Yt :=
          matrixBounds_frobenius_le hXt_psd hYt.1
      _ ≤ u ^ 2 * (u * (2 * ρ + Real.sqrt ‖X‖ + Real.sqrt ‖Y‖)) *
            ((u + 2 * u ^ 2) * Real.sqrt ‖X - Y‖) := by
          rw [← hu2]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsum_bd (sq_nonneg u)) hdG_bd
            (gelbrichDist_nonneg _ _) (by positivity)
      _ = (u ^ 2 * u * (u + 2 * u ^ 2)) *
            ((2 * ρ + Real.sqrt ‖X‖ + Real.sqrt ‖Y‖) * Real.sqrt ‖X - Y‖) := by ring
      _ ≤ ((d : ℝ) * ((d : ℝ) + 2)) *
            ((2 * ρ + Real.sqrt ‖X‖ + Real.sqrt ‖Y‖) * Real.sqrt ‖X - Y‖) :=
          mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = _ := by ring
  exact (Metric.infDist_le_dist_of_mem hYt).trans (by rwa [dist_eq_norm])

/-- `LEM:generalGelbrichHausdorff`: quantitative Hausdorff distance bound between restricted
Gelbrich balls around `X, Y ∈ ProperCone.psdCone (Fin d)`:
$$d_H(\mathbb{G}(X, \rho), \mathbb{G}(Y, \rho)) \le
d(d + 2)\bigl(2\rho + \sqrt{\lVert X \rVert_F} + \sqrt{\lVert Y \rVert_F}\bigr)
\sqrt{\lVert X - Y \rVert_F}.$$ -/
theorem generalGelbrichHausdorff {d : ℕ} (hd : 0 < d)
    {X Y : Matrix.SymmFrobenius (Fin d)} (hX : X ∈ ProperCone.psdCone (Fin d))
      (hY : Y ∈ ProperCone.psdCone (Fin d))
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    dist (gelbrichBallBody hd hX ρ) (gelbrichBallBody hd hY ρ) ≤
      (d : ℝ) * ((d : ℝ) + 2) * (2 * ρ + Real.sqrt ‖X‖ + Real.sqrt ‖Y‖) * Real.sqrt ‖X - Y‖ := by
  rw [← hausdorffDist_convexBody_eq_dist, coe_gelbrichBallBody, coe_gelbrichBallBody]
  refine Metric.hausdorffDist_le_of_infDist (by positivity)
    (fun Xt hXt ↦ gelbrichBall_oneSided_infDist hd hX hY hρ hXt) fun Yt hYt ↦ ?_
  have hsym := gelbrichBall_oneSided_infDist hd hY hX hρ hYt; rw [norm_sub_rev] at hsym; linarith

end GelbrichHausdorff

/-! ### 3. Product Space, `LEM:DG:stochastic:process`, and `THM:convergenceOfGelbrichBalls` -/

section ProductGelbrich

/-- Finite product Hilbert space $\prod_{k=1}^m \mathbb{S}^{d_k}$ equipped with the block-Frobenius
$\ell^2$ norm $\lVert Z \rVert_F = (\sum_k \lVert Z_k \rVert_F^2)^{1/2}$. -/
abbrev CovSpace {m : ℕ} (dims : Fin m → ℕ) :=
  PiLp 2 (fun k : Fin m ↦ Matrix.SymmFrobenius (Fin (dims k)))

/-- Dimension profile $d \in \mathbb{N}^{2T + 1}$ of the LQG noise covariance collection:
the first $T + 1$ blocks have state dimension $n$ and the remaining $T$ blocks have measurement
dimension $p$. -/
def lqgDims (n p T : ℕ) : Fin (2 * T + 1) → ℕ := fun k ↦ if k.1 ≤ T then n else p

/-- Definitional formula for `lqgDims`. -/
theorem lqgDims_def (n p T : ℕ) : lqgDims n p T = fun k ↦ if k.1 ≤ T then n else p := by rfl

/-- Evaluation of `lqgDims` at a block index `k : Fin (2 * T + 1)`. -/
@[simp] theorem lqgDims_apply (n p T : ℕ) (k : Fin (2 * T + 1)) :
    lqgDims n p T k = if k.1 ≤ T then n else p := by rfl

/-- Restricted product Gelbrich ball $\mathbb{G}(Z, \rho) = \prod_{k} \mathbb{G}(Z_k, \rho_k)$
inside `CovSpace dims`. -/
def prodGelbrichBall {m : ℕ} {dims : Fin m → ℕ}
    (Z : CovSpace dims) (ρ : Fin m → ℝ) : Set (CovSpace dims) :=
  {Y | ∀ k : Fin m, Y k ∈ gelbrichBall (Z k) (ρ k)}

/-- Definitional formula for `prodGelbrichBall`. -/
theorem prodGelbrichBall_def {m : ℕ} {dims : Fin m → ℕ} (Z : CovSpace dims) (ρ : Fin m → ℝ) :
    prodGelbrichBall Z ρ = {Y | ∀ k : Fin m, Y k ∈ gelbrichBall (Z k) (ρ k)} := by rfl

/-- Membership characterization for `prodGelbrichBall`. -/
@[simp] theorem mem_prodGelbrichBall_iff {m : ℕ} {dims : Fin m → ℕ}
    {Z Y : CovSpace dims} {ρ : Fin m → ℝ} :
    Y ∈ prodGelbrichBall Z ρ ↔ ∀ k : Fin m, Y k ∈ gelbrichBall (Z k) (ρ k) := by rfl

private lemma prodGelbrichBall_eq_image_pi {m : ℕ} {dims : Fin m → ℕ}
    (Z : CovSpace dims) (ρ : Fin m → ℝ) :
    prodGelbrichBall Z ρ =
      (WithLp.equiv 2 (∀ k : Fin m, Matrix.SymmFrobenius (Fin (dims k)))).symm ''
        Set.univ.pi (fun k : Fin m ↦ gelbrichBall (Z k) (ρ k)) := by
  ext Y
  simp only [mem_prodGelbrichBall_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
  exact ⟨fun hY ↦ ⟨WithLp.ofLp Y, hY, rfl⟩, fun ⟨_, hy, h⟩ ↦ h ▸ hy⟩

section ProdBallProps
variable {m : ℕ} {dims : Fin m → ℕ} (hdims : ∀ k, 0 < dims k)
  {Z : CovSpace dims} (hZ : ∀ k, Z k ∈ ProperCone.psdCone (Fin (dims k)))
include hdims hZ

/-- Nonemptiness of `prodGelbrichBall Z ρ`. -/
theorem nonempty_prodGelbrichBall (ρ : Fin m → ℝ) : (prodGelbrichBall Z ρ).Nonempty :=
  ⟨Z, fun k ↦ self_mem_gelbrichBall (hdims k) (hZ k) (ρ k)⟩

/-- Convexity of `prodGelbrichBall Z ρ`. -/
theorem convex_prodGelbrichBall (ρ : Fin m → ℝ) : Convex ℝ (prodGelbrichBall Z ρ) :=
  fun _ hY₁ _ hY₂ _ _ ha hb hab k ↦
    convex_gelbrichBall (hdims k) (hZ k) (ρ k) (hY₁ k) (hY₂ k) ha hb hab

/-- Compactness of `prodGelbrichBall Z ρ`. -/
theorem isCompact_prodGelbrichBall (ρ : Fin m → ℝ) : IsCompact (prodGelbrichBall Z ρ) := by
  rw [prodGelbrichBall_eq_image_pi]
  exact (isCompact_univ_pi fun k ↦ isCompact_gelbrichBall (hdims k) (hZ k) (ρ k)).image
    (PiLp.continuous_toLp 2 (fun k : Fin m ↦ Matrix.SymmFrobenius (Fin (dims k))))

/-- The restricted product Gelbrich ball `prodGelbrichBall Z ρ` bundled as a
`ConvexBody (CovSpace dims)`. -/
def prodGelbrichBallBody (ρ : Fin m → ℝ) : ConvexBody (CovSpace dims) where
  carrier := prodGelbrichBall Z ρ
  convex' := convex_prodGelbrichBall hdims hZ ρ
  isCompact' := isCompact_prodGelbrichBall hdims hZ ρ
  nonempty' := nonempty_prodGelbrichBall hdims hZ ρ

/-- Underlying set of `prodGelbrichBallBody` is `prodGelbrichBall Z ρ`. -/
@[simp] theorem coe_prodGelbrichBallBody (ρ : Fin m → ℝ) :
    ((prodGelbrichBallBody hdims hZ ρ : ConvexBody (CovSpace dims)) : Set (CovSpace dims)) =
      prodGelbrichBall Z ρ := by rfl

end ProdBallProps

private lemma prodGelbrichBall_oneSided_infDist {m : ℕ} {dims : Fin m → ℕ}
    (hdims : ∀ k, 0 < dims k) {Z₁ Z₂ Y₁ : CovSpace dims}
    (hZ₁ : ∀ k, Z₁ k ∈ ProperCone.psdCone (Fin (dims k))) (hZ₂ : ∀ k,
      Z₂ k ∈ ProperCone.psdCone (Fin (dims k)))
    (ρ : Fin m → ℝ) (hY₁ : Y₁ ∈ prodGelbrichBall Z₁ ρ) :
    Metric.infDist Y₁ (prodGelbrichBall Z₂ ρ) ≤
      ∑ k : Fin m, dist (gelbrichBallBody (hdims k) (hZ₁ k) (ρ k))
        (gelbrichBallBody (hdims k) (hZ₂ k) (ρ k)) := by
  choose y₂ hy₂_mem hy₂_dist using fun k ↦
    (isCompact_gelbrichBall (hdims k) (hZ₂ k) (ρ k)).exists_infDist_eq_dist
      (nonempty_gelbrichBall (hdims k) (hZ₂ k) (ρ k)) (Y₁ k)
  let Y₂ : CovSpace dims := WithLp.toLp 2 y₂
  calc Metric.infDist Y₁ (prodGelbrichBall Z₂ ρ)
      ≤ dist Y₁ Y₂ := Metric.infDist_le_dist_of_mem hy₂_mem
    _ = Real.sqrt (∑ k : Fin m, dist (Y₁ k) (y₂ k) ^ 2) := by rw [PiLp.dist_eq_of_L2]
    _ ≤ ∑ k : Fin m, dist (Y₁ k) (y₂ k) :=
        Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ dist_nonneg,
          Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ dist_nonneg⟩
    _ ≤ ∑ k : Fin m, dist (gelbrichBallBody (hdims k) (hZ₁ k) (ρ k))
          (gelbrichBallBody (hdims k) (hZ₂ k) (ρ k)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [← hy₂_dist k, ← hausdorffDist_convexBody_eq_dist,
          ← coe_gelbrichBallBody (hdims k) (hZ₂ k) (ρ k)]
        exact Metric.infDist_le_hausdorffDist_of_mem
          (show Y₁ k ∈ (gelbrichBallBody (hdims k) (hZ₁ k) (ρ k) : Set _) from hY₁ k)
          ConvexBody.hausdorffEDist_ne_top

/-- Product Hausdorff distance bound: the Hausdorff distance between product Gelbrich balls is
bounded above by the sum of the component Hausdorff distances. -/
theorem dist_prodGelbrichBallBody_le {m : ℕ} {dims : Fin m → ℕ} (hdims : ∀ k, 0 < dims k)
    {Z₁ Z₂ : CovSpace dims} (hZ₁ : ∀ k, Z₁ k ∈ ProperCone.psdCone (Fin (dims k)))
    (hZ₂ : ∀ k, Z₂ k ∈ ProperCone.psdCone (Fin (dims k))) (ρ : Fin m → ℝ) :
    dist (prodGelbrichBallBody hdims hZ₁ ρ) (prodGelbrichBallBody hdims hZ₂ ρ) ≤
      ∑ k : Fin m, dist (gelbrichBallBody (hdims k) (hZ₁ k) (ρ k))
        (gelbrichBallBody (hdims k) (hZ₂ k) (ρ k)) := by
  rw [← hausdorffDist_convexBody_eq_dist, coe_prodGelbrichBallBody, coe_prodGelbrichBallBody]
  refine Metric.hausdorffDist_le_of_infDist (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    (fun Y₁ hY₁ ↦ prodGelbrichBall_oneSided_infDist hdims hZ₁ hZ₂ ρ hY₁) fun Y₂ hY₂ ↦ ?_
  simpa only [dist_comm] using prodGelbrichBall_oneSided_infDist hdims hZ₂ hZ₁ ρ hY₂

section GelbrichProc
variable {Ω : Type*} {m : ℕ} {dims : Fin m → ℕ} (hdims : ∀ k, 0 < dims k)
  {Zhat : ℕ → Ω →
    CovSpace dims} (hZhat_psd : ∀ t ω k, Zhat t ω k ∈ ProperCone.psdCone (Fin (dims k)))
  (ρ : Fin m → ℝ)
include hdims hZhat_psd

/-- `EQ:gelbricgDomainApproximation`: the Gelbrich domain approximation process
$\mathbf{D}^{\mathbb{G}}(t, \omega) = \mathbb{G}(\hat{\mathbf{Z}}^{(t)}(\omega), \rho)$
valued in `ConvexBody (CovSpace dims)`. -/
def gelbrichDomainProc (t : ℕ) (ω : Ω) : ConvexBody (CovSpace dims) :=
  prodGelbrichBallBody hdims (hZhat_psd t ω) ρ

/-- Definitional unfolding of `gelbrichDomainProc`. -/
theorem gelbrichDomainProc_def :
    gelbrichDomainProc hdims hZhat_psd ρ =
      fun t ω ↦ prodGelbrichBallBody hdims (hZhat_psd t ω) ρ := by rfl

/-- Evaluation of `gelbrichDomainProc` at time `t` and sample point `ω`. -/
@[simp] theorem gelbrichDomainProc_apply (t : ℕ) (ω : Ω) :
    gelbrichDomainProc hdims hZhat_psd ρ t ω =
      prodGelbrichBallBody hdims (hZhat_psd t ω) ρ := by rfl

end GelbrichProc

/-- Weak measurability of `ω ↦ prodGelbrichBall (Z ω) ρ` following the proof of
`LEM:DG:stochastic:process` via `LEM:gelbrichBallSublevelSet` and `isWeaklyMeasurable_pi`. -/
theorem isWeaklyMeasurable_prodGelbrichBall {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {dims : Fin m → ℕ} (hdims : ∀ k, 0 < dims k)
    [MeasurableSpace (CovSpace dims)] [BorelSpace (CovSpace dims)]
    {Z : Ω → CovSpace dims} (hZ : Measurable Z)
    (hZpsd : ∀ ω k, Z ω k ∈ ProperCone.psdCone (Fin (dims k))) (ρ : Fin m → ℝ) :
    IsWeaklyMeasurable (fun ω ↦ prodGelbrichBall (Z ω) ρ) := by
  have hcomp_weak : ∀ k : Fin m, IsWeaklyMeasurable (fun ω ↦ gelbrichBall (Z ω k) (ρ k)) := fun k ↦
    let _ : MeasurableSpace (Matrix.SymmFrobenius (Fin (dims k))) :=
      borel (Matrix.SymmFrobenius (Fin (dims k)))
    have : BorelSpace (Matrix.SymmFrobenius (Fin (dims k))) := ⟨rfl⟩
    isWeaklyMeasurable_gelbrichBall (hdims k)
      (((PiLp.continuous_apply 2 (fun j : Fin m ↦ Matrix.SymmFrobenius (Fin (dims j)))
        k).measurable).comp hZ) (fun ω ↦ hZpsd ω k) (ρ k)
  have hpi := isWeaklyMeasurable_pi hcomp_weak
  rw [isWeaklyMeasurable_iff]
  intro U hU
  have heq : lowerInverse (fun ω ↦ prodGelbrichBall (Z ω) ρ) U =
      lowerInverse (fun ω ↦ Set.univ.pi (fun k : Fin m ↦ gelbrichBall (Z ω k) (ρ k)))
        ((WithLp.toLp 2) ⁻¹' U) := by
    ext ω
    simp only [mem_lowerInverse_iff, prodGelbrichBall_eq_image_pi, Set.Nonempty,
      Set.mem_inter_iff, Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hyU⟩ ↦ ⟨y, hy, hyU⟩,
      fun ⟨y, hy, hyU⟩ ↦ ⟨WithLp.toLp 2 y, ⟨y, hy, rfl⟩, hyU⟩⟩
  rw [heq]
  exact (isWeaklyMeasurable_iff.mp hpi) _
    (hU.preimage (PiLp.continuous_toLp 2 (fun k : Fin m ↦ Matrix.SymmFrobenius (Fin (dims k)))))

/-- `LEM:DG:stochastic:process`: for a sequence of measurable PSD-valued covariance estimators
`Zhat : ℕ → Ω → CovSpace dims`, the Gelbrich domain approximation process `gelbrichDomainProc`
is Borel measurable at every time step `t`. -/
theorem measurable_gelbrichDomainProc {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {dims : Fin m → ℕ}
    (hdims : ∀ k, 0 < dims k)
    [MeasurableSpace (CovSpace dims)] [BorelSpace (CovSpace dims)]
    [MeasurableSpace (ConvexBody (CovSpace dims))] [BorelSpace (ConvexBody (CovSpace dims))]
    {Zhat : ℕ → Ω → CovSpace dims} (hZhat_meas : ∀ t, Measurable (Zhat t))
    (hZhat_psd : ∀ t ω k, Zhat t ω k ∈ ProperCone.psdCone (Fin (dims k)))
    (ρ : Fin m → ℝ) (t : ℕ) :
    Measurable (gelbrichDomainProc hdims hZhat_psd ρ t) := by
  rw [measurable_convexBody_iff_isWeaklyMeasurable]
  exact isWeaklyMeasurable_prodGelbrichBall hdims (hZhat_meas t) (hZhat_psd t) ρ

private lemma ofReal_le_ofReal_limsup_sqrt_mul {a : ℕ → ℝ} {η M : ℝ}
    (hη : 0 ≤ η) (hM : 0 ≤ M)
    (hlim : Filter.limsup (fun t ↦ ENNReal.ofReal (a t)) atTop ≤ ENNReal.ofReal η) :
    Filter.limsup (fun t ↦ ENNReal.ofReal (M * Real.sqrt (a t))) atTop ≤
      ENNReal.ofReal (M * Real.sqrt η) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  by_cases hM0 : M = 0
  · simp [hM0]
  have hcont : ContinuousAt (fun x : ℝ ↦ M * Real.sqrt x) η :=
    continuousAt_const.mul Real.continuous_sqrt.continuousAt
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε : ℝ) (by exact_mod_cast hε)
  have hlt : Filter.limsup (fun t ↦ ENNReal.ofReal (a t)) atTop < ENNReal.ofReal (η + δ / 2) :=
    hlim.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with t ht
  have hat : a t ≤ η + δ / 2 := ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp ht).le
  have hsqrt_le := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hat) hM
  have hclose : |M * Real.sqrt (η + δ / 2) - M * Real.sqrt η| < (ε : ℝ) := by
    simpa [Real.dist_eq] using hδ (by
      rw [Real.dist_eq, show η + δ / 2 - η = δ / 2 by ring, abs_of_pos (half_pos hδpos)]; linarith)
  calc ENNReal.ofReal (M * Real.sqrt (a t))
      ≤ ENNReal.ofReal (M * Real.sqrt η + (ε : ℝ)) :=
        ENNReal.ofReal_le_ofReal (by linarith [(le_abs_self _).trans hclose.le])
    _ = ENNReal.ofReal (M * Real.sqrt η) + ε := by
        rw [ENNReal.ofReal_add (by positivity) (NNReal.coe_nonneg ε)]; simp

/-- `THM:convergenceOfGelbrichBalls`: if the covariance estimator sequence `Zhat` satisfies
$\mathbb{P}[\limsup_{t \to \infty} \lVert \hat{\mathbf{Z}}^{(t)} - Z \rVert_F \le \eta]
\ge 1 - \beta$ (indexed by `t + 1` for $t \in \mathbb{N}$), then there exists $M \ge 0$ such that
$\mathbb{P}[\limsup_{t \to \infty} d_H(\mathbf{D}_t^{\mathbb{G}}, D) \le M \sqrt{\eta}]
\ge 1 - \beta$. (Holds for all `β : ℝ`, in particular all $\beta \in [0, 1)$.) -/
theorem convergenceOfGelbrichBalls {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {dims : Fin m → ℕ} (hdims : ∀ k, 0 < dims k)
    {Z : CovSpace dims} (hZ : ∀ k, Z k ∈ ProperCone.psdCone (Fin (dims k)))
    {ρ : Fin m → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    {Zhat : ℕ → Ω →
      CovSpace dims} (hZhat_psd : ∀ t ω k, Zhat t ω k ∈ ProperCone.psdCone (Fin (dims k)))
    {β η : ℝ} (hη : 0 ≤ η)
    (hconv : ENNReal.ofReal (1 - β) ≤
      P {ω | Filter.limsup (fun t ↦ ENNReal.ofReal ‖Zhat (t + 1) ω - Z‖) atTop ≤
        ENNReal.ofReal η}) :
    ∃ M ≥ 0, ENNReal.ofReal (1 - β) ≤
      P {ω | Filter.limsup
          (fun t ↦ ENNReal.ofReal
            (dist (gelbrichDomainProc hdims hZhat_psd ρ (t + 1) ω)
              (prodGelbrichBallBody hdims hZ ρ))) atTop ≤
        ENNReal.ofReal (M * Real.sqrt η)} := by
  let Mk : Fin m → ℝ := fun k ↦
    (dims k : ℝ) * ((dims k : ℝ) + 2) *
      (2 * ρ k + Real.sqrt (η + 1 + ‖Z k‖) + Real.sqrt ‖Z k‖)
  have hMk_nn : ∀ k, 0 ≤ Mk k := fun k ↦ by have := hρ k; positivity
  refine ⟨∑ k : Fin m, Mk k, Finset.sum_nonneg fun k _ ↦ hMk_nn k, hconv.trans (measure_mono ?_)⟩
  intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
  have hlt : Filter.limsup (fun t ↦ ENNReal.ofReal ‖Zhat (t + 1) ω - Z‖) atTop <
      ENNReal.ofReal (η + 1) :=
    hω.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  have hev_norm : ∀ᶠ t in atTop, ‖Zhat (t + 1) ω - Z‖ ≤ η + 1 := by
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with t ht
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp ht).le
  have hev_dist : ∀ᶠ t in atTop,
      ENNReal.ofReal (dist (gelbrichDomainProc hdims hZhat_psd ρ (t + 1) ω)
        (prodGelbrichBallBody hdims hZ ρ)) ≤
      ENNReal.ofReal ((∑ k : Fin m, Mk k) * Real.sqrt ‖Zhat (t + 1) ω - Z‖) := by
    filter_upwards [hev_norm] with t ht
    apply ENNReal.ofReal_le_ofReal
    have hcomp_le : ∀ k : Fin m, ‖Zhat (t + 1) ω k - Z k‖ ≤ ‖Zhat (t + 1) ω - Z‖ := fun k ↦ by
      simpa using PiLp.norm_apply_le (Zhat (t + 1) ω - Z) k
    calc dist (gelbrichDomainProc hdims hZhat_psd ρ (t + 1) ω)
            (prodGelbrichBallBody hdims hZ ρ)
        ≤ ∑ k : Fin m, dist (gelbrichBallBody (hdims k) (hZhat_psd (t + 1) ω k) (ρ k))
            (gelbrichBallBody (hdims k) (hZ k) (ρ k)) :=
          dist_prodGelbrichBallBody_le hdims (hZhat_psd (t + 1) ω) hZ ρ
      _ ≤ ∑ k : Fin m, Mk k * Real.sqrt ‖Zhat (t + 1) ω - Z‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hgh := generalGelbrichHausdorff (hdims k) (hZhat_psd (t + 1) ω k) (hZ k) (hρ k)
          have hnorm_k : ‖Zhat (t + 1) ω k‖ ≤ η + 1 + ‖Z k‖ := by
            linarith [norm_le_norm_sub_add (Zhat (t + 1) ω k) (Z k), hcomp_le k]
          have hfac : (dims k : ℝ) * ((dims k : ℝ) + 2) *
              (2 * ρ k + Real.sqrt ‖Zhat (t + 1) ω k‖ + Real.sqrt ‖Z k‖) ≤ Mk k :=
            mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_le_sqrt hnorm_k]) (by positivity)
          exact hgh.trans (mul_le_mul hfac (Real.sqrt_le_sqrt (hcomp_le k))
            (Real.sqrt_nonneg _) (hMk_nn k))
      _ = (∑ k : Fin m, Mk k) * Real.sqrt ‖Zhat (t + 1) ω - Z‖ := by rw [Finset.sum_mul]
  exact (Filter.limsup_le_limsup hev_dist).trans
    (ofReal_le_ofReal_limsup_sqrt_mul hη (Finset.sum_nonneg fun k _ ↦ hMk_nn k) hω)

/-- Corollary of `THM:convergenceOfGelbrichBalls`: for $\beta \in [0, 1)$, the Gelbrich domain
approximation process satisfies `AssumpHausdorffConv` with tolerance $M \sqrt{\eta}$. -/
theorem assumpHausdorffConv_gelbrichDomainProc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {dims : Fin m → ℕ} (hdims : ∀ k, 0 < dims k)
    {Z : CovSpace dims} (hZ : ∀ k, Z k ∈ ProperCone.psdCone (Fin (dims k)))
    {ρ : Fin m → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    {Zhat : ℕ → Ω →
      CovSpace dims} (hZhat_psd : ∀ t ω k, Zhat t ω k ∈ ProperCone.psdCone (Fin (dims k)))
    {β η : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hη : 0 ≤ η)
    (hconv : ENNReal.ofReal (1 - β) ≤
      P {ω | Filter.limsup (fun t ↦ ENNReal.ofReal ‖Zhat (t + 1) ω - Z‖) atTop ≤
        ENNReal.ofReal η}) :
    ∃ M ≥ 0, AssumpHausdorffConv P (gelbrichDomainProc hdims hZhat_psd ρ)
      (prodGelbrichBallBody hdims hZ ρ) β (M * Real.sqrt η) := by
  obtain ⟨M, hM, hP⟩ := convergenceOfGelbrichBalls hdims hZ hρ hZhat_psd hη hconv
  exact ⟨M, hM, assumpHausdorffConv_iff.mpr ⟨⟨hβ.1, hβ.2.le⟩, by positivity, hP⟩⟩

end ProductGelbrich

/-! ### 4. LQG Backward Riccati, Kalman Filter, and Objective (`EQ:objectiveFunctionLQG`) -/

section LQGObjective

section LQGRiccati
variable {n m : ℕ} (T : ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
  (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)

/-- Backward Riccati recursion $P_t$ built on `Matrix.riccatiStep`:
$P_T = Q_T$ and $P_t = \mathcal{T}_{A_t, B_t, Q_t, R_t}(P_{t+1})$ for $0 \le t < T$. -/
def lqgRiccati (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  if t < T then Matrix.riccatiStep (A t) (B t) (Q t) (R t) (lqgRiccati (t + 1)) else Q T
termination_by T - t

/-- Terminal condition `lqgRiccati T A B Q R T = Q T`. -/
@[simp] theorem lqgRiccati_terminal : lqgRiccati T A B Q R T = Q T := by rw [lqgRiccati]; simp

/-- Backward step identity `lqgRiccati T A B Q R t = riccatiStep ... (lqgRiccati ... (t + 1))`
for `t < T`. -/
theorem lqgRiccati_step {t : ℕ} (ht : t < T) :
    lqgRiccati T A B Q R t =
      Matrix.riccatiStep (A t) (B t) (Q t) (R t) (lqgRiccati T A B Q R (t + 1)) := by
  rw [lqgRiccati, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Positive semidefiniteness of the backward LQG Riccati matrices `lqgRiccati T A B Q R t`
whenever $Q_s \succeq 0$ ($s \le T$) and $R_s \succ 0$ ($s < T$). -/
theorem posSemidef_lqgRiccati (hQ : ∀ t ≤ T, (Q t).PosSemidef) (hR : ∀ t < T, (R t).PosDef) :
    ∀ t ≤ T, (lqgRiccati T A B Q R t).PosSemidef := by
  suffices h : ∀ k ≤ T, (lqgRiccati T A B Q R (T - k)).PosSemidef by
    intro t ht; simpa [Nat.sub_sub_self ht] using h (T - t) (Nat.sub_le T t)
  intro k; induction k with
  | zero => intro _; simpa using hQ T le_rfl
  | succ k ih =>
    intro hk; have hlt : T - (k + 1) < T := by omega
    rw [lqgRiccati_step T A B Q R hlt, show T - (k + 1) + 1 = T - k by omega]
    exact Matrix.posSemidef_riccatiStep (A _) (B _)
      (hQ _ (Nat.sub_le T _)) (hR _ hlt) (ih (by omega))

end LQGRiccati

section KalmanFilter
variable {n p : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (C : ℕ → Matrix (Fin p) (Fin n) ℝ)
  (Z0 : Matrix (Fin n) (Fin n) ℝ) (Zw : ℕ → Matrix (Fin n) (Fin n) ℝ)
  (Zv : ℕ → Matrix (Fin p) (Fin p) ℝ)

/-- Prior Kalman filter covariance $\Sigma_{t \mid t - 1}(Z)$, initialized at
$\Sigma_{0 \mid -1}(Z) = Z_0$ (0-indexed for $Z_1$) and updated via
$\Sigma_{t+1 \mid t}(Z) = A_t \Sigma_t(Z) A_t^\top + W_t$. -/
def kalmanPrior : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => Z0
  | t + 1 =>
    let S := kalmanPrior t
    ProbabilityTheory.kalmanTimeUpdateCov (A t) 1 (Zw t)
      (ProbabilityTheory.kalmanMeasUpdateCov (C t) (Zv t) S)

/-- Posterior Kalman filter covariance $\Sigma_t(Z)$ via canonical
`ProbabilityTheory.kalmanMeasUpdateCov`:
$\Sigma_t(Z) = \Sigma_{t \mid t-1}(Z) - \Sigma_{t \mid t-1}(Z) C_t^\top
(C_t \Sigma_{t \mid t-1}(Z) C_t^\top + V_t)^{-1} C_t \Sigma_{t \mid t-1}(Z)$. -/
def kalmanPost (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ProbabilityTheory.kalmanMeasUpdateCov (C t) (Zv t) (kalmanPrior A C Z0 Zw Zv t)

/-- Initial prior covariance $\Sigma_{0 \mid -1}(Z) = Z_0$. -/
@[simp] theorem kalmanPrior_zero : kalmanPrior A C Z0 Zw Zv 0 = Z0 := by rfl

/-- Prior covariance recursion $\Sigma_{t+1 \mid t}(Z) = A_t \Sigma_t(Z) A_t^\top + W_t$. -/
@[simp] theorem kalmanPrior_succ (t : ℕ) :
    kalmanPrior A C Z0 Zw Zv (t + 1) = A t * kalmanPost A C Z0 Zw Zv t * (A t)ᵀ + Zw t := by
  simp [kalmanPrior, kalmanPost, ProbabilityTheory.kalmanTimeUpdateCov_def]

/-- Explicit matrix formula for `kalmanPost`. -/
theorem kalmanPost_def (t : ℕ) :
    kalmanPost A C Z0 Zw Zv t =
      let S := kalmanPrior A C Z0 Zw Zv t
      S - S * (C t)ᵀ * (C t * S * (C t)ᵀ + Zv t)⁻¹ * C t * S := by
  rw [kalmanPost, ProbabilityTheory.kalmanMeasUpdateCov_eq_sub,
    ProbabilityTheory.kalmanFilterGain_def]

end KalmanFilter

/-- Extract the `n × n` state-noise covariance block at index `k ≤ T`. -/
def lqgBlockState {n p T : ℕ} (Z : CovSpace (lqgDims n p T)) (k : ℕ) (hk : k ≤ T) :
    Matrix (Fin n) (Fin n) ℝ :=
  cast (by simp [lqgDims, hk]) (Z ⟨k, by omega⟩).toMatrix

/-- Extract the `p × p` measurement-noise covariance block `Z_{T + 1 + t}` (`t < T`). -/
def lqgBlockMeas {n p T : ℕ} (Z : CovSpace (lqgDims n p T)) (t : ℕ) (ht : t < T) :
    Matrix (Fin p) (Fin p) ℝ :=
  cast (by simp [lqgDims, show ¬ T + 1 + t ≤ T by omega]) (Z ⟨T + 1 + t, by omega⟩).toMatrix

section ObjectiveDef
variable {n m p : ℕ} (T : ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
  (C : ℕ → Matrix (Fin p) (Fin n) ℝ) (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
  (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (Z : CovSpace (lqgDims n p T))

/-- `EQ:objectiveFunctionLQG`: finite-horizon LQG optimal cost
$f(Z) = \sum_{t=0}^{T-1} \mathrm{tr}((Q_t - P_t) \Sigma_t(Z)) +
\sum_{t=0}^{T} \mathrm{tr}(P_t \Sigma_{t \mid t-1}(Z))$. -/
def lqgObjective : ℝ :=
  let P := lqgRiccati T A B Q R
  let Z0 := lqgBlockState Z 0 (Nat.zero_le T)
  let Zw := fun t ↦ if h : t < T then lqgBlockState Z (t + 1) h else 0
  let Zv := fun t ↦ if h : t < T then lqgBlockMeas Z t h else 0
  ∑ t ∈ Finset.range T, ((Q t - P t) * kalmanPost A C Z0 Zw Zv t).trace +
    ∑ t ∈ Finset.range (T + 1), (P t * kalmanPrior A C Z0 Zw Zv t).trace

/-- Definitional unfolding of `lqgObjective`. -/
theorem lqgObjective_def :
    lqgObjective T A B C Q R Z =
      let P := lqgRiccati T A B Q R
      let Z0 := lqgBlockState Z 0 (Nat.zero_le T)
      let Zw := fun t ↦ if h : t < T then lqgBlockState Z (t + 1) h else 0
      let Zv := fun t ↦ if h : t < T then lqgBlockMeas Z t h else 0
      ∑ t ∈ Finset.range T, ((Q t - P t) * kalmanPost A C Z0 Zw Zv t).trace +
        ∑ t ∈ Finset.range (T + 1), (P t * kalmanPrior A C Z0 Zw Zv t).trace := by rfl

end ObjectiveDef
end LQGObjective
end Papers.arxiv_2606_03383
end
