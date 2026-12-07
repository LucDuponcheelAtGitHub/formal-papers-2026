module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Auras, Martin Burger, Samira Kabri,
Michael Moeller, Michael Schopf-Kuester, "A neural operator view on U-Nets for inverse imaging
problems", arXiv:2608.05839 (v1, 2026-08-06), https://arxiv.org/abs/2608.05839v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
public import PaperLib.Geometry.MeasureTheory.EssentialBoundary
public import Papers.arxiv_2608_05839.DifferentialLayer
public import TauCeti.Analysis.BoundedVariation.Ball
public import TauCeti.Analysis.BoundedVariation.PolarDecomposition
public import TauCeti.Analysis.BoundedVariation.Space
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness
import TauCeti.MeasureTheory.VectorMeasure.Variation.Regular
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Bounded Variation, Distributional Derivative, and Borel-Set Gauss–Green Formula

Formalization of the $BV(\Omega)$ characterization and the distributional derivative measure
$Du$ of $u = c \, \mathbf{1}_{\overline{B_{1/4}(0)}}$ in Subsection 4.1 ("Feature extraction
perspective", `main.tex:549-580`) and Example `aa_ex:jumpexample` of Auras, Burger, Kabri,
Moeller, and Schopf-Kuester, *A neural operator view on U-Nets for inverse imaging problems*
(`arXiv:2608.05839v1`):

1. **`BV(Ω)` characterization and weakly differentiable functions** (`main.tex:551-556`):
   `memBV_of_hasWeakFDerivOn`, `bvOfWeakFDerivOn`, and the distributional divergence identity
   `integral_divergenceCLM_mul_eq_neg_integral_of_hasWeakFDerivOn` (and its $C^1(\Omega)$
   specialization `memBV_of_contDiffOn`).
2. **Jump function $u = c \, \mathbf{1}_{\overline{B_{1/4}(0)}}$ on $\Omega = (-0.5, 0.5)^2$**
   (Example `aa_ex:jumpexample`, `main.tex:568-580`): `jumpDiskSet`, `jumpIndicatorFun`,
   `jumpDiskSet_subset_omegaSet`, `memBV_jumpIndicatorFun`, `jumpBV`, `jumpDistributionalDeriv`
   (finite vector-valued Radon measure $Du$), the distributional pairing identities
   (`integral_jumpIndicatorFun_fderivDivergence`, `integral_jumpIndicatorFun_divergenceCLM`,
   `integral_jumpIndicatorFun_divergenceCLM_eq_neg_polarDensity`,
   `integral_jumpIndicatorFun_divergenceCLM_eq_neg_vectorMeasure`), the exact Borel-set
   Gauss--Green formulas `jumpDistributionalDeriv_preimage_eq_gaussGreen` and
   `jumpDistributionalDeriv_preimage_eq_neg_smul_integral_sphere` (and subset versions on
   `omegaOpen`), reduced-boundary and outward-normal identifications, and vanishing interior
   gradients.

The differential-layer vs. unscaled-convolution jump analysis (`main.tex:581-596`) is
formalized in `Papers.arxiv_2608_05839.JumpBVExample`.
-/

public section

open scoped BigOperators Distributions ENNReal InnerProductSpace MeasureTheory Topology

namespace Papers.arxiv_2608_05839

/-! ### 1. Bounded Variation and Weakly Differentiable Functions on $\Omega$ -/

section WeakDerivAndBV

private lemma testFunction_eq_zero_of_notMem_omegaSet
    (φ : 𝓓(omegaOpen, EuclideanSpace ℝ (Fin 2)))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ omegaSet) :
    φ x = 0 := by
  have htsupp : tsupport (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ⊆ omegaSet := by
    simpa [coe_omegaOpen] using φ.tsupport_subset
  exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (htsupp hmem)

private lemma testFunction_divergenceCLM_eq_zero_of_notMem_omegaSet
    (φ : 𝓓(omegaOpen, EuclideanSpace ℝ (Fin 2)))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ omegaSet) :
    TestFunction.divergenceCLM φ x = 0 := by
  have htsupp :
      tsupport (TestFunction.divergenceCLM φ : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ omegaSet := by
    simpa [coe_omegaOpen] using (TestFunction.divergenceCLM φ).tsupport_subset
  exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (htsupp hmem)

/-- Every integrable function on $\Omega = (-0.5, 0.5)^2$ whose weak Fréchet derivative $U$ is
integrable on $\Omega$ belongs to `TauCeti.MemBV MeasureTheory.volume omegaOpen`. -/
theorem memBV_of_hasWeakFDerivOn {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hu : TauCeti.HasWeakFDerivOn MeasureTheory.volume omegaOpen u U)
    (hu_int : MeasureTheory.IntegrableOn u omegaOpen MeasureTheory.volume)
    (hU_int : MeasureTheory.IntegrableOn U omegaOpen MeasureTheory.volume) :
    TauCeti.MemBV MeasureTheory.volume omegaOpen u :=
  TauCeti.memBV_iff.mpr ⟨hu_int, hu.totalVariationOn_lt_top_iff_integrableOn.mpr hU_int⟩

/-- Canonical `TauCeti.BV` element associated with a weakly differentiable function on $\Omega$
with integrable value and weak derivative. -/
noncomputable def bvOfWeakFDerivOn {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hu : TauCeti.HasWeakFDerivOn MeasureTheory.volume omegaOpen u U)
    (hu_int : MeasureTheory.IntegrableOn u omegaOpen MeasureTheory.volume)
    (hU_int : MeasureTheory.IntegrableOn U omegaOpen MeasureTheory.volume) :
    TauCeti.BV MeasureTheory.volume omegaOpen :=
  TauCeti.BV.ofFunction u (memBV_of_hasWeakFDerivOn hu hu_int hU_int)

theorem bvOfWeakFDerivOn_def {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hu : TauCeti.HasWeakFDerivOn MeasureTheory.volume omegaOpen u U)
    (hu_int : MeasureTheory.IntegrableOn u omegaOpen MeasureTheory.volume)
    (hU_int : MeasureTheory.IntegrableOn U omegaOpen MeasureTheory.volume) :
    bvOfWeakFDerivOn hu hu_int hU_int =
      TauCeti.BV.ofFunction u (memBV_of_hasWeakFDerivOn hu hu_int hU_int) := by
  rfl

/-- Integration by parts on $\Omega = (-0.5, 0.5)^2$ for weakly differentiable functions:
$\int_\Omega u\,\mathrm{div}\,\phi\,dx = -\int_\Omega U(x)(\phi(x))\,dx$ for every test vector
field $\phi \in \mathcal{D}(\Omega, \mathbb{R}^2)$. -/
theorem integral_divergenceCLM_mul_eq_neg_integral_of_hasWeakFDerivOn
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hu : TauCeti.HasWeakFDerivOn MeasureTheory.volume omegaOpen u U)
    (φ : 𝓓(omegaOpen, EuclideanSpace ℝ (Fin 2))) :
    ∫ x in omegaSet, TestFunction.divergenceCLM φ x * u x =
      - ∫ x in omegaSet, U x (φ x) := by
  have h1 :
      omegaSet.indicator (fun x ↦ TestFunction.divergenceCLM φ x * u x) =
        fun x ↦ TestFunction.divergenceCLM φ x * u x := by
    ext x
    by_cases hx : x ∈ omegaSet
    · simp [hx]
    · simp [hx, testFunction_divergenceCLM_eq_zero_of_notMem_omegaSet φ hx]
  have h2 : omegaSet.indicator (fun x ↦ U x (φ x)) = fun x ↦ U x (φ x) := by
    ext x
    by_cases hx : x ∈ omegaSet
    · simp [hx]
    · simp [hx, testFunction_eq_zero_of_notMem_omegaSet φ hx]
  rw [← MeasureTheory.integral_indicator isOpen_omegaSet.measurableSet, h1,
    ← MeasureTheory.integral_indicator isOpen_omegaSet.measurableSet, h2]
  simpa only [smul_eq_mul] using hu.integral_divergenceCLM_smul_eq_neg_integral φ

/-- Every $C^1(\Omega)$ function with integrable value and gradient on $\Omega$ belongs to
`TauCeti.MemBV MeasureTheory.volume omegaOpen`. -/
theorem memBV_of_contDiffOn {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiffOn ℝ 1 u omegaOpen)
    (hu_int : MeasureTheory.IntegrableOn u omegaOpen MeasureTheory.volume)
    (hgrad_int : MeasureTheory.IntegrableOn (gradient u) omegaOpen MeasureTheory.volume) :
    TauCeti.MemBV MeasureTheory.volume omegaOpen u := by
  have hw : TauCeti.HasWeakFDerivOn MeasureTheory.volume omegaOpen u
      (fun x ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (gradient u x)) :=
    TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hu
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := innerSL ℝ
  have hU_int : MeasureTheory.IntegrableOn
      (fun x ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (gradient u x))
      omegaOpen MeasureTheory.volume :=
    L.integrable_comp hgrad_int
  exact memBV_of_hasWeakFDerivOn hw hu_int hU_int

end WeakDerivAndBV

/-! ### 2. Jump Indicator Function on $\overline{B_{1/4}(0)} \subseteq \Omega$ -/

section JumpDiskFunction

/-- The closed disk $\overline{B_{1/4}(0)} \subseteq \mathbb{R}^2$ from Example
`aa_ex:jumpexample`. -/
noncomputable def jumpDiskSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)

theorem jumpDiskSet_def :
    jumpDiskSet = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) := by
  rfl

@[simp, grind =] theorem mem_jumpDiskSet {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ jumpDiskSet ↔ ‖x‖ ≤ 1 / 4 := by
  simp [jumpDiskSet]

theorem isCompact_jumpDiskSet : IsCompact jumpDiskSet :=
  isCompact_closedBall _ _

theorem isClosed_jumpDiskSet : IsClosed jumpDiskSet :=
  Metric.isClosed_closedBall

theorem measurableSet_jumpDiskSet : MeasurableSet jumpDiskSet :=
  Metric.isClosed_closedBall.measurableSet

/-- The piecewise constant jump function $u(x) = c\,\mathbf{1}_{\overline{B_{1/4}(0)}}(x)$ from
Example `aa_ex:jumpexample`. -/
noncomputable def jumpIndicatorFun (c : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  jumpDiskSet.indicator (fun _ ↦ c)

theorem jumpIndicatorFun_def (c : ℝ) :
    jumpIndicatorFun c = jumpDiskSet.indicator (fun _ ↦ c) := by
  rfl

@[simp, grind =] theorem jumpIndicatorFun_apply (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    jumpIndicatorFun c x = jumpDiskSet.indicator (fun _ ↦ c) x := by
  rfl

theorem jumpIndicatorFun_of_mem (c : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ jumpDiskSet) :
    jumpIndicatorFun c x = c :=
  Set.indicator_of_mem hx _

theorem jumpIndicatorFun_of_notMem (c : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ jumpDiskSet) :
    jumpIndicatorFun c x = 0 :=
  Set.indicator_of_notMem hx _

theorem jumpIndicatorFun_smul_one (c : ℝ) :
    jumpIndicatorFun c = c • jumpDiskSet.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  ext x
  by_cases hx : x ∈ jumpDiskSet <;> simp [hx]

/-- The closed disk $\overline{B_{1/4}(0)}$ lies strictly inside $\Omega = (-0.5, 0.5)^2$. -/
theorem jumpDiskSet_subset_omegaSet :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) ⊆ omegaSet := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rw [mem_omegaSet]
  refine ⟨?_, ?_⟩
  · have h0 : |x 0| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2)
    rw [Set.mem_Ioo]
    exact ⟨by linarith [abs_le.mp (h0.trans hx)], by linarith [abs_le.mp (h0.trans hx)]⟩
  · have h1 : |x 1| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (1 : Fin 2)
    rw [Set.mem_Ioo]
    exact ⟨by linarith [abs_le.mp (h1.trans hx)], by linarith [abs_le.mp (h1.trans hx)]⟩

/-- `jumpIndicatorFun c` is Lebesgue-integrable on $\Omega = (-0.5, 0.5)^2$. -/
theorem integrableOn_jumpIndicatorFun (c : ℝ) :
    MeasureTheory.IntegrableOn (jumpIndicatorFun c) omegaOpen MeasureTheory.volume := by
  have hcomp : MeasureTheory.IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c)
      jumpDiskSet (MeasureTheory.volume.restrict Set.univ) := by
    rw [MeasureTheory.Measure.restrict_univ]
    exact MeasureTheory.integrableOn_const (hs := isCompact_jumpDiskSet.measure_lt_top.ne)
  have huniv : MeasureTheory.Integrable (jumpIndicatorFun c) MeasureTheory.volume :=
    MeasureTheory.integrableOn_univ.mp
      ((MeasureTheory.integrable_indicator_iff measurableSet_jumpDiskSet).mpr hcomp)
  exact huniv.integrableOn

/-- The perimeter of $\overline{B_{1/4}(0)}$ in $\Omega = (-0.5, 0.5)^2$ is finite. -/
theorem perimeter_omegaOpen_jumpDiskSet_lt_top :
    TauCeti.perimeter MeasureTheory.volume omegaOpen jumpDiskSet < ∞ := by
  have hle : TauCeti.perimeter MeasureTheory.volume omegaOpen jumpDiskSet ≤
      TauCeti.perimeter MeasureTheory.volume ⊤ jumpDiskSet :=
    TauCeti.perimeter_mono le_top
  refine lt_of_le_of_lt hle ?_
  rw [jumpDiskSet_def, TauCeti.perimeter_closedBall (by norm_num : (0 : ℝ) < 1 / 4)]
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top) ?_
  · exact (ENNReal.natCast_ne_top _).lt_top
  · exact lt_of_le_of_lt (MeasureTheory.measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).measure_lt_top

/-- **Example `aa_ex:jumpexample` (`BV(Ω)` membership)**: for every $c \in \mathbb{R}$,
$u = c\,\mathbf{1}_{\overline{B_{1/4}(0)}}$ belongs to
`TauCeti.MemBV MeasureTheory.volume omegaOpen`. -/
theorem memBV_jumpIndicatorFun (c : ℝ) :
    TauCeti.MemBV MeasureTheory.volume omegaOpen (jumpIndicatorFun c) := by
  refine TauCeti.memBV_iff.mpr ⟨integrableOn_jumpIndicatorFun c, ?_⟩
  rw [jumpIndicatorFun_smul_one, TauCeti.totalVariationOn_smul, ← TauCeti.perimeter_def]
  exact ENNReal.mul_lt_top eNorm_lt_top perimeter_omegaOpen_jumpDiskSet_lt_top

/-- Canonical `TauCeti.BV` element for $u = c\,\mathbf{1}_{\overline{B_{1/4}(0)}}$ on $\Omega$. -/
noncomputable def jumpBV (c : ℝ) : TauCeti.BV MeasureTheory.volume omegaOpen :=
  TauCeti.BV.ofFunction (jumpIndicatorFun c) (memBV_jumpIndicatorFun c)

theorem jumpBV_def (c : ℝ) :
    jumpBV c = TauCeti.BV.ofFunction (jumpIndicatorFun c) (memBV_jumpIndicatorFun c) := by
  rfl

/-- On $B_{1/4}(0)$, `jumpIndicatorFun c` has zero Fréchet derivative. -/
theorem fderiv_jumpIndicatorFun_eq_zero_of_mem_ball (c : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) :
    fderiv ℝ (jumpIndicatorFun c) x = 0 := by
  have hev : jumpIndicatorFun c =ᶠ[𝓝 x] fun _ ↦ c := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact jumpIndicatorFun_of_mem c (Metric.ball_subset_closedBall hy)
  rw [hev.fderiv_eq, fderiv_const_apply]

/-- On $\Omega \setminus \overline{B_{1/4}(0)}$, `jumpIndicatorFun c` has zero Fréchet derivative.
-/
theorem fderiv_jumpIndicatorFun_eq_zero_of_notMem_closedBall (c : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) :
    fderiv ℝ (jumpIndicatorFun c) x = 0 := by
  have hev : jumpIndicatorFun c =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    exact jumpIndicatorFun_of_notMem c hy
  rw [hev.fderiv_eq, fderiv_const_apply]

/-- Reduced-boundary identification for Example `aa_ex:jumpexample`: the reduced boundary of
$\overline{B_{1/4}(0)}$ is the circle $\partial B_{1/4}(0) = \mathrm{sphere}(0, 1/4)$. -/
theorem reducedBoundary_jumpDiskSet :
    TauCeti.reducedBoundary MeasureTheory.volume
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) jumpDiskSet =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  rw [jumpDiskSet_def]
  exact TauCeti.reducedBoundary_closedBall (by omega) 0 (by norm_num)

/-- Outward unit normal identification on $\partial B_{1/4}(0)$: at $x \in \mathrm{sphere}(0, 1/4)$,
the geometric measure-theoretic outward normal equals $(1/4)^{-1} x = x / \|x\|$. -/
theorem outerNormal_jumpDisk_eq_of_mem_sphere
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) :
    TauCeti.outerNormal MeasureTheory.volume
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) x =
      (1 / 4 : ℝ)⁻¹ • x := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  rw [TauCeti.outerNormal_ball_eq_of_mem_sphere (by omega) (by norm_num) hx, sub_zero]

private lemma volume_sphere_two_eq_zero (r : ℝ) :
    MeasureTheory.volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r) = 0 :=
  MeasureTheory.volume.addHaar_sphere 0 r

/-- **Example `aa_ex:jumpexample` (Gauss--Green distributional derivative on $\Omega$)**:
for any $c \in \mathbb{R}$ and any $C^1$ vector field $F : \mathbb{R}^2 \to \mathbb{R}^2$,
$\int_\Omega u\,\mathrm{div}\,F\,dx = c \int_{\partial B_{1/4}(0)} \langle F(x), (1/4)^{-1} x
\rangle\,d\mathcal{H}^1(x)$. -/
theorem integral_jumpIndicatorFun_fderivDivergence (c : ℝ)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiff ℝ 1 F) :
    ∫ x in omegaSet, jumpIndicatorFun c x * MeasureTheory.fderivDivergence F x =
      c * ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
        ⟪F x, (1 / 4 : ℝ)⁻¹ • x⟫_ℝ
          ∂(μHE[1] : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))) := by
  have hprod :
      (fun x ↦ jumpIndicatorFun c x * MeasureTheory.fderivDivergence F x) =
        jumpDiskSet.indicator (fun x ↦ c * MeasureTheory.fderivDivergence F x) := by
    ext x
    by_cases hx : x ∈ jumpDiskSet <;> simp [jumpIndicatorFun_apply, hx]
  have hinter : omegaSet ∩ jumpDiskSet = jumpDiskSet :=
    Set.inter_eq_right.mpr jumpDiskSet_subset_omegaSet
  rw [hprod, MeasureTheory.setIntegral_indicator measurableSet_jumpDiskSet, hinter,
    MeasureTheory.integral_const_mul]
  congr 1
  have hae : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) :
      Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[MeasureTheory.volume]
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) := by
    rw [← Metric.ball_union_sphere]
    exact MeasureTheory.union_ae_eq_left_of_ae_eq_empty
      (MeasureTheory.ae_eq_empty.mpr (volume_sphere_two_eq_zero (1 / 4)))
  rw [jumpDiskSet_def, MeasureTheory.setIntegral_congr_set hae]
  have hdiv_cont : Continuous (MeasureTheory.fderivDivergence F) := by
    rw [MeasureTheory.fderivDivergence_def]
    simp only [Fin.sum_univ_two]
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    have hcomp0 : ContDiff ℝ 1 (fun y ↦ p0 (F y)) := p0.contDiff.comp hF
    have hcomp1 : ContDiff ℝ 1 (fun y ↦ p1 (F y)) := p1.contDiff.comp hF
    exact ((hcomp0.continuous_fderiv (by decide)).clm_apply continuous_const).add
      ((hcomp1.continuous_fderiv (by decide)).clm_apply continuous_const)
  have hdiv_int :
      MeasureTheory.IntegrableOn (MeasureTheory.fderivDivergence F)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) MeasureTheory.volume :=
    (hdiv_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4))).mono_set
      Metric.ball_subset_closedBall
  have hgg := PaperLib.MeasureTheory.integral_fderivDivergence_ball_eq_sphere
    (n := 2) (by omega) 0 (by norm_num : (0 : ℝ) < 1 / 4)
    hF.continuous.continuousOn hF.contDiffOn hdiv_int
  rw [hgg]
  refine MeasureTheory.setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun x hx ↦ ?_
  have hxnorm : ‖x - 0‖ = 1 / 4 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hx
  rw [hxnorm, sub_zero]

private lemma testFunction_divergenceCLM_eq_fderivDivergence
    (φ : 𝓓(omegaOpen, EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    TestFunction.divergenceCLM φ x =
      MeasureTheory.fderivDivergence
        (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [TestFunction.divergenceCLM_apply_eq_sum b, MeasureTheory.fderivDivergence_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hd : DifferentiableAt ℝ (fun y ↦ pj (φ y)) x :=
    pj.differentiableAt.comp x ((φ.contDiff.differentiable (by simp)) x)
  have hbrepr : (fun y ↦ b.repr (φ y) j) = fun y ↦ pj (φ y) := by
    ext y
    simp [b, pj]
  have hbj : b j = EuclideanSpace.single j 1 := by
    simp [b]
  rw [hbrepr, hbj, hd.lineDeriv_eq_fderiv]
  rfl

/-- Test-function form of `integral_jumpIndicatorFun_fderivDivergence`: for any test vector field
$\phi \in \mathcal{D}(\Omega, \mathbb{R}^2)$,
$\int_\Omega u\,\mathrm{div}\,\phi\,dx = c \int_{\partial B_{1/4}(0)} \langle \phi(x), (1/4)^{-1} x
\rangle\,d\mathcal{H}^1(x)$. -/
theorem integral_jumpIndicatorFun_divergenceCLM (c : ℝ)
    (φ : 𝓓(omegaOpen, EuclideanSpace ℝ (Fin 2))) :
    ∫ x in omegaSet, jumpIndicatorFun c x * TestFunction.divergenceCLM φ x =
      c * ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
        ⟪φ x, (1 / 4 : ℝ)⁻¹ • x⟫_ℝ
          ∂(μHE[1] : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))) := by
  have hcongr :
      Set.EqOn
        (fun x ↦ jumpIndicatorFun c x * TestFunction.divergenceCLM φ x)
        (fun x ↦ jumpIndicatorFun c x *
          MeasureTheory.fderivDivergence
            (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x)
        omegaSet := fun x _ ↦ by
    dsimp only
    rw [testFunction_divergenceCLM_eq_fderivDivergence]
  rw [MeasureTheory.setIntegral_congr_fun isOpen_omegaSet.measurableSet hcongr]
  exact integral_jumpIndicatorFun_fderivDivergence c (φ.contDiff.of_le (by simp))

private lemma locallyIntegrableOn_jumpIndicatorFun (c : ℝ) :
    MeasureTheory.LocallyIntegrableOn (jumpIndicatorFun c) omegaOpen MeasureTheory.volume :=
  (integrableOn_jumpIndicatorFun c).locallyIntegrableOn

private lemma exists_totalVariationOn_ne_top_jumpIndicatorFun (c : ℝ) :
    ∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K → K ⊆ omegaOpen →
      ∃ U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)),
        K ⊆ (U : Set (EuclideanSpace ℝ (Fin 2))) ∧
        TauCeti.totalVariationOn MeasureTheory.volume U (jumpIndicatorFun c) ≠ ∞ :=
  fun _ _ hKΩ ↦ ⟨omegaOpen, hKΩ, (memBV_jumpIndicatorFun c).totalVariationOn_lt_top.ne⟩

private lemma exists_norm_le_of_hasCompactSupport {E F : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] {f : E → F} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left _ _)
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- On the open ball $B_{1/4}(0)$, the gradient of `jumpIndicatorFun c` vanishes everywhere. -/
theorem gradient_jumpIndicatorFun_eq_zero_of_mem_ball (c : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) :
    gradient (jumpIndicatorFun c) x = 0 := by
  rw [gradient, fderiv_jumpIndicatorFun_eq_zero_of_mem_ball c hx, map_zero]

/-- The distributional derivative $Du$ of $u = c\,\mathbf{1}_{\overline{B_{1/4}(0)}}$ on
$\Omega = (-0.5, 0.5)^2$ as a vector-valued measure (`main.tex` lines 551–554, 576–580), defined
via its polar decomposition $Du = \sigma_u |Du|$. -/
noncomputable def jumpDistributionalDeriv (c : ℝ) :
    MeasureTheory.VectorMeasure omegaOpen (EuclideanSpace ℝ (Fin 2)) :=
  (TauCeti.variationMeasure MeasureTheory.volume omegaOpen (jumpIndicatorFun c)).withDensityᵥ
    (TauCeti.polarDensity MeasureTheory.volume omegaOpen (jumpIndicatorFun c))

theorem jumpDistributionalDeriv_def (c : ℝ) :
    jumpDistributionalDeriv c =
      (TauCeti.variationMeasure MeasureTheory.volume omegaOpen
        (jumpIndicatorFun c)).withDensityᵥ
        (TauCeti.polarDensity MeasureTheory.volume omegaOpen (jumpIndicatorFun c)) := by
  rfl

private lemma isFiniteMeasure_variationMeasure_jumpIndicatorFun (c : ℝ) :
    MeasureTheory.IsFiniteMeasure
      (TauCeti.variationMeasure MeasureTheory.volume omegaOpen (jumpIndicatorFun c)) := by
  refine ⟨?_⟩
  rw [TauCeti.variationMeasure_univ (locallyIntegrableOn_jumpIndicatorFun c)
    (exists_totalVariationOn_ne_top_jumpIndicatorFun c)]
  exact (memBV_jumpIndicatorFun c).totalVariationOn_lt_top

private lemma integrable_polarDensity_jumpIndicatorFun (c : ℝ) :
    MeasureTheory.Integrable
      (TauCeti.polarDensity MeasureTheory.volume omegaOpen (jumpIndicatorFun c))
      (TauCeti.variationMeasure MeasureTheory.volume omegaOpen (jumpIndicatorFun c)) := by
  have : MeasureTheory.IsFiniteMeasure
      (TauCeti.variationMeasure MeasureTheory.volume omegaOpen (jumpIndicatorFun c)) :=
    isFiniteMeasure_variationMeasure_jumpIndicatorFun c
  refine MeasureTheory.Integrable.of_bound
    TauCeti.measurable_polarDensity.aestronglyMeasurable 1 ?_
  filter_upwards [TauCeti.ae_norm_polarDensity_eq_one (locallyIntegrableOn_jumpIndicatorFun c)
    (exists_totalVariationOn_ne_top_jumpIndicatorFun c)] with x hx
  exact hx.le

/-- The variation measure $|Du|$ of `jumpDistributionalDeriv c` equals
`TauCeti.variationMeasure MeasureTheory.volume omegaOpen (jumpIndicatorFun c)`. -/
theorem variation_jumpDistributionalDeriv (c : ℝ) :
    (jumpDistributionalDeriv c).variation =
      TauCeti.variationMeasure MeasureTheory.volume omegaOpen (jumpIndicatorFun c) := by
  rw [jumpDistributionalDeriv_def,
    MeasureTheory.Measure.variation_withDensityᵥ (integrable_polarDensity_jumpIndicatorFun c)]
  have hae :
      (fun x : omegaOpen ↦
        ‖TauCeti.polarDensity MeasureTheory.volume omegaOpen (jumpIndicatorFun c) x‖ₑ) =ᵐ[
          TauCeti.variationMeasure MeasureTheory.volume omegaOpen (jumpIndicatorFun c)]
        (1 : omegaOpen → ℝ≥0∞) := by
    filter_upwards [TauCeti.ae_norm_polarDensity_eq_one (locallyIntegrableOn_jumpIndicatorFun c)
      (exists_totalVariationOn_ne_top_jumpIndicatorFun c)] with x hx
    rw [Pi.one_apply, ← ofReal_norm, hx, ENNReal.ofReal_one]
  rw [MeasureTheory.withDensity_congr_ae hae, MeasureTheory.withDensity_one]

/-- `jumpDistributionalDeriv c` has finite total variation on $\Omega$. -/
theorem isFiniteMeasure_variation_jumpDistributionalDeriv (c : ℝ) :
    MeasureTheory.IsFiniteMeasure (jumpDistributionalDeriv c).variation := by
  rw [variation_jumpDistributionalDeriv]
  exact isFiniteMeasure_variationMeasure_jumpIndicatorFun c

/-- `jumpDistributionalDeriv c` has regular variation on $\Omega$, so it is a finite
vector-valued Radon measure (`main.tex` line 551). -/
theorem regular_variation_jumpDistributionalDeriv (c : ℝ) :
    (jumpDistributionalDeriv c).variation.Regular := by
  rw [variation_jumpDistributionalDeriv]
  infer_instance

/-- Polar-decomposition distributional pairing (`main.tex` line 553): for any test vector field
$\phi \in \mathcal{D}(\Omega, \mathbb{R}^2)$,
$\int_\Omega u\,\mathrm{div}\,\phi\,dx = -\int_\Omega \langle \phi, \sigma_u \rangle\,d|Du|$. -/
theorem integral_jumpIndicatorFun_divergenceCLM_eq_neg_polarDensity (c : ℝ)
    (φ : 𝓓(omegaOpen, EuclideanSpace ℝ (Fin 2))) :
    ∫ x in omegaSet, jumpIndicatorFun c x * TestFunction.divergenceCLM φ x =
      -∫ x : omegaOpen,
        ⟪φ x, TauCeti.polarDensity MeasureTheory.volume omegaOpen (jumpIndicatorFun c) x⟫_ℝ
        ∂TauCeti.variationMeasure MeasureTheory.volume omegaOpen (jumpIndicatorFun c) := by
  have h1 :
      (fun x ↦ jumpIndicatorFun c x * TestFunction.divergenceCLM φ x) =
        fun x ↦ TestFunction.divergenceCLM φ x * jumpIndicatorFun c x := by
    ext x; ring
  have h2 :
      omegaSet.indicator (fun x ↦ TestFunction.divergenceCLM φ x * jumpIndicatorFun c x) =
        fun x ↦ TestFunction.divergenceCLM φ x * jumpIndicatorFun c x := by
    ext x
    by_cases hx : x ∈ omegaSet
    · simp [hx]
    · simp [hx, testFunction_divergenceCLM_eq_zero_of_notMem_omegaSet φ hx]
  rw [h1, ← MeasureTheory.integral_indicator isOpen_omegaSet.measurableSet, h2]
  exact TauCeti.integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity
    (locallyIntegrableOn_jumpIndicatorFun c)
    (exists_totalVariationOn_ne_top_jumpIndicatorFun c) φ

/-- Vector-measure distributional pairing (`main.tex` line 553): for any test vector field
$\phi \in \mathcal{D}(\Omega, \mathbb{R}^2)$,
$\int_\Omega u\,\mathrm{div}\,\phi\,dx = -\int_\Omega \langle \phi, dDu \rangle$. -/
theorem integral_jumpIndicatorFun_divergenceCLM_eq_neg_vectorMeasure (c : ℝ)
    (φ : 𝓓(omegaOpen, EuclideanSpace ℝ (Fin 2))) :
    ∫ x in omegaSet, jumpIndicatorFun c x * TestFunction.divergenceCLM φ x =
      -∫ᵛ x : omegaOpen, φ x ∂[innerSL ℝ; jumpDistributionalDeriv c] := by
  rw [integral_jumpIndicatorFun_divergenceCLM_eq_neg_polarDensity]
  congr 1
  have : MeasureTheory.IsFiniteMeasure
      (TauCeti.variationMeasure MeasureTheory.volume omegaOpen (jumpIndicatorFun c)) :=
    isFiniteMeasure_variationMeasure_jumpIndicatorFun c
  obtain ⟨C, _, hC⟩ := exists_norm_le_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  have hφ_int : (jumpDistributionalDeriv c).Integrable (fun x : omegaOpen ↦ φ x) := by
    rw [MeasureTheory.VectorMeasure.Integrable, variation_jumpDistributionalDeriv]
    exact MeasureTheory.Integrable.of_bound
      (φ.continuous.comp continuous_subtype_val).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x ↦ hC x)
  rw [jumpDistributionalDeriv_def,
    MeasureTheory.VectorMeasure.integral_withDensityᵥ (innerSL ℝ)
      (integrable_polarDensity_jumpIndicatorFun c) hφ_int]
  rfl

private lemma isFiniteMeasure_restrict_sphere :
    MeasureTheory.IsFiniteMeasure
      ((μHE[1] : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))).restrict
        (Metric.sphere 0 (1 / 4))) := by
  have hD := PaperLib.MeasureTheory.isGaussGreenBoundaryDomain_ball (n := 2) (by omega)
    (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num : (0 : ℝ) < 1 / 4)
  rw [MeasureTheory.isGaussGreenBoundaryDomain_iff] at hD
  have hfin := hD.2.2.2.1
  rw [PaperLib.MeasureTheory.ballGaussGreenBundle_boundaryMeasure,
    frontier_ball 0 (by norm_num : (1 / 4 : ℝ) ≠ 0)] at hfin
  simpa using hfin

private noncomputable def jumpSphereMeasure : MeasureTheory.Measure omegaOpen :=
  ((μHE[1] : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))).restrict
    (Metric.sphere 0 (1 / 4))).comap ((↑) : omegaOpen → EuclideanSpace ℝ (Fin 2))

private lemma isFiniteMeasure_jumpSphereMeasure :
    MeasureTheory.IsFiniteMeasure jumpSphereMeasure := by
  have : MeasureTheory.IsFiniteMeasure
      ((μHE[1] : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))).restrict
        (Metric.sphere 0 (1 / 4))) := isFiniteMeasure_restrict_sphere
  refine ⟨?_⟩
  rw [jumpSphereMeasure,
    MeasureTheory.Measure.comap_apply ((↑) : omegaOpen → EuclideanSpace ℝ (Fin 2))
      Subtype.coe_injective (fun _ hs ↦ omegaOpen.isOpen.measurableSet.subtype_image hs)
      ((μHE[1] : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))).restrict
        (Metric.sphere 0 (1 / 4)))
      MeasurableSet.univ]
  exact lt_of_le_of_lt (MeasureTheory.measure_mono (Set.subset_univ _))
    (MeasureTheory.measure_lt_top _ _)

private lemma regular_jumpSphereMeasure : jumpSphereMeasure.Regular := by
  have : MeasureTheory.IsFiniteMeasure
      ((μHE[1] : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))).restrict
        (Metric.sphere 0 (1 / 4))) := isFiniteMeasure_restrict_sphere
  exact MeasureTheory.Measure.Regular.comap' _ omegaOpen.isOpen.isOpenEmbedding_subtypeVal

private noncomputable def jumpSphereDensity (c : ℝ) (x : omegaOpen) :
    EuclideanSpace ℝ (Fin 2) :=
  (-c) • (‖(x : EuclideanSpace ℝ (Fin 2))‖⁻¹ • (x : EuclideanSpace ℝ (Fin 2)))

private lemma norm_jumpSphereDensity_le (c : ℝ) (x : omegaOpen) :
    ‖jumpSphereDensity c x‖ ≤ |c| := by
  rw [jumpSphereDensity, norm_smul, Real.norm_eq_abs, abs_neg]
  by_cases hx : (x : EuclideanSpace ℝ (Fin 2)) = 0
  · simp [hx]
  · have hu : ‖‖(x : EuclideanSpace ℝ (Fin 2))‖⁻¹ • (x : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    rw [hu, mul_one]

private lemma integrable_jumpSphereDensity (c : ℝ) :
    MeasureTheory.Integrable (jumpSphereDensity c) jumpSphereMeasure := by
  have : MeasureTheory.IsFiniteMeasure jumpSphereMeasure := isFiniteMeasure_jumpSphereMeasure
  have hm : Measurable (jumpSphereDensity c) := by
    have hcoe : Measurable ((↑) : omegaOpen → EuclideanSpace ℝ (Fin 2)) :=
      continuous_subtype_val.measurable
    have hunit : Measurable (fun x : omegaOpen ↦
        ‖(x : EuclideanSpace ℝ (Fin 2))‖⁻¹ • (x : EuclideanSpace ℝ (Fin 2))) :=
      Measurable.smul (hcoe.norm.inv) hcoe
    exact Measurable.const_smul hunit (-c)
  exact MeasureTheory.Integrable.of_bound hm.aestronglyMeasurable |c|
    (Filter.Eventually.of_forall (norm_jumpSphereDensity_le c))

private noncomputable def jumpSphereVectorMeasure (c : ℝ) :
    MeasureTheory.VectorMeasure omegaOpen (EuclideanSpace ℝ (Fin 2)) :=
  jumpSphereMeasure.withDensityᵥ (jumpSphereDensity c)

private lemma map_jumpSphereMeasure :
    jumpSphereMeasure.map ((↑) : omegaOpen → EuclideanSpace ℝ (Fin 2)) =
      (μHE[1] : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))).restrict
        (Metric.sphere 0 (1 / 4)) := by
  have hsub : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) ⊆ omegaOpen :=
    Metric.sphere_subset_closedBall.trans
      (jumpDiskSet_subset_omegaSet.trans (le_of_eq coe_omegaOpen.symm))
  ext s hs
  rw [MeasureTheory.Measure.map_apply measurable_subtype_coe hs, jumpSphereMeasure,
    MeasureTheory.Measure.comap_apply ((↑) : omegaOpen → EuclideanSpace ℝ (Fin 2))
      Subtype.coe_injective (fun _ ht ↦ omegaOpen.isOpen.measurableSet.subtype_image ht)
      ((μHE[1] : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))).restrict
        (Metric.sphere 0 (1 / 4)))
      (hs.preimage measurable_subtype_coe),
    Set.image_preimage_eq_inter_range, Subtype.range_coe, coe_omegaOpen,
    MeasureTheory.Measure.restrict_apply hs,
    MeasureTheory.Measure.restrict_apply (hs.inter isOpen_omegaSet.measurableSet),
    Set.inter_assoc]
  rw [coe_omegaOpen] at hsub
  rw [Set.inter_eq_right.mpr hsub]

private lemma integral_inner_polarDensity_eq_integral_inner_jumpSphere (c : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : Continuous f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ omegaOpen) :
    ∫ x : omegaOpen,
      ⟪f x, TauCeti.polarDensity MeasureTheory.volume omegaOpen (jumpIndicatorFun c) x⟫_ℝ
      ∂TauCeti.variationMeasure MeasureTheory.volume omegaOpen (jumpIndicatorFun c) =
    ∫ x : omegaOpen, ⟪f x, jumpSphereDensity c x⟫_ℝ ∂jumpSphereMeasure := by
  have hfin1 := isFiniteMeasure_variationMeasure_jumpIndicatorFun c
  have hfin2 := isFiniteMeasure_jumpSphereMeasure
  have hfin3 := isFiniteMeasure_restrict_sphere
  have htest : ∀ φ : 𝓓(omegaOpen, EuclideanSpace ℝ (Fin 2)),
      ∫ x : omegaOpen,
        ⟪φ x, TauCeti.polarDensity MeasureTheory.volume omegaOpen (jumpIndicatorFun c) x⟫_ℝ
        ∂TauCeti.variationMeasure MeasureTheory.volume omegaOpen (jumpIndicatorFun c) =
      ∫ x : omegaOpen, ⟪φ x, jumpSphereDensity c x⟫_ℝ ∂jumpSphereMeasure := by
    intro φ
    have h1 := integral_jumpIndicatorFun_divergenceCLM_eq_neg_polarDensity c φ
    rw [integral_jumpIndicatorFun_divergenceCLM c φ] at h1
    have h3 :
        ∫ x : omegaOpen,
          ⟪φ x, TauCeti.polarDensity MeasureTheory.volume omegaOpen (jumpIndicatorFun c) x⟫_ℝ
          ∂TauCeti.variationMeasure MeasureTheory.volume omegaOpen (jumpIndicatorFun c) =
        (-c) * ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
          ⟪φ x, (1 / 4 : ℝ)⁻¹ • x⟫_ℝ
            ∂(μHE[1] : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))) := by linarith
    rw [h3, ← MeasureTheory.integral_const_mul]
    have hcongr :
        Set.EqOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (-c) * ⟪φ x, (1 / 4 : ℝ)⁻¹ • x⟫_ℝ)
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪φ x, (-c) • (‖x‖⁻¹ • x)⟫_ℝ)
          (Metric.sphere 0 (1 / 4)) := by
      intro x hx
      dsimp only
      have hxnorm : ‖x‖ = 1 / 4 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
      rw [hxnorm, inner_smul_right, inner_smul_right, inner_smul_right]
    rw [MeasureTheory.setIntegral_congr_fun Metric.isClosed_sphere.measurableSet hcongr]
    have hmeas : MeasureTheory.AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪φ x, (-c) • (‖x‖⁻¹ • x)⟫_ℝ)
        (jumpSphereMeasure.map ((↑) : omegaOpen → EuclideanSpace ℝ (Fin 2))) :=
      (continuous_inner.measurable.comp
        (φ.continuous.measurable.prodMk
          (Measurable.const_smul (Measurable.smul measurable_norm.inv measurable_id)
            (-c)))).aestronglyMeasurable
    rw [← map_jumpSphereMeasure,
      MeasureTheory.integral_map continuous_subtype_val.aemeasurable hmeas]
    rfl
  obtain ⟨δ, hδ, hδΩ⟩ := hc.isCompact.exists_cthickening_subset_open omegaOpen.isOpen hs
  set K := Metric.cthickening δ (tsupport f)
  have hK : IsCompact K := hc.isCompact.cthickening
  set C : ℝ :=
    (TauCeti.variationMeasure MeasureTheory.volume omegaOpen (jumpIndicatorFun c)).real
      (((↑) : omegaOpen → EuclideanSpace ℝ (Fin 2)) ⁻¹' K) +
    |c| * jumpSphereMeasure.real Set.univ
  refine dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  set η : ℝ := ε / (C + 1)
  have hη : 0 < η := by positivity
  obtain ⟨φ, hφK, hφ⟩ :=
    hf.exists_testFunction_dist_le hc.isCompact subset_rfl hδ hδΩ hη
  have hL := TauCeti.dist_integral_inner_polarDensity_le
    (μ := MeasureTheory.volume) (u := jumpIndicatorFun c) hf φ.continuous hK hδΩ
    (Metric.self_subset_cthickening _) hφK fun x ↦ (dist_comm _ _).le.trans (hφ x)
  have hint_inner : ∀ {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)},
      Continuous g → HasCompactSupport g →
      MeasureTheory.Integrable (fun x : omegaOpen ↦ ⟪g x, jumpSphereDensity c x⟫_ℝ)
        jumpSphereMeasure := by
    intro g hg hgc
    obtain ⟨M, _, hM⟩ := exists_norm_le_of_hasCompactSupport hg hgc
    have hcoe : Measurable ((↑) : omegaOpen → EuclideanSpace ℝ (Fin 2)) :=
      continuous_subtype_val.measurable
    have hdens : Measurable (jumpSphereDensity c) :=
      Measurable.const_smul (Measurable.smul hcoe.norm.inv hcoe) (-c)
    refine ((integrable_jumpSphereDensity c).norm.const_mul M).mono'
      (continuous_inner.measurable.comp
        ((hg.comp continuous_subtype_val).measurable.prodMk hdens)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)))
  have hR :
      dist (∫ x : omegaOpen, ⟪φ x, jumpSphereDensity c x⟫_ℝ ∂jumpSphereMeasure)
        (∫ x : omegaOpen, ⟪f x, jumpSphereDensity c x⟫_ℝ ∂jumpSphereMeasure) ≤
      η * (|c| * jumpSphereMeasure.real Set.univ) := by
    rw [dist_eq_norm, ← MeasureTheory.integral_sub
      (hint_inner φ.continuous φ.hasCompactSupport) (hint_inner hf hc)]
    simp_rw [← inner_sub_left]
    refine (MeasureTheory.norm_integral_le_of_norm_le_const (C := η * |c|) ?_).trans_eq ?_
    · exact Filter.Eventually.of_forall fun x ↦ (norm_inner_le_norm _ _).trans
        (mul_le_mul (by simpa [dist_eq_norm] using hφ x)
          (norm_jumpSphereDensity_le c x) (norm_nonneg _) hη.le)
    · rw [MeasureTheory.measureReal_def]; ring
  have hC_nonneg : 0 ≤ C := by positivity
  calc dist _ _
      ≤ dist
          (∫ x : omegaOpen,
            ⟪f x, TauCeti.polarDensity MeasureTheory.volume omegaOpen (jumpIndicatorFun c) x⟫_ℝ
            ∂TauCeti.variationMeasure MeasureTheory.volume omegaOpen (jumpIndicatorFun c))
          (∫ x : omegaOpen,
            ⟪φ x, TauCeti.polarDensity MeasureTheory.volume omegaOpen (jumpIndicatorFun c) x⟫_ℝ
            ∂TauCeti.variationMeasure MeasureTheory.volume omegaOpen (jumpIndicatorFun c)) +
        dist (∫ x : omegaOpen, ⟪φ x, jumpSphereDensity c x⟫_ℝ ∂jumpSphereMeasure)
          (∫ x : omegaOpen, ⟪f x, jumpSphereDensity c x⟫_ℝ ∂jumpSphereMeasure) := by
          simpa [htest φ] using dist_triangle _ _ _
    _ ≤ η * C := by rw [mul_add]; exact add_le_add hL hR
    _ ≤ 0 + ε := by
          rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith

private lemma jumpDistributionalDeriv_eq_jumpSphereVectorMeasure (c : ℝ) :
    jumpDistributionalDeriv c = jumpSphereVectorMeasure c := by
  open scoped CompactlySupported in
  classical
  have hloc : LocallyCompactSpace omegaOpen := omegaOpen.isOpen.locallyCompactSpace
  have hfin1 := isFiniteMeasure_variation_jumpDistributionalDeriv c
  have hreg1 := regular_variation_jumpDistributionalDeriv c
  have hfin_sp := isFiniteMeasure_jumpSphereMeasure
  have hreg_sp := regular_jumpSphereMeasure
  have hfin_dens : MeasureTheory.IsFiniteMeasure
      (jumpSphereMeasure.withDensity fun x ↦ ‖jumpSphereDensity c x‖ₑ) :=
    MeasureTheory.isFiniteMeasure_withDensity (integrable_jumpSphereDensity c).2.ne
  have hfin2 : MeasureTheory.IsFiniteMeasure (jumpSphereVectorMeasure c).variation := by
    rw [jumpSphereVectorMeasure,
      MeasureTheory.Measure.variation_withDensityᵥ (integrable_jumpSphereDensity c)]
    exact hfin_dens
  have hreg2 : (jumpSphereVectorMeasure c).variation.Regular := by
    rw [jumpSphereVectorMeasure,
      MeasureTheory.Measure.variation_withDensityᵥ (integrable_jumpSphereDensity c)]
    exact (MeasureTheory.withDensity_absolutelyContinuous _ _).regular
  have hcoord : ∀ k : Fin 2,
      MeasureTheory.VectorMeasure.mapRangeL (EuclideanSpace.proj k)
          (jumpDistributionalDeriv c) =
        MeasureTheory.VectorMeasure.mapRangeL (EuclideanSpace.proj k)
          (jumpSphereVectorMeasure c) := by
    intro k
    have hr1 : (MeasureTheory.VectorMeasure.mapRangeL (EuclideanSpace.proj k)
        (jumpDistributionalDeriv c)).variation.Regular :=
      (MeasureTheory.Measure.absolutelyContinuous_of_le_smul
        (MeasureTheory.VectorMeasure.variation_mapRangeL_le
          (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (jumpDistributionalDeriv c))).regular
    have hr2 : (MeasureTheory.VectorMeasure.mapRangeL (EuclideanSpace.proj k)
        (jumpSphereVectorMeasure c)).variation.Regular :=
      (MeasureTheory.Measure.absolutelyContinuous_of_le_smul
        (MeasureTheory.VectorMeasure.variation_mapRangeL_le
          (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (jumpSphereVectorMeasure c))).regular
    refine MeasureTheory.VectorMeasure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    let ek : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single k (1 : ℝ))
    let pk : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj k
    have hcompat : ∀ (r : ℝ) (y : EuclideanSpace ℝ (Fin 2)),
        ContinuousLinearMap.id ℝ ℝ ((innerSL ℝ (ek r)) y) =
          ContinuousLinearMap.mul ℝ ℝ r (pk y) := by
      intro r y
      dsimp [ek, pk]
      simp only [ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
      rw [inner_smul_left]
      simp [PiLp.inner_apply]
    obtain ⟨C, _, hC⟩ := exists_norm_le_of_hasCompactSupport f.continuous f.hasCompactSupport
    have hf1 : (jumpDistributionalDeriv c).Integrable (f : omegaOpen → ℝ) :=
      MeasureTheory.Integrable.of_bound f.continuous.aestronglyMeasurable C
        (Filter.Eventually.of_forall fun x ↦ hC x)
    have hf2 : (jumpSphereVectorMeasure c).Integrable (f : omegaOpen → ℝ) :=
      MeasureTheory.Integrable.of_bound f.continuous.aestronglyMeasurable C
        (Filter.Eventually.of_forall fun x ↦ hC x)
    have hek1 : (jumpDistributionalDeriv c).Integrable (fun x : omegaOpen ↦ ek (f x)) :=
      MeasureTheory.Integrable.of_bound (ek.continuous.comp f.continuous).aestronglyMeasurable
        (‖ek‖ * C) (Filter.Eventually.of_forall fun x ↦
          (ek.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)))
    have hek2 : (jumpSphereVectorMeasure c).Integrable (fun x : omegaOpen ↦ ek (f x)) :=
      MeasureTheory.Integrable.of_bound (ek.continuous.comp f.continuous).aestronglyMeasurable
        (‖ek‖ * C) (Filter.Eventually.of_forall fun x ↦
          (ek.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)))
    have hL := MeasureTheory.VectorMeasure.map_integral_comp_eq_integral_mapRangeL
      (jumpDistributionalDeriv c) hf1 ek pk (ContinuousLinearMap.id ℝ ℝ) hcompat
    have hR := MeasureTheory.VectorMeasure.map_integral_comp_eq_integral_mapRangeL
      (jumpSphereVectorMeasure c) hf2 ek pk (ContinuousLinearMap.id ℝ ℝ) hcompat
    simp only [ContinuousLinearMap.id_apply, RCLike.ofReal_real_eq_id, id_eq] at hL hR ⊢
    rw [← hL, ← hR, jumpDistributionalDeriv_def,
      MeasureTheory.VectorMeasure.integral_withDensityᵥ (innerSL ℝ)
        (integrable_polarDensity_jumpIndicatorFun c) hek1,
      jumpSphereVectorMeasure,
      MeasureTheory.VectorMeasure.integral_withDensityᵥ (innerSL ℝ)
        (integrable_jumpSphereDensity c) hek2]
    let K0 : Set (EuclideanSpace ℝ (Fin 2)) := (↑) '' tsupport (f : omegaOpen → ℝ)
    have hK0 : IsCompact K0 := f.hasCompactSupport.isCompact.image continuous_subtype_val
    have hK0_sub : K0 ⊆ omegaOpen := by rintro x ⟨y, _, rfl⟩; exact y.2
    let fExt : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ if h : x ∈ (omegaOpen : Set (EuclideanSpace ℝ (Fin 2))) then f ⟨x, h⟩ else 0
    have hfExt_cont : Continuous fExt := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ (omegaOpen : Set (EuclideanSpace ℝ (Fin 2)))
      · have hcont : ContinuousAt (fExt ∘ ((↑) : omegaOpen → EuclideanSpace ℝ (Fin 2)))
            (⟨x, hx⟩ : omegaOpen) :=
          f.continuous.continuousAt.congr (Filter.Eventually.of_forall fun y ↦ by
            dsimp only [Function.comp_def, fExt]
            split_ifs with h
            · rfl
            · exact False.elim (h y.2))
        exact omegaOpen.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff.mp hcont
      · have hzero : fExt =ᶠ[𝓝 x] 0 := by
          filter_upwards [hK0.isClosed.isOpen_compl.mem_nhds fun hK ↦ hx (hK0_sub hK)] with y hy
          by_cases hyO : y ∈ (omegaOpen : Set (EuclideanSpace ℝ (Fin 2)))
          · dsimp only [fExt, Pi.zero_apply]
            split_ifs
            exact image_eq_zero_of_notMem_tsupport fun hm ↦ hy ⟨⟨y, hyO⟩, hm, rfl⟩
          · dsimp only [fExt, Pi.zero_apply]
            split_ifs
            rfl
        exact continuousAt_const.congr hzero.symm
    let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ ek (fExt x)
    have hG_tsupp : tsupport G ⊆ K0 := by
      refine closure_minimal (fun x hx ↦ ?_) hK0.isClosed
      by_contra hxK
      have hfx0 : fExt x = 0 := by
        by_cases hxO : x ∈ (omegaOpen : Set (EuclideanSpace ℝ (Fin 2)))
        · dsimp only [fExt]
          split_ifs
          exact image_eq_zero_of_notMem_tsupport fun hm ↦ hxK ⟨⟨x, hxO⟩, hm, rfl⟩
        · dsimp only [fExt]
          split_ifs
          rfl
      exact hx (by simp [G, hfx0])
    have hG_eq : ∀ x : omegaOpen, ek (f x) = ek (fExt x) := fun x ↦ by
      dsimp only [fExt]
      split_ifs with h
      · rfl
      · exact False.elim (h x.2)
    have hinner : ∀ x : omegaOpen, ∀ v : EuclideanSpace ℝ (Fin 2),
        (innerSL ℝ (ek (f x))) v = ⟪G x, v⟫_ℝ := fun x v ↦ by
      simp only [G, hG_eq x, innerSL_apply_apply]
    simp_rw [hinner]
    exact integral_inner_polarDensity_eq_integral_inner_jumpSphere c
      (ek.continuous.comp hfExt_cont)
      (hK0.of_isClosed_subset (isClosed_tsupport _) hG_tsupp) (hG_tsupp.trans hK0_sub)
  ext s _ k
  simpa using congrArg (fun ν : MeasureTheory.SignedMeasure omegaOpen ↦ ν s) (hcoord k)

/-- **Example `aa_ex:jumpexample` (exact Borel-set Gauss--Green formula, simplified form)**
(`main.tex` line 579): for every measurable set $A \subseteq \mathbb{R}^2$,
$Du(A \cap \Omega) = -c \int_{A \cap \partial B_{1/4}(0)} \frac{x}{\|x\|}\,d\mathcal{H}^1(x)$. -/
theorem jumpDistributionalDeriv_preimage_eq_neg_smul_integral_sphere (c : ℝ)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A) :
    jumpDistributionalDeriv c ((↑) ⁻¹' A) =
      (-c) • ∫ x in A ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
        ‖x‖⁻¹ • x ∂(μHE[1] : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))) := by
  have hfin1 := isFiniteMeasure_jumpSphereMeasure
  have hfin2 := isFiniteMeasure_restrict_sphere
  have hpre : MeasurableSet (((↑) : omegaOpen → EuclideanSpace ℝ (Fin 2)) ⁻¹' A) :=
    hA.preimage continuous_subtype_val.measurable
  rw [jumpDistributionalDeriv_eq_jumpSphereVectorMeasure, jumpSphereVectorMeasure,
    MeasureTheory.withDensityᵥ_apply (integrable_jumpSphereDensity c) hpre]
  simp_rw [jumpSphereDensity]
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖⁻¹ • x) :=
    Measurable.smul measurable_norm.inv measurable_id
  rw [MeasureTheory.integral_smul, ← MeasureTheory.setIntegral_map hA hm.aestronglyMeasurable
    continuous_subtype_val.aemeasurable, map_jumpSphereMeasure,
    MeasureTheory.Measure.restrict_restrict hA]

/-- **Example `aa_ex:jumpexample` (exact Borel-set Gauss--Green formula)** (`main.tex` line 578):
for every measurable set $A \subseteq \mathbb{R}^2$,
$Du(A \cap \Omega) = \int_{A \cap B_{1/4}(0)} \nabla u\,dx -
c \int_{A \cap \partial B_{1/4}(0)} \frac{x}{\|x\|}\,d\mathcal{H}^1(x)$. -/
theorem jumpDistributionalDeriv_preimage_eq_gaussGreen (c : ℝ)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A) :
    jumpDistributionalDeriv c ((↑) ⁻¹' A) =
      (∫ x in A ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
        gradient (jumpIndicatorFun c) x ∂MeasureTheory.volume) -
      c • ∫ x in A ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
        ‖x‖⁻¹ • x ∂(μHE[1] : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))) := by
  have hzero :
      ∫ x in A ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
        gradient (jumpIndicatorFun c) x ∂MeasureTheory.volume = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      gradient_jumpIndicatorFun_eq_zero_of_mem_ball c hx.2
  rw [hzero, zero_sub, ← neg_smul]
  exact jumpDistributionalDeriv_preimage_eq_neg_smul_integral_sphere c hA

/-- Borel-set Gauss--Green formula (`main.tex` line 579) on measurable subsets $A \subseteq \Omega$.
-/
theorem jumpDistributionalDeriv_apply_eq_neg_smul_integral_sphere (c : ℝ)
    {A : Set omegaOpen} (hA : MeasurableSet A) :
    jumpDistributionalDeriv c A =
      (-c) • ∫ x in ((↑) '' A) ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
        ‖x‖⁻¹ • x ∂(μHE[1] : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))) := by
  have hAimg :=
    omegaOpen.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr hA
  have hpre : ((↑) : omegaOpen → EuclideanSpace ℝ (Fin 2)) ⁻¹' ((↑) '' A) = A :=
    Set.preimage_image_eq A Subtype.coe_injective
  conv_lhs => rw [← hpre]
  exact jumpDistributionalDeriv_preimage_eq_neg_smul_integral_sphere c hAimg

/-- Full Borel-set Gauss--Green formula (`main.tex` line 578) on measurable subsets
$A \subseteq \Omega$. -/
theorem jumpDistributionalDeriv_apply_eq_gaussGreen (c : ℝ)
    {A : Set omegaOpen} (hA : MeasurableSet A) :
    jumpDistributionalDeriv c A =
      (∫ x in ((↑) '' A) ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
        gradient (jumpIndicatorFun c) x ∂MeasureTheory.volume) -
      c • ∫ x in ((↑) '' A) ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
        ‖x‖⁻¹ • x ∂(μHE[1] : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))) := by
  have hAimg :=
    omegaOpen.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr hA
  have hpre : ((↑) : omegaOpen → EuclideanSpace ℝ (Fin 2)) ⁻¹' ((↑) '' A) = A :=
    Set.preimage_image_eq A Subtype.coe_injective
  conv_lhs => rw [← hpre]
  exact jumpDistributionalDeriv_preimage_eq_gaussGreen c hAimg

end JumpDiskFunction

end Papers.arxiv_2608_05839
