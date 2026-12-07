module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Konrad Aguilar, Karina Behera, Katrine von Bornemann Hjelmborg, Tron Omland, Gregory Wickham,
Nicole Wu, Adam M. Yassine, "The Bures metric and the quantum metric on the density space of a
C*-algebra: the non-unital case", arXiv:2604.02117 (v2), https://arxiv.org/abs/2604.02117.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Papers.arxiv_2604_02117.BuresMetric
public import Papers.arxiv_2604_02117.UnitalBures
public import Papers.arxiv_2604_02117.UnitizationTrace

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Bures Metric Examples, Integral Traces, Hellinger Distance, and Scalar Lifts

This module formalizes the pointwise continuous functional calculus on $C_0(X, A)$ and on compact
unital spaces $C(X, A)$, the integral trace construction of Proposition `\label{p:faithful-extend}`,
the Hellinger-distance characterization on $C_0(X, \mathbb{C})$ (Remark `\label{r:hellinger}`), the
commutative-to-noncommutative scalar lifting mechanism of Examples `\label{e:noncomm-nonunital}`
and `\label{e:quantized-N}`, and the general non-total-boundedness / non-compactness criterion for
pairwise Bures-distance-1 sequences from Sections 3 and 3.1 of `arXiv:2604.02117v2`.

## Main declarations

* `ZeroAtInftyOrder`, `ContinuousMapOrder`: scoped spectral `PartialOrder` and `StarOrderedRing`
  instances on `C₀(X, A)` and on `C(X, A)` (for compact `X`).
* `zeroAtInfty_evalNonUnitalStarAlgHom`, `zeroAtInfty_nonneg_iff`, `zeroAtInfty_nonneg_apply`,
  `zeroAtInfty_le_iff`, `zeroAtInfty_sqrt_apply_general`, `zeroAtInfty_abs_apply_general`,
  `zeroAtInfty_sqrt_apply`, `zeroAtInfty_abs_apply`: pointwise order and continuous functional
  calculus on `C₀(X, A)`.
* `integralTrace`, `integralTrace_apply`, `isTrace_integralTrace`, `isFaithful_integralTrace`,
  `isFaithfulTrace_integralTrace`: faithful integral trace on `C₀(X, A)` induced by a finite
  open-positive Borel measure `μ` and a faithful trace `ρ` on `A`.
* `measureTrace`, `measureTrace_apply`, `isTrace_measureTrace`, `isFaithfulTrace_measureTrace`:
  the canonical trace `f ↦ ∫ x, f x ∂μ` on `C₀(X, ℂ)`.
* `abs_sqrt_mul_sqrt_apply`, `fidelity_measureTrace_eq_integral`,
  `buresDist_measureTrace_eq_hellinger`: Hellinger-distance identification on `C₀(X, ℂ)`.
* `scalarLift`, `scalarLift_apply`, `norm_scalarLift`, `norm_sub_scalarLift`,
  `scalarLift_mem_densitySpace`, `fidelity_scalarLift`, `buresDist_scalarLift`,
  `tendsto_buresDist_and_not_tendsto_norm_scalarLift`,
  `pairwise_buresDist_eq_one_and_no_subseq_scalarLift`: commutative-to-noncommutative lifting
  machinery from `C₀(X, ℂ)` into `C₀(X, A)`.
* `not_totallyBounded_and_not_compact_of_pairwise_buresDist_one`: non-Cauchy, non-convergent,
  non-totally-bounded, and non-compact conclusion for any pairwise Bures-distance-1 sequence.
* `compactToZeroAtInftyEquiv`, `compactIntegralTrace`, `compactMeasureTrace`, `compactScalarLift`,
  `compact_scalarLift_pairwise_buresDist_one_criterion`: compact unital `C(X, A)` counterparts
  transferred from `C₀(X, A)`.
* `lebesgueIoc`, `lebesgueIocTrace`, `lebesgueIcc`, `lebesgueIccTrace`, `zeroAtInftyOfIccZero`:
  Lebesgue traces on `(0, 1]` and `[0, 1]` and restriction from `[0, 1]` to `C₀((0, 1], ℂ)`.

## Source correspondence

Cites `main2.tex` (`arXiv:2604.02117v2`):
* Remark `\label{r:hellinger}`: `zeroAtInfty_sqrt_apply`, `zeroAtInfty_abs_apply`,
  `fidelity_measureTrace_eq_integral`, `buresDist_measureTrace_eq_hellinger`.
* Proposition `\label{p:faithful-extend}`: `integralTrace`, `isTrace_integralTrace`,
  `isFaithful_integralTrace`, `isFaithfulTrace_integralTrace`, `measureTrace`,
  `isFaithfulTrace_measureTrace`.
* Example `\label{e:noncomm-nonunital}` & Example `\label{e:quantized-N}` (general lift):
  `scalarLift`, `norm_sub_scalarLift`, `buresDist_scalarLift`,
  `tendsto_buresDist_and_not_tendsto_norm_scalarLift`,
  `pairwise_buresDist_eq_one_and_no_subseq_scalarLift`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology CStarAlgebra
open scoped BoundedContinuousFunction CStarAlgebra ComplexOrder ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2604_02117

namespace ZeroAtInftyOrder

/-- Scoped spectral partial order on `C₀(X, A)` for any non-unital C⋆-algebra `A`. -/
scoped instance instPartialOrderZeroAtInfty {X A : Type*} [TopologicalSpace X]
    [NonUnitalCStarAlgebra A] : PartialOrder C₀(X, A) :=
  CStarAlgebra.spectralOrder C₀(X, A)

/-- Scoped `StarOrderedRing` structure on `C₀(X, A)` for any non-unital C⋆-algebra `A`. -/
scoped instance instStarOrderedRingZeroAtInfty {X A : Type*} [TopologicalSpace X]
    [NonUnitalCStarAlgebra A] : StarOrderedRing C₀(X, A) :=
  CStarAlgebra.spectralOrderedRing C₀(X, A)

end ZeroAtInftyOrder

open scoped ZeroAtInftyOrder

section PointwiseCFC

variable {X A : Type*} [TopologicalSpace X]

/-- Point evaluation at `x : X` as a non-unital `⋆`-algebra homomorphism `C₀(X, A) →⋆ₙₐ[ℂ] A`. -/
@[expose]
def zeroAtInfty_evalNonUnitalStarAlgHom [NonUnitalCStarAlgebra A] (x : X) :
    C₀(X, A) →⋆ₙₐ[ℂ] A where
  toFun f := f x
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

@[simp, grind =]
lemma zeroAtInfty_evalNonUnitalStarAlgHom_apply [NonUnitalCStarAlgebra A] (x : X)
    (f : C₀(X, A)) :
    zeroAtInfty_evalNonUnitalStarAlgHom x f = f x := rfl

/-- Characterization of nonnegativity in the spectral order on `C₀(X, A)` as pointwise
nonnegativity in `A`. -/
theorem zeroAtInfty_nonneg_iff [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {f : C₀(X, A)} : 0 ≤ f ↔ ∀ x : X, 0 ≤ f x := by
  refine ⟨fun hf x ↦ map_nonneg (zeroAtInfty_evalNonUnitalStarAlgHom x) hf, fun h ↦ ?_⟩
  have hzero : Tendsto (fun x : X ↦ CFC.sqrt (f x)) (cocompact X) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun x : X ↦ ‖CFC.sqrt (f x)‖) = fun x ↦ Real.sqrt ‖f x‖ :=
      funext fun x ↦ CFC.norm_sqrt (f x) (h x)
    rw [hnorm]
    simpa [Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.mp f.zero_at_infty')
  let s : C₀(X, A) :=
    ⟨⟨fun x ↦ CFC.sqrt (f x), CFC.continuousOn_sqrt.comp_continuous f.continuous h⟩, hzero⟩
  have hsq : f = star s * s := by
    ext x
    change f x = star (CFC.sqrt (f x)) * CFC.sqrt (f x)
    rw [(CFC.sqrt_nonneg (f x)).star_eq, CFC.sqrt_mul_sqrt_self (f x) (h x)]
  rw [hsq]
  exact star_mul_self_nonneg s

/-- Pointwise evaluation of a nonnegative element of `C₀(X, A)` is nonnegative in `A`. -/
theorem zeroAtInfty_nonneg_apply [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {f : C₀(X, A)} (hf : 0 ≤ f) (x : X) : 0 ≤ f x :=
  (zeroAtInfty_nonneg_iff.mp hf) x

/-- Pointwise characterization of `≤` in the spectral order on `C₀(X, A)`. -/
theorem zeroAtInfty_le_iff [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {f g : C₀(X, A)} : f ≤ g ↔ ∀ x : X, f x ≤ g x := by
  rw [← sub_nonneg, zeroAtInfty_nonneg_iff]
  simp [sub_nonneg]

/-- Pointwise evaluation commutes with `CFC.sqrt` on nonnegative elements of `C₀(X, A)`. -/
theorem zeroAtInfty_sqrt_apply_general [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (f : C₀(X, A)) (hf : 0 ≤ f) (x : X) :
    (CFC.sqrt f) x = CFC.sqrt (f x) := by
  symm
  refine CFC.sqrt_unique ?_ (zeroAtInfty_nonneg_apply (CFC.sqrt_nonneg f) x)
  change (CFC.sqrt f * CFC.sqrt f) x = f x
  rw [CFC.sqrt_mul_sqrt_self f hf]

/-- Pointwise evaluation commutes with `CFC.abs` on `C₀(X, A)`. -/
theorem zeroAtInfty_abs_apply_general [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (f : C₀(X, A)) (x : X) :
    (CFC.abs f) x = CFC.abs (f x) := by
  rw [CFC.abs, zeroAtInfty_sqrt_apply_general (star f * f) (star_mul_self_nonneg f) x]
  rfl

/-- Pointwise formula for `CFC.sqrt` on nonnegative elements of `C₀(X, ℂ)`. -/
theorem zeroAtInfty_sqrt_apply (f : C₀(X, ℂ)) (hf : 0 ≤ f) (x : X) :
    (CFC.sqrt f) x = (Real.sqrt (f x).re : ℂ) := by
  have hx : 0 ≤ f x := zeroAtInfty_nonneg_apply hf x
  have hre : 0 ≤ (f x).re := (Complex.nonneg_iff.mp hx).1
  have him : (f x).im = 0 := (Complex.nonneg_iff.mp hx).2.symm
  have hsq : ((Real.sqrt (f x).re : ℂ) * (Real.sqrt (f x).re : ℂ)) = f x := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hre]
    exact Complex.ext rfl him.symm
  rw [zeroAtInfty_sqrt_apply_general f hf x]
  exact CFC.sqrt_unique hsq (Complex.zero_le_real.mpr (Real.sqrt_nonneg _))

/-- Pointwise formula for `CFC.abs` on `C₀(X, ℂ)`. -/
theorem zeroAtInfty_abs_apply (f : C₀(X, ℂ)) (x : X) :
    (CFC.abs f) x = (‖f x‖ : ℂ) := by
  rw [zeroAtInfty_abs_apply_general f x, CFC.abs]
  have hmul : star (f x) * f x = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  have hsq : (‖f x‖ : ℂ) * (‖f x‖ : ℂ) = star (f x) * f x := by
    rw [hmul, ← Complex.ofReal_mul, sq]
  exact CFC.sqrt_unique hsq (Complex.zero_le_real.mpr (norm_nonneg _))

end PointwiseCFC

section IntegralTrace

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma integrable_comp_zeroAtInfty {A : Type*} [NonUnitalCStarAlgebra A]
    (μ : Measure X) [IsFiniteMeasure μ] (L : A →L[ℂ] ℂ) (a : C₀(X, A)) :
    Integrable (fun x : X ↦ L (a x)) μ := by
  refine Integrable.of_bound (L.continuous.comp a.continuous).aestronglyMeasurable
    (‖L‖ * ‖a‖) (Filter.Eventually.of_forall fun x ↦ ?_)
  exact (L.le_opNorm (a x)).trans
    (mul_le_mul_of_nonneg_left (ZeroAtInftyContinuousMap.norm_coe_le_norm a x) (norm_nonneg L))

/-- The positive continuous linear functional `a ↦ ∫ x, ρ (a x) ∂μ` on `C₀(X, A)` induced by a
finite Borel measure `μ` on `X` and a positive continuous linear functional `ρ : A →P[ℂ] ℂ`. -/
@[expose]
def integralTrace {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (μ : Measure X) [IsFiniteMeasure μ] (ρ : A →P[ℂ] ℂ) : C₀(X, A) →P[ℂ] ℂ :=
  PositiveContinuousLinearMap.mk₀
    (LinearMap.mkContinuous
      { toFun := fun a ↦ ∫ x, ρ (a x) ∂μ
        map_add' := fun a b ↦ by
          have hab : (fun x : X ↦ ρ ((a + b) x)) = fun x : X ↦ ρ (a x) + ρ (b x) :=
            funext fun x ↦ map_add ρ (a x) (b x)
          rw [hab]
          exact integral_add
            (integrable_comp_zeroAtInfty μ (ρ : A →L[ℂ] ℂ) a)
            (integrable_comp_zeroAtInfty μ (ρ : A →L[ℂ] ℂ) b)
        map_smul' := fun c a ↦ by
          have hca : (fun x : X ↦ ρ ((c • a) x)) = fun x : X ↦ c * ρ (a x) :=
            funext fun x ↦ by change ρ (c • a x) = c * ρ (a x); rw [map_smul, smul_eq_mul]
          rw [hca, RingHom.id_apply]
          exact integral_const_mul c _ }
      (μ.real univ * ‖(ρ : A →L[ℂ] ℂ)‖) fun a ↦ by
        calc ‖∫ x, ρ (a x) ∂μ‖
            ≤ ∫ x, ‖ρ (a x)‖ ∂μ := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : X, ‖(ρ : A →L[ℂ] ℂ)‖ * ‖a‖ ∂μ :=
              integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                (integrable_const _)
                (Filter.Eventually.of_forall fun x ↦ ((ρ : A →L[ℂ] ℂ).le_opNorm (a x)).trans
                  (mul_le_mul_of_nonneg_left (ZeroAtInftyContinuousMap.norm_coe_le_norm a x)
                    (norm_nonneg _)))
          _ = μ.real univ * ‖(ρ : A →L[ℂ] ℂ)‖ * ‖a‖ := by
              rw [integral_const, smul_eq_mul, mul_assoc])
    fun a ha ↦ by
      have hpos : ∀ x : X, 0 ≤ ρ (a x) := fun x ↦
        ρ.map_nonneg (zeroAtInfty_nonneg_apply ha x)
      have hre_eq : (fun x : X ↦ ρ (a x)) = fun x : X ↦ ((ρ (a x)).re : ℂ) :=
        funext fun x ↦ Complex.ext rfl (Complex.nonneg_iff.mp (hpos x)).2.symm
      change 0 ≤ ∫ x, ρ (a x) ∂μ
      rw [hre_eq, integral_complex_ofReal]
      exact Complex.zero_le_real.mpr (integral_nonneg fun x ↦ (Complex.nonneg_iff.mp (hpos x)).1)

@[simp, grind =]
theorem integralTrace_apply {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (μ : Measure X) [IsFiniteMeasure μ] (ρ : A →P[ℂ] ℂ) (a : C₀(X, A)) :
    integralTrace μ ρ a = ∫ x, ρ (a x) ∂μ := rfl

/-- If `ρ` is a trace on `A`, then `integralTrace μ ρ` is a trace on `C₀(X, A)`. -/
theorem isTrace_integralTrace {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (μ : Measure X) [IsFiniteMeasure μ] {ρ : A →P[ℂ] ℂ} (hρ : IsTrace ρ) :
    IsTrace (integralTrace μ ρ) := by
  intro a b
  rw [integralTrace_apply, integralTrace_apply]
  congr 1 with x
  exact hρ (a x) (b x)

/-- If `μ` is positive on nonempty open sets and `ρ` is faithful on `A`, then
`integralTrace μ ρ` is faithful on `C₀(X, A)`. -/
theorem isFaithful_integralTrace {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {ρ : A →P[ℂ] ℂ} (hρ : IsFaithful ρ) :
    IsFaithful (integralTrace μ ρ) := by
  intro a ha hzero
  by_contra hne
  have hex : ∃ y : X, a y ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (DFunLike.ext _ _ hall)
  obtain ⟨y, hy⟩ := hex
  have hay_pos : 0 < (ρ (a y)).re :=
    hρ.map_re_pos_of_nonneg_of_ne_zero (zeroAtInfty_nonneg_apply ha y) hy
  have hint_c : Integrable (fun x : X ↦ ρ (a x)) μ :=
    integrable_comp_zeroAtInfty μ (ρ : A →L[ℂ] ℂ) a
  let φ : X → ℝ := fun x ↦ (ρ (a x)).re
  have hφ_cont : Continuous φ := Complex.continuous_re.comp (ρ.cont.comp a.continuous)
  have hφ_nonneg : 0 ≤ φ := fun x ↦
    (Complex.nonneg_iff.mp (ρ.map_nonneg (zeroAtInfty_nonneg_apply ha x))).1
  have hφ_int : Integrable φ μ := hint_c.re
  let U : Set X := {x : X | (ρ (a y)).re / 2 < φ x}
  have hU_open : IsOpen U := isOpen_lt continuous_const hφ_cont
  have hyU : y ∈ U := by change (ρ (a y)).re / 2 < (ρ (a y)).re; linarith
  have hμU_pos : 0 < μ U := hU_open.measure_pos μ ⟨y, hyU⟩
  have hμU_real_pos : 0 < μ.real U :=
    ENNReal.toReal_pos hμU_pos.ne' (measure_ne_top μ U)
  have hlow : μ.real U * ((ρ (a y)).re / 2) ≤ ∫ x, φ x ∂μ := by
    calc μ.real U * ((ρ (a y)).re / 2)
        = ∫ _ in U, (ρ (a y)).re / 2 ∂μ := by
            rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in U, φ x ∂μ :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top μ U)) hφ_int.integrableOn
              hU_open.measurableSet (fun x hx ↦ le_of_lt hx)
      _ ≤ ∫ x, φ x ∂μ := setIntegral_le_integral hφ_int (Filter.Eventually.of_forall hφ_nonneg)
  have hint_re : ∫ x, φ x ∂μ = (integralTrace μ ρ a).re := by
    rw [integralTrace_apply]
    exact integral_re hint_c
  rw [hint_re, hzero, Complex.zero_re] at hlow
  nlinarith

/-- Extending a faithful trace `ρ` on a C⋆-algebra `A` by integration against a finite measure `μ`
that is positive on nonempty open sets yields a faithful trace on `C₀(X, A)`. -/
theorem isFaithfulTrace_integralTrace {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {ρ : A →P[ℂ] ℂ} (hρ : IsFaithfulTrace ρ) :
    IsFaithfulTrace (integralTrace μ ρ) :=
  ⟨isTrace_integralTrace μ hρ.1, isFaithful_integralTrace μ hρ.2⟩

/-- The canonical positive continuous linear functional `f ↦ ∫ x, f x ∂μ` on `C₀(X, ℂ)` associated
with a finite Borel measure `μ` on `X`. -/
@[expose]
def measureTrace (μ : Measure X) [IsFiniteMeasure μ] : C₀(X, ℂ) →P[ℂ] ℂ :=
  integralTrace μ (PositiveContinuousLinearMap.id ℂ ℂ)

@[simp, grind =]
theorem measureTrace_apply (μ : Measure X) [IsFiniteMeasure μ] (f : C₀(X, ℂ)) :
    measureTrace μ f = ∫ x, f x ∂μ := rfl

/-- Integration against a finite Borel measure `μ` on `X` is a trace on `C₀(X, ℂ)`. -/
theorem isTrace_measureTrace (μ : Measure X) [IsFiniteMeasure μ] :
    IsTrace (measureTrace μ) :=
  isTrace_integralTrace μ fun a b ↦ mul_comm a b

/-- Integration against a finite Borel measure `μ` that is positive on nonempty open sets is a
faithful trace on `C₀(X, ℂ)`. -/
theorem isFaithfulTrace_measureTrace (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    IsFaithfulTrace (measureTrace μ) :=
  isFaithfulTrace_integralTrace μ ⟨fun a b ↦ mul_comm a b, fun _ _ h0 ↦ h0⟩

end IntegralTrace

section Hellinger

variable {X : Type*} [TopologicalSpace X]

/-- Pointwise evaluation of the fidelity integrand `|√f √g|` on `C₀(X, ℂ)` for nonnegative `f, g`.
-/
theorem abs_sqrt_mul_sqrt_apply {f g : C₀(X, ℂ)} (hf : 0 ≤ f) (hg : 0 ≤ g) (x : X) :
    (CFC.abs (CFC.sqrt f * CFC.sqrt g)) x = (Real.sqrt ((f x).re * (g x).re) : ℂ) := by
  have hfx : 0 ≤ (f x).re := (Complex.nonneg_iff.mp (zeroAtInfty_nonneg_apply hf x)).1
  have hgx : 0 ≤ (g x).re := (Complex.nonneg_iff.mp (zeroAtInfty_nonneg_apply hg x)).1
  rw [zeroAtInfty_abs_apply]
  change (‖(CFC.sqrt f) x * (CFC.sqrt g) x‖ : ℂ) = _
  rw [zeroAtInfty_sqrt_apply f hf x, zeroAtInfty_sqrt_apply g hg x,
    ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    ← Real.sqrt_mul hfx]

variable [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Fidelity with respect to `measureTrace μ` on `C₀(X, ℂ)` equals `∫ x, √((f x).re * (g x).re) ∂μ`
for nonnegative `f, g`. -/
theorem fidelity_measureTrace_eq_integral (μ : Measure X) [IsFiniteMeasure μ]
    {f g : C₀(X, ℂ)} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    fidelity (measureTrace μ) f g = ∫ x, Real.sqrt ((f x).re * (g x).re) ∂μ := by
  rw [fidelity_def, measureTrace_apply]
  have hfun : (fun x : X ↦ (CFC.abs (CFC.sqrt f * CFC.sqrt g)) x) =
      fun x : X ↦ (Real.sqrt ((f x).re * (g x).re) : ℂ) :=
    funext (abs_sqrt_mul_sqrt_apply hf hg)
  rw [hfun, integral_complex_ofReal, Complex.ofReal_re]

/-- On `C₀(X, ℂ)`, the Bures distance associated with `measureTrace μ` coincides with the Hellinger
distance in both standard integral forms:
`√(1 - ∫ √(f g) dμ) = √((1 / 2) ∫ (√f - √g)^2 dμ)`. -/
theorem buresDist_measureTrace_eq_hellinger (μ : Measure X) [IsFiniteMeasure μ]
    {f g : C₀(X, ℂ)} (hf : f ∈ densitySpace (measureTrace μ))
    (hg : g ∈ densitySpace (measureTrace μ)) :
    buresDist (measureTrace μ) f g = Real.sqrt (1 - ∫ x, Real.sqrt ((f x).re * (g x).re) ∂μ) ∧
      buresDist (measureTrace μ) f g =
        Real.sqrt ((1 / 2) * ∫ x, (Real.sqrt (f x).re - Real.sqrt (g x).re) ^ 2 ∂μ) := by
  have h1 : buresDist (measureTrace μ) f g =
      Real.sqrt (1 - ∫ x, Real.sqrt ((f x).re * (g x).re) ∂μ) := by
    rw [buresDist_def, fidelity_measureTrace_eq_integral μ hf.1 hg.1]
  refine ⟨h1, ?_⟩
  rw [h1]
  congr 1
  have hf_c : Integrable (fun x : X ↦ f x) μ := integrable_comp_zeroAtInfty μ (.id ℂ ℂ) f
  have hg_c : Integrable (fun x : X ↦ g x) μ := integrable_comp_zeroAtInfty μ (.id ℂ ℂ) g
  have hf_int : Integrable (fun x : X ↦ (f x).re) μ := hf_c.re
  have hg_int : Integrable (fun x : X ↦ (g x).re) μ := hg_c.re
  have hfg_int : Integrable (fun x : X ↦ Real.sqrt ((f x).re * (g x).re)) μ := by
    have h := (integrable_comp_zeroAtInfty μ (.id ℂ ℂ) (CFC.abs (CFC.sqrt f * CFC.sqrt g))).re
    exact h.congr (Filter.Eventually.of_forall fun x ↦ by
      change ((CFC.abs (CFC.sqrt f * CFC.sqrt g)) x).re = _
      rw [abs_sqrt_mul_sqrt_apply hf.1 hg.1 x, Complex.ofReal_re])
  have hf_re_int_eq : ∫ x, (f x).re ∂μ = 1 := by
    have h : (∫ x, f x ∂μ).re = 1 := by
      simpa [measureTrace_apply] using congrArg Complex.re hf.2
    exact (integral_re hf_c).trans h
  have hg_re_int_eq : ∫ x, (g x).re ∂μ = 1 := by
    have h : (∫ x, g x ∂μ).re = 1 := by
      simpa [measureTrace_apply] using congrArg Complex.re hg.2
    exact (integral_re hg_c).trans h
  have hsq_eq : (fun x : X ↦ (Real.sqrt (f x).re - Real.sqrt (g x).re) ^ 2) =
      fun x : X ↦ ((f x).re + (g x).re) - 2 * Real.sqrt ((f x).re * (g x).re) := by
    ext x
    have hfx : 0 ≤ (f x).re :=
      (Complex.nonneg_iff.mp (zeroAtInfty_nonneg_apply hf.1 x)).1
    have hgx : 0 ≤ (g x).re :=
      (Complex.nonneg_iff.mp (zeroAtInfty_nonneg_apply hg.1 x)).1
    rw [sub_sq, Real.sq_sqrt hfx, Real.sq_sqrt hgx, Real.sqrt_mul hfx]
    ring
  have hfg_sum_int : Integrable (fun x : X ↦ (f x).re + (g x).re) μ := hf_int.add hg_int
  have h2fg_int : Integrable (fun x : X ↦ 2 * Real.sqrt ((f x).re * (g x).re)) μ :=
    hfg_int.const_mul 2
  rw [hsq_eq, integral_sub hfg_sum_int h2fg_int,
    integral_add hf_int hg_int, integral_const_mul, hf_re_int_eq, hg_re_int_eq]
  ring

end Hellinger

section ScalarLift

variable {X : Type*} [TopologicalSpace X]

/-- Scalar-multiple lift `x ↦ (g x * (ρ 1)⁻¹) • 1` from `C₀(X, ℂ)` into `C₀(X, A)` for a unital
C⋆-algebra `A` and a positive continuous linear functional `ρ : A →P[ℂ] ℂ`. -/
@[expose]
def scalarLift {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (ρ : A →P[ℂ] ℂ) (g : C₀(X, ℂ)) : C₀(X, A) where
  toFun x := (g x * (ρ 1)⁻¹) • (1 : A)
  continuous_toFun := ((g.continuous.mul continuous_const).smul continuous_const)
  zero_at_infty' := by
    have h0 : ((0 : ℂ) * (ρ 1)⁻¹) • (1 : A) = 0 := by simp
    rw [← h0]
    exact ((g.zero_at_infty'.mul_const (ρ 1)⁻¹).smul_const (1 : A))

@[simp, grind =]
theorem scalarLift_apply {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (ρ : A →P[ℂ] ℂ) (g : C₀(X, ℂ)) (x : X) :
    scalarLift ρ g x = (g x * (ρ 1)⁻¹) • (1 : A) := rfl

/-- On a nontrivial unital C⋆-algebra, any faithful positive functional `ρ` satisfies `ρ 1 ≠ 0`. -/
theorem IsFaithful.map_one_ne_zero {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nontrivial A] {ρ : A →P[ℂ] ℂ} (hρ : IsFaithful ρ) :
    ρ 1 ≠ 0 :=
  fun h0 ↦ one_ne_zero (hρ 1 zero_le_one h0)

/-- On a nontrivial unital C⋆-algebra, any faithful positive functional `ρ` satisfies
`0 < (ρ 1).re`. -/
theorem IsFaithful.map_one_re_pos {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nontrivial A] {ρ : A →P[ℂ] ℂ} (hρ : IsFaithful ρ) :
    0 < (ρ 1).re :=
  hρ.map_re_pos_of_nonneg_of_ne_zero zero_le_one one_ne_zero

/-- `scalarLift ρ` is additive in `g`. -/
theorem scalarLift_add {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (ρ : A →P[ℂ] ℂ) (g₁ g₂ : C₀(X, ℂ)) :
    scalarLift ρ (g₁ + g₂) = scalarLift ρ g₁ + scalarLift ρ g₂ := by
  ext x
  change ((g₁ x + g₂ x) * (ρ 1)⁻¹) • (1 : A) =
    (g₁ x * (ρ 1)⁻¹) • (1 : A) + (g₂ x * (ρ 1)⁻¹) • (1 : A)
  rw [add_mul, add_smul]

/-- `scalarLift ρ` preserves subtraction in `g`. -/
theorem scalarLift_sub {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (ρ : A →P[ℂ] ℂ) (g₁ g₂ : C₀(X, ℂ)) :
    scalarLift ρ (g₁ - g₂) = scalarLift ρ g₁ - scalarLift ρ g₂ := by
  ext x
  change ((g₁ x - g₂ x) * (ρ 1)⁻¹) • (1 : A) =
    (g₁ x * (ρ 1)⁻¹) • (1 : A) - (g₂ x * (ρ 1)⁻¹) • (1 : A)
  rw [sub_mul, sub_smul]

/-- `scalarLift ρ` preserves nonnegativity in `C₀(X, A)`. -/
theorem scalarLift_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ρ : A →P[ℂ] ℂ) {g : C₀(X, ℂ)} (hg : 0 ≤ g) :
    0 ≤ scalarLift ρ g := by
  rw [zeroAtInfty_nonneg_iff]
  intro x
  rw [scalarLift_apply]
  have hgx : 0 ≤ g x := zeroAtInfty_nonneg_apply hg x
  have hρ1 : 0 ≤ ρ 1 := ρ.map_nonneg zero_le_one
  have hgx_re : g x = ((g x).re : ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp hgx).2.symm
  have hρ1_re : ρ 1 = ((ρ 1).re : ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp hρ1).2.symm
  have hprod : g x * (ρ 1)⁻¹ = (((g x).re * ((ρ 1).re)⁻¹ : ℝ) : ℂ) := by
    calc g x * (ρ 1)⁻¹ = ((g x).re : ℂ) * (((ρ 1).re : ℂ))⁻¹ := by rw [← hgx_re, ← hρ1_re]
      _ = (((g x).re * ((ρ 1).re)⁻¹ : ℝ) : ℂ) := by rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
  rw [hprod]
  exact smul_nonneg
    (Complex.zero_le_real.mpr
      (mul_nonneg (Complex.nonneg_iff.mp hgx).1 (inv_nonneg.mpr (Complex.nonneg_iff.mp hρ1).1)))
    zero_le_one

/-- Pointwise evaluation of `CFC.sqrt (scalarLift ρ g)` for nonnegative `g`. -/
theorem sqrt_scalarLift_apply {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ρ : A →P[ℂ] ℂ) {g : C₀(X, ℂ)} (hg : 0 ≤ g) (x : X) :
    (CFC.sqrt (scalarLift ρ g)) x =
      ((Real.sqrt ((g x).re * ((ρ 1).re)⁻¹) : ℝ) : ℂ) • (1 : A) := by
  rw [zeroAtInfty_sqrt_apply_general _ (scalarLift_nonneg ρ hg) x, scalarLift_apply]
  have hgx : 0 ≤ g x := zeroAtInfty_nonneg_apply hg x
  have hρ1 : 0 ≤ ρ 1 := ρ.map_nonneg zero_le_one
  have hgx_re : g x = ((g x).re : ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp hgx).2.symm
  have hρ1_re : ρ 1 = ((ρ 1).re : ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp hρ1).2.symm
  have hprod : g x * (ρ 1)⁻¹ = (((g x).re * ((ρ 1).re)⁻¹ : ℝ) : ℂ) := by
    calc g x * (ρ 1)⁻¹ = ((g x).re : ℂ) * (((ρ 1).re : ℂ))⁻¹ := by rw [← hgx_re, ← hρ1_re]
      _ = (((g x).re * ((ρ 1).re)⁻¹ : ℝ) : ℂ) := by rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
  have hnn : 0 ≤ (g x).re * ((ρ 1).re)⁻¹ :=
    mul_nonneg (Complex.nonneg_iff.mp hgx).1 (inv_nonneg.mpr (Complex.nonneg_iff.mp hρ1).1)
  rw [hprod]
  refine CFC.sqrt_unique ?_
    (smul_nonneg (Complex.zero_le_real.mpr (Real.sqrt_nonneg _)) zero_le_one)
  rw [smul_mul_smul_comm, one_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]

/-- Pointwise evaluation of `CFC.abs (CFC.sqrt (scalarLift ρ g₁) * CFC.sqrt (scalarLift ρ g₂))`
for nonnegative `g₁, g₂`. -/
theorem abs_sqrt_mul_sqrt_scalarLift_apply {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ρ : A →P[ℂ] ℂ) {g₁ g₂ : C₀(X, ℂ)} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (x : X) :
    (CFC.abs (CFC.sqrt (scalarLift ρ g₁) * CFC.sqrt (scalarLift ρ g₂))) x =
      ((Real.sqrt ((g₁ x).re * (g₂ x).re) * ((ρ 1).re)⁻¹ : ℝ) : ℂ) • (1 : A) := by
  have hg₁x : 0 ≤ (g₁ x).re :=
    (Complex.nonneg_iff.mp (zeroAtInfty_nonneg_apply hg₁ x)).1
  have hg₂x : 0 ≤ (g₂ x).re :=
    (Complex.nonneg_iff.mp (zeroAtInfty_nonneg_apply hg₂ x)).1
  have hρ1 : 0 ≤ (ρ 1).re := (Complex.nonneg_iff.mp (ρ.map_nonneg zero_le_one)).1
  have hprod_eq : (CFC.sqrt (scalarLift ρ g₁) * CFC.sqrt (scalarLift ρ g₂)) x =
      ((Real.sqrt ((g₁ x).re * (g₂ x).re) * ((ρ 1).re)⁻¹ : ℝ) : ℂ) • (1 : A) := by
    change (CFC.sqrt (scalarLift ρ g₁)) x * (CFC.sqrt (scalarLift ρ g₂)) x = _
    rw [sqrt_scalarLift_apply ρ hg₁ x, sqrt_scalarLift_apply ρ hg₂ x,
      smul_mul_smul_comm, one_mul, ← Complex.ofReal_mul,
      ← Real.sqrt_mul (mul_nonneg hg₁x (inv_nonneg.mpr hρ1))]
    have hrew : (g₁ x).re * ((ρ 1).re)⁻¹ * ((g₂ x).re * ((ρ 1).re)⁻¹) =
        ((g₁ x).re * (g₂ x).re) * (((ρ 1).re)⁻¹ ^ 2) := by ring
    rw [hrew, Real.sqrt_mul (mul_nonneg hg₁x hg₂x), Real.sqrt_sq (inv_nonneg.mpr hρ1)]
  rw [zeroAtInfty_abs_apply_general, hprod_eq,
    CFC.abs_of_nonneg _
      (smul_nonneg
        (Complex.zero_le_real.mpr (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr hρ1)))
        zero_le_one)]

/-- Exact C⋆-norm scaling of `scalarLift ρ` on a nontrivial unital C⋆-algebra:
`‖scalarLift ρ g‖ = ‖ρ 1‖⁻¹ * ‖g‖`. -/
theorem norm_scalarLift {A : Type*} [CStarAlgebra A] [PartialOrder A] [Nontrivial A]
    (ρ : A →P[ℂ] ℂ) (g : C₀(X, ℂ)) :
    ‖scalarLift ρ g‖ = ‖ρ 1‖⁻¹ * ‖g‖ := by
  have hpt : ∀ x : X, ‖scalarLift ρ g x‖ = ‖ρ 1‖⁻¹ * ‖g x‖ := fun x ↦ by
    rw [scalarLift_apply, norm_smul, norm_one, mul_one, norm_mul, norm_inv, mul_comm]
  refine le_antisymm ?_ ?_
  · refine (ZeroAtInftyContinuousMap.norm_le
      (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))).mpr fun x ↦ ?_
    rw [hpt x]
    exact mul_le_mul_of_nonneg_left (ZeroAtInftyContinuousMap.norm_coe_le_norm g x)
      (inv_nonneg.mpr (norm_nonneg _))
  · by_cases hρ0 : ρ 1 = 0
    · simp [hρ0]
    · have hpos : 0 < ‖ρ 1‖ := norm_pos_iff.mpr hρ0
      refine (inv_mul_le_iff₀ hpos).mpr ?_
      refine (ZeroAtInftyContinuousMap.norm_le
        (mul_nonneg hpos.le (norm_nonneg _))).mpr fun x ↦ ?_
      have hx := ZeroAtInftyContinuousMap.norm_coe_le_norm (scalarLift ρ g) x
      rw [hpt x] at hx
      calc ‖g x‖ = ‖ρ 1‖ * (‖ρ 1‖⁻¹ * ‖g x‖) := by
            rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
        _ ≤ ‖ρ 1‖ * ‖scalarLift ρ g‖ := mul_le_mul_of_nonneg_left hx hpos.le

/-- Exact C⋆-norm distance scaling under `scalarLift ρ`:
`‖scalarLift ρ g₁ - scalarLift ρ g₂‖ = ‖ρ 1‖⁻¹ * ‖g₁ - g₂‖`. -/
theorem norm_sub_scalarLift {A : Type*} [CStarAlgebra A] [PartialOrder A] [Nontrivial A]
    (ρ : A →P[ℂ] ℂ) (g₁ g₂ : C₀(X, ℂ)) :
    ‖scalarLift ρ g₁ - scalarLift ρ g₂‖ = ‖ρ 1‖⁻¹ * ‖g₁ - g₂‖ := by
  rw [← scalarLift_sub, norm_scalarLift]

variable [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Evaluating `integralTrace μ ρ` on `scalarLift ρ g` recovers `measureTrace μ g` whenever
`ρ 1 ≠ 0`. -/
theorem integralTrace_scalarLift {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (μ : Measure X) [IsFiniteMeasure μ]
    {ρ : A →P[ℂ] ℂ} (hρ1 : ρ 1 ≠ 0) (g : C₀(X, ℂ)) :
    integralTrace μ ρ (scalarLift ρ g) = measureTrace μ g := by
  rw [integralTrace_apply, measureTrace_apply]
  congr 1 with x
  rw [scalarLift_apply, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hρ1, mul_one]

/-- If `ρ 1 ≠ 0` and `g` lies in `densitySpace (measureTrace μ)`, then `scalarLift ρ g` lies in
`densitySpace (integralTrace μ ρ)`. -/
theorem scalarLift_mem_densitySpace {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (μ : Measure X) [IsFiniteMeasure μ]
    {ρ : A →P[ℂ] ℂ} (hρ1 : ρ 1 ≠ 0) {g : C₀(X, ℂ)}
    (hg : g ∈ densitySpace (measureTrace μ)) :
    scalarLift ρ g ∈ densitySpace (integralTrace μ ρ) :=
  ⟨scalarLift_nonneg ρ hg.1, (integralTrace_scalarLift μ hρ1 g).trans hg.2⟩

/-- Fidelity of lifted nonnegative elements equals the commutative fidelity whenever `ρ 1 ≠ 0`. -/
theorem fidelity_scalarLift {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (μ : Measure X) [IsFiniteMeasure μ]
    {ρ : A →P[ℂ] ℂ} (hρ1 : ρ 1 ≠ 0) {g₁ g₂ : C₀(X, ℂ)} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) :
    fidelity (integralTrace μ ρ) (scalarLift ρ g₁) (scalarLift ρ g₂) =
      fidelity (measureTrace μ) g₁ g₂ := by
  have hρ1_nn : 0 ≤ ρ 1 := ρ.map_nonneg zero_le_one
  have hρ1_re_eq : ρ 1 = ((ρ 1).re : ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp hρ1_nn).2.symm
  have hρ1_re_ne : (ρ 1).re ≠ 0 := by
    intro h0
    apply hρ1
    rw [hρ1_re_eq, h0, Complex.ofReal_zero]
  rw [fidelity_def, integralTrace_apply, fidelity_measureTrace_eq_integral μ hg₁ hg₂]
  have hfun : (fun x : X ↦
      ρ ((CFC.abs (CFC.sqrt (scalarLift ρ g₁) * CFC.sqrt (scalarLift ρ g₂))) x)) =
      fun x : X ↦ (Real.sqrt ((g₁ x).re * (g₂ x).re) : ℂ) := by
    ext x
    rw [abs_sqrt_mul_sqrt_scalarLift_apply ρ hg₁ hg₂ x, map_smul, smul_eq_mul]
    calc ((Real.sqrt ((g₁ x).re * (g₂ x).re) * ((ρ 1).re)⁻¹ : ℝ) : ℂ) * ρ 1
        = ((Real.sqrt ((g₁ x).re * (g₂ x).re) * ((ρ 1).re)⁻¹ : ℝ) : ℂ) * ((ρ 1).re : ℂ) := by
            rw [← hρ1_re_eq]
      _ = ((Real.sqrt ((g₁ x).re * (g₂ x).re) * ((ρ 1).re)⁻¹ * (ρ 1).re : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul]
      _ = (Real.sqrt ((g₁ x).re * (g₂ x).re) : ℂ) := by
            rw [mul_assoc, inv_mul_cancel₀ hρ1_re_ne, mul_one]
  rw [hfun, integral_complex_ofReal, Complex.ofReal_re]

/-- `scalarLift ρ` is Bures-isometric from `densitySpace (measureTrace μ)` into
`densitySpace (integralTrace μ ρ)` whenever `ρ 1 ≠ 0`. -/
theorem buresDist_scalarLift {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (μ : Measure X) [IsFiniteMeasure μ]
    {ρ : A →P[ℂ] ℂ} (hρ1 : ρ 1 ≠ 0) {g₁ g₂ : C₀(X, ℂ)}
    (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) :
    buresDist (integralTrace μ ρ) (scalarLift ρ g₁) (scalarLift ρ g₂) =
      buresDist (measureTrace μ) g₁ g₂ := by
  rw [buresDist_def, buresDist_def, fidelity_scalarLift μ hρ1 hg₁ hg₂]

/-- Lifting a commutative sequence `(gₙ)` in `densitySpace (measureTrace μ)` that converges in Bures
distance to `g` while failing to converge in C⋆-norm yields a sequence `(scalarLift ρ gₙ)` in
`densitySpace (integralTrace μ ρ)` that converges in Bures distance to `scalarLift ρ g` while
failing to converge in C⋆-norm. -/
theorem tendsto_buresDist_and_not_tendsto_norm_scalarLift
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (μ : Measure X) [IsFiniteMeasure μ] {ρ : A →P[ℂ] ℂ} (hρ : IsFaithful ρ)
    {seq : ℕ → C₀(X, ℂ)} {g : C₀(X, ℂ)}
    (hseq : ∀ n : ℕ, seq n ∈ densitySpace (measureTrace μ))
    (hg : g ∈ densitySpace (measureTrace μ))
    (hbures : Tendsto (fun n ↦ buresDist (measureTrace μ) (seq n) g) atTop (𝓝 0))
    (hnorm : ¬ Tendsto seq atTop (𝓝 g)) :
    (∀ n : ℕ, scalarLift ρ (seq n) ∈ densitySpace (integralTrace μ ρ)) ∧
      scalarLift ρ g ∈ densitySpace (integralTrace μ ρ) ∧
      Tendsto (fun n ↦ buresDist (integralTrace μ ρ) (scalarLift ρ (seq n)) (scalarLift ρ g))
        atTop (𝓝 0) ∧
      ¬ Tendsto (fun n ↦ scalarLift ρ (seq n)) atTop (𝓝 (scalarLift ρ g)) := by
  have hρ1 : ρ 1 ≠ 0 := hρ.map_one_ne_zero
  refine ⟨fun n ↦ scalarLift_mem_densitySpace μ hρ1 (hseq n),
    scalarLift_mem_densitySpace μ hρ1 hg, ?_, ?_⟩
  · refine hbures.congr fun n ↦ ?_
    exact (buresDist_scalarLift μ hρ1 (hseq n).1 hg.1).symm
  · intro hlim
    apply hnorm
    rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
    have hmul := hlim.const_mul ‖ρ 1‖
    rw [mul_zero] at hmul
    refine hmul.congr fun n ↦ ?_
    rw [norm_sub_scalarLift, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hρ1), one_mul]

/-- If a sequence `(seq n)` of nonnegative functions in `C₀(X, ℂ)` has pairwise Bures distance `1`
with respect to `measureTrace μ`, then the lifted sequence `n ↦ scalarLift ρ (seq n)` has pairwise
Bures distance `1` with respect to `integralTrace μ ρ` and admits no subsequence converging in Bures
distance to any element of `densitySpace (integralTrace μ ρ)` when `ρ` is a faithful trace. -/
theorem pairwise_buresDist_eq_one_and_no_subseq_scalarLift
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (μ : Measure X) [IsFiniteMeasure μ] {ρ : A →P[ℂ] ℂ} (hρ : IsFaithfulTrace ρ)
    {seq : ℕ → C₀(X, ℂ)} (hseq : ∀ n : ℕ, seq n ∈ densitySpace (measureTrace μ))
    (hdist : ∀ m n : ℕ, m ≠ n → buresDist (measureTrace μ) (seq m) (seq n) = 1) :
    (∀ n : ℕ, scalarLift ρ (seq n) ∈ densitySpace (integralTrace μ ρ)) ∧
      (∀ m n : ℕ, m ≠ n →
        buresDist (integralTrace μ ρ) (scalarLift ρ (seq m)) (scalarLift ρ (seq n)) = 1) ∧
      ¬ ∃ (φ : ℕ → ℕ), StrictMono φ ∧
        ∃ a ∈ densitySpace (integralTrace μ ρ),
          Tendsto (fun k ↦ buresDist (integralTrace μ ρ) (scalarLift ρ (seq (φ k))) a)
            atTop (𝓝 0) := by
  have hρ1 : ρ 1 ≠ 0 := hρ.2.map_one_ne_zero
  have hmem : ∀ n : ℕ, scalarLift ρ (seq n) ∈ densitySpace (integralTrace μ ρ) :=
    fun n ↦ scalarLift_mem_densitySpace μ hρ1 (hseq n)
  have hpair : ∀ m n : ℕ, m ≠ n →
      buresDist (integralTrace μ ρ) (scalarLift ρ (seq m)) (scalarLift ρ (seq n)) = 1 :=
    fun m n hmn ↦ (buresDist_scalarLift μ hρ1 (hseq m).1 (hseq n).1).trans (hdist m n hmn)
  refine ⟨hmem, hpair, ?_⟩
  rintro ⟨φ, hφ, a, ha, hconv⟩
  let τ := unitizePCLM (integralTrace μ ρ)
  have hτ_tr : ∀ x y, τ (x * y) = τ (y * x) :=
    isTrace_unitizePCLM (isTrace_integralTrace μ hρ.1)
  have hbures_u : ∀ x y : C₀(X, A),
      buresDist τ (x : C₀(X, A)⁺¹) (y : C₀(X, A)⁺¹) = buresDist (integralTrace μ ρ) x y := by
    intro x y
    rw [buresDist_def, buresDist_def, fidelity_def, fidelity_def,
      Unitization.sqrt_inr, Unitization.sqrt_inr, ← Unitization.inr_mul, unitization_abs_inr,
      unitizePCLM_inr]
  have hlt : ∀ᶠ k in atTop,
      buresDist (integralTrace μ ρ) (scalarLift ρ (seq (φ k))) a < 1 / 3 :=
    (tendsto_order.mp hconv).2 (1 / 3) (by norm_num)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hlt
  have hdK : buresDist (integralTrace μ ρ) (scalarLift ρ (seq (φ K))) a < 1 / 3 := hK K le_rfl
  have hdK1 : buresDist (integralTrace μ ρ) (scalarLift ρ (seq (φ (K + 1)))) a < 1 / 3 :=
    hK (K + 1) (Nat.le_succ K)
  have hne : φ K ≠ φ (K + 1) := (hφ (Nat.lt_succ_self K)).ne
  have hone : buresDist (integralTrace μ ρ)
      (scalarLift ρ (seq (φ K))) (scalarLift ρ (seq (φ (K + 1)))) = 1 := hpair _ _ hne
  have htri : buresDist τ ((scalarLift ρ (seq (φ K)) : C₀(X, A)) : C₀(X, A)⁺¹)
      ((scalarLift ρ (seq (φ (K + 1))) : C₀(X, A)) : C₀(X, A)⁺¹) ≤
      buresDist τ ((scalarLift ρ (seq (φ K)) : C₀(X, A)) : C₀(X, A)⁺¹) (a : C₀(X, A)⁺¹) +
        buresDist τ (a : C₀(X, A)⁺¹)
          ((scalarLift ρ (seq (φ (K + 1))) : C₀(X, A)) : C₀(X, A)⁺¹) := by
    have hm1 := inr_mem_densitySpace_unitizePCLM (hmem (φ K))
    have hm2 := inr_mem_densitySpace_unitizePCLM (hmem (φ (K + 1)))
    have hma := inr_mem_densitySpace_unitizePCLM ha
    exact buresDist_triangle_unital τ hτ_tr hm1.1 hm2.1 hma.1 hm1.2 hm2.2 hma.2
  have hcomm : buresDist τ (a : C₀(X, A)⁺¹)
      ((scalarLift ρ (seq (φ (K + 1))) : C₀(X, A)) : C₀(X, A)⁺¹) =
      buresDist τ ((scalarLift ρ (seq (φ (K + 1))) : C₀(X, A)) : C₀(X, A)⁺¹) (a : C₀(X, A)⁺¹) :=
    buresDist_comm_unital τ hτ_tr _ _
  rw [hcomm, hbures_u, hbures_u, hbures_u, hone] at htri
  linarith

end ScalarLift

section NonCompactCriterion

private lemma not_totallyBounded_and_not_compact_of_pairwise_dist_one
    {α : Type*} [MetricSpace α] {x : ℕ → α}
    (hdist : ∀ m n : ℕ, m ≠ n → dist (x m) (x n) = 1) :
    (¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun k ↦ x (φ k))) ∧
      (¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a : α, Tendsto (fun k ↦ dist (x (φ k)) a) atTop (𝓝 0)) ∧
      ¬ TotallyBounded (Set.univ : Set α) ∧
      ¬ CompactSpace α := by
  have hno_cauchy : ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun k ↦ x (φ k)) := by
    rintro ⟨φ, hφ, hcauchy⟩
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hcauchy (1 / 2) (by norm_num)
    have hlt := hK K le_rfl (K + 1) (Nat.le_succ K)
    rw [hdist (φ K) (φ (K + 1)) (hφ (Nat.lt_succ_self K)).ne] at hlt
    linarith
  have hno_conv : ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a : α,
      Tendsto (fun k ↦ dist (x (φ k)) a) atTop (𝓝 0) := by
    rintro ⟨φ, hφ, a, hconv⟩
    apply hno_cauchy
    refine ⟨φ, hφ, ?_⟩
    have hlim : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 a) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hconv) ε hε
      refine ⟨K, fun k hk ↦ ?_⟩
      have hk' := hK k hk
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hk'
    exact hlim.cauchySeq
  have hnot_tb : ¬ TotallyBounded (Set.univ : Set α) := by
    intro htb
    obtain ⟨t, ht_fin, hcov⟩ := Metric.totallyBounded_iff.mp htb (1 / 3) (by norm_num)
    have hmap : ∀ n : ℕ, ∃ y : t, x n ∈ Metric.ball y.1 (1 / 3) := by
      intro n
      have hmem : x n ∈ ⋃ y ∈ t, Metric.ball y (1 / 3) := hcov (Set.mem_univ _)
      rcases Set.mem_iUnion₂.mp hmem with ⟨y, hyt, hball⟩
      exact ⟨⟨y, hyt⟩, hball⟩
    choose f hf using hmap
    have : Finite t := ht_fin.to_subtype
    obtain ⟨m, n, hmn, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have hm : dist (x m) (f m).1 < 1 / 3 := hf m
    have hn : dist (x n) (f m).1 < 1 / 3 := by
      rw [hfeq]
      exact hf n
    have htri : dist (x m) (x n) ≤ dist (x m) (f m).1 + dist (f m).1 (x n) :=
      dist_triangle _ _ _
    rw [hdist m n hmn, dist_comm (f m).1 (x n)] at htri
    linarith
  have hnot_comp : ¬ CompactSpace α := fun _ ↦ hnot_tb isCompact_univ.totallyBounded
  exact ⟨hno_cauchy, hno_conv, hnot_tb, hnot_comp⟩

/-- If a sequence `(seq n)` in `densitySpace τ` has pairwise Bures distance `1`, then it has no
Bures-Cauchy subsequence, no Bures-convergent subsequence, and `(densitySpace τ, buresMetricSpace)`
is neither totally bounded nor compact. -/
theorem not_totallyBounded_and_not_compact_of_pairwise_buresDist_one
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ)
    {seq : ℕ → A} (hseq : ∀ n : ℕ, seq n ∈ densitySpace τ)
    (hdist : ∀ m n : ℕ, m ≠ n → buresDist τ (seq m) (seq n) = 1) :
    (¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧
        @CauchySeq (densitySpace τ) ℕ (buresMetricSpace hτ).toUniformSpace _
          (fun k ↦ ⟨seq (φ k), hseq (φ k)⟩)) ∧
      (¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a ∈ densitySpace τ,
        Tendsto (fun k ↦ buresDist τ (seq (φ k)) a) atTop (𝓝 0)) ∧
      ¬ @TotallyBounded (densitySpace τ) (buresMetricSpace hτ).toUniformSpace Set.univ ∧
      ¬ @CompactSpace (densitySpace τ)
          (buresMetricSpace hτ).toUniformSpace.toTopologicalSpace := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    @not_totallyBounded_and_not_compact_of_pairwise_dist_one (densitySpace τ)
      (buresMetricSpace hτ) (fun n ↦ ⟨seq n, hseq n⟩) (fun m n hmn ↦ hdist m n hmn)
  refine ⟨h1, ?_, h3, h4⟩
  rintro ⟨φ, hφ, a, ha, hconv⟩
  exact h2 ⟨φ, hφ, ⟨a, ha⟩, hconv⟩

end NonCompactCriterion

namespace ContinuousMapOrder

/-- Scoped spectral partial order on `C(X, A)` for a compact space `X` and C⋆-algebra `A`. -/
scoped instance instPartialOrderContinuousMap {X A : Type*} [TopologicalSpace X] [CompactSpace X]
    [NonUnitalCStarAlgebra A] : PartialOrder C(X, A) :=
  CStarAlgebra.spectralOrder C(X, A)

/-- Scoped `StarOrderedRing` structure on `C(X, A)` for a compact space `X` and C⋆-algebra `A`. -/
scoped instance instStarOrderedRingContinuousMap {X A : Type*} [TopologicalSpace X] [CompactSpace X]
    [NonUnitalCStarAlgebra A] : StarOrderedRing C(X, A) :=
  CStarAlgebra.spectralOrderedRing C(X, A)

end ContinuousMapOrder

open scoped ContinuousMapOrder

section CompactSpaceBures

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- On a compact space `X`, the canonical identification `C(X, A) ≃⋆ₐ[ℂ] C₀(X, A)`. -/
@[expose]
def compactToZeroAtInftyEquiv {A : Type*} [NonUnitalCStarAlgebra A] :
    C(X, A) ≃⋆ₐ[ℂ] C₀(X, A) where
  toFun f := ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty f
  invFun g := g.toContinuousMap
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

@[simp, grind =]
theorem compactToZeroAtInftyEquiv_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (f : C(X, A)) (x : X) :
    compactToZeroAtInftyEquiv f x = f x := rfl

@[simp, grind =]
theorem compactToZeroAtInftyEquiv_symm_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (g : C₀(X, A)) (x : X) :
    compactToZeroAtInftyEquiv.symm g x = g x := rfl

/-- Nonnegativity in `C(X, A)` is equivalent to nonnegativity in `C₀(X, A)` via
`compactToZeroAtInftyEquiv`. -/
theorem compact_nonneg_iff_zeroAtInfty {A : Type*} [NonUnitalCStarAlgebra A] {f : C(X, A)} :
    0 ≤ f ↔ 0 ≤ compactToZeroAtInftyEquiv f :=
  ⟨fun hf ↦ map_nonneg (compactToZeroAtInftyEquiv (X := X) (A := A)).toNonUnitalStarAlgHom hf,
   fun hf ↦ by
     simpa using
       map_nonneg (compactToZeroAtInftyEquiv (X := X) (A := A)).symm.toNonUnitalStarAlgHom hf⟩

/-- Pointwise characterization of nonnegativity in `C(X, A)` for a compact space `X`. -/
theorem compact_nonneg_iff {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {f : C(X, A)} :
    0 ≤ f ↔ ∀ x : X, 0 ≤ f x := by
  rw [compact_nonneg_iff_zeroAtInfty, zeroAtInfty_nonneg_iff]
  rfl

/-- `compactToZeroAtInftyEquiv` commutes with `CFC.sqrt` on nonnegative elements. -/
theorem compactToZeroAtInftyEquiv_sqrt {A : Type*} [NonUnitalCStarAlgebra A]
    (f : C(X, A)) (hf : 0 ≤ f) :
    compactToZeroAtInftyEquiv (CFC.sqrt f) = CFC.sqrt (compactToZeroAtInftyEquiv f) := by
  symm
  refine CFC.sqrt_unique ?_ (compact_nonneg_iff_zeroAtInfty.mp (CFC.sqrt_nonneg f))
  rw [← map_mul, CFC.sqrt_mul_sqrt_self f hf]

/-- `compactToZeroAtInftyEquiv` commutes with `CFC.abs`. -/
theorem compactToZeroAtInftyEquiv_abs {A : Type*} [NonUnitalCStarAlgebra A] (f : C(X, A)) :
    compactToZeroAtInftyEquiv (CFC.abs f) = CFC.abs (compactToZeroAtInftyEquiv f) := by
  rw [CFC.abs, CFC.abs, compactToZeroAtInftyEquiv_sqrt _ (star_mul_self_nonneg f),
    map_mul, map_star]

/-- The integral trace `a ↦ ∫ x, ρ (a x) ∂μ` on the unital C⋆-algebra `C(X, A)` for a compact
space `X`, finite Borel measure `μ`, and positive continuous linear functional `ρ : A →P[ℂ] ℂ`. -/
@[expose]
def compactIntegralTrace [MeasurableSpace X] [OpensMeasurableSpace X]
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (μ : Measure X) [IsFiniteMeasure μ] (ρ : A →P[ℂ] ℂ) : C(X, A) →P[ℂ] ℂ :=
  PositiveContinuousLinearMap.mk₀
    ((integralTrace μ ρ : C₀(X, A) →L[ℂ] ℂ).comp
      (LinearMap.mkContinuous
        ({ toFun := fun f : C(X, A) ↦ compactToZeroAtInftyEquiv f
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } : C(X, A) →ₗ[ℂ] C₀(X, A))
        1 fun f ↦ by
          rw [one_mul]
          refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).mpr fun x ↦ ?_
          exact ContinuousMap.norm_coe_le_norm f x))
    fun a ha ↦ (integralTrace μ ρ).map_nonneg (compact_nonneg_iff_zeroAtInfty.mp ha)

@[simp, grind =]
theorem compactIntegralTrace_apply [MeasurableSpace X] [OpensMeasurableSpace X]
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (μ : Measure X) [IsFiniteMeasure μ] (ρ : A →P[ℂ] ℂ) (a : C(X, A)) :
    compactIntegralTrace μ ρ a = ∫ x, ρ (a x) ∂μ := rfl

theorem compactIntegralTrace_eq_integralTrace [MeasurableSpace X] [OpensMeasurableSpace X]
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (μ : Measure X) [IsFiniteMeasure μ] (ρ : A →P[ℂ] ℂ) (a : C(X, A)) :
    compactIntegralTrace μ ρ a = integralTrace μ ρ (compactToZeroAtInftyEquiv a) := rfl

theorem isFaithfulTrace_compactIntegralTrace [MeasurableSpace X] [OpensMeasurableSpace X]
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {ρ : A →P[ℂ] ℂ} (hρ : IsFaithfulTrace ρ) :
    IsFaithfulTrace (compactIntegralTrace μ ρ) := by
  have h := isFaithfulTrace_integralTrace μ hρ
  refine ⟨fun a b ↦ ?_, fun a ha h0 ↦ ?_⟩
  · simpa [compactIntegralTrace_eq_integralTrace, map_mul] using
      h.1 (compactToZeroAtInftyEquiv a) (compactToZeroAtInftyEquiv b)
  · have hzero := h.2 (compactToZeroAtInftyEquiv a) (compact_nonneg_iff_zeroAtInfty.mp ha) h0
    exact compactToZeroAtInftyEquiv.injective (by simpa using hzero)

/-- The canonical integral trace `f ↦ ∫ x, f x ∂μ` on `C(X, ℂ)` for a compact space `X`. -/
@[expose]
def compactMeasureTrace [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] : C(X, ℂ) →P[ℂ] ℂ :=
  compactIntegralTrace μ (PositiveContinuousLinearMap.id ℂ ℂ)

@[simp, grind =]
theorem compactMeasureTrace_apply [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : C(X, ℂ)) :
    compactMeasureTrace μ f = ∫ x, f x ∂μ := rfl

/-- Definitional characterization of `compactMeasureTrace`. -/
theorem compactMeasureTrace_def [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] :
    compactMeasureTrace μ = compactIntegralTrace μ (PositiveContinuousLinearMap.id ℂ ℂ) := rfl

theorem isFaithfulTrace_compactMeasureTrace [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    IsFaithfulTrace (compactMeasureTrace μ) :=
  isFaithfulTrace_compactIntegralTrace μ ⟨fun a b ↦ mul_comm a b, fun _ _ h0 ↦ h0⟩

theorem fidelity_compactIntegralTrace_eq [MeasurableSpace X] [OpensMeasurableSpace X]
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (μ : Measure X) [IsFiniteMeasure μ] (ρ : A →P[ℂ] ℂ)
    {f g : C(X, A)} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    fidelity (compactIntegralTrace μ ρ) f g =
      fidelity (integralTrace μ ρ) (compactToZeroAtInftyEquiv f)
        (compactToZeroAtInftyEquiv g) := by
  rw [fidelity_def, fidelity_def, compactIntegralTrace_eq_integralTrace,
    compactToZeroAtInftyEquiv_abs, map_mul,
    compactToZeroAtInftyEquiv_sqrt f hf, compactToZeroAtInftyEquiv_sqrt g hg]

theorem buresDist_compactIntegralTrace_eq [MeasurableSpace X] [OpensMeasurableSpace X]
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (μ : Measure X) [IsFiniteMeasure μ] (ρ : A →P[ℂ] ℂ)
    {f g : C(X, A)} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    buresDist (compactIntegralTrace μ ρ) f g =
      buresDist (integralTrace μ ρ) (compactToZeroAtInftyEquiv f)
        (compactToZeroAtInftyEquiv g) := by
  rw [buresDist_def, buresDist_def, fidelity_compactIntegralTrace_eq μ ρ hf hg]

/-- Scalar-multiple lift `x ↦ (g x * (ρ 1)⁻¹) • 1` from `C(X, ℂ)` into `C(X, A)` on a compact
space `X`. -/
@[expose]
def compactScalarLift {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (ρ : A →P[ℂ] ℂ) (g : C(X, ℂ)) : C(X, A) :=
  compactToZeroAtInftyEquiv.symm (scalarLift ρ (compactToZeroAtInftyEquiv g))

@[simp, grind =]
theorem compactScalarLift_apply {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (ρ : A →P[ℂ] ℂ) (g : C(X, ℂ)) (x : X) :
    compactScalarLift ρ g x = (g x * (ρ 1)⁻¹) • (1 : A) := rfl

theorem compactScalarLift_mem_densitySpace [MeasurableSpace X] [OpensMeasurableSpace X]
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (μ : Measure X) [IsFiniteMeasure μ] {ρ : A →P[ℂ] ℂ} (hρ1 : ρ 1 ≠ 0)
    {g : C(X, ℂ)} (hg : g ∈ densitySpace (compactMeasureTrace μ)) :
    compactScalarLift ρ g ∈ densitySpace (compactIntegralTrace μ ρ) := by
  have hg' : compactToZeroAtInftyEquiv g ∈ densitySpace (measureTrace μ) :=
    ⟨compact_nonneg_iff_zeroAtInfty.mp hg.1, hg.2⟩
  have hl := scalarLift_mem_densitySpace μ hρ1 hg'
  refine ⟨compact_nonneg_iff_zeroAtInfty.mpr ?_, ?_⟩
  · simpa [compactScalarLift] using hl.1
  · simpa [compactIntegralTrace_eq_integralTrace, compactScalarLift] using hl.2

theorem buresDist_compactScalarLift [MeasurableSpace X] [OpensMeasurableSpace X]
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (μ : Measure X) [IsFiniteMeasure μ] {ρ : A →P[ℂ] ℂ} (hρ1 : ρ 1 ≠ 0)
    {g₁ g₂ : C(X, ℂ)} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) :
    buresDist (compactIntegralTrace μ ρ) (compactScalarLift ρ g₁) (compactScalarLift ρ g₂) =
      buresDist (compactMeasureTrace μ) g₁ g₂ := by
  have h1 : 0 ≤ compactScalarLift ρ g₁ := compact_nonneg_iff_zeroAtInfty.mpr
    (by simpa [compactScalarLift] using
      scalarLift_nonneg ρ (compact_nonneg_iff_zeroAtInfty.mp hg₁))
  have h2 : 0 ≤ compactScalarLift ρ g₂ := compact_nonneg_iff_zeroAtInfty.mpr
    (by simpa [compactScalarLift] using
      scalarLift_nonneg ρ (compact_nonneg_iff_zeroAtInfty.mp hg₂))
  rw [buresDist_compactIntegralTrace_eq μ ρ h1 h2, compactMeasureTrace,
    buresDist_compactIntegralTrace_eq μ (PositiveContinuousLinearMap.id ℂ ℂ) hg₁ hg₂]
  simpa [compactScalarLift, measureTrace] using
    buresDist_scalarLift μ hρ1 (compact_nonneg_iff_zeroAtInfty.mp hg₁)
      (compact_nonneg_iff_zeroAtInfty.mp hg₂)

theorem fidelity_compactMeasureTrace_eq_integral [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f g : C(X, ℂ)} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    fidelity (compactMeasureTrace μ) f g = ∫ x, Real.sqrt ((f x).re * (g x).re) ∂μ := by
  rw [compactMeasureTrace, fidelity_compactIntegralTrace_eq μ _ hf hg,
    show integralTrace μ (PositiveContinuousLinearMap.id ℂ ℂ) = measureTrace μ from rfl,
    fidelity_measureTrace_eq_integral μ (compact_nonneg_iff_zeroAtInfty.mp hf)
      (compact_nonneg_iff_zeroAtInfty.mp hg)]
  rfl

theorem compact_scalarLift_pairwise_buresDist_one_criterion
    [MeasurableSpace X] [OpensMeasurableSpace X] {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nontrivial A] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {ρ : A →P[ℂ] ℂ} (hρ : IsFaithfulTrace ρ) {seq : ℕ → C(X, ℂ)}
    (hseq : ∀ n : ℕ, seq n ∈ densitySpace (compactMeasureTrace μ))
    (hdist : ∀ m n : ℕ, m ≠ n → buresDist (compactMeasureTrace μ) (seq m) (seq n) = 1) :
    let τ := compactIntegralTrace μ ρ
    let hτ : IsFaithfulTrace τ := isFaithfulTrace_compactIntegralTrace μ hρ
    (∀ n : ℕ, compactScalarLift ρ (seq n) ∈ densitySpace τ) ∧
      (∀ m n : ℕ, m ≠ n →
        buresDist τ (compactScalarLift ρ (seq m)) (compactScalarLift ρ (seq n)) = 1) ∧
      (¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a ∈ densitySpace τ,
        Tendsto (fun k ↦ buresDist τ (compactScalarLift ρ (seq (φ k))) a) atTop (𝓝 0)) ∧
      ¬ @TotallyBounded (densitySpace τ) (buresMetricSpace hτ).toUniformSpace Set.univ ∧
      ¬ @CompactSpace (densitySpace τ)
        (buresMetricSpace hτ).toUniformSpace.toTopologicalSpace := by
  intro τ hτ
  have hρ1 : ρ 1 ≠ 0 := hρ.2.map_one_ne_zero
  have hmem : ∀ n : ℕ, compactScalarLift ρ (seq n) ∈ densitySpace τ :=
    fun n ↦ compactScalarLift_mem_densitySpace μ hρ1 (hseq n)
  have hpair : ∀ m n : ℕ, m ≠ n →
      buresDist τ (compactScalarLift ρ (seq m)) (compactScalarLift ρ (seq n)) = 1 :=
    fun m n hmn ↦
      (buresDist_compactScalarLift μ hρ1 (hseq m).1 (hseq n).1).trans (hdist m n hmn)
  obtain ⟨_, hnosub, hntb, hncomp⟩ :=
    not_totallyBounded_and_not_compact_of_pairwise_buresDist_one hτ hmem hpair
  exact ⟨hmem, hpair, hnosub, hntb, hncomp⟩

end CompactSpaceBures

theorem scalarLift_pairwise_buresDist_one_criterion {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nontrivial A] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {ρ : A →P[ℂ] ℂ} (hρ : IsFaithfulTrace ρ) {seq : ℕ → C₀(X, ℂ)}
    (hseq : ∀ n : ℕ, seq n ∈ densitySpace (measureTrace μ))
    (hdist : ∀ m n : ℕ, m ≠ n → buresDist (measureTrace μ) (seq m) (seq n) = 1) :
    let τ := integralTrace μ ρ
    let hτ : IsFaithfulTrace τ := isFaithfulTrace_integralTrace μ hρ
    (∀ n : ℕ, scalarLift ρ (seq n) ∈ densitySpace τ) ∧
      (∀ m n : ℕ, m ≠ n →
        buresDist τ (scalarLift ρ (seq m)) (scalarLift ρ (seq n)) = 1) ∧
      (¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a ∈ densitySpace τ,
        Tendsto (fun k ↦ buresDist τ (scalarLift ρ (seq (φ k))) a) atTop (𝓝 0)) ∧
      ¬ @TotallyBounded (densitySpace τ) (buresMetricSpace hτ).toUniformSpace Set.univ ∧
      ¬ @CompactSpace (densitySpace τ)
        (buresMetricSpace hτ).toUniformSpace.toTopologicalSpace := by
  intro τ hτ
  obtain ⟨hmem, hpair, hnosub⟩ :=
    pairwise_buresDist_eq_one_and_no_subseq_scalarLift μ hρ hseq hdist
  obtain ⟨_, _, hntb, hncomp⟩ :=
    not_totallyBounded_and_not_compact_of_pairwise_buresDist_one hτ hmem hpair
  exact ⟨hmem, hpair, hnosub, hntb, hncomp⟩

/-! ### Lebesgue Measure on `(0, 1]` and `[0, 1]` and `C₀((0, 1], ℂ)` Constructors -/

section LebesgueIocIcc

/-- Lebesgue measure restricted to the half-open interval `(0, 1]`. -/
def lebesgueIoc : Measure (Set.Ioc (0 : ℝ) 1) := Measure.comap Subtype.val volume

instance instIsFiniteMeasureLebesgueIoc : IsFiniteMeasure lebesgueIoc where
  measure_univ_lt_top := by
    rw [lebesgueIoc, Measure.comap_apply _ Subtype.val_injective
      (fun _ hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Ioc).measurableSet_image.mpr hs)
      _ MeasurableSet.univ, Set.image_univ, Subtype.range_coe, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top

instance instIsOpenPosMeasureLebesgueIoc : lebesgueIoc.IsOpenPosMeasure where
  open_pos U hU hne := by
    obtain ⟨x, hxU⟩ := hne
    obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV_open x.1 hxU
    let a : ℝ := max 0 (x.1 - δ / 2)
    have ha_lt : a < x.1 := max_lt x.2.1 (by linarith)
    have hsub : Set.Ioc a x.1 ⊆ Subtype.val '' (Subtype.val ⁻¹' V : Set (Set.Ioc (0 : ℝ) 1)) :=
      fun y hy ↦ ⟨⟨y, lt_of_le_of_lt (le_max_left _ _) hy.1, hy.2.trans x.2.2⟩,
        hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                  have := lt_of_le_of_lt (le_max_right _ _) hy.1
                  constructor <;> linarith [hy.2]), rfl⟩
    rw [lebesgueIoc, Measure.comap_apply _ Subtype.val_injective
      (fun _ hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Ioc).measurableSet_image.mpr hs)
      _ (hV_open.measurableSet.preimage measurable_subtype_coe)]
    have hpos : 0 < volume (Set.Ioc a x.1) := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ha_lt)
    exact (lt_of_lt_of_le hpos (measure_mono hsub)).ne'

/-- Lebesgue integration trace on `C₀((0, 1], ℂ)`. -/
def lebesgueIocTrace : C₀(Set.Ioc (0 : ℝ) 1, ℂ) →P[ℂ] ℂ := measureTrace lebesgueIoc

@[simp, grind =]
theorem lebesgueIocTrace_apply (f : C₀(Set.Ioc (0 : ℝ) 1, ℂ)) :
    lebesgueIocTrace f = ∫ x, f x ∂lebesgueIoc := by rfl

/-- Definitional characterization of `lebesgueIocTrace`. -/
theorem lebesgueIocTrace_def :
    lebesgueIocTrace = measureTrace lebesgueIoc := by rfl

theorem isFaithfulTrace_lebesgueIocTrace : IsFaithfulTrace lebesgueIocTrace :=
  isFaithfulTrace_measureTrace lebesgueIoc

/-- Integration on `Set.Ioc (0 : ℝ) 1` against `lebesgueIoc` equals the interval integral over
`0..1`. -/
theorem integral_lebesgueIoc_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ x : Set.Ioc (0 : ℝ) 1, g x.1 ∂lebesgueIoc = ∫ x in (0 : ℝ)..1, g x := by
  rw [lebesgueIoc, MeasureTheory.integral_subtype_comap measurableSet_Ioc g,
    intervalIntegral.integral_of_le zero_le_one]

/-- Lebesgue measure restricted to the compact interval `[0, 1]`. -/
def lebesgueIcc : Measure (Set.Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume

instance instIsFiniteMeasureLebesgueIcc : IsFiniteMeasure lebesgueIcc where
  measure_univ_lt_top := by
    rw [lebesgueIcc, Measure.comap_apply _ Subtype.val_injective
      (fun _ hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
      _ MeasurableSet.univ, Set.image_univ, Subtype.range_coe, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top

instance instIsOpenPosMeasureLebesgueIcc : lebesgueIcc.IsOpenPosMeasure where
  open_pos U hU hne := by
    obtain ⟨x, hxU⟩ := hne
    obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV_open x.1 hxU
    rw [lebesgueIcc, Measure.comap_apply _ Subtype.val_injective
      (fun _ hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
      _ (hV_open.measurableSet.preimage measurable_subtype_coe)]
    by_cases hx0 : x.1 = 0
    · let b : ℝ := min 1 (δ / 2)
      have hb_pos : 0 < b := lt_min zero_lt_one (by positivity)
      have hsub : Set.Icc (0 : ℝ) b ⊆
          Subtype.val '' (Subtype.val ⁻¹' V : Set (Set.Icc (0 : ℝ) 1)) :=
        fun y hy ↦ ⟨⟨y, hy.1, hy.2.trans (min_le_left _ _)⟩,
          hball (by rw [Metric.mem_ball, Real.dist_eq, hx0, sub_zero, abs_lt]
                    have := hy.2.trans (min_le_right _ _)
                    constructor <;> linarith [hy.1]), rfl⟩
      have hpos : 0 < volume (Set.Icc (0 : ℝ) b) := by
        rw [Real.volume_Icc, sub_zero]; exact ENNReal.ofReal_pos.mpr hb_pos
      exact (lt_of_lt_of_le hpos (measure_mono hsub)).ne'
    · have hx_pos : 0 < x.1 := lt_of_le_of_ne x.2.1 (Ne.symm hx0)
      let a : ℝ := max 0 (x.1 - δ / 2)
      have ha_lt : a < x.1 := max_lt hx_pos (by linarith)
      have hsub : Set.Icc a x.1 ⊆
          Subtype.val '' (Subtype.val ⁻¹' V : Set (Set.Icc (0 : ℝ) 1)) :=
        fun y hy ↦ ⟨⟨y, le_trans (le_max_left _ _) hy.1, hy.2.trans x.2.2⟩,
          hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                    have := le_trans (le_max_right _ _) hy.1
                    constructor <;> linarith [hy.2]), rfl⟩
      have hpos : 0 < volume (Set.Icc a x.1) := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ha_lt)
      exact (lt_of_lt_of_le hpos (measure_mono hsub)).ne'

/-- Lebesgue integration trace on the unital C⋆-algebra `C([0, 1], ℂ)`. -/
def lebesgueIccTrace : C(Set.Icc (0 : ℝ) 1, ℂ) →P[ℂ] ℂ := compactMeasureTrace lebesgueIcc

@[simp, grind =]
theorem lebesgueIccTrace_apply (f : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    lebesgueIccTrace f = ∫ x, f x ∂lebesgueIcc := by rfl

/-- Definitional characterization of `lebesgueIccTrace`. -/
theorem lebesgueIccTrace_def :
    lebesgueIccTrace = compactMeasureTrace lebesgueIcc := by rfl

theorem isFaithfulTrace_lebesgueIccTrace : IsFaithfulTrace lebesgueIccTrace :=
  isFaithfulTrace_compactMeasureTrace lebesgueIcc

/-- Integration on `Set.Icc (0 : ℝ) 1` against `lebesgueIcc` equals the interval integral over
`0..1`. -/
theorem integral_lebesgueIcc_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ x : Set.Icc (0 : ℝ) 1, g x.1 ∂lebesgueIcc = ∫ x in (0 : ℝ)..1, g x := by
  rw [lebesgueIcc, MeasureTheory.integral_subtype_comap measurableSet_Icc g,
    ← MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
    intervalIntegral.integral_of_le zero_le_one]

/-- Any function `g : ℝ → ℂ` continuous on `[0, 1]` with `g 0 = 0` restricts to an element of
`C₀((0, 1], ℂ)`. -/
def zeroAtInftyOfIccZero (g : ℝ → ℂ) (hcont : ContinuousOn g (Set.Icc 0 1)) (h0 : g 0 = 0) :
    C₀(Set.Ioc (0 : ℝ) 1, ℂ) where
  toFun x := g x.1
  continuous_toFun :=
    hcont.comp_continuous continuous_subtype_val fun x ↦ ⟨x.2.1.le, x.2.2⟩
  zero_at_infty' := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont 0 ⟨le_rfl, zero_le_one⟩) ε hε
    let a : ℝ := min (δ / 2) 1
    have ha_pos : 0 < a := lt_min (by positivity) zero_lt_one
    let K : Set (Set.Ioc (0 : ℝ) 1) := Subtype.val ⁻¹' Set.Icc a 1
    have hK_comp : IsCompact K := Topology.IsInducing.subtypeVal.isCompact_iff.mpr (by
      have himg : Subtype.val '' K = Set.Icc a 1 := by
        ext y
        simp only [K, Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
          exists_eq_right]
        exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨⟨lt_of_lt_of_le ha_pos hy.1, hy.2⟩, hy⟩⟩
      rw [himg]; exact isCompact_Icc)
    refine Filter.mem_of_superset (Filter.mem_cocompact.mpr ⟨K, hK_comp, subset_rfl⟩) fun x hx ↦ ?_
    have hx_lt : x.1 < a := by by_contra hge; push Not at hge; exact hx ⟨hge, x.2.2⟩
    have hx_dist : dist x.1 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos x.2.1]
      exact lt_of_lt_of_le hx_lt (by linarith [min_le_left (δ / 2) 1])
    simpa [h0] using hδ ⟨x.2.1.le, x.2.2⟩ hx_dist

@[simp, grind =]
theorem zeroAtInftyOfIccZero_apply (g : ℝ → ℂ) (hcont : ContinuousOn g (Set.Icc 0 1))
    (h0 : g 0 = 0) (x : Set.Ioc (0 : ℝ) 1) :
    zeroAtInftyOfIccZero g hcont h0 x = g x.1 := by rfl

end LebesgueIocIcc

end Papers.arxiv_2604_02117
