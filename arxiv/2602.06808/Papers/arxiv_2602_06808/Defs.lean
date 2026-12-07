module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Liu Liu, Limin Xu, and Zhenyi Zhu,
"Dynamical low-rank approximation for the semiclassical Schrödinger equation with uncertainties",
arXiv:2602.06808 (v2), https://arxiv.org/abs/2602.06808.
Original paper copyright (c) 2026 Liu Liu, Limin Xu, and Zhenyi Zhu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uncertain Semiclassical Schrödinger Equation and Low-Rank Manifold Definitions

This file establishes the foundational probability measures, weighted `L²` function spaces,
sesquilinear inner products, semiclassical Schrödinger operator, and rank-`r` separated manifold
for the dynamical low-rank (DLR) approximation of the uncertain semiclassical Schrödinger equation
on `ℝᵐ × ℝⁿ`. All statements are proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.06808».IsProbDensity`: probability density predicate on `ℝⁿ`.
* `Papers.«arxiv-2602.06808».randomMeasure`: weighted probability measure `π(ξ) dξ` on `ℝⁿ`.
* `Papers.«arxiv-2602.06808».jointMeasure`: product measure `dx ⊗ (π(ξ) dξ)` on `ℝᵐ × ℝⁿ`.
* `Papers.«arxiv-2602.06808».MemRandomL2`: membership in `L²(ℝⁿ, π(ξ) dξ; ℂ)`.
* `Papers.«arxiv-2602.06808».MemJointL2`: membership in `L²(ℝᵐ × ℝⁿ, dx ⊗ π(ξ) dξ; ℂ)`.
* `Papers.«arxiv-2602.06808».spatialInner`, `Papers.«arxiv-2602.06808».randomInner`,
  `Papers.«arxiv-2602.06808».jointInner`: spatial, `π`-weighted random, and joint `L²` inner
  products (linear in the first argument, conjugate-linear in the second), with
  `Papers.«arxiv-2602.06808».integrable_mul_star_of_memLp`.
* `Papers.«arxiv-2602.06808».partialInnerX`, `Papers.«arxiv-2602.06808».partialInnerXi`:
  partial spatial and random inner products.
* `Papers.«arxiv-2602.06808».jointNorm`, `Papers.«arxiv-2602.06808».randomExpect`:
  joint `L²` norm and random-space expectation.
* `Papers.«arxiv-2602.06808».schrodingerRHS`,
  `Papers.«arxiv-2602.06808».IsUncertainSchrodingerSol`: right-hand side operator and strong
  Cauchy-problem solution predicate for the uncertain semiclassical Schrödinger equation.
* `Papers.«arxiv-2602.06808».IsSpatialOrthonormal`,
  `Papers.«arxiv-2602.06808».IsRandomOrthonormal`: spatial and `π`-weighted random
  `L²`-orthonormality predicates.
* `Papers.«arxiv-2602.06808».lowRankEval`, `Papers.«arxiv-2602.06808».lowRankManifold`:
  separated rank-`r` evaluation map `∑ᵢ ∑ⱼ Xᵢ Sᵢⱼ Wⱼ` and low-rank manifold `𝓜ᵣ`.

## Source correspondence

* Equation `\label{Schro-equation}` (`Introduction.tex`) and `F(ψ)` (`DLR.tex`):
  `Papers.«arxiv-2602.06808».schrodingerRHS`,
  `Papers.«arxiv-2602.06808».IsUncertainSchrodingerSol`.
* Section `\label{Sec: DLR_Schrodinger}` inner products, norm, and expectation (`DLR.tex`):
  `Papers.«arxiv-2602.06808».spatialInner`, `Papers.«arxiv-2602.06808».randomInner`,
  `Papers.«arxiv-2602.06808».partialInnerX`, `Papers.«arxiv-2602.06808».partialInnerXi`,
  `Papers.«arxiv-2602.06808».jointInner`, `Papers.«arxiv-2602.06808».jointNorm`,
  `Papers.«arxiv-2602.06808».randomExpect`.
* Equation `\label{eq: orthonormal basis}` and `𝓜ᵣ` (`DLR.tex`):
  `Papers.«arxiv-2602.06808».IsSpatialOrthonormal`,
  `Papers.«arxiv-2602.06808».IsRandomOrthonormal`, `Papers.«arxiv-2602.06808».lowRankEval`,
  `Papers.«arxiv-2602.06808».lowRankManifold`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2602_06808

private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma integrable_mul_star_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun a ↦ u a * star (v a)) μ := by
  refine (integrable_congr ?_).mp (L2.integrable_inner (𝕜 := ℂ) (hv.toLp v) (hu.toLp u))
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with a hua hva
  simp [RCLike.inner_apply, hua, hva]

private lemma integral_mul_star_eq_inner_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ∫ a, u a * star (v a) ∂μ = ⟪hv.toLp v, hu.toLp u⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with a hua hva
  simp [RCLike.inner_apply, hua, hva]

private lemma sqrt_re_integral_mul_star_self_eq_norm_toLp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : α → ℂ} (hu : MemLp u 2 μ) :
    Real.sqrt (∫ a, u a * star (u a) ∂μ).re = ‖hu.toLp u‖ := by
  rw [integral_mul_star_eq_inner_toLp hu hu, norm_eq_sqrt_re_inner (𝕜 := ℂ)]; rfl

private lemma toLp_eq_zero_iff_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → ℂ} (hu : MemLp u 2 μ) : hu.toLp u = 0 ↔ u =ᵐ[μ] 0 := by
  rw [← MemLp.toLp_zero (MemLp.zero : MemLp (0 : α → ℂ) 2 μ), MemLp.toLp_eq_toLp_iff]

private lemma memLp_two_star {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : α → ℂ}
    (hu : MemLp u 2 μ) : MemLp (star u) 2 μ :=
  hu.of_le_mul (c := 1) hu.aestronglyMeasurable.star (Filter.Eventually.of_forall fun _ ↦ by simp)

private lemma integral_norm_sq_eq_norm_toLp_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → ℂ} (hu : MemLp u 2 μ) : ∫ y, ‖u y‖ ^ 2 ∂μ = ‖hu.toLp u‖ ^ 2 := by
  rw [← sqrt_re_integral_mul_star_self_eq_norm_toLp hu]
  have hre : (∫ y, u y * star (u y) ∂μ).re = ∫ y, ‖u y‖ ^ 2 ∂μ := by
    simp_rw [mul_star_self_eq_norm_sq]; rw [integral_complex_ofReal, Complex.ofReal_re]
  rw [hre, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma memLp_two_integral_mul_star_right {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {G : α → β → ℂ} {w : β → ℂ} (hG : MemLp (Function.uncurry G) 2 (μ.prod ν))
    (hw : MemLp w 2 ν) : MemLp (fun x ↦ ∫ y, G x y * star (w y) ∂ν) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ ∫ y, G x y * star (w y) ∂ν) μ :=
    (hG.aestronglyMeasurable.mul (hw.aestronglyMeasurable.star.comp_snd)).integral_prod_right'
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hG_sq := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG
  refine (hG_sq.integral_prod_left.mul_const (∫ y, ‖w y‖ ^ 2 ∂ν)).mono' (hmeas.norm.pow 2) ?_
  filter_upwards [hG.aestronglyMeasurable.prodMk_left, hG_sq.prod_right_ae] with x hx_meas hx_int
  have hx : MemLp (fun y ↦ G x y) 2 ν := (memLp_two_iff_integrable_sq_norm hx_meas).mpr hx_int
  dsimp only [Function.uncurry]
  rw [Real.norm_of_nonneg (sq_nonneg _), integral_mul_star_eq_inner_toLp hx hw,
    integral_norm_sq_eq_norm_toLp_sq hx, integral_norm_sq_eq_norm_toLp_sq hw]
  calc
    ‖⟪hw.toLp w, hx.toLp (fun y ↦ G x y)⟫_ℂ‖ ^ 2
      ≤ (‖hw.toLp w‖ * ‖hx.toLp (fun y ↦ G x y)‖) ^ 2 := by gcongr; exact norm_inner_le_norm _ _
    _ = ‖hx.toLp (fun y ↦ G x y)‖ ^ 2 * ‖hw.toLp w‖ ^ 2 := by ring

/-! ### 1. Probability density and weighted `L²` spaces -/

/-- A measurable nonnegative function `π : ℝⁿ → ℝ` with unit Lebesgue integral, modeling the
probability density of the random variable `ξ`. -/
def IsProbDensity {n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Measurable π ∧ (∀ ξ, 0 ≤ π ξ) ∧ ∫ ξ, π ξ = 1

theorem isProbDensity_def {n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsProbDensity π = (Measurable π ∧ (∀ ξ, 0 ≤ π ξ) ∧ ∫ ξ, π ξ = 1) := rfl

@[simp, grind =] theorem isProbDensity_iff {n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsProbDensity π ↔ Measurable π ∧ (∀ ξ, 0 ≤ π ξ) ∧ ∫ ξ, π ξ = 1 := Iff.rfl

theorem IsProbDensity.measurable {n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ : IsProbDensity π) : Measurable π := hπ.1

theorem IsProbDensity.nonneg {n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ : IsProbDensity π) (ξ : EuclideanSpace ℝ (Fin n)) : 0 ≤ π ξ := hπ.2.1 ξ

theorem IsProbDensity.integral_eq_one {n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ : IsProbDensity π) : ∫ ξ, π ξ = 1 := hπ.2.2

/-- Every probability density on `ℝⁿ` is Lebesgue integrable, since `∫ ξ, π ξ = 1 ≠ 0`. -/
theorem IsProbDensity.integrable {n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ : IsProbDensity π) : Integrable π volume := by
  by_contra h; exact one_ne_zero (hπ.integral_eq_one.symm.trans (integral_undef h))

/-- The probability measure `π(ξ) dξ` on the random parameter space `ℝⁿ`. -/
noncomputable def randomMeasure {n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity (fun ξ ↦ ENNReal.ofReal (π ξ))

theorem randomMeasure_def {n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ) :
    randomMeasure π = volume.withDensity (fun ξ ↦ ENNReal.ofReal (π ξ)) := rfl

@[simp, grind =] theorem randomMeasure_apply {n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s) :
    randomMeasure π s = ∫⁻ ξ in s, ENNReal.ofReal (π ξ) := withDensity_apply _ hs

theorem randomMeasure_absolutelyContinuous {n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ) :
    randomMeasure π ≪ volume := withDensity_absolutelyContinuous _ _

/-- When `π` is a probability density, `randomMeasure π` is a probability measure on `ℝⁿ`. -/
theorem isProbabilityMeasure_randomMeasure {n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ : IsProbDensity π) : IsProbabilityMeasure (randomMeasure π) := by
  refine ⟨?_⟩
  rw [randomMeasure_apply π MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hπ.integrable (Filter.Eventually.of_forall hπ.nonneg),
    hπ.integral_eq_one, ENNReal.ofReal_one]

theorem isFiniteMeasure_randomMeasure {n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ : IsProbDensity π) : IsFiniteMeasure (randomMeasure π) :=
  have := isProbabilityMeasure_randomMeasure hπ; inferInstance

theorem sigmaFinite_randomMeasure {n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ : IsProbDensity π) : SigmaFinite (randomMeasure π) :=
  have := isProbabilityMeasure_randomMeasure hπ; inferInstance

/-- Probability-measure instance on `randomMeasure π` under `[Fact (IsProbDensity π)]`. -/
instance instIsProbabilityMeasureRandomMeasure {n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    [hπ : Fact (IsProbDensity π)] : IsProbabilityMeasure (randomMeasure π) :=
  isProbabilityMeasure_randomMeasure hπ.out

/-- The product measure `dx ⊗ (π(ξ) dξ)` on `ℝᵐ × ℝⁿ`. -/
noncomputable def jointMeasure {m n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
  volume.prod (randomMeasure π)

theorem jointMeasure_def {m n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ) :
    jointMeasure (m := m) π = volume.prod (randomMeasure π) := rfl

/-- When `π` is a probability density, `jointMeasure π` is σ-finite on `ℝᵐ × ℝⁿ`. -/
theorem sigmaFinite_jointMeasure {m n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ : IsProbDensity π) : SigmaFinite (jointMeasure (m := m) π) := by
  have := sigmaFinite_randomMeasure hπ; rw [jointMeasure_def]; infer_instance

/-- `SigmaFinite` instance on `jointMeasure π` under `[Fact (IsProbDensity π)]`. -/
instance instSigmaFiniteJointMeasure {m n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    [hπ : Fact (IsProbDensity π)] : SigmaFinite (jointMeasure (m := m) π) :=
  sigmaFinite_jointMeasure hπ.out

theorem jointMeasure_prod {m n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ : IsProbDensity π) (s : Set (EuclideanSpace ℝ (Fin m)))
    (t : Set (EuclideanSpace ℝ (Fin n))) :
    jointMeasure π (s ×ˢ t) = volume s * randomMeasure π t := by
  have := sigmaFinite_randomMeasure hπ; exact Measure.prod_prod s t

/-- When `π` is a probability density, `jointMeasure π` coincides with Lebesgue measure on
`ℝᵐ × ℝⁿ` weighted by `(x, ξ) ↦ π(ξ)`. -/
theorem jointMeasure_eq_withDensity {m n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ : IsProbDensity π) :
    jointMeasure (m := m) π =
      (volume : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))).withDensity
        (fun p ↦ ENNReal.ofReal (π p.2)) := by
  have := sigmaFinite_randomMeasure hπ
  rw [jointMeasure_def]
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [withDensity_apply _ (hs.prod ht), Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod (fun p ↦ ENNReal.ofReal (π p.2))
      (hπ.measurable.ennreal_ofReal.comp measurable_snd).aemeasurable]
  simp [randomMeasure_apply π ht, mul_comm]

/-- Membership in the `π`-weighted random `L²` space `L²(ℝⁿ, π(ξ) dξ; ℂ)`. -/
def MemRandomL2 {n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  MemLp w 2 (randomMeasure π)

theorem memRandomL2_def {n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n) → ℂ) : MemRandomL2 π w = MemLp w 2 (randomMeasure π) := rfl

@[simp, grind =] theorem memRandomL2_iff {n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {w : EuclideanSpace ℝ (Fin n) → ℂ} : MemRandomL2 π w ↔ MemLp w 2 (randomMeasure π) := Iff.rfl

section RandomL2Closure
variable {n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ} {w w₁ w₂ : EuclideanSpace ℝ (Fin n) → ℂ}

theorem memRandomL2_zero (π : EuclideanSpace ℝ (Fin n) → ℝ) : MemRandomL2 π 0 := MemLp.zero
theorem MemRandomL2.add (hw₁ : MemRandomL2 π w₁) (hw₂ : MemRandomL2 π w₂) :
    MemRandomL2 π (w₁ + w₂) := MemLp.add hw₁ hw₂
theorem MemRandomL2.sub (hw₁ : MemRandomL2 π w₁) (hw₂ : MemRandomL2 π w₂) :
    MemRandomL2 π (w₁ - w₂) := MemLp.sub hw₁ hw₂
theorem MemRandomL2.neg (hw : MemRandomL2 π w) : MemRandomL2 π (-w) := MemLp.neg hw
theorem MemRandomL2.const_smul (hw : MemRandomL2 π w) (c : ℂ) : MemRandomL2 π (c • w) :=
  MemLp.const_smul hw c
theorem MemRandomL2.const_mul (hw : MemRandomL2 π w) (c : ℂ) :
    MemRandomL2 π (fun ξ ↦ c * w ξ) := hw.const_smul c
theorem MemRandomL2.mul_const (hw : MemRandomL2 π w) (c : ℂ) :
    MemRandomL2 π (fun ξ ↦ w ξ * c) := by simpa [mul_comm] using hw.const_mul c
protected theorem MemRandomL2.star (hw : MemRandomL2 π w) : MemRandomL2 π (star w) :=
  memLp_two_star hw
theorem memRandomL2_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℂ} (hf : ∀ i ∈ s, MemRandomL2 π (f i)) :
    MemRandomL2 π (fun ξ ↦ ∑ i ∈ s, f i ξ) := memLp_finsetSum s hf

/-- Constant functions belong to `MemRandomL2 π` when `π` is a probability density. -/
theorem memRandomL2_const (hπ : IsProbDensity π) (c : ℂ) : MemRandomL2 π (fun _ ↦ c) := by
  have := isProbabilityMeasure_randomMeasure hπ; exact memLp_const c

/-- Characterization of `MemRandomL2 π w` for Lebesgue a.e. strongly measurable `w` via Lebesgue
integrability of `ξ ↦ ‖w ξ‖ ^ 2 * π ξ`. -/
theorem memRandomL2_iff_integrable_norm_sq (hπ : IsProbDensity π)
    (hw : AEStronglyMeasurable w volume) :
    MemRandomL2 π w ↔ Integrable (fun ξ ↦ ‖w ξ‖ ^ 2 * π ξ) volume := by
  have hw_rm := hw.mono_ac (randomMeasure_absolutelyContinuous π)
  rw [memRandomL2_iff, memLp_two_iff_integrable_sq_norm hw_rm, randomMeasure_def,
    integrable_withDensity_iff hπ.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hπ.nonneg ξ)]

end RandomL2Closure

/-- Membership in the joint `L²` space `L²(ℝᵐ × ℝⁿ, dx ⊗ π(ξ) dξ; ℂ)`. -/
def MemJointL2 {m n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  MemLp (Function.uncurry ψ) 2 (jointMeasure π)

theorem memJointL2_def {m n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) :
    MemJointL2 π ψ = MemLp (Function.uncurry ψ) 2 (jointMeasure π) := rfl

@[simp, grind =] theorem memJointL2_iff {m n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ} :
    MemJointL2 π ψ ↔ MemLp (Function.uncurry ψ) 2 (jointMeasure π) := Iff.rfl

section JointL2Closure
variable {m n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
  {ψ ψ₁ ψ₂ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}

theorem memJointL2_zero (π : EuclideanSpace ℝ (Fin n) → ℝ) : MemJointL2 (m := m) π 0 := MemLp.zero
theorem MemJointL2.add (hψ₁ : MemJointL2 π ψ₁) (hψ₂ : MemJointL2 π ψ₂) :
    MemJointL2 π (ψ₁ + ψ₂) := MemLp.add hψ₁ hψ₂
theorem MemJointL2.sub (hψ₁ : MemJointL2 π ψ₁) (hψ₂ : MemJointL2 π ψ₂) :
    MemJointL2 π (ψ₁ - ψ₂) := MemLp.sub hψ₁ hψ₂
theorem MemJointL2.neg (hψ : MemJointL2 π ψ) : MemJointL2 π (-ψ) := MemLp.neg hψ
theorem MemJointL2.const_smul (hψ : MemJointL2 π ψ) (c : ℂ) : MemJointL2 π (c • ψ) :=
  MemLp.const_smul hψ c
protected theorem MemJointL2.star (hψ : MemJointL2 π ψ) : MemJointL2 π (star ψ) :=
  memLp_two_star hψ
theorem memJointL2_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : ∀ i ∈ s, MemJointL2 π (f i)) :
    MemJointL2 π (fun x ξ ↦ ∑ i ∈ s, f i x ξ) := memLp_finsetSum s hf

/-- A separated product `(x, ξ) ↦ u(x) w(ξ)` of a spatial `L²` function and a `π`-weighted random
`L²` function belongs to `MemJointL2 π`. -/
theorem memJointL2_mul {u : EuclideanSpace ℝ (Fin m) → ℂ} {w : EuclideanSpace ℝ (Fin n) → ℂ}
    (hπ : IsProbDensity π) (hu : MemLp u 2 volume) (hw : MemRandomL2 π w) :
    MemJointL2 π (fun x ξ ↦ u x * w ξ) := by
  have hmeas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      u p.1 * w p.2) (jointMeasure π) :=
    hu.aestronglyMeasurable.comp_fst.mul hw.aestronglyMeasurable.comp_snd
  rw [memJointL2_iff]
  change MemLp (fun p ↦ u p.1 * w p.2) 2 (jointMeasure π)
  rw [memLp_two_iff_integrable_sq_norm hmeas, jointMeasure_eq_withDensity hπ]
  have hm : Measurable fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (π p.2) := hπ.measurable.ennreal_ofReal.comp measurable_snd
  rw [integrable_withDensity_iff hm (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hu_sq := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hw_sq : Integrable (fun ξ ↦ ‖w ξ‖ ^ 2 * π ξ) volume := by
    have h := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw
    rw [randomMeasure_def, integrable_withDensity_iff hπ.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h
    exact h.congr (Filter.Eventually.of_forall fun ξ ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hπ.nonneg ξ)])
  rw [Measure.volume_eq_prod]
  refine (hu_sq.mul_prod hw_sq).congr (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hπ.nonneg p.2), norm_mul, mul_pow, mul_assoc]

end JointL2Closure

/-! ### 2. Inner products, norm, and expectation -/

/-- The spatial `L²(ℝᵐ)` inner product `⟨u, v⟩_x = ∫ u(x) v̄(x) dx`, linear in the first argument
and conjugate-linear in the second. -/
noncomputable def spatialInner {m : ℕ} (u v : EuclideanSpace ℝ (Fin m) → ℂ) : ℂ :=
  ∫ x, u x * star (v x)

theorem spatialInner_def {m : ℕ} (u v : EuclideanSpace ℝ (Fin m) → ℂ) :
    spatialInner u v = ∫ x, u x * star (v x) := rfl

/-- The `π`-weighted random `L²(ℝⁿ, π dξ)` inner product `⟨w₁, w₂⟩_ξ = ∫ w₁(ξ) w̄₂(ξ) π(ξ) dξ`,
linear in the first argument and conjugate-linear in the second. -/
noncomputable def randomInner {n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (w₁ w₂ : EuclideanSpace ℝ (Fin n) → ℂ) : ℂ :=
  ∫ ξ, w₁ ξ * star (w₂ ξ) * (π ξ : ℂ)

theorem randomInner_def {n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (w₁ w₂ : EuclideanSpace ℝ (Fin n) → ℂ) :
    randomInner π w₁ w₂ = ∫ ξ, w₁ ξ * star (w₂ ξ) * (π ξ : ℂ) := rfl

/-- The partial spatial inner product `⟨ψ, u⟩_x(ξ) = ∫ ψ(x, ξ) ū(x) dx`. -/
noncomputable def partialInnerX {m n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
    (u : EuclideanSpace ℝ (Fin m) → ℂ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  spatialInner (fun x ↦ ψ x ξ) u

theorem partialInnerX_def {m n : ℕ} (ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
    (u : EuclideanSpace ℝ (Fin m) → ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    partialInnerX ψ u ξ = spatialInner (fun x ↦ ψ x ξ) u := rfl

/-- The partial random inner product `⟨ψ, w⟩_ξ(x) = ∫ ψ(x, ξ) w̄(ξ) π(ξ) dξ`. -/
noncomputable def partialInnerXi {m n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
    (w : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin m)) : ℂ :=
  randomInner π (ψ x) w

theorem partialInnerXi_def {m n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
    (w : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin m)) :
    partialInnerXi π ψ w x = randomInner π (ψ x) w := rfl

/-- The joint `L²` inner product `⟨ψ, ϕ⟩_{x,ξ} = ∬ ψ(x, ξ) ϕ̄(x, ξ) π(ξ) dx dξ`, linear in the
first argument and conjugate-linear in the second. -/
noncomputable def jointInner {m n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ ϕ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) : ℂ :=
  ∫ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n),
    ψ p.1 p.2 * star (ϕ p.1 p.2) * (π p.2 : ℂ)

theorem jointInner_def {m n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ ϕ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) :
    jointInner π ψ ϕ = ∫ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n),
      ψ p.1 p.2 * star (ϕ p.1 p.2) * (π p.2 : ℂ) := rfl

/-- The joint `L²` norm `‖ψ‖ = √(Re ⟨ψ, ψ⟩_{x,ξ})`. -/
noncomputable def jointNorm {m n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) : ℝ :=
  Real.sqrt (jointInner π ψ ψ).re

theorem jointNorm_def {m n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) :
    jointNorm π ψ = Real.sqrt (jointInner π ψ ψ).re := rfl

/-- Expectation `𝔼[f] = ∫ f(ξ) π(ξ) dξ` with respect to the probability density `π`. -/
noncomputable def randomExpect {n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) : ℂ :=
  ∫ ξ, f ξ * (π ξ : ℂ)

theorem randomExpect_def {n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) : randomExpect π f = ∫ ξ, f ξ * (π ξ : ℂ) := rfl

/-- When `π` is a probability density, `randomInner π w₁ w₂` coincides with integration against
`randomMeasure π`. -/
theorem randomInner_eq_integral_randomMeasure {n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ : IsProbDensity π) (w₁ w₂ : EuclideanSpace ℝ (Fin n) → ℂ) :
    randomInner π w₁ w₂ = ∫ ξ, w₁ ξ * star (w₂ ξ) ∂(randomMeasure π) := by
  rw [randomMeasure_def, integral_withDensity_eq_integral_toReal_smul
    hπ.measurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    randomInner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hπ.nonneg ξ), Complex.real_smul, mul_comm]

/-- When `π` is a probability density, `jointInner π ψ ϕ` coincides with integration against
`jointMeasure π`. -/
theorem jointInner_eq_integral_jointMeasure {m n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ : IsProbDensity π) (ψ ϕ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) :
    jointInner π ψ ϕ = ∫ p, ψ p.1 p.2 * star (ϕ p.1 p.2) ∂(jointMeasure π) := by
  have hm : Measurable fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (π p.2) := hπ.measurable.ennreal_ofReal.comp measurable_snd
  rw [jointMeasure_eq_withDensity hπ, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), jointInner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hπ.nonneg p.2), Complex.real_smul, mul_comm]

/-- When `π` is a probability density, `randomExpect π f` coincides with integration against
`randomMeasure π`. -/
theorem randomExpect_eq_integral_randomMeasure {n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ : IsProbDensity π) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    randomExpect π f = ∫ ξ, f ξ ∂(randomMeasure π) := by
  rw [randomMeasure_def, integral_withDensity_eq_integral_toReal_smul
    hπ.measurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    randomExpect_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hπ.nonneg ξ), Complex.real_smul, mul_comm]

/-- The expectation `𝔼[f]` equals the random inner product `⟨f, 1⟩_ξ`. -/
theorem randomExpect_eq_randomInner_one {n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) : randomExpect π f = randomInner π f (fun _ ↦ 1) := by
  simp [randomExpect_def, randomInner_def]

/-- For `u, v ∈ L²(ℝᵐ)`, the pointwise product `x ↦ u(x) v̄(x)` is Lebesgue integrable. -/
theorem integrable_mul_star_of_memLp {m : ℕ} {u v : EuclideanSpace ℝ (Fin m) → ℂ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun x ↦ u x * star (v x)) volume := integrable_mul_star_memLp hu hv

theorem MemRandomL2.integrable_mul_star {n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {w₁ w₂ : EuclideanSpace ℝ (Fin n) → ℂ} (hw₁ : MemRandomL2 π w₁) (hw₂ : MemRandomL2 π w₂) :
    Integrable (fun ξ ↦ w₁ ξ * star (w₂ ξ)) (randomMeasure π) := integrable_mul_star_memLp hw₁ hw₂

/-- For `w₁, w₂ ∈ MemRandomL2 π` under a probability density `π`, `ξ ↦ w₁(ξ) w̄₂(ξ) π(ξ)` is
Lebesgue integrable on `ℝⁿ`. -/
theorem MemRandomL2.integrable_mul_star_mul_density {n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {w₁ w₂ : EuclideanSpace ℝ (Fin n) → ℂ} (hπ : IsProbDensity π)
    (hw₁ : MemRandomL2 π w₁) (hw₂ : MemRandomL2 π w₂) :
    Integrable (fun ξ ↦ w₁ ξ * star (w₂ ξ) * (π ξ : ℂ)) volume := by
  have hint := hw₁.integrable_mul_star hw₂
  rw [randomMeasure_def, integrable_withDensity_iff_integrable_smul'
    hπ.measurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    at hint
  refine hint.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hπ.nonneg ξ), Complex.real_smul, mul_comm]

theorem MemJointL2.integrable_mul_star {m n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψ ϕ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hψ : MemJointL2 π ψ) (hϕ : MemJointL2 π ϕ) :
    Integrable (fun p ↦ ψ p.1 p.2 * star (ϕ p.1 p.2)) (jointMeasure π) :=
  integrable_mul_star_memLp hψ hϕ

/-- For `ψ, ϕ ∈ MemJointL2 π` under a probability density `π`, `(x, ξ) ↦ ψ(x, ξ) ϕ̄(x, ξ) π(ξ)` is
Lebesgue integrable on `ℝᵐ × ℝⁿ`. -/
theorem MemJointL2.integrable_mul_star_mul_density {m n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψ ϕ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hπ : IsProbDensity π) (hψ : MemJointL2 π ψ) (hϕ : MemJointL2 π ϕ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      ψ p.1 p.2 * star (ϕ p.1 p.2) * (π p.2 : ℂ)) volume := by
  have hm : Measurable fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (π p.2) := hπ.measurable.ennreal_ofReal.comp measurable_snd
  have hint := hψ.integrable_mul_star hϕ
  rw [jointMeasure_eq_withDensity hπ, integrable_withDensity_iff_integrable_smul' hm
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hint
  refine hint.congr (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hπ.nonneg p.2), Complex.real_smul, mul_comm]

section UnconditionalInnerSimp
variable {m n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℂ)
  (u u₁ u₂ v : EuclideanSpace ℝ (Fin m) → ℂ)
  (w w₁ w₂ f : EuclideanSpace ℝ (Fin n) → ℂ)
  (ψ ϕ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
  (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n))

@[simp, grind =] theorem spatialInner_zero_left : spatialInner 0 v = 0 := by simp [spatialInner_def]
@[simp, grind =] theorem spatialInner_zero_right : spatialInner u 0 = 0 := by
  simp [spatialInner_def]
@[simp, grind =] theorem spatialInner_neg_left : spatialInner (-u) v = -spatialInner u v := by
  simp [spatialInner_def, integral_neg]
@[simp, grind =] theorem spatialInner_neg_right : spatialInner u (-v) = -spatialInner u v := by
  simp [spatialInner_def, integral_neg]
@[simp, grind =] theorem spatialInner_smul_left :
    spatialInner (c • u) v = c * spatialInner u v := by
  simp_rw [spatialInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
@[simp, grind =] theorem spatialInner_smul_right :
    spatialInner u (c • v) = star c * spatialInner u v := by
  simp_rw [spatialInner_def, Pi.smul_apply, smul_eq_mul, star_mul',
    show ∀ y, u y * (star c * star (v y)) = star c * (u y * star (v y)) from fun _ ↦ by ring,
    integral_const_mul]
@[simp, grind =] theorem star_spatialInner : star (spatialInner u v) = spatialInner v u := by
  rw [spatialInner_def, spatialInner_def, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_); dsimp only; simp [mul_comm]
theorem spatialInner_self_re_nonneg : 0 ≤ (spatialInner u u).re := by
  simp_rw [spatialInner_def, mul_star_self_eq_norm_sq]
  rw [integral_complex_ofReal, Complex.ofReal_re]; exact integral_nonneg fun _ ↦ sq_nonneg _
@[simp, grind =] theorem spatialInner_self_im_eq_zero : (spatialInner u u).im = 0 := by
  simp_rw [spatialInner_def, mul_star_self_eq_norm_sq]
  rw [integral_complex_ofReal, Complex.ofReal_im]

@[simp, grind =] theorem randomInner_zero_left : randomInner π 0 w = 0 := by simp [randomInner_def]
@[simp, grind =] theorem randomInner_zero_right : randomInner π w 0 = 0 := by simp [randomInner_def]
@[simp, grind =] theorem randomInner_neg_left : randomInner π (-w₁) w₂ = -randomInner π w₁ w₂ := by
  simp [randomInner_def, integral_neg]
@[simp, grind =] theorem randomInner_neg_right : randomInner π w₁ (-w₂) = -randomInner π w₁ w₂ := by
  simp [randomInner_def, integral_neg]
@[simp, grind =] theorem randomInner_smul_left :
    randomInner π (c • w₁) w₂ = c * randomInner π w₁ w₂ := by
  simp_rw [randomInner_def, Pi.smul_apply, smul_eq_mul,
    show ∀ y, c * w₁ y * star (w₂ y) * (π y : ℂ) = c * (w₁ y * star (w₂ y) * (π y : ℂ))
      from fun _ ↦ by ring, integral_const_mul]
@[simp, grind =] theorem randomInner_smul_right :
    randomInner π w₁ (c • w₂) = star c * randomInner π w₁ w₂ := by
  simp_rw [randomInner_def, Pi.smul_apply, smul_eq_mul, star_mul',
    show ∀ y, w₁ y * (star c * star (w₂ y)) * (π y : ℂ) =
      star c * (w₁ y * star (w₂ y) * (π y : ℂ)) from fun _ ↦ by ring, integral_const_mul]
@[simp, grind =] theorem star_randomInner : star (randomInner π w₁ w₂) = randomInner π w₂ w₁ := by
  rw [randomInner_def, randomInner_def, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_); dsimp only; simp [mul_comm]
@[simp, grind =] theorem randomInner_self_im_eq_zero : (randomInner π w w).im = 0 := by
  simp_rw [randomInner_def, mul_star_self_eq_norm_sq, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal, Complex.ofReal_im]

@[simp, grind =] theorem jointInner_zero_left : jointInner π 0 ϕ = 0 := by simp [jointInner_def]
@[simp, grind =] theorem jointInner_zero_right : jointInner π ψ 0 = 0 := by simp [jointInner_def]
@[simp, grind =] theorem jointInner_neg_left : jointInner π (-ψ) ϕ = -jointInner π ψ ϕ := by
  simp [jointInner_def, integral_neg]
@[simp, grind =] theorem jointInner_neg_right : jointInner π ψ (-ϕ) = -jointInner π ψ ϕ := by
  simp [jointInner_def, integral_neg]
@[simp, grind =] theorem jointInner_smul_left :
    jointInner π (c • ψ) ϕ = c * jointInner π ψ ϕ := by
  simp_rw [jointInner_def, Pi.smul_apply, smul_eq_mul,
    show ∀ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n),
      c * ψ p.1 p.2 * star (ϕ p.1 p.2) * (π p.2 : ℂ) =
        c * (ψ p.1 p.2 * star (ϕ p.1 p.2) * (π p.2 : ℂ)) from fun _ ↦ by ring, integral_const_mul]
@[simp, grind =] theorem jointInner_smul_right :
    jointInner π ψ (c • ϕ) = star c * jointInner π ψ ϕ := by
  simp_rw [jointInner_def, Pi.smul_apply, smul_eq_mul, star_mul',
    show ∀ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n),
      ψ p.1 p.2 * (star c * star (ϕ p.1 p.2)) * (π p.2 : ℂ) =
        star c * (ψ p.1 p.2 * star (ϕ p.1 p.2) * (π p.2 : ℂ)) from fun _ ↦ by ring,
    integral_const_mul]
@[simp, grind =] theorem star_jointInner : star (jointInner π ψ ϕ) = jointInner π ϕ ψ := by
  rw [jointInner_def, jointInner_def, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_); dsimp only; simp [mul_comm]
@[simp, grind =] theorem jointInner_self_im_eq_zero : (jointInner π ψ ψ).im = 0 := by
  simp_rw [jointInner_def, mul_star_self_eq_norm_sq, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal, Complex.ofReal_im]

@[simp, grind =] theorem partialInnerX_zero_left :
    partialInnerX (0 : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) u ξ = 0 := by
  simp [partialInnerX_def, spatialInner_def]
@[simp, grind =] theorem partialInnerX_zero_right : partialInnerX ψ 0 ξ = 0 := by
  simp [partialInnerX_def]
@[simp, grind =] theorem partialInnerX_smul_left :
    partialInnerX (c • ψ) u ξ = c * partialInnerX ψ u ξ :=
  spatialInner_smul_left c (fun y ↦ ψ y ξ) u
@[simp, grind =] theorem partialInnerX_smul_right :
    partialInnerX ψ (c • u) ξ = star c * partialInnerX ψ u ξ :=
  spatialInner_smul_right c (fun y ↦ ψ y ξ) u
@[simp] theorem partialInnerX_mul_left :
    partialInnerX (fun y ξ' ↦ u₁ y * w ξ') u₂ ξ = w ξ * spatialInner u₁ u₂ := by
  rw [partialInnerX_def]
  have h : (fun y ↦ u₁ y * w ξ) = (w ξ) • u₁ := by ext y; simp [smul_eq_mul, mul_comm]
  rw [h, spatialInner_smul_left]

@[simp, grind =] theorem partialInnerXi_zero_left :
    partialInnerXi π (0 : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) w x = 0 := by
  simp [partialInnerXi_def]
@[simp, grind =] theorem partialInnerXi_zero_right : partialInnerXi π ψ 0 x = 0 := by
  simp [partialInnerXi_def]
@[simp, grind =] theorem partialInnerXi_smul_left :
    partialInnerXi π (c • ψ) w x = c * partialInnerXi π ψ w x :=
  randomInner_smul_left π c (ψ x) w
@[simp, grind =] theorem partialInnerXi_smul_right :
    partialInnerXi π ψ (c • w) x = star c * partialInnerXi π ψ w x :=
  randomInner_smul_right π c (ψ x) w
@[simp] theorem partialInnerXi_mul_left :
    partialInnerXi π (fun x' y ↦ u x' * w₁ y) w₂ x = u x * randomInner π w₁ w₂ :=
  randomInner_smul_left π (u x) w₁ w₂

@[simp, grind =] theorem randomExpect_zero : randomExpect π 0 = 0 := by simp [randomExpect_def]
@[simp, grind =] theorem randomExpect_smul : randomExpect π (c • f) = c * randomExpect π f := by
  rw [randomExpect_eq_randomInner_one, randomExpect_eq_randomInner_one, randomInner_smul_left]

/-- Joint inner product of separated rank-one wave functions factors into spatial and random inner
products. -/
@[simp] theorem jointInner_mul_mul :
    jointInner π (fun y ξ' ↦ u₁ y * w₁ ξ') (fun y ξ' ↦ u₂ y * w₂ ξ') =
      spatialInner u₁ u₂ * randomInner π w₁ w₂ := by
  rw [jointInner_def, Measure.volume_eq_prod, spatialInner_def, randomInner_def,
    ← integral_prod_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
  dsimp only; rw [star_mul']; ring

theorem jointNorm_nonneg : 0 ≤ jointNorm π ψ := Real.sqrt_nonneg _
@[simp, grind =] theorem jointNorm_zero : jointNorm (m := m) π 0 = 0 := by simp [jointNorm_def]

end UnconditionalInnerSimp

section WeightedL2InnerAndNorm
variable {m n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
  {u u₁ u₂ v v₁ v₂ : EuclideanSpace ℝ (Fin m) → ℂ}
  {w w₁ w₂ : EuclideanSpace ℝ (Fin n) → ℂ}
  {ψ ψ₁ ψ₂ ϕ ϕ₁ ϕ₂ g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}

theorem spatialInner_add_left (hu₁ : MemLp u₁ 2 volume) (hu₂ : MemLp u₂ 2 volume)
    (hv : MemLp v 2 volume) : spatialInner (u₁ + u₂) v = spatialInner u₁ v + spatialInner u₂ v := by
  simp_rw [spatialInner_def, Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_star_of_memLp hu₁ hv) (integrable_mul_star_of_memLp hu₂ hv)

theorem spatialInner_add_right (hu : MemLp u 2 volume) (hv₁ : MemLp v₁ 2 volume)
    (hv₂ : MemLp v₂ 2 volume) :
    spatialInner u (v₁ + v₂) = spatialInner u v₁ + spatialInner u v₂ := by
  simp_rw [spatialInner_def, Pi.add_apply, star_add, mul_add]
  exact integral_add (integrable_mul_star_of_memLp hu hv₁) (integrable_mul_star_of_memLp hu hv₂)

theorem spatialInner_sub_left (hu₁ : MemLp u₁ 2 volume) (hu₂ : MemLp u₂ 2 volume)
    (hv : MemLp v 2 volume) : spatialInner (u₁ - u₂) v = spatialInner u₁ v - spatialInner u₂ v := by
  simp_rw [spatialInner_def, Pi.sub_apply, sub_mul]
  exact integral_sub (integrable_mul_star_of_memLp hu₁ hv) (integrable_mul_star_of_memLp hu₂ hv)

theorem spatialInner_sub_right (hu : MemLp u 2 volume) (hv₁ : MemLp v₁ 2 volume)
    (hv₂ : MemLp v₂ 2 volume) :
    spatialInner u (v₁ - v₂) = spatialInner u v₁ - spatialInner u v₂ := by
  simp_rw [spatialInner_def, Pi.sub_apply, star_sub, mul_sub]
  exact integral_sub (integrable_mul_star_of_memLp hu hv₁) (integrable_mul_star_of_memLp hu hv₂)

theorem spatialInner_sum_left {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin m) → ℂ} (hf : ∀ i ∈ s, MemLp (f i) 2 volume)
    (hv : MemLp v 2 volume) :
    spatialInner (fun x ↦ ∑ i ∈ s, f i x) v = ∑ i ∈ s, spatialInner (f i) v := by
  simp_rw [spatialInner_def, Finset.sum_mul]
  exact integral_finsetSum s fun i hi ↦ integrable_mul_star_of_memLp (hf i hi) hv

theorem spatialInner_sum_right {ι : Type*} (s : Finset ι) (hu : MemLp u 2 volume)
    {f : ι → EuclideanSpace ℝ (Fin m) → ℂ} (hf : ∀ i ∈ s, MemLp (f i) 2 volume) :
    spatialInner u (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, spatialInner u (f i) := by
  simp_rw [spatialInner_def, star_sum, Finset.mul_sum]
  exact integral_finsetSum s fun i hi ↦ integrable_mul_star_of_memLp hu (hf i hi)

theorem randomInner_add_left (hπ : IsProbDensity π) (hw₁ : MemRandomL2 π w₁)
    (hw₂ : MemRandomL2 π w₂) (hw : MemRandomL2 π w) :
    randomInner π (w₁ + w₂) w = randomInner π w₁ w + randomInner π w₂ w := by
  simp_rw [randomInner_def, Pi.add_apply, add_mul]
  exact integral_add (hw₁.integrable_mul_star_mul_density hπ hw)
    (hw₂.integrable_mul_star_mul_density hπ hw)

theorem randomInner_add_right (hπ : IsProbDensity π) (hw : MemRandomL2 π w)
    (hw₁ : MemRandomL2 π w₁) (hw₂ : MemRandomL2 π w₂) :
    randomInner π w (w₁ + w₂) = randomInner π w w₁ + randomInner π w w₂ := by
  simp_rw [randomInner_def, Pi.add_apply, star_add, mul_add, add_mul]
  exact integral_add (hw.integrable_mul_star_mul_density hπ hw₁)
    (hw.integrable_mul_star_mul_density hπ hw₂)

theorem randomInner_sub_left (hπ : IsProbDensity π) (hw₁ : MemRandomL2 π w₁)
    (hw₂ : MemRandomL2 π w₂) (hw : MemRandomL2 π w) :
    randomInner π (w₁ - w₂) w = randomInner π w₁ w - randomInner π w₂ w := by
  simp_rw [randomInner_def, Pi.sub_apply, sub_mul]
  exact integral_sub (hw₁.integrable_mul_star_mul_density hπ hw)
    (hw₂.integrable_mul_star_mul_density hπ hw)

theorem randomInner_sub_right (hπ : IsProbDensity π) (hw : MemRandomL2 π w)
    (hw₁ : MemRandomL2 π w₁) (hw₂ : MemRandomL2 π w₂) :
    randomInner π w (w₁ - w₂) = randomInner π w w₁ - randomInner π w w₂ := by
  simp_rw [randomInner_def, Pi.sub_apply, star_sub, mul_sub, sub_mul]
  exact integral_sub (hw.integrable_mul_star_mul_density hπ hw₁)
    (hw.integrable_mul_star_mul_density hπ hw₂)

theorem randomInner_sum_left {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℂ} (hπ : IsProbDensity π)
    (hf : ∀ i ∈ s, MemRandomL2 π (f i)) (hw : MemRandomL2 π w) :
    randomInner π (fun ξ ↦ ∑ i ∈ s, f i ξ) w = ∑ i ∈ s, randomInner π (f i) w := by
  simp_rw [randomInner_def, Finset.sum_mul]
  exact integral_finsetSum s fun i hi ↦ (hf i hi).integrable_mul_star_mul_density hπ hw

theorem randomInner_sum_right {ι : Type*} (s : Finset ι) (hπ : IsProbDensity π)
    (hw : MemRandomL2 π w) {f : ι → EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : ∀ i ∈ s, MemRandomL2 π (f i)) :
    randomInner π w (fun ξ ↦ ∑ i ∈ s, f i ξ) = ∑ i ∈ s, randomInner π w (f i) := by
  simp_rw [randomInner_def, star_sum, Finset.mul_sum, Finset.sum_mul]
  exact integral_finsetSum s fun i hi ↦ hw.integrable_mul_star_mul_density hπ (hf i hi)

theorem randomInner_self_re_nonneg (hπ : IsProbDensity π)
    (w : EuclideanSpace ℝ (Fin n) → ℂ) : 0 ≤ (randomInner π w w).re := by
  simp_rw [randomInner_def, mul_star_self_eq_norm_sq, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  exact integral_nonneg fun ξ ↦ mul_nonneg (sq_nonneg _) (hπ.nonneg ξ)

theorem jointInner_add_left (hπ : IsProbDensity π) (hψ₁ : MemJointL2 π ψ₁)
    (hψ₂ : MemJointL2 π ψ₂) (hϕ : MemJointL2 π ϕ) :
    jointInner π (ψ₁ + ψ₂) ϕ = jointInner π ψ₁ ϕ + jointInner π ψ₂ ϕ := by
  simp_rw [jointInner_def, Pi.add_apply, add_mul]
  exact integral_add (hψ₁.integrable_mul_star_mul_density hπ hϕ)
    (hψ₂.integrable_mul_star_mul_density hπ hϕ)

theorem jointInner_add_right (hπ : IsProbDensity π) (hψ : MemJointL2 π ψ)
    (hϕ₁ : MemJointL2 π ϕ₁) (hϕ₂ : MemJointL2 π ϕ₂) :
    jointInner π ψ (ϕ₁ + ϕ₂) = jointInner π ψ ϕ₁ + jointInner π ψ ϕ₂ := by
  simp_rw [jointInner_def, Pi.add_apply, star_add, mul_add, add_mul]
  exact integral_add (hψ.integrable_mul_star_mul_density hπ hϕ₁)
    (hψ.integrable_mul_star_mul_density hπ hϕ₂)

theorem jointInner_sub_left (hπ : IsProbDensity π) (hψ₁ : MemJointL2 π ψ₁)
    (hψ₂ : MemJointL2 π ψ₂) (hϕ : MemJointL2 π ϕ) :
    jointInner π (ψ₁ - ψ₂) ϕ = jointInner π ψ₁ ϕ - jointInner π ψ₂ ϕ := by
  simp_rw [jointInner_def, Pi.sub_apply, sub_mul]
  exact integral_sub (hψ₁.integrable_mul_star_mul_density hπ hϕ)
    (hψ₂.integrable_mul_star_mul_density hπ hϕ)

theorem jointInner_sub_right (hπ : IsProbDensity π) (hψ : MemJointL2 π ψ)
    (hϕ₁ : MemJointL2 π ϕ₁) (hϕ₂ : MemJointL2 π ϕ₂) :
    jointInner π ψ (ϕ₁ - ϕ₂) = jointInner π ψ ϕ₁ - jointInner π ψ ϕ₂ := by
  simp_rw [jointInner_def, Pi.sub_apply, star_sub, mul_sub, sub_mul]
  exact integral_sub (hψ.integrable_mul_star_mul_density hπ hϕ₁)
    (hψ.integrable_mul_star_mul_density hπ hϕ₂)

theorem jointInner_sum_left {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ} (hπ : IsProbDensity π)
    (hf : ∀ i ∈ s, MemJointL2 π (f i)) (hϕ : MemJointL2 π ϕ) :
    jointInner π (fun x ξ ↦ ∑ i ∈ s, f i x ξ) ϕ = ∑ i ∈ s, jointInner π (f i) ϕ := by
  simp_rw [jointInner_def, Finset.sum_mul]
  exact integral_finsetSum s fun i hi ↦ (hf i hi).integrable_mul_star_mul_density hπ hϕ

theorem jointInner_sum_right {ι : Type*} (s : Finset ι) (hπ : IsProbDensity π)
    (hψ : MemJointL2 π ψ) {f : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : ∀ i ∈ s, MemJointL2 π (f i)) :
    jointInner π ψ (fun x ξ ↦ ∑ i ∈ s, f i x ξ) = ∑ i ∈ s, jointInner π ψ (f i) := by
  simp_rw [jointInner_def, star_sum, Finset.mul_sum, Finset.sum_mul]
  exact integral_finsetSum s fun i hi ↦ hψ.integrable_mul_star_mul_density hπ (hf i hi)

theorem jointInner_self_re_nonneg (hπ : IsProbDensity π)
    (ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) :
    0 ≤ (jointInner π ψ ψ).re := by
  simp_rw [jointInner_def, mul_star_self_eq_norm_sq, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  exact integral_nonneg fun p ↦ mul_nonneg (sq_nonneg _) (hπ.nonneg p.2)

theorem partialInnerX_add_left {ξ : EuclideanSpace ℝ (Fin n)}
    (hψ₁ : MemLp (fun x ↦ ψ₁ x ξ) 2 volume) (hψ₂ : MemLp (fun x ↦ ψ₂ x ξ) 2 volume)
    (hu : MemLp u 2 volume) :
    partialInnerX (ψ₁ + ψ₂) u ξ = partialInnerX ψ₁ u ξ + partialInnerX ψ₂ u ξ :=
  spatialInner_add_left hψ₁ hψ₂ hu

theorem partialInnerX_sub_left {ξ : EuclideanSpace ℝ (Fin n)}
    (hψ₁ : MemLp (fun x ↦ ψ₁ x ξ) 2 volume) (hψ₂ : MemLp (fun x ↦ ψ₂ x ξ) 2 volume)
    (hu : MemLp u 2 volume) :
    partialInnerX (ψ₁ - ψ₂) u ξ = partialInnerX ψ₁ u ξ - partialInnerX ψ₂ u ξ :=
  spatialInner_sub_left hψ₁ hψ₂ hu

theorem partialInnerX_sum_left {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ i ∈ s, MemLp (fun x ↦ f i x ξ) 2 volume) (hu : MemLp u 2 volume) :
    partialInnerX (fun x ξ' ↦ ∑ i ∈ s, f i x ξ') u ξ = ∑ i ∈ s, partialInnerX (f i) u ξ :=
  spatialInner_sum_left s hf hu

theorem partialInnerXi_add_left {x : EuclideanSpace ℝ (Fin m)} (hπ : IsProbDensity π)
    (hψ₁ : MemRandomL2 π (ψ₁ x)) (hψ₂ : MemRandomL2 π (ψ₂ x)) (hw : MemRandomL2 π w) :
    partialInnerXi π (ψ₁ + ψ₂) w x = partialInnerXi π ψ₁ w x + partialInnerXi π ψ₂ w x :=
  randomInner_add_left hπ hψ₁ hψ₂ hw

theorem partialInnerXi_sub_left {x : EuclideanSpace ℝ (Fin m)} (hπ : IsProbDensity π)
    (hψ₁ : MemRandomL2 π (ψ₁ x)) (hψ₂ : MemRandomL2 π (ψ₂ x)) (hw : MemRandomL2 π w) :
    partialInnerXi π (ψ₁ - ψ₂) w x = partialInnerXi π ψ₁ w x - partialInnerXi π ψ₂ w x :=
  randomInner_sub_left hπ hψ₁ hψ₂ hw

theorem partialInnerXi_sum_left {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin m)}
    (hπ : IsProbDensity π) (hf : ∀ i ∈ s, MemRandomL2 π (f i x)) (hw : MemRandomL2 π w) :
    partialInnerXi π (fun x' ξ ↦ ∑ i ∈ s, f i x' ξ) w x = ∑ i ∈ s, partialInnerXi π (f i) w x :=
  randomInner_sum_left s hπ hf hw

theorem randomExpect_const (hπ : IsProbDensity π) (c : ℂ) :
    randomExpect π (fun _ ↦ c) = c := by
  have := isProbabilityMeasure_randomMeasure hπ
  rw [randomExpect_eq_integral_randomMeasure hπ]; simp

/-- Fubini representation of `jointInner`: integrating first in `ξ` and then in `x`. -/
theorem jointInner_eq_iterated (hπ : IsProbDensity π) (hψ : MemJointL2 π ψ)
    (hϕ : MemJointL2 π ϕ) :
    jointInner π ψ ϕ = ∫ x, ∫ ξ, ψ x ξ * star (ϕ x ξ) * (π ξ : ℂ) := by
  rw [jointInner_def, Measure.volume_eq_prod,
    integral_prod _ (hψ.integrable_mul_star_mul_density hπ hϕ)]

/-- Symmetric Fubini representation of `jointInner`: integrating first in `x` and then against
`π(ξ) dξ`. -/
theorem jointInner_eq_iterated_symm (hπ : IsProbDensity π) (hψ : MemJointL2 π ψ)
    (hϕ : MemJointL2 π ϕ) :
    jointInner π ψ ϕ = ∫ ξ, (∫ x, ψ x ξ * star (ϕ x ξ)) * (π ξ : ℂ) := by
  rw [jointInner_def, Measure.volume_eq_prod,
    integral_prod_symm _ (hψ.integrable_mul_star_mul_density hπ hϕ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
  dsimp only; rw [integral_mul_const]

/-- Contracting a joint `L²` function `g` with a spatial `L²` function `u` yields a function in
`MemRandomL2 π`. -/
theorem memRandomL2_partialInnerX (hπ : IsProbDensity π) (hg : MemJointL2 π g)
    (hu : MemLp u 2 volume) : MemRandomL2 π (partialInnerX g u) := by
  have := sigmaFinite_randomMeasure hπ
  exact memLp_two_integral_mul_star_right (hg.comp_measurePreserving Measure.measurePreserving_swap)
    hu

/-- Contracting a joint `L²` function `g` with a `MemRandomL2 π` function `w` yields a function in
spatial `L²(ℝᵐ)`. -/
theorem memLp_partialInnerXi (hπ : IsProbDensity π) (hg : MemJointL2 π g)
    (hw : MemRandomL2 π w) : MemLp (partialInnerXi π g w) 2 volume := by
  have := sigmaFinite_randomMeasure hπ
  refine (memLp_two_integral_mul_star_right hg hw).ae_eq (Filter.Eventually.of_forall fun x ↦ ?_)
  exact (randomInner_eq_integral_randomMeasure hπ (g x) w).symm

/-- Adjointness `⟨g, u w⟩_{x,ξ} = ⟨⟨g, w⟩_ξ, u⟩_x`. -/
theorem jointInner_mul_right_eq_spatialInner (hπ : IsProbDensity π) (hg : MemJointL2 π g)
    (hu : MemLp u 2 volume) (hw : MemRandomL2 π w) :
    jointInner π g (fun x ξ ↦ u x * w ξ) = spatialInner (partialInnerXi π g w) u := by
  rw [jointInner_eq_iterated hπ hg (memJointL2_mul hπ hu hw), spatialInner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
  dsimp only; rw [partialInnerXi_def, randomInner_def, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
  dsimp only; rw [star_mul']; ring

/-- Adjointness `⟨g, u w⟩_{x,ξ} = ⟨⟨g, u⟩_x, w⟩_ξ`. -/
theorem jointInner_mul_right_eq_randomInner (hπ : IsProbDensity π) (hg : MemJointL2 π g)
    (hu : MemLp u 2 volume) (hw : MemRandomL2 π w) :
    jointInner π g (fun x ξ ↦ u x * w ξ) = randomInner π (partialInnerX g u) w := by
  rw [jointInner_eq_iterated_symm hπ hg (memJointL2_mul hπ hu hw), randomInner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
  dsimp only; congr 1; rw [partialInnerX_def, spatialInner_def, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
  dsimp only; rw [star_mul']; ring

/-- For `u ∈ L²(ℝᵐ)`, `⟨u, u⟩_x = 0` if and only if `u = 0` Lebesgue-almost everywhere. -/
theorem spatialInner_self_eq_zero_iff_ae (hu : MemLp u 2 volume) :
    spatialInner u u = 0 ↔ u =ᵐ[volume] 0 := by
  rw [spatialInner_def, integral_mul_star_eq_inner_toLp hu hu, inner_self_eq_zero]
  exact toLp_eq_zero_iff_ae hu

/-- For continuous `u ∈ L²(ℝᵐ)`, `⟨u, u⟩_x = 0` if and only if `u` vanishes everywhere on `ℝᵐ`. -/
theorem spatialInner_self_eq_zero_iff_of_continuous (hu_cont : Continuous u)
    (hu : MemLp u 2 volume) : spatialInner u u = 0 ↔ ∀ x, u x = 0 := by
  rw [spatialInner_self_eq_zero_iff_ae hu, hu_cont.ae_eq_iff_eq volume continuous_zero, funext_iff]
  rfl

/-- For `w ∈ MemRandomL2 π`, `⟨w, w⟩_ξ = 0` if and only if `w = 0` `randomMeasure π`-almost
everywhere. -/
theorem randomInner_self_eq_zero_iff_ae (hπ : IsProbDensity π) (hw : MemRandomL2 π w) :
    randomInner π w w = 0 ↔ w =ᵐ[randomMeasure π] 0 := by
  rw [randomInner_eq_integral_randomMeasure hπ, integral_mul_star_eq_inner_toLp hw hw,
    inner_self_eq_zero]
  exact toLp_eq_zero_iff_ae hw

/-- For continuous `w ∈ MemRandomL2 π` under a strictly positive probability density `π`,
`⟨w, w⟩_ξ = 0` if and only if `w` vanishes everywhere on `ℝⁿ`. -/
theorem randomInner_self_eq_zero_iff_of_continuous_pos (hπ : IsProbDensity π)
    (hπ_pos : ∀ ξ, 0 < π ξ) (hw_cont : Continuous w) (hw : MemRandomL2 π w) :
    randomInner π w w = 0 ↔ ∀ ξ, w ξ = 0 := by
  rw [randomInner_self_eq_zero_iff_ae hπ hw]
  refine ⟨fun hae ↦ ?_, fun h0 ↦ Filter.Eventually.of_forall h0⟩
  have hae_vol : w =ᵐ[volume] 0 := by
    filter_upwards [(ae_withDensity_iff hπ.measurable.ennreal_ofReal).mp hae] with ξ hξ
    exact hξ (ENNReal.ofReal_pos.mpr (hπ_pos ξ)).ne'
  exact congr_fun ((hw_cont.ae_eq_iff_eq volume continuous_zero).mp hae_vol)

private lemma jointNorm_eq_norm_toLp (hπ : IsProbDensity π) (hψ : MemJointL2 π ψ) :
    jointNorm π ψ = ‖hψ.toLp (Function.uncurry ψ)‖ := by
  rw [jointNorm_def, jointInner_eq_integral_jointMeasure hπ]
  exact sqrt_re_integral_mul_star_self_eq_norm_toLp hψ

/-- Under a probability density `π`, `jointNorm π ψ ^ 2 = (jointInner π ψ ψ).re`. -/
theorem jointNorm_sq (hπ : IsProbDensity π)
    (ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) :
    jointNorm π ψ ^ 2 = (jointInner π ψ ψ).re :=
  Real.sq_sqrt (jointInner_self_re_nonneg hπ ψ)

/-- For `ψ ∈ MemJointL2 π`, `jointNorm π ψ = 0` if and only if `ψ = 0` `jointMeasure π`-almost
everywhere. -/
theorem jointNorm_eq_zero_iff_ae (hπ : IsProbDensity π) (hψ : MemJointL2 π ψ) :
    jointNorm π ψ = 0 ↔ Function.uncurry ψ =ᵐ[jointMeasure π] 0 := by
  rw [jointNorm_eq_norm_toLp hπ hψ, norm_eq_zero]; exact toLp_eq_zero_iff_ae hψ

/-- For jointly continuous `ψ ∈ MemJointL2 π` under a strictly positive probability density `π`,
`jointNorm π ψ = 0` if and only if `ψ` vanishes identically on `ℝᵐ × ℝⁿ`. -/
theorem jointNorm_eq_zero_iff_of_continuous_pos (hπ : IsProbDensity π) (hπ_pos : ∀ ξ, 0 < π ξ)
    (hψ_cont : Continuous (Function.uncurry ψ)) (hψ : MemJointL2 π ψ) :
    jointNorm π ψ = 0 ↔ ∀ x ξ, ψ x ξ = 0 := by
  rw [jointNorm_eq_zero_iff_ae hπ hψ]
  refine ⟨fun hae x ξ ↦ ?_, fun h0 ↦ Filter.Eventually.of_forall fun p ↦ h0 p.1 p.2⟩
  rw [jointMeasure_eq_withDensity hπ] at hae
  have hm : Measurable fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (π p.2) := hπ.measurable.ennreal_ofReal.comp measurable_snd
  have hae_vol : Function.uncurry ψ =ᵐ[volume] 0 := by
    filter_upwards [(ae_withDensity_iff hm).mp hae] with p hp
    exact hp (ENNReal.ofReal_pos.mpr (hπ_pos p.2)).ne'
  exact congr_fun ((hψ_cont.ae_eq_iff_eq volume continuous_zero).mp hae_vol) (x, ξ)

theorem jointNorm_add_sq (hπ : IsProbDensity π) (hψ : MemJointL2 π ψ) (hϕ : MemJointL2 π ϕ) :
    jointNorm π (ψ + ϕ) ^ 2 =
      jointNorm π ψ ^ 2 + 2 * (jointInner π ψ ϕ).re + jointNorm π ϕ ^ 2 := by
  rw [jointNorm_sq hπ, jointNorm_sq hπ, jointNorm_sq hπ,
    jointInner_add_left hπ hψ hϕ (hψ.add hϕ),
    jointInner_add_right hπ hψ hψ hϕ, jointInner_add_right hπ hϕ hψ hϕ, ← star_jointInner π ψ ϕ]
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re]; ring

theorem jointNorm_sub_sq (hπ : IsProbDensity π) (hψ : MemJointL2 π ψ) (hϕ : MemJointL2 π ϕ) :
    jointNorm π (ψ - ϕ) ^ 2 =
      jointNorm π ψ ^ 2 - 2 * (jointInner π ψ ϕ).re + jointNorm π ϕ ^ 2 := by
  rw [jointNorm_sq hπ, jointNorm_sq hπ, jointNorm_sq hπ,
    jointInner_sub_left hπ hψ hϕ (hψ.sub hϕ),
    jointInner_sub_right hπ hψ hψ hϕ, jointInner_sub_right hπ hϕ hψ hϕ, ← star_jointInner π ψ ϕ]
  simp only [Complex.sub_re, Complex.star_def, Complex.conj_re]; ring

/-- Pythagorean identity in `MemJointL2 π`: if `⟨ψ, ϕ⟩_{x,ξ} = 0`, then
`‖ψ + ϕ‖² = ‖ψ‖² + ‖ϕ‖²`. -/
theorem jointNorm_add_sq_of_orthog (hπ : IsProbDensity π) (hψ : MemJointL2 π ψ)
    (hϕ : MemJointL2 π ϕ) (horth : jointInner π ψ ϕ = 0) :
    jointNorm π (ψ + ϕ) ^ 2 = jointNorm π ψ ^ 2 + jointNorm π ϕ ^ 2 := by
  simp [jointNorm_add_sq hπ hψ hϕ, horth]

/-- Cauchy-Schwarz inequality for `jointInner` and `jointNorm`. -/
theorem norm_jointInner_le (hπ : IsProbDensity π) (hψ : MemJointL2 π ψ) (hϕ : MemJointL2 π ϕ) :
    ‖jointInner π ψ ϕ‖ ≤ jointNorm π ψ * jointNorm π ϕ := by
  rw [jointInner_eq_integral_jointMeasure hπ, jointNorm_eq_norm_toLp hπ hψ,
    jointNorm_eq_norm_toLp hπ hϕ, mul_comm]
  change ‖∫ p, Function.uncurry ψ p * star (Function.uncurry ϕ p) ∂jointMeasure π‖ ≤ _
  rw [integral_mul_star_eq_inner_toLp hψ hϕ]; exact norm_inner_le_norm _ _

/-- Triangle inequality for `jointNorm` on `MemJointL2 π`. -/
theorem jointNorm_add_le (hπ : IsProbDensity π) (hψ : MemJointL2 π ψ) (hϕ : MemJointL2 π ϕ) :
    jointNorm π (ψ + ϕ) ≤ jointNorm π ψ + jointNorm π ϕ := by
  rw [jointNorm_eq_norm_toLp hπ (hψ.add hϕ), jointNorm_eq_norm_toLp hπ hψ,
    jointNorm_eq_norm_toLp hπ hϕ]
  change ‖(MemLp.add hψ hϕ).toLp (Function.uncurry ψ + Function.uncurry ϕ)‖ ≤ _
  rw [MemLp.toLp_add]; exact norm_add_le _ _

end WeightedL2InnerAndNorm

/-! ### 3. Uncertain semiclassical Schrödinger operator and Cauchy problem -/

/-- Right-hand side operator `F(ψ)(x, ξ) = (1 / (i ε)) (-(ε² / 2) Δ_x ψ(x, ξ) + V(x, ξ) ψ(x, ξ))`
of the uncertain semiclassical Schrödinger equation. -/
noncomputable def schrodingerRHS {m n : ℕ} (ε : ℝ)
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (1 / (Complex.I * (ε : ℂ))) *
    (-(((ε ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (fun y ↦ ψ y ξ) x) + (V x ξ : ℂ) * ψ x ξ)

theorem schrodingerRHS_def {m n : ℕ} (ε : ℝ)
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) :
    schrodingerRHS ε V ψ x ξ = (1 / (Complex.I * (ε : ℂ))) *
      (-(((ε ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (fun y ↦ ψ y ξ) x) +
        (V x ξ : ℂ) * ψ x ξ) := rfl

section SchrodingerAlgebra
variable {m n : ℕ} (ε : ℝ) (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)

@[simp, grind =] theorem schrodingerRHS_zero (x : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n)) : schrodingerRHS ε V 0 x ξ = 0 := by simp [schrodingerRHS_def]

@[simp, grind =] theorem schrodingerRHS_neg
    (ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) :
    schrodingerRHS ε V (-ψ) x ξ = -schrodingerRHS ε V ψ x ξ := by
  have hlap : Laplacian.laplacian (fun y ↦ -ψ y ξ) x = -Laplacian.laplacian (fun y ↦ ψ y ξ) x :=
    congr_fun (InnerProductSpace.laplacian_neg (f := fun y ↦ ψ y ξ)) x
  simp only [schrodingerRHS_def, Pi.neg_apply, hlap]; ring

theorem schrodingerRHS_add {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n))
    (h₁ : ContDiff ℝ 2 (fun y ↦ ψ₁ y ξ)) (h₂ : ContDiff ℝ 2 (fun y ↦ ψ₂ y ξ)) :
    schrodingerRHS ε V (ψ₁ + ψ₂) x ξ =
      schrodingerRHS ε V ψ₁ x ξ + schrodingerRHS ε V ψ₂ x ξ := by
  have hlap : Laplacian.laplacian (fun y ↦ ψ₁ y ξ + ψ₂ y ξ) x =
      Laplacian.laplacian (fun y ↦ ψ₁ y ξ) x + Laplacian.laplacian (fun y ↦ ψ₂ y ξ) x :=
    h₁.contDiffAt.laplacian_add h₂.contDiffAt
  simp only [schrodingerRHS_def, Pi.add_apply, hlap]; ring

theorem schrodingerRHS_smul (c : ℂ)
    {ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n))
    (hψ : ContDiff ℝ 2 (fun y ↦ ψ y ξ)) :
    schrodingerRHS ε V (c • ψ) x ξ = c * schrodingerRHS ε V ψ x ξ := by
  have hlap : Laplacian.laplacian (fun y ↦ c * ψ y ξ) x =
      c * Laplacian.laplacian (fun y ↦ ψ y ξ) x := InnerProductSpace.laplacian_smul c hψ.contDiffAt
  simp only [schrodingerRHS_def, Pi.smul_apply, smul_eq_mul, hlap]; ring

theorem schrodingerRHS_sum {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n))
    (hf : ∀ i ∈ s, ContDiff ℝ 2 (fun y ↦ f i y ξ)) :
    schrodingerRHS ε V (fun y ξ' ↦ ∑ i ∈ s, f i y ξ') x ξ =
      ∑ i ∈ s, schrodingerRHS ε V (f i) x ξ := by
  classical
  induction s using Finset.induction with
  | empty => exact schrodingerRHS_zero ε V x ξ
  | insert a s ha ih =>
    have hs_cd : ∀ i ∈ s, ContDiff ℝ 2 (fun y ↦ f i y ξ) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd := schrodingerRHS_add ε V (ψ₁ := f a) (ψ₂ := fun y ξ' ↦ ∑ i ∈ s, f i y ξ')
      x ξ (hf a (Finset.mem_insert_self a s)) (ContDiff.sum hs_cd)
    simp_rw [Finset.sum_insert ha]; exact hadd.trans (by rw [ih hs_cd])

end SchrodingerAlgebra

/-- Strong solution predicate for the Cauchy problem of the uncertain semiclassical Schrödinger
equation `i ε ∂_t ψ(t, x, ξ) = -(ε² / 2) Δ_x ψ(t, x, ξ) + V(x, ξ) ψ(t, x, ξ)` with initial datum
`ψ(0, x, ξ) = ψ₀(x, ξ)`. -/
def IsUncertainSchrodingerSol {m n : ℕ} (ε : ℝ)
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  (∀ t x ξ, DifferentiableAt ℝ (fun s ↦ ψ s x ξ) t) ∧
    (∀ t ξ, ContDiff ℝ 2 (fun y ↦ ψ t y ξ)) ∧
    (∀ t x ξ, Complex.I * (ε : ℂ) * deriv (fun s ↦ ψ s x ξ) t =
      -(((ε ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (fun y ↦ ψ t y ξ) x) +
        (V x ξ : ℂ) * ψ t x ξ) ∧
    (∀ x ξ, ψ 0 x ξ = ψ₀ x ξ)

section SchrodingerSolAPI
variable {m n : ℕ} {ε : ℝ} {V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
  {ψ₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
  {ψ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}

theorem isUncertainSchrodingerSol_def (ε : ℝ)
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) :
    IsUncertainSchrodingerSol ε V ψ₀ ψ =
      ((∀ t x ξ, DifferentiableAt ℝ (fun s ↦ ψ s x ξ) t) ∧
        (∀ t ξ, ContDiff ℝ 2 (fun y ↦ ψ t y ξ)) ∧
        (∀ t x ξ, Complex.I * (ε : ℂ) * deriv (fun s ↦ ψ s x ξ) t =
          -(((ε ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (fun y ↦ ψ t y ξ) x) +
            (V x ξ : ℂ) * ψ t x ξ) ∧
        (∀ x ξ, ψ 0 x ξ = ψ₀ x ξ)) := rfl

@[simp, grind =] theorem isUncertainSchrodingerSol_iff :
    IsUncertainSchrodingerSol ε V ψ₀ ψ ↔
      (∀ t x ξ, DifferentiableAt ℝ (fun s ↦ ψ s x ξ) t) ∧
        (∀ t ξ, ContDiff ℝ 2 (fun y ↦ ψ t y ξ)) ∧
        (∀ t x ξ, Complex.I * (ε : ℂ) * deriv (fun s ↦ ψ s x ξ) t =
          -(((ε ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (fun y ↦ ψ t y ξ) x) +
            (V x ξ : ℂ) * ψ t x ξ) ∧
        (∀ x ξ, ψ 0 x ξ = ψ₀ x ξ) := Iff.rfl

/-- When `ε ≠ 0`, any solution `ψ` of `IsUncertainSchrodingerSol ε V ψ₀ ψ` satisfies
`∂_t ψ(t, x, ξ) = schrodingerRHS ε V (ψ t) x ξ`. -/
theorem IsUncertainSchrodingerSol.deriv_eq_schrodingerRHS
    (hsol : IsUncertainSchrodingerSol ε V ψ₀ ψ) (hε : ε ≠ 0)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) :
    deriv (fun s ↦ ψ s x ξ) t = schrodingerRHS ε V (ψ t) x ξ := by
  have hc : Complex.I * (ε : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hε)
  rw [schrodingerRHS_def, ← hsol.2.2.1 t x ξ, one_div, inv_mul_cancel_left₀ hc]

end SchrodingerSolAPI

/-! ### 4. Low-rank ansatz and manifold `𝓜ᵣ` -/

/-- A family `X : Fin r → ℝᵐ → ℂ` of Lebesgue a.e. strongly measurable spatial basis functions
satisfying `⟨Xᵢ, Xⱼ⟩_x = δᵢⱼ`. -/
def IsSpatialOrthonormal {m r : ℕ} (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) : Prop :=
  (∀ i, AEStronglyMeasurable (X i) volume) ∧
    (∀ i j, spatialInner (X i) (X j) = if i = j then 1 else 0)

theorem isSpatialOrthonormal_def {m r : ℕ} (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) :
    IsSpatialOrthonormal X = ((∀ i, AEStronglyMeasurable (X i) volume) ∧
      (∀ i j, spatialInner (X i) (X j) = if i = j then 1 else 0)) := rfl

@[simp, grind =] theorem isSpatialOrthonormal_iff {m r : ℕ}
    {X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ} :
    IsSpatialOrthonormal X ↔ (∀ i, AEStronglyMeasurable (X i) volume) ∧
      (∀ i j, spatialInner (X i) (X j) = if i = j then 1 else 0) := Iff.rfl

/-- Every member of an orthonormal spatial family belongs to `L²(ℝᵐ)`. -/
theorem IsSpatialOrthonormal.memLp {m r : ℕ} {X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ}
    (hX : IsSpatialOrthonormal X) (i : Fin r) : MemLp (X i) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (hX.1 i)]
  have hint : Integrable (fun x ↦ X i x * star (X i x)) volume := by
    by_contra h
    have h0 : spatialInner (X i) (X i) = 0 := integral_undef h
    have h1 := hX.2 i i; simp [h0] at h1
  simpa [norm_mul, norm_star, sq] using hint.norm

/-- A family `W : Fin r → ℝⁿ → ℂ` of Lebesgue a.e. strongly measurable random basis functions
satisfying `⟨Wᵢ, Wⱼ⟩_ξ = δᵢⱼ` under the density `π`. -/
def IsRandomOrthonormal {n r : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  (∀ j, AEStronglyMeasurable (W j) volume) ∧
    (∀ i j, randomInner π (W i) (W j) = if i = j then 1 else 0)

theorem isRandomOrthonormal_def {n r : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ) :
    IsRandomOrthonormal π W = ((∀ j, AEStronglyMeasurable (W j) volume) ∧
      (∀ i j, randomInner π (W i) (W j) = if i = j then 1 else 0)) := rfl

@[simp, grind =] theorem isRandomOrthonormal_iff {n r : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ} :
    IsRandomOrthonormal π W ↔ (∀ j, AEStronglyMeasurable (W j) volume) ∧
      (∀ i j, randomInner π (W i) (W j) = if i = j then 1 else 0) := Iff.rfl

/-- Under a probability density `π`, every member of a `π`-orthonormal random family belongs to
`MemRandomL2 π`. -/
theorem IsRandomOrthonormal.memRandomL2 {n r : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ} (hπ : IsProbDensity π)
    (hW : IsRandomOrthonormal π W) (j : Fin r) : MemRandomL2 π (W j) := by
  have hw_meas := (hW.1 j).mono_ac (randomMeasure_absolutelyContinuous π)
  rw [memRandomL2_iff, memLp_two_iff_integrable_sq_norm hw_meas]
  have hint : Integrable (fun ξ ↦ W j ξ * star (W j ξ)) (randomMeasure π) := by
    by_contra h
    have h0 : randomInner π (W j) (W j) = 0 :=
      (randomInner_eq_integral_randomMeasure hπ _ _).trans (integral_undef h)
    have h1 := hW.2 j j; simp [h0] at h1
  simpa [norm_mul, norm_star, sq] using hint.norm

/-- Evaluation of a separated rank-`r` ansatz `∑ᵢ ∑ⱼ Xᵢ(x) Sᵢⱼ Wⱼ(ξ)`. -/
def lowRankEval {m n r : ℕ} (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ)
    (S : Matrix (Fin r) (Fin r) ℂ) (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑ i : Fin r, ∑ j : Fin r, X i x * S i j * W j ξ

theorem lowRankEval_def {m n r : ℕ} (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ)
    (S : Matrix (Fin r) (Fin r) ℂ) (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) :
    lowRankEval X S W x ξ = ∑ i : Fin r, ∑ j : Fin r, X i x * S i j * W j ξ := rfl

@[simp, grind =] theorem lowRankEval_zero_core {m n r : ℕ}
    (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) :
    lowRankEval X 0 W x ξ = 0 := by simp [lowRankEval_def]

section LowRankAPI
variable {m n r : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
  {X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ} {W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}

theorem memJointL2_lowRankEval_of_memLp (hπ : IsProbDensity π) (hX : ∀ i, MemLp (X i) 2 volume)
    (S : Matrix (Fin r) (Fin r) ℂ) (hW : ∀ j, MemRandomL2 π (W j)) :
    MemJointL2 π (lowRankEval X S W) := by
  refine memJointL2_finset_sum Finset.univ fun i _ ↦
    memJointL2_finset_sum Finset.univ fun j _ ↦ ?_
  have hterm : (fun x ξ ↦ X i x * S i j * W j ξ) = S i j • (fun x ξ ↦ X i x * W j ξ) := by
    ext x ξ; simp [smul_eq_mul, mul_left_comm, mul_assoc]
  rw [hterm]; exact (memJointL2_mul hπ (hX i) (hW j)).const_smul (S i j)

/-- For spatial-orthonormal `X` and `π`-orthonormal `W`, `lowRankEval X S W` belongs to
`MemJointL2 π`. -/
theorem memJointL2_lowRankEval (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (S : Matrix (Fin r) (Fin r) ℂ) (hW : IsRandomOrthonormal π W) :
    MemJointL2 π (lowRankEval X S W) :=
  memJointL2_lowRankEval_of_memLp hπ hX.memLp S (hW.memRandomL2 hπ)

/-- Contracting `lowRankEval X S W` against the orthonormal spatial basis element `Xᵢ` yields
`∑ⱼ Sᵢⱼ Wⱼ(ξ)`. -/
theorem partialInnerX_lowRankEval (hX : IsSpatialOrthonormal X)
    (S : Matrix (Fin r) (Fin r) ℂ) (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
    (i : Fin r) (ξ : EuclideanSpace ℝ (Fin n)) :
    partialInnerX (lowRankEval X S W) (X i) ξ = ∑ j : Fin r, S i j * W j ξ := by
  rw [partialInnerX_def]
  have hterm : ∀ k j : Fin r, MemLp (fun x ↦ X k x * S k j * W j ξ) 2 volume := fun k j ↦ by
    simpa [mul_assoc] using (hX.memLp k).mul_const (S k j * W j ξ)
  have hrow : ∀ k : Fin r, MemLp (fun x ↦ ∑ j : Fin r, X k x * S k j * W j ξ) 2 volume :=
    fun k ↦ memLp_finsetSum Finset.univ fun j _ ↦ hterm k j
  change spatialInner (fun x ↦ ∑ k : Fin r, ∑ j : Fin r, X k x * S k j * W j ξ) (X i) = _
  rw [spatialInner_sum_left Finset.univ (fun k _ ↦ hrow k) (hX.memLp i)]
  have h2 : ∀ k : Fin r, spatialInner (fun x ↦ ∑ j : Fin r, X k x * S k j * W j ξ) (X i) =
      ∑ j : Fin r, S k j * W j ξ * (if k = i then 1 else 0) := fun k ↦ by
    rw [spatialInner_sum_left Finset.univ (fun j _ ↦ hterm k j) (hX.memLp i)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsmul : (fun x ↦ X k x * S k j * W j ξ) = (S k j * W j ξ) • X k := by
      ext x; simp [smul_eq_mul, mul_comm, mul_left_comm]
    rw [hsmul, spatialInner_smul_left, hX.2 k i]
  simp_rw [h2]; rw [Finset.sum_comm]; simp

/-- Contracting `lowRankEval X S W` against the `π`-orthonormal random basis element `Wⱼ` yields
`∑ᵢ Xᵢ(x) Sᵢⱼ`. -/
theorem partialInnerXi_lowRankEval (hπ : IsProbDensity π) (hW : IsRandomOrthonormal π W)
    (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ)
    (j : Fin r) (x : EuclideanSpace ℝ (Fin m)) :
    partialInnerXi π (lowRankEval X S W) (W j) x = ∑ i : Fin r, X i x * S i j := by
  rw [partialInnerXi_def]
  have hrow : ∀ i : Fin r, MemRandomL2 π (fun ξ ↦ ∑ k : Fin r, X i x * S i k * W k ξ) :=
    fun i ↦ memRandomL2_finset_sum Finset.univ fun k _ ↦
      (hW.memRandomL2 hπ k).const_mul (X i x * S i k)
  change randomInner π (fun ξ ↦ ∑ i : Fin r, ∑ k : Fin r, X i x * S i k * W k ξ) (W j) = _
  rw [randomInner_sum_left Finset.univ hπ (fun i _ ↦ hrow i) (hW.memRandomL2 hπ j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [randomInner_sum_left Finset.univ hπ
    (fun k _ ↦ (hW.memRandomL2 hπ k).const_mul (X i x * S i k)) (hW.memRandomL2 hπ j)]
  have hterm : ∀ k : Fin r, randomInner π (fun ξ ↦ X i x * S i k * W k ξ) (W j) =
      X i x * S i k * (if k = j then 1 else 0) := fun k ↦ by
    change randomInner π ((X i x * S i k) • W k) (W j) = _
    rw [randomInner_smul_left, hW.2 k j]
  simp_rw [hterm]; simp

/-- Joint inner product of two low-rank functions sharing orthonormal bases `X` and `W` equals the
Frobenius inner product `∑ᵢ ∑ⱼ S₁ᵢⱼ S̄₂ᵢⱼ` of their core matrices. -/
theorem jointInner_lowRankEval (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) (S₁ S₂ : Matrix (Fin r) (Fin r) ℂ) :
    jointInner π (lowRankEval X S₁ W) (lowRankEval X S₂ W) =
      ∑ i : Fin r, ∑ j : Fin r, S₁ i j * star (S₂ i j) := by
  have hg := memJointL2_lowRankEval hπ hX S₁ hW
  have hterm : ∀ i j : Fin r, MemJointL2 π (fun x ξ ↦ X i x * S₂ i j * W j ξ) := fun i j ↦ by
    have heq : (fun x ξ ↦ X i x * S₂ i j * W j ξ) = S₂ i j • (fun x ξ ↦ X i x * W j ξ) := by
      ext x ξ; simp [smul_eq_mul, mul_left_comm, mul_assoc]
    rw [heq]; exact (memJointL2_mul hπ (hX.memLp i) (hW.memRandomL2 hπ j)).const_smul (S₂ i j)
  have hrow : ∀ i : Fin r, MemJointL2 π (fun x ξ ↦ ∑ j : Fin r, X i x * S₂ i j * W j ξ) :=
    fun i ↦ memJointL2_finset_sum Finset.univ fun j _ ↦ hterm i j
  change jointInner π (lowRankEval X S₁ W)
    (fun x ξ ↦ ∑ i : Fin r, ∑ j : Fin r, X i x * S₂ i j * W j ξ) = _
  rw [jointInner_sum_right Finset.univ hπ hg (fun i _ ↦ hrow i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [jointInner_sum_right Finset.univ hπ hg (fun j _ ↦ hterm i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (fun x ξ ↦ X i x * S₂ i j * W j ξ) = S₂ i j • (fun x ξ ↦ X i x * W j ξ) := by
    ext x ξ; simp [smul_eq_mul, mul_left_comm, mul_assoc]
  rw [heq, jointInner_smul_right,
    jointInner_mul_right_eq_randomInner hπ hg (hX.memLp i) (hW.memRandomL2 hπ j)]
  have hpx : partialInnerX (lowRankEval X S₁ W) (X i) = fun ξ ↦ ∑ k : Fin r, S₁ i k * W k ξ := by
    ext ξ; exact partialInnerX_lowRankEval hX S₁ W i ξ
  rw [hpx, randomInner_sum_left Finset.univ hπ
    (fun k _ ↦ (hW.memRandomL2 hπ k).const_mul (S₁ i k)) (hW.memRandomL2 hπ j)]
  have hk : ∀ k : Fin r, randomInner π (fun ξ ↦ S₁ i k * W k ξ) (W j) =
      S₁ i k * (if k = j then 1 else 0) := fun k ↦ by
    change randomInner π (S₁ i k • W k) (W j) = _; rw [randomInner_smul_left, hW.2 k j]
  simp_rw [hk]; simp [mul_comm]

/-- Squared joint norm of `lowRankEval X S W` equals the squared Frobenius norm
`∑ᵢ ∑ⱼ ‖Sᵢⱼ‖²` of the core matrix `S`. -/
theorem jointNorm_lowRankEval_sq (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) (S : Matrix (Fin r) (Fin r) ℂ) :
    jointNorm π (lowRankEval X S W) ^ 2 = ∑ i : Fin r, ∑ j : Fin r, ‖S i j‖ ^ 2 := by
  rw [jointNorm_sq hπ, jointInner_lowRankEval hπ hX hW S S]
  simp_rw [mul_star_self_eq_norm_sq, ← Complex.ofReal_sum, Complex.ofReal_re]

end LowRankAPI

/-- The rank-`r` manifold `𝓜ᵣ` of wave functions admitting a separated representation
`∑ᵢ ∑ⱼ Xᵢ Sᵢⱼ Wⱼ` with spatial-orthonormal `X`, `π`-orthonormal `W`, and nonsingular `r × r`
core matrix `S`. -/
def lowRankManifold {m n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℕ) :
    Set (EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) :=
  {ψ | ∃ (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ)
      (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ),
    IsSpatialOrthonormal X ∧ IsRandomOrthonormal π W ∧ IsUnit S ∧ ψ = lowRankEval X S W}

theorem lowRankManifold_def {m n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℕ) :
    lowRankManifold (m := m) π r =
      {ψ | ∃ (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ)
          (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ),
        IsSpatialOrthonormal X ∧ IsRandomOrthonormal π W ∧ IsUnit S ∧ ψ = lowRankEval X S W} :=
  rfl

@[simp, grind =] theorem mem_lowRankManifold_iff {m n r : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ} :
    ψ ∈ lowRankManifold π r ↔
      ∃ (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ)
          (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ),
        IsSpatialOrthonormal X ∧ IsRandomOrthonormal π W ∧ IsUnit S ∧ ψ = lowRankEval X S W :=
  Iff.rfl

/-- Under a probability density `π`, every wave function in `lowRankManifold π r` belongs to
`MemJointL2 π`. -/
theorem memJointL2_of_mem_lowRankManifold {m n r : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hπ : IsProbDensity π) (hψ : ψ ∈ lowRankManifold π r) : MemJointL2 π ψ := by
  rcases hψ with ⟨X, S, W, hX, hW, _, rfl⟩
  exact memJointL2_lowRankEval hπ hX S hW

end Papers.arxiv_2602_06808
