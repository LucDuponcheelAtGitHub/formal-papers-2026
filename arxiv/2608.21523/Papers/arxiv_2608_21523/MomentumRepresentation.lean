module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas R. Harvey, "What Neural Network
   Field Theory Can and Cannot Realise on a Computer", arXiv:2608.21523 (v2),
   https://arxiv.org/abs/2608.21523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21523.Defs
public import TauCeti.Analysis.Bochner.BochnerTheorem
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Momentum-Space Representation and Spatial-Smearing Convexity (Steps 1–2)

This module formalizes Steps 1 and 2 of the proof of Theorem 2.1 (`\label{thm:main}`) in
Appendix A (`\label{app:proof}`) of Thomas R. Harvey, *What Neural Network Field Theory Can and
Cannot Realise on a Computer* (`arXiv:2608.21523v2`).

## Main declarations

* `Papers.arxiv_2608_21523.twoPointKernel`: the translation-reduced two-point kernel
  `K(z) = S₂(z, 0)`.
* `Papers.arxiv_2608_21523.twoPointFn_eq_twoPointKernel_sub`: translation reduction
  `S₂(x, y) = K(x - y)`.
* `Papers.arxiv_2608_21523.isPositiveDefiniteSub_twoPointKernel`: positive definiteness of
  `z ↦ (K z : ℂ)` from `(R1)`.
* `Papers.arxiv_2608_21523.momentumMeasure`: the unique finite Borel momentum measure
  `ν = TauCeti.bochnerMeasure (fun z => (K z : ℂ))` representing `K` by Bochner's theorem.
* `Papers.arxiv_2608_21523.momentumMeasure_map_linearIsometryEquiv`: `O(d)` invariance of `ν`.
* `Papers.arxiv_2608_21523.gaussianSmearedTwoPointFn`: spatially smeared two-point function
  `k_w(t)` with Gaussian spatial test function `φ(x) = exp(-‖x‖²)`.
* `Papers.arxiv_2608_21523.gaussianSmearedTwoPointFn_eq_integral_cos`: momentum-space
  cosine representation `k_w(t) = ∫ p, cos(2π p₀ t) w(p_⊥) dν(p)` (`\label{eq:kwdef}`).
* `Papers.arxiv_2608_21523.gaussianSmearedTwoPointFn_convexOn`: convexity of `k_w` on `[0, ∞)`
  from two-point reflection positivity `(R4)` (Equation `(A.4)` / `\label{eq:convex}`).

## Source correspondence

* Appendix A (`\label{app:proof}`), Step 1 (`\label{eq:pole}`–`(A.1)`) and Step 2
  (`\label{eq:kwdef}`, `\label{eq:convex}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ComplexConjugate Filter
open scoped ENNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2608_21523

section Step1

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- The translation-reduced two-point kernel `K(z) = S₂(z, 0)` on `EuclideanSpace ℝ (Fin d)`. -/
def twoPointKernel (μ : Measure Ω) (f : Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  twoPointFn μ f z 0

/-- Under Euclidean invariance `(R2)`, `S₂(x, y) = K(x - y)`. -/
theorem twoPointFn_eq_twoPointKernel_sub {μ : Measure Ω}
    {f : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hinv : IsEuclideanInvariantTwoPoint μ f)
    (x y : EuclideanSpace ℝ (Fin d)) :
    twoPointFn μ f x y = twoPointKernel μ f (x - y) := by
  have h := hinv (IsometryEquiv.addRight (-y)) x y
  simpa [twoPointKernel, sub_eq_add_neg] using h.symm

/-- Under Euclidean invariance `(R2)`, `K` is invariant under every orthogonal linear
isometry `U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)`. -/
theorem twoPointKernel_linearIsometryEquiv {μ : Measure Ω}
    {f : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hinv : IsEuclideanInvariantTwoPoint μ f)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    twoPointKernel μ f (U z) = twoPointKernel μ f z := by
  have h := hinv U.toIsometryEquiv z 0
  simpa [twoPointKernel] using h

/-- The two-point kernel `K` is even: `K(-z) = K(z)`. -/
theorem twoPointKernel_neg {μ : Measure Ω}
    {f : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hinv : IsEuclideanInvariantTwoPoint μ f)
    (z : EuclideanSpace ℝ (Fin d)) :
    twoPointKernel μ f (-z) = twoPointKernel μ f z := by
  rw [twoPointKernel, twoPointFn_symm μ f (-z) 0, twoPointFn_eq_twoPointKernel_sub hinv 0 (-z),
    sub_neg_eq_add, zero_add]

/-- Cauchy–Schwarz pointwise variance bound `|K(z)| ≤ K(0)`. -/
theorem twoPointKernel_abs_le {μ : Measure Ω}
    {f : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPointwiseEnsemble μ f)
    (hinv : IsEuclideanInvariantTwoPoint μ f)
    (z : EuclideanSpace ℝ (Fin d)) :
    |twoPointKernel μ f z| ≤ twoPointKernel μ f 0 := by
  have h0_nonneg : 0 ≤ twoPointKernel μ f 0 := twoPointFn_self_nonneg μ f 0
  have hzz : twoPointFn μ f z z = twoPointKernel μ f 0 := by
    rw [twoPointFn_eq_twoPointKernel_sub hinv, sub_self]
  -- Non-negativity of `∫ ω, (t * f ω z + f ω 0)^2 ∂μ` for all `t : ℝ` gives `K(z)^2 ≤ K(0)^2`.
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * twoPointKernel μ f 0 + 2 * t * twoPointKernel μ f z +
      twoPointKernel μ f 0 := by
    intro t
    have hint1 : Integrable (fun ω => f ω z * f ω z) μ := hf.integrable_mul z z
    have hint2 : Integrable (fun ω => f ω z * f ω 0) μ := hf.integrable_mul z 0
    have hint3 : Integrable (fun ω => f ω 0 * f ω 0) μ := hf.integrable_mul 0 0
    have hpt : ∀ ω, (0 : ℝ) ≤ t ^ 2 * (f ω z * f ω z) + 2 * t * (f ω z * f ω 0) +
        f ω 0 * f ω 0 := fun ω => by
      nlinarith [sq_nonneg (t * f ω z + f ω 0)]
    have hnonneg : (0 : ℝ) ≤ ∫ ω, (((fun ω => t ^ 2 * (f ω z * f ω z)) +
        (fun ω => 2 * t * (f ω z * f ω 0))) ω + f ω 0 * f ω 0) ∂μ :=
      integral_nonneg hpt
    have hadd_fn : (fun ω => t ^ 2 * (f ω z * f ω z) + 2 * t * (f ω z * f ω 0)) =
        (fun ω => t ^ 2 * (f ω z * f ω z)) + (fun ω => 2 * t * (f ω z * f ω 0)) := rfl
    rw [integral_add ((hint1.const_mul (t ^ 2)).add (hint2.const_mul (2 * t))) hint3,
      ← hadd_fn, integral_add (hint1.const_mul (t ^ 2)) (hint2.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnonneg
    have h1 : ∫ ω, f ω z * f ω z ∂μ = twoPointKernel μ f 0 := hzz
    have h2 : ∫ ω, f ω z * f ω 0 ∂μ = twoPointKernel μ f z := rfl
    have h3 : ∫ ω, f ω 0 * f ω 0 ∂μ = twoPointKernel μ f 0 := rfl
    rw [h1, h2, h3] at hnonneg
    exact hnonneg
  have hsq : twoPointKernel μ f z ^ 2 ≤ twoPointKernel μ f 0 ^ 2 := by
    rcases h0_nonneg.eq_or_lt with h0 | hpos
    · have h1 := hquad 1
      have h2 := hquad (-1)
      rw [← h0] at h1 h2
      have hzero : twoPointKernel μ f z = 0 := by linarith
      rw [hzero, ← h0]
    · have h := hquad (-twoPointKernel μ f z / twoPointKernel μ f 0)
      have hne : twoPointKernel μ f 0 ≠ 0 := hpos.ne'
      have halg : (-twoPointKernel μ f z / twoPointKernel μ f 0) ^ 2 * twoPointKernel μ f 0 +
          2 * (-twoPointKernel μ f z / twoPointKernel μ f 0) * twoPointKernel μ f z +
          twoPointKernel μ f 0 =
          (twoPointKernel μ f 0 ^ 2 - twoPointKernel μ f z ^ 2) / twoPointKernel μ f 0 := by
        field_simp [hne]; ring
      rw [halg, le_div_iff₀ hpos, zero_mul] at h
      linarith
  nlinarith [abs_nonneg (twoPointKernel μ f z), sq_abs (twoPointKernel μ f z)]

/-- Positive definiteness of `z ↦ (K(z) : ℂ)` on `EuclideanSpace ℝ (Fin d)` from `(R1)`
and `(R2)`. -/
theorem isPositiveDefiniteSub_twoPointKernel {μ : Measure Ω}
    {f : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPointwiseEnsemble μ f)
    (hinv : IsEuclideanInvariantTwoPoint μ f) :
    TauCeti.IsPositiveDefiniteSub (fun z : EuclideanSpace ℝ (Fin d) =>
      (twoPointKernel μ f z : ℂ)) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro n c x
  have hterm : ∀ i j : Fin n,
      c i * conj (c j) * (twoPointKernel μ f (x i - x j) : ℂ) =
        ∫ ω, c i * conj (c j) * ((f ω (x i) : ℂ) * (f ω (x j) : ℂ)) ∂μ := by
    intro i j
    rw [← twoPointFn_eq_twoPointKernel_sub hinv, twoPointFn_def, ← Complex.ofRealCLM_apply,
      ← Complex.ofRealCLM.integral_comp_comm (hf.integrable_mul (x i) (x j)),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [Complex.ofRealCLM_apply]
    push_cast; ring
  simp_rw [hterm]
  have hint_sum : ∀ i j : Fin n,
      Integrable (fun ω => c i * conj (c j) * ((f ω (x i) : ℂ) * (f ω (x j) : ℂ))) μ := by
    intro i j
    have hmul : (fun ω => c i * conj (c j) * ((f ω (x i) : ℂ) * (f ω (x j) : ℂ))) =
        fun ω => (c i * conj (c j)) * ((f ω (x i) * f ω (x j) : ℝ) : ℂ) := by
      ext ω; push_cast; ring
    rw [hmul]
    exact ((hf.integrable_mul (x i) (x j)).ofReal).const_mul (c i * conj (c j))
  have hint_finset : ∀ (s : Finset (Fin n)) (g : Fin n → Ω → ℂ),
      (∀ a ∈ s, Integrable (g a) μ) → Integrable (fun ω => ∑ a ∈ s, g a ω) μ := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hadd : (fun ω => ∑ b ∈ insert a s, g b ω) = g a + fun ω => ∑ b ∈ s, g b ω := by
        ext ω; simp [Finset.sum_insert ha]
      rw [hadd]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))
  have hsum_comm : ∀ (s : Finset (Fin n)) (g : Fin n → Ω → ℂ),
      (∀ a ∈ s, Integrable (g a) μ) →
      (∑ a ∈ s, ∫ ω, g a ω ∂μ) = ∫ ω, (∑ a ∈ s, g a ω) ∂μ := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ih fun b hb => hg b (Finset.mem_insert_of_mem hb),
        ← integral_add (hg a (Finset.mem_insert_self a s))
          (hint_finset s g fun b hb => hg b (Finset.mem_insert_of_mem hb))]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp [Finset.sum_insert ha]
  simp_rw [hsum_comm Finset.univ _ fun j _ => hint_sum _ j]
  rw [hsum_comm Finset.univ _ fun i _ => hint_finset Finset.univ _ fun j _ => hint_sum i j,
    Complex.le_def]
  have hint_all := hint_finset Finset.univ _ fun i _ =>
    hint_finset Finset.univ _ fun j _ => hint_sum i j
  have hpt_form : ∀ ω, (∑ i, ∑ j, c i * conj (c j) * ((f ω (x i) : ℂ) * (f ω (x j) : ℂ))) =
      ((‖∑ i : Fin n, c i * (f ω (x i) : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    intro ω
    let S : ℂ := ∑ i : Fin n, c i * (f ω (x i) : ℂ)
    have hfac : ∑ i : Fin n, ∑ j : Fin n,
        c i * conj (c j) * ((f ω (x i) : ℂ) * (f ω (x j) : ℂ)) = S * conj S := by
      simp only [S, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hfac, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  refine ⟨?_, ?_⟩
  · change 0 ≤ Complex.reCLM
      (∫ ω, ∑ a, ∑ a_1, c a * conj (c a_1) * ((f ω (x a) : ℂ) * (f ω (x a_1) : ℂ)) ∂μ)
    rw [← Complex.reCLM.integral_comp_comm hint_all]
    refine integral_nonneg fun ω => ?_
    simp only [Complex.reCLM_apply, hpt_form, Complex.ofReal_re]
    positivity
  · change (0 : ℝ) = Complex.imCLM
      (∫ ω, ∑ a, ∑ a_1, c a * conj (c a_1) * ((f ω (x a) : ℂ) * (f ω (x a_1) : ℂ)) ∂μ)
    rw [← Complex.imCLM.integral_comp_comm hint_all]
    symm
    refine integral_eq_zero_of_ae (ae_of_all _ fun ω => ?_)
    simp only [Complex.imCLM_apply, hpt_form, Complex.ofReal_im, Pi.zero_apply]

/-- The unique finite Borel momentum-space measure `ν` representing `K` by Bochner's theorem:
`K(x) = ∫ p, cos(2π ⟨x, p⟩) dν(p)` with `ν(ℝᵈ) = K(0)`. -/
def momentumMeasure (μ : Measure Ω) (f : Ω → EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.bochnerMeasure (fun z : EuclideanSpace ℝ (Fin d) => (twoPointKernel μ f z : ℂ))

/-- `momentumMeasure μ f` is always a finite measure. -/
instance instIsFiniteMeasureMomentumMeasure (μ : Measure Ω)
    (f : Ω → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsFiniteMeasure (momentumMeasure μ f) := by
  unfold momentumMeasure
  infer_instance

/-- **Momentum-space representation:** For a continuous, Euclidean-invariant pointwise ensemble,
`K(z) = ∫ p, cos(2π ⟨z, p⟩) dν(p)`. -/
theorem twoPointKernel_eq_integral_cos {μ : Measure Ω}
    {f : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPointwiseEnsemble μ f)
    (hinv : IsEuclideanInvariantTwoPoint μ f)
    (hcont : Continuous (twoPointKernel μ f))
    (z : EuclideanSpace ℝ (Fin d)) :
    twoPointKernel μ f z =
      ∫ p, Real.cos (2 * Real.pi * ⟪z, p⟫) ∂(momentumMeasure μ f) := by
  have hrep := TauCeti.integral_fourierAtom_bochnerMeasure
    (Complex.continuous_ofReal.comp hcont) (isPositiveDefiniteSub_twoPointKernel hf hinv) z
  have hre := congrArg Complex.re hrep
  simp only [Function.comp_apply, Complex.ofReal_re] at hre
  rw [← hre, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
    (TauCeti.integrable_fourierAtom _ z)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Complex.reCLM_apply, TauCeti.fourierAtom_apply]
  have harg : -2 * (Real.pi : ℂ) * Complex.I * ((⟪p, z⟫ : ℝ) : ℂ) =
      ((-2 * Real.pi * ⟪z, p⟫ : ℝ) : ℂ) * Complex.I := by
    rw [real_inner_comm p z]; push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I, Complex.add_re]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, add_zero, mul_one]
  rw [show -2 * Real.pi * ⟪z, p⟫ = -(2 * Real.pi * ⟪z, p⟫) by ring, Real.cos_neg]

/-- Total momentum mass `ν(ℝᵈ) = K(0)`. -/
theorem momentumMeasure_real_univ {μ : Measure Ω}
    {f : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPointwiseEnsemble μ f)
    (hinv : IsEuclideanInvariantTwoPoint μ f)
    (hcont : Continuous (twoPointKernel μ f)) :
    (momentumMeasure μ f).real Set.univ = twoPointKernel μ f 0 := by
  have h := TauCeti.bochnerMeasure_real_univ
    (Complex.continuous_ofReal.comp hcont) (isPositiveDefiniteSub_twoPointKernel hf hinv)
  simpa [momentumMeasure, Function.comp_def] using h

/-- Uniqueness in Bochner's theorem implies `O(d)` rotation/reflection invariance of `ν`:
`ν.map U = ν` for every `U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)`. -/
theorem momentumMeasure_map_linearIsometryEquiv {μ : Measure Ω}
    {f : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPointwiseEnsemble μ f)
    (hinv : IsEuclideanInvariantTwoPoint μ f)
    (hcont : Continuous (twoPointKernel μ f))
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (momentumMeasure μ f).map U = momentumMeasure μ f := by
  refine TauCeti.eq_bochnerMeasure ((momentumMeasure μ f).map U) fun z => ?_
  rw [integral_map U.continuous.measurable.aemeasurable
    (TauCeti.continuous_fourierAtom z).aestronglyMeasurable]
  have hconj : ∀ p : EuclideanSpace ℝ (Fin d),
      TauCeti.fourierAtom z (U p) = TauCeti.fourierAtom (U.symm z) p := by
    intro p
    simp only [TauCeti.fourierAtom_apply, LinearIsometryEquiv.inner_map_eq_flip]
  simp_rw [hconj]
  have h := TauCeti.integral_fourierAtom_bochnerMeasure (Complex.continuous_ofReal.comp hcont)
    (isPositiveDefiniteSub_twoPointKernel hf hinv) (U.symm z)
  symm
  simpa [momentumMeasure, Function.comp_def, twoPointKernel_linearIsometryEquiv hinv] using h

end Step1

section Step2

/-- Embed `(t, x_⊥) ∈ ℝ × ℝᵐ` into `ℝᵐ⁺¹` with Euclidean time `t` in coordinate `0`. -/
def splitCoord {m : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cons t x.ofLp)

/-- Extract the transverse spatial coordinates `p_⊥ ∈ ℝᵐ` from `p ∈ ℝᵐ⁺¹`. -/
def spatialPart {m : ℕ} (p : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m => p i.succ)

@[simp]
theorem splitCoord_zero {m : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    splitCoord t x 0 = t := rfl

@[simp]
theorem splitCoord_succ {m : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    splitCoord t x i.succ = x i := rfl

@[simp]
theorem spatialPart_apply {m : ℕ} (p : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    spatialPart p i = p i.succ := rfl

/-- Hyperplane reflection `Θ` negates the time coordinate of `splitCoord t x`. -/
@[simp]
theorem hyperplaneReflect_splitCoord {m : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    hyperplaneReflect (m + 1) (splitCoord t x) = splitCoord (-t) x := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [splitCoord]
  · intro j; simp [splitCoord]

/-- Difference of two split coordinates. -/
theorem splitCoord_sub {m : ℕ} (t₁ t₂ : ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    splitCoord t₁ x - splitCoord t₂ y = splitCoord (t₁ - t₂) (x - y) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [splitCoord]
  · intro j; simp [splitCoord]

/-- Inner product decomposition `⟪splitCoord t x, p⟫ = t * p 0 + ⟪x, spatialPart p⟫`. -/
theorem inner_splitCoord {m : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪splitCoord t x, p⟫ = t * p 0 + ⟪x, spatialPart p⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
    splitCoord_zero, splitCoord_succ, spatialPart_apply]
  ring

/-- The spatially smeared two-point function `k_w(t)` using the Gaussian test function
`φ(x) = exp(-‖x‖²)` on `ℝᵐ`. -/
def gaussianSmearedTwoPointFn {m : ℕ} (K : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (t : ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin m), ∫ y : EuclideanSpace ℝ (Fin m),
    Real.exp (-‖x‖ ^ 2) * Real.exp (-‖y‖ ^ 2) * K (splitCoord t (x - y))

/-- Momentum-space Gaussian smearing weight `w(p_⊥) = |φ̂(p_⊥)|² = πᵐ exp(-2π² ‖p_⊥‖²)`. -/
def gaussianMomentumWeight (m : ℕ) (q : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.pi ^ (m : ℝ) * Real.exp (-2 * Real.pi ^ 2 * ‖q‖ ^ 2)

/-- `gaussianMomentumWeight m q` is strictly positive everywhere. -/
theorem gaussianMomentumWeight_pos (m : ℕ) (q : EuclideanSpace ℝ (Fin m)) :
    0 < gaussianMomentumWeight m q := by
  unfold gaussianMomentumWeight
  positivity

/-- Uniform upper bound `gaussianMomentumWeight m q ≤ πᵐ`. -/
theorem gaussianMomentumWeight_le (m : ℕ) (q : EuclideanSpace ℝ (Fin m)) :
    gaussianMomentumWeight m q ≤ Real.pi ^ (m : ℝ) := by
  unfold gaussianMomentumWeight
  have hexp : Real.exp (-2 * Real.pi ^ 2 * ‖q‖ ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h1 : 0 ≤ Real.pi ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖q‖ ^ 2 := sq_nonneg _
    nlinarith
  exact mul_le_of_le_one_right (by positivity) hexp

/-- Helper: `x ↦ Real.exp (-‖x‖ ^ 2)` is integrable on `EuclideanSpace ℝ (Fin m)`. -/
theorem integrable_gaussian_euclidean (m : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) => Real.exp (-‖x‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin m)) (b := 1) zero_lt_one 0 0).re
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [RCLike.re_to_complex, one_mul, zero_mul, add_zero, neg_mul]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]

/-- **Momentum-space representation of the Gaussian spatially smeared two-point function
(`\label{eq:kwdef}`):** `k_w(t) = ∫ p, cos(2π p₀ t) w(p_⊥) dν(p)`. -/
theorem gaussianSmearedTwoPointFn_eq_integral_cos {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {μ : Measure Ω} {f : Ω → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : IsPointwiseEnsemble μ f)
    (hinv : IsEuclideanInvariantTwoPoint μ f)
    (hcont : Continuous (twoPointKernel μ f)) (t : ℝ) :
    gaussianSmearedTwoPointFn (twoPointKernel μ f) t =
      ∫ p, Real.cos (2 * Real.pi * p 0 * t) * gaussianMomentumWeight m (spatialPart p)
        ∂(momentumMeasure μ f) := by
  let ν := momentumMeasure μ f
  have hK_bdd : ∀ z, |twoPointKernel μ f z| ≤ twoPointKernel μ f 0 :=
    twoPointKernel_abs_le hf hinv
  have h0_nonneg : 0 ≤ twoPointKernel μ f 0 := twoPointFn_self_nonneg μ f 0
  let C0 := twoPointKernel μ f 0
  have hint_g : Integrable (fun x : EuclideanSpace ℝ (Fin m) => Real.exp (-‖x‖ ^ 2)) :=
    integrable_gaussian_euclidean m
  -- Express `K(splitCoord t (x - y))` via `fourierAtom` and apply Fubini's theorem.
  have hrep_c : ∀ x y : EuclideanSpace ℝ (Fin m),
      (twoPointKernel μ f (splitCoord t (x - y)) : ℂ) =
        ∫ p, Complex.exp (-2 * Real.pi * Complex.I * (t * p 0)) *
          Complex.exp (-2 * Real.pi * Complex.I * ⟪x, spatialPart p⟫) *
          Complex.exp (2 * Real.pi * Complex.I * ⟪y, spatialPart p⟫) ∂ν := by
    intro x y
    have h := TauCeti.integral_fourierAtom_bochnerMeasure (Complex.continuous_ofReal.comp hcont)
      (isPositiveDefiniteSub_twoPointKernel hf hinv) (splitCoord t (x - y))
    dsimp only [Function.comp_apply] at h
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [TauCeti.fourierAtom_apply]
    rw [real_inner_comm (splitCoord t (x - y)) p, inner_splitCoord t (x - y) p,
      inner_sub_left, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  -- Compute the inner `y`-integral for fixed `(x, p)` and then the `x`-integral for fixed `p`.
  have hy_gauss : ∀ q : EuclideanSpace ℝ (Fin m),
      ∫ y : EuclideanSpace ℝ (Fin m),
        ((Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ⟪y, q⟫) =
        (Real.pi : ℂ) ^ ((m : ℂ) / 2) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖q‖ : ℂ) ^ 2) := by
    intro q
    have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ (Fin m)) (b := 1) zero_lt_one (2 * Real.pi * Complex.I) q
    simp only [finrank_euclideanSpace_fin] at h
    convert h using 1
    · congr 1 with y
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      rw [real_inner_comm y q]
      push_cast; ring
    · rw [div_one]
      congr 1
      have hpow : (2 * (Real.pi : ℂ) * Complex.I) ^ 2 * (‖q‖ : ℂ) ^ 2 / (4 * 1) =
          -(Real.pi : ℂ) ^ 2 * (‖q‖ : ℂ) ^ 2 := by
        have hi : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination 4 * (Real.pi : ℂ) ^ 2 * (‖q‖ : ℂ) ^ 2 * hi / 4
      rw [hpow]
  have hx_gauss : ∀ q : EuclideanSpace ℝ (Fin m),
      ∫ x : EuclideanSpace ℝ (Fin m),
        ((Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ⟪x, q⟫) =
        (Real.pi : ℂ) ^ ((m : ℂ) / 2) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖q‖ : ℂ) ^ 2) := by
    intro q
    have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ (Fin m)) (b := 1) zero_lt_one (-2 * Real.pi * Complex.I) q
    simp only [finrank_euclideanSpace_fin] at h
    convert h using 1
    · congr 1 with x
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      rw [real_inner_comm x q]
      push_cast; ring
    · rw [div_one]
      congr 1
      have hpow : (-2 * (Real.pi : ℂ) * Complex.I) ^ 2 * (‖q‖ : ℂ) ^ 2 / (4 * 1) =
          -(Real.pi : ℂ) ^ 2 * (‖q‖ : ℂ) ^ 2 := by
        have hi : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination 4 * (Real.pi : ℂ) ^ 2 * (‖q‖ : ℂ) ^ 2 * hi / 4
      rw [hpow]
  -- Swap integrals via Fubini on `(V_⊥ × V_⊥) × V`.
  have hprod_int : Integrable (fun xy : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      Real.exp (-‖xy.1‖ ^ 2) * Real.exp (-‖xy.2‖ ^ 2)) :=
    hint_g.mul_prod hint_g
  have hspatial_cont : Continuous (spatialPart (m := m)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => PiLp.continuous_apply 2 _ i.succ)
  have h0_cont : Continuous (fun p : EuclideanSpace ℝ (Fin (m + 1)) => p 0) :=
    PiLp.continuous_apply 2 _ 0
  have htriple_cont : Continuous (fun xyp : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
      EuclideanSpace ℝ (Fin (m + 1)) =>
        ((Real.exp (-‖xyp.1.1‖ ^ 2) * Real.exp (-‖xyp.1.2‖ ^ 2) : ℝ) : ℂ) *
          (Complex.exp (-2 * Real.pi * Complex.I * (t * xyp.2 0)) *
           Complex.exp (-2 * Real.pi * Complex.I * ⟪xyp.1.1, spatialPart xyp.2⟫) *
           Complex.exp (2 * Real.pi * Complex.I * ⟪xyp.1.2, spatialPart xyp.2⟫))) := by
    fun_prop
  have htriple_int : Integrable (fun xyp : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
      EuclideanSpace ℝ (Fin (m + 1)) =>
        ((Real.exp (-‖xyp.1.1‖ ^ 2) * Real.exp (-‖xyp.1.2‖ ^ 2) : ℝ) : ℂ) *
          (Complex.exp (-2 * Real.pi * Complex.I * (t * xyp.2 0)) *
           Complex.exp (-2 * Real.pi * Complex.I * ⟪xyp.1.1, spatialPart xyp.2⟫) *
           Complex.exp (2 * Real.pi * Complex.I * ⟪xyp.1.2, spatialPart xyp.2⟫)))
      ((volume.prod volume).prod ν) := by
    refine (hprod_int.mul_prod (integrable_const (1 : ℝ))).norm.mono'
      htriple_cont.aestronglyMeasurable (ae_of_all _ fun xyp => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_mul, norm_mul]
    have hn1 : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((t : ℂ) * (xyp.2 0 : ℂ)))‖ = 1 := by
      have : -2 * (Real.pi : ℂ) * Complex.I * ((t : ℂ) * (xyp.2 0 : ℂ)) =
          ((-2 * Real.pi * (t * xyp.2 0) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hn2 : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((⟪xyp.1.1, spatialPart xyp.2⟫ : ℝ) : ℂ))‖ = 1 := by
      have : -2 * (Real.pi : ℂ) * Complex.I * ((⟪xyp.1.1, spatialPart xyp.2⟫ : ℝ) : ℂ) =
          ((-2 * Real.pi * ⟪xyp.1.1, spatialPart xyp.2⟫ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hn3 : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((⟪xyp.1.2, spatialPart xyp.2⟫ : ℝ) : ℂ))‖ = 1 := by
      have : 2 * (Real.pi : ℂ) * Complex.I * ((⟪xyp.1.2, spatialPart xyp.2⟫ : ℝ) : ℂ) =
          ((2 * Real.pi * ⟪xyp.1.2, spatialPart xyp.2⟫ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hn1, hn2, hn3]
    simp
  have hcomplex : ((gaussianSmearedTwoPointFn (twoPointKernel μ f) t : ℝ) : ℂ) =
      ∫ p, Complex.exp (-2 * Real.pi * Complex.I * (t * p 0)) *
        ((gaussianMomentumWeight m (spatialPart p) : ℝ) : ℂ) ∂ν := by
    have hsplit_cont : Continuous fun xy : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        splitCoord t (xy.1 - xy.2) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      refine Fin.cases continuous_const (fun j => ?_) i
      exact (PiLp.continuous_apply 2 _ j).comp (continuous_fst.sub continuous_snd)
    have hker_cont : Continuous fun xy : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        Real.exp (-‖xy.1‖ ^ 2) * Real.exp (-‖xy.2‖ ^ 2) *
          twoPointKernel μ f (splitCoord t (xy.1 - xy.2)) :=
      (((Real.continuous_exp.comp (continuous_norm.pow 2).neg).comp continuous_fst).mul
        ((Real.continuous_exp.comp (continuous_norm.pow 2).neg).comp continuous_snd)).mul
        (hcont.comp hsplit_cont)
    have hker_int : Integrable (fun xy : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        Real.exp (-‖xy.1‖ ^ 2) * Real.exp (-‖xy.2‖ ^ 2) *
          twoPointKernel μ f (splitCoord t (xy.1 - xy.2))) (volume.prod volume) := by
      refine (hprod_int.mul_const C0).mono'
        hker_cont.aestronglyMeasurable (ae_of_all _ fun xy => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hK_bdd _) (by positivity)
    have hlhs_r : gaussianSmearedTwoPointFn (twoPointKernel μ f) t =
        ∫ xy : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m),
          Real.exp (-‖xy.1‖ ^ 2) * Real.exp (-‖xy.2‖ ^ 2) *
            twoPointKernel μ f (splitCoord t (xy.1 - xy.2)) ∂(volume.prod volume) := by
      rw [gaussianSmearedTwoPointFn, integral_prod _ hker_int]
    have hlhs : ((gaussianSmearedTwoPointFn (twoPointKernel μ f) t : ℝ) : ℂ) =
        ∫ xy : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m),
          ((Real.exp (-‖xy.1‖ ^ 2) * Real.exp (-‖xy.2‖ ^ 2) : ℝ) : ℂ) *
            (twoPointKernel μ f (splitCoord t (xy.1 - xy.2)) : ℂ) ∂(volume.prod volume) := by
      rw [hlhs_r, ← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hker_int]
      refine integral_congr_ae (ae_of_all _ fun xy => ?_)
      simp only [Complex.ofRealCLM_apply]
      push_cast; ring
    rw [hlhs]
    simp_rw [hrep_c, ← integral_const_mul]
    rw [integral_integral_swap htriple_int]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have hprod_p : Integrable (fun xy : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        ((Real.exp (-‖xy.1‖ ^ 2) : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ⟪xy.1, spatialPart p⟫) *
        (((Real.exp (-‖xy.2‖ ^ 2) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ⟪xy.2, spatialPart p⟫)))
        (volume.prod volume) := by
      refine hprod_int.norm.mono' (by fun_prop) (ae_of_all _ fun xy => ?_)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hn2 : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ((⟪xy.1, spatialPart p⟫ : ℝ) : ℂ))‖ = 1 := by
        have : -2 * (Real.pi : ℂ) * Complex.I * ((⟪xy.1, spatialPart p⟫ : ℝ) : ℂ) =
            ((-2 * Real.pi * ⟪xy.1, spatialPart p⟫ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      have hn3 : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ((⟪xy.2, spatialPart p⟫ : ℝ) : ℂ))‖ = 1 := by
        have : 2 * (Real.pi : ℂ) * Complex.I * ((⟪xy.2, spatialPart p⟫ : ℝ) : ℂ) =
            ((2 * Real.pi * ⟪xy.2, spatialPart p⟫ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hn2, hn3]; simp
    have hrearr : ∀ xy : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m),
        ((Real.exp (-‖xy.1‖ ^ 2) * Real.exp (-‖xy.2‖ ^ 2) : ℝ) : ℂ) *
          (Complex.exp (-2 * Real.pi * Complex.I * (t * p 0)) *
           Complex.exp (-2 * Real.pi * Complex.I * ⟪xy.1, spatialPart p⟫) *
           Complex.exp (2 * Real.pi * Complex.I * ⟪xy.2, spatialPart p⟫)) =
        Complex.exp (-2 * Real.pi * Complex.I * (t * p 0)) *
          (((Real.exp (-‖xy.1‖ ^ 2) : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ⟪xy.1, spatialPart p⟫) *
          (((Real.exp (-‖xy.2‖ ^ 2) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ⟪xy.2, spatialPart p⟫))) := by
      intro xy; push_cast; ring
    simp_rw [hrearr]
    rw [integral_const_mul, integral_prod _ hprod_p]
    simp_rw [integral_const_mul, hy_gauss, integral_mul_const, hx_gauss]
    congr 1
    rw [gaussianMomentumWeight, Complex.ofReal_mul, Complex.ofReal_cpow Real.pi_nonneg,
      Complex.ofReal_exp]
    have hcpow : (Real.pi : ℂ) ^ ((m : ℂ) / 2) * (Real.pi : ℂ) ^ ((m : ℂ) / 2) =
        (Real.pi : ℂ) ^ (m : ℂ) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
      congr 1; ring
    calc (Real.pi : ℂ) ^ ((m : ℂ) / 2) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖spatialPart p‖ : ℂ) ^ 2) *
          ((Real.pi : ℂ) ^ ((m : ℂ) / 2) *
            Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖spatialPart p‖ : ℂ) ^ 2))
        = ((Real.pi : ℂ) ^ ((m : ℂ) / 2) * (Real.pi : ℂ) ^ ((m : ℂ) / 2)) *
            (Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖spatialPart p‖ : ℂ) ^ 2) *
             Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖spatialPart p‖ : ℂ) ^ 2)) := by ring
      _ = (Real.pi : ℂ) ^ (m : ℂ) *
            Complex.exp (((-2 * Real.pi ^ 2 * ‖spatialPart p‖ ^ 2 : ℝ) : ℂ)) := by
          rw [hcpow, ← Complex.exp_add]
          congr 2; push_cast; ring
  have hre := congrArg Complex.re hcomplex
  simp only [Complex.ofReal_re] at hre
  rw [hre]
  have hint_rhs : Integrable (fun p : EuclideanSpace ℝ (Fin (m + 1)) =>
      Complex.exp (-2 * Real.pi * Complex.I * (t * p 0)) *
        ((gaussianMomentumWeight m (spatialPart p) : ℝ) : ℂ)) ν := by
    have hcont_rhs : Continuous (fun p : EuclideanSpace ℝ (Fin (m + 1)) =>
        Complex.exp (-2 * Real.pi * Complex.I * (t * p 0)) *
          ((gaussianMomentumWeight m (spatialPart p) : ℝ) : ℂ)) := by
      unfold gaussianMomentumWeight spatialPart; fun_prop
    refine (integrable_const (Real.pi ^ (m : ℝ))).mono' hcont_rhs.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (gaussianMomentumWeight_pos m (spatialPart p)).le]
    have hn : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((t : ℂ) * (p 0 : ℂ)))‖ = 1 := by
      have : -2 * (Real.pi : ℂ) * Complex.I * ((t : ℂ) * (p 0 : ℂ)) =
          ((-2 * Real.pi * (t * p 0) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hn, one_mul]
    exact gaussianMomentumWeight_le m (spatialPart p)
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_rhs]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Complex.reCLM_apply]
  have hexp : -2 * (Real.pi : ℂ) * Complex.I * ((t : ℂ) * (p 0 : ℂ)) =
      ((-2 * Real.pi * p 0 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I, add_mul, Complex.add_re]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, zero_mul, add_zero, mul_one]
  have hneg : -2 * Real.pi * p 0 * t = -(2 * Real.pi * p 0 * t) := by ring
  rw [hneg, Real.cos_neg]

/-- Continuity of `t ↦ gaussianSmearedTwoPointFn (twoPointKernel μ f) t`. -/
theorem continuous_gaussianSmearedTwoPointFn {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {μ : Measure Ω} {f : Ω → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : IsPointwiseEnsemble μ f)
    (hinv : IsEuclideanInvariantTwoPoint μ f)
    (hcont : Continuous (twoPointKernel μ f)) :
    Continuous (gaussianSmearedTwoPointFn (twoPointKernel μ f)) := by
  have heq := funext (gaussianSmearedTwoPointFn_eq_integral_cos hf hinv hcont)
  rw [heq]
  refine continuous_of_dominated (bound := fun _ => Real.pi ^ (m : ℝ))
    (fun t => by
      have hc : Continuous (fun p : EuclideanSpace ℝ (Fin (m + 1)) =>
          Real.cos (2 * Real.pi * p 0 * t) * gaussianMomentumWeight m (spatialPart p)) := by
        unfold gaussianMomentumWeight spatialPart; fun_prop
      exact hc.aestronglyMeasurable)
    (fun t => ae_of_all _ fun p => ?_) (integrable_const _)
    (ae_of_all _ fun p => by fun_prop)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianMomentumWeight_pos m (spatialPart p)).le]
  calc |Real.cos (2 * Real.pi * p 0 * t)| * gaussianMomentumWeight m (spatialPart p)
      ≤ 1 * Real.pi ^ (m : ℝ) :=
        mul_le_mul (Real.abs_cos_le_one _) (gaussianMomentumWeight_le m _)
          (gaussianMomentumWeight_pos m _).le zero_le_one
    _ = Real.pi ^ (m : ℝ) := one_mul _

/-- Discrete Riemann-sum midpoint inequality on `(0, ∞)` from two-point reflection positivity. -/
private theorem gaussianSmearedTwoPointFn_discrete_ineq {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {μ : Measure Ω} {f : Ω → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hinv : IsEuclideanInvariantTwoPoint μ f)
    (hrp : IsTwoPointReflectionPositive μ f)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (k : ℕ) (pts : Fin k → EuclideanSpace ℝ (Fin m)) (wts : Fin k → ℝ) :
    0 ≤ ∑ a : Fin k, ∑ b : Fin k, wts a * wts b *
      (twoPointKernel μ f (splitCoord t₁ (pts a - pts b)) -
        2 * twoPointKernel μ f (splitCoord ((t₁ + t₂) / 2) (pts a - pts b)) +
        twoPointKernel μ f (splitCoord t₂ (pts a - pts b))) := by
  let K := twoPointKernel μ f
  let R_sp : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    { toLinearEquiv :=
        { toFun := fun z => WithLp.toLp 2 (Fin.cases (z 0) (fun j => -z j.succ))
          invFun := fun z => WithLp.toLp 2 (Fin.cases (z 0) (fun j => -z j.succ))
          left_inv := fun z => by ext i; refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun z => by ext i; refine Fin.cases ?_ ?_ i <;> simp
          map_add' := fun a b => by ext i; refine Fin.cases ?_ ?_ i <;> simp [add_comm]
          map_smul' := fun r a => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
      norm_map' := fun z => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp }
  let n := k + k
  let x : Fin n → EuclideanSpace ℝ (Fin (m + 1)) :=
    Fin.append (fun a => splitCoord (t₁ / 2) (pts a)) (fun a => splitCoord (t₂ / 2) (pts a))
  let c : Fin n → ℂ :=
    Fin.append (fun a => (wts a : ℂ)) (fun a => (-(wts a) : ℂ))
  have happ_right : ∀ (u v : Fin k → EuclideanSpace ℝ (Fin (m + 1))) (a : Fin k),
      Fin.append u v (a.addNat k) = v a := fun u v a => by
    simp [Fin.append, Fin.addCases]
  have happ_right_c : ∀ (u v : Fin k → ℂ) (a : Fin k),
      Fin.append u v (a.addNat k) = v a := fun u v a => by
    simp [Fin.append, Fin.addCases]
  have hx_pos : ∀ i : Fin n, 0 < x i 0 := by
    intro i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · simp [x, ht₁]
    · simp [x, happ_right, ht₂]
  have hrp_app := hrp n c x hx_pos
  have hK_pair : ∀ (s₁ s₂ : ℝ) (u v : EuclideanSpace ℝ (Fin m)),
      K (hyperplaneReflect (m + 1) (splitCoord s₁ u) - splitCoord s₂ v) =
        K (splitCoord (s₁ + s₂) (u - v)) := by
    intro s₁ s₂ u v
    dsimp only [K]
    rw [hyperplaneReflect_splitCoord, splitCoord_sub]
    have hneg_eq : -splitCoord (-s₁ - s₂) (u - v) =
        R_sp (splitCoord (s₁ + s₂) (u - v)) := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [R_sp, splitCoord]; ring
      · intro j; simp [R_sp, splitCoord]
    rw [← twoPointKernel_neg hinv, hneg_eq, twoPointKernel_linearIsometryEquiv hinv R_sp]
  have hre_term : ∀ i j : Fin n,
      (conj (c i) * c j * (twoPointFn μ f (hyperplaneReflect (m + 1) (x i)) (x j) : ℂ)).re =
        (c i).re * (c j).re *
          K (hyperplaneReflect (m + 1) (x i) - x j) := by
    intro i j
    dsimp only [K]
    rw [twoPointFn_eq_twoPointKernel_sub hinv]
    have hcim : ∀ z : Fin n, (c z).im = 0 := fun z =>
      Fin.addCases (fun a => by simp [c]) (fun a => by simp [c, happ_right_c]) z
    simp [Complex.mul_re, hcim i, hcim j]
  have hre2 : ∀ a : Fin n,
      (∑ b : Fin n, conj (c a) * c b *
        (twoPointFn μ f (hyperplaneReflect (m + 1) (x a)) (x b) : ℂ)).re =
        ∑ b : Fin n, (conj (c a) * c b *
          (twoPointFn μ f (hyperplaneReflect (m + 1) (x a)) (x b) : ℂ)).re :=
    fun a => Complex.re_sum _ _
  rw [Complex.re_sum] at hrp_app
  simp_rw [hre2, hre_term] at hrp_app
  rw [Fin.sum_univ_add] at hrp_app
  conv_rhs at hrp_app => arg 1; arg 2; ext a; rw [Fin.sum_univ_add]
  conv_rhs at hrp_app => arg 2; arg 2; ext a; rw [Fin.sum_univ_add]
  have h11 : ∑ a : Fin k, ∑ b : Fin k, (c (Fin.castAdd k a)).re * (c (Fin.castAdd k b)).re *
      K (hyperplaneReflect (m + 1) (x (Fin.castAdd k a)) - x (Fin.castAdd k b)) =
      ∑ a, ∑ b, wts a * wts b * K (splitCoord t₁ (pts a - pts b)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [c, x, Fin.append_left, Complex.ofReal_re, hK_pair]
    have : t₁ / 2 + t₁ / 2 = t₁ := by ring
    rw [this]
  have h12 : ∑ a : Fin k, ∑ b : Fin k, (c (Fin.castAdd k a)).re * (c (Fin.natAdd k b)).re *
      K (hyperplaneReflect (m + 1) (x (Fin.castAdd k a)) - x (Fin.natAdd k b)) =
      -∑ a, ∑ b, wts a * wts b * K (splitCoord ((t₁ + t₂) / 2) (pts a - pts b)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [c, x, Fin.append_left, Fin.append_right, Complex.neg_re, Complex.ofReal_re, hK_pair]
    have : t₁ / 2 + t₂ / 2 = (t₁ + t₂) / 2 := by ring
    rw [this]; ring
  have h21 : ∑ a : Fin k, ∑ b : Fin k, (c (Fin.natAdd k a)).re * (c (Fin.castAdd k b)).re *
      K (hyperplaneReflect (m + 1) (x (Fin.natAdd k a)) - x (Fin.castAdd k b)) =
      -∑ a, ∑ b, wts a * wts b * K (splitCoord ((t₁ + t₂) / 2) (pts a - pts b)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [c, x, Fin.append_left, Fin.append_right, Complex.neg_re, Complex.ofReal_re, hK_pair]
    have : t₂ / 2 + t₁ / 2 = (t₁ + t₂) / 2 := by ring
    rw [this]; ring
  have h22 : ∑ a : Fin k, ∑ b : Fin k, (c (Fin.natAdd k a)).re * (c (Fin.natAdd k b)).re *
      K (hyperplaneReflect (m + 1) (x (Fin.natAdd k a)) - x (Fin.natAdd k b)) =
      ∑ a, ∑ b, wts a * wts b * K (splitCoord t₂ (pts a - pts b)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [c, x, Fin.append_right, Complex.neg_re, Complex.ofReal_re, hK_pair]
    have : t₂ / 2 + t₂ / 2 = t₂ := by ring
    rw [this]; ring
  simp only [Finset.sum_add_distrib] at hrp_app
  rw [h11, h12, h21, h22] at hrp_app
  calc 0 ≤ (∑ a, ∑ b, wts a * wts b * K (splitCoord t₁ (pts a - pts b))) +
          -∑ a, ∑ b, wts a * wts b * K (splitCoord ((t₁ + t₂) / 2) (pts a - pts b)) +
          (-∑ a, ∑ b, wts a * wts b * K (splitCoord ((t₁ + t₂) / 2) (pts a - pts b)) +
           ∑ a, ∑ b, wts a * wts b * K (splitCoord t₂ (pts a - pts b))) := hrp_app
    _ = _ := by
        simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Finite-point Riemann-sum discretization of `gaussianSmearedTwoPointFn` satisfies midpoint
inequality on `(0, ∞)` by two-point reflection positivity `(R4)`. -/
theorem gaussianSmearedTwoPointFn_midpoint_ineq {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {μ : Measure Ω} {f : Ω → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : IsPointwiseEnsemble μ f)
    (hinv : IsEuclideanInvariantTwoPoint μ f)
    (hcont : Continuous (twoPointKernel μ f))
    (hrp : IsTwoPointReflectionPositive μ f)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    2 * gaussianSmearedTwoPointFn (twoPointKernel μ f) ((t₁ + t₂) / 2) ≤
      gaussianSmearedTwoPointFn (twoPointKernel μ f) t₁ +
      gaussianSmearedTwoPointFn (twoPointKernel μ f) t₂ := by
  let K := twoPointKernel μ f
  let φ : EuclideanSpace ℝ (Fin m) → ℝ := fun x => Real.exp (-‖x‖ ^ 2)
  have hdisc := gaussianSmearedTwoPointFn_discrete_ineq hinv hrp ht₁ ht₂
  let E := EuclideanSpace ℝ (Fin m)
  have hsplit_cont : ∀ s : ℝ, Continuous fun xy : E × E => splitCoord s (xy.1 - xy.2) := by
    intro s
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    refine Fin.cases ?_ ?_ i
    · exact continuous_const
    · intro j
      exact (PiLp.continuous_apply 2 _ j).comp (continuous_fst.sub continuous_snd)
  let G : E × E → ℝ := fun xy =>
    φ xy.1 * φ xy.2 * (K (splitCoord t₁ (xy.1 - xy.2)) -
      2 * K (splitCoord ((t₁ + t₂) / 2) (xy.1 - xy.2)) +
      K (splitCoord t₂ (xy.1 - xy.2)))
  have hG_cont : Continuous G := by
    unfold G φ
    exact ((Real.continuous_exp.comp (continuous_norm.pow 2).neg).comp continuous_fst).mul
      ((Real.continuous_exp.comp (continuous_norm.pow 2).neg).comp continuous_snd) |>.mul
      (((hcont.comp (hsplit_cont t₁)).sub
        (continuous_const.mul (hcont.comp (hsplit_cont ((t₁ + t₂) / 2))))).add
        (hcont.comp (hsplit_cont t₂)))
  have hG_int : Integrable G (volume.prod volume) := by
    have hC := twoPointKernel_abs_le hf hinv
    have h0 : 0 ≤ K 0 := twoPointFn_self_nonneg μ f 0
    have hint_g := integrable_gaussian_euclidean m
    refine ((hint_g.mul_prod hint_g).mul_const (4 * K 0)).mono' hG_cont.aestronglyMeasurable
      (ae_of_all _ fun xy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := hC (splitCoord t₁ (xy.1 - xy.2))
    have h2 := hC (splitCoord ((t₁ + t₂) / 2) (xy.1 - xy.2))
    have h3 := hC (splitCoord t₂ (xy.1 - xy.2))
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith
  have hG_nonneg : 0 ≤ ∫ xy, G xy ∂(volume.prod volume) := by
    by_contra hlt
    push Not at hlt
    set ε := -(∫ xy, G xy ∂(volume.prod volume)) / 2
    have hε : 0 < ε := by simp [ε, hlt]
    have htendsto_ball : Tendsto (fun R : ℕ => ∫ xy in Metric.closedBall (0 : E) R ×ˢ
        Metric.closedBall (0 : E) R, G xy ∂(volume.prod volume)) atTop
        (𝓝 (∫ xy, G xy ∂(volume.prod volume))) := by
      have hunion : (⋃ R : ℕ, Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R) =
          Set.univ := by
        ext ⟨x, y⟩
        simp only [Set.mem_iUnion, Set.mem_prod, Metric.mem_closedBall, dist_zero_right,
          Set.mem_univ, iff_true]
        obtain ⟨R, hR⟩ := exists_nat_ge (max ‖x‖ ‖y‖)
        exact ⟨R, le_trans (le_max_left _ _) hR, le_trans (le_max_right _ _) hR⟩
      have hmono : Monotone (fun R : ℕ => Metric.closedBall (0 : E) R ×ˢ
          Metric.closedBall (0 : E) R) := by
        intro a b hab
        exact Set.prod_mono (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hab))
          (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hab))
      have hlim := tendsto_setIntegral_of_monotone
        (fun R => (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall).measurableSet)
        hmono (by rw [hunion]; exact hG_int.integrableOn)
      rwa [hunion, setIntegral_univ] at hlim
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp htendsto_ball ε hε
    have hball_neg : ∫ xy in Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R,
        G xy ∂(volume.prod volume) < -ε := by
      have hRR := hR R le_rfl
      rw [Real.dist_eq, abs_lt] at hRR
      linarith [show ∫ xy, G xy ∂(volume.prod volume) = -2 * ε by dsimp only [ε]; ring]
    let L : ℝ := (R : ℝ) + 1
    have hL : 0 < L := by positivity
    let B : Set E := Metric.closedBall 0 (Real.sqrt m * (2 * L) + 1)
    have hB_compact : IsCompact B := isCompact_closedBall _ _
    have huc := (hB_compact.prod hB_compact).uniformContinuousOn_of_continuous hG_cont.continuousOn
    let volB : ℝ := ((volume : Measure E).real (Metric.closedBall 0 R)) ^ 2 + 1
    have hvolB : 0 < volB := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / volB) (div_pos hε hvolB)
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * L * Real.sqrt m / δ)
    let M := M₀ + 1
    have hM_pos : (0 : ℝ) < M := by positivity
    let h : ℝ := 2 * L / M
    have hh_pos : 0 < h := div_pos (by positivity) hM_pos
    let cell : (Fin m → Fin M) → Set E := fun idx =>
      {x : E | ∀ i : Fin m, -L + (idx i : ℝ) * h ≤ x i ∧ x i < -L + ((idx i : ℝ) + 1) * h}
    let center : (Fin m → Fin M) → E := fun idx =>
      WithLp.toLp 2 fun i : Fin m => -L + ((idx i : ℝ) + 1 / 2) * h
    have hcell_meas : ∀ idx, MeasurableSet (cell idx) := by
      intro idx
      have : cell idx = ⋂ i : Fin m, {x : E | -L + (idx i : ℝ) * h ≤ x i ∧
          x i < -L + ((idx i : ℝ) + 1) * h} := by ext x; simp [cell]
      rw [this]
      exact MeasurableSet.iInter fun i =>
        (measurableSet_le measurable_const ((PiLp.continuous_apply 2 _ i).measurable)).inter
          (measurableSet_lt ((PiLp.continuous_apply 2 _ i).measurable) measurable_const)
    have hcell_sub_B : ∀ idx, cell idx ⊆ B := by
      intro idx x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hcoord : ∀ i : Fin m, |x i| ≤ 2 * L := by
        intro i
        obtain ⟨hlo, hhi⟩ := hx i
        have hi0 : (0 : ℝ) ≤ (idx i : ℝ) := Nat.cast_nonneg _
        have hiM : ((idx i : ℝ) + 1) * h ≤ 2 * L := by
          rw [mul_div_assoc', div_le_iff₀ hM_pos]
          have : (idx i : ℕ) + 1 ≤ M := (idx i).isLt
          have : ((idx i : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast this
          nlinarith
        rw [abs_le]
        constructor <;> linarith [mul_nonneg hi0 hh_pos.le]
      have hnorm_sq : ‖x‖ ^ 2 ≤ (m : ℝ) * (2 * L) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin m, ‖x i‖ ^ 2
            = ∑ i : Fin m, |x i| ^ 2 := Finset.sum_congr rfl fun i _ => by
              simp [Real.norm_eq_abs, sq_abs]
          _ ≤ ∑ _i : Fin m, (2 * L) ^ 2 := Finset.sum_le_sum fun i _ =>
              sq_le_sq' (by linarith [abs_nonneg (x i), hcoord i]) (hcoord i)
          _ = (m : ℝ) * (2 * L) ^ 2 := by simp
      calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
        _ ≤ Real.sqrt ((m : ℝ) * (2 * L) ^ 2) := Real.sqrt_le_sqrt hnorm_sq
        _ = Real.sqrt m * (2 * L) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (by positivity)]
        _ ≤ Real.sqrt m * (2 * L) + 1 := by linarith
    have hcenter_mem : ∀ idx, center idx ∈ cell idx := by
      intro idx i
      simp only [center]
      constructor <;> linarith
    have hcell_diam : ∀ idx, ∀ x ∈ cell idx, dist x (center idx) < δ := by
      intro idx x hx
      rw [dist_eq_norm]
      have hcoord : ∀ i : Fin m, |x i - center idx i| ≤ h / 2 := by
        intro i
        obtain ⟨hlo, hhi⟩ := hx i
        simp only [center]
        rw [abs_le]
        constructor <;> linarith
      have hnorm_sq : ‖x - center idx‖ ^ 2 ≤ (m : ℝ) * (h / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin m, ‖(x - center idx) i‖ ^ 2
            = ∑ i : Fin m, |x i - center idx i| ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hsub : (x - center idx) i = x i - center idx i := rfl
              simp [Real.norm_eq_abs, sq_abs, hsub]
          _ ≤ ∑ _i : Fin m, (h / 2) ^ 2 := Finset.sum_le_sum fun i _ =>
              sq_le_sq' (by linarith [abs_nonneg (x i - center idx i), hcoord i]) (hcoord i)
          _ = (m : ℝ) * (h / 2) ^ 2 := by simp
      have hnorm_le : ‖x - center idx‖ ≤ Real.sqrt m * (h / 2) := by
        calc ‖x - center idx‖ = Real.sqrt (‖x - center idx‖ ^ 2) :=
              (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt ((m : ℝ) * (h / 2) ^ 2) := Real.sqrt_le_sqrt hnorm_sq
          _ = Real.sqrt m * (h / 2) := by
              rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (by positivity)]
      have hprod_lt : Real.sqrt m * (h / 2) < δ := by
        have h1 : Real.sqrt m * (h / 2) ≤ (2 * L * Real.sqrt m) / M := by
          dsimp only [h]
          have hnonneg : 0 ≤ Real.sqrt m * L / M := by positivity
          have ha : Real.sqrt m * (2 * L / M / 2) = Real.sqrt m * L / M := by ring
          have hb : 2 * L * Real.sqrt m / M = 2 * (Real.sqrt m * L / M) := by ring
          linarith
        have h2 : (2 * L * Real.sqrt m) / M < δ := by
          rw [div_lt_iff₀ hM_pos]
          have := (div_lt_iff₀ hδ_pos).mp hM₀
          have hM_gt : (M₀ : ℝ) < (M : ℝ) := by exact_mod_cast Nat.lt_succ_self M₀
          nlinarith
        linarith
      linarith
    let box : Set E := ⋃ idx : Fin m → Fin M, cell idx
    have hdisj : Pairwise fun idx₁ idx₂ => Disjoint (cell idx₁) (cell idx₂) := by
      intro idx₁ idx₂ hne
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      obtain ⟨hlo₁, hhi₁⟩ := hx₁ i
      obtain ⟨hlo₂, hhi₂⟩ := hx₂ i
      rcases Nat.lt_trichotomy (idx₁ i) (idx₂ i) with hlt_i | heq_i | hgt_i
      · have hle : ((idx₁ i : ℝ) + 1) ≤ (idx₂ i : ℝ) := by exact_mod_cast hlt_i
        linarith [mul_le_mul_of_nonneg_right hle hh_pos.le]
      · exact hi (Fin.ext heq_i)
      · have hle : ((idx₂ i : ℝ) + 1) ≤ (idx₁ i : ℝ) := by exact_mod_cast hgt_i
        linarith [mul_le_mul_of_nonneg_right hle hh_pos.le]
    have hball_sub_box : Metric.closedBall (0 : E) R ⊆ box := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      rw [Set.mem_iUnion]
      have hxi : ∀ i : Fin m, -L ≤ x i ∧ x i < L := by
        intro i
        have h1 : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
        have h2 : |x i| ≤ (R : ℝ) := le_trans h1 hx
        rw [abs_le] at h2
        dsimp only [L]
        constructor <;> linarith
      let idx : Fin m → Fin M := fun i =>
        ⟨min (M - 1) ⌊(x i + L) / h⌋₊, Nat.lt_of_le_of_lt (Nat.min_le_left _ _)
          (Nat.sub_lt (Nat.succ_pos M₀) zero_lt_one)⟩
      refine ⟨idx, fun i => ?_⟩
      obtain ⟨hlo, hhi⟩ := hxi i
      have hnonneg : 0 ≤ (x i + L) / h := div_nonneg (by linarith) hh_pos.le
      have hltM : (x i + L) / h < M := by
        rw [div_lt_iff₀ hh_pos]
        have : (M : ℝ) * h = 2 * L := by dsimp only [h]; field_simp [hM_pos.ne']
        linarith
      have hfl_lt : ⌊(x i + L) / h⌋₊ < M := (Nat.floor_lt hnonneg).mpr hltM
      have hmin_eq : min (M - 1) ⌊(x i + L) / h⌋₊ = ⌊(x i + L) / h⌋₊ :=
        Nat.min_eq_right (Nat.le_sub_one_of_lt hfl_lt)
      have hidx_val : (idx i : ℝ) = (⌊(x i + L) / h⌋₊ : ℝ) := by
        simp [idx, hmin_eq]
      rw [hidx_val]
      constructor
      · have h1 := Nat.floor_le hnonneg
        rw [le_div_iff₀ hh_pos] at h1
        linarith
      · have h2 := Nat.lt_floor_add_one ((x i + L) / h)
        rw [div_lt_iff₀ hh_pos] at h2
        linarith
    let S : (Fin m → Fin M) → Set E := fun idx => cell idx ∩ Metric.closedBall (0 : E) R
    have hS_meas : ∀ idx, MeasurableSet (S idx) := fun idx =>
      (hcell_meas idx).inter Metric.isClosed_closedBall.measurableSet
    have hS_disj : Pairwise fun idx₁ idx₂ => Disjoint (S idx₁) (S idx₂) := fun idx₁ idx₂ hne =>
      (hdisj hne).mono Set.inter_subset_left Set.inter_subset_left
    have hS_union : (⋃ idx, S idx) = Metric.closedBall (0 : E) R := by
      ext x
      simp only [S, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun ⟨_, _, hx⟩ => hx, fun hx => by
        obtain ⟨idx, hidx⟩ := Set.mem_iUnion.mp (hball_sub_box hx)
        exact ⟨idx, hidx, hx⟩⟩
    let e := Fintype.equivFin (Fin m → Fin M)
    let k := Fintype.card (Fin m → Fin M)
    have hdisc_box := hdisc k (fun a => center (e.symm a))
      (fun a => (volume : Measure E).real (S (e.symm a)) * φ (center (e.symm a)))
    have hsum1 : (∑ a : Fin k, ∑ b : Fin k,
        ((volume : Measure E).real (S (e.symm a)) * φ (center (e.symm a))) *
        ((volume : Measure E).real (S (e.symm b)) * φ (center (e.symm b))) *
          (K (splitCoord t₁ (center (e.symm a) - center (e.symm b))) -
            2 * K (splitCoord ((t₁ + t₂) / 2) (center (e.symm a) - center (e.symm b))) +
            K (splitCoord t₂ (center (e.symm a) - center (e.symm b))))) =
        ∑ idx : Fin m → Fin M, ∑ jdx : Fin m → Fin M,
          ((volume : Measure E).real (S idx) * φ (center idx)) *
          ((volume : Measure E).real (S jdx) * φ (center jdx)) *
            (K (splitCoord t₁ (center idx - center jdx)) -
              2 * K (splitCoord ((t₁ + t₂) / 2) (center idx - center jdx)) +
              K (splitCoord t₂ (center idx - center jdx))) := by
      rw [e.symm.sum_comp (fun idx => ∑ b : Fin k,
        ((volume : Measure E).real (S idx) * φ (center idx)) *
        ((volume : Measure E).real (S (e.symm b)) * φ (center (e.symm b))) *
          (K (splitCoord t₁ (center idx - center (e.symm b))) -
            2 * K (splitCoord ((t₁ + t₂) / 2) (center idx - center (e.symm b))) +
            K (splitCoord t₂ (center idx - center (e.symm b)))))]
      refine Finset.sum_congr rfl fun idx _ => ?_
      exact e.symm.sum_comp (fun jdx =>
        ((volume : Measure E).real (S idx) * φ (center idx)) *
        ((volume : Measure E).real (S jdx) * φ (center jdx)) *
          (K (splitCoord t₁ (center idx - center jdx)) -
            2 * K (splitCoord ((t₁ + t₂) / 2) (center idx - center jdx)) +
            K (splitCoord t₂ (center idx - center jdx))))
    rw [hsum1] at hdisc_box
    have hdecomp : ∫ xy in Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R,
        G xy ∂(volume.prod volume) =
        ∑ idx, ∑ jdx, ∫ xy in S idx ×ˢ S jdx, G xy ∂(volume.prod volume) := by
      have hprod_union : Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R =
          ⋃ p ∈ (Finset.univ : Finset ((Fin m → Fin M) × (Fin m → Fin M))), S p.1 ×ˢ S p.2 := by
        rw [← hS_union]
        ext ⟨x, y⟩
        simp [Set.mem_iUnion, Set.mem_prod]
      have hp_disj : Pairwise fun p q : (Fin m → Fin M) × (Fin m → Fin M) =>
          Disjoint (S p.1 ×ˢ S p.2) (S q.1 ×ˢ S q.2) := by
        intro p q hpq
        rw [Set.disjoint_left]
        rintro ⟨x, y⟩ ⟨hx1, hy1⟩ ⟨hx2, hy2⟩
        rcases ne_or_eq p.1 q.1 with h1 | h1
        · exact Set.disjoint_left.mp (hS_disj h1) hx1 hx2
        · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
          exact Set.disjoint_left.mp (hS_disj h2) hy1 hy2
      have hset_int : ∀ s : Finset ((Fin m → Fin M) × (Fin m → Fin M)),
          ∫ xy in ⋃ p ∈ s, S p.1 ×ˢ S p.2, G xy ∂(volume.prod volume) =
          ∑ p ∈ s, ∫ xy in S p.1 ×ˢ S p.2, G xy ∂(volume.prod volume) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          have hbi : (⋃ p ∈ insert a s, S p.1 ×ˢ S p.2) =
              (S a.1 ×ˢ S a.2) ∪ (⋃ p ∈ s, S p.1 ×ˢ S p.2) := by
            ext z; simp
          rw [hbi, Finset.sum_insert ha, setIntegral_union _
            (Finset.measurableSet_biUnion s fun p _ => (hS_meas p.1).prod (hS_meas p.2))
            hG_int.integrableOn hG_int.integrableOn, ih]
          rw [Set.disjoint_iUnion_right]
          intro p
          rw [Set.disjoint_iUnion_right]
          intro hp
          exact hp_disj (ne_of_mem_of_not_mem hp ha).symm
      rw [hprod_union, hset_int Finset.univ, Fintype.sum_prod_type]
    have hfin_S : ∀ i, volume (S i) < ⊤ := fun i =>
      lt_of_le_of_lt (measure_mono Set.inter_subset_right)
        (ProperSpace.isCompact_closedBall (0 : E) R).measure_lt_top
    have hdiff_le : ∀ idx jdx,
        |(volume : Measure E).real (S idx) * (volume : Measure E).real (S jdx) *
          G (center idx, center jdx) -
          ∫ xy in S idx ×ˢ S jdx, G xy ∂(volume.prod volume)| ≤
        (volume : Measure E).real (S idx) * (volume : Measure E).real (S jdx) * (ε / volB) := by
      intro idx jdx
      have hfin_prod : (volume.prod volume) (S idx ×ˢ S jdx) < ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top (hfin_S idx) (hfin_S jdx)
      have hconst_int : ∫ _xy in S idx ×ˢ S jdx, G (center idx, center jdx) ∂(volume.prod volume) =
          (volume : Measure E).real (S idx) * (volume : Measure E).real (S jdx) *
            G (center idx, center jdx) := by
        rw [setIntegral_const, Measure.real, Measure.real, Measure.real, Measure.prod_prod,
          ENNReal.toReal_mul, smul_eq_mul]
      rw [← hconst_int, ← integral_sub (integrableOn_const hfin_prod.ne) hG_int.integrableOn]
      calc |∫ xy in S idx ×ˢ S jdx, (G (center idx, center jdx) - G xy) ∂(volume.prod volume)|
          ≤ ∫ xy in S idx ×ˢ S jdx, |G (center idx, center jdx) - G xy| ∂(volume.prod volume) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _xy in S idx ×ˢ S jdx, (ε / volB) ∂(volume.prod volume) := by
            refine setIntegral_mono_on
              ((integrableOn_const hfin_prod.ne).sub hG_int.integrableOn).abs
              (integrableOn_const hfin_prod.ne) ((hS_meas idx).prod (hS_meas jdx)) ?_
            rintro ⟨x, y⟩ ⟨hx, hy⟩
            rw [← Real.dist_eq]
            refine (hδ (center idx, center jdx) ⟨hcell_sub_B idx (hcenter_mem idx),
              hcell_sub_B jdx (hcenter_mem jdx)⟩ (x, y)
              ⟨hcell_sub_B idx hx.1, hcell_sub_B jdx hy.1⟩ ?_).le
            rw [Prod.dist_eq, max_lt_iff]
            exact ⟨dist_comm x (center idx) ▸ hcell_diam idx x hx.1,
              dist_comm y (center jdx) ▸ hcell_diam jdx y hy.1⟩
        _ = (volume : Measure E).real (S idx) * (volume : Measure E).real (S jdx) * (ε / volB) := by
            rw [setIntegral_const, Measure.real, Measure.real, Measure.real, Measure.prod_prod,
              ENNReal.toReal_mul, smul_eq_mul]
    have hsum_vol : ∑ idx, (volume : Measure E).real (S idx) =
        (volume : Measure E).real (Metric.closedBall (0 : E) R) := by
      rw [← hS_union, measureReal_iUnion_fintype hS_disj hS_meas (fun i => (hfin_S i).ne)]
    have htotal_diff : |(∑ idx, ∑ jdx, (volume : Measure E).real (S idx) *
        (volume : Measure E).real (S jdx) * G (center idx, center jdx)) -
        ∫ xy in Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R,
          G xy ∂(volume.prod volume)| < ε := by
      rw [hdecomp, ← Finset.sum_sub_distrib]
      calc |∑ idx, ((∑ jdx, (volume : Measure E).real (S idx) *
              (volume : Measure E).real (S jdx) * G (center idx, center jdx)) -
              ∑ jdx, ∫ xy in S idx ×ˢ S jdx, G xy ∂(volume.prod volume))|
          ≤ ∑ idx, |(∑ jdx, (volume : Measure E).real (S idx) *
              (volume : Measure E).real (S jdx) * G (center idx, center jdx)) -
              ∑ jdx, ∫ xy in S idx ×ˢ S jdx, G xy ∂(volume.prod volume)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ idx, ∑ jdx, |(volume : Measure E).real (S idx) *
              (volume : Measure E).real (S jdx) * G (center idx, center jdx) -
              ∫ xy in S idx ×ˢ S jdx, G xy ∂(volume.prod volume)| := by
            refine Finset.sum_le_sum fun idx _ => ?_
            rw [← Finset.sum_sub_distrib]
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ idx, ∑ jdx, (volume : Measure E).real (S idx) *
              (volume : Measure E).real (S jdx) * (ε / volB) :=
            Finset.sum_le_sum fun idx _ => Finset.sum_le_sum fun jdx _ => hdiff_le idx jdx
        _ = ((volume : Measure E).real (Metric.closedBall (0 : E) R)) ^ 2 * (ε / volB) := by
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hsum_vol]
            ring
        _ < ε := by
            rw [mul_div_assoc', div_lt_iff₀ hvolB]
            dsimp only [volB]
            nlinarith
    have hriemann_nonneg : 0 ≤ ∑ idx, ∑ jdx, (volume : Measure E).real (S idx) *
        (volume : Measure E).real (S jdx) * G (center idx, center jdx) := by
      refine le_trans hdisc_box (le_of_eq ?_)
      refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun jdx _ => ?_
      dsimp only [G]
      ring
    rw [abs_lt] at htotal_diff
    linarith
  have hC := twoPointKernel_abs_le hf hinv
  have h0 : 0 ≤ K 0 := twoPointFn_self_nonneg μ f 0
  have hint_g := integrable_gaussian_euclidean m
  have hint_t : ∀ s : ℝ,
      Integrable (fun xy : E × E => φ xy.1 * φ xy.2 * K (splitCoord s (xy.1 - xy.2)))
        (volume.prod volume) := by
    intro s
    have hcont_t : Continuous
        (fun xy : E × E => φ xy.1 * φ xy.2 * K (splitCoord s (xy.1 - xy.2))) := by
      unfold φ
      exact (((Real.continuous_exp.comp (continuous_norm.pow 2).neg).comp continuous_fst).mul
        ((Real.continuous_exp.comp (continuous_norm.pow 2).neg).comp continuous_snd)).mul
        (hcont.comp (hsplit_cont s))
    exact ((hint_g.mul_prod hint_g).mul_const (K 0)).mono' hcont_t.aestronglyMeasurable
      (ae_of_all _ fun xy => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hC _) (by positivity))
  have hG_expand : ∫ xy, G xy ∂(volume.prod volume) =
      gaussianSmearedTwoPointFn K t₁ -
        2 * gaussianSmearedTwoPointFn K ((t₁ + t₂) / 2) +
        gaussianSmearedTwoPointFn K t₂ := by
    have hrew : G =
        fun xy : E × E =>
          (φ xy.1 * φ xy.2 * K (splitCoord t₁ (xy.1 - xy.2)) -
            2 * (φ xy.1 * φ xy.2 * K (splitCoord ((t₁ + t₂) / 2) (xy.1 - xy.2)))) +
          φ xy.1 * φ xy.2 * K (splitCoord t₂ (xy.1 - xy.2)) := by
      ext xy
      dsimp only [G]
      ring
    have hint_sub : Integrable (fun xy : E × E =>
        φ xy.1 * φ xy.2 * K (splitCoord t₁ (xy.1 - xy.2)) -
          2 * (φ xy.1 * φ xy.2 * K (splitCoord ((t₁ + t₂) / 2) (xy.1 - xy.2))))
        (volume.prod volume) :=
      (hint_t t₁).sub ((hint_t ((t₁ + t₂) / 2)).const_mul 2)
    rw [hrew, integral_add hint_sub (hint_t t₂),
      integral_sub (hint_t t₁) ((hint_t ((t₁ + t₂) / 2)).const_mul 2), integral_const_mul]
    simp only [gaussianSmearedTwoPointFn, φ, integral_prod _ (hint_t _)]
    dsimp only [E]
  linarith

/-- The Gaussian spatially smeared two-point function `k_w` is convex on `[0, ∞)`. -/
theorem gaussianSmearedTwoPointFn_convexOn {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {μ : Measure Ω} {f : Ω → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : IsPointwiseEnsemble μ f)
    (hinv : IsEuclideanInvariantTwoPoint μ f)
    (hcont : Continuous (twoPointKernel μ f))
    (hrp : IsTwoPointReflectionPositive μ f) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (gaussianSmearedTwoPointFn (twoPointKernel μ f)) := by
  let kw := gaussianSmearedTwoPointFn (twoPointKernel μ f)
  have hkw_cont : Continuous kw := continuous_gaussianSmearedTwoPointFn hf hinv hcont
  have hmid : ∀ x ∈ Set.Ici (0 : ℝ), ∀ y ∈ Set.Ici (0 : ℝ),
      kw ((x + y) / 2) ≤ (kw x + kw y) / 2 := by
    intro x hx y hy
    have hseq : ∀ n : ℕ, 2 * kw (((x + 1 / ((n : ℝ) + 1)) + (y + 1 / ((n : ℝ) + 1))) / 2) ≤
        kw (x + 1 / ((n : ℝ) + 1)) + kw (y + 1 / ((n : ℝ) + 1)) := by
      intro n
      have hx' : 0 < x + 1 / ((n : ℝ) + 1) := by have : (0 : ℝ) ≤ x := hx; positivity
      have hy' : 0 < y + 1 / ((n : ℝ) + 1) := by have : (0 : ℝ) ≤ y := hy; positivity
      exact gaussianSmearedTwoPointFn_midpoint_ineq hf hinv hcont hrp hx' hy'
    have hlim0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlhs : Tendsto (fun n : ℕ => 2 * kw (((x + 1 / ((n : ℝ) + 1)) +
        (y + 1 / ((n : ℝ) + 1))) / 2)) atTop (𝓝 (2 * kw ((x + y) / 2))) := by
      refine tendsto_const_nhds.mul (hkw_cont.continuousAt.tendsto.comp ?_)
      have harg : Tendsto (fun n : ℕ => ((x + 1 / ((n : ℝ) + 1)) +
          (y + 1 / ((n : ℝ) + 1))) / 2) atTop (𝓝 (((x + 0) + (y + 0)) / 2)) :=
        ((tendsto_const_nhds.add hlim0).add (tendsto_const_nhds.add hlim0)).div_const 2
      simpa using harg
    have hrhs : Tendsto (fun n : ℕ => kw (x + 1 / ((n : ℝ) + 1)) +
        kw (y + 1 / ((n : ℝ) + 1))) atTop (𝓝 (kw x + kw y)) := by
      have h1 : Tendsto (fun n : ℕ => kw (x + 1 / ((n : ℝ) + 1))) atTop (𝓝 (kw x)) :=
        hkw_cont.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.add hlim0)
      have h2 : Tendsto (fun n : ℕ => kw (y + 1 / ((n : ℝ) + 1))) atTop (𝓝 (kw y)) :=
        hkw_cont.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.add hlim0)
      exact h1.add h2
    have hle := le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hseq)
    linarith
  have hdyadic : ∀ (n : ℕ) (k : ℕ), k ≤ 2 ^ n → ∀ x ∈ Set.Ici (0 : ℝ), ∀ y ∈ Set.Ici (0 : ℝ),
      kw ((1 - (k : ℝ) / 2 ^ n) * x + ((k : ℝ) / 2 ^ n) * y) ≤
        (1 - (k : ℝ) / 2 ^ n) * kw x + ((k : ℝ) / 2 ^ n) * kw y := by
    intro n
    induction n with
    | zero =>
      intro k hk x _ y _
      interval_cases k
      · simp
      · simp
    | succ n ih =>
      intro k hk x hx y hy
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hj : j ≤ 2 ^ n := by
          have : j + j ≤ 2 ^ n * 2 := by simpa [pow_succ] using hk
          omega
        have h1 : (1 - ((j + j : ℕ) : ℝ) / 2 ^ (n + 1)) = 1 - (j : ℝ) / 2 ^ n := by
          push_cast; rw [pow_succ]; field_simp; ring
        have h2 : (((j + j : ℕ) : ℝ) / 2 ^ (n + 1)) = (j : ℝ) / 2 ^ n := by
          push_cast; rw [pow_succ]; field_simp; ring
        rw [h1, h2]
        exact ih j hj x hx y hy
      · have hj1 : j ≤ 2 ^ n := by
          have : 2 * j + 1 ≤ 2 ^ n * 2 := by simpa [pow_succ] using hk
          omega
        have hj2 : j + 1 ≤ 2 ^ n := by
          have : 2 * j + 1 ≤ 2 ^ n * 2 := by simpa [pow_succ] using hk
          omega
        let p₁ : ℝ := (1 - (j : ℝ) / 2 ^ n) * x + ((j : ℝ) / 2 ^ n) * y
        let p₂ : ℝ := (1 - ((j + 1 : ℕ) : ℝ) / 2 ^ n) * x + (((j + 1 : ℕ) : ℝ) / 2 ^ n) * y
        have hp₁ : p₁ ∈ Set.Ici (0 : ℝ) := by
          change 0 ≤ p₁
          have h0 : (0 : ℝ) ≤ (j : ℝ) / 2 ^ n := by positivity
          have h1 : (j : ℝ) / 2 ^ n ≤ 1 := by
            rw [div_le_one (by positivity)]; exact_mod_cast hj1
          have hx0 : 0 ≤ x := hx; have hy0 : 0 ≤ y := hy
          dsimp only [p₁]; nlinarith
        have hp₂ : p₂ ∈ Set.Ici (0 : ℝ) := by
          change 0 ≤ p₂
          have h0 : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / 2 ^ n := by positivity
          have h1 : ((j + 1 : ℕ) : ℝ) / 2 ^ n ≤ 1 := by
            rw [div_le_one (by positivity)]; exact_mod_cast hj2
          have hx0 : 0 ≤ x := hx; have hy0 : 0 ≤ y := hy
          dsimp only [p₂]; nlinarith
        have hmid_eq : (1 - ((2 * j + 1 : ℕ) : ℝ) / 2 ^ (n + 1)) * x +
            (((2 * j + 1 : ℕ) : ℝ) / 2 ^ (n + 1)) * y = (p₁ + p₂) / 2 := by
          dsimp only [p₁, p₂]; push_cast; rw [pow_succ]; field_simp; ring
        rw [hmid_eq]
        have hstep := hmid p₁ hp₁ p₂ hp₂
        have ih1 := ih j hj1 x hx y hy
        have ih2 := ih (j + 1) hj2 x hx y hy
        have hrhs_eq : (kw p₁ + kw p₂) / 2 ≤
            (1 - ((2 * j + 1 : ℕ) : ℝ) / 2 ^ (n + 1)) * kw x +
              (((2 * j + 1 : ℕ) : ℝ) / 2 ^ (n + 1)) * kw y := by
          have halg : ((1 - (j : ℝ) / 2 ^ n) * kw x + ((j : ℝ) / 2 ^ n) * kw y +
              ((1 - ((j + 1 : ℕ) : ℝ) / 2 ^ n) * kw x + (((j + 1 : ℕ) : ℝ) / 2 ^ n) * kw y)) / 2 =
              (1 - ((2 * j + 1 : ℕ) : ℝ) / 2 ^ (n + 1)) * kw x +
                (((2 * j + 1 : ℕ) : ℝ) / 2 ^ (n + 1)) * kw y := by
            push_cast; rw [pow_succ]; field_simp; ring
          linarith
        linarith
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have ha_eq : a = 1 - b := by linarith
  rw [ha_eq]
  let kn : ℕ → ℕ := fun n => min (2 ^ n) ⌊b * 2 ^ n⌋₊
  have hkn_le : ∀ n, kn n ≤ 2 ^ n := fun n => Nat.min_le_left _ _
  have hkn_tendsto : Tendsto (fun n : ℕ => (kn n : ℝ) / 2 ^ n) atTop (𝓝 b) := by
    have hbounds : ∀ n : ℕ, b - (1 / 2 : ℝ) ^ n ≤ (kn n : ℝ) / 2 ^ n ∧
        (kn n : ℝ) / 2 ^ n ≤ b := by
      intro n
      have hpow_pos : (0 : ℝ) < 2 ^ n := by positivity
      have hb_le1 : b ≤ 1 := by linarith
      have hle_pow : b * 2 ^ n ≤ ((2 ^ n : ℕ) : ℝ) := by push_cast; nlinarith
      have hfl_le : ⌊b * 2 ^ n⌋₊ ≤ 2 ^ n := Nat.floor_le_of_le hle_pow
      have hkn_eq : (kn n : ℝ) = (⌊b * 2 ^ n⌋₊ : ℝ) := by
        simp [kn, Nat.min_eq_right hfl_le]
      rw [hkn_eq]
      constructor
      · rw [le_div_iff₀ hpow_pos, sub_mul, one_div_pow, div_mul_cancel₀ 1 hpow_pos.ne']
        linarith [Nat.lt_floor_add_one (b * 2 ^ n)]
      · rw [div_le_iff₀ hpow_pos]
        exact Nat.floor_le (mul_nonneg hb hpow_pos.le)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ => b - (1 / 2 : ℝ) ^ n) (h := fun _ => b)
      ?_ tendsto_const_nhds (fun n => (hbounds n).1) (fun n => (hbounds n).2)
    simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))
  have hlhs_tendsto : Tendsto (fun n : ℕ =>
      kw ((1 - (kn n : ℝ) / 2 ^ n) * x + ((kn n : ℝ) / 2 ^ n) * y)) atTop
      (𝓝 (kw ((1 - b) * x + b * y))) :=
    hkw_cont.continuousAt.tendsto.comp
      (((tendsto_const_nhds.sub hkn_tendsto).mul_const x).add (hkn_tendsto.mul_const y))
  have hrhs_tendsto : Tendsto (fun n : ℕ =>
      (1 - (kn n : ℝ) / 2 ^ n) * kw x + ((kn n : ℝ) / 2 ^ n) * kw y) atTop
      (𝓝 ((1 - b) * kw x + b * kw y)) :=
    ((tendsto_const_nhds.sub hkn_tendsto).mul_const (kw x)).add (hkn_tendsto.mul_const (kw y))
  exact le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto
    (Eventually.of_forall fun n => hdyadic n (kn n) (hkn_le n) x hx y hy)

end Step2

end Papers.arxiv_2608_21523
