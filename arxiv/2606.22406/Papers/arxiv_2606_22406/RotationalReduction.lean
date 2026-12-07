module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan V. Truong, "Asymptotic Signal Subspace
   Recovery in Softmax Attention Models", arXiv:2606.22406 (v2),
   https://arxiv.org/abs/2606.22406. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22406.Landscape

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Rotational Invariance, Dimension Reduction, and Spherical Drift Derivative

Formalizes Lemma 2 and the spherical drift-derivative identity of
Lan V. Truong, *Asymptotic Signal Subspace Recovery in Softmax Attention Models*
(`arXiv:2606.22406v2`).

## Main declarations

* Orthogonal invariance of isotropic Gaussian noise:
  `IsStdGaussianVec.map_linearIsometryEquiv`, `IsTokenNoise.map_linearIsometryEquiv`.
* Stabilizer invariance and sphere slice transitivity:
  `populationObjective_map_isometry_of_fixed`, `exists_linearIsometryEquiv_fixing_and_map`.
* Lemma 2: `exists_smooth_reducedObjective` establishes the existence of a
  smooth scalar profile `Ψ_d ∈ C^∞([-1, 1])` satisfying `J_d(q) = Ψ_d(⟨q, ξ_d⟩)` on `S^{d-1}`.
* Spherical drift-derivative identity: `tangentProj_gradient_eq_deriv_smul_tangentProj` and
  `driftField_eq_deriv_reducedObjective_smul_tangentProj` establish
  `H_d(q) = Ψ_d'(⟨q, ξ_d⟩) (I_d - q qᵀ) ξ_d` on `S^{d-1}`.

## Source correspondence

* `AttentionLearningv6.tex`:
  - Section 4.1 & Section 7.2: `IsStdGaussianVec.map_linearIsometryEquiv`,
    `IsTokenNoise.map_linearIsometryEquiv`, `populationObjective_map_isometry_of_fixed`,
    `exists_linearIsometryEquiv_fixing_and_map`, `exists_smooth_reducedObjective`.
  - Section 5 (`(I_d - q qᵀ) ∇ J_d(q) = Ψ_d'(ρ)(I_d - q qᵀ) ξ_d`):
    `tangentProj_gradient_eq_deriv_smul_tangentProj`,
    `driftField_eq_deriv_reducedObjective_smul_tangentProj`.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Real InnerProductSpace ENNReal

namespace Papers.arxiv_2606_22406

/-! ### 1. Orthogonal Invariance of Isotropic Gaussian Noise -/

section OrthogonalInvariance

variable {d L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma map_map_aemeasurable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {f : α → β} {g : β → γ}
    (hg : Measurable g) (hf : AEMeasurable f μ) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hg hs, Measure.map_apply_of_aemeasurable hf (hg hs),
    Measure.map_apply_of_aemeasurable (hg.comp_aemeasurable hf) hs]
  rfl

private lemma IsStdGaussianVec.map_eq_stdGaussian (hd : 0 < d)
    {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : IsStdGaussianVec P z) :
    P.map z = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have : IsProbabilityMeasure P := (hz.1 ⟨0, hd⟩).isProbabilityMeasure
  have hpi : P.map (fun ω c ↦ z ω c) = Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) := by
    rw [hz.2.map_fun_eq_pi_map (fun c ↦ (hz.1 c).aemeasurable)]
    exact congrArg Measure.pi (funext fun c ↦ (hz.1 c).map_eq)
  have hcoord : AEMeasurable (fun ω (c : Fin d) ↦ z ω c) P :=
    aemeasurable_pi_iff.mpr fun c ↦ (hz.1 c).aemeasurable
  have htoLp : z = (WithLp.toLp 2) ∘ (fun ω c ↦ z ω c) := rfl
  rw [htoLp, ← map_map_aemeasurable (PiLp.continuous_toLp 2 _).measurable hcoord, hpi,
    map_pi_eq_stdGaussian]

/-- Orthogonal invariance of `z ~ 𝒩(0, I_d)`: for any `U ∈ O(d)`, `U z ~ 𝒩(0, I_d)`. -/
theorem IsStdGaussianVec.map_linearIsometryEquiv {z : Ω → EuclideanSpace ℝ (Fin d)}
    (hz : IsStdGaussianVec P z)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsStdGaussianVec P (fun ω ↦ U (z ω)) := by
  by_cases hd : d = 0
  · subst hd
    have heq : (fun ω ↦ U (z ω)) = z := funext fun ω ↦ Subsingleton.elim _ _
    rwa [heq]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have : IsProbabilityMeasure P := (hz.1 ⟨0, hd_pos⟩).isProbabilityMeasure
    have hmeasU : AEMeasurable (fun ω ↦ U (z ω)) P :=
      U.continuous.measurable.comp_aemeasurable hz.aemeasurable
    have hmapU : P.map (fun ω ↦ U (z ω)) = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
      rw [show (fun ω ↦ U (z ω)) = U ∘ z from rfl,
        ← map_map_aemeasurable U.continuous.measurable hz.aemeasurable,
        hz.map_eq_stdGaussian hd_pos, stdGaussian_map]
    have hmap_coords :
        P.map (fun ω (c : Fin d) ↦ (U (z ω)) c) =
          Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) := by
      have hcomp : (fun ω (c : Fin d) ↦ (U (z ω)) c) = WithLp.ofLp ∘ (fun ω ↦ U (z ω)) := rfl
      rw [hcomp,
        ← map_map_aemeasurable (PiLp.continuous_ofLp 2 _).measurable hmeasU,
        hmapU, ← map_pi_eq_stdGaussian,
        Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
          (PiLp.continuous_toLp 2 _).measurable,
        show (WithLp.ofLp ∘ WithLp.toLp 2 : (Fin d → ℝ) → (Fin d → ℝ)) = id from rfl,
        Measure.map_id]
    have hlaw : ∀ c : Fin d, HasLaw (fun ω ↦ (U (z ω)) c) (gaussianReal 0 1) P := by
      intro c
      refine ⟨(PiLp.continuous_apply 2 _ c).measurable.comp_aemeasurable hmeasU, ?_⟩
      have heval : (fun ω ↦ (U (z ω)) c) = (fun x : Fin d → ℝ ↦ x c) ∘ (fun ω c' ↦ (U (z ω)) c') :=
        rfl
      have hcoords_meas : AEMeasurable (fun ω (c' : Fin d) ↦ (U (z ω)) c') P :=
        aemeasurable_pi_iff.mpr fun c' ↦
          (PiLp.continuous_apply 2 _ c').measurable.comp_aemeasurable hmeasU
      rw [heval,
        ← map_map_aemeasurable (measurable_pi_apply c) hcoords_meas,
        hmap_coords, (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) c).map_eq]
    refine ⟨hlaw, (iIndepFun_iff_map_fun_eq_pi_map fun c ↦ (hlaw c).aemeasurable).mpr ?_⟩
    rw [hmap_coords]
    exact congrArg Measure.pi (funext fun c ↦ (hlaw c).map_eq.symm)

/-- Orthogonal invariance of i.i.d. isotropic Gaussian token noise `(z_1, …, z_L)`. -/
theorem IsTokenNoise.map_linearIsometryEquiv {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)}
    (hz : IsTokenNoise P z)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsTokenNoise P (fun ω i ↦ U (z ω i)) :=
  ⟨fun i ↦ (hz.1 i).map_linearIsometryEquiv U,
    hz.2.comp (fun _ ↦ ⇑U) fun _ ↦ U.continuous.measurable⟩

private lemma IsTokenNoise.map_linearIsometryEquiv_eq {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)}
    (hz : IsTokenNoise P z)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    P.map (fun ω i ↦ U (z ω i)) = P.map z := by
  by_cases hL : L = 0
  · subst hL
    have heq : (fun ω i ↦ U (z ω i)) = z := funext fun ω ↦ Subsingleton.elim _ _
    rw [heq]
  · by_cases hd : d = 0
    · subst hd
      have heq : (fun ω i ↦ U (z ω i)) = z := funext fun ω ↦ funext fun i ↦ Subsingleton.elim _ _
      rw [heq]
    · have hL_pos : 0 < L := Nat.pos_of_ne_zero hL
      have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
      have : IsProbabilityMeasure P := ((hz.1 ⟨0, hL_pos⟩).1 ⟨0, hd_pos⟩).isProbabilityMeasure
      have hzU := hz.map_linearIsometryEquiv U
      rw [hzU.2.map_fun_eq_pi_map (fun i ↦ (hzU.1 i).aemeasurable),
        hz.2.map_fun_eq_pi_map (fun i ↦ (hz.1 i).aemeasurable)]
      refine congrArg Measure.pi (funext fun i ↦ ?_)
      rw [(hzU.1 i).map_eq_stdGaussian hd_pos, (hz.1 i).map_eq_stdGaussian hd_pos]

end OrthogonalInvariance

/-! ### 2. Stabilizer Invariance and Transitivity on Sphere Slices -/

section StabilizerInvariance

variable {d L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Invariance of the population objective under orthogonal transformations fixing the signal
vector `ξ`: `J_d(U q) = J_d(q)` whenever `U ξ = ξ`. -/
theorem populationObjective_map_isometry_of_fixed (β : ℝ) (v : Fin L → ℝ) (θ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin d)} {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)}
    (hz : IsTokenNoise P z)
    {U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)} (hU : U ξ = ξ)
    (q : EuclideanSpace ℝ (Fin d)) :
    populationObjective P β (fun ω ↦ tokenMatrix v θ ξ (z ω)) (U q) =
      populationObjective P β (fun ω ↦ tokenMatrix v θ ξ (z ω)) q := by
  have hmeas_elem : Measurable (fun Z : Fin L → EuclideanSpace ℝ (Fin d) ↦
      ‖pooledOutput β (U q) (tokenMatrix v θ ξ Z)‖ ^ 2) := by
    have hcont : Continuous (fun Z : Fin L → EuclideanSpace ℝ (Fin d) ↦
        ‖pooledOutput β (U q) (tokenMatrix v θ ξ Z)‖ ^ 2) := by
      have hsum_cont : ∀ {E : Type} [NormedAddCommGroup E] (s : Finset (Fin L))
          (F : Fin L → (Fin L → EuclideanSpace ℝ (Fin d)) → E),
          (∀ i, Continuous (F i)) → Continuous (fun Z ↦ ∑ i ∈ s, F i Z) := by
        intro E _ s F hF
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          exact ((hF a).add ih).congr fun Z ↦ (Finset.sum_insert (f := fun i ↦ F i Z) ha).symm
      have htok_cont : ∀ i : Fin L, Continuous (fun Z : Fin L → EuclideanSpace ℝ (Fin d) ↦
          tokenMatrix v θ ξ Z i) := fun i ↦
        continuous_const.add (continuous_apply i)
      have hexp_cont : ∀ i : Fin L, Continuous (fun Z : Fin L → EuclideanSpace ℝ (Fin d) ↦
          Real.exp (β * inner ℝ (tokenMatrix v θ ξ Z i) (U q))) := fun i ↦
        Real.continuous_exp.comp (continuous_const.mul ((htok_cont i).inner continuous_const))
      have hden_cont : Continuous (fun Z : Fin L → EuclideanSpace ℝ (Fin d) ↦
          softmaxDenom β (U q) (tokenMatrix v θ ξ Z)) := by
        simpa only [softmaxDenom_def] using hsum_cont Finset.univ _ hexp_cont
      have hpool_cont : Continuous (fun Z : Fin L → EuclideanSpace ℝ (Fin d) ↦
          pooledOutput β (U q) (tokenMatrix v θ ξ Z)) := by
        have h1 : Continuous (fun Z : Fin L → EuclideanSpace ℝ (Fin d) ↦
            ∑ i : Fin L, (Real.exp (β * inner ℝ (tokenMatrix v θ ξ Z i) (U q)) /
              softmaxDenom β (U q) (tokenMatrix v θ ξ Z)) • tokenMatrix v θ ξ Z i) :=
          hsum_cont Finset.univ _ fun i ↦
            have : NeZero L := ⟨(Fin.pos i).ne'⟩
            ((hexp_cont i).div hden_cont fun Z ↦
              (softmaxDenom_pos β (U q) (tokenMatrix v θ ξ Z)).ne').smul (htok_cont i)
        simpa only [pooledOutput_def, attentionWeight_def] using h1
      exact hpool_cont.norm.pow 2
    exact hcont.measurable
  have htok : ∀ ω, tokenMatrix v θ ξ (fun i ↦ U (z ω i)) =
      fun i ↦ U (tokenMatrix v θ ξ (z ω) i) := by
    intro ω
    ext i
    simp [tokenMatrix_apply, map_add, map_smul, hU]
  calc populationObjective P β (fun ω ↦ tokenMatrix v θ ξ (z ω)) (U q)
      = ∫ ω, ‖pooledOutput β (U q) (tokenMatrix v θ ξ (z ω))‖ ^ 2 ∂P := rfl
    _ = ∫ Z, ‖pooledOutput β (U q) (tokenMatrix v θ ξ Z)‖ ^ 2 ∂(P.map z) :=
        (integral_map hz.aemeasurable hmeas_elem.aestronglyMeasurable).symm
    _ = ∫ Z, ‖pooledOutput β (U q) (tokenMatrix v θ ξ Z)‖ ^ 2 ∂(P.map (fun ω i ↦ U (z ω i))) := by
        rw [hz.map_linearIsometryEquiv_eq U]
    _ = ∫ ω, ‖pooledOutput β (U q) (tokenMatrix v θ ξ (fun i ↦ U (z ω i)))‖ ^ 2 ∂P :=
        integral_map (hz.map_linearIsometryEquiv U).aemeasurable hmeas_elem.aestronglyMeasurable
    _ = ∫ ω, ‖pooledOutput β (U q) (fun i ↦ U (tokenMatrix v θ ξ (z ω) i))‖ ^ 2 ∂P := by
        simp_rw [htok]
    _ = ∫ ω, ‖pooledOutput β q (tokenMatrix v θ ξ (z ω))‖ ^ 2 ∂P := by
        simp_rw [norm_pooledOutput_map_isometry]
    _ = populationObjective P β (fun ω ↦ tokenMatrix v θ ξ (z ω)) q := rfl

/-- Transitivity of `Stab(ξ) = {U ∈ O(d) : U ξ = ξ}` on equal-inner-product sphere slices: any two
unit vectors `q₁, q₂ ∈ S^{d-1}` with `⟨q₁, ξ⟩ = ⟨q₂, ξ⟩` are related by an orthogonal reflection
fixing `ξ`. -/
theorem exists_linearIsometryEquiv_fixing_and_map (ξ : EuclideanSpace ℝ (Fin d))
    {q₁ q₂ : EuclideanSpace ℝ (Fin d)}
    (hq₁ : q₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hq₂ : q₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hinner : inner ℝ q₁ ξ = inner ℝ q₂ ξ) :
    ∃ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), U ξ = ξ ∧ U q₁ = q₂ := by
  refine ⟨Submodule.reflection (ℝ ∙ (q₁ - q₂))ᗮ, ?_, ?_⟩
  · refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, hinner, sub_self]
  · rw [mem_sphere_zero_iff_norm] at hq₁ hq₂
    exact Submodule.reflection_sub (hq₁.trans hq₂.symm)

end StabilizerInvariance

/-! ### 3. Smoothness of Half-Line Pullbacks of Even Smooth Functions -/

section EvenSmoothPullback

private lemma deriv_eq_zero_of_even {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0)
    (heven : ∀ t, f (-t) = f t) : deriv f 0 = 0 := by
  have hcomp : HasDerivAt (fun t ↦ f (-t)) (-deriv f 0) 0 := by
    have h1 : HasDerivAt f (deriv f 0) (-0) := by simpa using hf.hasDerivAt
    have h2 := h1.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    change HasDerivAt (fun t ↦ f (-t)) (deriv f 0 * -1) 0 at h2
    simpa using h2
  have heq : (fun t ↦ f (-t)) = f := funext heven
  rw [heq] at hcomp
  have huniq : -deriv f 0 = deriv f 0 := hcomp.unique hf.hasDerivAt
  linarith

private lemma even_iterated_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (heven : ∀ t, f (-t) = f t) (t : ℝ) :
    deriv (deriv f) (-t) = deriv (deriv f) t := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by simp)
  have hderiv1 : ∀ x, deriv f (-x) = -deriv f x := by
    intro x
    have hcomp : HasDerivAt (fun y ↦ f (-y)) (deriv f (-x) * -1) x :=
      (hf1 (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
    have heq : (fun y ↦ f (-y)) = f := funext heven
    rw [heq] at hcomp
    have huniq := hcomp.unique (hf1 x).hasDerivAt
    linarith
  have hf2 : Differentiable ℝ (deriv f) :=
    (hf.deriv' : ContDiff ℝ (⊤ : ℕ∞) (deriv f)).differentiable (by simp)
  have hcomp2 : HasDerivAt (fun y ↦ deriv f (-y)) (deriv (deriv f) (-t) * -1) t :=
    (hf2 (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
  have heq2 : (fun y ↦ deriv f (-y)) = fun y ↦ -deriv f y := funext hderiv1
  rw [heq2] at hcomp2
  have huniq2 := hcomp2.unique (hf2 t).hasDerivAt.neg
  linarith

private lemma even_taylor_second_integral {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (heven : ∀ t, f (-t) = f t) (t : ℝ) :
    f t = f 0 + t ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * deriv (deriv f) (s * t) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by simp)
  have hf2_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := hf.deriv'
  have hf2 : Differentiable ℝ (deriv f) := hf2_cd.differentiable (by simp)
  have hf3_cont : Continuous (deriv (deriv f)) :=
    (hf2_cd.deriv' : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv f))).continuous
  let φ : ℝ → ℝ := fun s ↦ f (s * t) + (1 - s) * t * deriv f (s * t)
  have hφ_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt φ (t ^ 2 * ((1 - s) * deriv (deriv f) (s * t))) s := by
    intro s _
    have hmul : HasDerivAt (fun r ↦ r * t) t s := by simpa using (hasDerivAt_id s).mul_const t
    have h1 : HasDerivAt (fun r ↦ f (r * t)) (deriv f (s * t) * t) s :=
      (hf1 (s * t)).hasDerivAt.comp s hmul
    have h2a : HasDerivAt (fun r ↦ (1 - r) * t) (-t) s := by
      simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const t
    have h2b : HasDerivAt (fun r ↦ deriv f (r * t)) (deriv (deriv f) (s * t) * t) s := by
      have hc := (hf2 (s * t)).hasDerivAt.comp s hmul
      change HasDerivAt (fun r ↦ deriv f (r * t)) (deriv (deriv f) (s * t) * t) s at hc
      exact hc
    convert h1.add (h2a.mul h2b) using 1
    ring
  have hint :
      IntervalIntegrable (fun s ↦ t ^ 2 * ((1 - s) * deriv (deriv f) (s * t))) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact continuous_const.mul ((continuous_const.sub continuous_id).mul
      (hf3_cont.comp (continuous_id.mul continuous_const)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv hint
  have h0 : φ 0 = f 0 := by simp [φ, deriv_eq_zero_of_even (hf1 0) heven]
  have h1 : φ 1 = f t := by simp [φ]
  rw [h1, h0, intervalIntegral.integral_const_mul] at hftc
  linarith

private lemma contDiff_partial_fst {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ deriv (fun x ↦ g (x, p.2)) p.1) := by
  have hderiv : (fun p : ℝ × ℝ ↦ deriv (fun x ↦ g (x, p.2)) p.1) =
      fun p ↦ fderiv ℝ g p (1, 0) := by
    ext p
    have hp : HasFDerivAt (fun x : ℝ ↦ (x, p.2)) (ContinuousLinearMap.inl ℝ ℝ ℝ) p.1 :=
      hasFDerivAt_prodMk_left p.1 p.2
    have h1 := (hg.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hp.hasDerivAt
    change HasDerivAt (fun x ↦ g (x, p.2)) (fderiv ℝ g p (1, 0)) p.1 at h1
    exact h1.deriv
  rw [hderiv]
  exact (hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

private lemma contDiff_partial_snd {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ deriv (fun y ↦ g (p.1, y)) p.2) := by
  have hderiv : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ g (p.1, y)) p.2) =
      fun p ↦ fderiv ℝ g p (0, 1) := by
    ext p
    have hp : HasFDerivAt (fun y : ℝ ↦ (p.1, y)) (ContinuousLinearMap.inr ℝ ℝ ℝ) p.2 :=
      hasFDerivAt_prodMk_right p.1 p.2
    have h1 := (hg.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 hp.hasDerivAt
    change HasDerivAt (fun y ↦ g (p.1, y)) (fderiv ℝ g p (0, 1)) p.2 at h1
    exact h1.deriv
  rw [hderiv]
  exact (hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

private lemma mul_sqrt_max_eq {r u : ℝ} (hr : 0 ≤ r) :
    r * Real.sqrt (max u 0) = Real.sqrt (max (r ^ 2 * u) 0) := by
  by_cases hu : u ≤ 0
  · have hru : r ^ 2 * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hu
    simp [max_eq_right hu, max_eq_right hru]
  · push Not at hu
    have hru : 0 ≤ r ^ 2 * u := mul_nonneg (sq_nonneg r) hu.le
    rw [max_eq_left hu.le, max_eq_left hru, Real.sqrt_mul (sq_nonneg r) u, Real.sqrt_sq hr]

private lemma hasFDerivWithinAt_sqrt_pullback_of_even {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (heven : ∀ ρ t, g (ρ, -t) = g (ρ, t))
    (p : ℝ × ℝ) (hp : p ∈ Set.univ ×ˢ Set.Ici (0 : ℝ)) :
    let g₁ : ℝ × ℝ → ℝ := fun q ↦ deriv (fun x ↦ g (x, q.2)) q.1
    let g₂ : ℝ × ℝ → ℝ := fun q ↦ deriv (fun z ↦ deriv (fun y ↦ g (q.1, y)) z) q.2
    HasFDerivWithinAt (fun q : ℝ × ℝ ↦ g (q.1, Real.sqrt (max q.2 0)))
      (g₁ (p.1, Real.sqrt (max p.2 0)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((1 / 2 : ℝ) * ∫ r in (0 : ℝ)..1, g₂ (p.1, r * Real.sqrt (max p.2 0))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) p := by
  intro g₁ g₂
  have hg_diff : Differentiable ℝ g := hg.differentiable (by simp)
  have hg₁_cd : ContDiff ℝ (⊤ : ℕ∞) g₁ := contDiff_partial_fst hg
  have hgy_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ deriv (fun y ↦ g (q.1, y)) q.2) :=
    contDiff_partial_snd hg
  have hg₂_cd : ContDiff ℝ (⊤ : ℕ∞) g₂ := contDiff_partial_snd hgy_cd
  have hgy_ftc : ∀ ρ t : ℝ,
      deriv (fun y ↦ g (ρ, y)) t = t * ∫ r in (0 : ℝ)..1, g₂ (ρ, r * t) := by
    intro ρ t
    have hslice : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ g (ρ, y)) :=
      hg.comp (contDiff_const.prodMk contDiff_id)
    have hslice_d1 : Differentiable ℝ (fun y ↦ deriv (fun z ↦ g (ρ, z)) y) :=
      (hgy_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have hg₂_cont : Continuous (fun r : ℝ ↦ g₂ (ρ, r * t)) :=
      hg₂_cd.continuous.comp (continuous_const.prodMk (continuous_id.mul continuous_const))
    have hderiv_r : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ deriv (fun y ↦ g (ρ, y)) (s * t)) (t * g₂ (ρ, r * t)) r := by
      intro r _
      have hmul : HasDerivAt (fun s ↦ s * t) t r := by simpa using (hasDerivAt_id r).mul_const t
      have hc := (hslice_d1 (r * t)).hasDerivAt.comp r hmul
      change HasDerivAt (fun s ↦ deriv (fun y ↦ g (ρ, y)) (s * t)) (g₂ (ρ, r * t) * t) r at hc
      rwa [mul_comm] at hc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_r
      ((hg₂_cont.intervalIntegrable 0 1).const_mul t)
    have h0 : deriv (fun y ↦ g (ρ, y)) (0 * t) = 0 := by
      rw [zero_mul]
      exact deriv_eq_zero_of_even ((hslice.differentiable (by simp)) 0) (heven ρ)
    rw [one_mul, h0, sub_zero, intervalIntegral.integral_const_mul] at hftc
    exact hftc.symm
  have hp2 : 0 ≤ p.2 := hp.2
  by_cases hu_pos : 0 < p.2
  · have hopen : Set.univ ×ˢ Set.Ioi (0 : ℝ) ∈ 𝓝 p :=
      (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hu_pos⟩
    have hsqrt_at : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sqrt (max q.2 0))
        ((2 * Real.sqrt p.2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have heq_nhds : ((fun x ↦ Real.sqrt x) ∘ Prod.snd) =ᶠ[𝓝 p]
          fun q : ℝ × ℝ ↦ Real.sqrt (max q.2 0) := by
        filter_upwards [hopen] with q hq
        simp [max_eq_left hq.2.le]
      have hcomp_snd := (Real.hasDerivAt_sqrt hu_pos.ne').comp_hasFDerivAt p
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      rw [one_div] at hcomp_snd
      exact hcomp_snd.congr_of_eventuallyEq heq_nhds.symm
    have hpair_at : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1, Real.sqrt (max q.2 0)))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((2 * Real.sqrt p.2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).prodMk hsqrt_at
    have hcomp := (hg_diff (p.1, Real.sqrt (max p.2 0))).hasFDerivAt.comp p hpair_at
    refine hcomp.hasFDerivWithinAt.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hf_split : ∀ w : ℝ × ℝ, fderiv ℝ g (p.1, Real.sqrt (max p.2 0)) w =
        w.1 * g₁ (p.1, Real.sqrt (max p.2 0)) +
          w.2 * deriv (fun y ↦ g (p.1, y)) (Real.sqrt (max p.2 0)) := by
      intro w
      have hw : w = (w.1, 0) + (0, w.2) := by ext <;> simp
      conv_lhs => rw [hw]
      rw [map_add, show (w.1, (0 : ℝ)) = w.1 • ((1 : ℝ), (0 : ℝ)) by ext <;> simp,
        show ((0 : ℝ), w.2) = w.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul]
      have h1 : fderiv ℝ g (p.1, Real.sqrt (max p.2 0)) (1, 0) =
          g₁ (p.1, Real.sqrt (max p.2 0)) := by
        have hd1 := (hg_diff (p.1, Real.sqrt (max p.2 0))).hasFDerivAt.comp_hasDerivAt p.1
          (hasFDerivAt_prodMk_left p.1 (Real.sqrt (max p.2 0))).hasDerivAt
        change HasDerivAt (fun x ↦ g (x, Real.sqrt (max p.2 0)))
          (fderiv ℝ g (p.1, Real.sqrt (max p.2 0)) (1, 0)) p.1 at hd1
        exact hd1.deriv.symm
      have h2 : fderiv ℝ g (p.1, Real.sqrt (max p.2 0)) (0, 1) =
          deriv (fun y ↦ g (p.1, y)) (Real.sqrt (max p.2 0)) := by
        have hd2 := (hg_diff (p.1, Real.sqrt (max p.2 0))).hasFDerivAt.comp_hasDerivAt
          (Real.sqrt (max p.2 0))
          (hasFDerivAt_prodMk_right p.1 (Real.sqrt (max p.2 0))).hasDerivAt
        change HasDerivAt (fun y ↦ g (p.1, y))
          (fderiv ℝ g (p.1, Real.sqrt (max p.2 0)) (0, 1)) (Real.sqrt (max p.2 0)) at hd2
        exact hd2.deriv.symm
      rw [h1, h2]
    have hsqrt_pos : 0 < Real.sqrt p.2 := Real.sqrt_pos.mpr hu_pos
    rw [ContinuousLinearMap.comp_apply, hf_split]
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', smul_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul, add_apply]
    rw [max_eq_left hp2, hgy_ftc p.1 (Real.sqrt p.2)]
    field_simp [hsqrt_pos.ne']
  · have hp2_zero : p.2 = 0 := le_antisymm (not_lt.mp hu_pos) hp2
    rw [hasFDerivWithinAt_iff_tendsto]
    have hfst_slice : HasDerivAt (fun x ↦ g (x, 0)) (g₁ (p.1, 0)) p.1 := by
      have hslice : Differentiable ℝ (fun x ↦ g (x, 0)) :=
        (hg.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
      exact (hslice p.1).hasDerivAt
    let I₂ : ℝ × ℝ → ℝ := fun q ↦ ∫ r in (0 : ℝ)..1, (1 - r) * g₂ (q.1, r * Real.sqrt (max q.2 0))
    have hI₂_cont : Continuous I₂ := by
      have hsub : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
          (1 - q.2) * g₂ (q.1.1, q.2 * Real.sqrt (max q.1.2 0))) :=
        (continuous_const.sub continuous_snd).mul
          (hg₂_cd.continuous.comp (continuous_fst.fst.prodMk
            (continuous_snd.mul (Real.continuous_sqrt.comp
              (continuous_fst.snd.max continuous_const)))))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hsub 0 1
    have hI₂_at_p :
        I₂ p = (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..1, g₂ (p.1, r * Real.sqrt (max p.2 0)) := by
      simp only [I₂, hp2_zero, max_self, Real.sqrt_zero, mul_zero]
      rw [intervalIntegral.integral_const, intervalIntegral.integral_mul_const]
      simp only [sub_zero, smul_eq_mul, one_mul]
      have h1r : ∫ r in (0 : ℝ)..1, (1 - r) = (1 / 2 : ℝ) := by
        have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x ↦ x - x ^ 2 / 2) (1 - r) r := by
          intro r _
          have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) r r := by
            simpa using (hasDerivAt_pow 2 r).div_const 2
          exact (hasDerivAt_id r).sub hp
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
        linarith
      rw [h1r]
    have ht1 : Tendsto (fun q : ℝ × ℝ ↦
        ‖q - p‖⁻¹ * ‖g (q.1, 0) - g (p.1, 0) - (q.1 - p.1) * g₁ (p.1, 0)‖)
        (𝓝[Set.univ ×ˢ Set.Ici (0 : ℝ)] p) (𝓝 0) := by
      have h1 := hasDerivAt_iff_tendsto.mp hfst_slice
      have hproj : Tendsto (fun q : ℝ × ℝ ↦ q.1) (𝓝[Set.univ ×ˢ Set.Ici (0 : ℝ)] p) (𝓝 p.1) :=
        continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hcomp := h1.comp hproj
      refine squeeze_zero_norm' ?_ hcomp
      refine eventually_nhdsWithin_of_forall fun q _ ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)),
        Function.comp_apply]
      simp only [Real.norm_eq_abs, smul_eq_mul]
      by_cases hq1 : q.1 = p.1
      · simp [hq1]
      · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hqp : q ≠ p := fun h ↦ hq1 (congrArg Prod.fst h)
        rw [inv_le_inv₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hqp))
          (abs_pos.mpr (sub_ne_zero.mpr hq1))]
        simpa [Real.norm_eq_abs] using norm_fst_le (q - p)
    have ht2 : Tendsto (fun q : ℝ × ℝ ↦ ‖q - p‖⁻¹ * ‖q.2 * (I₂ q - I₂ p)‖)
        (𝓝[Set.univ ×ˢ Set.Ici (0 : ℝ)] p) (𝓝 0) := by
      have hlim : Tendsto (fun q : ℝ × ℝ ↦ |I₂ q - I₂ p|)
          (𝓝[Set.univ ×ˢ Set.Ici (0 : ℝ)] p) (𝓝 0) := by
        have h : Tendsto (fun q : ℝ × ℝ ↦ ‖I₂ q - I₂ p‖) (𝓝 p) (𝓝 ‖I₂ p - I₂ p‖) :=
          (hI₂_cont.sub continuous_const).norm.continuousAt.tendsto
        simpa [Real.norm_eq_abs] using h.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlim
      refine eventually_nhdsWithin_of_forall fun q hq ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)),
        Real.norm_eq_abs, abs_mul]
      by_cases hqp : q = p
      · subst hqp; simp
      · calc ‖q - p‖⁻¹ * (|q.2| * |I₂ q - I₂ p|)
            = (‖q - p‖⁻¹ * |q.2|) * |I₂ q - I₂ p| := by ring
          _ ≤ 1 * |I₂ q - I₂ p| := by
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              have hq2_le : |q.2| ≤ ‖q - p‖ := by
                have h := norm_snd_le (q - p)
                simpa [hp2_zero, Real.norm_eq_abs] using h
              rw [inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hqp)), mul_one]
              exact hq2_le
          _ = |I₂ q - I₂ p| := one_mul _
    refine squeeze_zero_norm' ?_ (by simpa using ht1.add ht2)
    refine eventually_nhdsWithin_of_forall fun q hq ↦ ?_
    have hq2 : 0 ≤ q.2 := hq.2
    have hslice_q : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ g (q.1, y)) :=
      hg.comp (contDiff_const.prodMk contDiff_id)
    have htaylor := even_taylor_second_integral hslice_q (heven q.1) (Real.sqrt q.2)
    have hsq_q : Real.sqrt q.2 ^ 2 = q.2 := Real.sq_sqrt hq2
    have hdiff_eq : g (q.1, Real.sqrt (max q.2 0)) - g (p.1, Real.sqrt (max p.2 0)) -
        (g₁ (p.1, Real.sqrt (max p.2 0)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((1 / 2 : ℝ) * ∫ r in (0 : ℝ)..1, g₂ (p.1, r * Real.sqrt (max p.2 0))) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) (q - p) =
        (g (q.1, 0) - g (p.1, 0) - (q.1 - p.1) * g₁ (p.1, 0)) + q.2 * (I₂ q - I₂ p) := by
      have hI₂_q : I₂ q =
          ∫ s in (0 : ℝ)..1, (1 - s) * deriv (deriv (fun y ↦ g (q.1, y))) (s * Real.sqrt q.2) := by
        simp only [I₂, max_eq_left hq2, g₂]
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul, hp2_zero, max_self, Real.sqrt_zero, sub_zero,
        max_eq_left hq2]
      rw [htaylor, hsq_q, ← hI₂_q, hI₂_at_p]
      simp only [hp2_zero, max_self, Real.sqrt_zero, mul_zero]
      ring
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)),
      hdiff_eq, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg _))
    exact (norm_add_le _ _).trans_eq (by simp [Real.norm_eq_abs])

private lemma contDiffOn_sqrt_pullback_of_even :
    ∀ (k : ℕ) {g : ℝ × ℝ → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) g → (∀ ρ t, g (ρ, -t) = g (ρ, t)) →
      ContDiffOn ℝ k (fun p : ℝ × ℝ ↦ g (p.1, Real.sqrt (max p.2 0)))
        (Set.univ ×ˢ Set.Ici (0 : ℝ))
  | 0, g, hg, _ =>
    contDiffOn_zero.mpr (hg.continuous.comp (continuous_fst.prodMk
      (Real.continuous_sqrt.comp (continuous_snd.max continuous_const)))).continuousOn
  | k + 1, g, hg, heven => by
    let s : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ici (0 : ℝ)
    have hsu : UniqueDiffOn ℝ s := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
    let g₁ : ℝ × ℝ → ℝ := fun q ↦ deriv (fun x ↦ g (x, q.2)) q.1
    let g₂ : ℝ × ℝ → ℝ := fun q ↦ deriv (fun z ↦ deriv (fun y ↦ g (q.1, y)) z) q.2
    have hg₁_cd : ContDiff ℝ (⊤ : ℕ∞) g₁ := contDiff_partial_fst hg
    have hg₂_cd : ContDiff ℝ (⊤ : ℕ∞) g₂ := contDiff_partial_snd (contDiff_partial_snd hg)
    have hg₁_even : ∀ ρ t, g₁ (ρ, -t) = g₁ (ρ, t) := by
      intro ρ t
      have heq_fn : (fun x ↦ g (x, -t)) = fun x ↦ g (x, t) := funext fun x ↦ heven x t
      simp only [g₁, heq_fn]
    have hg₂_even : ∀ ρ t, g₂ (ρ, -t) = g₂ (ρ, t) := by
      intro ρ t
      exact even_iterated_deriv (hg.comp (contDiff_const.prodMk contDiff_id)) (heven ρ) t
    have hH₁ : ContDiffOn ℝ k (fun p : ℝ × ℝ ↦ g₁ (p.1, Real.sqrt (max p.2 0))) s :=
      contDiffOn_sqrt_pullback_of_even k hg₁_cd hg₁_even
    have hH₂ : ContDiffOn ℝ k (fun p : ℝ × ℝ ↦ g₂ (p.1, Real.sqrt (max p.2 0))) s :=
      contDiffOn_sqrt_pullback_of_even k hg₂_cd hg₂_even
    have hint_cd : ContDiffOn ℝ k
        (fun p : ℝ × ℝ ↦ ∫ r in (0 : ℝ)..1, g₂ (p.1, r * Real.sqrt (max p.2 0))) s := by
      let H₂ : ℝ × ℝ → ℝ := fun q ↦ g₂ (q.1, Real.sqrt (max q.2 0))
      let W : Set ((ℝ × ℝ) × ℝ) := s ×ˢ Set.Icc (0 : ℝ) 1
      have hW : UniqueDiffOn ℝ W := hsu.prod (uniqueDiffOn_Icc zero_lt_one)
      have hF : ContDiffOn ℝ k (fun q : (ℝ × ℝ) × ℝ ↦ H₂ (q.1.1, q.2 ^ 2 * q.1.2)) W := by
        refine hH₂.comp
          ((contDiff_fst.fst.prodMk ((contDiff_snd.pow 2).mul contDiff_fst.snd)).contDiffOn) ?_
        rintro ⟨⟨ρ, u⟩, r⟩ ⟨⟨_, hu⟩, _⟩
        exact ⟨trivial, mul_nonneg (sq_nonneg r) hu⟩
      have hfin_Icc : IsFiniteMeasure
          ((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) :=
        ⟨by
          rw [(MeasurableEmbedding.subtype_coe
              (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))).comap_apply,
            Set.image_univ, Subtype.range_coe]
          exact measure_Icc_lt_top⟩
      have hparam := (convex_univ.prod (convex_Ici (0 : ℝ))).contDiffOn_integral_smul_of_contDiffOn
        (α := Set.Icc (0 : ℝ) 1) (P := ℝ)
        (μ := (volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ))
        (g := fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ))
        (ι := fun r : Set.Icc (0 : ℝ) 1 ↦ (r : ℝ))
        (integrable_const (1 : ℝ)) continuous_subtype_val hsu hW hF
        (fun p hp r ↦ ⟨hp, r.2⟩)
      refine hparam.congr fun p _ ↦ ?_
      rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      dsimp only
      rw [← MeasureTheory.integral_subtype (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
      simp only [smul_eq_mul, one_mul, H₂, mul_sqrt_max_eq r.2.1]
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hsu]
    refine ⟨fun p hp ↦
        (hasFDerivWithinAt_sqrt_pullback_of_even hg heven p hp).differentiableWithinAt,
      fun h ↦ absurd h (by simp), ?_⟩
    have hsum : ContDiffOn ℝ k (fun p : ℝ × ℝ ↦
        g₁ (p.1, Real.sqrt (max p.2 0)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((1 / 2 : ℝ) * ∫ r in (0 : ℝ)..1, g₂ (p.1, r * Real.sqrt (max p.2 0))) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) s :=
      (hH₁.smul contDiffOn_const).add ((contDiffOn_const.mul hint_cd).smul contDiffOn_const)
    have hsum' : ContDiffOn ℝ (k : ℕ∞) (fun p : ℝ × ℝ ↦
        g₁ (p.1, Real.sqrt (max p.2 0)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((1 / 2 : ℝ) * ∫ r in (0 : ℝ)..1, g₂ (p.1, r * Real.sqrt (max p.2 0))) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) s := by
      exact_mod_cast hsum
    exact hsum'.congr fun p hp ↦
      (hasFDerivWithinAt_sqrt_pullback_of_even hg heven p hp).fderivWithin (hsu p hp)

end EvenSmoothPullback

/-! ### 4. Lemma 2: Smooth 1D Reduction -/

section ReducedObjective

variable {d L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Lemma 2 (`AttentionLearningv6.tex:223-225`, Rotational Invariance and Dimension Reduction):
for any unit signal vector `ξ_d ∈ S^{d-1}`, there exists a smooth function `Ψ_d ∈ C^∞([-1, 1])`
such that `J_d(q) = Ψ_d(⟨q, ξ_d⟩)` for all `q ∈ S^{d-1}`. -/
theorem exists_smooth_reducedObjective [IsProbabilityMeasure P] [NeZero L]
    (β : ℝ) (v : Fin L → ℝ) (θ : ℝ) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ = 1)
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z) :
    ∃ Ψ : ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) Ψ (Set.Icc (-1) 1) ∧
      ∀ q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        populationObjective P β (fun ω ↦ tokenMatrix v θ ξ (z ω)) q = Ψ (inner ℝ q ξ) := by
  let J : EuclideanSpace ℝ (Fin d) → ℝ :=
    populationObjective P β (fun ω ↦ tokenMatrix v θ ξ (z ω))
  have hJ_cd : ContDiff ℝ (⊤ : ℕ∞) J := contDiff_populationObjective β v θ ξ hz
  by_cases hd : d ≤ 1
  · have hd0 : d ≠ 0 := by
      intro h0
      subst h0
      have hξ0 : ξ = 0 := Subsingleton.elim _ _
      rw [hξ0, norm_zero] at hξ
      norm_num at hξ
    have hd1 : d = 1 := by omega
    refine ⟨fun ρ ↦ J (ρ • ξ), (hJ_cd.comp (contDiff_id.smul contDiff_const)).contDiffOn, ?_⟩
    intro q hq
    rw [mem_sphere_zero_iff_norm] at hq
    have hq_eq : q = inner ℝ q ξ • ξ := by
      have hdiff : ‖q - inner ℝ q ξ • ξ‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hq, norm_smul, Real.norm_eq_abs, hξ, mul_one, sq_abs,
          inner_smul_right, real_inner_comm ξ q, ← sq]
        have h1 : (inner ℝ ξ q) ^ 2 = 1 := by
          subst hd1
          have hq_sq : ‖q‖ ^ 2 = 1 := by rw [hq, one_pow]
          have hξ_sq : ‖ξ‖ ^ 2 = 1 := by rw [hξ, one_pow]
          rw [EuclideanSpace.norm_sq_eq, Finset.univ_unique, Finset.sum_singleton] at hq_sq hξ_sq
          simp only [Real.norm_eq_abs, sq_abs] at hq_sq hξ_sq
          rw [PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton, RCLike.inner_apply,
            conj_trivial]
          calc (q.ofLp default * ξ.ofLp default) ^ 2
              = (q.ofLp default) ^ 2 * (ξ.ofLp default) ^ 2 := by ring
            _ = 1 := by rw [hq_sq, hξ_sq, mul_one]
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
    conv_lhs => rw [hq_eq]
  · push Not at hd
    have hfin : Module.finrank ℝ (ℝ ∙ ξ) + Module.finrank ℝ (ℝ ∙ ξ)ᗮ =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ξ)
    have hfin_amb : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    have hξ_ne : ξ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hξ
      norm_num at hξ
    have hfin_span : Module.finrank ℝ (ℝ ∙ ξ) = 1 := finrank_span_singleton hξ_ne
    have horth_ne_bot : (ℝ ∙ ξ)ᗮ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot, add_zero, hfin_amb, hfin_span] at hfin
      omega
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
    let η : EuclideanSpace ℝ (Fin d) := (‖w‖)⁻¹ • w
    have hη_norm : ‖η‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    have hη_inner : inner ℝ η ξ = 0 := by
      rw [inner_smul_left, starRingEnd_apply, star_trivial,
        (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hw_mem, mul_zero]
    let g : ℝ × ℝ → ℝ := fun p ↦ J (p.1 • ξ + p.2 • η)
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
      hJ_cd.comp ((contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const))
    have hg_even : ∀ ρ t : ℝ, g (ρ, -t) = g (ρ, t) := by
      intro ρ t
      let R := Submodule.reflection (ℝ ∙ η)ᗮ
      have hRξ : R ξ = ξ := by
        refine Submodule.reflection_mem_subspace_eq_self ?_
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        exact hη_inner
      have hRη : R η = -η := Submodule.reflection_orthogonalComplement_singleton_eq_neg η
      have hRvec : R (ρ • ξ + t • η) = ρ • ξ + (-t) • η := by
        rw [map_add, map_smul, map_smul, hRξ, hRη, smul_neg, neg_smul]
      calc g (ρ, -t) = J (R (ρ • ξ + t • η)) := by simp [g, hRvec]
        _ = J (ρ • ξ + t • η) := populationObjective_map_isometry_of_fixed β v θ hz hRξ _
        _ = g (ρ, t) := rfl
    let H : ℝ × ℝ → ℝ := fun p ↦ g (p.1, Real.sqrt (max p.2 0))
    have hH_cd : ContDiffOn ℝ (⊤ : ℕ∞) H (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
      rw [contDiffOn_iff_forall_nat_le]
      intro k _
      exact contDiffOn_sqrt_pullback_of_even k hg_cd hg_even
    let Ψ : ℝ → ℝ := fun ρ ↦ H (ρ, 1 - ρ ^ 2)
    have hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ (Set.Icc (-1) 1) := by
      refine hH_cd.comp (contDiff_id.prodMk (contDiff_const.sub (contDiff_id.pow 2))).contDiffOn ?_
      intro ρ hρ
      refine ⟨trivial, ?_⟩
      dsimp only [Set.mem_Ici]
      have hfac : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
      rw [hfac]
      exact mul_nonneg (by linarith [hρ.2]) (by linarith [hρ.1])
    refine ⟨Ψ, hΨ_cd, fun q hq ↦ ?_⟩
    rw [mem_sphere_zero_iff_norm] at hq
    set ρ : ℝ := inner ℝ q ξ
    have hρ_abs : |ρ| ≤ 1 := by
      calc |inner ℝ q ξ| ≤ ‖q‖ * ‖ξ‖ := abs_real_inner_le_norm q ξ
        _ = 1 := by rw [hq, hξ, mul_one]
    have hρ_sq : 0 ≤ 1 - ρ ^ 2 := by
      have hlo : -1 ≤ ρ := (abs_le.mp hρ_abs).1
      have hhi : ρ ≤ 1 := (abs_le.mp hρ_abs).2
      have hfac : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
      rw [hfac]
      exact mul_nonneg (by linarith) (by linarith)
    let q₀ : EuclideanSpace ℝ (Fin d) := ρ • ξ + Real.sqrt (1 - ρ ^ 2) • η
    have hq₀_sphere : q₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖q₀‖ ^ 2 = 1 := by
        simp only [q₀, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hξ, hη_norm, mul_one,
          sq_abs, Real.sq_sqrt hρ_sq, inner_smul_left, inner_smul_right, starRingEnd_apply,
          star_trivial]
        rw [inner_eq_zero_symm.mp hη_inner]
        ring
      nlinarith [norm_nonneg q₀]
    have hq₀_inner : inner ℝ q₀ ξ = ρ := by
      simp only [q₀, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq, hξ, hη_inner]
      ring
    obtain ⟨U, hUξ, hUq⟩ := exists_linearIsometryEquiv_fixing_and_map ξ
      (mem_sphere_zero_iff_norm.mpr hq) hq₀_sphere hq₀_inner.symm
    calc J q = J (U q) := (populationObjective_map_isometry_of_fixed β v θ hz hUξ q).symm
      _ = J q₀ := by rw [hUq]
      _ = Ψ ρ := by simp [Ψ, H, g, q₀, max_eq_left hρ_sq]

end ReducedObjective

/-! ### 5. Spherical Drift-Derivative Identity on `S^{d-1}` -/

section SphericalDriftDerivative

variable {d L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Tangent gradient identity on `S^{d-1}`: if `J : ℝ^d → ℝ` is differentiable and restricts on
`S^{d-1}` to `J(q) = Ψ(⟨q, ξ⟩)` for a smooth scalar function `Ψ ∈ C^∞([-1, 1])` and unit vector
`ξ ∈ S^{d-1}`, then `(I_d - q qᵀ) ∇ J(q) = Ψ'(⟨q, ξ⟩) (I_d - q qᵀ) ξ` for every `q ∈ S^{d-1}`. -/
theorem tangentProj_gradient_eq_deriv_smul_tangentProj
    {J : EuclideanSpace ℝ (Fin d) → ℝ} (hJ : Differentiable ℝ J)
    {Ψ : ℝ → ℝ} (hΨ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ (Set.Icc (-1) 1))
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ = 1)
    (hJΨ : ∀ q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, J q = Ψ (inner ℝ q ξ))
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    tangentProj q (gradient J q) = deriv Ψ (inner ℝ q ξ) • tangentProj q ξ := by
  have hq_norm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp hq
  have hρ_abs : |inner ℝ q ξ| ≤ 1 := by
    calc |inner ℝ q ξ| ≤ ‖q‖ * ‖ξ‖ := abs_real_inner_le_norm q ξ
      _ = 1 := by rw [hq_norm, hξ, mul_one]
  have horth_eq : ∀ w : EuclideanSpace ℝ (Fin d), inner ℝ q w = 0 →
      inner ℝ (gradient J q) w = deriv Ψ (inner ℝ q ξ) * inner ℝ w ξ := by
    intro w hqw
    by_cases hw : w = 0
    · subst hw; simp
    · let u : EuclideanSpace ℝ (Fin d) := (‖w‖)⁻¹ • w
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
      have hqu : inner ℝ q u = 0 := by
        rw [inner_smul_right, hqw, mul_zero]
      let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ Real.cos t • q + Real.sin t • u
      have hγ_sphere : ∀ t : ℝ, γ t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        intro t
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖γ t‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            hq_norm, hu_norm, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left,
            inner_smul_right, starRingEnd_apply, star_trivial, hqu]
          nlinarith [Real.sin_sq_add_cos_sq t]
        nlinarith [norm_nonneg (γ t)]
      have hγ_deriv : HasDerivAt γ u 0 := by
        have h1 : HasDerivAt (fun t ↦ Real.cos t • q) ((-Real.sin 0) • q) 0 :=
          (Real.hasDerivAt_cos 0).smul_const q
        have h2 : HasDerivAt (fun t ↦ Real.sin t • u) ((Real.cos 0) • u) 0 :=
          (Real.hasDerivAt_sin 0).smul_const u
        convert h1.add h2 using 1
        simp
      have hJ_deriv : HasDerivAt (fun t ↦ J (γ t)) (inner ℝ (gradient J q) u) 0 := by
        have hγ0 : γ 0 = q := by simp [γ]
        have hgrad : HasGradientAt J (gradient J q) (γ 0) := by
          rw [hγ0]; exact (hJ q).hasGradientAt
        have hcomp := hgrad.hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
        change HasDerivAt (fun t ↦ J (γ t))
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (gradient J q) u) 0 at hcomp
        simpa [InnerProductSpace.toDual_apply_apply] using hcomp
      have hu_inner : inner ℝ (gradient J q) u = deriv Ψ (inner ℝ q ξ) * inner ℝ u ξ := by
        by_cases hioo : inner ℝ q ξ ∈ Set.Ioo (-1 : ℝ) 1
        · have hnhds_icc : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (inner ℝ q ξ) :=
            Filter.mem_of_superset (Ioo_mem_nhds hioo.1 hioo.2) Set.Ioo_subset_Icc_self
          have hΨ_diff : DifferentiableAt ℝ Ψ (inner ℝ q ξ) :=
            (hΨ.contDiffAt hnhds_icc).differentiableAt (by simp)
          have hφ_deriv : HasDerivAt (fun t ↦ inner ℝ (γ t) ξ) (inner ℝ u ξ) 0 := by
            have heq : (fun t ↦ inner ℝ (γ t) ξ) =
                fun t ↦ Real.cos t * inner ℝ q ξ + Real.sin t * inner ℝ u ξ := by
              ext t
              simp [γ, inner_add_left, inner_smul_left]
            rw [heq]
            convert ((Real.hasDerivAt_cos 0).mul_const (inner ℝ q ξ)).add
              ((Real.hasDerivAt_sin 0).mul_const (inner ℝ u ξ)) using 1
            simp
          have h0 : inner ℝ (γ 0) ξ = inner ℝ q ξ := by simp [γ]
          have hΨ0 : HasDerivAt Ψ (deriv Ψ (inner ℝ q ξ)) (inner ℝ (γ 0) ξ) := by
            rw [h0]
            exact hΨ_diff.hasDerivAt
          have hcomp : HasDerivAt (fun t ↦ Ψ (inner ℝ (γ t) ξ))
              (deriv Ψ (inner ℝ q ξ) * inner ℝ u ξ) 0 :=
            hΨ0.comp 0 hφ_deriv
          have heq_fn : (fun t ↦ J (γ t)) = fun t ↦ Ψ (inner ℝ (γ t) ξ) :=
            funext fun t ↦ hJΨ (γ t) (hγ_sphere t)
          rw [heq_fn] at hJ_deriv
          exact hJ_deriv.unique hcomp
        · have hboundary : (inner ℝ q ξ) ^ 2 = 1 := by
            rcases abs_le.mp hρ_abs with ⟨hlo, hhi⟩
            have hcases : inner ℝ q ξ = -1 ∨ inner ℝ q ξ = 1 := by
              by_contra hne
              push Not at hne
              exact hioo ⟨lt_of_le_of_ne hlo hne.1.symm, lt_of_le_of_ne hhi hne.2⟩
            rcases hcases with h1 | h1 <;> rw [h1] <;> norm_num
          have htp_zero : tangentProj q ξ = 0 := by
            have hsq := norm_sq_tangentProj hq_norm ξ
            rw [hξ, hboundary] at hsq
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
          have huξ : inner ℝ u ξ = 0 := by
            have hξ_eq : ξ = inner ℝ q ξ • q := by
              have hsub : tangentProj q ξ = ξ - inner ℝ q ξ • q := rfl
              rw [htp_zero] at hsub
              exact sub_eq_zero.mp hsub.symm
            rw [hξ_eq, inner_smul_right, inner_eq_zero_symm.mp hqu, mul_zero]
          have heven : ∀ t : ℝ, J (γ (-t)) = J (γ t) := by
            intro t
            rw [hJΨ (γ (-t)) (hγ_sphere (-t)), hJΨ (γ t) (hγ_sphere t)]
            congr 1
            simp [γ, inner_add_left, inner_smul_left, huξ]
          have hzero : inner ℝ (gradient J q) u = 0 := by
            rw [← hJ_deriv.deriv]
            exact deriv_eq_zero_of_even hJ_deriv.differentiableAt heven
          rw [hzero, huξ, mul_zero]
      have hw_eq : w = ‖w‖ • u := by
        simp only [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]
      rw [hw_eq, inner_smul_right, inner_smul_left, starRingEnd_apply, star_trivial, hu_inner]
      ring
  let diff := tangentProj q (gradient J q) - deriv Ψ (inner ℝ q ξ) • tangentProj q ξ
  have hq_diff : inner ℝ q diff = 0 := by
    simp [diff, inner_sub_right, inner_smul_right, inner_self_tangentProj hq_norm]
  have hnorm_diff : inner ℝ diff diff = 0 := by
    have h1 := horth_eq diff hq_diff
    have h2 : inner ℝ (tangentProj q (gradient J q)) diff = inner ℝ (gradient J q) diff := by
      rw [tangentProj_def, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
        hq_diff, mul_zero, sub_zero]
    have h3 : inner ℝ (tangentProj q ξ) diff = inner ℝ diff ξ := by
      rw [tangentProj_def, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
        hq_diff, mul_zero, sub_zero, real_inner_comm]
    calc inner ℝ diff diff
        = inner ℝ (tangentProj q (gradient J q)) diff -
            deriv Ψ (inner ℝ q ξ) * inner ℝ (tangentProj q ξ) diff := by
          simp only [diff, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
      _ = inner ℝ (gradient J q) diff - deriv Ψ (inner ℝ q ξ) * inner ℝ diff ξ := by
          rw [h2, h3]
      _ = 0 := sub_eq_zero.mpr h1
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hnorm_diff)

/-- Spherical drift-derivative identity for the population objective:
`H_d(q) = Ψ_d'(⟨q, ξ_d⟩) (I_d - q qᵀ) ξ_d` for every `q ∈ S^{d-1}`. -/
theorem driftField_eq_deriv_reducedObjective_smul_tangentProj [IsProbabilityMeasure P] [NeZero L]
    (β : ℝ) (v : Fin L → ℝ) (θ : ℝ) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ = 1)
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    {Ψ : ℝ → ℝ} (hΨ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ (Set.Icc (-1) 1))
    (hJΨ : ∀ q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      populationObjective P β (fun ω ↦ tokenMatrix v θ ξ (z ω)) q = Ψ (inner ℝ q ξ))
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    driftField P β (fun ω ↦ tokenMatrix v θ ξ (z ω)) q =
      deriv Ψ (inner ℝ q ξ) • tangentProj q ξ := by
  rw [driftField_def]
  exact tangentProj_gradient_eq_deriv_smul_tangentProj
    ((contDiff_populationObjective β v θ ξ hz).differentiable (by simp)) hΨ hξ hJΨ hq

end SphericalDriftDerivative

end Papers.arxiv_2606_22406
