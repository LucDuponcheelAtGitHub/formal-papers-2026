module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Saxton, Katarzyna Saxton, "Some
   remarks on structured Keyfitz-Kranzer systems", arXiv:2607.28860,
   https://arxiv.org/abs/2607.28860, DOI: https://doi.org/10.1007/s10659-026-10220-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Star
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2607_28860.CharacteristicScaling
public import Papers.arxiv_2607_28860.HypersphericalCoordinates
public import Papers.arxiv_2607_28860.LinearHyperbolic
public import Papers.arxiv_2607_28860.NonlinearityAndRadial
public import Papers.arxiv_2607_28860.PolarDecomposition

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Reduced Keyfitz–Kranzer Systems, Poincaré Classification, and Entropy Pairs

Formalization of Section 2 (lines 299–470) and Section 3.1 (line 507) of Ralph Saxton and
Katarzyna Saxton, *Some remarks on structured Keyfitz-Kranzer systems* (`arXiv:2607.28860`,
`Ohio-finref4.tex`).

## Main declarations

- `IsReducedFlux`, `kkMu_sub_kkLambda_const_along_mu_characteristic`,
  `notMem_kkSigma_along_mu_characteristic`: reduced fluxes (`D_μ μ = 0`) and non-entry into `Σ`.
- `muPolar`, `dirDeriv_comp_polar`, `dirDeriv_polar_lambda_eq_zero`, `dirDeriv_polar_mu_eq_comm2`,
  `dirDeriv_polar_mu_eq_comm1`, `dirDeriv_polar_mu_eq_det`,
  `dirDeriv_kkMu_eq_det_of_isClassicalKKSol`: polar commutator/determinant identities for `D_μ μ`.
- `IsPolarCommutatorZero`, `polar_inv_mul_partial_const_in_r`, `polar_curl_eq_zero`,
  `exists_potential_of_polarCommutator`, `deriv_along_curve_eq_log_K`,
  `polar_classification_case2`, `polar_classification_case1`, `polar_classification_case3`:
  Poincaré classification (`\label{satz}`, `\re{ansatz}`).
- `isReducedFlux_radial`, `isReducedFlux_comp_radialWeighted`, `isReducedFlux_angular`,
  `mem_kkSigma_radial_iff`, `mem_kkUpsilon_radial_iff`, `mem_kkSigma_radialWeighted_iff`,
  `mem_kkUpsilon_radialWeighted_iff`, `mem_kkUpsilon_angular`: converse and spectrum reductions.
- `elasticEntropy`, `hasDerivAt_elasticEntropy`, `entropyPair_conservation`,
  `IsClassicalKKSol.entropyPair_conservation`, `IsClassicalKKSol.radialWeighted_conservation`:
  distinguished entropy and polar entropy–entropy flux pairs.

## Source correspondence

- `Ohio-finref4.tex`, Section 2 (lines 299–470) and Section 3.1
  (line 507): `\re{reduced}`, `\re{Dmu}`, `\re{comm1}`, `\re{comm2}`,
  `\re{ansatz}`, `\re{iden1}`, `\re{a}`, `\re{v}`, `\re{h}`, `\re{chain}`, `\re{rz}`, `\re{test}`.

## Formalization Notes

None for this module (standard `C²`, `0 < r`, `r * ψ_r ≠ 0`, star-convexity, and angular
non-singularity hypotheses made explicit).
-/

@[expose] public section

noncomputable section

open Filter Metric Topology
open scoped ContDiff InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2607_28860

section Helpers

private lemma slice_differentiableAt_prod {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : E × F → G} {a : E} {b : F} (hg : DifferentiableAt ℝ g (a, b)) :
    DifferentiableAt ℝ (fun s ↦ g (s, b)) a ∧ DifferentiableAt ℝ (fun y ↦ g (a, y)) b :=
  ⟨hg.comp a (hasFDerivAt_prodMk_left a b).differentiableAt,
    hg.comp b (hasFDerivAt_prodMk_right a b).differentiableAt⟩

private lemma slice_differentiableAt_st {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    {t x : ℝ} (htx : (t, x) ∈ U) :
    DifferentiableAt ℝ (fun s ↦ F (s, x)) t ∧ DifferentiableAt ℝ (fun y ↦ F (t, y)) x :=
  slice_differentiableAt_prod ((hF.contDiffAt (hU.mem_nhds htx)).differentiableAt two_ne_zero)

private lemma differentiableAt_kkMu {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ v) :
    DifferentiableAt ℝ (kkMu φ) v :=
  (hφ.differentiableAt two_ne_zero).add (differentiableAt_id.inner ℝ
    (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.contDiffAt.comp v
      (hφ.fderiv_right (m := 1) le_rfl)).differentiableAt one_ne_zero))

private lemma eventually_differentiableAt_of_contDiffAt2 {f : ℝ → ℝ} {z : ℝ}
    (hf : ContDiffAt ℝ 2 f z) : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f w :=
  (hf.eventually (by norm_num)).mono fun _ hw ↦ hw.differentiableAt two_ne_zero

private lemma differentiableAt_deriv_of_contDiffAt2 {f : ℝ → ℝ} {z : ℝ}
    (hf : ContDiffAt ℝ 2 f z) : DifferentiableAt ℝ (deriv f) z := by
  have hDf := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [show deriv f = fun w ↦ fderiv ℝ f w 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
  exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp z
    hDf.hasFDerivAt).differentiableAt

private lemma hasDerivAt_comp_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {F : E → ℝ} {γ : ℝ → E} {τ : ℝ} (hF : DifferentiableAt ℝ F (γ τ))
    (hγ : DifferentiableAt ℝ γ τ) :
    HasDerivAt (fun s ↦ F (γ s)) ⟪gradient F (γ τ), deriv γ τ⟫_ℝ τ := by
  have h := hF.hasGradientAt.hasFDerivAt.comp_hasDerivAt τ hγ.hasDerivAt
  rwa [InnerProductSpace.toDual_apply_apply] at h

private lemma hasDerivAt_update_angle {m : ℕ} (ϑ : Fin m → ℝ) (i : Fin m) :
    HasDerivAt (Function.update ϑ i) (Pi.single i (1 : ℝ)) (ϑ i) := by
  rw [hasDerivAt_pi]; intro q; by_cases hqi : q = i
  · subst hqi
    rw [show (fun θ : ℝ ↦ Function.update ϑ q θ q) = id from
      funext fun θ ↦ Function.update_self q θ ϑ, Pi.single_eq_same]
    exact hasDerivAt_id (ϑ q)
  · simp [Function.update_of_ne hqi, Pi.single_eq_of_ne hqi, hasDerivAt_const]

private lemma hasDerivAt_update_pair {m : ℕ} (r : ℝ) (ϑ : Fin m → ℝ) (i : Fin m) :
    HasDerivAt (fun θ : ℝ ↦ (r, Function.update ϑ i θ)) ((0 : ℝ), Pi.single i (1 : ℝ)) (ϑ i) :=
  (hasDerivAt_const (ϑ i) r).prodMk (hasDerivAt_update_angle ϑ i)

private lemma deriv_polar_fst_eq_fderiv {m : ℕ} {g : ℝ × (Fin m → ℝ) → ℝ} {r : ℝ}
    {ϑ : Fin m → ℝ} (hg : DifferentiableAt ℝ g (r, ϑ)) :
    deriv (fun s ↦ g (s, ϑ)) r = fderiv ℝ g (r, ϑ) (1, 0) :=
  (TauCeti.hasDerivAt_slice_left hg).deriv

private lemma deriv_polar_angle_eq_fderiv {m : ℕ} {g : ℝ × (Fin m → ℝ) → ℝ} {r : ℝ}
    {ϑ : Fin m → ℝ} (hg : DifferentiableAt ℝ g (r, ϑ)) (i : Fin m) :
    deriv (fun θ ↦ g (r, Function.update ϑ i θ)) (ϑ i) =
      fderiv ℝ g (r, ϑ) (0, Pi.single i 1) := by
  have hpt : (r, Function.update ϑ i (ϑ i)) = (r, ϑ) := by simp
  have h := (hpt ▸ hg).hasFDerivAt.comp_hasDerivAt (ϑ i) (hasDerivAt_update_pair r ϑ i)
  rw [Function.update_eq_self] at h; exact h.deriv

private lemma deriv_angle_eq_fderiv {m : ℕ} {h : (Fin m → ℝ) → ℝ} {ϑ : Fin m → ℝ}
    (hh : DifferentiableAt ℝ h ϑ) (i : Fin m) :
    deriv (fun θ ↦ h (Function.update ϑ i θ)) (ϑ i) = fderiv ℝ h ϑ (Pi.single i 1) := by
  have hpt : Function.update ϑ i (ϑ i) = ϑ := Function.update_eq_self i ϑ
  have hd := (hpt ▸ hh).hasFDerivAt.comp_hasDerivAt (ϑ i) (hasDerivAt_update_angle ϑ i)
  rw [Function.update_eq_self] at hd; exact hd.deriv

private lemma deriv_pi_apply' {m : ℕ} {f : ℝ → (Fin m → ℝ)} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin m) : deriv f x i = deriv (fun t ↦ f t i) x :=
  ((hasDerivAt_pi.mp hf.hasDerivAt) i).deriv.symm

private lemma hasDerivAt_comp_polar {m : ℕ} {g : ℝ × (Fin m → ℝ) → ℝ} {a : ℝ} {b : Fin m → ℝ}
    (hg : DifferentiableAt ℝ g (a, b)) {f₁ : ℝ → ℝ} {f₂ : ℝ → (Fin m → ℝ)} {τ : ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ τ) (hf₂ : DifferentiableAt ℝ f₂ τ)
    (h1 : f₁ τ = a) (h2 : f₂ τ = b) :
    HasDerivAt (fun s ↦ g (f₁ s, f₂ s)) (deriv (fun s ↦ g (s, b)) a * deriv f₁ τ +
      ∑ i : Fin m, deriv (fun θ ↦ g (a, Function.update b i θ)) (b i) *
        deriv (fun s ↦ f₂ s i) τ) τ := by
  refine ((h1 ▸ h2 ▸ hg).hasFDerivAt.comp_hasDerivAt τ
    (hf₁.hasDerivAt.prodMk hf₂.hasDerivAt)).congr_deriv ?_
  have hvec : (deriv f₁ τ, deriv f₂ τ) = deriv f₁ τ • ((1 : ℝ), (0 : Fin m → ℝ)) +
      ∑ i : Fin m, deriv (fun s ↦ f₂ s i) τ • ((0 : ℝ), Pi.single i (1 : ℝ)) := by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, deriv_pi_apply' hf₂, Pi.single_apply]
  rw [hvec, map_add, map_sum, map_smul, h1, h2, deriv_polar_fst_eq_fderiv hg, smul_eq_mul,
    mul_comm (deriv f₁ τ)]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, deriv_polar_angle_eq_fderiv hg i, smul_eq_mul, mul_comm]

private lemma contDiff2_diffAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {U : Set E} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 2 g U) {p : E} (hp : p ∈ U) : DifferentiableAt ℝ g p :=
  (hg.contDiffAt (hU.mem_nhds hp)).differentiableAt two_ne_zero

private lemma contDiff2_fderiv_diffAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {U : Set E} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 2 g U) {p : E} (hp : p ∈ U) : DifferentiableAt ℝ (fderiv ℝ g) p :=
  ((hg.contDiffAt (hU.mem_nhds hp)).hasFDerivAt_fderiv le_rfl).differentiableAt

private lemma hasDerivAt_fderiv_angle {m : ℕ} {ψ : ℝ × (Fin m → ℝ) → ℝ}
    {W : Set (ℝ × (Fin m → ℝ))} (hW : IsOpen W) (hψ : ContDiffOn ℝ 2 ψ W)
    {r : ℝ} {ϑ : Fin m → ℝ} (hrϑ : (r, ϑ) ∈ W) (i : Fin m) (w : ℝ × (Fin m → ℝ)) :
    HasDerivAt (fun θ ↦ fderiv ℝ ψ (r, Function.update ϑ i θ) w)
      (fderiv ℝ (fderiv ℝ ψ) (r, ϑ) (0, Pi.single i 1) w) (ϑ i) := by
  have hpt : (r, Function.update ϑ i (ϑ i)) = (r, ϑ) := by simp
  have hDf : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) (r, ϑ))
      (r, Function.update ϑ i (ϑ i)) := hpt ▸ (contDiff2_fderiv_diffAt hW hψ hrϑ).hasFDerivAt
  simpa [Function.comp_def, Function.update_eq_self] using
    (((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp _ hDf).comp_hasDerivAt (ϑ i)
      (hasDerivAt_update_pair r ϑ i))

private lemma hasDerivAt_r_mul_ψr {m : ℕ} {ψ : ℝ × (Fin m → ℝ) → ℝ}
    {W : Set (ℝ × (Fin m → ℝ))} (hW : IsOpen W) (hψ : ContDiffOn ℝ 2 ψ W)
    {r : ℝ} {ϑ : Fin m → ℝ} (hrϑ : (r, ϑ) ∈ W) :
    HasDerivAt (fun s ↦ s * deriv (fun τ ↦ ψ (τ, ϑ)) s)
      (fderiv ℝ ψ (r, ϑ) (1, 0) + r * fderiv ℝ (fderiv ℝ ψ) (r, ϑ) (1, 0) (1, 0)) r := by
  have hev : (fun s ↦ s * deriv (fun τ ↦ ψ (τ, ϑ)) s) =ᶠ[𝓝 r]
      fun s ↦ s * fderiv ℝ ψ (s, ϑ) (1, 0) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
      (hW.mem_nhds hrϑ)] with s hs
    exact congrArg (s * ·) (deriv_polar_fst_eq_fderiv (contDiff2_diffAt hW hψ hs))
  have hd := (hasDerivAt_id r).fun_mul (TauCeti.hasDerivAt_fderiv_apply_fst
    (contDiff2_fderiv_diffAt hW hψ hrϑ) (1, 0))
  rw [one_mul] at hd; exact hd.congr_of_eventuallyEq hev

private lemma hasDerivAt_angle_r_mul_ψr {m : ℕ} {ψ : ℝ × (Fin m → ℝ) → ℝ}
    {W : Set (ℝ × (Fin m → ℝ))} (hW : IsOpen W) (hψ : ContDiffOn ℝ 2 ψ W)
    {r : ℝ} {ϑ : Fin m → ℝ} (hrϑ : (r, ϑ) ∈ W) (i : Fin m) :
    HasDerivAt (fun θ ↦ r * deriv (fun s ↦ ψ (s, Function.update ϑ i θ)) r)
      (r * fderiv ℝ (fderiv ℝ ψ) (r, ϑ) (0, Pi.single i 1) (1, 0)) (ϑ i) := by
  have hev : (fun θ ↦ r * deriv (fun s ↦ ψ (s, Function.update ϑ i θ)) r) =ᶠ[𝓝 (ϑ i)]
      fun θ ↦ r * fderiv ℝ ψ (r, Function.update ϑ i θ) (1, 0) := by
    filter_upwards [(hasDerivAt_update_pair r ϑ i).continuousAt.preimage_mem_nhds
      (by simpa [Function.update_eq_self] using hW.mem_nhds hrϑ)] with θ hθ
    exact congrArg (r * ·) (deriv_polar_fst_eq_fderiv (contDiff2_diffAt hW hψ hθ))
  exact ((hasDerivAt_fderiv_angle hW hψ hrϑ i (1, 0)).const_mul r).congr_of_eventuallyEq hev

private lemma hasDerivAt_r_ψθ {m : ℕ} {ψ : ℝ × (Fin m → ℝ) → ℝ}
    {W : Set (ℝ × (Fin m → ℝ))} (hW : IsOpen W) (hψ : ContDiffOn ℝ 2 ψ W)
    {r : ℝ} {ϑ : Fin m → ℝ} (hrϑ : (r, ϑ) ∈ W) (i : Fin m) :
    HasDerivAt (fun s ↦ deriv (fun θ ↦ ψ (s, Function.update ϑ i θ)) (ϑ i))
      (fderiv ℝ (fderiv ℝ ψ) (r, ϑ) (1, 0) (0, Pi.single i 1)) r := by
  have hev : (fun s ↦ deriv (fun θ ↦ ψ (s, Function.update ϑ i θ)) (ϑ i)) =ᶠ[𝓝 r]
      fun s ↦ fderiv ℝ ψ (s, ϑ) (0, Pi.single i 1) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
      (hW.mem_nhds hrϑ)] with s hs
    exact deriv_polar_angle_eq_fderiv (contDiff2_diffAt hW hψ hs) i
  exact (TauCeti.hasDerivAt_fderiv_apply_fst
    (contDiff2_fderiv_diffAt hW hψ hrϑ) (0, Pi.single i 1)).congr_of_eventuallyEq hev

private lemma const_on_convex_of_hasDerivWithinAt_zero {F : ℝ → ℝ} {J : Set ℝ} (hJ : Convex ℝ J)
    (hF : ∀ s ∈ J, HasDerivWithinAt F 0 J s) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ J) (hs₂ : s₂ ∈ J) :
    F s₁ = F s₂ := by
  have hle :=
    hJ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hF (fun _ _ ↦ by simp) hs₂ hs₁
  simpa [sub_eq_zero] using norm_le_zero_iff.mp (hle.trans_eq (zero_mul _))

private lemma starConvex_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {ϑ₀ ϑ : E} (hΩ : StarConvex ℝ ϑ₀ Ω) (hϑ : ϑ ∈ Ω) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : (1 - s) • ϑ₀ + s • ϑ ∈ Ω ∧
      DifferentiableAt ℝ (fun τ : ℝ ↦ (1 - τ) • ϑ₀ + τ • ϑ) s :=
  ⟨hΩ hϑ (by linarith [hs.2]) hs.1 (by ring),
    (((hasDerivAt_id s).const_sub 1).smul_const ϑ₀ |>.add
      ((hasDerivAt_id s).smul_const ϑ)).differentiableAt⟩

private lemma dirDeriv_kkMu_eq_zero_of_eq_zero {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {t x : ℝ} (h0 : u (t, x) = 0)
    (hφ : ContDiffAt ℝ 2 φ (u (t, x))) (hut : DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (hux : DifferentiableAt ℝ (fun y ↦ u (t, y)) x)
    (hKK : deriv (fun s ↦ u (s, x)) t + deriv (fun y ↦ φ (u (t, y)) • u (t, y)) x = 0) :
    dirDeriv (fun p ↦ kkMu φ (u p)) (fun p ↦ kkMu φ (u p)) t x = 0 := by
  have hμ_diff := differentiableAt_kkMu hφ
  have hflux : deriv (fun y ↦ φ (u (t, y)) • u (t, y)) x =
      deriv (fun y ↦ φ (u (t, y))) x • u (t, x) + φ (u (t, x)) • deriv (fun y ↦ u (t, y)) x :=
    (((hφ.differentiableAt two_ne_zero).comp x hux).hasDerivAt.fun_smul
      hux.hasDerivAt).deriv.trans (add_comm _ _)
  rw [hflux, h0, smul_zero, zero_add] at hKK
  rw [dirDeriv_apply, (hasDerivAt_comp_gradient hμ_diff hut).deriv,
    (hasDerivAt_comp_gradient hμ_diff hux).deriv, h0, kkMu_zero, ← real_inner_smul_right,
    ← inner_add_right, hKK, inner_zero_right]

private lemma dirDeriv_comp_eq_zero {c z : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {t x : ℝ}
    (hg : DifferentiableAt ℝ g (z (t, x))) (hzt : DifferentiableAt ℝ (fun s ↦ z (s, x)) t)
    (hzx : DifferentiableAt ℝ (fun y ↦ z (t, y)) x)
    (hev_t : (fun s ↦ c (s, x)) =ᶠ[𝓝 t] fun s ↦ g (z (s, x)))
    (hev_x : (fun y ↦ c (t, y)) =ᶠ[𝓝 x] fun y ↦ g (z (t, y)))
    (hDz : dirDeriv c z t x = 0) : dirDeriv c c t x = 0 := by
  have hgt : deriv (fun s ↦ g (z (s, x))) t = deriv g (z (t, x)) * deriv (fun s ↦ z (s, x)) t :=
    (hg.hasDerivAt.comp t hzt.hasDerivAt).deriv
  have hgx : deriv (fun y ↦ g (z (t, y))) x = deriv g (z (t, x)) * deriv (fun y ↦ z (t, y)) x :=
    (hg.hasDerivAt.comp x hzx.hasDerivAt).deriv
  rw [dirDeriv_apply] at hDz ⊢; rw [hev_t.deriv_eq, hev_x.deriv_eq, hgt, hgx]
  linear_combination deriv g (z (t, x)) * hDz

private lemma contDiffAt_radialWeighted_norm {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) (hK : ContDiffAt ℝ 2 K (‖u‖⁻¹ • u)) :
    ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ * K (‖y‖⁻¹ • y)) u :=
  have hnorm : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) u :=
    (contDiffAt_id.norm ℝ hu).of_le le_top
  hnorm.mul (ContDiffAt.comp (g := K) (f := fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹ • y) u hK
    ((hnorm.inv (norm_ne_zero_iff.mpr hu)).smul contDiffAt_id))

private lemma norm_smul_inv_smul_self {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    ‖u‖ • (‖u‖⁻¹ • u) = u := by
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]

private lemma smul_unitVec_norm_and_dir {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    ‖s • (‖u‖⁻¹ • u)‖ = s ∧ ‖s • (‖u‖⁻¹ • u)‖⁻¹ • (s • (‖u‖⁻¹ • u)) = ‖u‖⁻¹ • u := by
  have hΘ : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hsm : ‖s • (‖u‖⁻¹ • u)‖ = s := by rw [norm_smul, Real.norm_of_nonneg hs.le, hΘ, mul_one]
  refine ⟨hsm, ?_⟩; rw [hsm, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

private lemma deriv_comp_mul_const {g : ℝ → ℝ} {r c : ℝ} (hg : DifferentiableAt ℝ g (r * c)) :
    deriv (fun s ↦ g (s * c)) r = deriv g (r * c) * c := by
  simpa [Function.comp_def, mul_one] using
    (hg.hasDerivAt.comp r ((hasDerivAt_id r).mul_const c)).deriv

private lemma deriv_comp_angle_mul_const {m : ℕ} {g : ℝ → ℝ} {K : (Fin m → ℝ) → ℝ} {r : ℝ}
    {ϑ : Fin m → ℝ} {i : Fin m} (hK : DifferentiableAt ℝ K ϑ)
    (hg : DifferentiableAt ℝ g (r * K ϑ)) :
    deriv (fun θ ↦ g (r * K (Function.update ϑ i θ))) (ϑ i) =
      deriv g (r * K ϑ) * (r * deriv (fun θ ↦ K (Function.update ϑ i θ)) (ϑ i)) := by
  have hpt : Function.update ϑ i (ϑ i) = ϑ := Function.update_eq_self i ϑ
  have hKθ : HasDerivAt (fun θ ↦ K (Function.update ϑ i θ))
      (deriv (fun θ ↦ K (Function.update ϑ i θ)) (ϑ i)) (ϑ i) := by
    rw [deriv_angle_eq_fderiv hK i]
    have hd := (hpt ▸ hK).hasFDerivAt.comp_hasDerivAt (ϑ i) (hasDerivAt_update_angle ϑ i)
    rwa [Function.update_eq_self] at hd
  have hc := ((hpt ▸ hg).hasDerivAt.comp (ϑ i) (hKθ.const_mul r)).deriv
  rwa [Function.update_eq_self] at hc

private lemma eventuallyEq_log_mul_abs_exp {m : ℕ} {rC : ℝ → ℝ} {ϑC : ℝ → Fin m → ℝ}
    {h : (Fin m → ℝ) → ℝ} {s : ℝ} (hr_pos : 0 < rC s) (hrC : ContinuousAt rC s) :
    (fun τ ↦ Real.log (rC τ * |Real.exp (h (ϑC τ))|)) =ᶠ[𝓝 s]
      fun τ ↦ Real.log (rC τ) + h (ϑC τ) := by
  filter_upwards [hrC.eventually (lt_mem_nhds hr_pos)] with τ hτ
  rw [abs_of_pos (Real.exp_pos _), Real.log_mul hτ.ne' (Real.exp_pos _).ne', Real.log_exp]

private lemma second_deriv_mul_id {f : ℝ → ℝ} {r : ℝ} (hf : ContDiffAt ℝ 2 f r) :
    deriv (deriv (fun s ↦ s * f s)) r = 2 * deriv f r + r * deriv (deriv f) r := by
  have hev_f1 := eventually_differentiableAt_of_contDiffAt2 hf
  have hev_d : (fun s ↦ deriv (fun τ ↦ τ * f τ) s) =ᶠ[𝓝 r] fun s ↦ f s + s * deriv f s := by
    filter_upwards [hev_f1] with s hs
    simpa [one_mul] using ((hasDerivAt_id s).fun_mul hs.hasDerivAt).deriv
  have hd : deriv (fun s ↦ f s + s * deriv f s) r =
      deriv f r + (1 * deriv f r + r * deriv (deriv f) r) := by
    simpa only [id_eq] using ((hev_f1.self_of_nhds.hasDerivAt).fun_add
      ((hasDerivAt_id r).fun_mul (differentiableAt_deriv_of_contDiffAt2 hf).hasDerivAt)).deriv
  rw [hev_d.deriv_eq, hd]; ring

end Helpers

section ReducedFluxAndNonEntry

/-- A constitutive flux `φ : ℝⁿ → ℝ` is *reduced* (`\re{reduced}`) if every `C²` classical
Keyfitz–Kranzer solution `u` on an open spacetime domain `U` satisfies `D_μ μ = 0` on `U`. -/
def IsReducedFlux {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ (U : Set (ℝ × ℝ)) (u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)),
    IsOpen U → ContDiffOn ℝ 2 u U → (∀ p ∈ U, ContDiffAt ℝ 2 φ (u p)) → IsClassicalKKSol φ u U →
    ∀ p ∈ U, dirDeriv (fun q ↦ kkMu φ (u q)) (fun q ↦ kkMu φ (u q)) p.1 p.2 = 0

theorem isReducedFlux_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsReducedFlux φ = ∀ (U : Set (ℝ × ℝ)) (u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)),
      IsOpen U → ContDiffOn ℝ 2 u U → (∀ p ∈ U, ContDiffAt ℝ 2 φ (u p)) →
      IsClassicalKKSol φ u U →
      ∀ p ∈ U, dirDeriv (fun q ↦ kkMu φ (u q)) (fun q ↦ kkMu φ (u q)) p.1 p.2 = 0 := rfl

@[simp, grind =]
theorem isReducedFlux_iff {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsReducedFlux φ ↔ ∀ (U : Set (ℝ × ℝ)) (u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)),
      IsOpen U → ContDiffOn ℝ 2 u U → (∀ p ∈ U, ContDiffAt ℝ 2 φ (u p)) →
      IsClassicalKKSol φ u U →
      ∀ p ∈ U, dirDeriv (fun q ↦ kkMu φ (u q)) (fun q ↦ kkMu φ (u q)) p.1 p.2 = 0 := Iff.rfl

/-- For a reduced solution, `D_μ (μ - λ) = 0` follows from `D_μ μ = 0` and `D_μ λ = 0`. -/
theorem dirDeriv_kkMu_sub_kkLambda_eq_zero {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {t x : ℝ} (hφ : ContDiffAt ℝ 2 φ (u (t, x)))
    (hut : DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (hux : DifferentiableAt ℝ (fun y ↦ u (t, y)) x)
    (hKK : deriv (fun s ↦ u (s, x)) t + deriv (fun y ↦ φ (u (t, y)) • u (t, y)) x = 0)
    (hred : dirDeriv (fun q ↦ kkMu φ (u q)) (fun q ↦ kkMu φ (u q)) t x = 0) :
    dirDeriv (fun q ↦ kkMu φ (u q)) (fun q ↦ kkMu φ (u q) - kkLambda φ (u q)) t x = 0 := by
  have hφ_diff := hφ.differentiableAt two_ne_zero; have hμ_diff := differentiableAt_kkMu hφ
  have hDlam := dirDeriv_eigenvalueMu_eq_zero hφ_diff hut hux hKK
  have hμt : DifferentiableAt ℝ (fun s ↦ kkMu φ (u (s, x))) t :=
    hμ_diff.comp (f := fun s ↦ u (s, x)) t hut
  have hlamt : DifferentiableAt ℝ (fun s ↦ kkLambda φ (u (s, x))) t :=
    hφ_diff.comp (f := fun s ↦ u (s, x)) t hut
  have hμx : DifferentiableAt ℝ (fun y ↦ kkMu φ (u (t, y))) x :=
    hμ_diff.comp (f := fun y ↦ u (t, y)) x hux
  have hlamx : DifferentiableAt ℝ (fun y ↦ kkLambda φ (u (t, y))) x :=
    hφ_diff.comp (f := fun y ↦ u (t, y)) x hux
  rw [dirDeriv_apply, deriv_fun_sub hμt hlamt, deriv_fun_sub hμx hlamx]
  rw [dirDeriv_apply] at hred hDlam; linarith

/-- For a reduced flux `φ`, every `C²` classical solution satisfies `D_μ (μ - λ) = 0`. -/
theorem IsReducedFlux.dirDeriv_kkMu_sub_kkLambda_eq_zero {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hred : IsReducedFlux φ) {U : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 φ (u p)) (hsol : IsClassicalKKSol φ u U)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    dirDeriv (fun q ↦ kkMu φ (u q)) (fun q ↦ kkMu φ (u q) - kkLambda φ (u q)) p.1 p.2 = 0 := by
  obtain ⟨hut, hux⟩ := slice_differentiableAt_st hU hu hp
  exact Papers.arxiv_2607_28860.dirDeriv_kkMu_sub_kkLambda_eq_zero (hφ p hp) hut hux
    (hsol.pde_eq_zero hp) (hred U u hU hu hφ hsol p hp)

/-- Along any `C¹` `μ`-characteristic curve `γ` on a convex interval `I` for a reduced solution,
`μ - λ` is constant. -/
theorem kkMu_sub_kkLambda_const_along_mu_characteristic {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hred : IsReducedFlux φ) {U : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 φ (u p)) (hsol : IsClassicalKKSol φ u U)
    {γ : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I) (hmem : ∀ t ∈ I, (t, γ t) ∈ U)
    (hγ : ∀ t ∈ I, HasDerivAt γ (kkMu φ (u (t, γ t))) t) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I)
    (ht₂ : t₂ ∈ I) :
    kkMu φ (u (t₁, γ t₁)) - kkLambda φ (u (t₁, γ t₁)) =
      kkMu φ (u (t₂, γ t₂)) - kkLambda φ (u (t₂, γ t₂)) := by
  refine const_along_characteristic (c := fun q ↦ kkMu φ (u q))
    (f := fun q ↦ kkMu φ (u q) - kkLambda φ (u q)) hI (fun t ht ↦ ?_) hγ
    (fun t ht ↦ hred.dirDeriv_kkMu_sub_kkLambda_eq_zero hU hu hφ hsol (hmem t ht)) ht₁ ht₂
  have hu_at := contDiff2_diffAt hU hu (hmem t ht); have hφ_at := hφ (t, γ t) (hmem t ht)
  exact (differentiableAt_kkMu hφ_at).comp _ hu_at |>.sub
    ((hφ_at.differentiableAt two_ne_zero).comp _ hu_at)

/-- Along a `μ`-characteristic curve of a reduced solution, membership in `Σ` is invariant. -/
theorem mem_kkSigma_iff_along_mu_characteristic {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hred : IsReducedFlux φ) {U : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 φ (u p)) (hsol : IsClassicalKKSol φ u U)
    {γ : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I) (hmem : ∀ t ∈ I, (t, γ t) ∈ U)
    (hγ : ∀ t ∈ I, HasDerivAt γ (kkMu φ (u (t, γ t))) t) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I)
    (ht₂ : t₂ ∈ I) : u (t₁, γ t₁) ∈ kkSigma φ ↔ u (t₂, γ t₂) ∈ kkSigma φ := by
  have heq :=
    kkMu_sub_kkLambda_const_along_mu_characteristic hred hU hu hφ hsol hI hmem hγ ht₁ ht₂
  simp only [← kkMu_eq_kkLambda_iff]; rw [← sub_eq_zero, heq, sub_eq_zero]

/-- In a reduced system, a `μ`-characteristic starting outside `Σ` at `t = 0` cannot enter
`Σ`. -/
theorem notMem_kkSigma_along_mu_characteristic {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hred : IsReducedFlux φ) {U : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 φ (u p)) (hsol : IsClassicalKKSol φ u U)
    {γ : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hmem : ∀ t ∈ I, (t, γ t) ∈ U)
    (hγ : ∀ t ∈ I, HasDerivAt γ (kkMu φ (u (t, γ t))) t) (hinit : u (0, γ 0) ∉ kkSigma φ)
    {t : ℝ} (ht : t ∈ I) : u (t, γ t) ∉ kkSigma φ := by
  rw [mem_kkSigma_iff_along_mu_characteristic hred hU hu hφ hsol hI hmem hγ ht h0]; exact hinit

end ReducedFluxAndNonEntry

section PolarDeterminantCommutator

/-- Polar nonlinear eigenvalue $\mu(r, \vartheta) = \psi(r, \vartheta) + r \psi_r(r, \vartheta)$
associated with $\psi : \mathbb{R} \times \mathbb{R}^m \to \mathbb{R}$. -/
def muPolar {m : ℕ} (ψ : ℝ × (Fin m → ℝ) → ℝ) (p : ℝ × (Fin m → ℝ)) : ℝ :=
  ψ p + p.1 * deriv (fun s ↦ ψ (s, p.2)) p.1

theorem muPolar_def {m : ℕ} (ψ : ℝ × (Fin m → ℝ) → ℝ) :
    muPolar ψ = fun p ↦ ψ p + p.1 * deriv (fun s ↦ ψ (s, p.2)) p.1 := rfl

@[simp, grind =]
theorem muPolar_apply {m : ℕ} (ψ : ℝ × (Fin m → ℝ) → ℝ) (p : ℝ × (Fin m → ℝ)) :
    muPolar ψ p = ψ p + p.1 * deriv (fun s ↦ ψ (s, p.2)) p.1 := rfl

private lemma muPolar_contDiffOn {m : ℕ} {ψ : ℝ × (Fin m → ℝ) → ℝ}
    {W : Set (ℝ × (Fin m → ℝ))} (hW : IsOpen W) (hψ : ContDiffOn ℝ 2 ψ W) :
    ContDiffOn ℝ 1 (muPolar ψ) W :=
  ((hψ.of_le one_le_two).add (contDiff_fst.contDiffOn.mul
    ((hψ.fderiv_of_isOpen hW le_rfl).clm_apply contDiffOn_const))).congr fun p hp ↦ by
    rw [muPolar_apply, deriv_polar_fst_eq_fderiv (contDiff2_diffAt hW hψ hp)]

private lemma deriv_muPolar_slices {m : ℕ} {ψ : ℝ × (Fin m → ℝ) → ℝ}
    {W : Set (ℝ × (Fin m → ℝ))} (hW : IsOpen W) (hψ : ContDiffOn ℝ 2 ψ W)
    {r : ℝ} {ϑ : Fin m → ℝ} (hrϑ : (r, ϑ) ∈ W) (i : Fin m) :
    deriv (fun s ↦ muPolar ψ (s, ϑ)) r =
        deriv (fun s ↦ ψ (s, ϑ)) r + deriv (fun s ↦ s * deriv (fun τ ↦ ψ (τ, ϑ)) s) r ∧
      deriv (fun θ ↦ muPolar ψ (r, Function.update ϑ i θ)) (ϑ i) =
        deriv (fun θ ↦ ψ (r, Function.update ϑ i θ)) (ϑ i) +
          deriv (fun θ ↦ r * deriv (fun s ↦ ψ (s, Function.update ϑ i θ)) r) (ϑ i) := by
  have hψ_at := contDiff2_diffAt hW hψ hrϑ
  have hpt : (r, Function.update ϑ i (ϑ i)) = (r, ϑ) := by simp
  have hθ : DifferentiableAt ℝ (fun θ ↦ ψ (r, Function.update ϑ i θ)) (ϑ i) :=
    (hpt ▸ hψ_at).comp (ϑ i) (hasDerivAt_update_pair r ϑ i).differentiableAt
  exact ⟨deriv_add (slice_differentiableAt_prod hψ_at).1
      (hasDerivAt_r_mul_ψr hW hψ hrϑ).differentiableAt,
    deriv_add hθ (hasDerivAt_angle_r_mul_ψr hW hψ hrϑ i).differentiableAt⟩

/-- Chain rule for directional characteristic derivatives in polar coordinates `(r, ϑ)`. -/
theorem dirDeriv_comp_polar {m : ℕ} (c : ℝ × ℝ → ℝ) {g : ℝ × (Fin m → ℝ) → ℝ}
    {r : ℝ × ℝ → ℝ} {ϑ : ℝ × ℝ → (Fin m → ℝ)} {t x : ℝ}
    (hg : DifferentiableAt ℝ g (r (t, x), ϑ (t, x)))
    (hrt : DifferentiableAt ℝ (fun s ↦ r (s, x)) t)
    (hrx : DifferentiableAt ℝ (fun y ↦ r (t, y)) x)
    (hϑt : DifferentiableAt ℝ (fun s ↦ ϑ (s, x)) t)
    (hϑx : DifferentiableAt ℝ (fun y ↦ ϑ (t, y)) x) :
    dirDeriv c (fun p ↦ g (r p, ϑ p)) t x =
      deriv (fun s ↦ g (s, ϑ (t, x))) (r (t, x)) * dirDeriv c r t x +
        ∑ i : Fin m,
          deriv (fun θ ↦ g (r (t, x), Function.update (ϑ (t, x)) i θ)) (ϑ (t, x) i) *
            dirDeriv c (fun p ↦ ϑ p i) t x := by
  have ht := (hasDerivAt_comp_polar hg hrt hϑt rfl rfl).deriv
  have hx := (hasDerivAt_comp_polar hg hrx hϑx rfl rfl).deriv
  rw [dirDeriv_apply]
  change deriv (fun s ↦ g (r (s, x), ϑ (s, x))) t +
      c (t, x) * deriv (fun y ↦ g (r (t, y), ϑ (t, y))) x = _
  rw [ht, hx]; simp only [dirDeriv_apply, mul_add, Finset.mul_sum]
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  congr 1; · ring
  · exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma dirDeriv_polar_coords {m : ℕ} {ψ : ℝ × (Fin m → ℝ) → ℝ}
    {r : ℝ × ℝ → ℝ} {ϑ : ℝ × ℝ → (Fin m → ℝ)} {t x : ℝ}
    (hψ : DifferentiableAt ℝ ψ (r (t, x), ϑ (t, x)))
    (hrx : DifferentiableAt ℝ (fun y ↦ r (t, y)) x)
    (hϑx : DifferentiableAt ℝ (fun y ↦ ϑ (t, y)) x)
    (hKKa : deriv (fun s ↦ r (s, x)) t + deriv (fun y ↦ ψ (r (t, y), ϑ (t, y)) * r (t, y)) x = 0)
    (hRpolar : ∀ i : Fin m, dirDeriv (fun p ↦ ψ (r p, ϑ p)) (fun p ↦ ϑ p i) t x = 0) :
    dirDeriv (fun p ↦ muPolar ψ (r p, ϑ p)) r t x = -r (t, x) * ∑ i : Fin m,
        deriv (fun θ ↦ ψ (r (t, x), Function.update (ϑ (t, x)) i θ)) (ϑ (t, x) i) *
          deriv (fun y ↦ ϑ (t, y) i) x ∧
      ∀ i : Fin m, dirDeriv (fun p ↦ muPolar ψ (r p, ϑ p)) (fun p ↦ ϑ p i) t x =
        r (t, x) * deriv (fun s ↦ ψ (s, ϑ (t, x))) (r (t, x)) * deriv (fun y ↦ ϑ (t, y) i) x := by
  have hψx := hasDerivAt_comp_polar hψ hrx hϑx rfl rfl
  rw [deriv_fun_mul hψx.differentiableAt hrx, hψx.deriv] at hKKa
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [dirDeriv_apply, muPolar_apply]; dsimp only; linarith
  · have hi := hRpolar i; rw [dirDeriv_apply] at hi ⊢; rw [muPolar_apply]; dsimp only; linarith

/-- Polar invariance `D_μ λ = 0` derived from `r_t + (ψ r)_x = 0` and `D_ψ ϑ_i = 0`. -/
theorem dirDeriv_polar_lambda_eq_zero {m : ℕ} {ψ : ℝ × (Fin m → ℝ) → ℝ}
    {r : ℝ × ℝ → ℝ} {ϑ : ℝ × ℝ → (Fin m → ℝ)} {t x : ℝ}
    (hψ : DifferentiableAt ℝ ψ (r (t, x), ϑ (t, x)))
    (hrt : DifferentiableAt ℝ (fun s ↦ r (s, x)) t)
    (hrx : DifferentiableAt ℝ (fun y ↦ r (t, y)) x)
    (hϑt : DifferentiableAt ℝ (fun s ↦ ϑ (s, x)) t)
    (hϑx : DifferentiableAt ℝ (fun y ↦ ϑ (t, y)) x)
    (hKKa : deriv (fun s ↦ r (s, x)) t + deriv (fun y ↦ ψ (r (t, y), ϑ (t, y)) * r (t, y)) x = 0)
    (hRpolar : ∀ i : Fin m, dirDeriv (fun p ↦ ψ (r p, ϑ p)) (fun p ↦ ϑ p i) t x = 0) :
    dirDeriv (fun p ↦ muPolar ψ (r p, ϑ p)) (fun p ↦ ψ (r p, ϑ p)) t x = 0 := by
  obtain ⟨hDr, hDϑ⟩ := dirDeriv_polar_coords hψ hrx hϑx hKKa hRpolar
  rw [dirDeriv_comp_polar _ hψ hrt hrx hϑt hϑx, hDr]
  simp_rw [hDϑ, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ ↦ by ring

/-- Second commutator identity for `D_μ μ` (`\re{comm2}`). -/
theorem dirDeriv_polar_mu_eq_comm2 {m : ℕ} {ψ : ℝ × (Fin m → ℝ) → ℝ}
    {W : Set (ℝ × (Fin m → ℝ))} (hW : IsOpen W) (hψ : ContDiffOn ℝ 2 ψ W)
    {r : ℝ × ℝ → ℝ} {ϑ : ℝ × ℝ → (Fin m → ℝ)} {t x : ℝ} (hrϑ : (r (t, x), ϑ (t, x)) ∈ W)
    (hrt : DifferentiableAt ℝ (fun s ↦ r (s, x)) t)
    (hrx : DifferentiableAt ℝ (fun y ↦ r (t, y)) x)
    (hϑt : DifferentiableAt ℝ (fun s ↦ ϑ (s, x)) t)
    (hϑx : DifferentiableAt ℝ (fun y ↦ ϑ (t, y)) x)
    (hKKa : deriv (fun s ↦ r (s, x)) t + deriv (fun y ↦ ψ (r (t, y), ϑ (t, y)) * r (t, y)) x = 0)
    (hRpolar : ∀ i : Fin m, dirDeriv (fun p ↦ ψ (r p, ϑ p)) (fun p ↦ ϑ p i) t x = 0) :
    dirDeriv (fun p ↦ muPolar ψ (r p, ϑ p)) (fun p ↦ muPolar ψ (r p, ϑ p)) t x =
      r (t, x) * ∑ i : Fin m, deriv (fun y ↦ ϑ (t, y) i) x *
        (deriv (fun s ↦ ψ (s, ϑ (t, x))) (r (t, x)) *
           deriv (fun θ ↦ muPolar ψ (r (t, x), Function.update (ϑ (t, x)) i θ)) (ϑ (t, x) i) -
         deriv (fun s ↦ muPolar ψ (s, ϑ (t, x))) (r (t, x)) *
           deriv (fun θ ↦ ψ (r (t, x), Function.update (ϑ (t, x)) i θ)) (ϑ (t, x) i)) := by
  have hμ_at :=
    ((muPolar_contDiffOn hW hψ).contDiffAt (hW.mem_nhds hrϑ)).differentiableAt one_ne_zero
  obtain ⟨hDr, hDϑ⟩ := dirDeriv_polar_coords (contDiff2_diffAt hW hψ hrϑ) hrx hϑx hKKa hRpolar
  rw [dirDeriv_comp_polar _ hμ_at hrt hrx hϑt hϑx, hDr]
  simp_rw [hDϑ, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- First commutator identity for `D_μ μ` (`\re{comm1}`). -/
theorem dirDeriv_polar_mu_eq_comm1 {m : ℕ} {ψ : ℝ × (Fin m → ℝ) → ℝ}
    {W : Set (ℝ × (Fin m → ℝ))} (hW : IsOpen W) (hψ : ContDiffOn ℝ 2 ψ W)
    {r : ℝ × ℝ → ℝ} {ϑ : ℝ × ℝ → (Fin m → ℝ)} {t x : ℝ} (hrϑ : (r (t, x), ϑ (t, x)) ∈ W)
    (hrt : DifferentiableAt ℝ (fun s ↦ r (s, x)) t)
    (hrx : DifferentiableAt ℝ (fun y ↦ r (t, y)) x)
    (hϑt : DifferentiableAt ℝ (fun s ↦ ϑ (s, x)) t)
    (hϑx : DifferentiableAt ℝ (fun y ↦ ϑ (t, y)) x)
    (hKKa : deriv (fun s ↦ r (s, x)) t + deriv (fun y ↦ ψ (r (t, y), ϑ (t, y)) * r (t, y)) x = 0)
    (hRpolar : ∀ i : Fin m, dirDeriv (fun p ↦ ψ (r p, ϑ p)) (fun p ↦ ϑ p i) t x = 0) :
    dirDeriv (fun p ↦ muPolar ψ (r p, ϑ p)) (fun p ↦ muPolar ψ (r p, ϑ p)) t x =
      r (t, x) * ∑ i : Fin m, deriv (fun y ↦ ϑ (t, y) i) x *
        (deriv (fun s ↦ ψ (s, ϑ (t, x))) (r (t, x)) *
           deriv (fun θ ↦
             r (t, x) * deriv (fun s ↦ ψ (s, Function.update (ϑ (t, x)) i θ)) (r (t, x)))
             (ϑ (t, x) i) -
         deriv (fun s ↦ s * deriv (fun τ ↦ ψ (τ, ϑ (t, x))) s) (r (t, x)) *
           deriv (fun θ ↦ ψ (r (t, x), Function.update (ϑ (t, x)) i θ)) (ϑ (t, x) i)) := by
  rw [dirDeriv_polar_mu_eq_comm2 hW hψ hrϑ hrt hrx hϑt hϑx hKKa hRpolar]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨hμr, hμθ⟩ := deriv_muPolar_slices hW hψ hrϑ i; rw [hμr, hμθ]; ring

/-- Jacobian determinant identity for `D_μ μ` (`\re{Dmu}`). -/
theorem dirDeriv_polar_mu_eq_det {m : ℕ} {ψ : ℝ × (Fin m → ℝ) → ℝ}
    {W : Set (ℝ × (Fin m → ℝ))} (hW : IsOpen W) (hψ : ContDiffOn ℝ 2 ψ W)
    {r : ℝ × ℝ → ℝ} {ϑ : ℝ × ℝ → (Fin m → ℝ)} {t x : ℝ} (hrϑ : (r (t, x), ϑ (t, x)) ∈ W)
    (hrt : DifferentiableAt ℝ (fun s ↦ r (s, x)) t)
    (hrx : DifferentiableAt ℝ (fun y ↦ r (t, y)) x)
    (hϑt : DifferentiableAt ℝ (fun s ↦ ϑ (s, x)) t)
    (hϑx : DifferentiableAt ℝ (fun y ↦ ϑ (t, y)) x)
    (hKKa : deriv (fun s ↦ r (s, x)) t + deriv (fun y ↦ ψ (r (t, y), ϑ (t, y)) * r (t, y)) x = 0)
    (hRpolar : ∀ i : Fin m, dirDeriv (fun p ↦ ψ (r p, ϑ p)) (fun p ↦ ϑ p i) t x = 0) :
    dirDeriv (fun p ↦ muPolar ψ (r p, ϑ p)) (fun p ↦ muPolar ψ (r p, ϑ p)) t x =
      r (t, x) * ∑ i : Fin m, deriv (fun y ↦ ϑ (t, y) i) x *
        Matrix.det !![deriv (fun s ↦ ψ (s, ϑ (t, x))) (r (t, x)),
                        deriv (fun θ ↦ ψ (r (t, x), Function.update (ϑ (t, x)) i θ))
                          (ϑ (t, x) i);
                      deriv (fun s ↦ muPolar ψ (s, ϑ (t, x))) (r (t, x)),
                        deriv (fun θ ↦ muPolar ψ (r (t, x), Function.update (ϑ (t, x)) i θ))
                          (ϑ (t, x) i)] := by
  rw [dirDeriv_polar_mu_eq_comm2 hW hψ hrϑ hrt hrx hϑt hϑx hKKa hRpolar]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Matrix.det_fin_two_of]; ring

/-- Polar Jacobian determinant identity derived directly from `IsClassicalKKSol` and angular
non-singularity (`\re{Rpolar}` + `\re{Dmu}`). -/
theorem dirDeriv_kkMu_eq_det_of_isClassicalKKSol {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψ : ℝ × (Fin (n - 1) → ℝ) → ℝ} {W : Set (ℝ × (Fin (n - 1) → ℝ))}
    (hW : IsOpen W) (hψ : ContDiffOn ℝ 2 ψ W)
    (hφ_eq : ∀ s θ, (s, θ) ∈ W → 0 < s → φ (s • polarSphere n θ) = ψ (s, θ))
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {S : Set (ℝ × ℝ)} (hsol : IsClassicalKKSol φ u S)
    {ϑ : ℝ × ℝ → (Fin (n - 1) → ℝ)} (hΘ : ∀ p, unitTheta u p = polarSphere n (ϑ p))
    {t x : ℝ} (htx : (t, x) ∈ S) (hne : u (t, x) ≠ 0) (hrϑ : (rad u (t, x), ϑ (t, x)) ∈ W)
    (hux : DifferentiableAt ℝ (fun y ↦ u (t, y)) x)
    (hϑt : DifferentiableAt ℝ (fun s ↦ ϑ (s, x)) t)
    (hϑx : DifferentiableAt ℝ (fun y ↦ ϑ (t, y)) x) (hφ_at : ContDiffAt ℝ 1 φ (u (t, x)))
    (hnonsing : ∀ k : Fin (n - 1), k.1 + 1 < n - 1 → Real.sin (ϑ (t, x) k) ≠ 0) :
    dirDeriv (fun p ↦ kkMu φ (u p)) (fun p ↦ kkMu φ (u p)) t x =
      rad u (t, x) * ∑ i : Fin (n - 1), deriv (fun y ↦ ϑ (t, y) i) x *
        Matrix.det !![deriv (fun s ↦ ψ (s, ϑ (t, x))) (rad u (t, x)),
                        deriv (fun θ ↦ ψ (rad u (t, x), Function.update (ϑ (t, x)) i θ))
                          (ϑ (t, x) i);
                      deriv (fun s ↦ muPolar ψ (s, ϑ (t, x))) (rad u (t, x)),
                        deriv (fun θ ↦ muPolar ψ (rad u (t, x), Function.update (ϑ (t, x)) i θ))
                          (ϑ (t, x) i)] := by
  have hut := hsol.differentiableAt_time htx; have hrt := differentiableAt_rad_time hut hne
  have hrx := differentiableAt_rad_space hux hne
  have hφx := (hφ_at.differentiableAt one_ne_zero).comp x hux
  have hRpolar_orig := dirDeriv_angles_eq_zero_of_dirDerivVec_polarSphere hΘ hϑt hϑx
    (hsol.dirDerivVec_unitTheta_eq_zero htx hux hφx hne) hnonsing
  have hkkMu_at : ∀ p : ℝ × ℝ, u p ≠ 0 → (rad u p, ϑ p) ∈ W → DifferentiableAt ℝ φ (u p) →
      kkMu φ (u p) = muPolar ψ (rad u p, ϑ p) ∧ φ (u p) = ψ (rad u p, ϑ p) := fun p hp hm hd ↦ by
    have hu_eq : u p = rad u p • polarSphere n (ϑ p) := by rw [← hΘ p, rad_smul_unitTheta]
    have hray : (fun s ↦ φ (s • polarSphere n (ϑ p))) =ᶠ[𝓝 (rad u p)] fun s ↦ ψ (s, ϑ p) := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
        (hW.mem_nhds hm), lt_mem_nhds (rad_pos_of_ne_zero hp)] with s h1 h2
      exact hφ_eq s (ϑ p) h1 h2
    have hφ_val : φ (u p) = ψ (rad u p, ϑ p) :=
      hu_eq ▸ hφ_eq (rad u p) (ϑ p) hm (rad_pos_of_ne_zero hp)
    refine ⟨?_, hφ_val⟩
    rw [kkMu_def, muPolar_apply, hφ_val, hu_eq, real_inner_smul_left,
      ← deriv_comp_smul (hu_eq ▸ hd), hray.deriv_eq]
  have hφ_ev : ∀ᶠ v in 𝓝 (u (t, x)), DifferentiableAt ℝ φ v :=
    (hφ_at.eventually (by norm_num)).mono fun _ hv ↦ hv.differentiableAt one_ne_zero
  have hμ_t : (fun s ↦ kkMu φ (u (s, x))) =ᶠ[𝓝 t]
      fun s ↦ muPolar ψ (rad u (s, x), ϑ (s, x)) := by
    filter_upwards [hut.continuousAt.eventually_ne hne, (hrt.continuousAt.prodMk
      hϑt.continuousAt).preimage_mem_nhds (hW.mem_nhds hrϑ),
      hut.continuousAt.preimage_mem_nhds hφ_ev] with s h1 h2 h3
    exact (hkkMu_at (s, x) h1 h2 h3).1
  have hgood_x : ∀ᶠ y in 𝓝 x,
      u (t, y) ≠ 0 ∧ (rad u (t, y), ϑ (t, y)) ∈ W ∧ DifferentiableAt ℝ φ (u (t, y)) := by
    filter_upwards [hux.continuousAt.eventually_ne hne, (hrx.continuousAt.prodMk
      hϑx.continuousAt).preimage_mem_nhds (hW.mem_nhds hrϑ),
      hux.continuousAt.preimage_mem_nhds hφ_ev] with y h1 h2 h3; exact ⟨h1, h2, h3⟩
  have hμ_x : (fun y ↦ kkMu φ (u (t, y))) =ᶠ[𝓝 x]
      fun y ↦ muPolar ψ (rad u (t, y), ϑ (t, y)) :=
    hgood_x.mono fun y ⟨h1, h2, h3⟩ ↦ (hkkMu_at (t, y) h1 h2 h3).1
  have hφ_x_ev : (fun y ↦ φ (u (t, y)) * rad u (t, y)) =ᶠ[𝓝 x]
      fun y ↦ ψ (rad u (t, y), ϑ (t, y)) * rad u (t, y) :=
    hgood_x.mono fun y ⟨h1, h2, h3⟩ ↦ congrArg (· * rad u (t, y)) (hkkMu_at (t, y) h1 h2 h3).2
  obtain ⟨hμ_tx, hφ_tx⟩ := hkkMu_at (t, x) hne hrϑ (hφ_at.differentiableAt one_ne_zero)
  rw [show dirDeriv (fun p ↦ kkMu φ (u p)) (fun p ↦ kkMu φ (u p)) t x =
      dirDeriv (fun p ↦ muPolar ψ (rad u p, ϑ p)) (fun p ↦ muPolar ψ (rad u p, ϑ p)) t x by
    rw [dirDeriv_apply, dirDeriv_apply, hμ_t.deriv_eq, hμ_x.deriv_eq, hμ_tx]]
  exact dirDeriv_polar_mu_eq_det hW hψ hrϑ hrt hrx hϑt hϑx
    (by have h := hsol.rad_eq_zero htx hux hφx hne; rwa [← hφ_x_ev.deriv_eq])
    fun i ↦ by simpa [dirDeriv_apply, hφ_tx] using hRpolar_orig i

end PolarDeterminantCommutator

section PoincareClassification

/-- Polar commutator identity (`\re{iden1}`):
$\psi_r \partial_{\vartheta_i}(r \psi_r) = \partial_r(r \psi_r) \partial_{\vartheta_i}\psi$. -/
def IsPolarCommutatorZero {m : ℕ} (ψ : ℝ × (Fin m → ℝ) → ℝ) (W : Set (ℝ × (Fin m → ℝ))) :
    Prop :=
  ∀ r ϑ, (r, ϑ) ∈ W → ∀ i : Fin m,
    deriv (fun s ↦ ψ (s, ϑ)) r *
        deriv (fun θ ↦ r * deriv (fun s ↦ ψ (s, Function.update ϑ i θ)) r) (ϑ i) =
      deriv (fun s ↦ s * deriv (fun τ ↦ ψ (τ, ϑ)) s) r *
        deriv (fun θ ↦ ψ (r, Function.update ϑ i θ)) (ϑ i)

theorem isPolarCommutatorZero_def {m : ℕ} (ψ : ℝ × (Fin m → ℝ) → ℝ)
    (W : Set (ℝ × (Fin m → ℝ))) :
    IsPolarCommutatorZero ψ W = ∀ r ϑ, (r, ϑ) ∈ W → ∀ i : Fin m,
      deriv (fun s ↦ ψ (s, ϑ)) r *
          deriv (fun θ ↦ r * deriv (fun s ↦ ψ (s, Function.update ϑ i θ)) r) (ϑ i) =
        deriv (fun s ↦ s * deriv (fun τ ↦ ψ (τ, ϑ)) s) r *
          deriv (fun θ ↦ ψ (r, Function.update ϑ i θ)) (ϑ i) := rfl

@[simp, grind =]
theorem isPolarCommutatorZero_iff {m : ℕ} (ψ : ℝ × (Fin m → ℝ) → ℝ)
    (W : Set (ℝ × (Fin m → ℝ))) :
    IsPolarCommutatorZero ψ W ↔ ∀ r ϑ, (r, ϑ) ∈ W → ∀ i : Fin m,
      deriv (fun s ↦ ψ (s, ϑ)) r *
          deriv (fun θ ↦ r * deriv (fun s ↦ ψ (s, Function.update ϑ i θ)) r) (ϑ i) =
        deriv (fun s ↦ s * deriv (fun τ ↦ ψ (τ, ϑ)) s) r *
          deriv (fun θ ↦ ψ (r, Function.update ϑ i θ)) (ϑ i) := Iff.rfl

/-- Equivalence between `IsPolarCommutatorZero` and vanishing of the `2 × 2` polar Jacobian
determinants (`\re{ansatz}` ↔ `\re{iden1}`). -/
theorem isPolarCommutatorZero_iff_det_eq_zero {m : ℕ} {ψ : ℝ × (Fin m → ℝ) → ℝ}
    {W : Set (ℝ × (Fin m → ℝ))} (hW : IsOpen W) (hψ : ContDiffOn ℝ 2 ψ W) :
    IsPolarCommutatorZero ψ W ↔ ∀ r ϑ, (r, ϑ) ∈ W → ∀ i : Fin m,
      Matrix.det !![deriv (fun s ↦ ψ (s, ϑ)) r,
                      deriv (fun θ ↦ ψ (r, Function.update ϑ i θ)) (ϑ i);
                    deriv (fun s ↦ muPolar ψ (s, ϑ)) r,
                      deriv (fun θ ↦ muPolar ψ (r, Function.update ϑ i θ)) (ϑ i)] = 0 := by
  refine forall₃_congr fun r ϑ hrϑ ↦ forall_congr' fun i ↦ ?_
  obtain ⟨hμr, hμθ⟩ := deriv_muPolar_slices hW hψ hrϑ i
  rw [Matrix.det_fin_two_of, hμr, hμθ, sub_eq_zero]; constructor <;> intro h <;> linarith

/-- Step 1 of Lemma `\label{satz}` (`\re{a}`): under `IsPolarCommutatorZero` and
`r * ψ_r ≠ 0` on `I ×ˢ Ω`, the ratio `(r * ψ_r)⁻¹ * ψ_{ϑ_i}` is independent of `r`. -/
theorem polar_inv_mul_partial_const_in_r {m : ℕ} {ψ : ℝ × (Fin m → ℝ) → ℝ}
    {I : Set ℝ} {Ω : Set (Fin m → ℝ)} (hI : IsOpen I) (hIc : Convex ℝ I) (hΩ : IsOpen Ω)
    (hψ : ContDiffOn ℝ 2 ψ (I ×ˢ Ω)) (hcomm : IsPolarCommutatorZero ψ (I ×ˢ Ω))
    (hr_ne : ∀ r ∈ I, r ≠ 0) (hψr_ne : ∀ r ∈ I, ∀ ϑ ∈ Ω, deriv (fun s ↦ ψ (s, ϑ)) r ≠ 0)
    {r₀ : ℝ} (hr₀ : r₀ ∈ I) :
    let v : Fin m → (Fin m → ℝ) → ℝ := fun i ϑ ↦
      (r₀ * deriv (fun s ↦ ψ (s, ϑ)) r₀)⁻¹ *
        deriv (fun θ ↦ ψ (r₀, Function.update ϑ i θ)) (ϑ i)
    (∀ i : Fin m, ContDiffOn ℝ 1 (v i) Ω) ∧ ∀ r ∈ I, ∀ ϑ ∈ Ω, ∀ i : Fin m,
      deriv (fun θ ↦ ψ (r, Function.update ϑ i θ)) (ϑ i) =
        (r * deriv (fun s ↦ ψ (s, ϑ)) r) * v i ϑ := by
  intro v
  have hW : IsOpen (I ×ˢ Ω) := hI.prod hΩ
  have hD : ContDiffOn ℝ 1 (fun ϑ ↦ fderiv ℝ ψ (r₀, ϑ)) Ω :=
    (hψ.fderiv_of_isOpen hW le_rfl).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun ϑ hϑ ↦ Set.mk_mem_prod hr₀ hϑ
  refine ⟨fun i ↦ ?_, fun r hr ϑ hϑ i ↦ ?_⟩
  · have hcd : ContDiffOn ℝ 1 (fun ϑ ↦
        (r₀ * fderiv ℝ ψ (r₀, ϑ) (1, 0))⁻¹ * fderiv ℝ ψ (r₀, ϑ) (0, Pi.single i 1)) Ω :=
      ((contDiffOn_const.mul (hD.clm_apply contDiffOn_const)).inv fun ϑ hϑ ↦ by
        rw [← deriv_polar_fst_eq_fderiv (contDiff2_diffAt hW hψ (Set.mk_mem_prod hr₀ hϑ))]
        exact mul_ne_zero (hr_ne r₀ hr₀) (hψr_ne r₀ hr₀ ϑ hϑ)).mul
        (hD.clm_apply contDiffOn_const)
    refine hcd.congr fun ϑ hϑ ↦ ?_
    have hψ_at := contDiff2_diffAt hW hψ (Set.mk_mem_prod hr₀ hϑ)
    simp only [v, deriv_polar_fst_eq_fderiv hψ_at, deriv_polar_angle_eq_fderiv hψ_at]
  · let F : ℝ → ℝ := fun s ↦
      (s * deriv (fun τ ↦ ψ (τ, ϑ)) s)⁻¹ * deriv (fun θ ↦ ψ (s, Function.update ϑ i θ)) (ϑ i)
    have hF_deriv : ∀ s ∈ I, HasDerivWithinAt F 0 I s := fun s hs ↦ by
      have hsW : (s, ϑ) ∈ I ×ˢ Ω := Set.mk_mem_prod hs hϑ
      have hψ_at := contDiff2_diffAt hW hψ hsW
      refine (((hasDerivAt_r_mul_ψr hW hψ hsW).inv (mul_ne_zero (hr_ne s hs)
        (hψr_ne s hs ϑ hϑ))).mul (hasDerivAt_r_ψθ hW hψ hsW i)).congr_deriv
        ?_ |>.hasDerivWithinAt
      have hsymm := ((hψ.contDiffAt (hW.mem_nhds hsW)).isSymmSndFDerivAt (by simp)).eq
        (0, Pi.single i (1 : ℝ)) (1, (0 : Fin m → ℝ))
      have hcomm_i := hcomm s ϑ hsW i
      rw [(hasDerivAt_r_mul_ψr hW hψ hsW).deriv, (hasDerivAt_angle_r_mul_ψr hW hψ hsW i).deriv,
        hsymm, deriv_polar_fst_eq_fderiv hψ_at, deriv_polar_angle_eq_fderiv hψ_at] at hcomm_i
      simp only [Pi.inv_apply]
      rw [deriv_polar_fst_eq_fderiv hψ_at, deriv_polar_angle_eq_fderiv hψ_at]
      have hψr_s : fderiv ℝ ψ (s, ϑ) (1, 0) ≠ 0 :=
        deriv_polar_fst_eq_fderiv hψ_at ▸ hψr_ne s hs ϑ hϑ
      have hs_ne : s ≠ 0 := hr_ne s hs; field_simp; linear_combination hcomm_i
    rw [show v i ϑ = F r₀ from rfl,
      ← const_on_convex_of_hasDerivWithinAt_zero hIc hF_deriv hr hr₀]
    dsimp only [F]
    rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (hr_ne r hr) (hψr_ne r hr ϑ hϑ)), one_mul]

/-- Step 2 of Lemma `\label{satz}` (`\re{v}`): the vector field `v` is curl-free on `Ω`. -/
theorem polar_curl_eq_zero {m : ℕ} {ψ : ℝ × (Fin m → ℝ) → ℝ}
    {I : Set ℝ} {Ω : Set (Fin m → ℝ)} (hI : IsOpen I) (hΩ : IsOpen Ω)
    (hψ : ContDiffOn ℝ 2 ψ (I ×ˢ Ω)) (hcomm : IsPolarCommutatorZero ψ (I ×ˢ Ω))
    (hr_ne : ∀ r ∈ I, r ≠ 0) (hψr_ne : ∀ r ∈ I, ∀ ϑ ∈ Ω, deriv (fun s ↦ ψ (s, ϑ)) r ≠ 0)
    {r₀ : ℝ} (hr₀ : r₀ ∈ I) {ϑ : Fin m → ℝ} (hϑ : ϑ ∈ Ω) (i j : Fin m) :
    let v : Fin m → (Fin m → ℝ) → ℝ := fun k α ↦
      (r₀ * deriv (fun s ↦ ψ (s, α)) r₀)⁻¹ *
        deriv (fun θ ↦ ψ (r₀, Function.update α k θ)) (α k)
    deriv (fun θ ↦ v i (Function.update ϑ j θ)) (ϑ j) =
      deriv (fun θ ↦ v j (Function.update ϑ i θ)) (ϑ i) := by
  intro v
  have hW : IsOpen (I ×ˢ Ω) := hI.prod hΩ; have hrϑ₀ : (r₀, ϑ) ∈ I ×ˢ Ω := Set.mk_mem_prod hr₀ hϑ
  have hψ_at := contDiff2_diffAt hW hψ hrϑ₀
  have hden_ne : r₀ * fderiv ℝ ψ (r₀, ϑ) (1, 0) ≠ 0 :=
    deriv_polar_fst_eq_fderiv hψ_at ▸ mul_ne_zero (hr_ne r₀ hr₀) (hψr_ne r₀ hr₀ ϑ hϑ)
  have hv_partial : ∀ a b : Fin m,
      deriv (fun θ ↦ v a (Function.update ϑ b θ)) (ϑ b) =
        (r₀ * fderiv ℝ ψ (r₀, ϑ) (1, 0) *
            fderiv ℝ (fderiv ℝ ψ) (r₀, ϑ) (0, Pi.single b 1) (0, Pi.single a 1) -
          fderiv ℝ ψ (r₀, ϑ) (0, Pi.single a 1) *
            (r₀ * fderiv ℝ (fderiv ℝ ψ) (r₀, ϑ) (0, Pi.single b 1) (1, 0))) /
          (r₀ * fderiv ℝ ψ (r₀, ϑ) (1, 0)) ^ 2 := fun a b ↦ by
    have hev : (fun θ ↦ v a (Function.update ϑ b θ)) =ᶠ[𝓝 (ϑ b)]
        fun θ ↦ (r₀ * fderiv ℝ ψ (r₀, Function.update ϑ b θ) (1, 0))⁻¹ *
          fderiv ℝ ψ (r₀, Function.update ϑ b θ) (0, Pi.single a 1) := by
      filter_upwards [(hasDerivAt_update_pair r₀ ϑ b).continuousAt.preimage_mem_nhds
        (by simpa [Function.update_eq_self] using hW.mem_nhds hrϑ₀)] with θ hθ
      have hθ_diff := contDiff2_diffAt hW hψ hθ
      simp only [v, deriv_polar_fst_eq_fderiv hθ_diff, deriv_polar_angle_eq_fderiv hθ_diff]
    have hd_val := (((hasDerivAt_fderiv_angle hW hψ hrϑ₀ b (1, 0)).const_mul r₀).fun_inv
      (by simpa [Function.update_eq_self] using hden_ne)).fun_mul
      (hasDerivAt_fderiv_angle hW hψ hrϑ₀ b (0, Pi.single a 1)) |>.deriv
    rw [Function.update_eq_self] at hd_val; rw [hev.deriv_eq, hd_val]; field_simp; ring
  rw [hv_partial i j, hv_partial j i]
  have hsymm := ((hψ.contDiffAt (hW.mem_nhds hrϑ₀)).isSymmSndFDerivAt (by simp)).eq
    ((0 : ℝ), Pi.single j (1 : ℝ)) ((0 : ℝ), Pi.single i (1 : ℝ))
  have hcomm_at : ∀ a : Fin m,
      fderiv ℝ ψ (r₀, ϑ) (1, 0) * (r₀ * fderiv ℝ (fderiv ℝ ψ) (r₀, ϑ) (0, Pi.single a 1) (1, 0)) =
      (fderiv ℝ ψ (r₀, ϑ) (1, 0) + r₀ * fderiv ℝ (fderiv ℝ ψ) (r₀, ϑ) (1, 0) (1, 0)) *
        fderiv ℝ ψ (r₀, ϑ) (0, Pi.single a 1) := fun a ↦ by
    have hc := hcomm r₀ ϑ hrϑ₀ a
    rwa [(hasDerivAt_r_mul_ψr hW hψ hrϑ₀).deriv, (hasDerivAt_angle_r_mul_ψr hW hψ hrϑ₀ a).deriv,
      deriv_polar_fst_eq_fderiv hψ_at, deriv_polar_angle_eq_fderiv hψ_at] at hc
  have hmul : fderiv ℝ ψ (r₀, ϑ) (1, 0) *
      (fderiv ℝ ψ (r₀, ϑ) (0, Pi.single i 1) *
          (r₀ * fderiv ℝ (fderiv ℝ ψ) (r₀, ϑ) (0, Pi.single j 1) (1, 0)) -
        fderiv ℝ ψ (r₀, ϑ) (0, Pi.single j 1) *
          (r₀ * fderiv ℝ (fderiv ℝ ψ) (r₀, ϑ) (0, Pi.single i 1) (1, 0))) = 0 := by
    linear_combination fderiv ℝ ψ (r₀, ϑ) (0, Pi.single i 1) * hcomm_at j -
      fderiv ℝ ψ (r₀, ϑ) (0, Pi.single j 1) * hcomm_at i
  rw [hsymm, sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
    (deriv_polar_fst_eq_fderiv hψ_at ▸ hψr_ne r₀ hr₀ ϑ hϑ))]

/-- Step 2 of Lemma `\label{satz}` (`\re{h}`): existence of a `C¹` potential `h` via Poincaré's
lemma on an open star-convex angular domain `Ω`. -/
theorem exists_potential_of_polarCommutator {m : ℕ} {ψ : ℝ × (Fin m → ℝ) → ℝ}
    {I : Set ℝ} {Ω : Set (Fin m → ℝ)} {ϑ₀ : Fin m → ℝ}
    (hI : IsOpen I) (hIc : Convex ℝ I) (hΩ : IsOpen Ω) (hΩ_star : StarConvex ℝ ϑ₀ Ω)
    (hψ : ContDiffOn ℝ 2 ψ (I ×ˢ Ω)) (hcomm : IsPolarCommutatorZero ψ (I ×ˢ Ω))
    (hr_ne : ∀ r ∈ I, r ≠ 0) (hψr_ne : ∀ r ∈ I, ∀ ϑ ∈ Ω, deriv (fun s ↦ ψ (s, ϑ)) r ≠ 0)
    {r₀ : ℝ} (hr₀ : r₀ ∈ I) :
    ∃ h : (Fin m → ℝ) → ℝ, ContDiffOn ℝ 1 h Ω ∧ h ϑ₀ = 0 ∧ ∀ r ∈ I, ∀ ϑ ∈ Ω, ∀ i : Fin m,
      deriv (fun θ ↦ ψ (r, Function.update ϑ i θ)) (ϑ i) =
        (r * deriv (fun s ↦ ψ (s, ϑ)) r) * deriv (fun θ ↦ h (Function.update ϑ i θ)) (ϑ i) := by
  obtain ⟨hv_cd, hv_eq⟩ := polar_inv_mul_partial_const_in_r hI hIc hΩ hψ hcomm hr_ne hψr_ne hr₀
  let v : Fin m → (Fin m → ℝ) → ℝ := fun i ϑ ↦
    (r₀ * deriv (fun s ↦ ψ (s, ϑ)) r₀)⁻¹ * deriv (fun θ ↦ ψ (r₀, Function.update ϑ i θ)) (ϑ i)
  let ωForm : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin 1]→L[ℝ] ℝ := fun ϑ ↦
    ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
      (∑ i : Fin m, v i ϑ • ContinuousLinearMap.proj i)
  have hForm_cd : ContDiffOn ℝ 1 ωForm Ω :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Fin m → ℝ) (F := ℝ)
      (0 : Fin 1)).contDiff.comp_contDiffOn
      (ContDiffOn.sum (s := Finset.univ) fun i _ ↦ (hv_cd i).smul contDiffOn_const)
  have hForm_eval : ∀ ϑ i, ωForm ϑ (fun _ ↦ Pi.single i 1) = v i ϑ :=
    fun ϑ i ↦ by simp [ωForm, Pi.single_apply]
  have hForm_closed : ∀ ϑ ∈ Ω, extDeriv ωForm ϑ = 0 := fun ϑ hϑ ↦ by
    ext η; have hη : η = ![η 0, η 1] := by funext k; fin_cases k <;> rfl
    rw [hη, TauCeti.extDeriv_apply_pair_eq_sum
      ((hForm_cd.contDiffAt (hΩ.mem_nhds hϑ)).differentiableAt one_ne_zero)]
    have hfv : ∀ i (w : Fin m → ℝ), fderiv ℝ (fun y ↦ ωForm y fun _ ↦ Pi.single i 1) ϑ w =
        ∑ j : Fin m, w j * deriv (fun θ ↦ v i (Function.update ϑ j θ)) (ϑ j) := fun i w ↦ by
      have hvi_diff := ((hv_cd i).contDiffAt (hΩ.mem_nhds hϑ)).differentiableAt one_ne_zero
      have hw : w = ∑ j : Fin m, w j • Pi.single j (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [show (fun y ↦ ωForm y fun _ ↦ Pi.single i 1) = v i from funext fun y ↦ hForm_eval y i]
      conv_lhs => rw [hw]
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, ← deriv_angle_eq_fderiv hvi_diff j]
    simp_rw [hfv, smul_eq_mul, Finset.mul_sum, Finset.sum_sub_distrib]
    have hswap : ∑ x : Fin m, ∑ y : Fin m,
          η 0 x * (η 1 y * deriv (fun θ ↦ v x (Function.update ϑ y θ)) (ϑ y)) =
        ∑ y : Fin m, ∑ x : Fin m,
          η 1 y * (η 0 x * deriv (fun θ ↦ v y (Function.update ϑ x θ)) (ϑ x)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
        rw [polar_curl_eq_zero hI hΩ hψ hcomm hr_ne hψr_ne hr₀ hϑ x y]; ring
    rw [hswap, sub_self]; rfl
  obtain ⟨α, hα_cd, hα0, hα_ext⟩ :=
    hΩ_star.exists_contDiffOn_forall_extDeriv_eq hΩ (r := 1) le_rfl hForm_cd hForm_closed
  let ev : ((Fin m → ℝ) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousAlternatingMap.apply ℝ (Fin m → ℝ) ℝ ![]
  let h : (Fin m → ℝ) → ℝ := fun ϑ ↦ α ϑ ![]
  refine ⟨h, ev.contDiff.comp_contDiffOn hα_cd, by simp [h, hα0], fun r hr ϑ hϑ i ↦ ?_⟩
  have hh_deriv : deriv (fun θ ↦ h (Function.update ϑ i θ)) (ϑ i) = v i ϑ := by
    have hα_diff := (hα_cd.contDiffAt (hΩ.mem_nhds hϑ)).differentiableAt one_ne_zero
    have hh_diff : DifferentiableAt ℝ h ϑ := ev.differentiableAt.comp ϑ hα_diff
    rw [deriv_angle_eq_fderiv hh_diff i,
      show fderiv ℝ h ϑ (Pi.single i 1) = fderiv ℝ α ϑ (Pi.single i 1) ![] from
        congrArg (fun L ↦ L (Pi.single i 1)) (ev.hasFDerivAt.comp ϑ hα_diff.hasFDerivAt).fderiv,
      ← TauCeti.extDeriv_apply_fin_one, hα_ext ϑ hϑ]
    exact hForm_eval ϑ i
  rw [hh_deriv]; exact hv_eq r hr ϑ hϑ i

/-- Step 3 of Lemma `\label{satz}` (`\re{chain}`): curve derivative identity along any `C¹` curve
`(rC(s), ϑC(s))` in `I ×ˢ Ω` with `0 < rC(s)` and `K(ϑ) = exp(h(ϑ))`. -/
theorem deriv_along_curve_eq_log_K {m : ℕ} {ψ : ℝ × (Fin m → ℝ) → ℝ} {h : (Fin m → ℝ) → ℝ}
    {I : Set ℝ} {Ω : Set (Fin m → ℝ)} (hI : IsOpen I) (hΩ : IsOpen Ω)
    (hψ : ContDiffOn ℝ 2 ψ (I ×ˢ Ω)) (hh : ContDiffOn ℝ 1 h Ω)
    (hh_eq : ∀ r ∈ I, ∀ ϑ ∈ Ω, ∀ i : Fin m,
      deriv (fun θ ↦ ψ (r, Function.update ϑ i θ)) (ϑ i) =
        (r * deriv (fun s ↦ ψ (s, ϑ)) r) * deriv (fun θ ↦ h (Function.update ϑ i θ)) (ϑ i))
    {rC : ℝ → ℝ} {ϑC : ℝ → (Fin m → ℝ)} {s : ℝ} (hr_pos : 0 < rC s) (hr_mem : rC s ∈ I)
    (hϑ_mem : ϑC s ∈ Ω) (hrC : DifferentiableAt ℝ rC s) (hϑC : DifferentiableAt ℝ ϑC s) :
    let K : (Fin m → ℝ) → ℝ := fun ϑ ↦ Real.exp (h ϑ)
    deriv (fun τ ↦ ψ (rC τ, ϑC τ)) s = rC s * deriv (fun τ ↦ ψ (τ, ϑC s)) (rC s) *
      deriv (fun τ ↦ Real.log (rC τ * |K (ϑC τ)|)) s := by
  intro K
  have hψ_at := contDiff2_diffAt (hI.prod hΩ) hψ (Set.mk_mem_prod hr_mem hϑ_mem)
  have hh_at := (hh.contDiffAt (hΩ.mem_nhds hϑ_mem)).differentiableAt one_ne_zero
  have hh_curve : HasDerivAt (fun τ ↦ h (ϑC τ)) (∑ i : Fin m,
      deriv (fun θ ↦ h (Function.update (ϑC s) i θ)) (ϑC s i) * deriv (fun τ ↦ ϑC τ i) s) s := by
    refine (hh_at.hasFDerivAt.comp_hasDerivAt s hϑC.hasDerivAt).congr_deriv ?_
    rw [show deriv ϑC s = ∑ i : Fin m, deriv (fun τ ↦ ϑC τ i) s • Pi.single i (1 : ℝ) from by
        ext j; simp [Finset.sum_apply, Pi.single_apply, deriv_pi_apply' hϑC], map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm, ← deriv_angle_eq_fderiv hh_at i]
  have hsum : HasDerivAt (fun τ ↦ Real.log (rC τ) + h (ϑC τ)) ((rC s)⁻¹ * deriv rC s +
      ∑ i : Fin m, deriv (fun θ ↦ h (Function.update (ϑC s) i θ)) (ϑC s i) *
        deriv (fun τ ↦ ϑC τ i) s) s :=
    ((Real.hasDerivAt_log hr_pos.ne').comp s hrC.hasDerivAt).fun_add hh_curve
  rw [(hasDerivAt_comp_polar hψ_at hrC hϑC rfl rfl).deriv,
    (eventuallyEq_log_mul_abs_exp (h := h) (ϑC := ϑC) hr_pos hrC.continuousAt).deriv_eq,
    hsum.deriv]
  simp_rw [hh_eq (rC s) hr_mem (ϑC s) hϑ_mem, mul_add, Finset.mul_sum]
  have hrne : rC s ≠ 0 := hr_pos.ne'; field_simp

/-- Constancy of `ψ` along any `C¹` curve where `rC * K(ϑC)` is constant on a convex interval. -/
theorem polar_const_along_const_radialWeighted_curve {m : ℕ} {ψ : ℝ × (Fin m → ℝ) → ℝ}
    {h : (Fin m → ℝ) → ℝ} {I : Set ℝ} {Ω : Set (Fin m → ℝ)} (hI : IsOpen I) (hΩ : IsOpen Ω)
    (hψ : ContDiffOn ℝ 2 ψ (I ×ˢ Ω)) (hh : ContDiffOn ℝ 1 h Ω)
    (hh_eq : ∀ r ∈ I, ∀ ϑ ∈ Ω, ∀ i : Fin m,
      deriv (fun θ ↦ ψ (r, Function.update ϑ i θ)) (ϑ i) =
        (r * deriv (fun s ↦ ψ (s, ϑ)) r) * deriv (fun θ ↦ h (Function.update ϑ i θ)) (ϑ i))
    {rC : ℝ → ℝ} {ϑC : ℝ → (Fin m → ℝ)} {J : Set ℝ} (hJ : Convex ℝ J)
    (hmem : ∀ s ∈ J, 0 < rC s ∧ rC s ∈ I ∧ ϑC s ∈ Ω)
    (hrC : ∀ s ∈ J, DifferentiableAt ℝ rC s) (hϑC : ∀ s ∈ J, DifferentiableAt ℝ ϑC s)
    (hconst_z : ∃ c : ℝ, ∀ s ∈ J, rC s * Real.exp (h (ϑC s)) = c)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ J) (hs₂ : s₂ ∈ J) : ψ (rC s₁, ϑC s₁) = ψ (rC s₂, ϑC s₂) := by
  by_cases h12 : s₁ = s₂
  · subst h12; rfl
  obtain ⟨c, hc⟩ := hconst_z
  let J₀ : Set ℝ := Set.Icc (min s₁ s₂) (max s₁ s₂)
  have hJ₀_sub : J₀ ⊆ J := hJ.ordConnected.uIcc_subset hs₁ hs₂
  have hJ₀_uniq : UniqueDiffOn ℝ J₀ := uniqueDiffOn_Icc (min_lt_max.mpr h12)
  refine const_on_convex_of_hasDerivWithinAt_zero (F := fun s ↦ ψ (rC s, ϑC s))
    (convex_Icc _ _) (fun s hs ↦ ?_) (Set.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩)
    (Set.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩)
  obtain ⟨hr_pos, hr_mem, hϑ_mem⟩ := hmem s (hJ₀_sub hs)
  have hψ_at := contDiff2_diffAt (hI.prod hΩ) hψ (Set.mk_mem_prod hr_mem hϑ_mem)
  have hh_at := (hh.contDiffAt (hΩ.mem_nhds hϑ_mem)).differentiableAt one_ne_zero
  have hchain := deriv_along_curve_eq_log_K hI hΩ hψ hh hh_eq hr_pos hr_mem hϑ_mem
    (hrC s (hJ₀_sub hs)) (hϑC s (hJ₀_sub hs))
  have hlog_diff : DifferentiableAt ℝ (fun τ ↦ Real.log (rC τ * |Real.exp (h (ϑC τ))|)) s :=
    (((hrC s (hJ₀_sub hs)).log hr_pos.ne').add
      (hh_at.comp s (hϑC s (hJ₀_sub hs)))).congr_of_eventuallyEq
      (eventuallyEq_log_mul_abs_exp hr_pos (hrC s (hJ₀_sub hs)).continuousAt)
  have hlog_const : deriv (fun τ ↦ Real.log (rC τ * |Real.exp (h (ϑC τ))|)) s = 0 := by
    have hev : (fun τ ↦ Real.log (rC τ * |Real.exp (h (ϑC τ))|)) =ᶠ[𝓝[J₀] s]
        fun _ ↦ Real.log c := eventually_nhdsWithin_of_forall fun τ hτ ↦ by
      dsimp only; rw [abs_of_pos (Real.exp_pos _), hc τ (hJ₀_sub hτ)]
    rw [← hlog_diff.hasDerivAt.hasDerivWithinAt.derivWithin (hJ₀_uniq s hs),
      ((hasDerivWithinAt_const s J₀ (Real.log c)).congr_of_eventuallyEq hev (by
        rw [abs_of_pos (Real.exp_pos _), hc s (hJ₀_sub hs)])).derivWithin (hJ₀_uniq s hs)]
  dsimp only at hchain; rw [hlog_const, mul_zero] at hchain; rw [← hchain]
  exact (hψ_at.comp s ((hrC s (hJ₀_sub hs)).prodMk
    (hϑC s (hJ₀_sub hs)))).hasDerivAt.hasDerivWithinAt

/-- Case 2 forward classification of Lemma `\label{satz}` (`\re{ansatz}`): on `(0, ∞) ×ˢ Ω` with
`Ω` open star-convex at `ϑ₀ ∈ Ω`, `IsPolarCommutatorZero` and `ψ_r ≠ 0` yield `Φ` (`C²`) and
`K > 0` (`C¹`) with `ψ(r, ϑ) = Φ(r K(ϑ))`. -/
theorem polar_classification_case2 {m : ℕ} {ψ : ℝ × (Fin m → ℝ) → ℝ}
    {Ω : Set (Fin m → ℝ)} {ϑ₀ : Fin m → ℝ} (hΩ : IsOpen Ω) (hϑ₀ : ϑ₀ ∈ Ω)
    (hΩ_star : StarConvex ℝ ϑ₀ Ω) (hψ : ContDiffOn ℝ 2 ψ (Set.Ioi 0 ×ˢ Ω))
    (hcomm : IsPolarCommutatorZero ψ (Set.Ioi 0 ×ˢ Ω))
    (hψr_ne : ∀ r ∈ Set.Ioi (0 : ℝ), ∀ ϑ ∈ Ω, deriv (fun s ↦ ψ (s, ϑ)) r ≠ 0) :
    ∃ (Φ : ℝ → ℝ) (K : (Fin m → ℝ) → ℝ), ContDiffOn ℝ 2 Φ (Set.Ioi 0) ∧ ContDiffOn ℝ 1 K Ω ∧
      (∀ ϑ ∈ Ω, 0 < K ϑ) ∧ ∀ r > 0, ∀ ϑ ∈ Ω, ψ (r, ϑ) = Φ (r * K ϑ) := by
  obtain ⟨h, hh_cd, hh0, hh_eq⟩ := exists_potential_of_polarCommutator isOpen_Ioi (convex_Ioi 0)
    hΩ hΩ_star hψ hcomm (fun r hr ↦ hr.ne') hψr_ne (r₀ := 1) one_pos
  let K : (Fin m → ℝ) → ℝ := fun ϑ ↦ Real.exp (h ϑ)
  let Φ : ℝ → ℝ := fun z ↦ ψ (z, ϑ₀)
  have hK_cd : ContDiffOn ℝ 1 K Ω := Real.contDiff_exp.comp_contDiffOn hh_cd
  refine ⟨Φ, K, hψ.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun z hz ↦
    Set.mk_mem_prod hz hϑ₀, hK_cd, fun ϑ _ ↦ Real.exp_pos _, fun r hr ϑ hϑ ↦ ?_⟩
  let ϑC : ℝ → (Fin m → ℝ) := fun s ↦ (1 - s) • ϑ₀ + s • ϑ
  let rC : ℝ → ℝ := fun s ↦ (r * K ϑ) / K (ϑC s)
  have hϑC_seg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ϑC s ∈ Ω ∧ DifferentiableAt ℝ ϑC s :=
    fun s hs ↦ starConvex_segment hΩ_star hϑ hs
  have hrC_diff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ rC s := fun s hs ↦
    (differentiableAt_const _).div (((hK_cd.contDiffAt (hΩ.mem_nhds
      (hϑC_seg s hs).1)).differentiableAt one_ne_zero).comp (g := K) s (hϑC_seg s hs).2)
      (Real.exp_pos _).ne'
  simpa [rC, ϑC, K, hh0, Φ] using polar_const_along_const_radialWeighted_curve isOpen_Ioi hΩ hψ
    hh_cd hh_eq (convex_Icc 0 1) (fun s hs ↦ ⟨div_pos (mul_pos hr (Real.exp_pos _))
      (Real.exp_pos _), div_pos (mul_pos hr (Real.exp_pos _)) (Real.exp_pos _),
      (hϑC_seg s hs).1⟩) hrC_diff (fun s hs ↦ (hϑC_seg s hs).2) ⟨r * K ϑ, fun s _ ↦ by
      dsimp only [rC, K]; rw [div_mul_cancel₀ _ (Real.exp_pos _).ne']⟩
    (Set.right_mem_Icc.mpr zero_le_one) (Set.left_mem_Icc.mpr zero_le_one)

/-- Case 1 forward classification of Lemma `\label{satz}`: if `∇_ϑ ψ = 0` on `I ×ˢ Ω` (`Ω` open
star-convex at `ϑ₀ ∈ Ω`), then `ψ(r, ϑ) = Φ(r)` for a `C²` function `Φ` on `I`. -/
theorem polar_classification_case1 {m : ℕ} {ψ : ℝ × (Fin m → ℝ) → ℝ} {I : Set ℝ}
    {Ω : Set (Fin m → ℝ)} {ϑ₀ : Fin m → ℝ} (hI : IsOpen I) (hΩ : IsOpen Ω) (hϑ₀ : ϑ₀ ∈ Ω)
    (hΩ_star : StarConvex ℝ ϑ₀ Ω) (hψ : ContDiffOn ℝ 2 ψ (I ×ˢ Ω))
    (hangle : ∀ r ∈ I, ∀ ϑ ∈ Ω, ∀ i : Fin m,
      deriv (fun θ ↦ ψ (r, Function.update ϑ i θ)) (ϑ i) = 0) :
    ∃ Φ : ℝ → ℝ, ContDiffOn ℝ 2 Φ I ∧ ∀ r ∈ I, ∀ ϑ ∈ Ω, ψ (r, ϑ) = Φ r := by
  refine ⟨fun r ↦ ψ (r, ϑ₀), hψ.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun r hr ↦
    Set.mk_mem_prod hr hϑ₀, fun r hr ϑ hϑ ↦ ?_⟩
  let ϑC : ℝ → (Fin m → ℝ) := fun s ↦ (1 - s) • ϑ₀ + s • ϑ
  have hϑC_seg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ϑC s ∈ Ω ∧ DifferentiableAt ℝ ϑC s :=
    fun s hs ↦ starConvex_segment hΩ_star hϑ hs
  have hc := const_on_convex_of_hasDerivWithinAt_zero (convex_Icc (0 : ℝ) 1)
    (fun s hs ↦ by
      obtain ⟨hsΩ, hs_diff⟩ := hϑC_seg s hs
      have hchain := hasDerivAt_comp_polar (contDiff2_diffAt (hI.prod hΩ) hψ
        (Set.mk_mem_prod hr hsΩ)) (differentiableAt_const r) hs_diff rfl rfl
      simp_rw [deriv_const', mul_zero, zero_add, hangle r hr (ϑC s) hsΩ, zero_mul,
        Finset.sum_const_zero] at hchain
      exact hchain.hasDerivWithinAt)
    (Set.right_mem_Icc.mpr zero_le_one) (Set.left_mem_Icc.mpr zero_le_one)
  dsimp only [ϑC] at hc ⊢; simpa using hc

/-- Case 3 forward classification of Lemma `\label{satz}`: if `ψ_r = 0` on `I ×ˢ Ω` (`I` open
convex containing `r₀`), then `ψ(r, ϑ) = K(ϑ)` for a `C²` function `K` on `Ω`. -/
theorem polar_classification_case3 {m : ℕ} {ψ : ℝ × (Fin m → ℝ) → ℝ} {I : Set ℝ}
    {Ω : Set (Fin m → ℝ)} {r₀ : ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hr₀ : r₀ ∈ I)
    (hΩ : IsOpen Ω) (hψ : ContDiffOn ℝ 2 ψ (I ×ˢ Ω))
    (hr_zero : ∀ r ∈ I, ∀ ϑ ∈ Ω, deriv (fun s ↦ ψ (s, ϑ)) r = 0) :
    ∃ K : (Fin m → ℝ) → ℝ, ContDiffOn ℝ 2 K Ω ∧ ∀ r ∈ I, ∀ ϑ ∈ Ω, ψ (r, ϑ) = K ϑ :=
  ⟨fun ϑ ↦ ψ (r₀, ϑ), hψ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun ϑ hϑ ↦
    Set.mk_mem_prod hr₀ hϑ, fun r hr ϑ hϑ ↦ const_on_convex_of_hasDerivWithinAt_zero hIc
    (fun s hs ↦ by
      have hd := (slice_differentiableAt_prod
        (contDiff2_diffAt (hI.prod hΩ) hψ (Set.mk_mem_prod hs hϑ))).1.hasDerivAt
      rw [hr_zero s hs ϑ hϑ] at hd; exact hd.hasDerivWithinAt) hr hr₀⟩

end PoincareClassification

section ConverseAndSpectrumReductions

/-- Polar eigenvalue formula for Case 1: `muPolar (fun p ↦ f p.1) (r, ϑ) = (r f(r))_r`. -/
theorem muPolar_radial {m : ℕ} {f : ℝ → ℝ} {r : ℝ} (hf : DifferentiableAt ℝ f r) (ϑ : Fin m → ℝ) :
    muPolar (fun p : ℝ × (Fin m → ℝ) ↦ f p.1) (r, ϑ) = deriv (fun s ↦ s * f s) r := by
  have hz : deriv (fun s ↦ s * f s) r = f r + r * deriv f r := by
    simpa using ((hasDerivAt_id r).fun_mul hf.hasDerivAt).deriv
  rw [muPolar_apply, hz]

/-- Polar eigenvalue formula for Case 2:
`muPolar (fun p ↦ f (p.1 * K p.2)) (r, ϑ) = (z f(z))_z`. -/
theorem muPolar_radialWeighted {m : ℕ} {f : ℝ → ℝ} {K : (Fin m → ℝ) → ℝ} {r : ℝ} {ϑ : Fin m → ℝ}
    (hf : DifferentiableAt ℝ f (r * K ϑ)) :
    muPolar (fun p : ℝ × (Fin m → ℝ) ↦ f (p.1 * K p.2)) (r, ϑ) =
      deriv (fun w ↦ w * f w) (r * K ϑ) := by
  have hz : deriv (fun w ↦ w * f w) (r * K ϑ) = f (r * K ϑ) + r * K ϑ * deriv f (r * K ϑ) := by
    simpa using ((hasDerivAt_id (r * K ϑ)).fun_mul hf.hasDerivAt).deriv
  rw [muPolar_apply]; dsimp only; rw [deriv_comp_mul_const hf, hz]; ring

/-- Polar eigenvalue formula for Case 3: `muPolar (fun p ↦ K p.2) (r, ϑ) = K ϑ`. -/
theorem muPolar_angular {m : ℕ} (K : (Fin m → ℝ) → ℝ) (r : ℝ) (ϑ : Fin m → ℝ) :
    muPolar (fun p : ℝ × (Fin m → ℝ) ↦ K p.2) (r, ϑ) = K ϑ := by
  simp [muPolar_apply, deriv_const']

/-- Polar converse for Case 1 (`ψ(r, ϑ) = f r`): `IsPolarCommutatorZero` holds unconditionally. -/
theorem isPolarCommutatorZero_radial {m : ℕ} (f : ℝ → ℝ) (W : Set (ℝ × (Fin m → ℝ))) :
    IsPolarCommutatorZero (fun p ↦ f p.1) W := by intro r ϑ _ i; simp [deriv_const']

/-- Polar converse for Case 3 (`ψ(r, ϑ) = K ϑ`): `IsPolarCommutatorZero` holds unconditionally. -/
theorem isPolarCommutatorZero_angular {m : ℕ} (K : (Fin m → ℝ) → ℝ) (W : Set (ℝ × (Fin m → ℝ))) :
    IsPolarCommutatorZero (fun p ↦ K p.2) W := by intro r ϑ _ i; simp [deriv_const']

/-- Polar converse for Case 2 (`ψ(r, ϑ) = f (r * K ϑ)`): `IsPolarCommutatorZero` holds
(`\re{iden1}`). -/
theorem isPolarCommutatorZero_radialWeighted {m : ℕ} {f : ℝ → ℝ} {K : (Fin m → ℝ) → ℝ}
    {W : Set (ℝ × (Fin m → ℝ))} (hf : ∀ p ∈ W, ContDiffAt ℝ 2 f (p.1 * K p.2))
    (hK : ∀ p ∈ W, DifferentiableAt ℝ K p.2) :
    IsPolarCommutatorZero (fun p ↦ f (p.1 * K p.2)) W := by
  intro r ϑ hrϑ i
  have hf2 := hf (r, ϑ) hrϑ; have hK_at := hK (r, ϑ) hrϑ
  have hf_diff := hf2.differentiableAt two_ne_zero
  let g : ℝ → ℝ := fun w ↦ w * deriv f w
  have hg_diff : DifferentiableAt ℝ g (r * K ϑ) :=
    differentiableAt_id.mul (differentiableAt_deriv_of_contDiffAt2 hf2)
  have hev_f := eventually_differentiableAt_of_contDiffAt2 hf2
  have hr_mul_ev : (fun s ↦ s * deriv (fun τ ↦ f (τ * K ϑ)) s) =ᶠ[𝓝 r]
      fun s ↦ g (s * K ϑ) := by
    filter_upwards [(continuousAt_id.mul_const (K ϑ)).preimage_mem_nhds hev_f] with s hs
    dsimp only [g]; rw [deriv_comp_mul_const (g := f) (r := s) (c := K ϑ) hs]; ring
  have hK_cont : ContinuousAt (fun θ ↦ K (Function.update ϑ i θ)) (ϑ i) :=
    ((Function.update_eq_self i ϑ ▸ hK_at).hasFDerivAt.comp_hasDerivAt (ϑ i)
      (hasDerivAt_update_angle ϑ i)).continuousAt
  have hθ_mul_ev : (fun θ ↦ r * deriv (fun s ↦ f (s * K (Function.update ϑ i θ))) r) =ᶠ[𝓝 (ϑ i)]
      fun θ ↦ g (r * K (Function.update ϑ i θ)) := by
    have hpt : r * K (Function.update ϑ i (ϑ i)) = r * K ϑ := by rw [Function.update_eq_self]
    filter_upwards [(continuousAt_const.mul hK_cont).preimage_mem_nhds (hpt ▸ hev_f)] with θ hθ
    dsimp only [g]; rw [deriv_comp_mul_const (g := f) (r := r) hθ]; ring
  rw [deriv_comp_mul_const hf_diff, deriv_comp_angle_mul_const hK_at hf_diff, hr_mul_ev.deriv_eq,
    deriv_comp_mul_const hg_diff, hθ_mul_ev.deriv_eq, deriv_comp_angle_mul_const hK_at hg_diff]
  ring

/-- Case 1 converse: radial fluxes `u ↦ f ‖u‖` (`C²` on `(0, ∞)`) are reduced. -/
theorem isReducedFlux_radial {n : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Ioi 0)) :
    IsReducedFlux (fun u : EuclideanSpace ℝ (Fin n) ↦ f ‖u‖) := by
  rintro U u hU hu hφ hsol ⟨t, x⟩ hp
  obtain ⟨hut, hux⟩ := slice_differentiableAt_st hU hu hp
  by_cases h0 : u (t, x) = 0
  · exact dirDeriv_kkMu_eq_zero_of_eq_zero h0 (hφ (t, x) hp) hut hux (hsol.pde_eq_zero hp)
  · have hpos : 0 < rad u (t, x) := rad_pos_of_ne_zero h0
    have hf2 : ContDiffAt ℝ 2 f (rad u (t, x)) := hf.contDiffAt (isOpen_Ioi.mem_nhds hpos)
    let g : ℝ → ℝ := fun r ↦ f r + r * deriv f r
    have hg_diff : DifferentiableAt ℝ g (rad u (t, x)) :=
      (hf2.differentiableAt two_ne_zero).add
        (differentiableAt_id.mul (differentiableAt_deriv_of_contDiffAt2 hf2))
    have hkk_eq : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 → 0 < ‖y‖ →
        kkMu (fun v ↦ f ‖v‖) y = g ‖y‖ := fun y hy hy_pos ↦ by
      have hy_diff := (hf.contDiffAt (isOpen_Ioi.mem_nhds hy_pos)).differentiableAt two_ne_zero
      rw [kkMu_def, gradient_radial_of_ne_zero hy hy_diff, inner_smul_right,
        real_inner_self_eq_norm_sq, sq]
      dsimp only [g]; field_simp [norm_ne_zero_iff.mpr hy]
    have hrt := differentiableAt_rad_time hut h0; have hrx := differentiableAt_rad_space hux h0
    have hev_t : (fun s ↦ kkMu (fun v ↦ f ‖v‖) (u (s, x))) =ᶠ[𝓝 t]
        fun s ↦ g (rad u (s, x)) :=
      (hut.continuousAt.eventually_ne h0).mono fun s hs ↦ hkk_eq _ hs (norm_pos_iff.mpr hs)
    have hev_x : (fun y ↦ kkMu (fun v ↦ f ‖v‖) (u (t, y))) =ᶠ[𝓝 x]
        fun y ↦ g (rad u (t, y)) :=
      (hux.continuousAt.eventually_ne h0).mono fun y hy ↦ hkk_eq _ hy (norm_pos_iff.mpr hy)
    have hφx : DifferentiableAt ℝ (fun y ↦ f ‖u (t, y)‖) x :=
      (hf2.differentiableAt two_ne_zero).comp x hrx
    have hKKa := hsol.rad_dirDeriv_eq_zero hp hux hφx h0
    have hφx_val : deriv (fun y ↦ f ‖u (t, y)‖) x =
        deriv f (rad u (t, x)) * deriv (fun y ↦ rad u (t, y)) x := by
      simpa [Function.comp_def] using
        ((hf2.differentiableAt two_ne_zero).hasDerivAt.comp x hrx.hasDerivAt).deriv
    have hDr : dirDeriv (fun q ↦ kkMu (fun v ↦ f ‖v‖) (u q)) (rad u) t x = 0 := by
      rw [dirDeriv_apply, hkk_eq (u (t, x)) h0 hpos]; rw [dirDeriv_apply] at hKKa
      rw [hφx_val] at hKKa; simp only [g, rad_apply] at hKKa ⊢; linarith
    exact dirDeriv_comp_eq_zero hg_diff hrt hrx hev_t hev_x hDr

/-- Invariance `D_μ z = 0` (`\re{rz}`, line 491) for `z(u) = ‖u‖ * K (‖u‖⁻¹ • u)` when
`φ(u) = f(z(u))`. -/
theorem dirDeriv_kkMu_radialWeighted_z_eq_zero {n : ℕ} {f : ℝ → ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {t x : ℝ}
    (hne : u (t, x) ≠ 0) (hK : DifferentiableAt ℝ K (unitTheta u (t, x)))
    (hf : DifferentiableAt ℝ f (rad u (t, x) * K (unitTheta u (t, x))))
    (hut : DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (hux : DifferentiableAt ℝ (fun y ↦ u (t, y)) x)
    (hKK : deriv (fun s ↦ u (s, x)) t +
      deriv (fun y ↦ f (‖u (t, y)‖ * K (‖u (t, y)‖⁻¹ • u (t, y))) • u (t, y)) x = 0) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))
    let z : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ * K (‖y‖⁻¹ • y)
    dirDeriv (fun p ↦ kkMu φ (u p)) (fun p ↦ z (u p)) t x = 0 := by
  intro φ z
  have hrt := differentiableAt_rad_time hut hne; have hrx := differentiableAt_rad_space hux hne
  have hKt := hasDerivAt_comp_gradient hK (differentiableAt_unitTheta_time hut hne)
  have hKx := hasDerivAt_comp_gradient hK (differentiableAt_unitTheta_space hux hne)
  have hzx : HasDerivAt (fun y ↦ z (u (t, y))) (deriv (fun y ↦ rad u (t, y)) x *
      K (unitTheta u (t, x)) + rad u (t, x) * deriv (fun y ↦ K (unitTheta u (t, y))) x) x := by
    rw [show (fun y ↦ z (u (t, y))) = fun y ↦ rad u (t, y) * K (unitTheta u (t, y)) from rfl]
    exact hrx.hasDerivAt.mul hKx.differentiableAt.hasDerivAt
  have hφx : HasDerivAt (fun y ↦ φ (u (t, y)))
      (deriv f (z (u (t, x))) * deriv (fun y ↦ z (u (t, y))) x) x :=
    (by simpa [z, rad_apply, unitTheta_apply] using hf.hasDerivAt :
      HasDerivAt f (deriv f (z (u (t, x)))) (z (u (t, x)))).comp x
      hzx.differentiableAt.hasDerivAt
  have hDK : dirDeriv (fun p ↦ φ (u p)) (fun p ↦ K (unitTheta u p)) t x = 0 := by
    have hDΘ := dirDerivVec_unitTheta_eq_zero hut hux hφx.differentiableAt hne hKK
    rw [dirDeriv_apply, hKt.deriv, hKx.deriv, ← real_inner_smul_right, ← inner_add_right]
    rw [dirDerivVec_apply] at hDΘ; rw [hDΘ, inner_zero_right]
  have hDr : dirDeriv (fun p ↦ φ (u p)) (rad u) t x =
      -rad u (t, x) * deriv (fun y ↦ φ (u (t, y))) x := by
    have hrad_eq := ((polar_decoupling_iff φ u hut hux hφx.differentiableAt hne).mp hKK).1
    rw [deriv_fun_mul hφx.differentiableAt hrx] at hrad_eq; rw [dirDeriv_apply]; linarith
  have hDz_lam : dirDeriv (fun p ↦ φ (u p)) (fun p ↦ z (u p)) t x =
      -z (u (t, x)) * deriv (fun y ↦ φ (u (t, y))) x := by
    rw [show (fun p ↦ z (u p)) = fun p ↦ rad u p * K (unitTheta u p) from rfl,
      dirDeriv_mul hrt hrx hKt.differentiableAt hKx.differentiableAt, hDr, hDK, mul_zero,
      add_zero]
    dsimp only [z]; rw [rad_apply, unitTheta_apply]; ring
  have hμ_val : kkMu φ (u (t, x)) = φ (u (t, x)) + deriv f (z (u (t, x))) * z (u (t, x)) := by
    rw [kkMu_def]
    simpa [φ, z, rad_apply, unitTheta_apply] using inner_self_gradient_comp_radialWeighted hne
      (by simpa [unitTheta_apply] using hK) (by simpa [rad_apply, unitTheta_apply] using hf)
  rw [dirDeriv_apply, hμ_val]; rw [dirDeriv_apply, hφx.deriv] at hDz_lam; linarith

/-- Case 2 converse: radial-weighted fluxes `u ↦ f (‖u‖ * K (‖u‖⁻¹ • u))` (`C²`) are reduced. -/
theorem isReducedFlux_comp_radialWeighted {n : ℕ} {f : ℝ → ℝ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hK : ∀ θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ContDiffAt ℝ 2 K θ) :
    IsReducedFlux (fun u ↦ f (‖u‖ * K (‖u‖⁻¹ • u))) := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ f (‖u‖ * K (‖u‖⁻¹ • u))
  let z : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ ‖u‖ * K (‖u‖⁻¹ • u)
  rintro U u hU hu hφ hsol ⟨t, x⟩ hp
  obtain ⟨hut, hux⟩ := slice_differentiableAt_st hU hu hp
  by_cases h0 : u (t, x) = 0
  · exact dirDeriv_kkMu_eq_zero_of_eq_zero h0 (hφ (t, x) hp) hut hux (hsol.pde_eq_zero hp)
  · have hK2 := hK (unitTheta u (t, x)) (unitTheta_mem_sphere h0)
    have hf2 : ContDiffAt ℝ 2 f (z (u (t, x))) := hf.contDiffAt
    let g : ℝ → ℝ := fun w ↦ f w + w * deriv f w
    have hg_diff : DifferentiableAt ℝ g (z (u (t, x))) :=
      (hf2.differentiableAt two_ne_zero).add
        (differentiableAt_id.mul (differentiableAt_deriv_of_contDiffAt2 hf2))
    have hz_diff := (contDiffAt_radialWeighted_norm h0 hK2).differentiableAt two_ne_zero
    have hkk_eq : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 → kkMu φ y = g (z y) := fun y hy ↦ by
      have hyK : DifferentiableAt ℝ K (‖y‖⁻¹ • y) := (hK (‖y‖⁻¹ • y) (by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)])).differentiableAt two_ne_zero
      rw [kkMu_def, inner_self_gradient_comp_radialWeighted hy hyK
        (hf.contDiffAt.differentiableAt two_ne_zero)]
      dsimp only [g, φ, z]; ring
    have hev_t : (fun s ↦ kkMu φ (u (s, x))) =ᶠ[𝓝 t] fun s ↦ g (z (u (s, x))) :=
      (hut.continuousAt.eventually_ne h0).mono fun s hs ↦ hkk_eq _ hs
    have hev_x : (fun y ↦ kkMu φ (u (t, y))) =ᶠ[𝓝 x] fun y ↦ g (z (u (t, y))) :=
      (hux.continuousAt.eventually_ne h0).mono fun y hy ↦ hkk_eq _ hy
    exact dirDeriv_comp_eq_zero hg_diff (hz_diff.comp (g := z) t hut)
      (hz_diff.comp (g := z) x hux) hev_t hev_x (dirDeriv_kkMu_radialWeighted_z_eq_zero h0
        (hK2.differentiableAt two_ne_zero) (hf2.differentiableAt two_ne_zero)
        hut hux (hsol.pde_eq_zero hp))

/-- Case 3 converse: purely angular fluxes `u ↦ K (‖u‖⁻¹ • u)` are reduced (`\re{ansatz}`). -/
theorem isReducedFlux_angular {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsReducedFlux (fun u ↦ K (‖u‖⁻¹ • u)) := by
  intro U u hU hu hφ hsol p hp
  obtain ⟨hut, hux⟩ := slice_differentiableAt_st hU hu hp
  have heq : ∀ y : EuclideanSpace ℝ (Fin n),
      kkMu (fun y ↦ K (‖y‖⁻¹ • y)) y = kkLambda (fun y ↦ K (‖y‖⁻¹ • y)) y := fun y ↦ by
    rw [← sub_eq_zero, kkMu_sub_kkLambda, inner_self_gradient_angular_eq_zero]
  simpa only [dirDeriv_apply, heq] using dirDeriv_eigenvalueMu_eq_zero
    ((hφ p hp).differentiableAt two_ne_zero) hut hux (hsol.pde_eq_zero hp)

/-- Case 1 reduction of `Σ` (`\re{ansatz}`): for `φ(u) = f ‖u‖` and `u ≠ 0`,
`u ∈ Σ ↔ ‖u‖ * f'(‖u‖) = 0`. -/
theorem mem_kkSigma_radial_iff {n : ℕ} {f : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    (hf : DifferentiableAt ℝ f ‖u‖) :
    u ∈ kkSigma (fun y ↦ f ‖y‖) ↔ ‖u‖ * deriv f ‖u‖ = 0 := by
  have hev : (fun s : ℝ ↦ f ‖s • (‖u‖⁻¹ • u)‖) =ᶠ[𝓝 ‖u‖] f :=
    (lt_mem_nhds (norm_pos_iff.mpr hu)).mono fun s hs ↦ by
      dsimp only; rw [(smul_unitVec_norm_and_dir hu hs).1]
  have hu_eq := norm_smul_inv_smul_self hu
  have hmem := mem_kkSigma_smul_iff (φ := fun y ↦ f ‖y‖) (Θ := ‖u‖⁻¹ • u) (r := ‖u‖)
    (hu_eq.symm ▸ hf.comp u (differentiableAt_id.norm ℝ hu))
  rwa [hu_eq, hev.deriv_eq] at hmem

/-- Case 1 reduction of `Υ` (`\re{ansatz}`): for `φ(u) = f ‖u‖` and `u ≠ 0`,
`u ∈ Υ ↔ ‖u‖ * (r ↦ r * f r)''(‖u‖) = 0`. -/
theorem mem_kkUpsilon_radial_iff {n : ℕ} {f : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    (hf : ContDiffAt ℝ 2 f ‖u‖) :
    u ∈ kkUpsilon (fun y ↦ f ‖y‖) ↔ ‖u‖ * deriv (deriv (fun s ↦ s * f s)) ‖u‖ = 0 := by
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu; have hu_eq := norm_smul_inv_smul_self hu
  have hev_f : (fun s : ℝ ↦ f ‖s • (‖u‖⁻¹ • u)‖) =ᶠ[𝓝 ‖u‖] f :=
    (lt_mem_nhds hpos).mono fun s hs ↦ by dsimp only; rw [(smul_unitVec_norm_and_dir hu hs).1]
  have hev_sf : (fun s : ℝ ↦ s * f ‖s • (‖u‖⁻¹ • u)‖) =ᶠ[𝓝 ‖u‖] fun s ↦ s * f s :=
    hev_f.mono fun s hs ↦ by dsimp only at hs ⊢; rw [hs]
  have hmem := mem_kkUpsilon_smul_iff (φ := fun y ↦ f ‖y‖) (Θ := ‖u‖⁻¹ • u) (r := ‖u‖)
    (hu_eq.symm ▸ (hf.comp u ((contDiffAt_id.norm ℝ hu).of_le le_top)))
  rw [hu_eq, (Filter.EventuallyEq.deriv hev_sf).deriv_eq,
    (Filter.EventuallyEq.deriv hev_f).deriv_eq] at hmem; rw [hmem]
  by_cases hSig : u ∈ kkSigma (fun y ↦ f ‖y‖)
  · have hf'0 : deriv f ‖u‖ = 0 := ((mul_eq_zero.mp ((mem_kkSigma_radial_iff hu
      (hf.differentiableAt two_ne_zero)).mp hSig))).resolve_left hpos.ne'
    simp only [hSig, not_true_eq_false, false_and, false_or, true_and, second_deriv_mul_id hf,
      hf'0, mul_zero, zero_add]
    exact iff_of_eq (congrArg (· = 0) (by ring))
  · simp [hSig]

/-- Case 2 reduction of `Σ` (`\re{ansatz}`): for `φ(u) = f (‖u‖ * K (‖u‖⁻¹ • u))` and `u ≠ 0`
with `z = ‖u‖ * K(Θ)`, `u ∈ Σ ↔ z * f'(z) = 0`. -/
theorem mem_kkSigma_radialWeighted_iff {n : ℕ} {f : ℝ → ℝ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) (hK : DifferentiableAt ℝ K (‖u‖⁻¹ • u))
    (hf : DifferentiableAt ℝ f (‖u‖ * K (‖u‖⁻¹ • u))) :
    u ∈ kkSigma (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) ↔
      (‖u‖ * K (‖u‖⁻¹ • u)) * deriv f (‖u‖ * K (‖u‖⁻¹ • u)) = 0 := by
  rw [mem_kkSigma_comp_radialWeighted_iff hu hK hf, mul_eq_zero]; simp [norm_ne_zero_iff.mpr hu]

/-- Case 2 reduction of `Υ \ Σ` (`\re{ansatz}`): for `u ∉ Σ`,
`u ∈ Υ ↔ z * (w ↦ w * f w)''(z) = 0`. -/
theorem mem_kkUpsilon_radialWeighted_iff_of_notMem_kkSigma {n : ℕ} {f : ℝ → ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    (hK : ContDiffAt ℝ 2 K (‖u‖⁻¹ • u)) (hf : ContDiffAt ℝ 2 f (‖u‖ * K (‖u‖⁻¹ • u)))
    (hnot : u ∉ kkSigma (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y)))) :
    u ∈ kkUpsilon (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) ↔
      (‖u‖ * K (‖u‖⁻¹ • u)) * deriv (deriv (fun w ↦ w * f w)) (‖u‖ * K (‖u‖⁻¹ • u)) = 0 := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))
  have hK0 : K (‖u‖⁻¹ • u) ≠ 0 := (not_or.mp (mt (mem_kkSigma_comp_radialWeighted_iff hu
    (hK.differentiableAt two_ne_zero) (hf.differentiableAt two_ne_zero)).mpr hnot)).1
  have hu_eq := norm_smul_inv_smul_self hu
  let G : ℝ → ℝ := fun w ↦ w * f w
  have hev : (fun s : ℝ ↦ s * φ (s • (‖u‖⁻¹ • u))) =ᶠ[𝓝 ‖u‖]
      fun s ↦ (K (‖u‖⁻¹ • u))⁻¹ * G (s * K (‖u‖⁻¹ • u)) :=
    (lt_mem_nhds (norm_pos_iff.mpr hu)).mono fun s hs ↦ by
      obtain ⟨hsm, hunit⟩ := smul_unitVec_norm_and_dir hu hs
      dsimp only [φ, G]; rw [hunit, hsm]; field_simp [hK0]
  have hmem := mem_kkUpsilon_smul_iff_of_notMem (φ := φ) (Θ := ‖u‖⁻¹ • u) (r := ‖u‖)
    (hu_eq.symm ▸ (hf.comp u (contDiffAt_radialWeighted_norm hu hK))) (hu_eq.symm ▸ hnot)
  have hG2 : ContDiffAt ℝ 2 G (‖u‖ * K (‖u‖⁻¹ • u)) := contDiffAt_id.mul hf
  have hG_d : (fun s ↦ deriv (fun τ ↦ τ * φ (τ • (‖u‖⁻¹ • u))) s) =ᶠ[𝓝 ‖u‖]
      fun s ↦ deriv G (s * K (‖u‖⁻¹ • u)) :=
    ((Filter.EventuallyEq.deriv hev).and ((continuousAt_id.mul_const
      (K (‖u‖⁻¹ • u))).preimage_mem_nhds (eventually_differentiableAt_of_contDiffAt2 hG2))).mono
      fun s ⟨hs1, hs2⟩ ↦ by
        have hGs : DifferentiableAt ℝ (fun τ ↦ G (τ * K (‖u‖⁻¹ • u))) s :=
          hs2.comp (f := fun τ ↦ τ * K (‖u‖⁻¹ • u)) s (differentiableAt_id.mul_const _)
        dsimp only at hs1 ⊢
        rw [hs1, deriv_const_mul _ hGs, deriv_comp_mul_const (g := G) (r := s)
          (c := K (‖u‖⁻¹ • u)) hs2, mul_comm (deriv G _), ← mul_assoc, inv_mul_cancel₀ hK0,
          one_mul]
  have hd_eq : deriv (deriv (fun s ↦ s * φ (s • (‖u‖⁻¹ • u)))) ‖u‖ =
      K (‖u‖⁻¹ • u) * deriv (deriv G) (‖u‖ * K (‖u‖⁻¹ • u)) := by
    rw [hG_d.deriv_eq, deriv_comp_mul_const (differentiableAt_deriv_of_contDiffAt2 hG2), mul_comm]
  rw [hu_eq] at hmem; rw [hmem, hd_eq]
  dsimp only [G]; exact iff_of_eq (congrArg (· = 0) (by ring))

/-- Case 2 reduction of `Υ ∩ Σ` (`\re{ansatz}`): for `u ∈ Σ` (`u ≠ 0`),
`u ∈ Υ ↔ z ^ 2 * f''(z) = 0`. -/
theorem mem_kkUpsilon_radialWeighted_iff_of_mem_kkSigma {n : ℕ} {f : ℝ → ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    (hK : ContDiffAt ℝ 2 K (‖u‖⁻¹ • u)) (hf : ContDiffAt ℝ 2 f (‖u‖ * K (‖u‖⁻¹ • u)))
    (hmem : u ∈ kkSigma (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y)))) :
    u ∈ kkUpsilon (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) ↔
      (‖u‖ * K (‖u‖⁻¹ • u)) ^ 2 * deriv (deriv f) (‖u‖ * K (‖u‖⁻¹ • u)) = 0 := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))
  have hu_eq := norm_smul_inv_smul_self hu
  have hev : (fun s : ℝ ↦ φ (s • (‖u‖⁻¹ • u))) =ᶠ[𝓝 ‖u‖] fun s ↦ f (s * K (‖u‖⁻¹ • u)) :=
    (lt_mem_nhds (norm_pos_iff.mpr hu)).mono fun s hs ↦ by
      obtain ⟨hsm, hunit⟩ := smul_unitVec_norm_and_dir hu hs; dsimp only [φ]; rw [hunit, hsm]
  have hd1 : (fun s ↦ deriv (fun τ ↦ φ (τ • (‖u‖⁻¹ • u))) s) =ᶠ[𝓝 ‖u‖]
      fun s ↦ K (‖u‖⁻¹ • u) * deriv f (s * K (‖u‖⁻¹ • u)) :=
    ((Filter.EventuallyEq.deriv hev).and ((continuousAt_id.mul_const
      (K (‖u‖⁻¹ • u))).preimage_mem_nhds (eventually_differentiableAt_of_contDiffAt2 hf))).mono
      fun s ⟨hs1, hs2⟩ ↦ by
        dsimp only at hs1 ⊢
        rw [hs1, deriv_comp_mul_const (g := f) (r := s) (c := K (‖u‖⁻¹ • u)) hs2, mul_comm]
  have hd2 : deriv (deriv (fun s ↦ φ (s • (‖u‖⁻¹ • u)))) ‖u‖ =
      K (‖u‖⁻¹ • u) ^ 2 * deriv (deriv f) (‖u‖ * K (‖u‖⁻¹ • u)) := by
    have hfd : DifferentiableAt ℝ (fun τ ↦ deriv f (τ * K (‖u‖⁻¹ • u))) ‖u‖ :=
      (differentiableAt_deriv_of_contDiffAt2 hf).comp (f := fun τ ↦ τ * K (‖u‖⁻¹ • u)) ‖u‖
        (differentiableAt_id.mul_const _)
    rw [hd1.deriv_eq, deriv_const_mul _ hfd, deriv_comp_mul_const (g := deriv f) (r := ‖u‖)
      (c := K (‖u‖⁻¹ • u)) (differentiableAt_deriv_of_contDiffAt2 hf)]
    ring
  have hres := mem_kkUpsilon_smul_iff_of_mem (φ := φ) (Θ := ‖u‖⁻¹ • u) (r := ‖u‖)
    (hu_eq.symm ▸ (hf.comp u (contDiffAt_radialWeighted_norm hu hK))) (hu_eq.symm ▸ hmem)
  rw [hu_eq, hd2] at hres; rw [hres]; exact iff_of_eq (congrArg (· = 0) (by ring))

/-- Full Case 2 classification of `Υ` (`\re{ansatz}`) into `K(Θ) = 0`, `Υ ∩ Σ`, and `Υ \ Σ`. -/
theorem mem_kkUpsilon_radialWeighted_iff {n : ℕ} {f : ℝ → ℝ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) (hK : ContDiffAt ℝ 2 K (‖u‖⁻¹ • u))
    (hf : ContDiffAt ℝ 2 f (‖u‖ * K (‖u‖⁻¹ • u))) :
    u ∈ kkUpsilon (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) ↔
      K (‖u‖⁻¹ • u) = 0 ∨
        (deriv f (‖u‖ * K (‖u‖⁻¹ • u)) = 0 ∧
          (‖u‖ * K (‖u‖⁻¹ • u)) ^ 2 * deriv (deriv f) (‖u‖ * K (‖u‖⁻¹ • u)) = 0) ∨
        ((‖u‖ * K (‖u‖⁻¹ • u)) * deriv f (‖u‖ * K (‖u‖⁻¹ • u)) ≠ 0 ∧
          (‖u‖ * K (‖u‖⁻¹ • u)) * deriv (deriv (fun w ↦ w * f w)) (‖u‖ * K (‖u‖⁻¹ • u)) = 0) := by
  have hK1 := hK.differentiableAt two_ne_zero; have hf1 := hf.differentiableAt two_ne_zero
  by_cases hSig : u ∈ kkSigma (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y)))
  · rw [mem_kkUpsilon_radialWeighted_iff_of_mem_kkSigma hu hK hf hSig]
    rcases (mem_kkSigma_comp_radialWeighted_iff hu hK1 hf1).mp hSig with hK0 | hf'0
    · simp [hK0]
    · exact ⟨fun h ↦ Or.inr (Or.inl ⟨hf'0, h⟩), fun
        | Or.inl hK0 => by simp [hK0]
        | Or.inr (Or.inl ⟨_, h⟩) => h
        | Or.inr (Or.inr ⟨hbad, _⟩) => absurd (mul_eq_zero_of_right _ hf'0) hbad⟩
  · have hiff := mem_kkUpsilon_radialWeighted_iff_of_notMem_kkSigma hu hK hf hSig
    have hconj := not_or.mp (mt (mem_kkSigma_comp_radialWeighted_iff hu hK1 hf1).mpr hSig)
    simp [hiff, hconj.1, hconj.2, mt (mem_kkSigma_radialWeighted_iff hu hK1 hf1).mpr hSig]

/-- Case 3 reduction of `Υ` (`\re{ansatz}`): for `φ(u) = K(‖u‖⁻¹ • u)`,
`kkUpsilon φ = Set.univ`. -/
theorem mem_kkUpsilon_angular {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ kkUpsilon (fun y : EuclideanSpace ℝ (Fin n) ↦ K (‖y‖⁻¹ • y)) := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ K (‖y‖⁻¹ • y)
  rw [mem_kkUpsilon_iff_of_mem_kkSigma (mem_kkSigma_angular K u)]
  by_cases hu : u = 0
  · subst hu; simp
  · by_cases hDf : DifferentiableAt ℝ (fderiv ℝ φ) u
    · let g : ℝ → ℝ := fun s ↦ fderiv ℝ φ (s • u) u
      have hg_deriv : HasDerivAt g (fderiv ℝ (fderiv ℝ φ) u u u) 1 := by
        have hline : HasDerivAt (fun s : ℝ ↦ s • u) ((1 : ℝ) • u) 1 := by
          simpa using (hasDerivAt_id (1 : ℝ)).smul_const u
        have hDf1 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) u) ((1 : ℝ) • u) := by
          simpa only [one_smul] using hDf.hasFDerivAt
        have hc := ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp ((1 : ℝ) • u)
          hDf1).comp_hasDerivAt 1 hline
        simpa [Function.comp_def, g, one_smul] using hc
      have hg_zero : g =ᶠ[𝓝 (1 : ℝ)] 0 := (lt_mem_nhds one_pos).mono fun s hs ↦ by
        have hinner := inner_self_gradient_angular_eq_zero K (s • u)
        rw [real_inner_comm, inner_gradient_left, map_smul, smul_eq_mul] at hinner
        exact (mul_eq_zero.mp hinner).resolve_left hs.ne'
      exact hg_deriv.unique ((hasDerivAt_const 1 0).congr_of_eventuallyEq hg_zero)
    · rw [fderiv_zero_of_not_differentiableAt hDf]; simp

end ConverseAndSpectrumReductions

section EntropyPairs

/-- Distinguished isotropic-string entropy $\Psi(r) = \int_0^r s\, \phi(s)\, ds$. -/
def elasticEntropy (φ : ℝ → ℝ) (r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, s * φ s

theorem elasticEntropy_def (φ : ℝ → ℝ) :
    elasticEntropy φ = fun r ↦ ∫ s in (0 : ℝ)..r, s * φ s := rfl

@[simp, grind =]
theorem elasticEntropy_apply (φ : ℝ → ℝ) (r : ℝ) :
    elasticEntropy φ r = ∫ s in (0 : ℝ)..r, s * φ s := rfl

theorem elasticEntropy_zero (φ : ℝ → ℝ) : elasticEntropy φ 0 = 0 := by simp

/-- Fundamental theorem of calculus for `elasticEntropy`: for continuous `φ`,
$\Psi'(r) = r \phi(r)$. -/
theorem hasDerivAt_elasticEntropy {φ : ℝ → ℝ} (hφ : Continuous φ) (r : ℝ) :
    HasDerivAt (elasticEntropy φ) (r * φ r) r :=
  have hc : Continuous (fun s : ℝ ↦ s * φ s) := continuous_id.mul hφ
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem deriv_elasticEntropy {φ : ℝ → ℝ} (hφ : Continuous φ) (r : ℝ) :
    deriv (elasticEntropy φ) r = r * φ r := (hasDerivAt_elasticEntropy hφ r).deriv

/-- General entropy–entropy flux conservation law: for smooth `J : E → ℝ` and a polar solution
satisfying `r_t + (c r)_x = 0` and `Θ_t + c Θ_x = 0`, `(r J(Θ), c r J(Θ))` satisfies
`η_t + q_x = 0`. -/
theorem entropyPair_conservation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r c : ℝ × ℝ → ℝ} {Θ : ℝ × ℝ → E} {J : E → ℝ} {t x : ℝ}
    (hrt : DifferentiableAt ℝ (fun s ↦ r (s, x)) t)
    (hrx : DifferentiableAt ℝ (fun y ↦ r (t, y)) x)
    (hcx : DifferentiableAt ℝ (fun y ↦ c (t, y)) x)
    (hΘt : DifferentiableAt ℝ (fun s ↦ Θ (s, x)) t)
    (hΘx : DifferentiableAt ℝ (fun y ↦ Θ (t, y)) x) (hJ : DifferentiableAt ℝ J (Θ (t, x)))
    (hKKa : deriv (fun s ↦ r (s, x)) t + deriv (fun y ↦ c (t, y) * r (t, y)) x = 0)
    (hKKb : deriv (fun s ↦ Θ (s, x)) t + c (t, x) • deriv (fun y ↦ Θ (t, y)) x = 0) :
    let η : ℝ × ℝ → ℝ := fun p ↦ r p * J (Θ p)
    let q : ℝ × ℝ → ℝ := fun p ↦ c p * η p
    DifferentiableAt ℝ (fun s ↦ η (s, x)) t ∧ DifferentiableAt ℝ (fun y ↦ q (t, y)) x ∧
      deriv (fun s ↦ η (s, x)) t + deriv (fun y ↦ q (t, y)) x = 0 := by
  intro η q
  have hJt := hJ.hasFDerivAt.comp_hasDerivAt t hΘt.hasDerivAt
  have hJx := hJ.hasFDerivAt.comp_hasDerivAt x hΘx.hasDerivAt
  have hηt : HasDerivAt (fun s ↦ η (s, x)) (deriv (fun s ↦ r (s, x)) t * J (Θ (t, x)) +
      r (t, x) * fderiv ℝ J (Θ (t, x)) (deriv (fun s ↦ Θ (s, x)) t)) t :=
    hrt.hasDerivAt.fun_mul hJt
  have hq_prod : HasDerivAt (fun y ↦ q (t, y)) (deriv (fun y ↦ c (t, y) * r (t, y)) x *
      J (Θ (t, x)) + (c (t, x) * r (t, x)) *
      fderiv ℝ J (Θ (t, x)) (deriv (fun y ↦ Θ (t, y)) x)) x :=
    ((hcx.fun_mul hrx).hasDerivAt.fun_mul hJx).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp only [q, η, Function.comp_def]; ring)
  refine ⟨hηt.differentiableAt, hq_prod.differentiableAt, ?_⟩
  rw [hηt.deriv, hq_prod.deriv]
  have hlin : fderiv ℝ J (Θ (t, x)) (deriv (fun s ↦ Θ (s, x)) t) +
      c (t, x) * fderiv ℝ J (Θ (t, x)) (deriv (fun y ↦ Θ (t, y)) x) = 0 := by
    rw [← smul_eq_mul, ← map_smul, ← map_add, hKKb, map_zero]
  linear_combination J (Θ (t, x)) * hKKa + r (t, x) * hlin

/-- Entropy–entropy flux conservation for any `IsClassicalKKSol` away from `u = 0`. -/
theorem IsClassicalKKSol.entropyPair_conservation {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {S : Set (ℝ × ℝ)} (hsol : IsClassicalKKSol φ u S)
    {t x : ℝ} (htx : (t, x) ∈ S) (hne : u (t, x) ≠ 0)
    (hux : DifferentiableAt ℝ (fun y ↦ u (t, y)) x)
    (hφx : DifferentiableAt ℝ (fun y ↦ φ (u (t, y))) x)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : DifferentiableAt ℝ J (unitTheta u (t, x))) :
    let η : ℝ × ℝ → ℝ := fun p ↦ rad u p * J (unitTheta u p)
    let q : ℝ × ℝ → ℝ := fun p ↦ φ (u p) * η p
    deriv (fun s ↦ η (s, x)) t + deriv (fun y ↦ q (t, y)) x = 0 :=
  have hut := hsol.differentiableAt_time htx
  (Papers.arxiv_2607_28860.entropyPair_conservation (c := fun p ↦ φ (u p))
    (differentiableAt_rad_time hut hne) (differentiableAt_rad_space hux hne) hφx
    (differentiableAt_unitTheta_time hut hne) (differentiableAt_unitTheta_space hux hne) hJ
    (hsol.rad_eq_zero htx hux hφx hne) (hsol.unitTheta_eq_zero htx hux hφx hne)).2.2

/-- Specializing `J = 1` in `IsClassicalKKSol.entropyPair_conservation` recovers `\re{KKa}`. -/
theorem IsClassicalKKSol.rad_conservation_of_entropyPair {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)}
    {S : Set (ℝ × ℝ)} (hsol : IsClassicalKKSol φ u S) {t x : ℝ} (htx : (t, x) ∈ S)
    (hne : u (t, x) ≠ 0) (hux : DifferentiableAt ℝ (fun y ↦ u (t, y)) x)
    (hφx : DifferentiableAt ℝ (fun y ↦ φ (u (t, y))) x) :
    deriv (fun s ↦ rad u (s, x)) t + deriv (fun y ↦ φ (u (t, y)) * rad u (t, y)) x = 0 := by
  simpa using hsol.entropyPair_conservation htx hne hux hφx (differentiableAt_const (1 : ℝ))

/-- Specializing `J = K` for Case 2 `φ(u) = f (‖u‖ * K(‖u‖⁻¹ • u))` gives conservative transport
`z_t + (f(z) z)_x = 0` (`\re{test}`). -/
theorem IsClassicalKKSol.radialWeighted_conservation {n : ℕ} {f : ℝ → ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)}
    {S : Set (ℝ × ℝ)} (hsol : IsClassicalKKSol (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) u S)
    {t x : ℝ} (htx : (t, x) ∈ S) (hne : u (t, x) ≠ 0)
    (hux : DifferentiableAt ℝ (fun y ↦ u (t, y)) x)
    (hK : DifferentiableAt ℝ K (unitTheta u (t, x)))
    (hf : DifferentiableAt ℝ f (rad u (t, x) * K (unitTheta u (t, x)))) :
    let z : ℝ × ℝ → ℝ := fun p ↦ rad u p * K (unitTheta u p)
    deriv (fun s ↦ z (s, x)) t + deriv (fun y ↦ f (z (t, y)) * z (t, y)) x = 0 := by
  intro z
  exact hsol.entropyPair_conservation htx hne hux (hf.comp x ((differentiableAt_rad_space hux
    hne).mul (hK.comp x (differentiableAt_unitTheta_space hux hne)))) hK

end EntropyPairs

end Papers.arxiv_2607_28860
