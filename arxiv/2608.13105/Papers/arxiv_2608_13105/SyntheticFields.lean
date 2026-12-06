module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matvei Fedin, Kirill Gubarev, Andrey
   Morozov, "Limits of the inverse scattering problem", arXiv:2608.13105 (v1),
   https://arxiv.org/abs/2608.13105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13105.Defs
public import PaperLib.Statistics.GaussianProcess.Kernel
public import PaperLib.Analysis.Fourier.MaternSobolev
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import PaperLib.Statistics.GaussianProcess.Calibration
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Synthetic Potential-Field Families and Postprocessing Pipeline (Appendix B)

Formalizes Appendix B of `arXiv:2608.13105v1`
(`Tomography.tex:2057–2297`): RBF and Matérn Gaussian process covariances/laws, smooth truncated
Fourier series, signed axis-aligned Gaussian sums, Perlin quintic-fade noise and octave bounds,
compact elliptic harmonic wells ($C^0$ and non-$C^1$ boundary witness), normalized anisotropic
Gaussian wells, and the `tanh`-squashed masked postprocessing pipeline.

## Source correspondence

From `arXiv:2608.13105v1` (`Tomography.tex:2057–2297`): `\label{app:field-rbf}`, and
`\label{app:field-processing}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13105

open InnerProductSpace MeasureTheory Filter Topology
open scoped Matrix

section GaussianFields

/-- Anisotropic Gaussian RBF covariance kernel (`Tomography.tex:2065–2077`). -/
noncomputable def rbfFieldCovariance {d : ℕ} (σ : ℝ) (ℓ : Fin d → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  σ ^ 2 * ProbabilityTheory.gaussianRBFKernel (fun j ↦ (2 * ℓ j ^ 2)⁻¹) x.ofLp y.ofLp
theorem rbfFieldCovariance_def {d : ℕ} : rbfFieldCovariance (d := d) = fun σ ℓ x y ↦
    σ ^ 2 * ProbabilityTheory.gaussianRBFKernel (fun j ↦ (2 * ℓ j ^ 2)⁻¹) x.ofLp y.ofLp := by
  rfl
@[simp, grind =] theorem rbfFieldCovariance_apply {d : ℕ} (σ : ℝ) (ℓ : Fin d → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : rbfFieldCovariance σ ℓ x y =
      σ ^ 2 * ProbabilityTheory.gaussianRBFKernel (fun j ↦ (2 * ℓ j ^ 2)⁻¹) x.ofLp y.ofLp := by
  rfl

/-- Coordinate expansion of `rbfFieldCovariance` (`Tomography.tex:2070–2075`). -/
theorem rbfFieldCovariance_eq_exp {d : ℕ} (σ : ℝ) (ℓ : Fin d → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : rbfFieldCovariance σ ℓ x y =
      σ ^ 2 * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (x.ofLp j - y.ofLp j) ^ 2 / ℓ j ^ 2) := by
  rw [rbfFieldCovariance_apply, ProbabilityTheory.gaussianRBFKernel_def, Finset.mul_sum]
  congr 2; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- `rbfFieldCovariance σ ℓ` is a positive-semidefinite covariance kernel. -/
theorem isCovarianceKernel_rbfFieldCovariance {d : ℕ} (σ : ℝ) (ℓ : Fin d → ℝ) :
    ProbabilityTheory.IsCovarianceKernel (rbfFieldCovariance σ ℓ) := by
  have hK : ProbabilityTheory.IsCovarianceKernel
      (ProbabilityTheory.gaussianRBFKernel fun j : Fin d ↦ (2 * ℓ j ^ 2)⁻¹) := fun I ↦
    (ProbabilityTheory.posSemidef_gaussianRBFKernel fun j ↦ by positivity).submatrix Subtype.val
  exact (hK.comp WithLp.ofLp).smul (sq_nonneg σ)

/-- Canonical Gaussian-process law for the RBF field (`Tomography.tex:2065–2077`). -/
theorem rbfField_gp_law {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ) (ℓ : Fin d → ℝ) :
    ProbabilityTheory.IsMeanCovGaussianProcess
      (fun x (ω : EuclideanSpace ℝ (Fin d) → ℝ) ↦ ω x) m (rbfFieldCovariance σ ℓ)
      (ProbabilityTheory.gaussianProcessLaw m _ (isCovarianceKernel_rbfFieldCovariance σ ℓ)) :=
  ProbabilityTheory.isMeanCovGaussianProcess_gaussianProcessLaw m _

/-- Isotropic Matérn covariance kernel (`Tomography.tex:2085–2102`). -/
noncomputable def maternFieldCovariance {d : ℕ} (σ ν ℓ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  σ ^ 2 * Real.maternKernel ν (Real.sqrt (2 * ν) / ℓ) x y
theorem maternFieldCovariance_def {d : ℕ} : maternFieldCovariance (d := d) = fun σ ν ℓ x y ↦
    σ ^ 2 * Real.maternKernel ν (Real.sqrt (2 * ν) / ℓ) x y := by rfl
@[simp, grind =] theorem maternFieldCovariance_apply {d : ℕ} (σ ν ℓ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : maternFieldCovariance σ ν ℓ x y =
      σ ^ 2 * Real.maternKernel ν (Real.sqrt (2 * ν) / ℓ) x y := by rfl

/-- For $\nu > 0$ and $\ell > 0$, `maternFieldCovariance σ ν ℓ` is a covariance kernel. -/
theorem isCovarianceKernel_maternFieldCovariance {d : ℕ} (σ : ℝ) {ν ℓ : ℝ}
    (hν : 0 < ν) (hℓ : 0 < ℓ) :
    ProbabilityTheory.IsCovarianceKernel (maternFieldCovariance (d := d) σ ν ℓ) := by
  have hK : ProbabilityTheory.IsCovarianceKernel (Real.maternKernel ν (Real.sqrt (2 * ν) / ℓ) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) := fun I ↦
    (Real.posSemidef_maternKernel (E := EuclideanSpace ℝ (Fin d)) hν
      (div_pos (Real.sqrt_pos.mpr (by positivity)) hℓ)).submatrix Subtype.val
  exact hK.smul (sq_nonneg σ)

/-- Canonical Gaussian-process law for the Matérn field (`Tomography.tex:2085–2102`). -/
theorem maternField_gp_law {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ) {ν ℓ : ℝ}
    (hν : 0 < ν) (hℓ : 0 < ℓ) : ProbabilityTheory.IsMeanCovGaussianProcess
      (fun x (ω : EuclideanSpace ℝ (Fin d) → ℝ) ↦ ω x) m (maternFieldCovariance (d := d) σ ν ℓ)
      (ProbabilityTheory.gaussianProcessLaw m _
        (isCovarianceKernel_maternFieldCovariance σ hν hℓ)) :=
  ProbabilityTheory.isMeanCovGaussianProcess_gaussianProcessLaw m _

end GaussianFields

section GradientHelpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasGrad_add {f g : E → ℝ} {f' g' x : E} (hf : HasGradientAt f f' x)
    (hg : HasGradientAt g g' x) : HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact hf.hasFDerivAt.add hg.hasFDerivAt
private lemma hasGrad_sum {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (f' : ι → E) (x : E)
    (hf : ∀ i ∈ s, HasGradientAt (f i) (f' i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum fun i hi ↦ (hf i hi).hasFDerivAt
private lemma hasGrad_cmul {f : E → ℝ} {f' x : E} (c : ℝ) (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact hf.hasFDerivAt.const_mul c
private lemma hasGrad_mul {f g : E → ℝ} {f' g' x : E} (hf : HasGradientAt f f' x)
    (hg : HasGradientAt g g' x) : HasGradientAt (fun y ↦ f y * g y) (g x • f' + f x • g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul, add_comm]
  exact hf.hasFDerivAt.mul hg.hasFDerivAt
private lemma hasGrad_comp {f : E → ℝ} {g : ℝ → ℝ} {f' x : E} {g' : ℝ} (hf : HasGradientAt f f' x)
    (hg : HasDerivAt g g' (f x)) : HasGradientAt (fun y ↦ g (f y)) (g' • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt, ← show (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    g').comp (toDual ℝ E f') = toDual ℝ E (g' • f') from by ext v; simp; ring]
  exact hg.hasFDerivAt.comp x hf.hasFDerivAt
private lemma hasGrad_inner (k x : E) : HasGradientAt (fun y ↦ ⟪k, y⟫_ℝ) k x := by
  rw [hasGradientAt_iff_hasFDerivAt,
    ← show (innerSL ℝ k : E →L[ℝ] ℝ) = toDual ℝ E k from by ext v; simp]
  exact (innerSL ℝ k).hasFDerivAt
private lemma hasGrad_coord {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i)
      (EuclideanSpace.single i (1 : ℝ)) x := by
  rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i) = fun y ↦
    ⟪EuclideanSpace.single i (1 : ℝ), y⟫_ℝ from
    funext fun y ↦ by simp [EuclideanSpace.inner_single_left]]
  exact hasGrad_inner _ x

end GradientHelpers

section FourierAndGMM

/-- Truncated Fourier-series potential (`Tomography.tex:2109–2118`). -/
noncomputable def fourierPotential {d T : ℕ} (k : Fin T → EuclideanSpace ℝ (Fin d))
    (φ ξ : Fin T → ℝ) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ m : Fin T, (ξ m / (‖k m‖ ^ 2 + 1) ^ (s / 2)) * Real.sin (2 * Real.pi * ⟪k m, x⟫_ℝ + φ m)
theorem fourierPotential_def {d T : ℕ} : fourierPotential (d := d) (T := T) = fun k φ ξ s x ↦
    ∑ m : Fin T, (ξ m / (‖k m‖ ^ 2 + 1) ^ (s / 2)) *
      Real.sin (2 * Real.pi * ⟪k m, x⟫_ℝ + φ m) := by rfl
@[simp, grind =] theorem fourierPotential_apply {d T : ℕ} (k : Fin T → EuclideanSpace ℝ (Fin d))
    (φ ξ : Fin T → ℝ) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) : fourierPotential k φ ξ s x =
      ∑ m : Fin T, (ξ m / (‖k m‖ ^ 2 + 1) ^ (s / 2)) *
        Real.sin (2 * Real.pi * ⟪k m, x⟫_ℝ + φ m) := by rfl

/-- `fourierPotential k φ ξ s` is $C^\infty$-smooth everywhere (`Tomography.tex:2109–2118`). -/
theorem contDiff_fourierPotential {d T : ℕ} (k : Fin T → EuclideanSpace ℝ (Fin d))
    (φ ξ : Fin T → ℝ) (s : ℝ) : ContDiff ℝ ⊤ (fourierPotential k φ ξ s) :=
  ContDiff.sum fun m _ ↦ contDiff_const.mul <| Real.contDiff_sin.comp <|
    (contDiff_const.mul (innerSL ℝ (k m)).contDiff).add contDiff_const

/-- Exact gradient of `fourierPotential k φ ξ s` at `x`. -/
theorem hasGradientAt_fourierPotential {d T : ℕ} (k : Fin T → EuclideanSpace ℝ (Fin d))
    (φ ξ : Fin T → ℝ) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fourierPotential k φ ξ s) (∑ m : Fin T, ((2 * Real.pi * ξ m /
      (‖k m‖ ^ 2 + 1) ^ (s / 2)) * Real.cos (2 * Real.pi * ⟪k m, x⟫_ℝ + φ m)) • k m) x := by
  refine hasGrad_sum Finset.univ _ _ x fun m _ ↦ ?_
  have harg : HasGradientAt (fun y ↦ 2 * Real.pi * ⟪k m, y⟫_ℝ + φ m) ((2 * Real.pi) • k m) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact ((hasGrad_inner (k m) x).hasFDerivAt.const_mul (2 * Real.pi)).add_const (φ m)
  convert hasGrad_cmul (ξ m / (‖k m‖ ^ 2 + 1) ^ (s / 2))
    (hasGrad_comp harg (Real.hasDerivAt_sin _)) using 1
  rw [smul_smul, smul_smul]; congr 1; ring

/-- Conservative force field $-\nabla U_{\mathrm{Fourier}}(x)$ (`Tomography.tex:2109–2118`). -/
theorem fourierForce_eq_neg_gradient {d T : ℕ} (k : Fin T → EuclideanSpace ℝ (Fin d))
    (φ ξ : Fin T → ℝ) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    -gradient (fourierPotential k φ ξ s) x = -∑ m : Fin T, ((2 * Real.pi * ξ m /
      (‖k m‖ ^ 2 + 1) ^ (s / 2)) * Real.cos (2 * Real.pi * ⟪k m, x⟫_ℝ + φ m)) • k m := by
  rw [(hasGradientAt_fourierPotential k φ ξ s x).gradient]

/-- Signed sum of axis-aligned Gaussian basis functions (`Tomography.tex:2125–2140`). -/
noncomputable def gmmPotential {M : ℕ} (a : Fin M → ℝ) (c : Fin M → EuclideanSpace ℝ (Fin 2))
    (sx sy : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j : Fin M, a j * Real.exp (-(1 / 2 : ℝ) *
    ((x.ofLp 0 - (c j).ofLp 0) ^ 2 / sx j ^ 2 + (x.ofLp 1 - (c j).ofLp 1) ^ 2 / sy j ^ 2))
theorem gmmPotential_def {M : ℕ} : gmmPotential (M := M) = fun a c sx sy x ↦
    ∑ j : Fin M, a j * Real.exp (-(1 / 2 : ℝ) * ((x.ofLp 0 - (c j).ofLp 0) ^ 2 / sx j ^ 2 +
      (x.ofLp 1 - (c j).ofLp 1) ^ 2 / sy j ^ 2)) := by rfl
@[simp, grind =] theorem gmmPotential_apply {M : ℕ} (a : Fin M → ℝ)
    (c : Fin M → EuclideanSpace ℝ (Fin 2)) (sx sy : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gmmPotential a c sx sy x = ∑ j : Fin M, a j * Real.exp (-(1 / 2 : ℝ) *
      ((x.ofLp 0 - (c j).ofLp 0) ^ 2 / sx j ^ 2 +
        (x.ofLp 1 - (c j).ofLp 1) ^ 2 / sy j ^ 2)) := by rfl

/-- `gmmPotential a c sx sy` is $C^\infty$-smooth everywhere (`Tomography.tex:2125–2140`). -/
theorem contDiff_gmmPotential {M : ℕ} (a : Fin M → ℝ) (c : Fin M → EuclideanSpace ℝ (Fin 2))
    (sx sy : Fin M → ℝ) : ContDiff ℝ ⊤ (gmmPotential a c sx sy) := by
  refine ContDiff.sum fun j _ ↦ contDiff_const.mul (Real.contDiff_exp.comp ?_)
  have hc (i : Fin 2) (s : ℝ) : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (x.ofLp i - (c j).ofLp i) ^ 2 / s ^ 2) :=
    (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.sub
      contDiff_const).pow 2).div_const _
  exact contDiff_const.mul ((hc 0 (sx j)).add (hc 1 (sy j)))

/-- Exact gradient of `gmmPotential a c sx sy` at `x` (`Tomography.tex:2125–2140`). -/
theorem hasGradientAt_gmmPotential {M : ℕ} (a : Fin M → ℝ) (c : Fin M → EuclideanSpace ℝ (Fin 2))
    (sx sy : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : HasGradientAt (gmmPotential a c sx sy)
      (∑ j : Fin M, let w := a j * Real.exp (-(1 / 2 : ℝ) *
        ((x.ofLp 0 - (c j).ofLp 0) ^ 2 / sx j ^ 2 + (x.ofLp 1 - (c j).ofLp 1) ^ 2 / sy j ^ 2))
        WithLp.toLp 2 ![-w * ((x.ofLp 0 - (c j).ofLp 0) / sx j ^ 2),
          -w * ((x.ofLp 1 - (c j).ofLp 1) / sy j ^ 2)]) x := by
  refine hasGrad_sum Finset.univ _ _ x fun j _ ↦ ?_
  have hd (i : Fin 2) (s : ℝ) : HasDerivAt (fun t : ℝ ↦ (t - (c j).ofLp i) ^ 2 / s ^ 2)
      (2 * (x.ofLp i - (c j).ofLp i) / s ^ 2) (x.ofLp i) := by
    simpa [pow_one] using (((hasDerivAt_id (x.ofLp i)).sub_const _).pow 2).div_const (s ^ 2)
  have hq := hasGrad_cmul (-(1 / 2 : ℝ)) (hasGrad_add
    (hasGrad_comp (hasGrad_coord 0 x) (hd 0 (sx j)))
    (hasGrad_comp (hasGrad_coord 1 x) (hd 1 (sy j))))
  convert hasGrad_cmul (a j) (hasGrad_comp hq (Real.hasDerivAt_exp _)) using 1
  ext i; fin_cases i <;> simp [smul_add, smul_smul] <;> ring

/-- Explicit gradient formula for `gmmPotential` (`Tomography.tex:2125–2140`). -/
theorem gradient_gmmPotential {M : ℕ} (a : Fin M → ℝ) (c : Fin M → EuclideanSpace ℝ (Fin 2))
    (sx sy : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : gradient (gmmPotential a c sx sy) x =
      ∑ j : Fin M, let w := a j * Real.exp (-(1 / 2 : ℝ) *
        ((x.ofLp 0 - (c j).ofLp 0) ^ 2 / sx j ^ 2 + (x.ofLp 1 - (c j).ofLp 1) ^ 2 / sy j ^ 2))
        WithLp.toLp 2 ![-w * ((x.ofLp 0 - (c j).ofLp 0) / sx j ^ 2),
          -w * ((x.ofLp 1 - (c j).ofLp 1) / sy j ^ 2)] :=
  (hasGradientAt_gmmPotential a c sx sy x).gradient

/-- Witness showing negative weights `a_j < 0` are admissible (`Tomography.tex:2138–2140`). -/
theorem exists_gmmPotential_neg : ∃ (a : Fin 1 → ℝ) (c : Fin 1 → EuclideanSpace ℝ (Fin 2))
    (sx sy : Fin 1 → ℝ) (x : EuclideanSpace ℝ (Fin 2)), gmmPotential a c sx sy x < 0 :=
  ⟨fun _ ↦ -1, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1, 0, by simp [gmmPotential_apply]⟩

end FourierAndGMM

section PerlinFields

/-- Perlin's quintic smoothstep fade $s(u) = 6u^5 - 15u^4 + 10u^3$ (`Tomography.tex:2151`). -/
def perlinFade (u : ℝ) : ℝ := 6 * u ^ 5 - 15 * u ^ 4 + 10 * u ^ 3
theorem perlinFade_def : perlinFade = fun u ↦ 6 * u ^ 5 - 15 * u ^ 4 + 10 * u ^ 3 := by rfl
@[simp, grind =] theorem perlinFade_apply (u : ℝ) :
    perlinFade u = 6 * u ^ 5 - 15 * u ^ 4 + 10 * u ^ 3 := by rfl
theorem perlinFade_zero : perlinFade 0 = 0 := by norm_num [perlinFade_apply]
theorem perlinFade_one : perlinFade 1 = 1 := by norm_num [perlinFade_apply]
/-- Reflection symmetry $s(u) + s(1 - u) = 1$ of `perlinFade`. -/
theorem perlinFade_symm (u : ℝ) : perlinFade u + perlinFade (1 - u) = 1 := by
  simp only [perlinFade_apply]; ring
/-- On `[0, 1]`, `perlinFade u` takes values in `[0, 1]`. -/
theorem perlinFade_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    perlinFade u ∈ Set.Icc (0 : ℝ) 1 := by
  have hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ perlinFade t := fun t ht ↦ by
    rw [perlinFade_apply, show 6 * t ^ 5 - 15 * t ^ 4 + 10 * t ^ 3 =
      t ^ 3 * (6 * (t - 5 / 4) ^ 2 + 5 / 8) by ring]
    exact mul_nonneg (pow_nonneg ht 3) (by positivity)
  exact ⟨hnn u hu.1, by linarith [perlinFade_symm u, hnn (1 - u) (sub_nonneg.mpr hu.2)]⟩
private lemma hasDerivAt_perlinFade (u : ℝ) :
    HasDerivAt perlinFade (30 * u ^ 4 - 60 * u ^ 3 + 30 * u ^ 2) u := by
  rw [perlinFade_def]; convert (((hasDerivAt_pow 5 u).const_mul (6 : ℝ)).sub
    ((hasDerivAt_pow 4 u).const_mul (15 : ℝ))).add
    ((hasDerivAt_pow 3 u).const_mul (10 : ℝ)) using 1; push_cast; ring
/-- First derivative of `perlinFade` vanishes at $u = 0$. -/
theorem deriv_perlinFade_zero : deriv perlinFade 0 = 0 := by
  simpa using (hasDerivAt_perlinFade 0).deriv
/-- First derivative of `perlinFade` vanishes at $u = 1$. -/
theorem deriv_perlinFade_one : deriv perlinFade 1 = 0 :=
  (hasDerivAt_perlinFade 1).deriv.trans (by norm_num)
private lemma hasDerivAt_deriv_perlinFade (u : ℝ) :
    HasDerivAt (deriv perlinFade) (120 * u ^ 3 - 180 * u ^ 2 + 60 * u) u := by
  rw [show deriv perlinFade = fun t : ℝ ↦ 30 * t ^ 4 - 60 * t ^ 3 + 30 * t ^ 2 from
    funext fun t ↦ (hasDerivAt_perlinFade t).deriv]
  convert (((hasDerivAt_pow 4 u).const_mul (30 : ℝ)).sub
    ((hasDerivAt_pow 3 u).const_mul (60 : ℝ))).add
    ((hasDerivAt_pow 2 u).const_mul (30 : ℝ)) using 1; push_cast; ring
/-- Second derivative of `perlinFade` vanishes at $u = 0$. -/
theorem deriv_deriv_perlinFade_zero : deriv (deriv perlinFade) 0 = 0 := by
  simpa using (hasDerivAt_deriv_perlinFade 0).deriv
/-- Second derivative of `perlinFade` vanishes at $u = 1$. -/
theorem deriv_deriv_perlinFade_one : deriv (deriv perlinFade) 1 = 0 :=
  (hasDerivAt_deriv_perlinFade 1).deriv.trans (by norm_num)

/-- Multilinear Perlin interpolation weight $w_v(t)$ over corner bitvectors `v : Fin d → Bool`
(`Tomography.tex:2155–2162`). -/
def perlinWeight (d : ℕ) (t : Fin d → ℝ) (v : Fin d → Bool) : ℝ :=
  ∏ j : Fin d, if v j then perlinFade (t j) else 1 - perlinFade (t j)
theorem perlinWeight_def (d : ℕ) : perlinWeight d = fun t v ↦
    ∏ j : Fin d, if v j then perlinFade (t j) else 1 - perlinFade (t j) := by rfl
@[simp, grind =] theorem perlinWeight_apply (d : ℕ) (t : Fin d → ℝ) (v : Fin d → Bool) :
    perlinWeight d t v =
      ∏ j : Fin d, if v j then perlinFade (t j) else 1 - perlinFade (t j) := by rfl
/-- Equivalence between `Bool`-indexed `perlinWeight` and $\{0, 1\}$-coordinate form. -/
theorem perlinWeight_eq_zero_one (d : ℕ) (t : Fin d → ℝ) (v : Fin d → Bool) :
    perlinWeight d t v = ∏ j : Fin d, ((if v j then (1 : ℝ) else 0) * perlinFade (t j) +
      (1 - if v j then (1 : ℝ) else 0) * (1 - perlinFade (t j))) := by
  rw [perlinWeight_apply]; exact Finset.prod_congr rfl fun j _ ↦ by cases v j <;> simp
/-- Partition of unity: the Perlin weights over all $2^d$ corners sum to `1`. -/
theorem sum_perlinWeight (d : ℕ) (t : Fin d → ℝ) : ∑ v : Fin d → Bool, perlinWeight d t v = 1 := by
  let f : Fin d → Bool → ℝ := fun j b ↦ if b then perlinFade (t j) else 1 - perlinFade (t j)
  change ∑ v : Fin d → Bool, ∏ j : Fin d, f j (v j) = 1
  rw [← Fintype.prod_sum f]; exact Finset.prod_eq_one fun j _ ↦ by simp [f]
/-- Nonnegativity of `perlinWeight` when all coordinates lie in `[0, 1]`. -/
theorem perlinWeight_nonneg {d : ℕ} {t : Fin d → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1)
    (v : Fin d → Bool) : 0 ≤ perlinWeight d t v := by
  rw [perlinWeight_apply]; refine Finset.prod_nonneg fun j _ ↦ ?_
  have hs := perlinFade_mem_Icc (ht j); cases v j
  · exact sub_nonneg.mpr hs.2
  · exact hs.1

/-- Perlin cell interpolation at corner `n` and offset `t` (`Tomography.tex:2164–2171`). -/
noncomputable def perlinCellNoise (d : ℕ) (g : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d))
    (n : Fin d → ℤ) (t : Fin d → ℝ) : ℝ :=
  ∑ v : Fin d → Bool, perlinWeight d t v * ⟪g (fun j ↦ n j + if v j then 1 else 0),
    WithLp.toLp 2 (fun j ↦ t j - if v j then (1 : ℝ) else 0)⟫_ℝ
theorem perlinCellNoise_def (d : ℕ) : perlinCellNoise d = fun g n t ↦
    ∑ v : Fin d → Bool, perlinWeight d t v * ⟪g (fun j ↦ n j + if v j then 1 else 0),
      WithLp.toLp 2 (fun j ↦ t j - if v j then (1 : ℝ) else 0)⟫_ℝ := by rfl
@[simp, grind =] theorem perlinCellNoise_apply (d : ℕ)
    (g : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) (t : Fin d → ℝ) :
    perlinCellNoise d g n t = ∑ v : Fin d → Bool, perlinWeight d t v *
      ⟪g (fun j ↦ n j + if v j then 1 else 0),
        WithLp.toLp 2 (fun j ↦ t j - if v j then (1 : ℝ) else 0)⟫_ℝ := by rfl

/-- Single-octave Perlin gradient noise $N_{\mathrm{Perlin}}(x)$ (`Tomography.tex:2164–2171`). -/
noncomputable def perlinNoise (d : ℕ) (g : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  perlinCellNoise d g (fun j ↦ ⌊x.ofLp j⌋) (fun j ↦ x.ofLp j - (⌊x.ofLp j⌋ : ℝ))
theorem perlinNoise_def (d : ℕ) : perlinNoise d = fun g x ↦
    perlinCellNoise d g (fun j ↦ ⌊x.ofLp j⌋) (fun j ↦ x.ofLp j - (⌊x.ofLp j⌋ : ℝ)) := by rfl
@[simp, grind =] theorem perlinNoise_apply (d : ℕ) (g : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : perlinNoise d g x =
      perlinCellNoise d g (fun j ↦ ⌊x.ofLp j⌋) (fun j ↦ x.ofLp j - (⌊x.ofLp j⌋ : ℝ)) := by rfl

/-- Multiscale Perlin octave potential (`Tomography.tex:2174–2183`). -/
noncomputable def perlinPotential {d : ℕ} (a₀ ρ l : ℝ) (Q : ℕ)
    (g : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ q : Fin Q, (a₀ * ρ ^ (q : ℕ)) * perlinNoise d g ((l ^ (q : ℕ)) • x)
theorem perlinPotential_def {d : ℕ} : perlinPotential (d := d) = fun a₀ ρ l Q g x ↦
    ∑ q : Fin Q, (a₀ * ρ ^ (q : ℕ)) * perlinNoise d g ((l ^ (q : ℕ)) • x) := by rfl
@[simp, grind =] theorem perlinPotential_apply {d : ℕ} (a₀ ρ l : ℝ) (Q : ℕ)
    (g : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    perlinPotential a₀ ρ l Q g x =
      ∑ q : Fin Q, (a₀ * ρ ^ (q : ℕ)) * perlinNoise d g ((l ^ (q : ℕ)) • x) := by rfl

/-- Uniform bound $|N_{\mathrm{Perlin}}(x)| \le \sqrt{d}$ for unit gradients
(`Tomography.tex:2153–2171`). -/
theorem abs_perlinNoise_le {d : ℕ} {g : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ p, ‖g p‖ = 1) (x : EuclideanSpace ℝ (Fin d)) : |perlinNoise d g x| ≤ Real.sqrt d := by
  let n : Fin d → ℤ := fun j ↦ ⌊x.ofLp j⌋
  let t : Fin d → ℝ := fun j ↦ x.ofLp j - (n j : ℝ)
  have ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ ⟨sub_nonneg.mpr (Int.floor_le _),
    le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _))⟩
  let off : (Fin d → Bool) → EuclideanSpace ℝ (Fin d) := fun v ↦
    WithLp.toLp 2 (fun j ↦ t j - if v j then (1 : ℝ) else 0)
  have hinner : ∀ v, |⟪g (fun j ↦ n j + if v j then 1 else 0), off v⟫_ℝ| ≤ Real.sqrt d := fun v ↦ by
    have husq : ‖off v‖ ^ 2 ≤ (d : ℝ) := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ j : Fin d, ‖t j - if v j then (1 : ℝ) else 0‖ ^ 2 ≤ ∑ _j : Fin d, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by
            have htj := ht j; rw [Real.norm_eq_abs, sq_abs]; cases v j
            · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]; nlinarith [htj.1, htj.2]
            · simp only [↓reduceIte]; nlinarith [htj.1, htj.2]
        _ = d := by simp
    calc |⟪g _, off v⟫_ℝ| ≤ ‖g _‖ * ‖off v‖ := abs_real_inner_le_norm _ _
      _ ≤ Real.sqrt d := by rw [hg, one_mul]; exact Real.le_sqrt_of_sq_le husq
  rw [perlinNoise_apply, perlinCellNoise_apply]
  calc |∑ v : Fin d → Bool, perlinWeight d t v * ⟪g _, off v⟫_ℝ|
      ≤ ∑ v : Fin d → Bool, |perlinWeight d t v * ⟪g _, off v⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v : Fin d → Bool, perlinWeight d t v * Real.sqrt d := Finset.sum_le_sum fun v _ ↦ by
        rw [abs_mul, abs_of_nonneg (perlinWeight_nonneg ht v)]
        exact mul_le_mul_of_nonneg_left (hinner v) (perlinWeight_nonneg ht v)
    _ = Real.sqrt d := by rw [← Finset.sum_mul, sum_perlinWeight, one_mul]

/-- Geometric-series bound $|U_{\mathrm{Perlin}}(x)| \le |a_0|\sqrt{d}/(1 - \rho)$ for
$0 < \rho < 1$ (`Tomography.tex:2174–2183`). -/
theorem abs_perlinPotential_le {d : ℕ} (a₀ : ℝ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (l : ℝ) (Q : ℕ) {g : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} (hg : ∀ p, ‖g p‖ = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    |perlinPotential a₀ ρ l Q g x| ≤ |a₀| * Real.sqrt d / (1 - ρ) := by
  have hgeom : ∑ q : Fin Q, ρ ^ (q : ℕ) ≤ (1 - ρ)⁻¹ := by
    rw [Fin.sum_univ_eq_sum_range (fun q : ℕ ↦ ρ ^ q), geom_sum_eq hρ1.ne,
      ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (sub_pos.mpr hρ1).le)
      (sub_le_self 1 (pow_nonneg hρ0.le Q))
  rw [perlinPotential_apply]
  calc |∑ q : Fin Q, (a₀ * ρ ^ (q : ℕ)) * perlinNoise d g ((l ^ (q : ℕ)) • x)|
      ≤ ∑ q : Fin Q, |(a₀ * ρ ^ (q : ℕ)) * perlinNoise d g ((l ^ (q : ℕ)) • x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q : Fin Q, (|a₀| * Real.sqrt d) * ρ ^ (q : ℕ) := Finset.sum_le_sum fun q _ ↦ by
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hρ0.le (q : ℕ)), mul_right_comm]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_perlinNoise_le hg _) (abs_nonneg _))
          (pow_nonneg hρ0.le _)
    _ ≤ |a₀| * Real.sqrt d / (1 - ρ) := by
        rw [← Finset.mul_sum, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hgeom (by positivity)

end PerlinFields

section CompactHarmonicWells

/-- Elliptic quadratic form $q_j(x) = u_j(x)^2 / r_x^2 + v_j(x)^2 / r_y^2$ in rotated local
coordinates $(u_j, v_j)$ (`Tomography.tex:2191–2208`). -/
noncomputable def compactWellQ (θ rx ry : ℝ) (c x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Real.cos θ * (x.ofLp 0 - c.ofLp 0) + Real.sin θ * (x.ofLp 1 - c.ofLp 1)) ^ 2 / rx ^ 2 +
    (-Real.sin θ * (x.ofLp 0 - c.ofLp 0) + Real.cos θ * (x.ofLp 1 - c.ofLp 1)) ^ 2 / ry ^ 2
theorem compactWellQ_def : compactWellQ = fun θ rx ry c x ↦
    (Real.cos θ * (x.ofLp 0 - c.ofLp 0) + Real.sin θ * (x.ofLp 1 - c.ofLp 1)) ^ 2 / rx ^ 2 +
    (-Real.sin θ * (x.ofLp 0 - c.ofLp 0) + Real.cos θ * (x.ofLp 1 - c.ofLp 1)) ^ 2 / ry ^ 2 := by
  rfl
@[simp, grind =] theorem compactWellQ_apply (θ rx ry : ℝ) (c x : EuclideanSpace ℝ (Fin 2)) :
    compactWellQ θ rx ry c x =
      (Real.cos θ * (x.ofLp 0 - c.ofLp 0) + Real.sin θ * (x.ofLp 1 - c.ofLp 1)) ^ 2 / rx ^ 2 +
      (-Real.sin θ * (x.ofLp 0 - c.ofLp 0) + Real.cos θ * (x.ofLp 1 - c.ofLp 1)) ^ 2 / ry ^ 2 :=
  by rfl

/-- Compactly supported elliptic harmonic wells (`Tomography.tex:2212–2219`). -/
noncomputable def compactHarmonicPotential {M : ℕ} (a : Fin M → ℝ)
    (c : Fin M → EuclideanSpace ℝ (Fin 2)) (θ rx ry : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -∑ j : Fin M, a j * max (1 - compactWellQ (θ j) (rx j) (ry j) (c j) x) 0
theorem compactHarmonicPotential_def {M : ℕ} : compactHarmonicPotential (M := M) =
    fun a c θ rx ry x ↦
      -∑ j : Fin M, a j * max (1 - compactWellQ (θ j) (rx j) (ry j) (c j) x) 0 := by rfl
@[simp, grind =] theorem compactHarmonicPotential_apply {M : ℕ} (a : Fin M → ℝ)
    (c : Fin M → EuclideanSpace ℝ (Fin 2)) (θ rx ry : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : compactHarmonicPotential a c θ rx ry x =
      -∑ j : Fin M, a j * max (1 - compactWellQ (θ j) (rx j) (ry j) (c j) x) 0 := by rfl

/-- `compactHarmonicPotential` vanishes outside the union of elliptic supports
(`Tomography.tex:2219`). -/
theorem compactHarmonicPotential_eq_zero_outside {M : ℕ} (a : Fin M → ℝ)
    (c : Fin M → EuclideanSpace ℝ (Fin 2)) (θ rx ry : Fin M → ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ j : Fin M, 1 ≤ compactWellQ (θ j) (rx j) (ry j) (c j) x) :
    compactHarmonicPotential a c θ rx ry x = 0 := by
  rw [compactHarmonicPotential_apply, Finset.sum_eq_zero fun j _ ↦ by
    rw [max_eq_right (sub_nonpos.mpr (hx j)), mul_zero], neg_zero]

/-- `compactHarmonicPotential` is globally continuous ($C^0$) (`Tomography.tex:2219`). -/
theorem continuous_compactHarmonicPotential {M : ℕ} (a : Fin M → ℝ)
    (c : Fin M → EuclideanSpace ℝ (Fin 2)) (θ rx ry : Fin M → ℝ) :
    Continuous (compactHarmonicPotential a c θ rx ry) := by
  have hc (i : Fin 2) : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  have hq (j : Fin M) : Continuous (fun x ↦ compactWellQ (θ j) (rx j) (ry j) (c j) x) := by
    simp only [compactWellQ_apply]; fun_prop
  rw [compactHarmonicPotential_def]; fun_prop

/-- Non-differentiability across the support boundary at `(1, 0)` for a unit circular well
(`Tomography.tex:2219`). -/
theorem not_differentiableAt_compactHarmonicPotential_boundary :
    ¬ DifferentiableAt ℝ (compactHarmonicPotential (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)) (WithLp.toLp 2 ![(1 : ℝ), 0]) := by
  intro hdiff
  set U := compactHarmonicPotential (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 0)
    (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • x₀
  have hγ : HasDerivAt γ x₀ 1 := by simpa [γ] using (hasDerivAt_id (1 : ℝ)).smul_const x₀
  have hg : HasDerivAt (U ∘ γ) (fderiv ℝ U x₀ x₀) 1 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hγ (by simp [γ])
  have hUγ : ∀ t : ℝ, (U ∘ γ) t = -max (1 - t ^ 2) 0 := fun t ↦ by simp [U, γ, x₀]
  have hUγ1 : (U ∘ γ) 1 = 0 := by rw [hUγ 1]; norm_num
  have hright : HasDerivWithinAt (U ∘ γ) 0 (Set.Ioi 1) 1 :=
    (hasDerivWithinAt_const (1 : ℝ) (Set.Ioi 1) 0).congr_of_eventuallyEq (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : (1 : ℝ) < t)
      rw [hUγ t, max_eq_right (by nlinarith), neg_zero]) hUγ1
  have hleft : HasDerivWithinAt (U ∘ γ) 2 (Set.Iio 1) 1 := by
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) 2 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).sub_const 1
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [hUγ1]; norm_num)
    filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds zero_lt_one))
      self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht.1; have ht1 : t < 1 := ht.2
    rw [hUγ t, max_eq_left (by nlinarith)]; ring
  have h0 : fderiv ℝ U x₀ x₀ = 0 := (hg.hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Ioi 1)).symm.trans (hright.derivWithin (uniqueDiffWithinAt_Ioi 1))
  have h2 : fderiv ℝ U x₀ x₀ = 2 := (hg.hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Iio 1)).symm.trans (hleft.derivWithin (uniqueDiffWithinAt_Iio 1))
  linarith

end CompactHarmonicWells

section AnisotropicGaussianWells

/-- Planar rotation matrix $Q(\theta)$ with columns `unitNormal θ` and `unitTangent θ`
(`Tomography.tex:2238–2247`). -/
noncomputable def anisoRotMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if j = 0 then (unitNormal θ).ofLp i else (unitTangent θ).ofLp i
theorem anisoRotMatrix_def : anisoRotMatrix = fun θ ↦ Matrix.of fun i j : Fin 2 ↦
    if j = 0 then (unitNormal θ).ofLp i else (unitTangent θ).ofLp i := by rfl
@[simp, grind =] theorem anisoRotMatrix_apply (θ : ℝ) (i j : Fin 2) : anisoRotMatrix θ i j =
    if j = 0 then (unitNormal θ).ofLp i else (unitTangent θ).ofLp i := by rfl

private lemma anisoRotMatrix_orth (θ : ℝ) :
    (anisoRotMatrix θ)ᵀ * anisoRotMatrix θ = 1 ∧ anisoRotMatrix θ * (anisoRotMatrix θ)ᵀ = 1 := by
  refine ⟨?_, ?_⟩ <;>
  · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> dsimp <;>
      simp only [anisoRotMatrix_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, Fin.zero_eta,
        Fin.mk_one, Fin.isValue, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, ↓reduceIte,
        unitNormal_ofLp_zero, unitNormal_ofLp_one, unitTangent_ofLp_zero, unitTangent_ofLp_one] <;>
      nlinarith [Real.cos_sq_add_sin_sq θ]

/-- Anisotropic Gaussian shape matrix (`Tomography.tex:2238–2247`). -/
noncomputable def anisoShapeMatrix (θ ℓ₁ ℓ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  anisoRotMatrix θ * Matrix.diagonal ![ℓ₁ ^ 2, ℓ₂ ^ 2] * (anisoRotMatrix θ)ᵀ
theorem anisoShapeMatrix_def : anisoShapeMatrix = fun θ ℓ₁ ℓ₂ ↦
    anisoRotMatrix θ * Matrix.diagonal ![ℓ₁ ^ 2, ℓ₂ ^ 2] * (anisoRotMatrix θ)ᵀ := by rfl
@[simp, grind =] theorem anisoShapeMatrix_apply (θ ℓ₁ ℓ₂ : ℝ) : anisoShapeMatrix θ ℓ₁ ℓ₂ =
    anisoRotMatrix θ * Matrix.diagonal ![ℓ₁ ^ 2, ℓ₂ ^ 2] * (anisoRotMatrix θ)ᵀ := by rfl

/-- Closed disk $D_{0.78} = \{x \in \mathbb{R}^2 : \|x\| \le 0.78\}$ (`Tomography.tex:2228–2234`).
-/
noncomputable def anisoCenterDisk : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (78 / 100)
theorem anisoCenterDisk_def :
    anisoCenterDisk = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (78 / 100) := by rfl
theorem mem_anisoCenterDisk_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ anisoCenterDisk ↔ ‖x‖ ≤ 78 / 100 := by simp [anisoCenterDisk_def, dist_zero_right]

/-- Exact inverse of `anisoShapeMatrix θ ℓ₁ ℓ₂` when `ℓ₁ ≠ 0` and `ℓ₂ ≠ 0`. -/
theorem anisoShapeMatrix_inv (θ : ℝ) {ℓ₁ ℓ₂ : ℝ} (h₁ : ℓ₁ ≠ 0) (h₂ : ℓ₂ ≠ 0) :
    (anisoShapeMatrix θ ℓ₁ ℓ₂)⁻¹ =
      anisoRotMatrix θ * Matrix.diagonal ![ℓ₁⁻¹ ^ 2, ℓ₂⁻¹ ^ 2] * (anisoRotMatrix θ)ᵀ := by
  have hdiag : Matrix.diagonal ![ℓ₁ ^ 2, ℓ₂ ^ 2] * Matrix.diagonal ![ℓ₁⁻¹ ^ 2, ℓ₂⁻¹ ^ 2] = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [h₁, h₂]
  refine Matrix.inv_eq_right_inv ?_; dsimp [anisoShapeMatrix]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (anisoRotMatrix θ)ᵀ,
    ← Matrix.mul_assoc (anisoRotMatrix θ)ᵀ, (anisoRotMatrix_orth θ).1, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal _), hdiag, Matrix.one_mul, (anisoRotMatrix_orth θ).2]

/-- Principal-axis expansion of $v^T \Sigma^{-1} v$. -/
theorem quadForm_anisoShapeMatrix_inv (θ : ℝ) {ℓ₁ ℓ₂ : ℝ} (h₁ : ℓ₁ ≠ 0) (h₂ : ℓ₂ ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) :
    v.ofLp ⬝ᵥ ((anisoShapeMatrix θ ℓ₁ ℓ₂)⁻¹ *ᵥ v.ofLp) =
      ⟪unitNormal θ, v⟫_ℝ ^ 2 / ℓ₁ ^ 2 + ⟪unitTangent θ, v⟫_ℝ ^ 2 / ℓ₂ ^ 2 := by
  rw [anisoShapeMatrix_inv θ h₁ h₂]
  set Q := anisoRotMatrix θ; set y := Qᵀ *ᵥ v.ofLp
  have hrot : v.ofLp ⬝ᵥ ((Q * Matrix.diagonal ![ℓ₁⁻¹ ^ 2, ℓ₂⁻¹ ^ 2] * Qᵀ) *ᵥ v.ofLp) =
      y ⬝ᵥ (Matrix.diagonal ![ℓ₁⁻¹ ^ 2, ℓ₂⁻¹ ^ 2] *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  have hy0 : y 0 = ⟪unitNormal θ, v⟫_ℝ := by
    simp [y, Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two, PiLp.inner_apply, mul_comm]
  have hy1 : y 1 = ⟪unitTangent θ, v⟫_ℝ := by
    simp [y, Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two, PiLp.inner_apply, mul_comm]
  rw [hrot, dotProduct, Fin.sum_univ_two]
  simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one, hy0, hy1]; ring

/-- Normalized sum of anisotropic Gaussian wells (`Tomography.tex:2250–2271`). -/
noncomputable def anisoGaussianPotential {K : ℕ} (a : Fin K → ℝ)
    (c : Fin K → EuclideanSpace ℝ (Fin 2)) (θ ℓ₁ ℓ₂ : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(∑ j : Fin K, a j * Real.exp (-(1 / 2 : ℝ) * ((x - c j).ofLp ⬝ᵥ
    ((anisoShapeMatrix (θ j) (ℓ₁ j) (ℓ₂ j))⁻¹ *ᵥ (x - c j).ofLp)))) / ∑ j : Fin K, a j
theorem anisoGaussianPotential_def {K : ℕ} : anisoGaussianPotential (K := K) =
    fun a c θ ℓ₁ ℓ₂ x ↦ -(∑ j : Fin K, a j * Real.exp (-(1 / 2 : ℝ) * ((x - c j).ofLp ⬝ᵥ
      ((anisoShapeMatrix (θ j) (ℓ₁ j) (ℓ₂ j))⁻¹ *ᵥ (x - c j).ofLp)))) / ∑ j : Fin K, a j := by
  rfl
@[simp, grind =] theorem anisoGaussianPotential_apply {K : ℕ} (a : Fin K → ℝ)
    (c : Fin K → EuclideanSpace ℝ (Fin 2)) (θ ℓ₁ ℓ₂ : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : anisoGaussianPotential a c θ ℓ₁ ℓ₂ x =
      -(∑ j : Fin K, a j * Real.exp (-(1 / 2 : ℝ) * ((x - c j).ofLp ⬝ᵥ
        ((anisoShapeMatrix (θ j) (ℓ₁ j) (ℓ₂ j))⁻¹ *ᵥ (x - c j).ofLp)))) /
      ∑ j : Fin K, a j := by rfl

/-- `anisoGaussianPotential a c θ ℓ₁ ℓ₂` is $C^\infty$-smooth everywhere. -/
theorem contDiff_anisoGaussianPotential {K : ℕ} (a : Fin K → ℝ)
    (c : Fin K → EuclideanSpace ℝ (Fin 2)) (θ ℓ₁ ℓ₂ : Fin K → ℝ) :
    ContDiff ℝ ⊤ (anisoGaussianPotential a c θ ℓ₁ ℓ₂) := by
  rw [anisoGaussianPotential_def]
  refine (ContDiff.neg (ContDiff.sum fun j _ ↦
    contDiff_const.mul (Real.contDiff_exp.comp ?_))).div_const _
  set M := (anisoShapeMatrix (θ j) (ℓ₁ j) (ℓ₂ j))⁻¹
  have hc (i : Fin 2) : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x - c j).ofLp i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.sub contDiff_const
  simp_rw [dotProduct, Matrix.mulVec]
  exact contDiff_const.mul
    (ContDiff.sum fun i _ ↦ (hc i).mul (ContDiff.sum fun r _ ↦ contDiff_const.mul (hc r)))

/-- Bounded negative range $-1 \le U_{\mathrm{AG}}(x) < 0$ (`Tomography.tex:2250–2271`). -/
theorem anisoGaussianPotential_range {K : ℕ} (hK : 0 < K) {a : Fin K → ℝ}
    (ha : ∀ j, 0 < a j) (c : Fin K → EuclideanSpace ℝ (Fin 2)) (θ : Fin K → ℝ)
    {ℓ₁ ℓ₂ : Fin K → ℝ} (hℓ₁ : ∀ j, 0 < ℓ₁ j) (hℓ₂ : ∀ j, 0 < ℓ₂ j)
    (x : EuclideanSpace ℝ (Fin 2)) :
    -1 ≤ anisoGaussianPotential a c θ ℓ₁ ℓ₂ x ∧ anisoGaussianPotential a c θ ℓ₁ ℓ₂ x < 0 := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hden : 0 < ∑ j : Fin K, a j := Finset.sum_pos (fun j _ ↦ ha j) Finset.univ_nonempty
  have hterm_le : ∀ j, a j * Real.exp (-(1 / 2 : ℝ) * ((x - c j).ofLp ⬝ᵥ
      ((anisoShapeMatrix (θ j) (ℓ₁ j) (ℓ₂ j))⁻¹ *ᵥ (x - c j).ofLp))) ≤ a j := fun j ↦ by
    have hq : 0 ≤ (x - c j).ofLp ⬝ᵥ
        ((anisoShapeMatrix (θ j) (ℓ₁ j) (ℓ₂ j))⁻¹ *ᵥ (x - c j).ofLp) := by
      rw [quadForm_anisoShapeMatrix_inv (θ j) (hℓ₁ j).ne' (hℓ₂ j).ne']; positivity
    exact mul_le_of_le_one_right (ha j).le (Real.exp_le_one_iff.mpr (by nlinarith))
  have hnum_pos : 0 < ∑ j : Fin K, a j * Real.exp (-(1 / 2 : ℝ) * ((x - c j).ofLp ⬝ᵥ
      ((anisoShapeMatrix (θ j) (ℓ₁ j) (ℓ₂ j))⁻¹ *ᵥ (x - c j).ofLp))) :=
    Finset.sum_pos (fun j _ ↦ mul_pos (ha j) (Real.exp_pos _)) Finset.univ_nonempty
  rw [anisoGaussianPotential_apply]
  refine ⟨?_, div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum_pos) hden⟩
  rw [neg_div, neg_le_neg_iff, div_le_one hden]; exact Finset.sum_le_sum fun j _ ↦ hterm_le j

/-- Positive scaling invariance of `anisoGaussianPotential` under `r • a` (`r > 0`). -/
theorem anisoGaussianPotential_smul {K : ℕ} {r : ℝ} (hr : 0 < r) (a : Fin K → ℝ)
    (c : Fin K → EuclideanSpace ℝ (Fin 2)) (θ ℓ₁ ℓ₂ : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    anisoGaussianPotential (r • a) c θ ℓ₁ ℓ₂ x = anisoGaussianPotential a c θ ℓ₁ ℓ₂ x := by
  simp only [anisoGaussianPotential_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum, neg_mul_eq_mul_neg]
  exact mul_div_mul_left _ _ hr.ne'

/-- Non-vacuity witness for `anisoGaussianPotential` with centers in `anisoCenterDisk`. -/
theorem exists_anisoGaussianPotential_witness : ∃ (a : Fin 2 → ℝ)
    (c : Fin 2 → EuclideanSpace ℝ (Fin 2)) (θ ℓ₁ ℓ₂ : Fin 2 → ℝ), (∀ j, 0 < a j) ∧
      (∀ j, c j ∈ anisoCenterDisk) ∧ (∀ j, 0 < ℓ₁ j) ∧ (∀ j, 0 < ℓ₂ j) ∧
        ∀ x, -1 ≤ anisoGaussianPotential a c θ ℓ₁ ℓ₂ x ∧
          anisoGaussianPotential a c θ ℓ₁ ℓ₂ x < 0 :=
  ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ zero_lt_one,
    fun _ ↦ by rw [mem_anisoCenterDisk_iff, norm_zero]; norm_num, fun _ ↦ zero_lt_one,
    fun _ ↦ zero_lt_one, fun x ↦ anisoGaussianPotential_range (by decide)
      (fun _ ↦ zero_lt_one) _ _ (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) x⟩

end AnisotropicGaussianWells

section PostprocessingPipeline

/-- Processed scalar potential (`Tomography.tex:2278–2291`). -/
noncomputable def processedPotential (A α μ σ : ℝ)
    (M_BC M_disk U_raw : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  A * M_BC x * M_disk x * Real.tanh (α * (U_raw x - μ) / σ)
theorem processedPotential_def : processedPotential = fun A α μ σ M_BC M_disk U_raw x ↦
    A * M_BC x * M_disk x * Real.tanh (α * (U_raw x - μ) / σ) := by rfl
@[simp, grind =] theorem processedPotential_apply (A α μ σ : ℝ)
    (M_BC M_disk U_raw : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    processedPotential A α μ σ M_BC M_disk U_raw x =
      A * M_BC x * M_disk x * Real.tanh (α * (U_raw x - μ) / σ) := by rfl

/-- Jointly computed conservative force field $\mathbf{F}(x) = -\nabla U(x)$
(`Tomography.tex:2292–2296`). -/
noncomputable def processedForce (A α μ σ : ℝ)
    (M_BC M_disk U_raw : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := -gradient (processedPotential A α μ σ M_BC M_disk U_raw) x
theorem processedForce_def : processedForce = fun A α μ σ M_BC M_disk U_raw x ↦
    -gradient (processedPotential A α μ σ M_BC M_disk U_raw) x := by rfl
@[simp, grind =] theorem processedForce_apply (A α μ σ : ℝ)
    (M_BC M_disk U_raw : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    processedForce A α μ σ M_BC M_disk U_raw x =
      -gradient (processedPotential A α μ σ M_BC M_disk U_raw) x := by rfl

/-- Amplitude bound $|U(x)| \le |A|$ when $M_{\mathrm{BC}}(x), M_{\mathrm{disk}}(x) \in [0, 1]$
(`Tomography.tex:2278–2291`). -/
theorem abs_processedPotential_le (A α μ σ : ℝ)
    {M_BC M_disk U_raw : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hBC : M_BC x ∈ Set.Icc (0 : ℝ) 1) (hdisk : M_disk x ∈ Set.Icc (0 : ℝ) 1) :
    |processedPotential A α μ σ M_BC M_disk U_raw x| ≤ |A| := by
  set z := α * (U_raw x - μ) / σ
  have htanh : |Real.tanh z| ≤ 1 :=
    abs_le.mpr ⟨(Real.neg_one_lt_tanh z).le, (Real.tanh_lt_one z).le⟩
  rw [processedPotential_apply, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg hBC.1, abs_of_nonneg hdisk.1]
  calc |A| * M_BC x * M_disk x * |Real.tanh z| ≤ |A| * 1 * 1 * 1 := mul_le_mul (mul_le_mul
        (mul_le_mul_of_nonneg_left hBC.2 (abs_nonneg A)) hdisk.2 hdisk.1 (by positivity))
        htanh (abs_nonneg _) (by positivity)
    _ = |A| := by ring

/-- Smoothness of `processedPotential` when the masks and raw potential are $C^\infty$. -/
theorem contDiff_processedPotential (A α μ σ : ℝ)
    {M_BC M_disk U_raw : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hBC : ContDiff ℝ ⊤ M_BC) (hDisk : ContDiff ℝ ⊤ M_disk) (hU : ContDiff ℝ ⊤ U_raw) :
    ContDiff ℝ ⊤ (processedPotential A α μ σ M_BC M_disk U_raw) := by
  rw [processedPotential_def]
  exact (((contDiff_const.mul hBC).mul hDisk).mul
    (Real.contDiff_tanh.comp ((contDiff_const.mul (hU.sub contDiff_const)).div_const σ)))

/-- Joint gradient of `processedPotential` by the product and chain rules
(`Tomography.tex:2278–2296`). -/
theorem hasGradientAt_processedPotential (A α μ σ : ℝ)
    {M_BC M_disk U_raw : EuclideanSpace ℝ (Fin 2) → ℝ} {gBC gDisk gU x : EuclideanSpace ℝ (Fin 2)}
    (hBC : HasGradientAt M_BC gBC x) (hDisk : HasGradientAt M_disk gDisk x)
    (hU : HasGradientAt U_raw gU x) :
    HasGradientAt (processedPotential A α μ σ M_BC M_disk U_raw)
      ((A * M_disk x * Real.tanh (α * (U_raw x - μ) / σ)) • gBC +
        (A * M_BC x * Real.tanh (α * (U_raw x - μ) / σ)) • gDisk +
        (A * M_BC x * M_disk x *
          (α / σ / Real.cosh (α * (U_raw x - μ) / σ) ^ 2)) • gU) x := by
  set z := α * (U_raw x - μ) / σ
  have hz : HasGradientAt (fun y ↦ α * (U_raw y - μ) / σ) ((α / σ) • gU) x := by
    have h1 : HasGradientAt (fun y ↦ U_raw y - μ) gU x := by
      simpa [hasGradientAt_iff_hasFDerivAt] using hU.hasFDerivAt.sub_const μ
    convert hasGrad_cmul (α / σ) h1 using 1; ext y; ring
  have htanh : HasGradientAt (fun y ↦ Real.tanh (α * (U_raw y - μ) / σ))
      ((1 / Real.cosh z ^ 2 * (α / σ)) • gU) x := by
    simpa [smul_smul] using hasGrad_comp hz (Real.hasDerivAt_tanh z)
  have hfun : processedPotential A α μ σ M_BC M_disk U_raw =
      fun y ↦ A * ((M_BC y * M_disk y) * Real.tanh (α * (U_raw y - μ) / σ)) := by
    ext y; rw [processedPotential_apply]; ring
  rw [hfun]; convert hasGrad_cmul A (hasGrad_mul (hasGrad_mul hBC hDisk) htanh) using 1
  simp only [smul_add, smul_smul, add_assoc]
  congr 1; · (congr 1; ring)
  · congr 1 <;> congr 1 <;> ring

/-- Joint conservative force formula for `processedForce` (`Tomography.tex:2292–2296`). -/
theorem processedForce_eq (A α μ σ : ℝ)
    {M_BC M_disk U_raw : EuclideanSpace ℝ (Fin 2) → ℝ} {gBC gDisk gU x : EuclideanSpace ℝ (Fin 2)}
    (hBC : HasGradientAt M_BC gBC x) (hDisk : HasGradientAt M_disk gDisk x)
    (hU : HasGradientAt U_raw gU x) : processedForce A α μ σ M_BC M_disk U_raw x =
      -((A * M_disk x * Real.tanh (α * (U_raw x - μ) / σ)) • gBC +
        (A * M_BC x * Real.tanh (α * (U_raw x - μ) / σ)) • gDisk +
        (A * M_BC x * M_disk x *
          (α / σ / Real.cosh (α * (U_raw x - μ) / σ) ^ 2)) • gU) := by
  rw [processedForce_apply, (hasGradientAt_processedPotential A α μ σ hBC hDisk hU).gradient]

end PostprocessingPipeline

end Papers.arxiv_2608_13105
