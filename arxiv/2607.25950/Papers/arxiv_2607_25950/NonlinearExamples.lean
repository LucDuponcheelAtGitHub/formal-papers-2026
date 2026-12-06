module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christopher W. Curtis and David M. Bortz,
"Weak-form Extended Dynamic Mode Decomposition", arXiv:2607.25950 (v1),
https://arxiv.org/abs/2607.25950. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.KolmogorovGenerator
public import PaperLib.Topology.MetricSpace.HausdorffLp
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Nonlinear Benchmark Systems, Itô Operator Shift, and Reduced-Order WEDMD Forecasting

This module formalizes the nonlinear dynamical benchmark systems, bivariate monomial observable
dictionaries, stochastic Itô–Kolmogorov generator shift analysis, reduced-order modal forecasting
regression, and directed spectral deviation analysis for Weak-form Extended Dynamic Mode
Decomposition (WEDMD) from Sections 2.3 and 3 of Christopher W. Curtis and David M. Bortz,
*Weak-form Extended Dynamic Mode Decomposition* (`arXiv:2607.25950v1`).

## Main declarations

- **Bivariate monomial observable dictionary and Hessian formulas**:
  - `bivarMonomialIdxEquiv`: row-major index equivalence `(l₁, l₂) ↦ (nOrd + 1) * l₁ + l₂`
    between `Fin (nOrd + 1) × Fin (nOrd + 1)` and `Fin ((nOrd + 1) ^ 2)`.
  - `bivarMonomial`, `bivarMonomialDict`, `bivarMonomialDictComplex`:
    smooth bivariate monomial observables `x₀ ^ l₁ * x₁ ^ l₂` on `EuclideanSpace ℝ (Fin 2)`,
    together with `contDiff_bivarMonomial`, `fderiv_bivarMonomial_apply`, and
    exact entries `hessianMatrix_bivarMonomial` for the canonical spatial Hessian
    `TauCeti.PDE.hessianMatrix` (`PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain`).
- **Damped Duffing oscillator**:
  - `dampedDuffingVecField`, `dampedDuffingJacobianZero`, `dampedDuffingEnergy`: vector field
    `(y₁, -y₀ + y₀³ / 6 - μ y₁)`, smoothness `contDiff_dampedDuffingVecField`, equilibrium
    classification `dampedDuffingVecField_eq_zero_iff`, linearization at `0` with trace `-μ`,
    determinant `1`, and stable spiral eigenvalues `(-μ ± i √(4 - μ²)) / 2` for `0 < μ < 2`
    (`hasEigenvalue_dampedDuffingJacobianZero_iff`,
    `re_eigenvalue_dampedDuffingJacobianZero_neg`), mechanical energy Lie dissipation
    `-μ y₁² ≤ 0` (`fderiv_dampedDuffingEnergy_dampedDuffingVecField`) and trajectory monotonicity
    (`antitoneOn_dampedDuffingEnergy_of_hasDerivAt`), and non-invariance of finite-order
    bivariate monomial subspaces (`not_mem_span_bivarMonomialDict_dampedDuffing`,
    `exists_mem_span_bivarMonomialDict_dampedDuffing_not_mem`).
- **Van der Pol oscillator**:
  - `vanDerPolVecField`, `vanDerPolJacobianZero`: vector field
    `(y₁, μ (1 - y₀²) y₁ - y₀)`, smoothness `contDiff_vanDerPolVecField`, unique
    equilibrium `0` for all `μ : ℝ` (`vanDerPolVecField_eq_zero_iff`), linearization at
    `0` with trace `μ`, determinant `1`, and unstable spiral eigenvalues `(μ ± i √(4 - μ²)) / 2`
    for `0 < μ < 2` (`hasEigenvalue_vanDerPolJacobianZero_iff`,
    `re_eigenvalue_vanDerPolJacobianZero_pos`), and non-invariance of finite-order
    bivariate monomial subspaces (`not_mem_span_bivarMonomialDict_vanDerPol`,
    `exists_mem_span_bivarMonomialDict_vanDerPol_not_mem`).
- **Itô diffusion shift and Kolmogorov backward generator**:
  - `itoKolmogorovGen`: Kolmogorov backward generator of `dy = f(y) dt + C dW_t` defined via
    `ProbabilityTheory.kolmogorovOperator` and `TauCeti.PDE.hessianMatrix`, exact trace and
    divergence decompositions (`itoKolmogorovGen_eq_fderiv_add_trace`,
    `itoKolmogorovGen_eq_fderiv_add_div`), identical vanishing of the Itô correction on canonical
    coordinate and affine observables (`hessianMatrix_coord`, `itoKolmogorovGen_coord`,
    `hessianMatrix_affine`, `itoKolmogorovGen_affine`), closed-form isotropic shift on bivariate
    monomials (`itoKolmogorovGen_isotropic_bivarMonomial_sub_fderiv`), and nonzero deterministic
    operator shift `σ² ≠ 0` on `bivarMonomial 2 0` for both stochastic Duffing and stochastic
    Van der Pol (`itoKolmogorovGen_dampedDuffing_bivarMonomial_two_zero_shift`,
    `itoKolmogorovGen_vanDerPol_bivarMonomial_two_zero_shift`).
- **Reduced-order Koopman forecasting and Frobenius least-squares regression**:
  - `wedmdFilteredModes`, `wedmdReducedOrderForecast`: mode-error filtering set and reduced-order
    modal forecast `Θ(x) W_r exp(t Λ_r) K`, together with Frobenius-norm Pythagorean identity
    `frobenius_norm_sub_mul_pinv_sq_add`, global optimality `frobenius_norm_sub_mul_pinv_le`, and
    minimum-norm uniqueness `frobenius_norm_pinv_mul_minimal` of `Z.pinv * Y`.
- **Directed spectral deviation**:
  - `spectralDirectedDist`: directed Hausdorff spectral semidistance
    `max_l min_n ‖σ_ns l - σ_cl n‖`, exact identification
    `spectralDirectedDist_eq_directedHausdorffDist` with canonical `Metric.directedHausdorffDist`
    (`PaperLib.Topology.MetricSpace.HausdorffLp`), nonnegativity, reflexivity, zero-iff-subset
    characterization `spectralDirectedDist_eq_zero_iff`, directed triangle inequality
    `spectralDirectedDist_triangle`, perturbation Lipschitz bound `spectralDirectedDist_add_le`,
    and explicit `Fin 2` asymmetry witness `spectralDirectedDist_fin_two_asymmetric`.

## Source correspondence

- `main.tex` (`arXiv:2607.25950v1`):
  - Section 2.3 (Analysis of Linear Systems, lines 384–401): `itoKolmogorovGen`,
    `itoKolmogorovGen_eq_fderiv_add_trace`, `itoKolmogorovGen_eq_fderiv_add_div`,
    `hessianMatrix_coord`, `itoKolmogorovGen_coord`, `hessianMatrix_affine`,
    `itoKolmogorovGen_affine`, `itoKolmogorovGen_isotropic_bivarMonomial_sub_fderiv`.
  - Section 3 (lines 445–448): `bivarMonomialIdxEquiv`, `bivarMonomial`, `bivarMonomialDict`,
    `bivarMonomialDictComplex`, `contDiff_bivarMonomial`, `fderiv_bivarMonomial_apply`,
    `hessianMatrix_bivarMonomial`.
  - Section 3.1 (lines 451–527): `dampedDuffingVecField`, `dampedDuffingVecField_eq_zero_iff`,
    `dampedDuffingJacobianZero`, `hasEigenvalue_dampedDuffingJacobianZero_iff`,
    `dampedDuffingEnergy`, `fderiv_dampedDuffingEnergy_dampedDuffingVecField`,
    `antitoneOn_dampedDuffingEnergy_of_hasDerivAt`,
    `not_mem_span_bivarMonomialDict_dampedDuffing`, `wedmdFilteredModes`,
    `wedmdReducedOrderForecast`, `frobenius_norm_sub_mul_pinv_sq_add`,
    `frobenius_norm_sub_mul_pinv_le`, `itoKolmogorovGen_dampedDuffing_bivarMonomial_two_zero_shift`,
    `spectralDirectedDist`, `spectralDirectedDist_eq_directedHausdorffDist`,
    `spectralDirectedDist_eq_zero_iff`, `spectralDirectedDist_triangle`,
    `spectralDirectedDist_add_le`, `spectralDirectedDist_fin_two_asymmetric`.
  - Section 3.2 (Van der Pol Oscillator, lines 530–581): `vanDerPolVecField`,
    `vanDerPolVecField_eq_zero_iff`, `vanDerPolJacobianZero`,
    `hasEigenvalue_vanDerPolJacobianZero_iff`, `not_mem_span_bivarMonomialDict_vanDerPol`,
    `itoKolmogorovGen_vanDerPol_bivarMonomial_two_zero_shift`.

## Formalization Notes

Formalization note on Section 3.1 (`arXiv:2607.25950v1`, p. 11, lines 492–494): the prose refers
informally to $d_S(\sigma_{\mathrm{ns}}, \sigma_{\mathrm{cl}}) =
\max_{1 \le l \le N_d} \min_{1 \le n \le N_d} |\lambda_{l,\mathrm{ns}} - \lambda_{n,\mathrm{cl}}|$
as a distance metric. Mathematically, $d_S$ is the one-sided (directed) Hausdorff semidistance
(`Metric.directedHausdorffDist`) from the noisy spectrum to the clean spectrum: it satisfies
nonnegativity, reflexivity, $d_S(\sigma_{\mathrm{ns}}, \sigma_{\mathrm{cl}}) = 0 \iff
\mathrm{range}(\sigma_{\mathrm{ns}}) \subseteq \mathrm{range}(\sigma_{\mathrm{cl}})$, and the
directed triangle inequality (`spectralDirectedDist_triangle`), while failing symmetry in general
when the noisy spectrum has repeated eigenvalues (`spectralDirectedDist_fin_two_asymmetric`).
-/

public section

namespace Papers.arxiv_2607_25950

open Matrix Polynomial Set WithLp
open scoped ComplexOrder Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Bivariate Monomial Observable Dictionary and Spatial Hessian -/

section BivarMonomial

/-- Row-major linear index equivalence `(l₁, l₂) ↦ (nOrd + 1) * l₁ + l₂` between bivariate
monomial exponent pairs in `Fin (nOrd + 1) × Fin (nOrd + 1)` and `Fin ((nOrd + 1) ^ 2)`. -/
@[nolint defsWithUnderscore]
def bivarMonomialIdxEquiv (nOrd : ℕ) :
    Fin (nOrd + 1) × Fin (nOrd + 1) ≃ Fin ((nOrd + 1) ^ 2) where
  toFun p := ⟨(nOrd + 1) * p.1.1 + p.2.1, by nlinarith [p.1.isLt, p.2.isLt]⟩
  invFun l :=
    (⟨l.1 / (nOrd + 1), Nat.div_lt_of_lt_mul (by simpa only [sq] using l.isLt)⟩,
     ⟨l.1 % (nOrd + 1), Nat.mod_lt l.1 (Nat.succ_pos nOrd)⟩)
  left_inv := fun ⟨i, j⟩ ↦ by
    ext
    · dsimp only
      rw [Nat.mul_add_div (Nat.succ_pos nOrd), Nat.div_eq_of_lt j.isLt, add_zero]
    · dsimp only
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  right_inv l := by
    ext
    exact Nat.div_add_mod l.1 (nOrd + 1)

/-- Definitional unfolding of `bivarMonomialIdxEquiv` on a pair `p`. -/
theorem bivarMonomialIdxEquiv_def (nOrd : ℕ) (p : Fin (nOrd + 1) × Fin (nOrd + 1)) :
    bivarMonomialIdxEquiv nOrd p =
      ⟨(nOrd + 1) * p.1.1 + p.2.1, by nlinarith [p.1.isLt, p.2.isLt]⟩ := by
  rfl

@[simp, grind =]
theorem coe_bivarMonomialIdxEquiv_apply (nOrd : ℕ) (p : Fin (nOrd + 1) × Fin (nOrd + 1)) :
    (bivarMonomialIdxEquiv nOrd p : ℕ) = (nOrd + 1) * p.1 + p.2 := by
  rfl

@[simp, grind =]
theorem coe_bivarMonomialIdxEquiv_symm_fst (nOrd : ℕ) (l : Fin ((nOrd + 1) ^ 2)) :
    (((bivarMonomialIdxEquiv nOrd).symm l).1 : ℕ) = (l : ℕ) / (nOrd + 1) := by
  rfl

@[simp, grind =]
theorem coe_bivarMonomialIdxEquiv_symm_snd (nOrd : ℕ) (l : Fin ((nOrd + 1) ^ 2)) :
    (((bivarMonomialIdxEquiv nOrd).symm l).2 : ℕ) = (l : ℕ) % (nOrd + 1) := by
  rfl

/-- Bivariate monomial observable `x ↦ (x 0) ^ l₁ * (x 1) ^ l₂` on `EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
def bivarMonomial (l₁ l₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ l₁ * (x 1) ^ l₂

/-- Definitional unfolding of `bivarMonomial`. -/
theorem bivarMonomial_def (l₁ l₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    bivarMonomial l₁ l₂ x = (x 0) ^ l₁ * (x 1) ^ l₂ := by
  rfl

@[simp, grind =]
theorem bivarMonomial_apply (l₁ l₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    bivarMonomial l₁ l₂ x = (x 0) ^ l₁ * (x 1) ^ l₂ := by
  rfl

/-- The degree-`(0, 0)` bivariate monomial evaluates to `1` everywhere. -/
theorem bivarMonomial_zero_zero (x : EuclideanSpace ℝ (Fin 2)) :
    bivarMonomial 0 0 x = 1 := by
  simp [bivarMonomial]

/-- Finite bivariate monomial observable dictionary of coordinate order at most `nOrd`, indexed by
`Fin ((nOrd + 1) ^ 2)` via `bivarMonomialIdxEquiv`. -/
@[nolint defsWithUnderscore]
def bivarMonomialDict (nOrd : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (idx : Fin ((nOrd + 1) ^ 2)) : ℝ :=
  let p := (bivarMonomialIdxEquiv nOrd).symm idx
  bivarMonomial p.1 p.2 x

/-- Definitional unfolding of `bivarMonomialDict`. -/
theorem bivarMonomialDict_def (nOrd : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (idx : Fin ((nOrd + 1) ^ 2)) :
    bivarMonomialDict nOrd x idx =
      bivarMonomial ((bivarMonomialIdxEquiv nOrd).symm idx).1
        ((bivarMonomialIdxEquiv nOrd).symm idx).2 x := by
  rfl

@[simp, grind =]
theorem bivarMonomialDict_apply (nOrd : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (idx : Fin ((nOrd + 1) ^ 2)) :
    bivarMonomialDict nOrd x idx =
      (x 0) ^ (((bivarMonomialIdxEquiv nOrd).symm idx).1 : ℕ) *
        (x 1) ^ (((bivarMonomialIdxEquiv nOrd).symm idx).2 : ℕ) := by
  rfl

/-- Evaluating `bivarMonomialDict nOrd x` at `bivarMonomialIdxEquiv nOrd p` recovers
`bivarMonomial p.1 p.2 x`. -/
@[grind =]
theorem bivarMonomialDict_bivarMonomialIdxEquiv (nOrd : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (p : Fin (nOrd + 1) × Fin (nOrd + 1)) :
    bivarMonomialDict nOrd x (bivarMonomialIdxEquiv nOrd p) = bivarMonomial p.1 p.2 x := by
  simp

/-- Complex-valued lift of `bivarMonomialDict` for complex Koopman modal expansions. -/
@[nolint defsWithUnderscore]
def bivarMonomialDictComplex (nOrd : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (idx : Fin ((nOrd + 1) ^ 2)) : ℂ :=
  (bivarMonomialDict nOrd x idx : ℂ)

/-- Definitional unfolding of `bivarMonomialDictComplex`. -/
theorem bivarMonomialDictComplex_def (nOrd : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (idx : Fin ((nOrd + 1) ^ 2)) :
    bivarMonomialDictComplex nOrd x idx = (bivarMonomialDict nOrd x idx : ℂ) := by
  rfl

@[simp, grind =]
theorem bivarMonomialDictComplex_apply (nOrd : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (idx : Fin ((nOrd + 1) ^ 2)) :
    bivarMonomialDictComplex nOrd x idx =
      ((x 0 : ℂ) ^ (((bivarMonomialIdxEquiv nOrd).symm idx).1 : ℕ)) *
        ((x 1 : ℂ) ^ (((bivarMonomialIdxEquiv nOrd).symm idx).2 : ℕ)) := by
  simp [bivarMonomialDictComplex_def]

/-- Evaluating `bivarMonomialDictComplex nOrd x` at `bivarMonomialIdxEquiv nOrd p` recovers
`(bivarMonomial p.1 p.2 x : ℂ)`. -/
@[grind =]
theorem bivarMonomialDictComplex_bivarMonomialIdxEquiv (nOrd : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (p : Fin (nOrd + 1) × Fin (nOrd + 1)) :
    bivarMonomialDictComplex nOrd x (bivarMonomialIdxEquiv nOrd p) =
      (bivarMonomial p.1 p.2 x : ℂ) := by
  simp

/-- Every monomial `bivarMonomial l₁ l₂` with `l₁ ≤ nOrd` and `l₂ ≤ nOrd` lies in the `ℝ`-span of
the finite dictionary `bivarMonomialDict nOrd`. -/
theorem mem_span_bivarMonomialDict_of_le {nOrd l₁ l₂ : ℕ} (hl₁ : l₁ ≤ nOrd) (hl₂ : l₂ ≤ nOrd) :
    bivarMonomial l₁ l₂ ∈
      Submodule.span ℝ (Set.range fun idx ↦ fun x ↦ bivarMonomialDict nOrd x idx) := by
  apply Submodule.subset_span
  refine ⟨bivarMonomialIdxEquiv nOrd (⟨l₁, Nat.lt_succ_of_le hl₁⟩, ⟨l₂, Nat.lt_succ_of_le hl₂⟩),
    ?_⟩
  ext x
  simp

/-- Every bivariate monomial `bivarMonomial l₁ l₂` is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_bivarMonomial (l₁ l₂ : ℕ) : ContDiff ℝ ⊤ (bivarMonomial l₁ l₂) :=
  ((contDiff_piLp_apply 2 (E := fun _ : Fin 2 ↦ ℝ) (i := (0 : Fin 2))).pow l₁).mul
    ((contDiff_piLp_apply 2 (E := fun _ : Fin 2 ↦ ℝ) (i := (1 : Fin 2))).pow l₂)

/-- Explicit Fréchet derivative of `bivarMonomial l₁ l₂` at any state `x`. -/
theorem hasFDerivAt_bivarMonomial (l₁ l₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (bivarMonomial l₁ l₂)
      ((((l₁ : ℝ) * (x 0) ^ (l₁ - 1) * (x 1) ^ l₂) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (((x 0) ^ l₁ * ((l₂ : ℝ) * (x 1) ^ (l₂ - 1))) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x := by
  have h0 := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x (0 : Fin 2)).pow l₁
  have h1 := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x (1 : Fin 2)).pow l₂
  refine (h0.mul h1).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, PiLp.proj_apply, nsmul_eq_mul, smul_eq_mul]
  ring

/-- Directional evaluation of the Fréchet derivative `fderiv ℝ (bivarMonomial l₁ l₂) x v`. -/
theorem fderiv_bivarMonomial_apply (l₁ l₂ : ℕ) (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (bivarMonomial l₁ l₂) x v =
      (l₁ : ℝ) * (x 0) ^ (l₁ - 1) * (x 1) ^ l₂ * v 0 +
        (x 0) ^ l₁ * ((l₂ : ℝ) * (x 1) ^ (l₂ - 1)) * v 1 := by
  rw [(hasFDerivAt_bivarMonomial l₁ l₂ x).fderiv]
  simp [smul_eq_mul]

private lemma hessianMatrix_apply_eq_fderiv_eval {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x) (i j : Fin d) :
    TauCeti.PDE.hessianMatrix φ x i j =
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1) := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev : HasFDerivAt
      (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1))
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) (fderiv ℝ φ x) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt
  have hcomp := hev.comp x hdiff.hasFDerivAt
  simpa [TauCeti.PDE.hessianMatrix_apply, Function.comp_def] using
    (congrArg (fun L ↦ L (EuclideanSpace.single i 1)) hcomp.fderiv).symm

/-- Closed-form `2 × 2` spatial Hessian matrix `TauCeti.PDE.hessianMatrix` of `bivarMonomial l₁ l₂`
at any state `x`. -/
theorem hessianMatrix_bivarMonomial (l₁ l₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.hessianMatrix (bivarMonomial l₁ l₂) x =
      Matrix.of
        ![![(l₁ : ℝ) * ((l₁ : ℝ) - 1) * (x 0) ^ (l₁ - 2) * (x 1) ^ l₂,
            ((l₁ : ℝ) * (x 0) ^ (l₁ - 1)) * ((l₂ : ℝ) * (x 1) ^ (l₂ - 1))],
          ![((l₁ : ℝ) * (x 0) ^ (l₁ - 1)) * ((l₂ : ℝ) * (x 1) ^ (l₂ - 1)),
            (x 0) ^ l₁ * ((l₂ : ℝ) * ((l₂ : ℝ) - 1) * (x 1) ^ (l₂ - 2))]] := by
  have hcd : ContDiffAt ℝ 2 (bivarMonomial l₁ l₂) x :=
    ((contDiff_bivarMonomial l₁ l₂).of_le le_top).contDiffAt
  have hdiff : ∀ a b : ℕ, DifferentiableAt ℝ (bivarMonomial a b) x := fun a b ↦
    (hasFDerivAt_bivarMonomial a b x).differentiableAt
  have hp0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (bivarMonomial l₁ l₂) y (EuclideanSpace.single 0 1)) =
      fun y ↦ (l₁ : ℝ) * bivarMonomial (l₁ - 1) l₂ y := by
    ext y
    simp [fderiv_bivarMonomial_apply, bivarMonomial, mul_assoc]
  have hp1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (bivarMonomial l₁ l₂) y (EuclideanSpace.single 1 1)) =
      fun y ↦ (l₂ : ℝ) * bivarMonomial l₁ (l₂ - 1) y := by
    ext y
    simp only [fderiv_bivarMonomial_apply, bivarMonomial, Fin.isValue, PiLp.single_apply,
      zero_ne_one, ↓reduceIte, mul_zero, zero_add, mul_one]
    ring
  have hcast : ∀ m : ℕ, (m : ℝ) * ((m - 1 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    rintro (_ | m) <;> simp
  ext i j
  fin_cases i <;> fin_cases j
  · change TauCeti.PDE.hessianMatrix (bivarMonomial l₁ l₂) x 0 0 =
      (l₁ : ℝ) * ((l₁ : ℝ) - 1) * (x 0) ^ (l₁ - 2) * (x 1) ^ l₂
    rw [hessianMatrix_apply_eq_fderiv_eval hcd, hp0, fderiv_const_mul (hdiff (l₁ - 1) l₂)]
    simp only [Fin.isValue, smul_apply, fderiv_bivarMonomial_apply, smul_eq_mul,
      PiLp.single_apply, ↓reduceIte, mul_one, one_ne_zero, mul_zero, add_zero]
    rw [show l₁ - 1 - 1 = l₁ - 2 by omega]
    calc (l₁ : ℝ) * (((l₁ - 1 : ℕ) : ℝ) * (x 0) ^ (l₁ - 2) * (x 1) ^ l₂)
        = ((l₁ : ℝ) * ((l₁ - 1 : ℕ) : ℝ)) * (x 0) ^ (l₁ - 2) * (x 1) ^ l₂ := by ring
      _ = (l₁ : ℝ) * ((l₁ : ℝ) - 1) * (x 0) ^ (l₁ - 2) * (x 1) ^ l₂ := by rw [hcast l₁]
  · change TauCeti.PDE.hessianMatrix (bivarMonomial l₁ l₂) x 0 1 =
      ((l₁ : ℝ) * (x 0) ^ (l₁ - 1)) * ((l₂ : ℝ) * (x 1) ^ (l₂ - 1))
    rw [hessianMatrix_apply_eq_fderiv_eval hcd, hp1, fderiv_const_mul (hdiff l₁ (l₂ - 1))]
    simp only [Fin.isValue, smul_apply, fderiv_bivarMonomial_apply, smul_eq_mul,
      PiLp.single_apply, ↓reduceIte, mul_one, one_ne_zero, mul_zero, add_zero]
    ring
  · change TauCeti.PDE.hessianMatrix (bivarMonomial l₁ l₂) x 1 0 =
      ((l₁ : ℝ) * (x 0) ^ (l₁ - 1)) * ((l₂ : ℝ) * (x 1) ^ (l₂ - 1))
    rw [hessianMatrix_apply_eq_fderiv_eval hcd, hp0, fderiv_const_mul (hdiff (l₁ - 1) l₂)]
    simp only [Fin.isValue, smul_apply, fderiv_bivarMonomial_apply, smul_eq_mul,
      PiLp.single_apply, zero_ne_one, ↓reduceIte, mul_zero, zero_add, mul_one]
    ring
  · change TauCeti.PDE.hessianMatrix (bivarMonomial l₁ l₂) x 1 1 =
      (x 0) ^ l₁ * ((l₂ : ℝ) * ((l₂ : ℝ) - 1) * (x 1) ^ (l₂ - 2))
    rw [hessianMatrix_apply_eq_fderiv_eval hcd, hp1, fderiv_const_mul (hdiff l₁ (l₂ - 1))]
    simp only [Fin.isValue, smul_apply, fderiv_bivarMonomial_apply, smul_eq_mul,
      PiLp.single_apply, zero_ne_one, ↓reduceIte, mul_zero, zero_add, mul_one]
    rw [show l₂ - 1 - 1 = l₂ - 2 by omega]
    calc (l₂ : ℝ) * ((x 0) ^ l₁ * (((l₂ - 1 : ℕ) : ℝ) * (x 1) ^ (l₂ - 2)))
        = (x 0) ^ l₁ * (((l₂ : ℝ) * ((l₂ - 1 : ℕ) : ℝ)) * (x 1) ^ (l₂ - 2)) := by ring
      _ = (x 0) ^ l₁ * ((l₂ : ℝ) * ((l₂ : ℝ) - 1) * (x 1) ^ (l₂ - 2)) := by rw [hcast l₂]

end BivarMonomial

/-! ### Shared Helpers for Companion Linearizations and Slice Polynomial Bounds -/

section PrivateHelpers

/-- Eigenvalue characterization for a `2 × 2` companion matrix `![![0, 1], ![-1, c]]` over `ℂ`
in the underdamped regime `c ^ 2 < 4`. -/
private lemma hasEigenvalue_companionTwo_iff {c : ℝ} (hc : c ^ 2 < 4) (lam : ℂ) :
    Module.End.HasEigenvalue
      (Matrix.toLin' ((Matrix.of ![![(0 : ℝ), 1], ![-1, c]]).map Complex.ofReal)) lam ↔
      lam = ((c : ℂ) + Complex.I * (Real.sqrt (4 - c ^ 2) : ℂ)) / 2 ∨
        lam = ((c : ℂ) - Complex.I * (Real.sqrt (4 - c ^ 2) : ℂ)) / 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    (Matrix.of ![![(0 : ℝ), 1], ![-1, c]]).map Complex.ofReal
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', Polynomial.IsRoot.def,
    Matrix.eval_charpoly]
  have hdet : (Matrix.scalar (Fin 2) lam - M).det = lam ^ 2 - (c : ℂ) * lam + 1 := by
    rw [Matrix.det_fin_two]
    simp only [M, Fin.isValue, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      ↓reduceIte, zero_ne_one, one_ne_zero, Matrix.map_apply, of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_zero, Complex.ofReal_one,
      Complex.ofReal_neg]
    ring
  rw [hdet]
  set s : ℝ := Real.sqrt (4 - c ^ 2)
  have hs_sq : ((s : ℂ) ^ 2) = 4 - (c : ℂ) ^ 2 := by
    have hreal : s ^ 2 = 4 - c ^ 2 := Real.sq_sqrt (by linarith)
    exact_mod_cast hreal
  have hfac : lam ^ 2 - (c : ℂ) * lam + 1 =
      (lam - ((c : ℂ) + Complex.I * (s : ℂ)) / 2) *
        (lam - ((c : ℂ) - Complex.I * (s : ℂ)) / 2) := by
    calc lam ^ 2 - (c : ℂ) * lam + 1
        = lam ^ 2 - (c : ℂ) * lam + ((c : ℂ) ^ 2 + (4 - (c : ℂ) ^ 2)) / 4 := by ring
      _ = lam ^ 2 - (c : ℂ) * lam + ((c : ℂ) ^ 2 - Complex.I ^ 2 * (s : ℂ) ^ 2) / 4 := by
          rw [hs_sq, Complex.I_sq]; ring
      _ = (lam - ((c : ℂ) + Complex.I * (s : ℂ)) / 2) *
            (lam - ((c : ℂ) - Complex.I * (s : ℂ)) / 2) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Restricting any function in the `ℝ`-span of `bivarMonomialDict nOrd` to the horizontal line
`t ↦ (t, 1)` yields a univariate polynomial of degree at most `nOrd`. -/
private lemma exists_poly_eval_slice_of_mem_span_bivarMonomialDict {nOrd : ℕ}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : h ∈ Submodule.span ℝ (Set.range fun idx ↦ fun x ↦ bivarMonomialDict nOrd x idx)) :
    ∃ P : ℝ[X], P.natDegree ≤ nOrd ∧ ∀ t : ℝ, h (toLp 2 ![t, 1]) = P.eval t := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨idx, rfl⟩
    let i := ((bivarMonomialIdxEquiv nOrd).symm idx).1
    refine ⟨X ^ (i : ℕ), natDegree_X_pow_le (i : ℕ) |>.trans (Nat.lt_succ_iff.mp i.isLt),
      fun t ↦ ?_⟩
    simp [i]
  · exact ⟨0, Nat.zero_le nOrd, fun _ ↦ by simp⟩
  · rintro f₁ f₂ _ _ ⟨P₁, hdeg₁, hev₁⟩ ⟨P₂, hdeg₂, hev₂⟩
    refine ⟨P₁ + P₂, (natDegree_add_le P₁ P₂).trans (max_le hdeg₁ hdeg₂), fun t ↦ ?_⟩
    simp [hev₁ t, hev₂ t]
  · rintro a f _ ⟨P, hdeg, hev⟩
    refine ⟨a • P, (natDegree_smul_le a P).trans hdeg, fun t ↦ ?_⟩
    simp [hev t]

end PrivateHelpers

/-! ### 2. The Damped Duffing Equation -/

section DampedDuffing

/-- Vector field of the damped Duffing oscillator `(y₁, -y₀ + y₀³ / 6 - μ y₁)` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def dampedDuffingVecField (μ : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![y 1, -y 0 + (y 0) ^ 3 / 6 - μ * y 1]

/-- Definitional unfolding of `dampedDuffingVecField`. -/
theorem dampedDuffingVecField_def (μ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dampedDuffingVecField μ y = toLp 2 ![y 1, -y 0 + (y 0) ^ 3 / 6 - μ * y 1] := by
  rfl

@[simp, grind =]
theorem dampedDuffingVecField_apply_zero (μ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dampedDuffingVecField μ y 0 = y 1 := by
  rfl

@[simp, grind =]
theorem dampedDuffingVecField_apply_one (μ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dampedDuffingVecField μ y 1 = -y 0 + (y 0) ^ 3 / 6 - μ * y 1 := by
  rfl

/-- The damped Duffing vector field is real-analytic (`ContDiff ℝ ⊤`) for every damping `μ : ℝ`. -/
theorem contDiff_dampedDuffingVecField (μ : ℝ) : ContDiff ℝ ⊤ (dampedDuffingVecField μ) := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i
  · exact contDiff_piLp_apply 2 (E := fun _ : Fin 2 ↦ ℝ) (i := (1 : Fin 2))
  · change ContDiff ℝ ⊤ fun x : EuclideanSpace ℝ (Fin 2) ↦ -x 0 + (x 0) ^ 3 / 6 - μ * x 1
    have h0 := contDiff_piLp_apply 2 (E := fun _ : Fin 2 ↦ ℝ) (𝕜 := ℝ) (n := ⊤) (i := (0 : Fin 2))
    have h1 := contDiff_piLp_apply 2 (E := fun _ : Fin 2 ↦ ℝ) (𝕜 := ℝ) (n := ⊤) (i := (1 : Fin 2))
    exact (h0.neg.add ((h0.pow 3).div_const 6)).sub (contDiff_const.mul h1)

/-- Equilibrium characterization of the damped Duffing oscillator: `dampedDuffingVecField μ y = 0`
if and only if `y 1 = 0` and either `y 0 = 0` or `(y 0) ^ 2 = 6`. -/
theorem dampedDuffingVecField_eq_zero_iff (μ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dampedDuffingVecField μ y = 0 ↔ y 1 = 0 ∧ (y 0 = 0 ∨ (y 0) ^ 2 = 6) := by
  constructor
  · intro hy
    have h0 : y 1 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hy
    have h1 : -y 0 + (y 0) ^ 3 / 6 - μ * y 1 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hy
    rw [h0, mul_zero, sub_zero] at h1
    have hfac : y 0 * ((y 0) ^ 2 - 6) = 0 := by linarith
    refine ⟨h0, (mul_eq_zero.mp hfac).imp id fun hsq ↦ by linarith⟩
  · rintro ⟨h1, h0 | h0⟩
    · ext i
      fin_cases i <;> simp [h0, h1]
    · ext i
      fin_cases i
      · simp [h1]
      · change dampedDuffingVecField μ y 1 = 0
        rw [dampedDuffingVecField_apply_one, h1, mul_zero, sub_zero]
        have hc : (y 0) ^ 3 = 6 * y 0 := by
          calc (y 0) ^ 3 = (y 0) ^ 2 * y 0 := by ring
            _ = 6 * y 0 := by rw [h0]
        linarith

/-- Fréchet derivative of `dampedDuffingVecField μ` at the origin `0`. -/
theorem fderiv_dampedDuffingVecField_zero (μ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (dampedDuffingVecField μ) 0 v =
      (Matrix.of ![![0, 1], ![-1, -μ]]).toEuclideanLin v := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Matrix.of ![![0, 1], ![-1, -μ]]).toEuclideanLin.toContinuousLinearMap
  have hderiv : HasFDerivAt (dampedDuffingVecField μ) L 0 := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2]
    intro i
    rw [hasFDerivWithinAt_univ]
    have hp0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (0 : EuclideanSpace ℝ (Fin 2)) (0 : Fin 2)
    have hp1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (0 : EuclideanSpace ℝ (Fin 2)) (1 : Fin 2)
    fin_cases i
    · refine hp1.congr_fderiv ?_
      ext w
      simp [L, toLpLin_apply, dotProduct]
    · have h3 := ((hp0.pow 3).mul_const ((6 : ℝ)⁻¹))
      have hcomb := (hp0.neg.add h3).sub (hp1.const_mul μ)
      refine (hcomb.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_fderiv ?_
      · simp [dampedDuffingVecField_apply_one, div_eq_mul_inv]
      · ext w
        simp [L, toLpLin_apply, dotProduct]
        ring
  rw [hderiv.fderiv]
  rfl

/-- Jacobian matrix of `dampedDuffingVecField μ` at the equilibrium `0` in the standard orthonormal
basis of `EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def dampedDuffingJacobianZero (μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (fderiv ℝ (dampedDuffingVecField μ) 0).toLinearMap

/-- Definitional unfolding of `dampedDuffingJacobianZero`. -/
theorem dampedDuffingJacobianZero_def (μ : ℝ) :
    dampedDuffingJacobianZero μ =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (fderiv ℝ (dampedDuffingVecField μ) 0).toLinearMap := by
  rfl

/-- Explicit `2 × 2` matrix representation `![![0, 1], ![-1, -μ]]` of the damped Duffing Jacobian
at `0`. -/
theorem dampedDuffingJacobianZero_eq (μ : ℝ) :
    dampedDuffingJacobianZero μ = Matrix.of ![![0, 1], ![-1, -μ]] := by
  ext i j
  simp only [dampedDuffingJacobianZero_def, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe,
    EuclideanSpace.basisFun_apply, fderiv_dampedDuffingVecField_zero]
  fin_cases i <;> fin_cases j <;>
    simp [toLpLin_apply]

@[simp]
theorem trace_dampedDuffingJacobianZero (μ : ℝ) :
    (dampedDuffingJacobianZero μ).trace = -μ := by
  rw [dampedDuffingJacobianZero_eq, Matrix.trace_fin_two_of]
  ring

@[simp]
theorem det_dampedDuffingJacobianZero (μ : ℝ) :
    (dampedDuffingJacobianZero μ).det = 1 := by
  rw [dampedDuffingJacobianZero_eq, Matrix.det_fin_two_of]
  ring

/-- Complex eigenvalues of the damped Duffing linearization at `0` in the underdamped regime
`0 < μ < 2`: the eigenvalues are `(-μ ± i √(4 - μ²)) / 2`. -/
theorem hasEigenvalue_dampedDuffingJacobianZero_iff {μ : ℝ} {lam : ℂ}
    (hμ_pos : 0 < μ) (hμ_lt : μ < 2) :
    Module.End.HasEigenvalue
      (Matrix.toLin' ((dampedDuffingJacobianZero μ).map Complex.ofReal)) lam ↔
      lam = (-(μ : ℂ) + Complex.I * (Real.sqrt (4 - μ ^ 2) : ℂ)) / 2 ∨
        lam = (-(μ : ℂ) - Complex.I * (Real.sqrt (4 - μ ^ 2) : ℂ)) / 2 := by
  rw [dampedDuffingJacobianZero_eq]
  simpa [Complex.ofReal_neg] using
    hasEigenvalue_companionTwo_iff (c := -μ) (by nlinarith) lam

/-- Every complex eigenvalue of the damped Duffing linearization at `0` for `0 < μ < 2` has
strictly negative real part `-μ / 2 < 0`. -/
theorem re_eigenvalue_dampedDuffingJacobianZero_neg {μ : ℝ} {lam : ℂ}
    (hμ_pos : 0 < μ) (hμ_lt : μ < 2)
    (hlam : Module.End.HasEigenvalue
      (Matrix.toLin' ((dampedDuffingJacobianZero μ).map Complex.ofReal)) lam) :
    lam.re = -μ / 2 ∧ lam.re < 0 := by
  have hre : lam.re = -μ / 2 := by
    rcases (hasEigenvalue_dampedDuffingJacobianZero_iff hμ_pos hμ_lt).mp hlam with rfl | rfl <;>
      simp [neg_div]
  exact ⟨hre, by linarith⟩

/-- At the benchmark weak-damping value `μ = 1 / 10`, every eigenvalue of the damped Duffing
linearization at `0` has negative real part `-1 / 20 < 0`. -/
theorem re_eigenvalue_dampedDuffingJacobianZero_one_tenth_neg {lam : ℂ}
    (hlam : Module.End.HasEigenvalue
      (Matrix.toLin' ((dampedDuffingJacobianZero (1 / 10)).map Complex.ofReal)) lam) :
    lam.re = -(1 / 20 : ℝ) ∧ lam.re < 0 := by
  obtain ⟨hre, hneg⟩ := re_eigenvalue_dampedDuffingJacobianZero_neg
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 2) hlam
  exact ⟨by linarith, hneg⟩

/-- Mechanical energy `(y 1) ^ 2 / 2 + (y 0) ^ 2 / 2 - (y 0) ^ 4 / 24` of the Duffing oscillator. -/
@[nolint defsWithUnderscore]
noncomputable def dampedDuffingEnergy (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (y 1) ^ 2 / 2 + (y 0) ^ 2 / 2 - (y 0) ^ 4 / 24

/-- Definitional unfolding of `dampedDuffingEnergy`. -/
theorem dampedDuffingEnergy_def (y : EuclideanSpace ℝ (Fin 2)) :
    dampedDuffingEnergy y = (y 1) ^ 2 / 2 + (y 0) ^ 2 / 2 - (y 0) ^ 4 / 24 := by
  rfl

@[simp, grind =]
theorem dampedDuffingEnergy_apply (y : EuclideanSpace ℝ (Fin 2)) :
    dampedDuffingEnergy y = (y 1) ^ 2 / 2 + (y 0) ^ 2 / 2 - (y 0) ^ 4 / 24 := by
  rfl

/-- `dampedDuffingEnergy` is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_dampedDuffingEnergy : ContDiff ℝ ⊤ dampedDuffingEnergy := by
  have h0 := contDiff_piLp_apply 2 (E := fun _ : Fin 2 ↦ ℝ) (𝕜 := ℝ) (n := ⊤) (i := (0 : Fin 2))
  have h1 := contDiff_piLp_apply 2 (E := fun _ : Fin 2 ↦ ℝ) (𝕜 := ℝ) (n := ⊤) (i := (1 : Fin 2))
  exact (((h1.pow 2).div_const 2).add ((h0.pow 2).div_const 2)).sub ((h0.pow 4).div_const 24)

private lemma hasFDerivAt_dampedDuffingEnergy (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt dampedDuffingEnergy
      (((y 0 - (y 0) ^ 3 / 6) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (y 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) y := by
  have hp0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y (0 : Fin 2)
  have hp1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y (1 : Fin 2)
  have hcomb := (((hp1.pow 2).const_mul ((2 : ℝ)⁻¹)).add
    ((hp0.pow 2).const_mul ((2 : ℝ)⁻¹))).sub ((hp0.pow 4).const_mul ((24 : ℝ)⁻¹))
  refine (hcomb.congr_of_eventuallyEq (.of_forall fun z ↦ ?_)).congr_fderiv ?_
  · simp only [dampedDuffingEnergy_apply, Pi.sub_apply, Pi.add_apply]
    ring
  · ext v
    simp only [sub_apply, add_apply, smul_apply, PiLp.proj_apply, nsmul_eq_mul, smul_eq_mul]
    ring

/-- Exact Lie derivative of the Duffing mechanical energy along `dampedDuffingVecField μ`:
`fderiv ℝ dampedDuffingEnergy y (dampedDuffingVecField μ y) = -μ * (y 1) ^ 2`. -/
theorem fderiv_dampedDuffingEnergy_dampedDuffingVecField (μ : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ dampedDuffingEnergy y (dampedDuffingVecField μ y) = -μ * (y 1) ^ 2 := by
  rw [(hasFDerivAt_dampedDuffingEnergy y).fderiv]
  simp only [add_apply, smul_apply, PiLp.proj_apply,
    dampedDuffingVecField_apply_zero, dampedDuffingVecField_apply_one, smul_eq_mul]
  ring

/-- For nonnegative damping `0 ≤ μ`, the Lie derivative of `dampedDuffingEnergy` along
`dampedDuffingVecField μ` is nonpositive everywhere. -/
theorem fderiv_dampedDuffingEnergy_dampedDuffingVecField_nonpos {μ : ℝ} (hμ : 0 ≤ μ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ dampedDuffingEnergy y (dampedDuffingVecField μ y) ≤ 0 := by
  rw [fderiv_dampedDuffingEnergy_dampedDuffingVecField]
  nlinarith [sq_nonneg (y 1)]

/-- Along any solution `y : ℝ → EuclideanSpace ℝ (Fin 2)` of the damped Duffing ODE on
`Set.Icc 0 tf` with `0 ≤ μ`, the mechanical energy `t ↦ dampedDuffingEnergy (y t)` is antitone on
`Set.Icc 0 tf`. -/
theorem antitoneOn_dampedDuffingEnergy_of_hasDerivAt {μ tf : ℝ} (hμ : 0 ≤ μ)
    {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : ∀ t ∈ Set.Icc 0 tf, HasDerivAt y (dampedDuffingVecField μ (y t)) t) :
    AntitoneOn (fun t ↦ dampedDuffingEnergy (y t)) (Set.Icc 0 tf) := by
  have hd : ∀ t ∈ Set.Icc 0 tf,
      HasDerivAt (fun s ↦ dampedDuffingEnergy (y s))
        (fderiv ℝ dampedDuffingEnergy (y t) (dampedDuffingVecField μ (y t))) t := fun t ht ↦ by
    have hf := hasFDerivAt_dampedDuffingEnergy (y t)
    exact (hf.comp_hasDerivAt t (hy t ht)).congr_deriv (by rw [hf.fderiv])
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 tf)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ fderiv_dampedDuffingEnergy_dampedDuffingVecField_nonpos hμ (y t))

/-- Non-closure of finite-order bivariate monomial dictionaries under the Duffing Koopman
generator: for every `1 ≤ nOrd` and every `μ : ℝ`, the dictionary element `bivarMonomial nOrd nOrd`
is mapped outside the `ℝ`-span of `bivarMonomialDict nOrd`. -/
theorem not_mem_span_bivarMonomialDict_dampedDuffing {nOrd : ℕ} (hn : 1 ≤ nOrd) (μ : ℝ) :
    (fun x ↦ fderiv ℝ (bivarMonomial nOrd nOrd) x (dampedDuffingVecField μ x)) ∉
      Submodule.span ℝ (Set.range fun idx ↦ fun x ↦ bivarMonomialDict nOrd x idx) := by
  intro hmem
  obtain ⟨P, hdeg, heval⟩ := exists_poly_eval_slice_of_mem_span_bivarMonomialDict hmem
  let Q : ℝ[X] :=
    C (nOrd : ℝ) * X ^ (nOrd - 1) - C ((nOrd : ℝ) * μ) * X ^ nOrd -
      C (nOrd : ℝ) * X ^ (nOrd + 1) + C ((nOrd : ℝ) / 6) * X ^ (nOrd + 3)
  have hPQ : P = Q := Polynomial.funext fun t ↦ by
    rw [← heval t]
    simp only [Q, fderiv_bivarMonomial_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, mul_one,
      dampedDuffingVecField_apply_zero, dampedDuffingVecField_apply_one, eval_add, eval_sub,
      eval_mul, eval_C, eval_pow, eval_X]
    ring
  have hP0 : P.coeff (nOrd + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hQ : Q.coeff (nOrd + 3) = (nOrd : ℝ) / 6 := by
    simp only [Q, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow]
    have h1 : ¬ (nOrd + 3 = nOrd - 1) := by omega
    simp [h1]
  rw [hPQ, hQ] at hP0
  have hn_pos : (0 : ℝ) < nOrd := by exact_mod_cast hn
  linarith

/-- For every `1 ≤ nOrd` and `μ : ℝ`, the finite-dimensional observable subspace spanned by
`bivarMonomialDict nOrd` is not invariant under the Duffing Koopman generator. -/
theorem exists_mem_span_bivarMonomialDict_dampedDuffing_not_mem {nOrd : ℕ} (hn : 1 ≤ nOrd)
    (μ : ℝ) :
    ∃ φ ∈ Submodule.span ℝ (Set.range fun idx ↦ fun x ↦ bivarMonomialDict nOrd x idx),
      (fun x ↦ fderiv ℝ φ x (dampedDuffingVecField μ x)) ∉
        Submodule.span ℝ (Set.range fun idx ↦ fun x ↦ bivarMonomialDict nOrd x idx) :=
  ⟨bivarMonomial nOrd nOrd, mem_span_bivarMonomialDict_of_le le_rfl le_rfl,
    not_mem_span_bivarMonomialDict_dampedDuffing hn μ⟩

end DampedDuffing

/-! ### 3. The Van der Pol Oscillator -/

section VanDerPol

/-- Vector field of the Van der Pol oscillator `(y₁, μ * (1 - y₀²) * y₁ - y₀)` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def vanDerPolVecField (μ : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![y 1, μ * (1 - (y 0) ^ 2) * y 1 - y 0]

/-- Definitional unfolding of `vanDerPolVecField`. -/
theorem vanDerPolVecField_def (μ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    vanDerPolVecField μ y = toLp 2 ![y 1, μ * (1 - (y 0) ^ 2) * y 1 - y 0] := by
  rfl

@[simp, grind =]
theorem vanDerPolVecField_apply_zero (μ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    vanDerPolVecField μ y 0 = y 1 := by
  rfl

@[simp, grind =]
theorem vanDerPolVecField_apply_one (μ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    vanDerPolVecField μ y 1 = μ * (1 - (y 0) ^ 2) * y 1 - y 0 := by
  rfl

/-- The Van der Pol vector field is real-analytic (`ContDiff ℝ ⊤`) for every `μ : ℝ`. -/
theorem contDiff_vanDerPolVecField (μ : ℝ) : ContDiff ℝ ⊤ (vanDerPolVecField μ) := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i
  · exact contDiff_piLp_apply 2 (E := fun _ : Fin 2 ↦ ℝ) (i := (1 : Fin 2))
  · change ContDiff ℝ ⊤ fun x : EuclideanSpace ℝ (Fin 2) ↦ μ * (1 - (x 0) ^ 2) * x 1 - x 0
    have h0 := contDiff_piLp_apply 2 (E := fun _ : Fin 2 ↦ ℝ) (𝕜 := ℝ) (n := ⊤) (i := (0 : Fin 2))
    have h1 := contDiff_piLp_apply 2 (E := fun _ : Fin 2 ↦ ℝ) (𝕜 := ℝ) (n := ⊤) (i := (1 : Fin 2))
    exact ((contDiff_const.mul (contDiff_const.sub (h0.pow 2))).mul h1).sub h0

/-- The origin `0` is the unique equilibrium of `vanDerPolVecField μ` for every `μ : ℝ`. -/
@[simp]
theorem vanDerPolVecField_eq_zero_iff (μ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    vanDerPolVecField μ y = 0 ↔ y = 0 := by
  constructor
  · intro hy
    have h1 : y 1 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hy
    have h0 : μ * (1 - (y 0) ^ 2) * y 1 - y 0 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hy
    rw [h1, mul_zero, zero_sub, neg_eq_zero] at h0
    ext i
    fin_cases i <;> simp [h0, h1]
  · rintro rfl
    ext i
    fin_cases i <;> simp

/-- Fréchet derivative of `vanDerPolVecField μ` at the unique equilibrium `0`. -/
theorem fderiv_vanDerPolVecField_zero (μ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (vanDerPolVecField μ) 0 v =
      (Matrix.of ![![0, 1], ![-1, μ]]).toEuclideanLin v := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Matrix.of ![![0, 1], ![-1, μ]]).toEuclideanLin.toContinuousLinearMap
  have hderiv : HasFDerivAt (vanDerPolVecField μ) L 0 := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2]
    intro i
    rw [hasFDerivWithinAt_univ]
    have hp0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (0 : EuclideanSpace ℝ (Fin 2)) (0 : Fin 2)
    have hp1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (0 : EuclideanSpace ℝ (Fin 2)) (1 : Fin 2)
    fin_cases i
    · refine hp1.congr_fderiv ?_
      ext w
      simp [L, toLpLin_apply, dotProduct]
    · have hnl := (((hasFDerivAt_const (1 : ℝ) 0).sub (hp0.pow 2)).const_mul μ).mul hp1
      have hcomb := hnl.sub hp0
      refine (hcomb.congr_of_eventuallyEq (.of_forall fun y ↦ rfl)).congr_fderiv ?_
      ext w
      simp [L, toLpLin_apply, dotProduct]
      ring
  rw [hderiv.fderiv]
  rfl

/-- Jacobian matrix of `vanDerPolVecField μ` at the origin `0` in the standard orthonormal basis
of `EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def vanDerPolJacobianZero (μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (fderiv ℝ (vanDerPolVecField μ) 0).toLinearMap

/-- Definitional unfolding of `vanDerPolJacobianZero`. -/
theorem vanDerPolJacobianZero_def (μ : ℝ) :
    vanDerPolJacobianZero μ =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (fderiv ℝ (vanDerPolVecField μ) 0).toLinearMap := by
  rfl

/-- Explicit `2 × 2` matrix representation `![![0, 1], ![-1, μ]]` of the Van der Pol Jacobian
at `0`. -/
theorem vanDerPolJacobianZero_eq (μ : ℝ) :
    vanDerPolJacobianZero μ = Matrix.of ![![0, 1], ![-1, μ]] := by
  ext i j
  simp only [vanDerPolJacobianZero_def, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe,
    EuclideanSpace.basisFun_apply, fderiv_vanDerPolVecField_zero]
  fin_cases i <;> fin_cases j <;>
    simp [toLpLin_apply]

@[simp]
theorem trace_vanDerPolJacobianZero (μ : ℝ) :
    (vanDerPolJacobianZero μ).trace = μ := by
  rw [vanDerPolJacobianZero_eq, Matrix.trace_fin_two_of]
  ring

@[simp]
theorem det_vanDerPolJacobianZero (μ : ℝ) :
    (vanDerPolJacobianZero μ).det = 1 := by
  rw [vanDerPolJacobianZero_eq, Matrix.det_fin_two_of]
  ring

/-- Complex eigenvalues of the Van der Pol linearization at `0` for `0 < μ < 2`: the eigenvalues
are `(μ ± i √(4 - μ²)) / 2`. -/
theorem hasEigenvalue_vanDerPolJacobianZero_iff {μ : ℝ} {lam : ℂ}
    (hμ_pos : 0 < μ) (hμ_lt : μ < 2) :
    Module.End.HasEigenvalue
      (Matrix.toLin' ((vanDerPolJacobianZero μ).map Complex.ofReal)) lam ↔
      lam = ((μ : ℂ) + Complex.I * (Real.sqrt (4 - μ ^ 2) : ℂ)) / 2 ∨
        lam = ((μ : ℂ) - Complex.I * (Real.sqrt (4 - μ ^ 2) : ℂ)) / 2 := by
  rw [vanDerPolJacobianZero_eq]
  exact hasEigenvalue_companionTwo_iff (c := μ) (by nlinarith) lam

/-- Every complex eigenvalue of the Van der Pol linearization at `0` for `0 < μ < 2` has strictly
positive real part `μ / 2 > 0` (unstable spiral equilibrium). -/
theorem re_eigenvalue_vanDerPolJacobianZero_pos {μ : ℝ} {lam : ℂ}
    (hμ_pos : 0 < μ) (hμ_lt : μ < 2)
    (hlam : Module.End.HasEigenvalue
      (Matrix.toLin' ((vanDerPolJacobianZero μ).map Complex.ofReal)) lam) :
    lam.re = μ / 2 ∧ 0 < lam.re := by
  have hre : lam.re = μ / 2 := by
    rcases (hasEigenvalue_vanDerPolJacobianZero_iff hμ_pos hμ_lt).mp hlam with rfl | rfl <;> simp
  exact ⟨hre, by linarith⟩

/-- At the benchmark parameter value `μ = 1 / 10`, every eigenvalue of the Van der Pol
linearization at `0` has positive real part `1 / 20 > 0`. -/
theorem re_eigenvalue_vanDerPolJacobianZero_one_tenth_pos {lam : ℂ}
    (hlam : Module.End.HasEigenvalue
      (Matrix.toLin' ((vanDerPolJacobianZero (1 / 10)).map Complex.ofReal)) lam) :
    lam.re = (1 / 20 : ℝ) ∧ 0 < lam.re := by
  obtain ⟨hre, hpos⟩ := re_eigenvalue_vanDerPolJacobianZero_pos
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 2) hlam
  exact ⟨by linarith, hpos⟩

/-- Non-closure of finite-order bivariate monomial dictionaries under the Van der Pol Koopman
generator: for every `1 ≤ nOrd` and `μ ≠ 0`, the dictionary element `bivarMonomial nOrd nOrd` is
mapped outside the `ℝ`-span of `bivarMonomialDict nOrd`. -/
theorem not_mem_span_bivarMonomialDict_vanDerPol {nOrd : ℕ} (hn : 1 ≤ nOrd) {μ : ℝ}
    (hμ : μ ≠ 0) :
    (fun x ↦ fderiv ℝ (bivarMonomial nOrd nOrd) x (vanDerPolVecField μ x)) ∉
      Submodule.span ℝ (Set.range fun idx ↦ fun x ↦ bivarMonomialDict nOrd x idx) := by
  intro hmem
  obtain ⟨P, hdeg, heval⟩ := exists_poly_eval_slice_of_mem_span_bivarMonomialDict hmem
  let Q : ℝ[X] :=
    C (nOrd : ℝ) * X ^ (nOrd - 1) + C ((nOrd : ℝ) * μ) * X ^ nOrd -
      C (nOrd : ℝ) * X ^ (nOrd + 1) - C ((nOrd : ℝ) * μ) * X ^ (nOrd + 2)
  have hPQ : P = Q := Polynomial.funext fun t ↦ by
    rw [← heval t]
    simp only [Q, fderiv_bivarMonomial_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, mul_one,
      vanDerPolVecField_apply_zero, vanDerPolVecField_apply_one, eval_sub, eval_add, eval_mul,
      eval_C, eval_pow, eval_X]
    ring
  have hP0 : P.coeff (nOrd + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hQ : Q.coeff (nOrd + 2) = -((nOrd : ℝ) * μ) := by
    simp only [Q, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow]
    have h1 : ¬ (nOrd + 2 = nOrd - 1) := by omega
    simp [h1]
  rw [hPQ, hQ, neg_eq_zero, mul_eq_zero] at hP0
  have hn_ne : (nOrd : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  exact hP0.elim hn_ne hμ

/-- For every `1 ≤ nOrd` and `μ ≠ 0`, the finite-dimensional observable subspace spanned by
`bivarMonomialDict nOrd` is not invariant under the Van der Pol Koopman generator. -/
theorem exists_mem_span_bivarMonomialDict_vanDerPol_not_mem {nOrd : ℕ} (hn : 1 ≤ nOrd)
    {μ : ℝ} (hμ : μ ≠ 0) :
    ∃ φ ∈ Submodule.span ℝ (Set.range fun idx ↦ fun x ↦ bivarMonomialDict nOrd x idx),
      (fun x ↦ fderiv ℝ φ x (vanDerPolVecField μ x)) ∉
        Submodule.span ℝ (Set.range fun idx ↦ fun x ↦ bivarMonomialDict nOrd x idx) :=
  ⟨bivarMonomial nOrd nOrd, mem_span_bivarMonomialDict_of_le le_rfl le_rfl,
    not_mem_span_bivarMonomialDict_vanDerPol hn hμ⟩

end VanDerPol

/-! ### 4. Itô Diffusion Shift and Kolmogorov Backward Generator -/

section ItoKolmogorovShift

/-- Kolmogorov backward generator of the additive-noise Itô stochastic differential equation
`dy = f(y) dt + C dW_t` acting on an observable `φ : EuclideanSpace ℝ (Fin d) → ℝ`, defined via
`ProbabilityTheory.kolmogorovOperator` with diffusion tensor `(1 / 2) • (C * Cᵀ)` and canonical
spatial Hessian `TauCeti.PDE.hessianMatrix`. -/
@[nolint defsWithUnderscore]
noncomputable def itoKolmogorovGen {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C : Matrix (Fin d) (Fin d) ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ProbabilityTheory.kolmogorovOperator ((1 / 2 : ℝ) • (C * Cᵀ)) f 0 x (φ x)
    (gradient φ x) (TauCeti.PDE.hessianMatrix φ x)

/-- Definitional unfolding of `itoKolmogorovGen`. -/
theorem itoKolmogorovGen_def {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C : Matrix (Fin d) (Fin d) ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    itoKolmogorovGen f C φ x =
      ProbabilityTheory.kolmogorovOperator ((1 / 2 : ℝ) • (C * Cᵀ)) f 0 x (φ x)
        (gradient φ x) (TauCeti.PDE.hessianMatrix φ x) := by
  rfl

/-- Exact Itô–Kolmogorov trace decomposition for `C²` observables: `itoKolmogorovGen f C φ x`
splits into the deterministic Koopman generator `fderiv ℝ φ x (f x)` plus the deterministic
second-order diffusion trace `(1 / 2) * tr((C * Cᵀ) * TauCeti.PDE.hessianMatrix φ x)`. -/
theorem itoKolmogorovGen_eq_fderiv_add_trace {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C : Matrix (Fin d) (Fin d) ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (x : EuclideanSpace ℝ (Fin d)) :
    itoKolmogorovGen f C φ x =
      fderiv ℝ φ x (f x) +
        (1 / 2 : ℝ) * Matrix.trace ((C * Cᵀ) * TauCeti.PDE.hessianMatrix φ x) := by
  have hdiff : DifferentiableAt ℝ φ x := hφ.differentiable two_ne_zero x
  rw [itoKolmogorovGen_def, ProbabilityTheory.kolmogorovOperator_apply,
    hdiff.hasGradientAt.fderiv_apply.symm]
  have hsymm : (C * Cᵀ).IsSymm := Matrix.isSymm_mul_transpose_self C
  have hsum : (∑ i : Fin d, ∑ j : Fin d,
        ((1 / 2 : ℝ) • (C * Cᵀ)) i j * TauCeti.PDE.hessianMatrix φ x i j) =
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, (C * Cᵀ) i j * TauCeti.PDE.hessianMatrix φ x i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [hsum, ProbabilityTheory.sum_mul_eq_trace_mul hsymm]

/-- Divergence-form representation `fderiv ℝ φ x (f x) + (1 / 2) * ∇_x · (C Cᵀ ∇_x φ)` of
`itoKolmogorovGen f C φ x` for any `C²` observable `φ`. -/
theorem itoKolmogorovGen_eq_fderiv_add_div {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C : Matrix (Fin d) (Fin d) ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (x : EuclideanSpace ℝ (Fin d)) :
    itoKolmogorovGen f C φ x =
      fderiv ℝ φ x (f x) +
        (1 / 2 : ℝ) * ∑ i : Fin d,
          fderiv ℝ (fun y ↦ ((C * Cᵀ).toEuclideanLin (gradient φ y)) i) x
            (EuclideanSpace.single i 1) := by
  rw [itoKolmogorovGen_eq_fderiv_add_trace f C hφ x,
    ← ProbabilityTheory.sum_mul_eq_trace_mul (Matrix.isSymm_mul_transpose_self C)]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hgrad_coord : ∀ (y : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      gradient φ y j = fderiv ℝ φ y (EuclideanSpace.single j 1) := by
    intro y j
    calc gradient φ y j
        = ⟪gradient φ y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
            rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
      _ = fderiv ℝ φ y (EuclideanSpace.single j 1) := inner_gradient_left
  have hfn : (fun y ↦ ((C * Cᵀ).toEuclideanLin (gradient φ y)) i) =
      fun y ↦ ∑ j : Fin d, (C * Cᵀ) i j * fderiv ℝ φ y (EuclideanSpace.single j 1) := by
    ext y
    simp only [toLpLin_apply, Matrix.mulVec, dotProduct, hgrad_coord]
  rw [hfn]
  have hdiff_j : ∀ j : Fin d,
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) x := by
    intro j
    have hdf : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      ((hφ.contDiffAt (x := x)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).differentiableAt).comp x hdf
  have hfd_sum : HasFDerivAt
      (fun y ↦ ∑ j : Fin d, (C * Cᵀ) i j * fderiv ℝ φ y (EuclideanSpace.single j 1))
      (∑ j : Fin d, (C * Cᵀ) i j •
        fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) x) x := by
    refine (HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
      ((hdiff_j j).hasFDerivAt.const_mul ((C * Cᵀ) i j))).congr_of_eventuallyEq
      (.of_forall fun y ↦ by simp [Finset.sum_apply])
  rw [hfd_sum.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hessianMatrix_apply_eq_fderiv_eval (hφ.contDiffAt (x := x)), smul_apply, smul_eq_mul]

/-- The spatial Hessian of every canonical coordinate observable `y ↦ y l` vanishes identically. -/
theorem hessianMatrix_coord {d : ℕ} (l : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.PDE.hessianMatrix (fun y : EuclideanSpace ℝ (Fin d) ↦ y l) x = 0 := by
  have h1 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ z l) =
      fun _ ↦ EuclideanSpace.proj (𝕜 := ℝ) l := by
    ext y v
    rw [(PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y l).fderiv]
  ext i j
  simp [TauCeti.PDE.hessianMatrix_apply, h1]

/-- Exact vanishing of the Itô drift correction on every canonical coordinate observable `y ↦ y l`
for every diffusion matrix `C`. -/
theorem itoKolmogorovGen_coord {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C : Matrix (Fin d) (Fin d) ℝ) (l : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    itoKolmogorovGen f C (fun y ↦ y l) x =
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y l) x (f x) := by
  rw [itoKolmogorovGen_eq_fderiv_add_trace f C
      (contDiff_piLp_apply 2 (E := fun _ : Fin d ↦ ℝ) (i := l)) x,
    hessianMatrix_coord, Matrix.mul_zero, Matrix.trace_zero, mul_zero, add_zero]

/-- The spatial Hessian of every affine observable `y ↦ ⟪w, y⟫_ℝ + b` vanishes identically. -/
theorem hessianMatrix_affine {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.PDE.hessianMatrix (fun y ↦ ⟪w, y⟫_ℝ + b) x = 0 := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _ w
  have hfd : fderiv ℝ (fun z ↦ ⟪w, z⟫_ℝ + b) = fun _ ↦ L :=
    funext fun y ↦ ((L.hasFDerivAt (x := y)).add_const b).fderiv
  ext i j
  simp [TauCeti.PDE.hessianMatrix_apply, hfd]

/-- Exact vanishing of the Itô drift correction on every affine observable `y ↦ ⟪w, y⟫_ℝ + b`
for every diffusion matrix `C`. -/
theorem itoKolmogorovGen_affine {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C : Matrix (Fin d) (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    itoKolmogorovGen f C (fun y ↦ ⟪w, y⟫_ℝ + b) x =
      fderiv ℝ (fun y ↦ ⟪w, y⟫_ℝ + b) x (f x) := by
  have hcont : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪w, y⟫_ℝ + b) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) w).contDiff).add contDiff_const
  rw [itoKolmogorovGen_eq_fderiv_add_trace f C hcont x, hessianMatrix_affine, Matrix.mul_zero,
    Matrix.trace_zero, mul_zero, add_zero]

/-- Closed-form deterministic Itô operator shift on `bivarMonomial l₁ l₂` under isotropic planar
diffusion `C = σ • 1`. -/
theorem itoKolmogorovGen_isotropic_bivarMonomial_sub_fderiv
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (σ : ℝ) (l₁ l₂ : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    itoKolmogorovGen f (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (bivarMonomial l₁ l₂) x -
        fderiv ℝ (bivarMonomial l₁ l₂) x (f x) =
      (σ ^ 2 / 2) *
        ((l₁ : ℝ) * ((l₁ : ℝ) - 1) * (x 0) ^ (l₁ - 2) * (x 1) ^ l₂ +
          (x 0) ^ l₁ * ((l₂ : ℝ) * ((l₂ : ℝ) - 1) * (x 1) ^ (l₂ - 2))) := by
  rw [itoKolmogorovGen_eq_fderiv_add_trace f (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    ((contDiff_bivarMonomial l₁ l₂).of_le le_top) x, add_sub_cancel_left]
  have hCC : (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ =
      (σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, sq]
  rw [hCC, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
    hessianMatrix_bivarMonomial, Matrix.trace_fin_two_of]
  ring

/-- On the quadratic observable `bivarMonomial 2 0` (`x₀²`), isotropic diffusion `σ • 1` produces
the constant shift `σ ^ 2` at every state `x` for every vector field `f`. -/
theorem itoKolmogorovGen_isotropic_bivarMonomial_two_zero_sub_fderiv
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    itoKolmogorovGen f (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (bivarMonomial 2 0) x -
        fderiv ℝ (bivarMonomial 2 0) x (f x) = σ ^ 2 := by
  rw [itoKolmogorovGen_isotropic_bivarMonomial_sub_fderiv]
  norm_num

/-- Nonzero deterministic operator shift `σ ^ 2 ≠ 0` between the stochastic Duffing Kolmogorov
generator and the deterministic Duffing Koopman generator on `bivarMonomial 2 0` whenever
`σ ≠ 0`. -/
theorem itoKolmogorovGen_dampedDuffing_bivarMonomial_two_zero_shift (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    itoKolmogorovGen (dampedDuffingVecField μ) (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (bivarMonomial 2 0) x -
      fderiv ℝ (bivarMonomial 2 0) x (dampedDuffingVecField μ x) = σ ^ 2 ∧
    itoKolmogorovGen (dampedDuffingVecField μ) (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (bivarMonomial 2 0) x ≠
      fderiv ℝ (bivarMonomial 2 0) x (dampedDuffingVecField μ x) := by
  have heq := itoKolmogorovGen_isotropic_bivarMonomial_two_zero_sub_fderiv
    (dampedDuffingVecField μ) σ x
  exact ⟨heq, sub_ne_zero.mp (heq.trans_ne (pow_ne_zero 2 hσ))⟩

/-- Whenever `2 ≤ nOrd` and `σ ≠ 0`, there exists a dictionary element in `bivarMonomialDict nOrd`
on which the stochastic Duffing Kolmogorov generator differs everywhere from the deterministic
Duffing Koopman generator by the nonzero constant `σ ^ 2`. -/
theorem exists_bivarMonomialDict_dampedDuffing_ito_shift_ne_zero {nOrd : ℕ} (hn : 2 ≤ nOrd)
    (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ idx : Fin ((nOrd + 1) ^ 2), ∀ x : EuclideanSpace ℝ (Fin 2),
      itoKolmogorovGen (dampedDuffingVecField μ) (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (fun y ↦ bivarMonomialDict nOrd y idx) x -
        fderiv ℝ (fun y ↦ bivarMonomialDict nOrd y idx) x (dampedDuffingVecField μ x) = σ ^ 2 ∧
      itoKolmogorovGen (dampedDuffingVecField μ) (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (fun y ↦ bivarMonomialDict nOrd y idx) x ≠
        fderiv ℝ (fun y ↦ bivarMonomialDict nOrd y idx) x (dampedDuffingVecField μ x) := by
  refine ⟨bivarMonomialIdxEquiv nOrd (⟨2, by omega⟩, ⟨0, by omega⟩), fun x ↦ ?_⟩
  have hfn : (fun y ↦ bivarMonomialDict nOrd y
      (bivarMonomialIdxEquiv nOrd (⟨2, by omega⟩, ⟨0, by omega⟩))) = bivarMonomial 2 0 := by
    ext y
    simp
  rw [hfn]
  exact itoKolmogorovGen_dampedDuffing_bivarMonomial_two_zero_shift μ hσ x

/-- Nonzero deterministic operator shift `σ ^ 2 ≠ 0` between the stochastic Van der Pol Kolmogorov
generator and the deterministic Van der Pol Koopman generator on `bivarMonomial 2 0` whenever
`σ ≠ 0`. -/
theorem itoKolmogorovGen_vanDerPol_bivarMonomial_two_zero_shift (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    itoKolmogorovGen (vanDerPolVecField μ) (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (bivarMonomial 2 0) x -
      fderiv ℝ (bivarMonomial 2 0) x (vanDerPolVecField μ x) = σ ^ 2 ∧
    itoKolmogorovGen (vanDerPolVecField μ) (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (bivarMonomial 2 0) x ≠
      fderiv ℝ (bivarMonomial 2 0) x (vanDerPolVecField μ x) := by
  have heq := itoKolmogorovGen_isotropic_bivarMonomial_two_zero_sub_fderiv
    (vanDerPolVecField μ) σ x
  exact ⟨heq, sub_ne_zero.mp (heq.trans_ne (pow_ne_zero 2 hσ))⟩

/-- Whenever `2 ≤ nOrd` and `σ ≠ 0`, there exists a dictionary element in `bivarMonomialDict nOrd`
on which the stochastic Van der Pol Kolmogorov generator differs everywhere from the deterministic
Van der Pol Koopman generator by the nonzero constant `σ ^ 2`. -/
theorem exists_bivarMonomialDict_vanDerPol_ito_shift_ne_zero {nOrd : ℕ} (hn : 2 ≤ nOrd)
    (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ idx : Fin ((nOrd + 1) ^ 2), ∀ x : EuclideanSpace ℝ (Fin 2),
      itoKolmogorovGen (vanDerPolVecField μ) (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (fun y ↦ bivarMonomialDict nOrd y idx) x -
        fderiv ℝ (fun y ↦ bivarMonomialDict nOrd y idx) x (vanDerPolVecField μ x) = σ ^ 2 ∧
      itoKolmogorovGen (vanDerPolVecField μ) (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (fun y ↦ bivarMonomialDict nOrd y idx) x ≠
        fderiv ℝ (fun y ↦ bivarMonomialDict nOrd y idx) x (vanDerPolVecField μ x) := by
  refine ⟨bivarMonomialIdxEquiv nOrd (⟨2, by omega⟩, ⟨0, by omega⟩), fun x ↦ ?_⟩
  have hfn : (fun y ↦ bivarMonomialDict nOrd y
      (bivarMonomialIdxEquiv nOrd (⟨2, by omega⟩, ⟨0, by omega⟩))) = bivarMonomial 2 0 := by
    ext y
    simp
  rw [hfn]
  exact itoKolmogorovGen_vanDerPol_bivarMonomial_two_zero_shift μ hσ x

end ItoKolmogorovShift

/-! ### 5. Reduced-Order Koopman Forecasting and Frobenius Least-Squares Regression -/

section ReducedOrderForecast

/-- Subset of computed Koopman mode indices whose relative trajectory error `err l` lies strictly
below the threshold `tol`. -/
@[nolint defsWithUnderscore]
noncomputable def wedmdFilteredModes {μ : Type*} [Fintype μ] (err : μ → ℝ) (tol : ℝ) : Finset μ :=
  Finset.univ.filter fun l ↦ err l < tol

/-- Definitional unfolding of `wedmdFilteredModes`. -/
theorem wedmdFilteredModes_def {μ : Type*} [Fintype μ] (err : μ → ℝ) (tol : ℝ) :
    wedmdFilteredModes err tol = Finset.univ.filter fun l ↦ err l < tol := by
  rfl

@[simp, grind =]
theorem mem_wedmdFilteredModes_iff {μ : Type*} [Fintype μ] {err : μ → ℝ} {tol : ℝ} {l : μ} :
    l ∈ wedmdFilteredModes err tol ↔ err l < tol := by
  simp [wedmdFilteredModes]

/-- Increasing the error tolerance enlarges the retained mode set `wedmdFilteredModes`. -/
theorem wedmdFilteredModes_mono {μ : Type*} [Fintype μ] (err : μ → ℝ) {tol₁ tol₂ : ℝ}
    (htol : tol₁ ≤ tol₂) :
    wedmdFilteredModes err tol₁ ⊆ wedmdFilteredModes err tol₂ := by
  intro l hl
  rw [mem_wedmdFilteredModes_iff] at hl ⊢
  exact hl.trans_le htol

/-- Reduced-order WEDMD modal forecast `Θ(x) W_r exp(t Λ_r) K` mapping initial state `x : X` and
time `t : ℝ` to predicted state row vector `s → 𝕜`. -/
@[nolint defsWithUnderscore]
noncomputable def wedmdReducedOrderForecast {X 𝕜 n_d r s : Type*} [RCLike 𝕜]
    [Fintype n_d] [Fintype r] [DecidableEq r]
    (θ : X → n_d → 𝕜) (W_r : Matrix n_d r 𝕜) (lam_r : r → 𝕜) (K : Matrix r s 𝕜)
    (x : X) (t : ℝ) : s → 𝕜 :=
  Matrix.vecMul
    (Matrix.vecMul (Matrix.vecMul (θ x) W_r) (NormedSpace.exp (t • Matrix.diagonal lam_r))) K

/-- Definitional unfolding of `wedmdReducedOrderForecast`. -/
theorem wedmdReducedOrderForecast_def {X 𝕜 n_d r s : Type*} [RCLike 𝕜]
    [Fintype n_d] [Fintype r] [DecidableEq r]
    (θ : X → n_d → 𝕜) (W_r : Matrix n_d r 𝕜) (lam_r : r → 𝕜) (K : Matrix r s 𝕜)
    (x : X) (t : ℝ) :
    wedmdReducedOrderForecast θ W_r lam_r K x t =
      Matrix.vecMul
        (Matrix.vecMul (Matrix.vecMul (θ x) W_r) (NormedSpace.exp (t • Matrix.diagonal lam_r)))
        K := by
  rfl

@[simp]
theorem wedmdReducedOrderForecast_zero {X 𝕜 n_d r s : Type*} [RCLike 𝕜]
    [Fintype n_d] [Fintype r] [DecidableEq r]
    (θ : X → n_d → 𝕜) (W_r : Matrix n_d r 𝕜) (lam_r : r → 𝕜) (K : Matrix r s 𝕜) (x : X) :
    wedmdReducedOrderForecast θ W_r lam_r K x 0 = Matrix.vecMul (Matrix.vecMul (θ x) W_r) K := by
  simp [wedmdReducedOrderForecast_def]

/-- Explicit modal-sum expansion of `wedmdReducedOrderForecast` via `Matrix.exp_diagonal`. -/
theorem wedmdReducedOrderForecast_apply {X 𝕜 n_d r s : Type*} [RCLike 𝕜]
    [Fintype n_d] [Fintype r] [DecidableEq r]
    (θ : X → n_d → 𝕜) (W_r : Matrix n_d r 𝕜) (lam_r : r → 𝕜) (K : Matrix r s 𝕜)
    (x : X) (t : ℝ) (j : s) :
    wedmdReducedOrderForecast θ W_r lam_r K x t j =
      ∑ l : r, ((Matrix.vecMul (θ x) W_r) l * NormedSpace.exp ((t : 𝕜) * lam_r l)) * K l j := by
  have hdiag : t • Matrix.diagonal lam_r = Matrix.diagonal (fun l ↦ (t : 𝕜) * lam_r l) := by
    ext a b
    by_cases hab : a = b <;> simp [hab, Algebra.smul_def]
  rw [wedmdReducedOrderForecast_def, hdiag, Matrix.exp_diagonal, Pi.exp_def]
  have hvm : Matrix.vecMul (Matrix.vecMul (θ x) W_r)
      (Matrix.diagonal fun l ↦ NormedSpace.exp ((t : 𝕜) * lam_r l)) =
      fun l ↦ (Matrix.vecMul (θ x) W_r) l * NormedSpace.exp ((t : 𝕜) * lam_r l) :=
    funext (Matrix.vecMul_diagonal _ _)
  rw [hvm]
  rfl

/-- Frobenius-norm Pythagorean decomposition for the Moore–Penrose regression matrix
`K_opt = Z.pinv * Y`: for every `K : Matrix r s 𝕜`,
`‖Y - Z * K‖ ^ 2 = ‖Y - Z * (Z.pinv * Y)‖ ^ 2 + ‖Z * (Z.pinv * Y - K)‖ ^ 2`. -/
theorem frobenius_norm_sub_mul_pinv_sq_add {𝕜 m r s : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype r] [Fintype s]
    (Z : Matrix m r 𝕜) (Y : Matrix m s 𝕜) (K : Matrix r s 𝕜) :
    ‖Y - Z * K‖ ^ 2 = ‖Y - Z * (Z.pinv * Y)‖ ^ 2 + ‖Z * (Z.pinv * Y - K)‖ ^ 2 := by
  have hsplit : Y - Z * K = (Y - Z * (Z.pinv * Y)) + Z * (Z.pinv * Y - K) := by
    rw [Matrix.mul_sub, sub_add_sub_cancel]
  have horth_mat : (Y - Z * (Z.pinv * Y))ᴴ * Z = 0 := by
    have hconj : (Zᴴ * (Y - Z * (Z.pinv * Y))) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.conjTranspose_mul_self_mul_pinv, sub_self]
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] using
      congrArg conjTranspose hconj
  have horth : ⟪Y - Z * (Z.pinv * Y), Z * (Z.pinv * Y - K)⟫_𝕜 = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, ← Matrix.mul_assoc, horth_mat,
      Matrix.zero_mul, Matrix.trace_zero]
  rw [hsplit]
  simp only [sq]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth

/-- Global Frobenius-norm least-squares optimality of `Z.pinv * Y`:
`‖Y - Z * (Z.pinv * Y)‖ ≤ ‖Y - Z * K‖` for every `K : Matrix r s 𝕜`. -/
theorem frobenius_norm_sub_mul_pinv_le {𝕜 m r s : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype r] [Fintype s]
    (Z : Matrix m r 𝕜) (Y : Matrix m s 𝕜) (K : Matrix r s 𝕜) :
    ‖Y - Z * (Z.pinv * Y)‖ ≤ ‖Y - Z * K‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [frobenius_norm_sub_mul_pinv_sq_add Z Y K]
  linarith [sq_nonneg ‖Z * (Z.pinv * Y - K)‖]

/-- Minimum-Frobenius-norm uniqueness of `Z.pinv * Y` among all Frobenius least-squares
minimizers: if `‖Y - Z * K‖ ≤ ‖Y - Z * (Z.pinv * Y)‖`, then
`‖K‖ ^ 2 = ‖Z.pinv * Y‖ ^ 2 + ‖K - Z.pinv * Y‖ ^ 2`, `‖Z.pinv * Y‖ ≤ ‖K‖`, and equality of
Frobenius norms forces `K = Z.pinv * Y`. -/
theorem frobenius_norm_pinv_mul_minimal {𝕜 m r s : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype r] [Fintype s]
    {Z : Matrix m r 𝕜} {Y : Matrix m s 𝕜} {K : Matrix r s 𝕜}
    (hmin : ‖Y - Z * K‖ ≤ ‖Y - Z * (Z.pinv * Y)‖) :
    ‖K‖ ^ 2 = ‖Z.pinv * Y‖ ^ 2 + ‖K - Z.pinv * Y‖ ^ 2 ∧
      ‖Z.pinv * Y‖ ≤ ‖K‖ ∧ (‖K‖ = ‖Z.pinv * Y‖ → K = Z.pinv * Y) := by
  have heq_res : ‖Y - Z * K‖ = ‖Y - Z * (Z.pinv * Y)‖ :=
    le_antisymm hmin (frobenius_norm_sub_mul_pinv_le Z Y K)
  have hpyth := frobenius_norm_sub_mul_pinv_sq_add Z Y K
  rw [heq_res] at hpyth
  have hZK_zero : Z * (Z.pinv * Y - K) = 0 :=
    norm_eq_zero.mp (by nlinarith [norm_nonneg (Z * (Z.pinv * Y - K))])
  have hZK_neg : Z * (K - Z.pinv * Y) = 0 := by
    rw [← neg_sub (Z.pinv * Y) K, Matrix.mul_neg, hZK_zero, neg_zero]
  have horth : ⟪Z.pinv * Y, K - Z.pinv * Y⟫_𝕜 = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    have hpinv_expand : (Z.pinv * Y)ᴴ = Yᴴ * Z.pinvᴴ * (Z.pinv * Z) := by
      have h1 : Z.pinv = Z.pinv * Z * Z.pinv := (Matrix.pinv_mul_self_mul_pinv Z).symm
      conv_lhs => rw [h1]
      rw [Matrix.mul_assoc, conjTranspose_mul, conjTranspose_mul,
        (Matrix.isHermitian_pinv_mul Z).eq, Matrix.mul_assoc]
    rw [hpinv_expand, Matrix.mul_assoc, Matrix.mul_assoc _ Z _, hZK_neg, Matrix.mul_zero,
      Matrix.mul_zero, Matrix.trace_zero]
  have hK_pyth : ‖K‖ ^ 2 = ‖Z.pinv * Y‖ ^ 2 + ‖K - Z.pinv * Y‖ ^ 2 := by
    conv_lhs => rw [← add_sub_cancel (Z.pinv * Y) K]
    simp only [sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  refine ⟨hK_pyth, le_of_sq_le_sq (by linarith [sq_nonneg ‖K - Z.pinv * Y‖]) (norm_nonneg K),
    fun hn ↦ sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
  rw [hn] at hK_pyth
  nlinarith [norm_nonneg (K - Z.pinv * Y)]

end ReducedOrderForecast

/-! ### 6. Directed Spectral Deviation `d_S` -/

section SpectralDirectedDist

/-- Directed Hausdorff spectral deviation `max_l min_n ‖σ_ns l - σ_cl n‖` from a nonempty finite
noisy spectrum `σ_ns : ι → ℂ` to a nonempty finite clean spectrum `σ_cl : κ → ℂ`. -/
@[nolint defsWithUnderscore]
noncomputable def spectralDirectedDist {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] (σ_ns : ι → ℂ) (σ_cl : κ → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun l ↦
    Finset.univ.inf' Finset.univ_nonempty fun n ↦ ‖σ_ns l - σ_cl n‖

/-- Definitional unfolding of `spectralDirectedDist`. -/
theorem spectralDirectedDist_def {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] (σ_ns : ι → ℂ) (σ_cl : κ → ℂ) :
    spectralDirectedDist σ_ns σ_cl =
      Finset.univ.sup' Finset.univ_nonempty fun l ↦
        Finset.univ.inf' Finset.univ_nonempty fun n ↦ ‖σ_ns l - σ_cl n‖ := by
  rfl

/-- **Exact bridge to canonical `Metric.directedHausdorffDist`.** On nonempty finite index types,
`spectralDirectedDist σ_ns σ_cl` equals the directed Hausdorff semidistance from `Set.range σ_ns`
to `Set.range σ_cl`. -/
theorem spectralDirectedDist_eq_directedHausdorffDist {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] (σ_ns : ι → ℂ) (σ_cl : κ → ℂ) :
    spectralDirectedDist σ_ns σ_cl =
      Metric.directedHausdorffDist (Set.range σ_ns) (Set.range σ_cl) := by
  have hC : IsCompact (Set.range σ_ns) := (Set.finite_range σ_ns).isCompact
  have hCne : (Set.range σ_ns).Nonempty := Set.range_nonempty σ_ns
  have hD : IsCompact (Set.range σ_cl) := (Set.finite_range σ_cl).isCompact
  have hDne : (Set.range σ_cl).Nonempty := Set.range_nonempty σ_cl
  have hinf : ∀ l : ι,
      (Finset.univ.inf' Finset.univ_nonempty fun n ↦ ‖σ_ns l - σ_cl n‖) =
        Metric.infDist (σ_ns l) (Set.range σ_cl) := fun l ↦ by
    apply le_antisymm
    · obtain ⟨_, ⟨n, rfl⟩, hdist⟩ := hD.exists_infDist_eq_dist hDne (σ_ns l)
      rw [hdist, dist_eq_norm]
      exact Finset.inf'_le (fun m ↦ ‖σ_ns l - σ_cl m‖) (Finset.mem_univ n)
    · obtain ⟨n, _, hn⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun m ↦ ‖σ_ns l - σ_cl m‖)
      rw [hn, ← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem ⟨n, rfl⟩
  rw [spectralDirectedDist_def]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_) ?_
  · rw [hinf l]
    exact Metric.infDist_le_directedHausdorffDist hC ⟨l, rfl⟩
  · rw [Metric.directedHausdorffDist_le_iff hC hCne]
    rintro _ ⟨l, rfl⟩
    rw [← hinf l]
    exact Finset.le_sup'
      (fun i ↦ Finset.univ.inf' Finset.univ_nonempty fun n ↦ ‖σ_ns i - σ_cl n‖)
      (Finset.mem_univ l)

/-- `spectralDirectedDist` is nonnegative for all nonempty finite spectra. -/
theorem spectralDirectedDist_nonneg {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] (σ_ns : ι → ℂ) (σ_cl : κ → ℂ) :
    0 ≤ spectralDirectedDist σ_ns σ_cl := by
  rw [spectralDirectedDist_eq_directedHausdorffDist]
  exact Metric.directedHausdorffDist_nonneg

@[simp]
theorem spectralDirectedDist_self {ι : Type*} [Fintype ι] [Nonempty ι] (σ : ι → ℂ) :
    spectralDirectedDist σ σ = 0 := by
  rw [spectralDirectedDist_eq_directedHausdorffDist]
  exact Metric.directedHausdorffDist_self _

/-- `spectralDirectedDist σ_ns σ_cl = 0` if and only if every value of `σ_ns` appears in `σ_cl`
(`Set.range σ_ns ⊆ Set.range σ_cl`). -/
theorem spectralDirectedDist_eq_zero_iff {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] (σ_ns : ι → ℂ) (σ_cl : κ → ℂ) :
    spectralDirectedDist σ_ns σ_cl = 0 ↔ Set.range σ_ns ⊆ Set.range σ_cl := by
  rw [spectralDirectedDist_eq_directedHausdorffDist]
  exact Metric.directedHausdorffDist_eq_zero_iff_subset (Set.finite_range σ_ns).isCompact
    (Set.finite_range σ_cl).isCompact.isClosed (Set.range_nonempty σ_cl)

/-- Directed triangle inequality for `spectralDirectedDist`. -/
theorem spectralDirectedDist_triangle {ι κ ν : Type*}
    [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] [Fintype ν] [Nonempty ν]
    (σ₁ : ι → ℂ) (σ₂ : κ → ℂ) (σ₃ : ν → ℂ) :
    spectralDirectedDist σ₁ σ₃ ≤
      spectralDirectedDist σ₁ σ₂ + spectralDirectedDist σ₂ σ₃ := by
  simp only [spectralDirectedDist_eq_directedHausdorffDist]
  exact Metric.directedHausdorffDist_triangle (Set.finite_range σ₁).isCompact
    (Set.finite_range σ₂).isCompact (Set.range_nonempty σ₂)

/-- Indexwise perturbation Lipschitz bound: perturbing each eigenvalue `σ l` by `δ l` shifts
`spectralDirectedDist` by at most `max_l ‖δ l‖`. -/
theorem spectralDirectedDist_add_le {ι : Type*} [Fintype ι] [Nonempty ι] (σ δ : ι → ℂ) :
    spectralDirectedDist (fun l ↦ σ l + δ l) σ ≤
      Finset.univ.sup' Finset.univ_nonempty fun l ↦ ‖δ l‖ := by
  refine Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_
  calc (Finset.univ.inf' Finset.univ_nonempty fun n ↦ ‖(σ l + δ l) - σ n‖)
      ≤ ‖(σ l + δ l) - σ l‖ := Finset.inf'_le (fun n ↦ ‖(σ l + δ l) - σ n‖) (Finset.mem_univ l)
    _ = ‖δ l‖ := by rw [add_sub_cancel_left]
    _ ≤ Finset.univ.sup' Finset.univ_nonempty fun m ↦ ‖δ m‖ :=
        Finset.le_sup' (fun m ↦ ‖δ m‖) (Finset.mem_univ l)

/-- Reverse perturbation Lipschitz bound `spectralDirectedDist σ (σ + δ) ≤ max_l ‖δ l‖`. -/
theorem spectralDirectedDist_le_of_add {ι : Type*} [Fintype ι] [Nonempty ι] (σ δ : ι → ℂ) :
    spectralDirectedDist σ (fun l ↦ σ l + δ l) ≤
      Finset.univ.sup' Finset.univ_nonempty fun l ↦ ‖δ l‖ := by
  refine Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_
  calc (Finset.univ.inf' Finset.univ_nonempty fun n ↦ ‖σ l - (σ n + δ n)‖)
      ≤ ‖σ l - (σ l + δ l)‖ := Finset.inf'_le (fun n ↦ ‖σ l - (σ n + δ n)‖) (Finset.mem_univ l)
    _ = ‖δ l‖ := by rw [sub_add_cancel_left, norm_neg]
    _ ≤ Finset.univ.sup' Finset.univ_nonempty fun m ↦ ‖δ m‖ :=
        Finset.le_sup' (fun m ↦ ‖δ m‖) (Finset.mem_univ l)

/-- Concrete `Fin 2` asymmetry witness: `d_S(![0, 0], ![0, 1]) = 0` while
`d_S(![0, 1], ![0, 0]) = 1`, showing that `spectralDirectedDist` is a directed Hausdorff
semidistance rather than a symmetric metric. -/
theorem spectralDirectedDist_fin_two_asymmetric :
    spectralDirectedDist (![(0 : ℂ), 0] : Fin 2 → ℂ) ![0, 1] = 0 ∧
      spectralDirectedDist (![(0 : ℂ), 1] : Fin 2 → ℂ) ![0, 0] = 1 ∧
      spectralDirectedDist (![(0 : ℂ), 0] : Fin 2 → ℂ) ![0, 1] ≠
        spectralDirectedDist (![(0 : ℂ), 1] : Fin 2 → ℂ) ![0, 0] := by
  have h01 : spectralDirectedDist (![(0 : ℂ), 0] : Fin 2 → ℂ) ![0, 1] = 0 := by
    rw [spectralDirectedDist_eq_zero_iff]
    intro z hz
    rcases hz with ⟨i, rfl⟩
    fin_cases i <;> exact ⟨0, rfl⟩
  have h10 : spectralDirectedDist (![(0 : ℂ), 1] : Fin 2 → ℂ) ![0, 0] = 1 := by
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      fin_cases i
      · exact (Finset.inf'_le (fun n : Fin 2 ↦ ‖(0 : ℂ) - (![(0 : ℂ), 0] n)‖)
          (Finset.mem_univ 0)).trans (by simp)
      · exact (Finset.inf'_le (fun n : Fin 2 ↦ ‖(1 : ℂ) - (![(0 : ℂ), 0] n)‖)
          (Finset.mem_univ 0)).trans_eq (by simp)
    · have hge : (1 : ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty
          (fun n : Fin 2 ↦ ‖(![(0 : ℂ), 1] (1 : Fin 2)) - (![(0 : ℂ), 0] n)‖) := by
        rw [Finset.le_inf'_iff]
        intro n _
        fin_cases n <;> simp
      exact hge.trans (Finset.le_sup'
        (fun l : Fin 2 ↦ Finset.univ.inf' Finset.univ_nonempty fun n : Fin 2 ↦
          ‖(![(0 : ℂ), 1] l) - (![(0 : ℂ), 0] n)‖)
        (Finset.mem_univ 1))
  exact ⟨h01, h10, by rw [h01, h10]; norm_num⟩

end SpectralDirectedDist

end Papers.arxiv_2607_25950
