module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Carlos del Valle, Paul Bergold,
   Karolina Kropielnicka, "Time-Dependent Logarithmic Perturbation Theory for Quantum Dynamics:
   Formulation and Applications", arXiv:2604.14812 (v2), https://arxiv.org/abs/2604.14812, DOI:
   https://doi.org/10.1088/1751-8121/ae8c92. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_14812.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time-Independent Logarithmic Perturbation Theory and Conjugated Generator

This module formalizes Section 1 (`Sec:LPT`, `TDLPT-revised_v2.tex` lines 141–208) and the
conjugated generator and truncation norm-breaking results of Section 3 (`Sec:TDLPT`,
`TDLPT-revised_v2.tex` lines 348 and 432–456) of del Valle, Bergold, and Kropielnicka
(`arXiv:2604.14812v2`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.«arxiv-2604.14812».tiExpAnsatz`,
  `Papers.«arxiv-2604.14812».ti_exp_ansatz_schrodinger_iff_riccati`: stationary exponential ansatz
  `ψ(x) = exp(-φ(x))` and Riccati equivalence for `(H₀ + λ V₁) ψ = E ψ`.
* `Papers.«arxiv-2604.14812».tiPseudopotential`,
  `Papers.«arxiv-2604.14812».tiPartialPhase`, `Papers.«arxiv-2604.14812».tiPartialEnergy`,
  `Papers.«arxiv-2604.14812».ti_truncated_schrodinger_residual`,
  `Papers.«arxiv-2604.14812».ti_truncated_riccati_isBigO_iff`: time-independent logarithmic
  perturbation hierarchy (`eq:PT`).
* `Papers.«arxiv-2604.14812».ti_lpt_divergence`,
  `Papers.«arxiv-2604.14812».ti_lpt_energy_integral`,
  `Papers.«arxiv-2604.14812».oneD_interval_divergence_eq_zero`,
  `Papers.«arxiv-2604.14812».oneD_univ_divergence_eq_zero`: divergence form (`eq:LPT_divergence`),
  ground-state energy integral (`eq:LPT_energy_integral`), and 1D boundary-vanishing criteria.
* `Papers.«arxiv-2604.14812».gaugeOp_exp_phi0_mul`,
  `Papers.«arxiv-2604.14812».exp_neg_phi0_mul_gaugeOp_exp_phi0`: conjugated generator
  intertwining `L(e^{φ₀} v) = e^{φ₀}(H₀ - E₀) v` (`eq:formula_LR`).
* `Papers.«arxiv-2604.14812».truncExpWavefun`,
  `Papers.«arxiv-2604.14812».truncExpWavefun_norm_sq_sub_one_isBigO`,
  `Papers.«arxiv-2604.14812».truncExpWavefun_norm_breaks_of_ne_zero`: `O(λ^{N+1})`
  normalization deviation of the `N`-th order truncated exponential ansatz.
* `Papers.«arxiv-2604.14812».ti_lpt_harmonic_ground_witness`: unconditional 1D harmonic
  oscillator witness verifying all hypotheses and non-trivial `N = 1` norm breaking.
-/

public section

namespace Papers.arxiv_2604_14812

open MeasureTheory Filter Set
open scoped BigOperators Topology

section SpatialHelpers

variable {d : ℕ}

private lemma differentiableAt_ofReal_fn {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) :
    DifferentiableAt ℝ (fun y ↦ (φ y : ℂ)) x := Complex.ofRealCLM.differentiableAt.comp x hφ

private lemma hasFDerivAt_cexp_fn {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {u' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : HasFDerivAt u u' x) :
    HasFDerivAt (fun y ↦ Complex.exp (u y)) (Complex.exp (u x) • u') x := by
  have hexp : HasFDerivAt Complex.exp (Complex.exp (u x) • ContinuousLinearMap.id ℝ ℂ) (u x) :=
    ((Complex.hasDerivAt_exp (u x)).hasFDerivAt.restrictScalars ℝ).congr_fderiv
      (by ext1 v; simp [smul_eq_mul]; ring)
  exact (hexp.comp x hu).congr_fderiv (by ext1 v; simp)

private lemma partialDir_sub_const_fn (i : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℂ) (c : ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : partialDir i (fun y ↦ u y - c) x = partialDir i u x := by
  simp only [partialDir_def, fderiv_sub_const]

private lemma laplacian_neg_fn (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : laplacian (fun y ↦ -u y) x = -laplacian u x := by
  simp only [laplacian_def, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show partialDir i (fun y ↦ -u y) = fun y ↦ -partialDir i u y from funext (partialDir_neg i u),
    partialDir_neg]

private lemma cexp_partialDir_fn (i : Fin d) {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    partialDir i (fun y ↦ Complex.exp (u y)) x = Complex.exp (u x) * partialDir i u x := by
  simp only [partialDir_def, (hasFDerivAt_cexp_fn hu.hasFDerivAt).fderiv, smul_apply, smul_eq_mul]

private lemma cexp_laplacian_fn {u : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hux : ∀ᶠ y in nhds x, DifferentiableAt ℝ u y)
    (hu2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i u) x) :
    laplacian (fun y ↦ Complex.exp (u y)) x =
      Complex.exp (u x) * (laplacian u x + gradDot u u x) := by
  simp only [laplacian_def, gradDot_def, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDir_congr_eventuallyEq (by
      filter_upwards [hux] with y hy; exact cexp_partialDir_fn i hy),
    partialDir_mul i (hasFDerivAt_cexp_fn hux.self_of_nhds.hasFDerivAt).differentiableAt (hu2 i),
    cexp_partialDir_fn i hux.self_of_nhds]; ring

private lemma laplacian_mul_fn {a b : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)}
    (ha : ∀ᶠ y in nhds x, DifferentiableAt ℝ a y)
    (hb : ∀ᶠ y in nhds x, DifferentiableAt ℝ b y)
    (ha2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i a) x)
    (hb2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i b) x) :
    laplacian (fun y ↦ a y * b y) x =
      a x * laplacian b x + 2 * gradDot a b x + laplacian a x * b x := by
  simp only [laplacian_def, gradDot_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDir_congr_eventuallyEq (by
      filter_upwards [ha, hb] with y hay hby; exact partialDir_mul i hay hby),
    partialDir_add i (ha.self_of_nhds.fun_mul (hb2 i)) ((ha2 i).fun_mul hb.self_of_nhds),
    partialDir_mul i ha.self_of_nhds (hb2 i), partialDir_mul i (ha2 i) hb.self_of_nhds]; ring

private lemma partialDir_finset_sum_fn {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℂ) (i : Fin d) {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    partialDir i (fun y ↦ ∑ a ∈ s, f a y) x = ∑ a ∈ s, partialDir i (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs' : ∀ b ∈ s, DifferentiableAt ℝ (f b) x := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simp only [Finset.sum_insert ha]
    rw [partialDir_add i (hf a (Finset.mem_insert_self a s)) (DifferentiableAt.fun_sum hs'), ih hs']

private lemma laplacian_finset_sum_fn {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℂ) {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ a ∈ s, ∀ᶠ y in nhds x, DifferentiableAt ℝ (f a) y)
    (hf2 : ∀ a ∈ s, ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (f a)) x) :
    laplacian (fun y ↦ ∑ a ∈ s, f a y) x = ∑ a ∈ s, laplacian (f a) x := by
  simp only [laplacian_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : partialDir i (fun y ↦ ∑ a ∈ s, f a y) =ᶠ[nhds x]
      fun y ↦ ∑ a ∈ s, partialDir i (f a) y := by
    filter_upwards [(Filter.eventually_all_finset s).mpr hf] with y hy
    exact partialDir_finset_sum_fn s f i hy
  rw [partialDir_congr_eventuallyEq heq]
  exact partialDir_finset_sum_fn s (fun a ↦ partialDir i (f a)) i fun a ha ↦ hf2 a ha i

private lemma gradDot_finset_sum_left_fn {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℂ) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    {x : EuclideanSpace ℝ (Fin d)} (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    gradDot (fun y ↦ ∑ a ∈ s, f a y) g x = ∑ a ∈ s, gradDot (f a) g x := by
  simp only [gradDot_def, partialDir_finset_sum_fn s f _ hf, Finset.sum_mul]; exact Finset.sum_comm

private lemma gradDot_finset_sum_right_fn {ι : Type*} (s : Finset ι)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (g : ι → EuclideanSpace ℝ (Fin d) → ℂ)
    {x : EuclideanSpace ℝ (Fin d)} (hg : ∀ a ∈ s, DifferentiableAt ℝ (g a) x) :
    gradDot f (fun y ↦ ∑ a ∈ s, g a y) x = ∑ a ∈ s, gradDot f (g a) x := by
  rw [gradDot_comm, gradDot_finset_sum_left_fn s g f hg]
  exact Finset.sum_congr rfl fun a _ ↦ gradDot_comm (g a) f x

end SpatialHelpers

section TimeIndependentAnsatzAndHierarchy

variable {d : ℕ}

/-- Time-independent exponential wave-function ansatz `ψ(x) = exp(-φ(x))` (`TDLPT-revised_v2.tex`,
line 159). -/
noncomputable def tiExpAnsatz (φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ := Complex.exp (-φ x)

theorem tiExpAnsatz_def (φ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    tiExpAnsatz φ x = Complex.exp (-φ x) := by rfl

@[simp]
theorem tiExpAnsatz_ne_zero (φ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    tiExpAnsatz φ x ≠ 0 := Complex.exp_ne_zero _

theorem tiExpAnsatz_ofReal (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    tiExpAnsatz (fun y ↦ (φ₀ y : ℂ)) x = (Real.exp (-φ₀ x) : ℂ) := by
  rw [tiExpAnsatz_def, Complex.ofReal_exp, Complex.ofReal_neg]

/-- Spatial partial derivative of `tiExpAnsatz φ`: `∂_i (exp(-φ)) = -exp(-φ) ∂_i φ`. -/
theorem tiExpAnsatz_partialDir (i : Fin d) {φ : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) :
    partialDir i (tiExpAnsatz φ) x = -tiExpAnsatz φ x * partialDir i φ x := by
  rw [show tiExpAnsatz φ = fun y ↦ Complex.exp (-φ y) from funext (tiExpAnsatz_def φ),
    cexp_partialDir_fn i hφ.fun_neg, partialDir_neg]; dsimp only; rw [← tiExpAnsatz_def]; ring

/-- Spatial Laplacian of `tiExpAnsatz φ`: `Δ(exp(-φ)) = exp(-φ) (-Δφ + ∇φ · ∇φ)`. -/
theorem tiExpAnsatz_laplacian {φ : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hφx : ∀ᶠ y in nhds x, DifferentiableAt ℝ φ y)
    (hφ2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i φ) x) :
    laplacian (tiExpAnsatz φ) x =
      tiExpAnsatz φ x * (-laplacian φ x + gradDot φ φ x) := by
  have hnegx : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ -φ z) y := by
    filter_upwards [hφx] with y hy; exact hy.neg
  have hneg2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (fun y ↦ -φ y)) x := fun i ↦ by
    rw [show partialDir i (fun y ↦ -φ y) = fun y ↦ -partialDir i φ y from
      funext (partialDir_neg i φ)]
    exact (hφ2 i).neg
  have hg : gradDot (fun y ↦ -φ y) (fun y ↦ -φ y) x = gradDot φ φ x := by
    simp only [gradDot_def, partialDir_neg, neg_mul_neg]
  rw [show tiExpAnsatz φ = fun y ↦ Complex.exp (-φ y) from funext (tiExpAnsatz_def φ),
    cexp_laplacian_fn hnegx hneg2, laplacian_neg_fn, hg]

/-- Equivalence between the perturbed stationary Schrödinger equation `(H₀ + λ V₁) ψ = E ψ`
(`eq:SE`, `TDLPT-revised_v2.tex` line 150) for `ψ = exp(-φ)` and the stationary Riccati equation
`Δφ - (∇φ)² = 2 (E - V₀ - λ V₁)`. -/
theorem ti_exp_ansatz_schrodinger_iff_riccati {V₀ V₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℂ} {E : ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hφx : ∀ᶠ y in nhds x, DifferentiableAt ℝ φ y)
    (hφ2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i φ) x) :
    schrodingerOp (fun y ↦ V₀ y + lam * V₁ y) (tiExpAnsatz φ) x = E * tiExpAnsatz φ x ↔
      laplacian φ x - gradDot φ φ x = 2 * (E - (V₀ x : ℂ) - (lam : ℂ) * (V₁ x : ℂ)) := by
  rw [schrodingerOp_def, tiExpAnsatz_laplacian hφx hφ2]
  have hl : -(1 / 2 : ℂ) * (tiExpAnsatz φ x * (-laplacian φ x + gradDot φ φ x)) +
      ((V₀ x + lam * V₁ x : ℝ) : ℂ) * tiExpAnsatz φ x = tiExpAnsatz φ x *
        ((1 / 2 : ℂ) * (laplacian φ x - gradDot φ φ x) + (V₀ x : ℂ) + (lam : ℂ) * (V₁ x : ℂ)) := by
    push_cast; ring
  rw [hl, mul_comm E (tiExpAnsatz φ x), mul_right_inj' (tiExpAnsatz_ne_zero φ x)]
  exact ⟨fun h ↦ by linear_combination 2 * h, fun h ↦ by linear_combination (1 / 2 : ℂ) * h⟩

/-- Static `n`-th order TI-LPT pseudopotential `Q_n(x)` (`TDLPT-revised_v2.tex` line 183):
`Q_0 = 0`, `Q_1 = V₁`, and `Q_n = -(1 / 2) ∑_{k=1}^{n-1} ∇φ_k · ∇φ_{n-k}` for `n ≥ 2`. -/
noncomputable def tiPseudopotential (V₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  pseudopotential (fun y _ ↦ (V₁ y : ℂ)) (fun k y _ ↦ φ k y) n x 0

theorem tiPseudopotential_def (V₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    tiPseudopotential V₁ φ n x =
      pseudopotential (fun y _ ↦ (V₁ y : ℂ)) (fun k y _ ↦ φ k y) n x 0 := by rfl

@[simp]
theorem tiPseudopotential_zero (V₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    tiPseudopotential V₁ φ 0 x = 0 := pseudopotential_zero _ _ x 0

@[simp]
theorem tiPseudopotential_one (V₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    tiPseudopotential V₁ φ 1 x = (V₁ x : ℂ) := pseudopotential_one _ _ x 0

theorem tiPseudopotential_add_two (V₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    tiPseudopotential V₁ φ (n + 2) x =
      -(1 / 2 : ℂ) * ∑ k ∈ Finset.Icc 1 (n + 1), gradDot (φ k) (φ (n + 2 - k)) x := by
  rw [tiPseudopotential_def, pseudopotential_add_two]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ gradDot_comm _ _ x)

@[simp]
theorem tiPseudopotential_two (V₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    tiPseudopotential V₁ φ 2 x = -(1 / 2 : ℂ) * gradDot (φ 1) (φ 1) x := by
  simp [tiPseudopotential_add_two]

/-- Coincidence between the time-dependent pseudopotential on `Φ_k(x, t) = -φ_k(x) - i E_k t`
(`eq:TI`) and `tiPseudopotential`. -/
theorem pseudopotential_ti_phase_eq (V₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ) (E : ℕ → ℂ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    pseudopotential (fun y _ ↦ (V₁ y : ℂ))
        (fun k y s ↦ -φ k y - Complex.I * E k * (s : ℂ)) n x t =
      tiPseudopotential V₁ φ n x := by
  match n with
  | 0 | 1 => simp
  | m + 2 =>
    rw [pseudopotential_add_two, tiPseudopotential_add_two]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [gradDot_comm]
    simp only [gradDot_def, partialDir_sub_const_fn, partialDir_neg, neg_mul_neg]

/-- Truncated TI-LPT phase series `φ^(N)(x; λ) = ∑_{n=0}^N λ^n φ_n(x)` (`eq:PT`). -/
noncomputable def tiPartialPhase (φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ) (N : ℕ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ := ∑ n ∈ Finset.range (N + 1), (lam : ℂ) ^ n * φ n x

theorem tiPartialPhase_def (φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ) (N : ℕ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    tiPartialPhase φ N lam x = ∑ n ∈ Finset.range (N + 1), (lam : ℂ) ^ n * φ n x := by rfl

@[simp]
theorem tiPartialPhase_zero (φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : tiPartialPhase φ 0 lam x = φ 0 x := by
  simp [tiPartialPhase_def]

/-- Truncated TI-LPT energy series `E^(N)(λ) = ∑_{n=0}^N λ^n E_n` (`eq:PT`). -/
noncomputable def tiPartialEnergy (E : ℕ → ℂ) (N : ℕ) (lam : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), (lam : ℂ) ^ n * E n

theorem tiPartialEnergy_def (E : ℕ → ℂ) (N : ℕ) (lam : ℝ) :
    tiPartialEnergy E N lam = ∑ n ∈ Finset.range (N + 1), (lam : ℂ) ^ n * E n := by rfl

@[simp]
theorem tiPartialEnergy_zero (E : ℕ → ℂ) (lam : ℝ) : tiPartialEnergy E 0 lam = E 0 := by
  simp [tiPartialEnergy_def]

private lemma sum_range_succ_split {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), f n = f 0 + ∑ n ∈ Finset.Icc 1 N, f n := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N),
    show Finset.Ico 1 (N + 1) = Finset.Icc 1 N from by ext k; simp]

private lemma scaled_Icc_reg (φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ) (N : ℕ) (lam : ℝ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hφx : ∀ n ∈ Finset.Icc 1 N, ∀ᶠ y in nhds x, DifferentiableAt ℝ (φ n) y)
    (hφ2 : ∀ n ∈ Finset.Icc 1 N, ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (φ n)) x) :
    (∀ᶠ y in nhds x, DifferentiableAt ℝ
        (fun y ↦ ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * φ n y) y) ∧
      (∀ i : Fin d, DifferentiableAt ℝ (partialDir i
        (fun y ↦ ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * φ n y)) x) ∧
      (∀ n ∈ Finset.Icc 1 N, ∀ᶠ y in nhds x,
        DifferentiableAt ℝ (fun z ↦ (lam : ℂ) ^ n * φ n z) y) ∧
      (∀ n ∈ Finset.Icc 1 N, ∀ i : Fin d,
        DifferentiableAt ℝ (partialDir i (fun y ↦ (lam : ℂ) ^ n * φ n y)) x) := by
  have hterm : ∀ n ∈ Finset.Icc 1 N, ∀ᶠ y in nhds x,
      DifferentiableAt ℝ (fun z ↦ (lam : ℂ) ^ n * φ n z) y := fun n hn ↦ by
    filter_upwards [hφx n hn] with y hy; exact hy.const_mul _
  have hall := (Filter.eventually_all_finset (Finset.Icc 1 N)).mpr hterm
  have hu2_term : ∀ n ∈ Finset.Icc 1 N, ∀ i : Fin d,
      DifferentiableAt ℝ (partialDir i (fun y ↦ (lam : ℂ) ^ n * φ n y)) x := fun n hn i ↦
    ((hφ2 n hn i).const_mul _).congr_of_eventuallyEq <| by
      filter_upwards [hφx n hn] with y hy; exact partialDir_const_smul i _ hy
  refine ⟨by filter_upwards [hall] with y hy; exact DifferentiableAt.fun_sum hy, fun i ↦ ?_, hterm,
    hu2_term⟩
  exact (DifferentiableAt.fun_sum fun n hn ↦ hu2_term n hn i).congr_of_eventuallyEq <| by
    filter_upwards [hall] with y hy
    exact partialDir_finset_sum_fn (Finset.Icc 1 N) (fun n z ↦ (lam : ℂ) ^ n * φ n z) i hy

private lemma ti_phase_spatial_reg {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ} {N : ℕ} {lam : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ0 : ∀ y, φ 0 y = (φ₀ y : ℂ)) (hφ₀x : ∀ᶠ y in nhds x, DifferentiableAt ℝ φ₀ y)
    (hφ₀2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (fun y ↦ (φ₀ y : ℂ))) x)
    (hφx : ∀ n ∈ Finset.Icc 1 N, ∀ᶠ y in nhds x, DifferentiableAt ℝ (φ n) y)
    (hφ2 : ∀ n ∈ Finset.Icc 1 N, ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (φ n)) x) :
    (∀ᶠ y in nhds x, DifferentiableAt ℝ (tiPartialPhase φ N lam) y) ∧
      (∀ i : Fin d, DifferentiableAt ℝ (partialDir i (tiPartialPhase φ N lam)) x) := by
  obtain ⟨hux, hu2, _, _⟩ := scaled_Icc_reg φ N lam hφx hφ2
  have hS : tiPartialPhase φ N lam =
      fun y ↦ (φ₀ y : ℂ) + ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * φ n y := funext fun y ↦ by
    rw [tiPartialPhase_def, sum_range_succ_split, pow_zero, one_mul, hφ0 y]
  have h0x : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ (φ₀ z : ℂ)) y := by
    filter_upwards [hφ₀x] with y hy; exact differentiableAt_ofReal_fn hy
  refine ⟨by filter_upwards [h0x, hux] with y h0 hyu; rw [hS]; exact h0.add hyu, fun i ↦
    ((hφ₀2 i).add (hu2 i)).congr_of_eventuallyEq <| by
      filter_upwards [h0x, hux] with y h0 hyu; rw [hS]; exact partialDir_add i h0 hyu⟩

private lemma sum_Icc_ti_gradDot_split {N : ℕ} (hN : 1 ≤ N)
    (V₁ : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    -(1 / 2 : ℂ) * ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        (lam : ℂ) ^ (j + k) * gradDot (φ j) (φ k) x + (lam : ℂ) * (V₁ x : ℂ) =
      ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * tiPseudopotential V₁ φ n x -
        (1 / 2 : ℂ) * ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
          if N < j + k then (lam : ℂ) ^ (j + k) * gradDot (φ j) (φ k) x else 0 := by
  let g : ℕ → ℕ → ℂ := fun j k ↦ (lam : ℂ) ^ (j + k) * gradDot (φ j) (φ k) x
  have hsplit : ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, g j k =
      (∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, if j + k ≤ N then g j k else 0) +
        (∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, if N < j + k then g j k else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hjk : j + k ≤ N <;> simp [hjk, show (N < j + k ↔ ¬ j + k ≤ N) by omega]
  have hlow : -(1 / 2 : ℂ) *
      (∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, if j + k ≤ N then g j k else 0) =
      ∑ n ∈ Finset.Icc 2 N, (lam : ℂ) ^ n * tiPseudopotential V₁ φ n x := by
    rw [← Finset.sum_product', ← Finset.sum_filter]
    have hfib : ∑ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 1 (n - 1), g k (n - k) =
        ∑ jk ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun jk ↦ jk.1 + jk.2 ≤ N),
          g jk.1 jk.2 := by
      rw [← Finset.sum_sigma (s := Finset.Icc 2 N) (t := fun n ↦ Finset.Icc 1 (n - 1))
        (f := fun nk ↦ g nk.2 (nk.1 - nk.2))]
      refine Finset.sum_bij (fun (nk : Σ _ : ℕ, ℕ) _ ↦ (nk.2, nk.1 - nk.2))
        (fun nk hnk ↦ by
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hnk
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩)
        (fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq ↦ by
          simp only [Finset.mem_sigma, Finset.mem_Icc, Prod.mk.injEq] at h₁ h₂ heq
          obtain ⟨rfl, rfl⟩ : a₁ = a₂ ∧ b₁ = b₂ := ⟨by omega, heq.1⟩; rfl)
        (fun jk hjk ↦ by
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hjk
          refine ⟨⟨jk.1 + jk.2, jk.1⟩, Finset.mem_sigma.mpr ?_, by ext <;> simp⟩
          dsimp only
          exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
        (fun _ _ ↦ rfl)
    rw [← hfib, Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by have := (Finset.mem_Icc.mp hn).1; omega⟩
    rw [show m + 2 - 1 = m + 1 by omega, tiPseudopotential_add_two]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ m + 2 := by have := (Finset.mem_Icc.mp hk).2; omega
    dsimp [g]; rw [Nat.add_sub_of_le hkle]; ring
  have hrhs : ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * tiPseudopotential V₁ φ n x =
      (lam : ℂ) * (V₁ x : ℂ) +
        ∑ n ∈ Finset.Icc 2 N, (lam : ℂ) ^ n * tiPseudopotential V₁ φ n x := by
    rw [show Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) from by ext n; simp; omega,
      Finset.sum_insert (by simp), pow_one, tiPseudopotential_one]
  rw [hsplit, mul_add, hlow, hrhs]; ring

/-- Exact Riccati residual of the truncated static phase `tiPartialPhase φ N lam` and energy
`tiPartialEnergy E N lam`. -/
theorem ti_truncated_riccati_residual {V₀ V₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {E₀ : ℝ}
    {φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ} {E : ℕ → ℂ} {N : ℕ} (hN : 1 ≤ N) (lam : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hφ0 : ∀ y, φ 0 y = (φ₀ y : ℂ)) (hE0 : E 0 = (E₀ : ℂ))
    (hφ₀x : ∀ᶠ y in nhds x, DifferentiableAt ℝ φ₀ y)
    (hφ₀2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (fun y ↦ (φ₀ y : ℂ))) x)
    (hRiccati : laplacian (fun y ↦ (φ₀ y : ℂ)) x -
        gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ (φ₀ y : ℂ)) x =
      2 * ((E₀ : ℂ) - (V₀ x : ℂ)))
    (hφx : ∀ n ∈ Finset.Icc 1 N, ∀ᶠ y in nhds x, DifferentiableAt ℝ (φ n) y)
    (hφ2 : ∀ n ∈ Finset.Icc 1 N, ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (φ n)) x) :
    (1 / 2 : ℂ) * (laplacian (tiPartialPhase φ N lam) x -
        gradDot (tiPartialPhase φ N lam) (tiPartialPhase φ N lam) x) +
        (V₀ x : ℂ) + (lam : ℂ) * (V₁ x : ℂ) - tiPartialEnergy E N lam =
      ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n *
          (tiPseudopotential V₁ φ n x - E n - gaugeOp φ₀ (φ n) x) -
        (1 / 2 : ℂ) * ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
          if N < j + k then (lam : ℂ) ^ (j + k) * gradDot (φ j) (φ k) x else 0 := by
  let u : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * φ n y
  have hS : tiPartialPhase φ N lam = fun y ↦ (φ₀ y : ℂ) + u y := funext fun y ↦ by
    rw [tiPartialPhase_def, sum_range_succ_split, pow_zero, one_mul, hφ0 y]
  have h0x : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ (φ₀ z : ℂ)) y := by
    filter_upwards [hφ₀x] with y hy; exact differentiableAt_ofReal_fn hy
  obtain ⟨hux, hu2, hux_term, hu2_term⟩ := scaled_Icc_reg φ N lam hφx hφ2
  have hux_self : ∀ n ∈ Finset.Icc 1 N, DifferentiableAt ℝ (fun z ↦ (lam : ℂ) ^ n * φ n z) x :=
    fun n hn ↦ (hux_term n hn).self_of_nhds
  have hlap : laplacian (tiPartialPhase φ N lam) x = laplacian (fun y ↦ (φ₀ y : ℂ)) x +
      ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * laplacian (φ n) x := by
    rw [hS, laplacian_add h0x hux hφ₀2 hu2,
      laplacian_finset_sum_fn (Finset.Icc 1 N) (fun n z ↦ (lam : ℂ) ^ n * φ n z) hux_term hu2_term]
    exact congrArg _ (Finset.sum_congr rfl fun n hn ↦
      laplacian_const_smul ((lam : ℂ) ^ n) (hφx n hn) (hφ2 n hn))
  have h0u : gradDot (fun y ↦ (φ₀ y : ℂ)) u x =
      ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * gradDot (fun y ↦ (φ₀ y : ℂ)) (φ n) x := by
    rw [gradDot_finset_sum_right_fn (Finset.Icc 1 N) _ _ hux_self]
    exact Finset.sum_congr rfl fun n hn ↦ gradDot_smul_right ((lam : ℂ) ^ n) (hφx n hn).self_of_nhds
  have huu : gradDot u u x = ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
      (lam : ℂ) ^ (j + k) * gradDot (φ j) (φ k) x := by
    rw [gradDot_finset_sum_left_fn (Finset.Icc 1 N) _ _ hux_self]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [gradDot_finset_sum_right_fn (Finset.Icc 1 N) _ _ hux_self]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [gradDot_smul_left ((lam : ℂ) ^ j) (hφx j hj).self_of_nhds,
      gradDot_smul_right ((lam : ℂ) ^ k) (hφx k hk).self_of_nhds, pow_add]; ring
  have hgd : gradDot (tiPartialPhase φ N lam) (tiPartialPhase φ N lam) x =
      gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ (φ₀ y : ℂ)) x +
        2 * ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * gradDot (fun y ↦ (φ₀ y : ℂ)) (φ n) x +
        ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
          (lam : ℂ) ^ (j + k) * gradDot (φ j) (φ k) x := by
    rw [hS, gradDot_add_left h0x.self_of_nhds hux.self_of_nhds,
      gradDot_add_right h0x.self_of_nhds hux.self_of_nhds,
      gradDot_add_right h0x.self_of_nhds hux.self_of_nhds,
      h0u, gradDot_comm u (fun y ↦ (φ₀ y : ℂ)) x, h0u, huu]; ring
  have hE : tiPartialEnergy E N lam = (E₀ : ℂ) + ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * E n := by
    rw [tiPartialEnergy_def, sum_range_succ_split, pow_zero, one_mul, hE0]
  have hgauge : ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * gaugeOp φ₀ (φ n) x =
      -(1 / 2 : ℂ) * ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * laplacian (φ n) x +
        ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * gradDot (fun y ↦ (φ₀ y : ℂ)) (φ n) x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [gaugeOp_def]; ring
  have hsp := sum_Icc_ti_gradDot_split hN V₁ φ lam x
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hlap, hgd, hE, hgauge]; linear_combination (1 / 2 : ℂ) * hRiccati + hsp

/-- Exact stationary Schrödinger residual `(H₀ + λ V₁) ψ^(N) - E^(N) ψ^(N)` for
`ψ^(N) = exp(-φ^(N))`. -/
theorem ti_truncated_schrodinger_residual {V₀ V₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {E₀ : ℝ}
    {φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ} {E : ℕ → ℂ} {N : ℕ} (hN : 1 ≤ N) (lam : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hφ0 : ∀ y, φ 0 y = (φ₀ y : ℂ)) (hE0 : E 0 = (E₀ : ℂ))
    (hφ₀x : ∀ᶠ y in nhds x, DifferentiableAt ℝ φ₀ y)
    (hφ₀2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (fun y ↦ (φ₀ y : ℂ))) x)
    (hRiccati : laplacian (fun y ↦ (φ₀ y : ℂ)) x -
        gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ (φ₀ y : ℂ)) x =
      2 * ((E₀ : ℂ) - (V₀ x : ℂ)))
    (hφx : ∀ n ∈ Finset.Icc 1 N, ∀ᶠ y in nhds x, DifferentiableAt ℝ (φ n) y)
    (hφ2 : ∀ n ∈ Finset.Icc 1 N, ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (φ n)) x) :
    schrodingerOp (fun y ↦ V₀ y + lam * V₁ y) (tiExpAnsatz (tiPartialPhase φ N lam)) x -
        tiPartialEnergy E N lam * tiExpAnsatz (tiPartialPhase φ N lam) x =
      tiExpAnsatz (tiPartialPhase φ N lam) x *
        (∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n *
            (tiPseudopotential V₁ φ n x - E n - gaugeOp φ₀ (φ n) x) -
          (1 / 2 : ℂ) * ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
            if N < j + k then (lam : ℂ) ^ (j + k) * gradDot (φ j) (φ k) x else 0) := by
  obtain ⟨hx_nhd, hx2⟩ := ti_phase_spatial_reg (lam := lam) hφ0 hφ₀x hφ₀2 hφx hφ2
  rw [schrodingerOp_def, tiExpAnsatz_laplacian hx_nhd hx2]
  have hres := ti_truncated_riccati_residual (V₁ := V₁) hN lam hφ0 hE0 hφ₀x hφ₀2 hRiccati hφx hφ2
  rw [← hres]; push_cast; ring

/-- Exact perturbed stationary eigenstate criterion: if the first `K` TI-LPT equations
`gaugeOp φ₀ (φ n) x = Q_n(x) - E_n` hold and higher cross-terms vanish, `exp(-φ^(K))` is exact. -/
theorem exact_ti_schrodinger_of_truncated_hierarchy {V₀ V₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {E₀ : ℝ}
    {φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ} {E : ℕ → ℂ} {K : ℕ} (hK : 1 ≤ K) (lam : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hφ0 : ∀ y, φ 0 y = (φ₀ y : ℂ)) (hE0 : E 0 = (E₀ : ℂ))
    (hφ₀x : ∀ᶠ y in nhds x, DifferentiableAt ℝ φ₀ y)
    (hφ₀2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (fun y ↦ (φ₀ y : ℂ))) x)
    (hRiccati : laplacian (fun y ↦ (φ₀ y : ℂ)) x -
        gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ (φ₀ y : ℂ)) x =
      2 * ((E₀ : ℂ) - (V₀ x : ℂ)))
    (hφx : ∀ n ∈ Finset.Icc 1 K, ∀ᶠ y in nhds x, DifferentiableAt ℝ (φ n) y)
    (hφ2 : ∀ n ∈ Finset.Icc 1 K, ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (φ n)) x)
    (hpde : ∀ n ∈ Finset.Icc 1 K, gaugeOp φ₀ (φ n) x = tiPseudopotential V₁ φ n x - E n)
    (htail : ∀ j ∈ Finset.Icc 1 K, ∀ k ∈ Finset.Icc 1 K, K < j + k →
      gradDot (φ j) (φ k) x = 0) :
    schrodingerOp (fun y ↦ V₀ y + lam * V₁ y) (tiExpAnsatz (tiPartialPhase φ K lam)) x =
      tiPartialEnergy E K lam * tiExpAnsatz (tiPartialPhase φ K lam) x := by
  have hres := ti_truncated_schrodinger_residual (V₁ := V₁) hK lam hφ0 hE0 hφ₀x hφ₀2
    hRiccati hφx hφ2
  have h1 : ∑ n ∈ Finset.Icc 1 K, (lam : ℂ) ^ n *
      (tiPseudopotential V₁ φ n x - E n - gaugeOp φ₀ (φ n) x) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by rw [hpde n hn]; ring
  have h2 : ∑ j ∈ Finset.Icc 1 K, ∑ k ∈ Finset.Icc 1 K,
      (if K < j + k then (lam : ℂ) ^ (j + k) * gradDot (φ j) (φ k) x else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun k hk ↦ by
      split_ifs with hjk
      · rw [htail j hj k hk hjk, mul_zero]
      · rfl
  rw [h1, h2, mul_zero, sub_zero, mul_zero] at hres; exact sub_eq_zero.mp hres

private lemma sum_Icc_mul_pow_isBigO_pow_succ_iff {N : ℕ} (c : ℕ → ℂ) :
    ((fun lam : ℝ ↦ ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * c n)
      =O[nhds (0 : ℝ)] fun lam : ℝ ↦ lam ^ (N + 1)) ↔
    ∀ n ∈ Finset.Icc 1 N, c n = 0 := by
  constructor
  · intro hO k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
      have hsplit : ∀ lam : ℝ,
          ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * c n =
            ∑ n ∈ Finset.Icc k N, (lam : ℂ) ^ n * c n := fun lam ↦ by
        refine (Finset.sum_subset (Finset.Icc_subset_Icc_left hk1) ?_).symm
        intro j hj hjnot
        rw [ih j (by rw [Finset.mem_Icc] at hj hjnot; omega) hj, mul_zero]
      have hdiv_zero : Tendsto (fun lam : ℝ ↦
          (∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * c n) / (lam : ℂ) ^ k)
          (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        obtain ⟨C, hC⟩ := hO.bound
        have hbound : (fun lam : ℝ ↦
            (∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * c n) / (lam : ℂ) ^ k)
            =O[𝓝[≠] (0 : ℝ)] fun lam : ℝ ↦ lam ^ (N + 1 - k) := by
          rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
          filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with lam hlam hne
          rw [norm_div, norm_pow, Complex.norm_real,
            div_le_iff₀ (pow_pos (norm_pos_iff.mpr hne) k)]
          calc ‖∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * c n‖ ≤ C * ‖lam ^ (N + 1)‖ := hlam
            _ = C * ‖lam ^ (N + 1 - k)‖ * ‖lam‖ ^ k := by
                simp only [norm_pow]; rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
        have hc := ((continuous_pow (N + 1 - k)).continuousAt (x := (0 : ℝ))).tendsto
        rw [zero_pow (by omega : N + 1 - k ≠ 0)] at hc
        exact hbound.trans_tendsto (hc.mono_left nhdsWithin_le_nhds)
      have hdiv_lim : Tendsto (fun lam : ℝ ↦
          (∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * c n) / (lam : ℂ) ^ k)
          (𝓝[≠] (0 : ℝ)) (𝓝 (c k)) := by
        have hcont : Continuous (fun lam : ℝ ↦
            c k + ∑ n ∈ Finset.Icc (k + 1) N, (lam : ℂ) ^ (n - k) * c n) := by fun_prop
        have h0 : c k + ∑ n ∈ Finset.Icc (k + 1) N, ((0 : ℝ) : ℂ) ^ (n - k) * c n = c k := by
          rw [add_eq_left]; refine Finset.sum_eq_zero fun n hn ↦ ?_
          have hkn := (Finset.mem_Icc.mp hn).1
          rw [Complex.ofReal_zero, zero_pow (by omega), zero_mul]
        have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
        rw [h0] at ht; refine ht.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with lam hne
        have hlam_c : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
        rw [hsplit lam, ← Finset.insert_Icc_add_one_left_eq_Icc hkN,
          Finset.sum_insert (by simp), add_div, mul_comm ((lam : ℂ) ^ k) (c k),
          mul_div_cancel_right₀ _ (pow_ne_zero k hlam_c), Finset.sum_div]
        congr 1; refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [eq_div_iff (pow_ne_zero k hlam_c), mul_assoc, mul_comm (c n), ← mul_assoc,
          ← pow_add, Nat.sub_add_cancel (Nat.le_of_succ_le (Finset.mem_Icc.mp hn).1)]
      exact tendsto_nhds_unique hdiv_lim hdiv_zero
  · intro hc
    rw [show (fun lam : ℝ ↦ ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n * c n) = fun _ ↦ 0 from
      funext fun lam ↦ Finset.sum_eq_zero fun n hn ↦ by rw [hc n hn, mul_zero]]
    exact Asymptotics.isBigO_zero _ _

/-- Order-by-order TI-LPT hierarchy equivalence (`eq:PT`, `TDLPT-revised_v2.tex` line 165). -/
theorem ti_truncated_riccati_isBigO_iff {V₀ V₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {E₀ : ℝ}
    {φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ} {E : ℕ → ℂ} {N : ℕ} (hN : 1 ≤ N)
    {x : EuclideanSpace ℝ (Fin d)} (hφ0 : ∀ y, φ 0 y = (φ₀ y : ℂ)) (hE0 : E 0 = (E₀ : ℂ))
    (hφ₀x : ∀ᶠ y in nhds x, DifferentiableAt ℝ φ₀ y)
    (hφ₀2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (fun y ↦ (φ₀ y : ℂ))) x)
    (hRiccati : laplacian (fun y ↦ (φ₀ y : ℂ)) x -
        gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ (φ₀ y : ℂ)) x =
      2 * ((E₀ : ℂ) - (V₀ x : ℂ)))
    (hφx : ∀ n ∈ Finset.Icc 1 N, ∀ᶠ y in nhds x, DifferentiableAt ℝ (φ n) y)
    (hφ2 : ∀ n ∈ Finset.Icc 1 N, ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (φ n)) x) :
    ((fun lam : ℝ ↦ (1 / 2 : ℂ) * (laplacian (tiPartialPhase φ N lam) x -
          gradDot (tiPartialPhase φ N lam) (tiPartialPhase φ N lam) x) +
        (V₀ x : ℂ) + (lam : ℂ) * (V₁ x : ℂ) - tiPartialEnergy E N lam)
        =O[nhds (0 : ℝ)] fun lam : ℝ ↦ lam ^ (N + 1)) ↔
      ∀ n ∈ Finset.Icc 1 N, gaugeOp φ₀ (φ n) x = tiPseudopotential V₁ φ n x - E n := by
  let P : ℝ → ℂ := fun lam ↦ ∑ n ∈ Finset.Icc 1 N, (lam : ℂ) ^ n *
    (tiPseudopotential V₁ φ n x - E n - gaugeOp φ₀ (φ n) x)
  let T : ℝ → ℂ := fun lam ↦ (1 / 2 : ℂ) * ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
    if N < j + k then (lam : ℂ) ^ (j + k) * gradDot (φ j) (φ k) x else 0
  have hres : (fun lam : ℝ ↦ (1 / 2 : ℂ) * (laplacian (tiPartialPhase φ N lam) x -
        gradDot (tiPartialPhase φ N lam) (tiPartialPhase φ N lam) x) +
      (V₀ x : ℂ) + (lam : ℂ) * (V₁ x : ℂ) - tiPartialEnergy E N lam) = fun lam ↦ P lam - T lam :=
    funext fun lam ↦ ti_truncated_riccati_residual hN lam hφ0 hE0 hφ₀x hφ₀2 hRiccati hφx hφ2
  have hT_O : T =O[nhds (0 : ℝ)] fun lam : ℝ ↦ lam ^ (N + 1) := by
    have hterm : ∀ j ∈ Finset.Icc 1 N, ∀ k ∈ Finset.Icc 1 N,
        (fun lam : ℝ ↦ if N < j + k then (lam : ℂ) ^ (j + k) * gradDot (φ j) (φ k) x else 0)
          =O[nhds (0 : ℝ)] fun lam : ℝ ↦ lam ^ (N + 1) := by
      intro j _ k _; by_cases hjk : N < j + k <;> simp only [hjk, ↓reduceIte]
      · refine Asymptotics.isBigO_iff.mpr ⟨‖gradDot (φ j) (φ k) x‖, ?_⟩
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with lam hlam
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hlam
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
          mul_comm]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (abs_nonneg lam) hlam.le (by omega)) (norm_nonneg _)
      · exact Asymptotics.isBigO_zero _ _
    exact ((Asymptotics.IsBigO.sum fun j hj ↦ Asymptotics.IsBigO.sum fun k hk ↦
      hterm j hj k hk).const_mul_left (1 / 2 : ℂ)).congr'
      (Eventually.of_forall fun lam ↦ by simp [T]) (Eventually.of_forall fun _ ↦ rfl)
  have hO_iff : (fun lam ↦ P lam - T lam) =O[nhds (0 : ℝ)] (fun lam ↦ lam ^ (N + 1)) ↔
      P =O[nhds (0 : ℝ)] fun lam ↦ lam ^ (N + 1) :=
    ⟨fun hPT ↦ by simpa only [sub_add_cancel] using hPT.add hT_O, fun hP ↦ hP.sub hT_O⟩
  rw [hres, hO_iff, sum_Icc_mul_pow_isBigO_pow_succ_iff]
  exact ⟨fun h n hn ↦ by linear_combination -(h n hn), fun h n hn ↦ by rw [h n hn]; ring⟩

end TimeIndependentAnsatzAndHierarchy

section DivergenceFormAndEnergyIntegral

variable {d : ℕ}

private lemma exp_neg_two_mul_eq_sq (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    (fun y ↦ ((Real.exp (-2 * φ₀ y) : ℝ) : ℂ)) =
      fun y ↦ ((Real.exp (-φ₀ y) ^ 2 : ℝ) : ℂ) := by
  funext y; congr 1; rw [sq, ← Real.exp_add]; congr 1; ring

/-- Divergence representation of `gaugeOp`:
`∑ i, ∂_i (exp(-2 φ₀) ∂_i u) = -2 * gaugeOp φ₀ u * exp(-2 φ₀)`. -/
theorem ti_lpt_divergence_of_gaugeOp (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d))
    (hφ₀x : DifferentiableAt ℝ φ₀ x)
    (hu2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i u) x) :
    ∑ i : Fin d, partialDir i
        (fun y ↦ ((Real.exp (-2 * φ₀ y) : ℝ) : ℂ) * partialDir i u y) x =
      -2 * gaugeOp φ₀ u x * ((Real.exp (-2 * φ₀ x) : ℝ) : ℂ) := by
  have hsq : (fun y ↦ ((Real.exp (-2 * φ₀ y) : ℝ) : ℂ)) =
      fun y ↦ Complex.exp (-2 * (φ₀ y : ℂ)) := funext fun y ↦ by
    rw [Complex.ofReal_exp]; push_cast; rfl
  have hsq_diff : DifferentiableAt ℝ (fun y ↦ ((Real.exp (-2 * φ₀ y) : ℝ) : ℂ)) x := by
    rw [hsq]
    exact (hasFDerivAt_cexp_fn
      ((differentiableAt_ofReal_fn hφ₀x).const_mul (-2 : ℂ)).hasFDerivAt).differentiableAt
  have hsq_dir : ∀ i : Fin d, partialDir i (fun y ↦ ((Real.exp (-2 * φ₀ y) : ℝ) : ℂ)) x =
      ((Real.exp (-2 * φ₀ x) : ℝ) : ℂ) * (-2 * partialDir i (fun y ↦ (φ₀ y : ℂ)) x) := fun i ↦ by
    rw [hsq, congrFun hsq x]
    have h1 := cexp_partialDir_fn i ((differentiableAt_ofReal_fn hφ₀x).const_mul (-2 : ℂ))
    rwa [partialDir_const_smul i (-2 : ℂ) (differentiableAt_ofReal_fn hφ₀x)] at h1
  rw [gaugeOp_def, laplacian_def, gradDot_def]
  have hsub : ∀ i : Fin d, partialDir i (fun y ↦ ((Real.exp (-2 * φ₀ y) : ℝ) : ℂ) *
      partialDir i u y) x = ((Real.exp (-2 * φ₀ x) : ℝ) : ℂ) * partialDir i (partialDir i u) x +
      (-2 : ℂ) * ((Real.exp (-2 * φ₀ x) : ℝ) : ℂ) *
        (partialDir i (fun y ↦ (φ₀ y : ℂ)) x * partialDir i u x) := fun i ↦ by
    rw [partialDir_mul i hsq_diff (hu2 i), hsq_dir i]; ring
  simp_rw [hsub, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Equivalence between the `n`-th order TI-LPT equation `gaugeOp φ₀ (φ n) = Q_n - E_n` and its
divergence form (`eq:LPT_divergence`, `TDLPT-revised_v2.tex` line 174). -/
theorem ti_lpt_eq_iff_divergence {V₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ} {E : ℕ → ℂ} (n : ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hφ₀x : DifferentiableAt ℝ φ₀ x)
    (hφn2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (φ n)) x) :
    gaugeOp φ₀ (φ n) x = tiPseudopotential V₁ φ n x - E n ↔
      ∑ i : Fin d, partialDir i
          (fun y ↦ ((Real.exp (-2 * φ₀ y) : ℝ) : ℂ) * partialDir i (φ n) y) x =
        2 * ((E n - tiPseudopotential V₁ φ n x) * ((Real.exp (-2 * φ₀ x) : ℝ) : ℂ)) := by
  rw [ti_lpt_divergence_of_gaugeOp φ₀ (φ n) x hφ₀x hφn2]
  have hne : ((Real.exp (-2 * φ₀ x) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  refine ⟨fun hpde ↦ by rw [hpde]; ring, fun hdiv ↦ sub_eq_zero.mp <|
    ((mul_eq_zero.mp (by linear_combination -(1 / 2 : ℂ) * hdiv)).resolve_right hne)⟩

/-- Divergence form of the `n`-th order TI-LPT PDE (`eq:LPT_divergence`, `TDLPT-revised_v2.tex`
line 174). -/
theorem ti_lpt_divergence {V₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ} {E : ℕ → ℂ} (n : ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hφ₀x : DifferentiableAt ℝ φ₀ x)
    (hφn2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (φ n)) x)
    (hpde : gaugeOp φ₀ (φ n) x = tiPseudopotential V₁ φ n x - E n) :
    ∑ i : Fin d, partialDir i
        (fun y ↦ ((Real.exp (-2 * φ₀ y) : ℝ) : ℂ) * partialDir i (φ n) y) x =
      2 * ((E n - tiPseudopotential V₁ φ n x) * ((Real.exp (-2 * φ₀ x) : ℝ) : ℂ)) :=
  (ti_lpt_eq_iff_divergence n hφ₀x hφn2).mp hpde

/-- Energy integral formula `E_n = ⟨Q_n⟩_{ψ₀}` (`eq:LPT_energy_integral`, `TDLPT-revised_v2.tex`
line 192) for `ψ₀ = exp(-φ₀)`. -/
theorem ti_lpt_energy_integral {V₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : MeasurableSet Ω) {φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ} {E : ℕ → ℂ} (n : ℕ)
    (hnorm : weightedExpectation (fun x ↦ Real.exp (-φ₀ x)) Ω (fun _ ↦ 1) = 1)
    (hφ₀x : ∀ x ∈ Ω, DifferentiableAt ℝ φ₀ x)
    (hφn2 : ∀ x ∈ Ω, ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (φ n)) x)
    (hpde : ∀ x ∈ Ω, gaugeOp φ₀ (φ n) x = tiPseudopotential V₁ φ n x - E n)
    (h_div_zero : ∫ x in Ω, ∑ i : Fin d, partialDir i
      (fun y ↦ ((Real.exp (-2 * φ₀ y) : ℝ) : ℂ) * partialDir i (φ n) y) x = 0)
    (hQ_int : IntegrableOn
      (fun x ↦ tiPseudopotential V₁ φ n x * ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ)) Ω) :
    E n = weightedExpectation (fun x ↦ Real.exp (-φ₀ x)) Ω (tiPseudopotential V₁ φ n) := by
  have hnorm' : ∫ x in Ω, ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) = 1 := by
    simpa [weightedExpectation_def] using hnorm
  have hw_int : IntegrableOn (fun x ↦ ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ)) Ω := by
    by_contra hnot; rw [integral_undef hnot] at hnorm'; norm_num at hnorm'
  have hpt : EqOn (fun x ↦ ∑ i : Fin d, partialDir i
        (fun y ↦ ((Real.exp (-2 * φ₀ y) : ℝ) : ℂ) * partialDir i (φ n) y) x)
      (fun x ↦ 2 * (E n * ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) -
        tiPseudopotential V₁ φ n x * ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ))) Ω := fun x hx ↦ by
    dsimp only; rw [ti_lpt_divergence n (hφ₀x x hx) (hφn2 x hx) (hpde x hx),
      congrFun (exp_neg_two_mul_eq_sq φ₀) x]; ring
  have hint_eq : (0 : ℂ) = 2 * (E n - weightedExpectation (fun x ↦ Real.exp (-φ₀ x)) Ω
      (tiPseudopotential V₁ φ n)) := by
    rw [← h_div_zero, setIntegral_congr_fun hΩ hpt, integral_const_mul,
      integral_sub (hw_int.const_mul (E n)) hQ_int, integral_const_mul, hnorm', mul_one,
      weightedExpectation_def]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hint_eq.symm).resolve_left (by norm_num))

private noncomputable def coord1DEquivFun : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

private lemma partialDir_zero_pullback (u : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 1)) :
    partialDir 0 (fun y : EuclideanSpace ℝ (Fin 1) ↦ u (y 0)) x = deriv u (x 0) := by
  have hsb : coord1DEquivFun (stdBasis 0) = 1 := by simp [coord1DEquivFun, stdBasis_def]
  rw [partialDir_def,
    show (fun y : EuclideanSpace ℝ (Fin 1) ↦ u (y 0)) = u ∘ coord1DEquivFun from rfl,
    coord1DEquivFun.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, hsb, fderiv_apply_one_eq_deriv]
  rfl

private lemma oneD_measurableEquiv_toReal :
    ∃ e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ,
      (∀ x, e x = x 0) ∧ MeasurePreserving e volume volume :=
  ⟨(MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ),
    fun _ ↦ rfl,
    (volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))⟩

private lemma oneD_integral_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    (∫ x : EuclideanSpace ℝ (Fin 1), g (x 0)) = ∫ t : ℝ, g t := by
  obtain ⟨e, he_apply, he_mp⟩ := oneD_measurableEquiv_toReal
  rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)) = fun x ↦ g (e x) from
    funext fun x ↦ congrArg g (he_apply x).symm]
  exact he_mp.integral_comp' (f := e) g

private lemma oneD_integrable_pullback {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg : Integrable g) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)) := by
  obtain ⟨e, he_apply, he_mp⟩ := oneD_measurableEquiv_toReal
  rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)) = g ∘ e from
    funext fun x ↦ congrArg g (he_apply x).symm,
    he_mp.integrable_comp_emb e.measurableEmbedding]
  exact hg

private lemma oneD_div_integrand_eq (φ₀ : ℝ → ℝ) (u : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 1)) :
    (∑ i : Fin 1, partialDir i (fun y ↦ ((Real.exp (-2 * φ₀ (y 0)) : ℝ) : ℂ) *
      partialDir i (fun z ↦ u (z 0)) y) x) =
      deriv (fun z ↦ ((Real.exp (-2 * φ₀ z) : ℝ) : ℂ) * deriv u z) (x 0) := by
  rw [Fin.sum_univ_one, show (fun y : EuclideanSpace ℝ (Fin 1) ↦
      ((Real.exp (-2 * φ₀ (y 0)) : ℝ) : ℂ) * partialDir 0 (fun z ↦ u (z 0)) y) =
      fun y ↦ ((Real.exp (-2 * φ₀ (y 0)) : ℝ) : ℂ) * deriv u (y 0) from
    funext fun y ↦ by rw [partialDir_zero_pullback u y],
    partialDir_zero_pullback (fun z ↦ ((Real.exp (-2 * φ₀ z) : ℝ) : ℂ) * deriv u z) x]

/-- 1D boundary-vanishing divergence sufficiency on a bounded interval `(a, b)` via FTC. -/
theorem oneD_interval_divergence_eq_zero {a b : ℝ} (hab : a ≤ b) (φ₀ : ℝ → ℝ) (u : ℝ → ℂ)
    (hF_diff : ∀ y ∈ Set.Icc a b,
      DifferentiableAt ℝ (fun z ↦ ((Real.exp (-2 * φ₀ z) : ℝ) : ℂ) * deriv u z) y)
    (hF_int : IntervalIntegrable
      (deriv (fun z ↦ ((Real.exp (-2 * φ₀ z) : ℝ) : ℂ) * deriv u z)) volume a b)
    (hbdy : ((Real.exp (-2 * φ₀ b) : ℝ) : ℂ) * deriv u b =
      ((Real.exp (-2 * φ₀ a) : ℝ) : ℂ) * deriv u a) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo a b},
      ∑ i : Fin 1, partialDir i
        (fun y ↦ ((Real.exp (-2 * φ₀ (y 0)) : ℝ) : ℂ) *
          partialDir i (fun z ↦ u (z 0)) y) x = 0 := by
  let F : ℝ → ℂ := fun z ↦ ((Real.exp (-2 * φ₀ z) : ℝ) : ℂ) * deriv u z
  simp_rw [oneD_div_integrand_eq]
  obtain ⟨e, he_apply, he_mp⟩ := oneD_measurableEquiv_toReal
  have hpre : {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo a b} = e ⁻¹' Set.Ioo a b := by
    ext x; simp [he_apply x]
  rw [hpre, show (fun x ↦ deriv F (x 0)) = fun x ↦ deriv F (e x) from
      funext fun x ↦ by rw [he_apply x],
    he_mp.setIntegral_preimage_emb e.measurableEmbedding (deriv F) (Set.Ioo a b),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_deriv_eq_sub (fun y hy ↦ hF_diff y (Set.uIcc_of_le hab ▸ hy)) hF_int]
  exact sub_eq_zero.mpr hbdy

/-- 1D boundary-vanishing divergence sufficiency on `ℝ` via improper FTC
(`MeasureTheory.integral_of_hasDerivAt_of_tendsto`) when the weighted flux decays at `±∞`. -/
theorem oneD_univ_divergence_eq_zero (φ₀ : ℝ → ℝ) (u : ℝ → ℂ)
    (hF_diff : ∀ y : ℝ,
      DifferentiableAt ℝ (fun z ↦ ((Real.exp (-2 * φ₀ z) : ℝ) : ℂ) * deriv u z) y)
    (hF_int : Integrable
      (deriv (fun z ↦ ((Real.exp (-2 * φ₀ z) : ℝ) : ℂ) * deriv u z)))
    (hbot : Tendsto (fun z ↦ ((Real.exp (-2 * φ₀ z) : ℝ) : ℂ) * deriv u z) atBot (𝓝 0))
    (htop : Tendsto (fun z ↦ ((Real.exp (-2 * φ₀ z) : ℝ) : ℂ) * deriv u z) atTop (𝓝 0)) :
    ∫ x : EuclideanSpace ℝ (Fin 1),
      ∑ i : Fin 1, partialDir i
        (fun y ↦ ((Real.exp (-2 * φ₀ (y 0)) : ℝ) : ℂ) *
          partialDir i (fun z ↦ u (z 0)) y) x = 0 := by
  let F : ℝ → ℂ := fun z ↦ ((Real.exp (-2 * φ₀ z) : ℝ) : ℂ) * deriv u z
  simp_rw [oneD_div_integrand_eq]; rw [oneD_integral_pullback (deriv F)]
  simpa using integral_of_hasDerivAt_of_tendsto (f := F) (f' := deriv F)
    (fun y ↦ (hF_diff y).hasDerivAt) hF_int hbot htop

end DivergenceFormAndEnergyIntegral

section ConjugatedGeneratorAndTruncationNorm

variable {d : ℕ}

/-- Explicit differential conjugation formula `L(e^{φ₀} v) = -(1/2) e^{φ₀}(Δ + Δφ₀ - (∇φ₀)²) v`
(`TDLPT-revised_v2.tex`, line 433). -/
theorem gaugeOp_exp_phi0_mul_explicit (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    {v : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ₀x : ∀ᶠ y in nhds x, DifferentiableAt ℝ φ₀ y)
    (hφ₀2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (fun y ↦ (φ₀ y : ℂ))) x)
    (hvx : ∀ᶠ y in nhds x, DifferentiableAt ℝ v y)
    (hv2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i v) x) :
    gaugeOp φ₀ (fun y ↦ (Real.exp (φ₀ y) : ℂ) * v y) x =
      -(1 / 2 : ℂ) * (Real.exp (φ₀ x) : ℂ) *
        (laplacian v x + (laplacian (fun y ↦ (φ₀ y : ℂ)) x -
          gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ (φ₀ y : ℂ)) x) * v x) := by
  let a : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ (Real.exp (φ₀ y) : ℂ)
  have ha_eq : a = fun y ↦ Complex.exp (φ₀ y : ℂ) := funext fun y ↦ Complex.ofReal_exp _
  have hφc : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ (φ₀ z : ℂ)) y := by
    filter_upwards [hφ₀x] with y hy; exact differentiableAt_ofReal_fn hy
  have hax : ∀ᶠ y in nhds x, DifferentiableAt ℝ a y := by
    filter_upwards [hφc] with y hy; rw [ha_eq]
    exact (hasFDerivAt_cexp_fn hy.hasFDerivAt).differentiableAt
  have ha2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i a) x := fun i ↦ by
    have heq : partialDir i a =ᶠ[nhds x] fun y ↦ a y * partialDir i (fun z ↦ (φ₀ z : ℂ)) y := by
      filter_upwards [hφc] with y hy; rw [ha_eq]; exact cexp_partialDir_fn i hy
    exact (hax.self_of_nhds.mul (hφ₀2 i)).congr_of_eventuallyEq heq
  have hlap_a : laplacian a x = a x * (laplacian (fun y ↦ (φ₀ y : ℂ)) x +
      gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ (φ₀ y : ℂ)) x) := by
    rw [ha_eq]; exact cexp_laplacian_fn hφc hφ₀2
  have hgd_av : gradDot a v x = a x * gradDot (fun y ↦ (φ₀ y : ℂ)) v x := by
    simp only [gradDot_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ha_eq, cexp_partialDir_fn i hφc.self_of_nhds]; ring
  have hgd_prod : gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ a y * v y) x =
      a x * gradDot (fun y ↦ (φ₀ y : ℂ)) v x +
        a x * gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ (φ₀ y : ℂ)) x * v x := by
    simp only [gradDot_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialDir_mul i hax.self_of_nhds hvx.self_of_nhds, ha_eq,
      cexp_partialDir_fn i hφc.self_of_nhds]; ring
  rw [gaugeOp_def, laplacian_mul_fn hax hvx ha2 hv2, hlap_a, hgd_av, hgd_prod]; dsimp only [a]; ring

/-- Conjugated generator intertwining `L (e^{φ₀} v) = e^{φ₀} (H₀ - E₀) v` (`eq:formula_LR`,
`TDLPT-revised_v2.tex` line 454). -/
theorem gaugeOp_exp_phi0_mul {V₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {E₀ : ℝ} {v : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hφ₀x : ∀ᶠ y in nhds x, DifferentiableAt ℝ φ₀ y)
    (hφ₀2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (fun y ↦ (φ₀ y : ℂ))) x)
    (hvx : ∀ᶠ y in nhds x, DifferentiableAt ℝ v y)
    (hv2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i v) x)
    (hRiccati : laplacian (fun y ↦ (φ₀ y : ℂ)) x -
        gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ (φ₀ y : ℂ)) x =
      2 * ((E₀ : ℂ) - (V₀ x : ℂ))) :
    gaugeOp φ₀ (fun y ↦ (Real.exp (φ₀ y) : ℂ) * v y) x =
      (Real.exp (φ₀ x) : ℂ) * (schrodingerOp V₀ v x - (E₀ : ℂ) * v x) := by
  rw [gaugeOp_exp_phi0_mul_explicit φ₀ hφ₀x hφ₀2 hvx hv2, hRiccati, schrodingerOp_def]; ring

/-- Conjugated generator identity `e^{-φ₀} L (e^{φ₀} v) = (H₀ - E₀) v` (`TDLPT-revised_v2.tex`,
line 447). -/
theorem exp_neg_phi0_mul_gaugeOp_exp_phi0 {V₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {E₀ : ℝ} {v : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hφ₀x : ∀ᶠ y in nhds x, DifferentiableAt ℝ φ₀ y)
    (hφ₀2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i (fun y ↦ (φ₀ y : ℂ))) x)
    (hvx : ∀ᶠ y in nhds x, DifferentiableAt ℝ v y)
    (hv2 : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i v) x)
    (hRiccati : laplacian (fun y ↦ (φ₀ y : ℂ)) x -
        gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ (φ₀ y : ℂ)) x =
      2 * ((E₀ : ℂ) - (V₀ x : ℂ))) :
    ((Real.exp (-φ₀ x) : ℝ) : ℂ) *
        gaugeOp φ₀ (fun y ↦ (Real.exp (φ₀ y) : ℂ) * v y) x =
      schrodingerOp V₀ v x - (E₀ : ℂ) * v x := by
  rw [gaugeOp_exp_phi0_mul hφ₀x hφ₀2 hvx hv2 hRiccati, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]

/-- `N`-th order truncated exponential wave function `ψ^(N)(x; λ) = exp(∑_{n=0}^N λ^n Φ_n(x))`
(`TDLPT-revised_v2.tex` line 348). -/
noncomputable def truncExpWavefun (Φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ) (N : ℕ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (tiPartialPhase Φ N lam x)

theorem truncExpWavefun_def (Φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ) (N : ℕ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    truncExpWavefun Φ N lam x = Complex.exp (tiPartialPhase Φ N lam x) :=
  (rfl)

private lemma abs_exp_sub_exp_le_max (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ |a - b| * max (Real.exp a) (Real.exp b) := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.exp a), abs_sub_comm a b, max_comm]
    exact this b a (le_of_lt (not_le.mp hab))
  have h1 : a - b + 1 ≤ Real.exp (a - b) := Real.add_one_le_exp (a - b)
  have h2 : Real.exp b - Real.exp a = (1 - Real.exp (a - b)) * Real.exp b := by
    rw [sub_mul, one_mul, mul_comm, ← Real.exp_add, add_sub_cancel]
  rw [abs_sub_comm (Real.exp a), abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
    abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab), h2,
      max_eq_right (Real.exp_le_exp.mpr hab)]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos b).le

private lemma norm_sq_cexp_eq (z : ℂ) : ‖Complex.exp z‖ ^ 2 = Real.exp (2 * z.re) := by
  rw [Complex.norm_exp, ← Real.exp_nat_mul]; push_cast; rfl

private lemma ofReal_pow_mul_re (lam : ℝ) (k : ℕ) (w : ℂ) :
    ((lam : ℂ) ^ k * w).re = lam ^ k * w.re := by
  rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring

private lemma norm_sq_trunc_sub_exact_le (Φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ) (N : ℕ)
    (R : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |‖truncExpWavefun Φ N lam x‖ ^ 2 -
        ‖Complex.exp (tiPartialPhase Φ N lam x + (lam : ℂ) ^ (N + 1) * R x lam)‖ ^ 2| ≤
      |lam| ^ (N + 1) * (2 * |(R x lam).re| *
        max (‖truncExpWavefun Φ N lam x‖ ^ 2)
          (‖Complex.exp (tiPartialPhase Φ N lam x + (lam : ℂ) ^ (N + 1) * R x lam)‖ ^ 2)) := by
  rw [truncExpWavefun_def, norm_sq_cexp_eq, norm_sq_cexp_eq]
  have habs := abs_exp_sub_exp_le_max (2 * (tiPartialPhase Φ N lam x).re)
    (2 * (tiPartialPhase Φ N lam x + (lam : ℂ) ^ (N + 1) * R x lam).re)
  rw [show 2 * (tiPartialPhase Φ N lam x).re -
        2 * (tiPartialPhase Φ N lam x + (lam : ℂ) ^ (N + 1) * R x lam).re =
        -2 * lam ^ (N + 1) * (R x lam).re from by rw [Complex.add_re, ofReal_pow_mul_re]; ring,
    show |-2 * lam ^ (N + 1) * (R x lam).re| = |lam| ^ (N + 1) * (2 * |(R x lam).re|) from by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]; ring]
    at habs
  simpa only [norm_sq_cexp_eq, mul_assoc] using habs

private lemma integrable_of_integral_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : ∫ x, f x ∂μ = 1) : Integrable f μ := by
  by_contra hnot; rw [integral_undef hnot] at hf; norm_num at hf

private lemma tendsto_exp_sub_one_div :
    Tendsto (fun y : ℝ ↦ if y = 0 then (1 : ℝ) else (Real.exp y - 1) / y) (𝓝 (0 : ℝ)) (𝓝 1) := by
  have hderiv : Tendsto (fun y : ℝ ↦ (Real.exp y - 1) / y) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have h0 := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_exp 0)
    rw [Real.exp_zero] at h0
    exact h0.congr' (Eventually.of_forall fun y ↦ by rw [zero_add, smul_eq_mul, inv_mul_eq_div])
  rw [Metric.tendsto_nhds] at hderiv ⊢; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hderiv ε hε)
  refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun y hy ↦ ?_⟩
  by_cases hy0 : y = 0
  · subst hy0; simpa using hε
  · simpa [hy0] using hball ⟨hy, hy0⟩

/-- Normalization breaking at order `O(λ^{N+1})` (`TDLPT-revised_v2.tex` line 348). -/
theorem truncExpWavefun_norm_sq_sub_one_isBigO (Φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ) (N : ℕ)
    (R : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : Integrable g)
    (h_norm : ∀ᶠ lam in nhds (0 : ℝ),
      ∫ x, ‖Complex.exp (tiPartialPhase Φ N lam x + (lam : ℂ) ^ (N + 1) * R x lam)‖ ^ 2 = 1)
    (h_trunc_int : ∀ᶠ lam in nhds (0 : ℝ),
      Integrable (fun x ↦ ‖truncExpWavefun Φ N lam x‖ ^ 2))
    (h_dom : ∀ᶠ lam in nhds (0 : ℝ), ∀ x,
      2 * |(R x lam).re| *
        max (‖truncExpWavefun Φ N lam x‖ ^ 2)
          (‖Complex.exp (tiPartialPhase Φ N lam x + (lam : ℂ) ^ (N + 1) * R x lam)‖ ^ 2) ≤
        g x) :
    (fun lam : ℝ ↦ (∫ x, ‖truncExpWavefun Φ N lam x‖ ^ 2) - 1)
      =O[nhds (0 : ℝ)] fun lam : ℝ ↦ |lam| ^ (N + 1) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨∫ x, g x, ?_⟩
  filter_upwards [h_norm, h_trunc_int, h_dom] with lam hnorm htrunc hdom
  have hexact_int := integrable_of_integral_eq_one hnorm
  rw [Real.norm_eq_abs, ← hnorm, ← integral_sub htrunc hexact_int,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg lam) _)]
  calc |∫ x, (‖truncExpWavefun Φ N lam x‖ ^ 2 -
        ‖Complex.exp (tiPartialPhase Φ N lam x + (lam : ℂ) ^ (N + 1) * R x lam)‖ ^ 2)|
      ≤ ∫ x, |‖truncExpWavefun Φ N lam x‖ ^ 2 -
          ‖Complex.exp (tiPartialPhase Φ N lam x + (lam : ℂ) ^ (N + 1) * R x lam)‖ ^ 2| := by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm _).trans_eq (by simp only [Real.norm_eq_abs])
    _ ≤ ∫ x, |lam| ^ (N + 1) * g x :=
        integral_mono (htrunc.sub hexact_int).abs (hg.const_mul _) fun x ↦
          (norm_sq_trunc_sub_exact_le Φ N R lam x).trans
            (mul_le_mul_of_nonneg_left (hdom x) (pow_nonneg (abs_nonneg lam) _))
    _ = (∫ x, g x) * |lam| ^ (N + 1) := by rw [integral_const_mul, mul_comm]

/-- Exact leading `(N + 1)`-order normalization defect coefficient:
`(∫ ‖ψ^(N)‖² - 1) / λ^{N+1} → -2 ∫ Re(Φ_{N+1}) ‖exp(Φ_0)‖²` as `λ → 0, λ ≠ 0`. -/
theorem truncExpWavefun_norm_sq_sub_one_tendsto (Φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ) (N : ℕ)
    (R : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : Integrable g)
    (h_norm : ∀ᶠ lam in nhds (0 : ℝ),
      ∫ x, ‖Complex.exp (tiPartialPhase Φ N lam x + (lam : ℂ) ^ (N + 1) * R x lam)‖ ^ 2 = 1)
    (h_trunc_int : ∀ᶠ lam in nhds (0 : ℝ),
      Integrable (fun x ↦ ‖truncExpWavefun Φ N lam x‖ ^ 2))
    (h_dom : ∀ᶠ lam in nhds (0 : ℝ), ∀ x,
      2 * |(R x lam).re| *
        max (‖truncExpWavefun Φ N lam x‖ ^ 2)
          (‖Complex.exp (tiPartialPhase Φ N lam x + (lam : ℂ) ^ (N + 1) * R x lam)‖ ^ 2) ≤
        g x)
    (hR : ∀ x, Tendsto (fun lam : ℝ ↦ R x lam) (𝓝 (0 : ℝ)) (𝓝 (Φ (N + 1) x))) :
    Tendsto (fun lam : ℝ ↦ ((∫ x, ‖truncExpWavefun Φ N lam x‖ ^ 2) - 1) / lam ^ (N + 1))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (-2 * ∫ x, (Φ (N + 1) x).re * ‖Complex.exp (Φ 0 x)‖ ^ 2)) := by
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun lam x ↦
    (‖truncExpWavefun Φ N lam x‖ ^ 2 -
      ‖Complex.exp (tiPartialPhase Φ N lam x + (lam : ℂ) ^ (N + 1) * R x lam)‖ ^ 2) / lam ^ (N + 1)
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ -2 * ((Φ (N + 1) x).re * ‖Complex.exp (Φ 0 x)‖ ^ 2)
  have hF_meas : ∀ᶠ lam in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable (F lam) volume := by
    filter_upwards [nhdsWithin_le_nhds h_norm, nhdsWithin_le_nhds h_trunc_int] with lam hn ht
    exact ((ht.sub (integrable_of_integral_eq_one hn)).div_const _).aestronglyMeasurable
  have hF_bound : ∀ᶠ lam in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂volume, ‖F lam x‖ ≤ g x := by
    filter_upwards [nhdsWithin_le_nhds h_dom, self_mem_nhdsWithin] with lam hdom hne
    refine Eventually.of_forall fun x ↦ ?_
    have hpow : 0 < |lam| ^ (N + 1) := pow_pos (abs_pos.mpr hne) _
    change |(‖truncExpWavefun Φ N lam x‖ ^ 2 -
        ‖Complex.exp (tiPartialPhase Φ N lam x + (lam : ℂ) ^ (N + 1) * R x lam)‖ ^ 2) /
        lam ^ (N + 1)| ≤ g x
    rw [abs_div, abs_pow, div_le_iff₀ hpow]
    exact (norm_sq_trunc_sub_exact_le Φ N R lam x).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hdom x) hpow.le)
  have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun lam ↦ F lam x) (𝓝[≠] (0 : ℝ)) (𝓝 (f x)) := by
    refine Eventually.of_forall fun x ↦ ?_
    let q : ℝ → ℝ := fun y ↦ if y = 0 then 1 else (Real.exp y - 1) / y
    have hphase_lim : Tendsto (fun lam : ℝ ↦ ‖truncExpWavefun Φ N lam x‖ ^ 2)
        (𝓝 (0 : ℝ)) (𝓝 (‖Complex.exp (Φ 0 x)‖ ^ 2)) := by
      have hcont : Continuous (fun lam : ℝ ↦
          ‖Complex.exp (∑ n ∈ Finset.range (N + 1), (lam : ℂ) ^ n * Φ n x)‖ ^ 2) := by fun_prop
      have h0 : ∑ n ∈ Finset.range (N + 1), ((0 : ℝ) : ℂ) ^ n * Φ n x = Φ 0 x := by
        rw [sum_range_succ_split, pow_zero, one_mul, add_eq_left]
        exact Finset.sum_eq_zero fun n hn ↦ by
          rw [Complex.ofReal_zero, zero_pow (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1), zero_mul]
      simpa only [truncExpWavefun_def, tiPartialPhase_def, h0] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto
    have hre_lim : Tendsto (fun lam : ℝ ↦ (R x lam).re) (𝓝 (0 : ℝ)) (𝓝 ((Φ (N + 1) x).re)) :=
      Complex.continuous_re.continuousAt.tendsto.comp (hR x)
    have harg_lim : Tendsto (fun lam : ℝ ↦ 2 * lam ^ (N + 1) * (R x lam).re) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hpow0 : Tendsto (fun lam : ℝ ↦ lam ^ (N + 1)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa [zero_pow (Nat.succ_ne_zero N)] using
          ((continuous_pow (N + 1)).continuousAt (x := (0 : ℝ))).tendsto
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hpow0).mul hre_lim
    have hq_lim := tendsto_exp_sub_one_div.comp harg_lim
    have hprod : Tendsto (fun lam : ℝ ↦ -‖truncExpWavefun Φ N lam x‖ ^ 2 *
        (2 * (R x lam).re * q (2 * lam ^ (N + 1) * (R x lam).re))) (𝓝[≠] (0 : ℝ)) (𝓝 (f x)) := by
      have hmul := ((hphase_lim.neg).mul
        (((tendsto_const_nhds (x := (2 : ℝ))).mul hre_lim).mul hq_lim)).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      rwa [show -‖Complex.exp (Φ 0 x)‖ ^ 2 * (2 * (Φ (N + 1) x).re * 1) = f x by
        dsimp [f]; ring] at hmul
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hne
    have hpow_ne : lam ^ (N + 1) ≠ 0 := pow_ne_zero _ hne
    dsimp [F]; rw [truncExpWavefun_def, norm_sq_cexp_eq, norm_sq_cexp_eq]
    rw [show 2 * (tiPartialPhase Φ N lam x + (lam : ℂ) ^ (N + 1) * R x lam).re =
        2 * (tiPartialPhase Φ N lam x).re + 2 * lam ^ (N + 1) * (R x lam).re from by
      rw [Complex.add_re, ofReal_pow_mul_re]; ring, Real.exp_add]
    by_cases hr0 : (R x lam).re = 0
    · simp [hr0]
    · simp only [q, mul_eq_zero, OfNat.ofNat_ne_zero, hpow_ne, hr0, or_self, ↓reduceIte]
      field_simp [hpow_ne, hr0]; ring
  have h_dc := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[≠] (0 : ℝ)) g
    hF_meas hF_bound hg hF_lim
  rw [show ∫ x, f x = -2 * ∫ x, (Φ (N + 1) x).re * ‖Complex.exp (Φ 0 x)‖ ^ 2 from by
    simp only [f, integral_const_mul]] at h_dc
  refine h_dc.congr' ?_
  filter_upwards [nhdsWithin_le_nhds h_norm, nhdsWithin_le_nhds h_trunc_int] with lam hn ht
  dsimp [F]; rw [integral_div, integral_sub ht (integrable_of_integral_eq_one hn), hn]

/-- When `2 Re ∫ Φ_{N+1} ‖exp(Φ_0)‖² ≠ 0`, the truncated ansatz genuinely breaks exact
normalization for all sufficiently small nonzero `λ`, and the deviation is not `o(λ^{N+1})`. -/
theorem truncExpWavefun_norm_breaks_of_ne_zero (Φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ) (N : ℕ)
    (R : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : Integrable g)
    (h_norm : ∀ᶠ lam in nhds (0 : ℝ),
      ∫ x, ‖Complex.exp (tiPartialPhase Φ N lam x + (lam : ℂ) ^ (N + 1) * R x lam)‖ ^ 2 = 1)
    (h_trunc_int : ∀ᶠ lam in nhds (0 : ℝ),
      Integrable (fun x ↦ ‖truncExpWavefun Φ N lam x‖ ^ 2))
    (h_dom : ∀ᶠ lam in nhds (0 : ℝ), ∀ x,
      2 * |(R x lam).re| *
        max (‖truncExpWavefun Φ N lam x‖ ^ 2)
          (‖Complex.exp (tiPartialPhase Φ N lam x + (lam : ℂ) ^ (N + 1) * R x lam)‖ ^ 2) ≤
        g x)
    (hR : ∀ x, Tendsto (fun lam : ℝ ↦ R x lam) (𝓝 (0 : ℝ)) (𝓝 (Φ (N + 1) x)))
    (hne : 2 * ∫ x, (Φ (N + 1) x).re * ‖Complex.exp (Φ 0 x)‖ ^ 2 ≠ 0) :
    (∀ᶠ lam in 𝓝[≠] (0 : ℝ), ∫ x, ‖truncExpWavefun Φ N lam x‖ ^ 2 ≠ 1) ∧
      ¬ ((fun lam : ℝ ↦ (∫ x, ‖truncExpWavefun Φ N lam x‖ ^ 2) - 1)
        =o[nhds (0 : ℝ)] fun lam : ℝ ↦ |lam| ^ (N + 1)) := by
  have ht := truncExpWavefun_norm_sq_sub_one_tendsto Φ N R g hg h_norm h_trunc_int h_dom hR
  have hlim_ne : -2 * ∫ x, (Φ (N + 1) x).re * ‖Complex.exp (Φ 0 x)‖ ^ 2 ≠ 0 :=
    fun h0 ↦ hne (by linear_combination -h0)
  refine ⟨?_, fun ho ↦ ?_⟩
  · filter_upwards [ht.eventually_ne hlim_ne] with lam hdiv h1
    rw [h1, sub_self, zero_div] at hdiv; exact hdiv rfl
  · have ho_w := ho.mono (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    rw [Asymptotics.isLittleO_iff] at ho_w
    have hdiv0 : Tendsto (fun lam : ℝ ↦
        ((∫ x, ‖truncExpWavefun Φ N lam x‖ ^ 2) - 1) / lam ^ (N + 1)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [ho_w (half_pos hε), self_mem_nhdsWithin] with lam hbound hne0
      have hpow : 0 < |lam| ^ (N + 1) := pow_pos (abs_pos.mpr hne0) _
      rw [Real.dist_eq, sub_zero, abs_div, abs_pow]
      exact lt_of_le_of_lt ((div_le_iff₀ hpow).mpr (by simpa [abs_pow] using hbound))
        (half_lt_self hε)
    exact hlim_ne (tendsto_nhds_unique ht hdiv0)

end ConjugatedGeneratorAndTruncationNorm

section HarmonicOscillatorTIWitness

/-- Ground-state spatial phase `φ₀(x) = x₀² / 2 + (1 / 4) log π` for the 1D harmonic oscillator. -/
noncomputable def ho1DPhi0 (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0 ^ 2 / 2 + Real.log Real.pi / 4

/-- Unperturbed 1D harmonic potential `V₀(x) = x₀² / 2`. -/
noncomputable def ho1DV0 (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0 ^ 2 / 2

/-- Linear static Stark perturbation `V₁(x) = x₀` on 1D space. -/
noncomputable def ho1DV1 (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0

/-- Exact TI-LPT phase corrections `φ_n` for the 1D harmonic oscillator with `V₁(x) = x₀`. -/
noncomputable def ho1DPhiSeq : ℕ → EuclideanSpace ℝ (Fin 1) → ℂ
  | 0, x => (ho1DPhi0 x : ℂ)
  | 1, x => (x 0 : ℂ)
  | 2, _ => (1 / 2 : ℂ)
  | _ + 3, _ => 0

/-- Exact TI-LPT energy corrections `E_0 = 1/2`, `E_1 = 0`, `E_2 = -1/2`, `E_{n≥3} = 0`. -/
noncomputable def ho1DEnergySeq : ℕ → ℂ
  | 0 => (1 / 2 : ℂ)
  | 1 => 0
  | 2 => -(1 / 2 : ℂ)
  | _ + 3 => 0

/-- Signed perturbative phase `Φ_n = -φ_n` for the exponential wave-function expansion. -/
noncomputable def ho1DPertPhaseSeq (n : ℕ) (x : EuclideanSpace ℝ (Fin 1)) : ℂ := -ho1DPhiSeq n x

private lemma ho1D_exp_neg_two_phi0_eq (t : ℝ) :
    Real.exp (-2 * (t ^ 2 / 2 + Real.log Real.pi / 4)) =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2) := by
  rw [show -2 * (t ^ 2 / 2 + Real.log Real.pi / 4) = -(Real.log Real.pi / 2) + -t ^ 2 by ring,
    Real.exp_add, Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos]
  congr 2; ring

private lemma ho1D_gaussian_integral_one :
    ∫ t : ℝ, Real.exp (-2 * (t ^ 2 / 2 + Real.log Real.pi / 4)) = 1 := by
  simp_rw [ho1D_exp_neg_two_phi0_eq]
  rw [integral_const_mul, show (fun t : ℝ ↦ Real.exp (-t ^ 2)) = fun t ↦ Real.exp (-1 * t ^ 2)
      from funext fun t ↦ by ring_nf, integral_gaussian, div_one,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr Real.pi_pos)]

private lemma ho1D_diff_phi0 (x : EuclideanSpace ℝ (Fin 1)) : DifferentiableAt ℝ ho1DPhi0 x := by
  rw [show ho1DPhi0 = fun y ↦ (coord1DEquivFun y) ^ 2 / 2 + Real.log Real.pi / 4 from rfl]
  fun_prop

private lemma ho1D_partialDir_phi0 (x : EuclideanSpace ℝ (Fin 1)) :
    partialDir 0 (fun y ↦ (ho1DPhi0 y : ℂ)) x = (x 0 : ℂ) := by
  rw [show (fun y : EuclideanSpace ℝ (Fin 1) ↦ (ho1DPhi0 y : ℂ)) =
      fun y ↦ ((fun t : ℝ ↦ (t ^ 2 / 2 + Real.log Real.pi / 4 : ℝ)) (y 0) : ℂ) from rfl,
    partialDir_zero_pullback (fun t : ℝ ↦ ((t ^ 2 / 2 + Real.log Real.pi / 4 : ℝ) : ℂ)) x]
  exact ((show HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 + Real.log Real.pi / 4) (x 0) (x 0) from by
    convert ((hasDerivAt_pow 2 (x 0)).div_const 2).add_const (Real.log Real.pi / 4) using 1
    ring).ofReal_comp).deriv

private lemma ho1D_riccati (x : EuclideanSpace ℝ (Fin 1)) :
    laplacian (fun y ↦ (ho1DPhi0 y : ℂ)) x -
        gradDot (fun y ↦ (ho1DPhi0 y : ℂ)) (fun y ↦ (ho1DPhi0 y : ℂ)) x =
      2 * (((1 / 2 : ℝ) : ℂ) - (ho1DV0 x : ℂ)) := by
  have hlap : laplacian (fun y ↦ (ho1DPhi0 y : ℂ)) x = 1 := by
    rw [laplacian_def, Fin.sum_univ_one,
      show partialDir 0 (fun y ↦ (ho1DPhi0 y : ℂ)) = fun y ↦ (y 0 : ℂ) from
        funext ho1D_partialDir_phi0, partialDir_zero_pullback (fun t : ℝ ↦ (t : ℂ)) x]
    exact ((hasDerivAt_id (x 0)).ofReal_comp).deriv
  rw [hlap, gradDot_def, Fin.sum_univ_one,
    ho1D_partialDir_phi0]; simp only [ho1DV0]; push_cast; ring

private lemma ho1D_integrable_t_mul_exp (c : ℝ) (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ t * Real.exp (-c * t ^ 2)) := by
  have hbound : Integrable (fun t : ℝ ↦ (1 + t ^ 2) * Real.exp (-c * t ^ 2)) := by
    rw [show (fun t : ℝ ↦ (1 + t ^ 2) * Real.exp (-c * t ^ 2)) =
        fun t ↦ Real.exp (-c * t ^ 2) + t ^ (2 : ℝ) * Real.exp (-c * t ^ 2) from
      funext fun t ↦ by norm_cast; ring]
    exact (integrable_exp_neg_mul_sq hc).add
      (integrable_rpow_mul_exp_neg_mul_sq hc (s := 2) (by norm_num))
  refine hbound.mono' (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_abs t, sq_nonneg (|t| - 1)])
    (Real.exp_pos _).le

private lemma ho1D_phi1_partialDir (y : EuclideanSpace ℝ (Fin 1)) :
    partialDir 0 (ho1DPhiSeq 1) y = 1 := by
  rw [show ho1DPhiSeq 1 = fun z ↦ (z 0 : ℂ) from rfl,
    partialDir_zero_pullback (fun t : ℝ ↦ (t : ℂ)) y]
  exact ((hasDerivAt_id (y 0)).ofReal_comp).deriv

private lemma ho1D_exact_sq_eq (lam : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ‖Complex.exp (tiPartialPhase ho1DPertPhaseSeq 1 lam x + (lam : ℂ) ^ 2 * -(1 / 2 : ℂ))‖ ^ 2 =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-(x 0 + lam) ^ 2) := by
  rw [norm_sq_cexp_eq, tiPartialPhase_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [ho1DPertPhaseSeq, ho1DPhiSeq, pow_zero, pow_one, one_mul]
  have hre : 2 * (-(ho1DPhi0 x : ℂ) + (lam : ℂ) * -(x 0 : ℂ) + (lam : ℂ) ^ 2 * -(1 / 2 : ℂ)).re =
      -(Real.log Real.pi / 2) + -(x 0 + lam) ^ 2 := by
    rw [Complex.add_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re, ofReal_pow_mul_re,
      ← pow_one (lam : ℂ), ofReal_pow_mul_re, show (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) by norm_num]
    simp only [Complex.neg_re, Complex.ofReal_re, pow_one, ho1DPhi0]; ring
  rw [hre, Real.exp_add, Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos]
  congr 2; ring

private lemma ho1D_gaussian_integral_one_univ :
    ∫ x : EuclideanSpace ℝ (Fin 1), Real.exp (-2 * ho1DPhi0 x) = 1 :=
  (oneD_integral_pullback (fun t : ℝ ↦ Real.exp (-2 * (t ^ 2 / 2 + Real.log Real.pi / 4)))).trans
    ho1D_gaussian_integral_one

private lemma ho1D_tendsto_exp_neg_two_phi0 {l : Filter ℝ}
    (hl : Tendsto (fun z : ℝ ↦ -z ^ 2) l atBot) :
    Tendsto (fun z : ℝ ↦ ((Real.exp (-2 * (z ^ 2 / 2 + Real.log Real.pi / 4)) : ℝ) : ℂ))
      l (𝓝 0) := by
  have hr : Tendsto (fun z : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2)) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (Real.sqrt Real.pi)⁻¹)).mul
      (Real.tendsto_exp_atBot.comp hl)
  rw [show (fun z : ℝ ↦ ((Real.exp (-2 * (z ^ 2 / 2 + Real.log Real.pi / 4)) : ℝ) : ℂ)) =
      fun z ↦ (((Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2) : ℝ) : ℂ) from
    funext fun z ↦ by rw [ho1D_exp_neg_two_phi0_eq]]
  simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hr

private lemma ho1D_div_phi1_eq_zero :
    ∫ x in Set.univ, ∑ i : Fin 1, partialDir i
      (fun y ↦ ((Real.exp (-2 * ho1DPhi0 y) : ℝ) : ℂ) * partialDir i (ho1DPhiSeq 1) y) x = 0 := by
  let φ₀R : ℝ → ℝ := fun t ↦ t ^ 2 / 2 + Real.log Real.pi / 4
  have hF1_eq : (fun z ↦ ((Real.exp (-2 * φ₀R z) : ℝ) : ℂ) * deriv (fun t : ℝ ↦ (t : ℂ)) z) =
      fun z ↦ ((Real.exp (-2 * φ₀R z) : ℝ) : ℂ) :=
    funext fun z ↦ by rw [((hasDerivAt_id' z).ofReal_comp).deriv, Complex.ofReal_one, mul_one]
  have hF1_deriv : ∀ y : ℝ, deriv (fun z ↦ ((Real.exp (-2 * φ₀R z) : ℝ) : ℂ)) y =
      ((-2 * y * Real.exp (-2 * φ₀R y) : ℝ) : ℂ) := fun y ↦ by
    have hd : HasDerivAt (fun z : ℝ ↦ -2 * (z ^ 2 / 2 + Real.log Real.pi / 4)) (-2 * y) y := by
      convert (((hasDerivAt_pow 2 y).div_const 2).add_const
        (Real.log Real.pi / 4)).const_mul (-2 : ℝ) using 1; ring
    simpa [φ₀R, mul_comm, mul_assoc, mul_left_comm] using
      ((Real.hasDerivAt_exp _).comp y hd).ofReal_comp.deriv
  have hF1_int : Integrable (deriv (fun z ↦ ((Real.exp (-2 * φ₀R z) : ℝ) : ℂ) *
      deriv (fun t : ℝ ↦ (t : ℂ)) z)) := by
    rw [hF1_eq, show deriv (fun z ↦ ((Real.exp (-2 * φ₀R z) : ℝ) : ℂ)) = fun y : ℝ ↦
        ((-2 * (Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ((y * Real.exp (-1 * y ^ 2) : ℝ) : ℂ) from
      funext fun y ↦ by rw [hF1_deriv, ho1D_exp_neg_two_phi0_eq]; push_cast; ring]
    exact ((ho1D_integrable_t_mul_exp 1 one_pos).ofReal).const_mul _
  have hbot_sq : Tendsto (fun z : ℝ ↦ -z ^ 2) atBot atBot := by
    rw [show (fun z : ℝ ↦ -z ^ 2) = fun z ↦ -((-z) ^ 2) from funext fun z ↦ by ring]
    exact tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop)
  have htop_sq : Tendsto (fun z : ℝ ↦ -z ^ 2) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  rw [Measure.restrict_univ]
  exact oneD_univ_divergence_eq_zero φ₀R (fun t : ℝ ↦ (t : ℂ))
    (fun y ↦ by rw [hF1_eq]; fun_prop) hF1_int
    (by rw [hF1_eq]; exact ho1D_tendsto_exp_neg_two_phi0 hbot_sq)
    (by rw [hF1_eq]; exact ho1D_tendsto_exp_neg_two_phi0 htop_sq)

/-- Unconditional 1D harmonic oscillator non-vacuity witness verifying all TI-LPT theorems
(`ti_exp_ansatz_schrodinger_iff_riccati`, `ti_lpt_divergence`, `ti_lpt_energy_integral`,
`gaugeOp_exp_phi0_mul`, `exp_neg_phi0_mul_gaugeOp_exp_phi0`, and genuine `N = 1` truncation
normalization breaking) with zero unproved `: Prop` hypotheses. -/
theorem ti_lpt_harmonic_ground_witness :
    (∀ x, schrodingerOp ho1DV0 (fun y ↦ (Real.exp (-ho1DPhi0 y) : ℂ)) x =
      ((1 / 2 : ℝ) : ℂ) * (Real.exp (-ho1DPhi0 x) : ℂ)) ∧
    (weightedExpectation (fun x ↦ Real.exp (-ho1DPhi0 x)) Set.univ (fun _ ↦ 1) = 1) ∧
    (∀ n ∈ Finset.Icc 1 2, ∀ x,
      gaugeOp ho1DPhi0 (ho1DPhiSeq n) x =
        tiPseudopotential ho1DV1 ho1DPhiSeq n x - ho1DEnergySeq n) ∧
    (∀ n ∈ Finset.Icc 1 2,
      ho1DEnergySeq n =
        weightedExpectation (fun x ↦ Real.exp (-ho1DPhi0 x)) Set.univ
          (tiPseudopotential ho1DV1 ho1DPhiSeq n)) ∧
    (∀ x,
      let v : EuclideanSpace ℝ (Fin 1) → ℂ := fun y ↦ (y 0 : ℂ) * (Real.exp (-ho1DPhi0 y) : ℂ)
      gaugeOp ho1DPhi0 (fun y ↦ (Real.exp (ho1DPhi0 y) : ℂ) * v y) x =
          (Real.exp (ho1DPhi0 x) : ℂ) * (schrodingerOp ho1DV0 v x - ((1 / 2 : ℝ) : ℂ) * v x) ∧
        ((Real.exp (-ho1DPhi0 x) : ℝ) : ℂ) *
          gaugeOp ho1DPhi0 (fun y ↦ (Real.exp (ho1DPhi0 y) : ℂ) * v y) x =
          schrodingerOp ho1DV0 v x - ((1 / 2 : ℝ) : ℂ) * v x) ∧
    ((fun lam : ℝ ↦ (∫ x, ‖truncExpWavefun ho1DPertPhaseSeq 1 lam x‖ ^ 2) - 1)
        =O[nhds (0 : ℝ)] fun lam : ℝ ↦ |lam| ^ 2) ∧
    (∀ᶠ lam in 𝓝[≠] (0 : ℝ), ∫ x, ‖truncExpWavefun ho1DPertPhaseSeq 1 lam x‖ ^ 2 ≠ 1) := by
  have hφ₀2 : ∀ x (i : Fin 1), DifferentiableAt ℝ (partialDir i (fun y ↦ (ho1DPhi0 y : ℂ))) x :=
    fun x i ↦ by
      fin_cases i; change DifferentiableAt ℝ (partialDir 0 (fun y ↦ (ho1DPhi0 y : ℂ))) x
      rw [show partialDir 0 (fun y ↦ (ho1DPhi0 y : ℂ)) = fun y ↦ (y 0 : ℂ) from
        funext ho1D_partialDir_phi0]
      exact Complex.ofRealCLM.differentiableAt.comp x (coord1DEquivFun.differentiableAt (x := x))
  have h_eigen : ∀ x, schrodingerOp ho1DV0 (fun y ↦ (Real.exp (-ho1DPhi0 y) : ℂ)) x =
      ((1 / 2 : ℝ) : ℂ) * (Real.exp (-ho1DPhi0 x) : ℂ) := fun x ↦ by
    have hsch := (ti_exp_ansatz_schrodinger_iff_riccati (V₀ := ho1DV0) (V₁ := fun _ ↦ 0)
      (lam := 0) (φ := fun y ↦ (ho1DPhi0 y : ℂ)) (E := ((1 / 2 : ℝ) : ℂ))
      (Eventually.of_forall fun y ↦ differentiableAt_ofReal_fn (ho1D_diff_phi0 y))
      (hφ₀2 x)).mpr (by simpa using ho1D_riccati x)
    rw [show tiExpAnsatz (fun y ↦ (ho1DPhi0 y : ℂ)) = fun y ↦ (Real.exp (-ho1DPhi0 y) : ℂ) from
      funext (tiExpAnsatz_ofReal ho1DPhi0)] at hsch
    simpa using hsch
  have h_norm : weightedExpectation (fun x ↦ Real.exp (-ho1DPhi0 x)) Set.univ (fun _ ↦ 1) = 1 := by
    rw [weightedExpectation_def, Measure.restrict_univ]
    simp_rw [one_mul, ← exp_neg_two_mul_eq_sq ho1DPhi0]
    rw [integral_complex_ofReal, ho1D_gaussian_integral_one_univ, Complex.ofReal_one]
  have h_pde : ∀ n ∈ Finset.Icc 1 2, ∀ x, gaugeOp ho1DPhi0 (ho1DPhiSeq n) x =
      tiPseudopotential ho1DV1 ho1DPhiSeq n x - ho1DEnergySeq n := fun n hn x ↦ by
    rcases (show n = 1 ∨ n = 2 by rw [Finset.mem_Icc] at hn; omega) with rfl | rfl
    · have hlap1 : laplacian (ho1DPhiSeq 1) x = 0 := by
        rw [laplacian_def, Fin.sum_univ_one, show partialDir 0 (ho1DPhiSeq 1) = fun _ ↦ (1 : ℂ)
          from funext ho1D_phi1_partialDir, partialDir_const]
      rw [gaugeOp_def, hlap1, gradDot_def, Fin.sum_univ_one, ho1D_partialDir_phi0,
        ho1D_phi1_partialDir, mul_one, tiPseudopotential_one]; simp [ho1DV1, ho1DEnergySeq]
    · rw [show ho1DPhiSeq 2 = fun _ ↦ (1 / 2 : ℂ) from rfl, gaugeOp_const, tiPseudopotential_two,
        gradDot_def, Fin.sum_univ_one, ho1D_phi1_partialDir]; simp [ho1DEnergySeq]
  have h_energy : ∀ n ∈ Finset.Icc 1 2, ho1DEnergySeq n =
      weightedExpectation (fun x ↦ Real.exp (-ho1DPhi0 x)) Set.univ
        (tiPseudopotential ho1DV1 ho1DPhiSeq n) := fun n hn ↦ by
    rcases (show n = 1 ∨ n = 2 by rw [Finset.mem_Icc] at hn; omega) with rfl | rfl
    · have hφ1_2 : ∀ x (i : Fin 1), DifferentiableAt ℝ (partialDir i (ho1DPhiSeq 1)) x :=
        fun x i ↦ by
          fin_cases i; change DifferentiableAt ℝ (partialDir 0 (ho1DPhiSeq 1)) x
          rw [show partialDir 0 (ho1DPhiSeq 1) = fun _ ↦ (1 : ℂ) from funext ho1D_phi1_partialDir]
          exact differentiableAt_const _
      have hQ1_int : IntegrableOn (fun x ↦ tiPseudopotential ho1DV1 ho1DPhiSeq 1 x *
          ((Real.exp (-ho1DPhi0 x) ^ 2 : ℝ) : ℂ)) Set.univ := by
        rw [integrableOn_univ, show (fun x ↦ tiPseudopotential ho1DV1 ho1DPhiSeq 1 x *
            ((Real.exp (-ho1DPhi0 x) ^ 2 : ℝ) : ℂ)) = fun x ↦ (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
              ((x 0 * Real.exp (-1 * x 0 ^ 2) : ℝ) : ℂ) from funext fun x ↦ by
          rw [tiPseudopotential_one, ← congrFun (exp_neg_two_mul_eq_sq ho1DPhi0) x]
          simp only [ho1DV1, ho1DPhi0, ho1D_exp_neg_two_phi0_eq]; push_cast; ring]
        exact oneD_integrable_pullback (g := fun t : ℝ ↦
            (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ((t * Real.exp (-1 * t ^ 2) : ℝ) : ℂ))
          (((ho1D_integrable_t_mul_exp 1 one_pos).ofReal).const_mul _)
      exact ti_lpt_energy_integral Set.univ MeasurableSet.univ 1 h_norm
        (fun x _ ↦ ho1D_diff_phi0 x) (fun x _ ↦ hφ1_2 x) (fun x _ ↦ h_pde 1 (by simp) x)
        ho1D_div_phi1_eq_zero hQ1_int
    · have hφ2_2 : ∀ x (i : Fin 1), DifferentiableAt ℝ (partialDir i (ho1DPhiSeq 2)) x :=
        fun _ i ↦ by
          rw [show partialDir i (ho1DPhiSeq 2) = fun _ ↦ 0 from funext (partialDir_const i _)]
          exact differentiableAt_const _
      have hdiv0' : ∫ x in Set.univ, ∑ i : Fin 1, partialDir i
          (fun y ↦ ((Real.exp (-2 * ho1DPhi0 y) : ℝ) : ℂ) * partialDir i (ho1DPhiSeq 2) y) x =
            0 := by
        simp_rw [Fin.sum_univ_one, show (fun y ↦ ((Real.exp (-2 * ho1DPhi0 y) : ℝ) : ℂ) *
            partialDir 0 (ho1DPhiSeq 2) y) = fun _ ↦ 0 from funext fun y ↦ by
          rw [show ho1DPhiSeq 2 = fun _ ↦ (1 / 2 : ℂ) from rfl, partialDir_const, mul_zero],
          partialDir_const, integral_zero]
      have hQ2_int : IntegrableOn (fun x ↦ tiPseudopotential ho1DV1 ho1DPhiSeq 2 x *
          ((Real.exp (-ho1DPhi0 x) ^ 2 : ℝ) : ℂ)) Set.univ := by
        simp_rw [show ∀ x, tiPseudopotential ho1DV1 ho1DPhiSeq 2 x = -(1 / 2 : ℂ) from fun x ↦ by
          rw [tiPseudopotential_two, gradDot_def, Fin.sum_univ_one, ho1D_phi1_partialDir]; ring]
        exact (integrableOn_univ.mpr <| by
          simp_rw [← exp_neg_two_mul_eq_sq ho1DPhi0]
          exact (integrable_of_integral_eq_one ho1D_gaussian_integral_one_univ).ofReal).const_mul _
      exact ti_lpt_energy_integral Set.univ MeasurableSet.univ 2 h_norm
        (fun x _ ↦ ho1D_diff_phi0 x) (fun x _ ↦ hφ2_2 x) (fun x _ ↦ h_pde 2 (by simp) x)
        hdiv0' hQ2_int
  have h_lr : ∀ x,
      let v : EuclideanSpace ℝ (Fin 1) → ℂ := fun y ↦ (y 0 : ℂ) * (Real.exp (-ho1DPhi0 y) : ℂ)
      gaugeOp ho1DPhi0 (fun y ↦ (Real.exp (ho1DPhi0 y) : ℂ) * v y) x =
          (Real.exp (ho1DPhi0 x) : ℂ) * (schrodingerOp ho1DV0 v x - ((1 / 2 : ℝ) : ℂ) * v x) ∧
        ((Real.exp (-ho1DPhi0 x) : ℝ) : ℂ) *
          gaugeOp ho1DPhi0 (fun y ↦ (Real.exp (ho1DPhi0 y) : ℂ) * v y) x =
          schrodingerOp ho1DV0 v x - ((1 / 2 : ℝ) : ℂ) * v x := by
    intro x v
    have hlin : ∀ y, DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0 : ℂ)) y :=
      fun y ↦ Complex.ofRealCLM.differentiableAt.comp y (coord1DEquivFun.differentiableAt (x := y))
    have hexp_d : ∀ y, DifferentiableAt ℝ
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ (Real.exp (-ho1DPhi0 z) : ℂ)) y := fun y ↦
      Complex.ofRealCLM.differentiableAt.comp y
        ((Real.hasDerivAt_exp _).differentiableAt.comp y (ho1D_diff_phi0 y).neg)
    have hvx : ∀ᶠ y in nhds x, DifferentiableAt ℝ v y :=
      Eventually.of_forall fun y ↦ (hlin y).fun_mul (hexp_d y)
    have hv2 : ∀ i : Fin 1, DifferentiableAt ℝ (partialDir i v) x := fun i ↦ by
      fin_cases i; change DifferentiableAt ℝ (partialDir 0 v) x
      have hfun : partialDir 0 v = fun y ↦ (1 - (y 0 : ℂ) ^ 2) * (Real.exp (-ho1DPhi0 y) : ℂ) :=
        funext fun y ↦ by
          have ht := tiExpAnsatz_partialDir (φ := fun z ↦ (ho1DPhi0 z : ℂ)) 0
            (differentiableAt_ofReal_fn (ho1D_diff_phi0 y))
          rw [show tiExpAnsatz (fun z ↦ (ho1DPhi0 z : ℂ)) =
              fun z ↦ (Real.exp (-ho1DPhi0 z) : ℂ) from funext (tiExpAnsatz_ofReal ho1DPhi0),
            ho1D_partialDir_phi0] at ht
          rw [show v = fun z ↦ (z 0 : ℂ) * (Real.exp (-ho1DPhi0 z) : ℂ) from rfl,
            partialDir_mul 0 (hlin y) (hexp_d y),
            show (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0 : ℂ)) = ho1DPhiSeq 1 from rfl,
            ho1D_phi1_partialDir y, ht]; ring
      rw [hfun]; exact ((differentiableAt_const _).fun_sub ((hlin x).fun_pow 2)).fun_mul (hexp_d x)
    exact ⟨gaugeOp_exp_phi0_mul (Eventually.of_forall ho1D_diff_phi0) (hφ₀2 x) hvx hv2
        (ho1D_riccati x),
      exp_neg_phi0_mul_gaugeOp_exp_phi0 (Eventually.of_forall ho1D_diff_phi0) (hφ₀2 x) hvx hv2
        (ho1D_riccati x)⟩
  let R : EuclideanSpace ℝ (Fin 1) → ℝ → ℂ := fun _ _ ↦ -(1 / 2 : ℂ)
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
    (Real.sqrt Real.pi)⁻¹ * Real.exp 2 * Real.exp (-(1 / 2 : ℝ) * x 0 ^ 2)
  have hg_int : Integrable g := oneD_integrable_pullback
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _)
  have h_exact_norm : ∀ lam : ℝ,
      ∫ x, ‖Complex.exp (tiPartialPhase ho1DPertPhaseSeq 1 lam x + (lam : ℂ) ^ 2 * R x lam)‖ ^ 2 =
        1 := fun lam ↦ by
    dsimp only [R]; simp_rw [ho1D_exact_sq_eq lam]
    rw [oneD_integral_pullback (fun t : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-(t + lam) ^ 2)),
      integral_const_mul,
      show (fun t : ℝ ↦ Real.exp (-(t + lam) ^ 2)) =
        fun t ↦ Real.exp (-((MeasurableEquiv.addRight lam) t) ^ 2) from rfl,
      (measurePreserving_add_right volume lam).integral_comp'
        (f := MeasurableEquiv.addRight lam) (fun t : ℝ ↦ Real.exp (-t ^ 2)),
      show (fun t : ℝ ↦ Real.exp (-t ^ 2)) = fun t ↦ Real.exp (-1 * t ^ 2) from
        funext fun t ↦ by ring_nf,
      integral_gaussian, div_one, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr Real.pi_pos)]
  have h_trunc_eq : ∀ lam x, ‖truncExpWavefun ho1DPertPhaseSeq 1 lam x‖ ^ 2 =
      Real.exp (lam ^ 2) * ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(x 0 + lam) ^ 2)) := fun lam x ↦ by
    rw [truncExpWavefun_def, norm_sq_cexp_eq, ← ho1D_exact_sq_eq lam x, norm_sq_cexp_eq,
      ← Real.exp_add, Complex.add_re, ofReal_pow_mul_re]
    congr 1; simp only [Complex.neg_re, Complex.one_re, Complex.div_ofNat_re]; ring
  have h_trunc_int : ∀ᶠ lam in nhds (0 : ℝ),
      Integrable (fun x ↦ ‖truncExpWavefun ho1DPertPhaseSeq 1 lam x‖ ^ 2) :=
    Eventually.of_forall fun lam ↦ by
      simp_rw [h_trunc_eq, ← ho1D_exact_sq_eq lam]
      exact (integrable_of_integral_eq_one (h_exact_norm lam)).const_mul _
  have h_dom : ∀ᶠ lam in nhds (0 : ℝ), ∀ x, 2 * |(R x lam).re| *
      max (‖truncExpWavefun ho1DPertPhaseSeq 1 lam x‖ ^ 2)
        (‖Complex.exp (tiPartialPhase ho1DPertPhaseSeq 1 lam x + (lam : ℂ) ^ 2 * R x lam)‖ ^ 2) ≤
      g x := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with lam hlam x
    have hlam_sq : lam ^ 2 ≤ 1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hlam; nlinarith [abs_lt.mp hlam]
    have hquad : -(x 0 + lam) ^ 2 ≤ lam ^ 2 - (1 / 2 : ℝ) * x 0 ^ 2 := by
      nlinarith [sq_nonneg (x 0 + 2 * lam)]
    rw [show 2 * |(R x lam).re| = 1 from by dsimp [R]; norm_num, one_mul, h_trunc_eq,
      ho1D_exact_sq_eq]
    refine max_le ?_ ?_ <;>
      · dsimp [g]; rw [mul_assoc (Real.sqrt Real.pi)⁻¹ (Real.exp 2)]
        try rw [mul_left_comm (Real.exp (lam ^ 2)) (Real.sqrt Real.pi)⁻¹]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
        simp_rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hne : 2 * ∫ x, (ho1DPertPhaseSeq 2 x).re * ‖Complex.exp (ho1DPertPhaseSeq 0 x)‖ ^ 2 ≠ 0 := by
    simp_rw [show ∀ x, ‖Complex.exp (ho1DPertPhaseSeq 0 x)‖ ^ 2 = Real.exp (-2 * ho1DPhi0 x) from
      fun x ↦ by rw [norm_sq_cexp_eq]; simp [ho1DPertPhaseSeq, ho1DPhiSeq],
      show ∀ x, (ho1DPertPhaseSeq 2 x).re = -(1 / 2 : ℝ) from fun _ ↦ by
        simp [ho1DPertPhaseSeq, ho1DPhiSeq],
      integral_const_mul, ho1D_gaussian_integral_one_univ]; norm_num
  exact ⟨h_eigen, h_norm, h_pde, h_energy, h_lr,
    truncExpWavefun_norm_sq_sub_one_isBigO ho1DPertPhaseSeq 1 R g hg_int
      (Eventually.of_forall h_exact_norm) h_trunc_int h_dom,
    (truncExpWavefun_norm_breaks_of_ne_zero ho1DPertPhaseSeq 1 R g hg_int
      (Eventually.of_forall h_exact_norm) h_trunc_int h_dom (fun _ ↦ tendsto_const_nhds) hne).1⟩

end HarmonicOscillatorTIWitness

end Papers.arxiv_2604_14812
