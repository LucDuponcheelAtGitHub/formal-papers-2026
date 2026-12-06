module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christopher W. Curtis and David M. Bortz,
"Weak-form Extended Dynamic Mode Decomposition", arXiv:2607.25950 (v1),
https://arxiv.org/abs/2607.25950. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.GaussianMoments
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.PathwiseFlow
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.IntegrationByParts
public import Papers.arxiv_2607_25950.LinearSystems

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Process.TimeMeasure

/-!
# Linear Additive-Noise SDE Flow, Wiener-Integral Bridge, and Trace Covariance

This module formalizes the linear stochastic differential equation trajectory and covariance
analysis from Section 2.3 (ll. 357–376) of Christopher W. Curtis and David M. Bortz,
*Weak-form Extended Dynamic Mode Decomposition* (`arXiv:2607.25950v1`):

1. **Pathwise linear SDE flow and Duhamel IBP representation**: defines `sdeLinearFlow`
   solving $d\mathbf{y} = \mathbf{A}\mathbf{y}\,dt + \mathbf{C}\,d\mathbf{W}_t$,
   $\mathbf{y}(0) = \mathbf{x}$ via `ProbabilityTheory.pathwiseFlow` and
   `ProbabilityTheory.SolvesAdditiveIntegralEqOn`, defines the zero-mean fluctuation
   `sdeLinearFluct` ($\tilde{\mathbf{y}}(t) = \mathbf{y}(t) - e^{\mathbf{A} t}\mathbf{x}$), and
   proves the Duhamel integration-by-parts formula
   $\tilde{\mathbf{y}}(t) = \mathbf{C}\mathbf{W}_t +
   \int_0^t \mathbf{A} e^{(t-s)\mathbf{A}} \mathbf{C}\mathbf{W}_s\,ds$ via 1D FTC.
2. **Continuity and joint measurability**: establishes path continuity, evaluation measurability,
   and joint `(t, ω)` measurability of `sdeLinearFluct` on any `IsStandardBrownianVec`.
3. **Coordinatewise `Lp ℝ 2 P` Wiener-integral representation**: proves that each coordinate
   $\tilde{y}_i(t)$ agrees almost surely with the sum over independent Brownian coordinates $m$
   of `IsPreBrownianReal.wienerIntegralL2` against the Duhamel kernel
   $\mathbf{1}_{(0, t]}(s)\,(e^{(t-s)\mathbf{A}}\mathbf{C})_{im}$, yielding `MemLp` in $L^2(P)$
   and $\mathbb{E}[\tilde{y}_i(t)] = 0$.
4. **Exact coordinate covariance and trace covariance formula (l. 371)**: proves cross-coordinate
   Wiener-integral orthogonality from `IsStandardBrownianVec.coord_indep` and establishes both the
   entrywise covariance
   $\mathbb{E}[\tilde{y}_i(t_1)\tilde{y}_j(t_2)] = \int_0^{\min(t_1,t_2)}
   (e^{(t_1-s)\mathbf{A}}\mathbf{C}\mathbf{C}^T e^{(t_2-s)\mathbf{A}^T})_{ij}\,ds$
   and the exact trace formula
   $\mathbb{E}[\tilde{\mathbf{y}}(t_1)^T \tilde{\mathbf{y}}(t_2)] = \int_0^{\min(t_1,t_2)}
   \mathrm{tr}(e^{(t_1-s)\mathbf{A}}\mathbf{C}\mathbf{C}^T e^{(t_2-s)\mathbf{A}^T})\,ds$.

## Main declarations

- `sdeLinearFlow`, `sdeLinearFluct`, `sdeLinearFlow_solvesAdditiveIntegralEqOn`,
  `sdeLinearFlow_eq_duhamel`, `sdeLinearFluct_eq_duhamel`.
- `continuous_sdeLinearFluct`, `measurable_sdeLinearFluct_eval`,
  `measurable_uncurry_sdeLinearFluct_nonneg`.
- `sdeLinearKernel`, `sdeKernelLp`, `sdeLinearFluct_coord_ae_eq_sum_wienerIntegralL2`,
  `memLp_sdeLinearFluct_coord`, `integral_sdeLinearFluct_coord_eq_zero`,
  `covariance_wienerIntegralL2_coord_ne_eq_zero`.
- `integral_sdeLinearFluct_coord_mul`, `integral_sdeLinearFluct_dotProduct_eq_trace`,
  `integral_sdeLinearFluct_inner_eq_trace`.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.25950v1`):
- Section 2.3, linear SDE $d\mathbf{y} = \mathbf{A}\mathbf{y}\,dt + \mathbf{C}\,d\mathbf{W}_t$,
  $\mathbf{y}(0) = \mathbf{x}$, and $\tilde{\mathbf{y}}(t) = \mathbf{y}(t) - e^{\mathbf{A} t}
  \mathbf{x}$ (ll. 358–369): `sdeLinearFlow`, `sdeLinearFluct`,
  `sdeLinearFlow_solvesAdditiveIntegralEqOn`, `sdeLinearFlow_eq_duhamel`,
  `sdeLinearFluct_eq_duhamel`.
- Section 2.3, covariance trace identity (l. 371): `integral_sdeLinearFluct_coord_mul`,
  `integral_sdeLinearFluct_dotProduct_eq_trace`, `integral_sdeLinearFluct_inner_eq_trace`.

## Formalization Notes

None in this module (the trace/domain/factor discrepancies on ll. 367 and 375 are formalized in
`Papers.arxiv_2607_25950.StochasticVariances`).
-/

public section

namespace Papers.arxiv_2607_25950

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability WithLp
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Pathwise Linear Additive-Noise SDE Flow and Duhamel Representation -/

section PathwiseLinearSDE

/-- Pathwise solution trajectory of the additive-noise linear SDE
$d\mathbf{y} = \mathbf{A}\mathbf{y}\,dt + \mathbf{C}\,d\mathbf{W}_t$,
$\mathbf{y}(0) = \mathbf{x}$ on `EuclideanSpace ℝ (Fin d)`. -/
@[nolint defsWithUnderscore]
noncomputable def sdeLinearFlow {d m : ℕ} {Ω : Type*}
    (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin d) (Fin m) ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  pathwiseFlow (Matrix.toEuclideanLin A) (fun s ↦ Matrix.toEuclideanLin C (W s ω)) x t

lemma sdeLinearFlow_def {d m : ℕ} {Ω : Type*}
    (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin d) (Fin m) ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (ω : Ω) :
    sdeLinearFlow A C W x t ω =
      pathwiseFlow (Matrix.toEuclideanLin A) (fun s ↦ Matrix.toEuclideanLin C (W s ω)) x t := by
  rfl

@[simp, grind =] lemma sdeLinearFlow_apply {d m : ℕ} {Ω : Type*}
    (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin d) (Fin m) ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (ω : Ω) :
    sdeLinearFlow A C W x t ω =
      pathwiseFlow (Matrix.toEuclideanLin A) (fun s ↦ Matrix.toEuclideanLin C (W s ω)) x t := by
  rfl

lemma sdeLinearFlow_zero {d m : ℕ} {Ω : Type*}
    (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin d) (Fin m) ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    sdeLinearFlow A C W x 0 ω = x :=
  pathwiseFlow_zero _ _ x

/-- Zero-mean stochastic fluctuation $\tilde{\mathbf{y}}(t) = \mathbf{y}(t) -
e^{t \mathbf{A}} \mathbf{x}$ around the deterministic linear ODE flow. -/
@[nolint defsWithUnderscore]
noncomputable def sdeLinearFluct {d m : ℕ} {Ω : Type*}
    (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin d) (Fin m) ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  sdeLinearFlow A C W x t ω - linearSystemFlow A t x

lemma sdeLinearFluct_def {d m : ℕ} {Ω : Type*}
    (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin d) (Fin m) ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (ω : Ω) :
    sdeLinearFluct A C W x t ω = sdeLinearFlow A C W x t ω - linearSystemFlow A t x := by rfl

@[simp, grind =] lemma sdeLinearFluct_apply {d m : ℕ} {Ω : Type*}
    (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin d) (Fin m) ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (ω : Ω) :
    sdeLinearFluct A C W x t ω = sdeLinearFlow A C W x t ω - linearSystemFlow A t x := by rfl

lemma sdeLinearFluct_zero {d m : ℕ} {Ω : Type*}
    (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin d) (Fin m) ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    sdeLinearFluct A C W x 0 ω = 0 := by
  simp

private noncomputable def toEuclideanLinCLM {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  { toLinearMap := Matrix.toEuclideanLin B
    cont := (Matrix.toEuclideanLin B).continuous_of_finiteDimensional }

private lemma continuous_matrix_mul {l m n : ℕ} {X : Type*} [TopologicalSpace X]
    {M : X → Matrix (Fin l) (Fin m) ℝ} {N : X → Matrix (Fin m) (Fin n) ℝ}
    (hM : Continuous M) (hN : Continuous N) :
    Continuous (fun s ↦ M s * N s) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ by
    have hs : Continuous (fun s ↦ ∑ k : Fin m, M s i k * N s k j) :=
      continuous_finsetSum Finset.univ fun k _ ↦
        (hM.matrix_elem i k).mul (hN.matrix_elem k j)
    simpa only [Matrix.mul_apply] using hs

private lemma continuous_toEuclideanLin_comp {d m : ℕ} {X : Type*} [TopologicalSpace X]
    {B : X → Matrix (Fin d) (Fin m) ℝ} {v : X → EuclideanSpace ℝ (Fin m)}
    (hB : Continuous B) (hv : Continuous v) :
    Continuous (fun s ↦ Matrix.toEuclideanLin (B s) (v s)) := by
  have hc : Continuous (fun s (i : Fin d) ↦ ∑ j : Fin m, B s i j * v s j) :=
    continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
      (hB.matrix_elem i j).mul ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).comp hv)
  have hfun : (fun s ↦ Matrix.toEuclideanLin (B s) (v s)) =
      fun s ↦ toLp 2 (fun i : Fin d ↦ ∑ j : Fin m, B s i j * v s j) := by
    ext s i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hfun]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp hc

private lemma lipschitzWith_toEuclideanLin {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (Matrix.toEuclideanLin B) :=
  ⟨‖toEuclideanLinCLM B‖₊, (toEuclideanLinCLM B).lipschitzWith⟩

/-- On every compact interval `[0, T]`, `t ↦ sdeLinearFlow A C W x t ω` satisfies the additive
integral equation `SolvesAdditiveIntegralEqOn` for drift `Matrix.toEuclideanLin A` and noise path
`s ↦ Matrix.toEuclideanLin C (W s ω)`. -/
theorem sdeLinearFlow_solvesAdditiveIntegralEqOn {d m : ℕ} {Ω : Type*}
    (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin d) (Fin m) ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)} (hW_cont : ∀ ω, Continuous (fun s ↦ W s ω))
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) (ω : Ω) :
    SolvesAdditiveIntegralEqOn T (Matrix.toEuclideanLin A)
      (fun s ↦ Matrix.toEuclideanLin C (W s ω)) x (fun t ↦ sdeLinearFlow A C W x t ω) := by
  obtain ⟨K, hK⟩ := lipschitzWith_toEuclideanLin A
  have hcw : Continuous (fun s ↦ Matrix.toEuclideanLin C (W s ω)) :=
    (toEuclideanLinCLM C).continuous.comp (hW_cont ω)
  exact solvesAdditiveIntegralEqOn_pathwiseFlow T hK hcw x

private lemma hasDerivAt_matrixExp_smul_entry {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A)) i j)
      ((A * NormedSpace.exp (t • A)) i j) t := by
  let ej : EuclideanSpace ℝ (Fin d) := toLp 2 (Pi.single j (1 : ℝ))
  let proj_i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hderiv := (proj_i.hasFDerivAt (x := linearSystemFlow A t ej)).comp_hasDerivAt t
    (hasDerivAt_linearSystemFlow A ej t)
  have hfun : (proj_i ∘ fun s : ℝ ↦ linearSystemFlow A s ej) =
      fun s : ℝ ↦ (NormedSpace.exp (s • A)) i j := by
    ext s
    simp [proj_i, ej, linearSystemFlow_apply, Matrix.mulVec, dotProduct]
  rw [hfun] at hderiv
  refine hderiv.congr_deriv ?_
  change (Matrix.toEuclideanLin A (linearSystemFlow A t ej)) i = _
  rw [linearSystemFlow_def, ← toEuclideanLin_mul_apply]
  simp [ej, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]

private lemma continuous_matrixExp_smul_entry {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) : Continuous (fun s : ℝ ↦ (NormedSpace.exp (s • A)) i j) := by
  let ej : EuclideanSpace ℝ (Fin d) := toLp 2 (Pi.single j (1 : ℝ))
  have hc := (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
    (continuous_linearSystemFlow A ej)
  have hfun : ((fun f : EuclideanSpace ℝ (Fin d) ↦ f.ofLp i) ∘
      fun s : ℝ ↦ linearSystemFlow A s ej) =
      fun s : ℝ ↦ (NormedSpace.exp (s • A)) i j := by
    ext s; simp [ej, linearSystemFlow_apply, Matrix.mulVec, dotProduct]
  rwa [hfun] at hc

private lemma continuous_matrixExp_smul_mat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun s : ℝ ↦ NormedSpace.exp (s • A)) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_matrixExp_smul_entry A i j

/-- **Duhamel integration-by-parts representation** of `sdeLinearFlow` for $t \ge 0$:
`y(t) = e^{t A} x + C W_t + ∫_0^t A e^{(t-s) A} C W_s ds`. -/
theorem sdeLinearFlow_eq_duhamel {d m : ℕ} {Ω : Type*}
    (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin d) (Fin m) ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)} (hW0 : ∀ ω, W 0 ω = 0)
    (hW_cont : ∀ ω, Continuous (fun s ↦ W s ω))
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    sdeLinearFlow A C W x t ω =
      linearSystemFlow A t x + Matrix.toEuclideanLin C (W t ω) +
        ∫ s in (0 : ℝ)..t,
          Matrix.toEuclideanLin (A * NormedSpace.exp ((t - s) • A) * C) (W s ω) := by
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦
    Matrix.toEuclideanLin (NormedSpace.exp ((-s) • A) * A * C) (W s ω)
  have hg_cont : Continuous g := by
    have hexp : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • A)) :=
      (continuous_matrixExp_smul_mat A).comp continuous_neg
    exact continuous_toEuclideanLin_comp
      (continuous_matrix_mul (continuous_matrix_mul hexp continuous_const) continuous_const)
      (hW_cont ω)
  let u : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ x + ∫ s in (0 : ℝ)..r, g s
  have hu_deriv : ∀ r : ℝ, HasDerivAt u (g r) r := fun r ↦ by
    have hint := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 r)
      (hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter) hg_cont.continuousAt
    exact ((hasDerivAt_const r x).add hint).congr_deriv (by simp)
  let toEucl : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap
  let F : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦
    Matrix.toEuclideanLin (NormedSpace.exp (r • A)) (u r)
  let yrhs : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ F r + Matrix.toEuclideanLin C (W r ω)
  have hF_deriv : ∀ r : ℝ, HasDerivAt F (Matrix.toEuclideanLin A (yrhs r)) r := by
    intro r
    have hcoord_deriv : ∀ i : Fin d, HasDerivAt
        (fun s : ℝ ↦ ∑ j : Fin d, (NormedSpace.exp (s • A)) i j * (u s) j)
        (∑ j : Fin d, ((A * NormedSpace.exp (r • A)) i j * (u r) j +
          (NormedSpace.exp (r • A)) i j * (g r) j)) r := by
      intro i
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have huj := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt r (hu_deriv r)
      exact (hasDerivAt_matrixExp_smul_entry A i j r).mul huj
    have hpi_deriv := hasDerivAt_pi.mpr hcoord_deriv
    have hF_eq :
        (toEucl ∘ fun s : ℝ ↦ fun i ↦ ∑ j : Fin d, (NormedSpace.exp (s • A)) i j * (u s) j) =
          F := by
      ext s i; simp [toEucl, F, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hfull := toEucl.hasFDerivAt.comp_hasDerivAt r hpi_deriv
    rw [hF_eq] at hfull
    refine hfull.congr_deriv ?_
    have h1 : Matrix.toEuclideanLin (A * NormedSpace.exp (r • A)) (u r) =
        Matrix.toEuclideanLin A (F r) :=
      toEuclideanLin_mul_apply A (NormedSpace.exp (r • A)) (u r)
    have h2 : Matrix.toEuclideanLin (NormedSpace.exp (r • A)) (g r) =
        Matrix.toEuclideanLin A (Matrix.toEuclideanLin C (W r ω)) := by
      have hcomm : Commute (r • A) ((-r) • A) := ((Commute.refl A).smul_left r).smul_right (-r)
      have hexp_id : NormedSpace.exp (r • A) * NormedSpace.exp ((-r) • A) = 1 := by
        rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, add_neg_cancel, zero_smul,
          NormedSpace.exp_zero]
      change Matrix.toEuclideanLin (NormedSpace.exp (r • A))
          (Matrix.toEuclideanLin (NormedSpace.exp ((-r) • A) * A * C) (W r ω)) = _
      rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hexp_id,
        Matrix.one_mul, toEuclideanLin_mul_apply]
    ext i
    have htoEucl_apply : (toEucl (fun i ↦ ∑ j : Fin d,
        ((A * NormedSpace.exp (r • A)) i j * (u r) j +
          (NormedSpace.exp (r • A)) i j * (g r) j))) i =
        (∑ j : Fin d, (A * NormedSpace.exp (r • A)) i j * (u r) j) +
          ∑ j : Fin d, (NormedSpace.exp (r • A)) i j * (g r) j := by
      simp [toEucl, Finset.sum_add_distrib]
    rw [htoEucl_apply]
    have hl1 : (∑ j : Fin d, (A * NormedSpace.exp (r • A)) i j * (u r) j) =
        (Matrix.toEuclideanLin A (F r)) i := by
      rw [← h1]; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hl2 : (∑ j : Fin d, (NormedSpace.exp (r • A)) i j * (g r) j) =
        (Matrix.toEuclideanLin A (Matrix.toEuclideanLin C (W r ω))) i := by
      rw [← h2]; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hl1, hl2, ← PiLp.add_apply, ← map_add]
  have hy_cont : Continuous yrhs :=
    (continuous_iff_continuousAt.mpr fun r ↦ (hF_deriv r).continuousAt).add
      ((toEuclideanLinCLM C).continuous.comp (hW_cont ω))
  have hy_solves : SolvesAdditiveIntegralEqOn t (Matrix.toEuclideanLin A)
      (fun s ↦ Matrix.toEuclideanLin C (W s ω)) x yrhs := by
    refine solvesAdditiveIntegralEqOn_iff.mpr ⟨hy_cont.continuousOn, fun r _ ↦ ?_⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
      (((toEuclideanLinCLM A).continuous.comp hy_cont).intervalIntegrable 0 r)
    have hF0 : F 0 = x := by simp [F, u]
    have hW0_c : Matrix.toEuclideanLin C (W 0 ω) = 0 := by rw [hW0 ω, map_zero]
    rw [hF0] at hftc
    change F r + Matrix.toEuclideanLin C (W r ω) =
      x + (∫ s in (0 : ℝ)..r, Matrix.toEuclideanLin A (yrhs s)) +
        (Matrix.toEuclideanLin C (W r ω) - Matrix.toEuclideanLin C (W 0 ω))
    rw [hW0_c, sub_zero, hftc]
    abel
  obtain ⟨K, hK⟩ := lipschitzWith_toEuclideanLin A
  have hcw : Continuous (fun s ↦ Matrix.toEuclideanLin C (W s ω)) :=
    (toEuclideanLinCLM C).continuous.comp (hW_cont ω)
  have heq := eqOn_pathwiseFlow_of_solvesAdditiveIntegralEqOn hK hcw hy_solves
  have hflow_t : sdeLinearFlow A C W x t ω = yrhs t := (heq ⟨ht, le_rfl⟩).symm
  rw [hflow_t]
  have hF_t : F t = linearSystemFlow A t x +
      ∫ s in (0 : ℝ)..t, Matrix.toEuclideanLin (A * NormedSpace.exp ((t - s) • A) * C) (W s ω) := by
    let Mt := toEuclideanLinCLM (NormedSpace.exp (t • A))
    have hlin : F t = Mt x + Mt (∫ s in (0 : ℝ)..t, g s) := by
      change Mt (x + ∫ s in (0 : ℝ)..t, g s) = _; exact map_add Mt _ _
    have hMx : Mt x = linearSystemFlow A t x := by
      simp [Mt, toEuclideanLinCLM, linearSystemFlow_def]
    have hMint : Mt (∫ s in (0 : ℝ)..t, g s) = ∫ s in (0 : ℝ)..t, Mt (g s) :=
      (Mt.intervalIntegral_comp_comm (hg_cont.intervalIntegrable 0 t)).symm
    have hM_congr : ∀ s : ℝ, Mt (g s) =
        Matrix.toEuclideanLin (A * NormedSpace.exp ((t - s) • A) * C) (W s ω) := by
      intro s
      have hcomm1 : Commute (t • A) ((-s) • A) := ((Commute.refl A).smul_left t).smul_right (-s)
      have hcomm2 : Commute A (NormedSpace.exp ((t - s) • A)) :=
        ((Commute.refl A).smul_right (t - s)).exp_right
      change Matrix.toEuclideanLin (NormedSpace.exp (t • A))
          (Matrix.toEuclideanLin (NormedSpace.exp ((-s) • A) * A * C) (W s ω)) = _
      rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← Matrix.exp_add_of_commute _ _ hcomm1, ← add_smul, ← sub_eq_add_neg, ← hcomm2.eq]
    rw [hlin, hMx, hMint, intervalIntegral.integral_congr fun s _ ↦ hM_congr s]
  change F t + Matrix.toEuclideanLin C (W t ω) = _
  rw [hF_t]; abel

/-- **Duhamel representation of the fluctuation $\tilde{\mathbf{y}}(t) = \mathbf{y}(t) -
e^{t\mathbf{A}}\mathbf{x}$** for $t \ge 0$:
$\tilde{\mathbf{y}}(t) = \mathbf{C}\mathbf{W}_t +
\int_0^t \mathbf{A} e^{(t-s)\mathbf{A}} \mathbf{C}\mathbf{W}_s\,ds$. -/
theorem sdeLinearFluct_eq_duhamel {d m : ℕ} {Ω : Type*}
    (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin d) (Fin m) ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)} (hW0 : ∀ ω, W 0 ω = 0)
    (hW_cont : ∀ ω, Continuous (fun s ↦ W s ω))
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    sdeLinearFluct A C W x t ω =
      Matrix.toEuclideanLin C (W t ω) +
        ∫ s in (0 : ℝ)..t,
          Matrix.toEuclideanLin (A * NormedSpace.exp ((t - s) • A) * C) (W s ω) := by
  rw [sdeLinearFluct_def, sdeLinearFlow_eq_duhamel A C hW0 hW_cont x ht ω]
  abel

end PathwiseLinearSDE

/-! ### 2. Continuity and Joint Measurability of Fluctuation -/

section ContinuityMeasurability

private lemma tendsto_leftRiemannSum_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      ((t : ℝ) / ((n : ℝ) + 1)) • f ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 (∫ u in (0 : ℝ)..(t : ℝ), f u)) := by
  rcases eq_or_ne t 0 with rfl | ht_ne
  · simp
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht_ne)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn) (ε / (2 * (t : ℝ)))
    (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)
  have hstep (k : ℕ) : a (k + 1) - a k = (t : ℝ) / ((n : ℝ) + 1) := by
    simp only [a, Nat.cast_add, Nat.cast_one]; ring
  have hstep_lt : (t : ℝ) / ((n : ℝ) + 1) < δ := (div_lt_iff₀ hn1).mpr <| by
    have h1 : (t : ℝ) / δ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast hn.trans (Nat.le_succ n))
    linarith [(div_lt_iff₀ hδ_pos).mp h1]
  have hint_split : ∫ u in (0 : ℝ)..(t : ℝ), f u =
      ∑ k ∈ Finset.range (n + 1), ∫ u in a k..a (k + 1), f u := by
    rw [show (0 : ℝ) = a 0 by simp [a],
      show (t : ℝ) = a (n + 1) by simp only [a, Nat.cast_add, Nat.cast_one]; field_simp]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
      hf.intervalIntegrable _ _).symm
  have hsum_int : ∑ k ∈ Finset.range (n + 1), ((t : ℝ) / ((n : ℝ) + 1)) • f (a k) =
      ∑ k ∈ Finset.range (n + 1), ∫ _ in a k..a (k + 1), f (a k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const, hstep k]
  rw [dist_eq_norm, hsum_int, hint_split, ← Finset.sum_sub_distrib]
  have hcell (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      ‖(∫ _ in a k..a (k + 1), f (a k)) - ∫ u in a k..a (k + 1), f u‖ ≤
        ((t : ℝ) / ((n : ℝ) + 1)) * (ε / (2 * (t : ℝ))) := by
    rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
    have hle_ak : a k ≤ a (k + 1) :=
      by linarith [hstep k, show 0 ≤ (t : ℝ) / ((n : ℝ) + 1) by positivity]
    have hk_lt : k < n + 1 := Finset.mem_range.mp hk
    have hbd : ∀ u ∈ uIoc (a k) (a (k + 1)),
        ‖f (a k) - f u‖ ≤ ε / (2 * (t : ℝ)) := fun u hu ↦ by
      rw [uIoc_of_le hle_ak] at hu
      have hak_mem : a k ∈ Icc (0 : ℝ) t := ⟨by dsimp [a]; positivity,
        (div_le_iff₀ hn1).mpr
          (by nlinarith [show (k : ℝ) ≤ n + 1 by exact_mod_cast hk_lt.le])⟩
      have hu_mem : u ∈ Icc (0 : ℝ) t := ⟨hak_mem.1.trans hu.1.le, hu.2.trans <|
        (div_le_iff₀ hn1).mpr
          (by nlinarith [show ((k + 1 : ℕ) : ℝ) ≤ n + 1 by exact_mod_cast hk_lt])⟩
      have hdist : dist (a k) u < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.1.le)]
        linarith [sub_le_sub_right hu.2 (a k), hstep k, hstep_lt]
      rw [← dist_eq_norm]; exact (hδ (a k) hak_mem u hu_mem hdist).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rwa [abs_of_nonneg (sub_nonneg.mpr hle_ak), hstep k, mul_comm] at hnorm
  refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum hcell).trans_lt ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [show ((n : ℝ) + 1) * ((t : ℝ) / ((n : ℝ) + 1) * (ε / (2 * (t : ℝ)))) = ε / 2 by
    field_simp]
  exact half_lt_self hε

/-- Pathwise continuity of `t ↦ sdeLinearFluct A C W x t ω` for any continuous path `W · ω`. -/
theorem continuous_sdeLinearFluct {d m : ℕ} {Ω : Type*}
    (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin d) (Fin m) ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)} (hW_cont : ∀ ω, Continuous (fun s ↦ W s ω))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    Continuous (fun t ↦ sdeLinearFluct A C W x t ω) :=
  (continuous_pathwiseFlow (Matrix.toEuclideanLin A)
    ((toEuclideanLinCLM C).continuous.comp (hW_cont ω)) x).sub (continuous_linearSystemFlow A x)

/-- For any `IsStandardBrownianVec W P` and $0 \le t$, `ω ↦ sdeLinearFluct A C W x t ω` is
measurable. -/
theorem measurable_sdeLinearFluct_eval {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun ω ↦ sdeLinearFluct A C W x t ω) := by
  have hfluct : (fun ω ↦ sdeLinearFluct A C W x t ω) = fun ω ↦
      Matrix.toEuclideanLin C (W t ω) +
        ∫ s in (0 : ℝ)..t,
          Matrix.toEuclideanLin (A * NormedSpace.exp ((t - s) • A) * C) (W s ω) :=
    funext fun ω ↦ sdeLinearFluct_eq_duhamel A C hW.init_zero hW.continuous_path x ht ω
  rw [hfluct]
  refine ((toEuclideanLinCLM C).continuous.measurable.comp (hW.measurable_eval t)).add ?_
  let t' : ℝ≥0 := ⟨t, ht⟩
  let S : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω ↦
    ∑ k ∈ Finset.range (n + 1), ((t' : ℝ) / ((n : ℝ) + 1)) •
      Matrix.toEuclideanLin (A * NormedSpace.exp ((t - (k : ℝ) * (t' : ℝ) / (n + 1)) • A) * C)
        (W ((k : ℝ) * (t' : ℝ) / (n + 1)) ω)
  have hS_meas : ∀ n : ℕ, Measurable (S n) := fun n ↦
    Finset.measurable_sum _ fun k _ ↦ by
      let c_k : ℝ := (t' : ℝ) / ((n : ℝ) + 1)
      let B := A * NormedSpace.exp ((t - (k : ℝ) * (t' : ℝ) / (n + 1)) • A) * C
      let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d) := c_k • toEuclideanLinCLM B
      exact L.continuous.measurable.comp
        (hW.measurable_eval ((k : ℝ) * (t' : ℝ) / (n + 1)))
  have hlim : ∀ ω : Ω, Tendsto (fun n ↦ S n ω) atTop
      (𝓝 (∫ s in (0 : ℝ)..t,
        Matrix.toEuclideanLin (A * NormedSpace.exp ((t - s) • A) * C) (W s ω))) := by
    intro ω
    have hcont_s : Continuous (fun s : ℝ ↦
        Matrix.toEuclideanLin (A * NormedSpace.exp ((t - s) • A) * C) (W s ω)) := by
      have hexp : Continuous (fun s : ℝ ↦ NormedSpace.exp ((t - s) • A)) :=
        (continuous_matrixExp_smul_mat A).comp (continuous_const.sub continuous_id)
      exact continuous_toEuclideanLin_comp
        (continuous_matrix_mul (continuous_matrix_mul continuous_const hexp) continuous_const)
        (hW.continuous_path ω)
    exact tendsto_leftRiemannSum_normed hcont_s t'
  exact measurable_of_tendsto_metrizable hS_meas (tendsto_pi_nhds.mpr hlim)

/-- Joint `(t, ω)` measurability of `sdeLinearFluct A C W x` on `[0, ∞) × Ω`, restricted to any
`(t, ω) : ℝ × Ω` via `(max 0 t)`. -/
theorem measurable_uncurry_sdeLinearFluct_nonneg {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun p : ℝ × Ω ↦ sdeLinearFluct A C W x (max 0 p.1) p.2) := by
  have hcont : ∀ ω, Continuous (fun t : ℝ ↦ sdeLinearFluct A C W x (max 0 t) ω) := fun ω ↦
    (continuous_sdeLinearFluct A C hW.continuous_path x ω).comp
      (continuous_const.max continuous_id)
  have hmeas : ∀ t : ℝ, Measurable (fun ω ↦ sdeLinearFluct A C W x (max 0 t) ω) := fun t ↦
    measurable_sdeLinearFluct_eval hW A C x (le_max_left 0 t)
  exact measurable_uncurry_of_continuous_of_measurable hcont hmeas

end ContinuityMeasurability

/-! ### 3. Coordinatewise Wiener-Integral Representation and Trace Covariance -/

section WienerBridgeAndTraceCovariance

/-- Duhamel exponential matrix kernel $K(t, s) = e^{(t - s)\mathbf{A}} \mathbf{C}$ for the
linear additive-noise SDE $d\mathbf{y} = \mathbf{A}\mathbf{y}\,dt + \mathbf{C}\,d\mathbf{W}_t$. -/
@[nolint defsWithUnderscore]
noncomputable def sdeLinearKernel {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (t s : ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  NormedSpace.exp ((t - s) • A) * C

lemma sdeLinearKernel_def {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (t s : ℝ) :
    sdeLinearKernel A C t s = NormedSpace.exp ((t - s) • A) * C := by rfl

@[simp, grind =] lemma sdeLinearKernel_apply {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (t s : ℝ) (i : Fin d) (k : Fin m) :
    sdeLinearKernel A C t s i k = (NormedSpace.exp ((t - s) • A) * C) i k := by rfl

private lemma continuous_sdeLinearKernel_entry {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (t : ℝ) (i : Fin d) (k : Fin m) :
    Continuous (fun s : ℝ ↦ sdeLinearKernel A C t s i k) := by
  have hexp : Continuous (fun s : ℝ ↦ NormedSpace.exp ((t - s) • A)) :=
    (continuous_matrixExp_smul_mat A).comp (continuous_const.sub continuous_id)
  exact (continuous_matrix_mul hexp continuous_const).matrix_elem i k

private lemma hasDerivAt_sdeLinearKernel_entry {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (t : ℝ) (i : Fin d) (k : Fin m) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ sdeLinearKernel A C t u i k)
      (-((A * NormedSpace.exp ((t - s) • A) * C) i k)) s := by
  have hsub : HasDerivAt (fun u : ℝ ↦ t - u) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub t
  have hterm : ∀ l : Fin d,
      HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp ((t - u) • A)) i l * C l k)
        (-((A * NormedSpace.exp ((t - s) • A)) i l * C l k)) s := fun l ↦ by
    have h1 := ((hasDerivAt_matrixExp_smul_entry A i l (t - s)).comp s hsub).mul_const (C l k)
    refine h1.congr_deriv ?_
    simp
  have hsum := HasDerivAt.fun_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin d))) ↦ hterm l
  have hfun : (fun u : ℝ ↦ ∑ l : Fin d, (NormedSpace.exp ((t - u) • A)) i l * C l k) =
      fun u ↦ sdeLinearKernel A C t u i k := by
    ext u; simp [sdeLinearKernel_apply, Matrix.mul_apply]
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  simp [Matrix.mul_apply, Finset.sum_neg_distrib]

private lemma contDiff_one_sdeLinearKernel_entry {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (t : ℝ) (i : Fin d) (k : Fin m) :
    ContDiff ℝ 1 (fun s : ℝ ↦ sdeLinearKernel A C t s i k) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun s ↦
    (hasDerivAt_sdeLinearKernel_entry A C t i k s).differentiableAt, ?_⟩
  have hderiv_eq : deriv (fun s : ℝ ↦ sdeLinearKernel A C t s i k) =
      fun s ↦ -((A * NormedSpace.exp ((t - s) • A) * C) i k) :=
    funext fun s ↦ (hasDerivAt_sdeLinearKernel_entry A C t i k s).deriv
  rw [hderiv_eq]
  have hexp : Continuous (fun s : ℝ ↦ NormedSpace.exp ((t - s) • A)) :=
    (continuous_matrixExp_smul_mat A).comp (continuous_const.sub continuous_id)
  exact (continuous_matrix_mul (continuous_matrix_mul continuous_const hexp)
    continuous_const).matrix_elem i k |>.neg

lemma memLp_sdeKernel {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (i : Fin d) (k : Fin m) (t : ℝ) (T : ℝ≥0) :
    MemLp ((Ioc 0 t.toNNReal).indicator fun s : ℝ≥0 ↦ sdeLinearKernel A C t (s : ℝ) i k)
      2 (timeMeasure T) :=
  (IsPreBrownianReal.memLp_continuous_timeMeasure T
    (g := fun s : ℝ≥0 ↦ sdeLinearKernel A C t (s : ℝ) i k)
    ((continuous_sdeLinearKernel_entry A C t i k).comp NNReal.continuous_coe)).indicator
    measurableSet_Ioc.nullMeasurableSet

/-- `L²(timeMeasure T)` class of the truncated Duhamel kernel
$s \mapsto \mathbf{1}_{(0, t]}(s)\,(e^{(t - s)\mathbf{A}} \mathbf{C})_{i k}$. -/
@[nolint defsWithUnderscore]
noncomputable def sdeKernelLp {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (i : Fin d) (k : Fin m) (t : ℝ) (T : ℝ≥0) :
    Lp ℝ 2 (timeMeasure T) :=
  (memLp_sdeKernel A C i k t T).toLp
    ((Ioc 0 t.toNNReal).indicator fun s : ℝ≥0 ↦ sdeLinearKernel A C t (s : ℝ) i k)

lemma sdeKernelLp_def {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (i : Fin d) (k : Fin m) (t : ℝ) (T : ℝ≥0) :
    sdeKernelLp A C i k t T =
      (memLp_sdeKernel A C i k t T).toLp
        ((Ioc 0 t.toNNReal).indicator fun s : ℝ≥0 ↦ sdeLinearKernel A C t (s : ℝ) i k) := by
  rfl

private lemma sdeKernelLp_coeFn {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (i : Fin d) (k : Fin m) (t : ℝ) (T : ℝ≥0) :
    ⇑(sdeKernelLp A C i k t T) =ᵐ[timeMeasure T]
      (Ioc 0 t.toNNReal).indicator fun s : ℝ≥0 ↦ sdeLinearKernel A C t (s : ℝ) i k :=
  (memLp_sdeKernel A C i k t T).coeFn_toLp

private lemma sdeKernelLp_coeFn_self {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (i : Fin d) (k : Fin m) (t : ℝ) :
    ⇑(sdeKernelLp A C i k t t.toNNReal) =ᵐ[timeMeasure t.toNNReal]
      fun s : ℝ≥0 ↦ sdeLinearKernel A C t (s : ℝ) i k := by
  have hae : ∀ᵐ s ∂timeMeasure t.toNNReal, s ∈ Ioc 0 t.toNNReal := by
    rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [sdeKernelLp_coeFn A C i k t t.toNNReal, hae] with s hs hmem
  exact hs.trans (Set.indicator_of_mem hmem _)

private lemma indicator_ae_eq_of_restrict' {α E : Type*} [MeasurableSpace α] [Zero E]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) {f g : α → E}
    (h : f =ᵐ[μ.restrict s] g) : s.indicator f =ᵐ[μ] s.indicator g :=
  ((ae_restrict_iff' hs).mp h).mono fun x hx ↦ by by_cases hxs : x ∈ s <;> simp [hxs, hx]

private lemma sdeKernelLp_coeFn_indicator {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (i : Fin d) (k : Fin m) {t : ℝ} {T : ℝ≥0}
    (htT : t.toNNReal ≤ T) :
    ⇑(sdeKernelLp A C i k t T) =ᵐ[timeMeasure T]
      (Ioc 0 t.toNNReal).indicator ⇑(sdeKernelLp A C i k t t.toNNReal) := by
  have hres : (fun s : ℝ≥0 ↦ sdeLinearKernel A C t (s : ℝ) i k) =ᵐ[(timeMeasure T).restrict
      (Ioc 0 t.toNNReal)] ⇑(sdeKernelLp A C i k t t.toNNReal) := by
    rw [timeMeasure_restrict, min_eq_left htT]
    exact (sdeKernelLp_coeFn_self A C i k t).symm
  exact (sdeKernelLp_coeFn A C i k t T).trans
    (indicator_ae_eq_of_restrict' measurableSet_Ioc hres)

private lemma lp_coeFn_finsetSum_smul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → Lp ℝ 2 μ) :
    ⇑(∑ i ∈ s, c i • f i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, c i * ⇑(f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx; simpa using hx
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (c a • f a) (∑ i ∈ s, c i • f i),
      Lp.coeFn_smul (c a) (f a), ih] with x hadd hsmul hih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hsmul, Pi.smul_apply,
      smul_eq_mul, hih]

private lemma intervalIntegral_smul_toL2_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {φ : ℝ → ℝ} (hφ : Continuous φ) (t : ℝ≥0) :
    ⇑(∫ u in (0 : ℝ)..(t : ℝ), φ u • hB.toIsPreBrownianReal.toL2 u.toNNReal) =ᵐ[P]
      fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), φ u * B u.toNNReal ω := by
  let w (n : ℕ) : ℝ := (t : ℝ) / ((n : ℝ) + 1)
  let pt (n k : ℕ) : ℝ := (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)
  have hlim_L2 : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1),
      (w n * φ (pt n k)) • hB.toIsPreBrownianReal.toL2 (pt n k).toNNReal) atTop
      (𝓝 (∫ u in (0 : ℝ)..(t : ℝ), φ u • hB.toIsPreBrownianReal.toL2 u.toNNReal)) := by
    have hcont_L2 : Continuous fun u : ℝ ↦ φ u • hB.toIsPreBrownianReal.toL2 u.toNNReal :=
      hφ.smul hB.toIsPreBrownianReal.continuous_toL2_toNNReal
    simpa only [w, pt, smul_smul] using tendsto_leftRiemannSum_normed hcont_L2 t
  obtain ⟨seq, hseq_mono, hseq_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hlim_L2).exists_seq_tendsto_ae
  have hcoe_n (n : ℕ) : ⇑(∑ k ∈ Finset.range (n + 1),
      (w n * φ (pt n k)) • hB.toIsPreBrownianReal.toL2 (pt n k).toNNReal) =ᵐ[P]
      fun ω ↦ ∑ k ∈ Finset.range (n + 1), w n * (φ (pt n k) * B (pt n k).toNNReal ω) := by
    filter_upwards [lp_coeFn_finsetSum_smul (Finset.range (n + 1)) (fun k ↦ w n * φ (pt n k))
      (fun k ↦ hB.toIsPreBrownianReal.toL2 (pt n k).toNNReal),
      ae_all_iff.mpr fun k ↦ hB.toIsPreBrownianReal.coeFn_toL2 (pt n k).toNNReal] with ω hs hk
    rw [hs]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hk k, mul_assoc]
  filter_upwards [hB.cont, hseq_ae, ae_all_iff.mpr hcoe_n] with ω hcont hω_L2 hω_coe
  have hpath := (tendsto_leftRiemannSum_normed
    (by fun_prop : Continuous fun u : ℝ ↦ φ u * B u.toNNReal ω) t).comp hseq_mono.tendsto_atTop
  exact tendsto_nhds_unique (by simpa only [w, pt, hω_coe] using hω_L2)
    (by simpa only [Function.comp_def, smul_eq_mul] using hpath)

/-- **Coordinatewise `Lp ℝ 2 P` Wiener-integral representation** of the linear SDE fluctuation
$\tilde{y}_i(t)$: for $0 \le t \le (T : \mathbb{R})$,
$\tilde{y}_i(t, \omega) =^{a.e.}_P \sum_{k=1}^m I^{(k)}_T(\mathbf{1}_{(0,t]}(\cdot)\,
(e^{(t-\cdot)\mathbf{A}}\mathbf{C})_{ik})(\omega)$. -/
theorem sdeLinearFluct_coord_ae_eq_sum_wienerIntegralL2 {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)} (hW : IsStandardBrownianVec W P)
    (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) {T : ℝ≥0} (htT : t ≤ T) (i : Fin d) :
    (fun ω ↦ sdeLinearFluct A C W x t ω i) =ᵐ[P] fun ω ↦
      ∑ k : Fin m, (hW.coord_preBrownian k).wienerIntegralL2 T (sdeKernelLp A C i k t T) ω := by
  have htNN : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr htT
  have hcoord : ∀ k : Fin m,
      ⇑((hW.coord_preBrownian k).wienerIntegralL2 T (sdeKernelLp A C i k t T)) =ᵐ[P]
        fun ω ↦ C i k * W t ω k +
          ∫ u in (0 : ℝ)..t, (A * NormedSpace.exp ((t - u) • A) * C) i k * W u ω k := by
    intro k
    rw [(hW.coord_preBrownian k).wienerIntegralL2_restriction_eq htNN
      (sdeKernelLp A C i k t t.toNNReal) (sdeKernelLp_coeFn_indicator A C i k htNN)]
    let φ : ℝ → ℝ := fun s ↦ sdeLinearKernel A C t s i k
    have hφ_cd : ContDiff ℝ 1 φ := contDiff_one_sdeLinearKernel_entry A C t i k
    have hibp := (hW.coord_preBrownian k).wienerIntegralL2_contDiff_eq_sub_intervalIntegral
      t.toNNReal hφ_cd (sdeKernelLp_coeFn_self A C i k t)
    have hφ_end : φ (t.toNNReal : ℝ) = C i k := by simp [φ, Real.coe_toNNReal t ht]
    have hderiv_eq : ∀ u : ℝ, deriv φ u = -((A * NormedSpace.exp ((t - u) • A) * C) i k) :=
      fun u ↦ (hasDerivAt_sdeLinearKernel_entry A C t i k u).deriv
    let ψ : ℝ → ℝ := fun u ↦ (A * NormedSpace.exp ((t - u) • A) * C) i k
    have hψ_cont : Continuous ψ := by
      have hexp : Continuous (fun s : ℝ ↦ NormedSpace.exp ((t - s) • A)) :=
        (continuous_matrixExp_smul_mat A).comp (continuous_const.sub continuous_id)
      exact (continuous_matrix_mul (continuous_matrix_mul continuous_const hexp)
        continuous_const).matrix_elem i k
    have hneg_int :
        -(∫ u in (0 : ℝ)..(t.toNNReal : ℝ),
            deriv φ u • (hW.coord_preBrownian k).toL2 u.toNNReal) =
          ∫ u in (0 : ℝ)..(t.toNNReal : ℝ),
            ψ u • (hW.coord_preBrownian k).toL2 u.toNNReal := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [hderiv_eq u, neg_smul, neg_neg]
    rw [hibp, hφ_end, sub_eq_add_neg, hneg_int]
    let I_L2 := ∫ u in (0 : ℝ)..(t.toNNReal : ℝ),
      ψ u • (hW.coord_preBrownian k).toL2 u.toNNReal
    filter_upwards [Lp.coeFn_add (C i k • (hW.coord_preBrownian k).toL2 t.toNNReal) I_L2,
      Lp.coeFn_smul (C i k) ((hW.coord_preBrownian k).toL2 t.toNNReal),
      (hW.coord_preBrownian k).coeFn_toL2 t.toNNReal,
      intervalIntegral_smul_toL2_ae_eq (hW.coord_isBrownianReal k) hψ_cont t.toNNReal]
      with ω hω_add hω_smul hω_B hω_int
    rw [hω_add, Pi.add_apply, hω_smul, Pi.smul_apply, smul_eq_mul, hω_B, hω_int]
    simp only [Real.coe_toNNReal t ht]
    congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le ht] at hu
    simp [ψ, Real.coe_toNNReal u hu.1]
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  rw [sdeLinearFluct_eq_duhamel A C hW.init_zero hW.continuous_path x ht ω, PiLp.add_apply]
  have hproj : (∫ s in (0 : ℝ)..t,
      Matrix.toEuclideanLin (A * NormedSpace.exp ((t - s) • A) * C) (W s ω)) i =
      ∫ s in (0 : ℝ)..t,
        (Matrix.toEuclideanLin (A * NormedSpace.exp ((t - s) • A) * C) (W s ω)) i := by
    let P_i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    have hcont_s : Continuous (fun s : ℝ ↦
        Matrix.toEuclideanLin (A * NormedSpace.exp ((t - s) • A) * C) (W s ω)) := by
      have hexp : Continuous (fun s : ℝ ↦ NormedSpace.exp ((t - s) • A)) :=
        (continuous_matrixExp_smul_mat A).comp (continuous_const.sub continuous_id)
      exact continuous_toEuclideanLin_comp
        (continuous_matrix_mul (continuous_matrix_mul continuous_const hexp) continuous_const)
        (hW.continuous_path ω)
    exact (P_i.intervalIntegral_comp_comm (hcont_s.intervalIntegrable 0 t)).symm
  rw [hproj]
  have hterm1 : (Matrix.toEuclideanLin C (W t ω)) i = ∑ k : Fin m, C i k * W t ω k := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hterm2 : (∫ s in (0 : ℝ)..t,
      (Matrix.toEuclideanLin (A * NormedSpace.exp ((t - s) • A) * C) (W s ω)) i) =
      ∑ k : Fin m, ∫ s in (0 : ℝ)..t,
        (A * NormedSpace.exp ((t - s) • A) * C) i k * W s ω k := by
    have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin m)),
        IntervalIntegrable (fun s ↦
          (A * NormedSpace.exp ((t - s) • A) * C) i k * W s ω k) volume 0 t := by
      intro k _
      have hexp : Continuous (fun s : ℝ ↦ NormedSpace.exp ((t - s) • A)) :=
        (continuous_matrixExp_smul_mat A).comp (continuous_const.sub continuous_id)
      have hW_k : Continuous (fun s : ℝ ↦ W s ω k) :=
        (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) k).comp (hW.continuous_path ω)
      exact ((continuous_matrix_mul (continuous_matrix_mul continuous_const hexp)
        continuous_const).matrix_elem i k |>.mul hW_k).intervalIntegrable 0 t
    rw [← intervalIntegral.integral_finsetSum hint_k]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_assoc]
  rw [hterm1, hterm2, ← Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl fun k _ ↦ hω k).symm

/-- Each coordinate `ω ↦ sdeLinearFluct A C W x t ω i` belongs to `L²(P)` for $0 \le t$. -/
theorem memLp_sdeLinearFluct_coord {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)} (hW : IsStandardBrownianVec W P)
    (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    MemLp (fun ω ↦ sdeLinearFluct A C W x t ω i) 2 P := by
  have hsum : MemLp (fun ω ↦ ∑ k : Fin m,
      (hW.coord_preBrownian k).wienerIntegralL2 t.toNNReal (sdeKernelLp A C i k t t.toNNReal) ω)
      2 P :=
    memLp_finsetSum Finset.univ fun k _ ↦ Lp.memLp _
  exact hsum.ae_eq (sdeLinearFluct_coord_ae_eq_sum_wienerIntegralL2 hW A C x ht
    (by simp [Real.coe_toNNReal t ht]) i).symm

/-- Every coordinate of the linear SDE fluctuation $\tilde{\mathbf{y}}(t)$ has mean zero:
`∫ ω, sdeLinearFluct A C W x t ω i ∂P = 0`. -/
theorem integral_sdeLinearFluct_coord_eq_zero {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)} (hW : IsStandardBrownianVec W P)
    (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    ∫ ω, sdeLinearFluct A C W x t ω i ∂P = 0 := by
  have := hW.isProbabilityMeasure
  have hae := sdeLinearFluct_coord_ae_eq_sum_wienerIntegralL2 hW A C x ht
    (by simp [Real.coe_toNNReal t ht] : t ≤ (t.toNNReal : ℝ)) i
  rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun k _ ↦
    (Lp.memLp _).integrable one_le_two]
  exact Finset.sum_eq_zero fun k _ ↦
    (hW.coord_preBrownian k).integral_wienerIntegralL2_eq_zero t.toNNReal _

private lemma dense_span_indicatorConstLp_Ioc_local (T : ℝ≥0) :
    (Submodule.span ℝ {g : Lp ℝ 2 (timeMeasure T) | ∃ a b : ℝ≥0,
      g = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc
        (measure_ne_top _ _) 1}).topologicalClosure = ⊤ := by
  let S : Set (Set ℝ≥0) := insert {0} {s | ∃ a b : ℝ≥0, s = Ioc a b}
  have hgen : NNReal.measurableSpace = MeasurableSpace.generateFrom S := by
    apply le_antisymm
    · rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Ioc_le ℝ≥0]
      apply MeasurableSpace.generateFrom_le
      rintro s ⟨a, b, _, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨a, b, rfl⟩)
    · apply MeasurableSpace.generateFrom_le
      rintro s (rfl | ⟨a, b, rfl⟩)
      · exact measurableSet_singleton 0
      · exact measurableSet_Ioc
  have hpi : IsPiSystem S := by
    rintro u (rfl | ⟨a, b, rfl⟩) v (rfl | ⟨c, d, rfl⟩) hne
    · exact Or.inl (inter_self {0})
    · obtain ⟨x, hx0, hx⟩ := hne
      simp [mem_singleton_iff.mp hx0] at hx
    · obtain ⟨x, hx, hx0⟩ := hne
      simp [mem_singleton_iff.mp hx0] at hx
    · exact Or.inr ⟨max a c, min b d, Ioc_inter_Ioc⟩
  have hcover : IsCountablySpanning S := by
    refine ⟨fun n ↦ match n with | 0 => {0} | m + 1 => Ioc 0 (m + 1), ?_, ?_⟩
    · rintro (_ | m)
      · exact Or.inl rfl
      · exact Or.inr ⟨0, m + 1, rfl⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hx : x = 0
      · exact ⟨0, hx⟩
      · obtain ⟨m, hm⟩ := exists_nat_ge x
        refine ⟨m + 1, pos_iff_ne_zero.mpr hx, hm.trans ?_⟩
        exact_mod_cast Nat.le_succ m
  have hfin : ∀ s ∈ S, timeMeasure T s ≠ ∞ := fun s _ ↦ measure_ne_top _ _
  have hd := TauCeti.topologicalClosure_span_indicatorConstLp_eq_top_of_isPiSystem
    hgen hpi hcover hfin
  apply top_unique
  rw [← hd]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro g ⟨s, hs, rfl⟩
  rcases hs with rfl | ⟨a, b, rfl⟩
  · have hz : indicatorConstLp (μ := timeMeasure T) 2 (s := {0})
        (measurableSet_singleton 0) (hfin {0} (Or.inl rfl)) (1 : ℝ) = 0 := by
      apply norm_eq_zero.mp
      simp [norm_indicatorConstLp, measureReal_def]
    rw [hz]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨a, b, rfl⟩

private lemma inner_toL2_coord_ne_eq_zero {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {k₁ k₂ : Fin d} (hk : k₁ ≠ k₂) (a₁ a₂ : ℝ≥0) :
    ⟪(hW.coord_preBrownian k₁).toL2 a₁, (hW.coord_preBrownian k₂).toL2 a₂⟫_ℝ = 0 := by
  have := hW.isProbabilityMeasure
  have hind_proc : IndepFun (fun ω (t : ℝ≥0) ↦ W t ω k₁) (fun ω (t : ℝ≥0) ↦ W t ω k₂) P :=
    hW.coord_indep.indepFun hk
  have hind_eval : IndepFun (fun ω ↦ W a₁ ω k₁) (fun ω ↦ W a₂ ω k₂) P :=
    hind_proc.comp (measurable_pi_apply a₁) (measurable_pi_apply a₂)
  have hmem1 := ((hW.coord_preBrownian k₁).hasLaw_eval a₁).memLp (memLp_id_gaussianReal 2)
  have hmem2 := ((hW.coord_preBrownian k₂).hasLaw_eval a₂).memLp (memLp_id_gaussianReal 2)
  have hcov : cov[fun ω ↦ W a₁ ω k₁, fun ω ↦ W a₂ ω k₂; P] = 0 :=
    hind_eval.covariance_eq_zero hmem1 hmem2
  have hcov_eq := covariance_eq_sub hmem1 hmem2
  rw [(hW.coord_preBrownian k₁).integral_eval, (hW.coord_preBrownian k₂).integral_eval,
    mul_zero, sub_zero] at hcov_eq
  rw [L2.inner_def]
  have hint_eq : ∫ ω, ⟪(hW.coord_preBrownian k₁).toL2 a₁ ω,
      (hW.coord_preBrownian k₂).toL2 a₂ ω⟫_ℝ ∂P =
      ∫ ω, W a₁ ω k₁ * W a₂ ω k₂ ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [(hW.coord_preBrownian k₁).coeFn_toL2 a₁,
      (hW.coord_preBrownian k₂).coeFn_toL2 a₂] with ω h1 h2
    simp [h1, h2, RCLike.inner_apply, mul_comm]
  rw [hint_eq]
  change ∫ ω, ((fun ω ↦ W a₁ ω k₁) * (fun ω ↦ W a₂ ω k₂)) ω ∂P = 0
  rw [← hcov_eq, hcov]

private lemma clm_eq_zero_of_dense_span {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (hd : (Submodule.span ℝ S).topologicalClosure = ⊤)
    (Φ : E →L[ℝ] ℝ) (hS : ∀ s ∈ S, Φ s = 0) (x : E) : Φ x = 0 := by
  have hspan : ∀ y ∈ Submodule.span ℝ S, Φ y = 0 := fun y hy ↦
    Submodule.span_induction hS (map_zero Φ)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun r _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hy
  have hsub : ((Submodule.span ℝ S : Submodule ℝ E) : Set E) ⊆ Φ ⁻¹' {0} := fun y hy ↦ hspan y hy
  have hcl : closure ((Submodule.span ℝ S : Submodule ℝ E) : Set E) ⊆ Φ ⁻¹' {0} :=
    closure_minimal hsub (isClosed_singleton.preimage Φ.continuous)
  have huniv : closure ((Submodule.span ℝ S : Submodule ℝ E) : Set E) = Set.univ := by
    rw [← Submodule.topologicalClosure_coe, hd, Submodule.top_coe]
  rw [huniv] at hcl
  exact hcl (Set.mem_univ x)

/-- Cross-coordinate orthogonality of deterministic Wiener integrals for distinct coordinates
`k₁ ≠ k₂` of a standard Brownian motion `W`: `cov[I^{(k₁)}_T(f₁), I^{(k₂)}_T(f₂); P] = 0`. -/
theorem covariance_wienerIntegralL2_coord_ne_eq_zero {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (T : ℝ≥0) {k₁ k₂ : Fin d} (hk : k₁ ≠ k₂) (f₁ f₂ : Lp ℝ 2 (timeMeasure T)) :
    cov[(hW.coord_preBrownian k₁).wienerIntegralL2 T f₁,
      (hW.coord_preBrownian k₂).wienerIntegralL2 T f₂; P] = 0 := by
  have := hW.isProbabilityMeasure
  let I₁ := (hW.coord_preBrownian k₁).wienerIntegralL2 T
  let I₂ := (hW.coord_preBrownian k₂).wienerIntegralL2 T
  have hinner_ind : ∀ a₁ b₁ a₂ b₂ : ℝ≥0,
      ⟪I₁ (indicatorConstLp 2 (s := Ioc a₁ b₁) measurableSet_Ioc (measure_ne_top _ _) 1),
        I₂ (indicatorConstLp 2 (s := Ioc a₂ b₂) measurableSet_Ioc (measure_ne_top _ _) 1)⟫_ℝ =
        0 := by
    intro a₁ b₁ a₂ b₂
    simp only [I₁, I₂, IsPreBrownianReal.wienerIntegralL2_indicatorConstLp_Ioc]
    split_ifs <;> simp [inner_sub_left, inner_sub_right, inner_toL2_coord_ne_eq_zero hW hk]
  let S_gen : Set (Lp ℝ 2 (timeMeasure T)) :=
    {g | ∃ a b : ℝ≥0, g = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc
      (measure_ne_top _ _) 1}
  have hinner_ind_right : ∀ a₁ b₁ : ℝ≥0, ∀ g₂ : Lp ℝ 2 (timeMeasure T),
      ⟪I₁ (indicatorConstLp 2 (s := Ioc a₁ b₁) measurableSet_Ioc (measure_ne_top _ _) 1),
        I₂ g₂⟫_ℝ = 0 := by
    intro a₁ b₁ g₂
    let Φ : Lp ℝ 2 (timeMeasure T) →L[ℝ] ℝ :=
      (innerSL ℝ (I₁ (indicatorConstLp 2 (s := Ioc a₁ b₁) measurableSet_Ioc
        (measure_ne_top _ _) 1))).comp I₂.toContinuousLinearMap
    refine clm_eq_zero_of_dense_span S_gen (dense_span_indicatorConstLp_Ioc_local T) Φ ?_ g₂
    rintro _ ⟨a₂, b₂, rfl⟩
    exact hinner_ind a₁ b₁ a₂ b₂
  have hinner : ⟪I₁ f₁, I₂ f₂⟫_ℝ = 0 := by
    let Ψ : Lp ℝ 2 (timeMeasure T) →L[ℝ] ℝ :=
      (innerSL ℝ (I₂ f₂)).comp I₁.toContinuousLinearMap
    rw [real_inner_comm]
    refine clm_eq_zero_of_dense_span S_gen (dense_span_indicatorConstLp_Ioc_local T) Ψ ?_ f₁
    rintro _ ⟨a₁, b₁, rfl⟩
    simpa [Ψ, real_inner_comm] using hinner_ind_right a₁ b₁ f₂
  rw [covariance_eq_sub (Lp.memLp (I₁ f₁)) (Lp.memLp (I₂ f₂)),
    (hW.coord_preBrownian k₁).integral_wienerIntegralL2_eq_zero,
    (hW.coord_preBrownian k₂).integral_wienerIntegralL2_eq_zero, mul_zero, sub_zero, ← hinner,
    L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp [RCLike.inner_apply, mul_comm]

private lemma integral_timeMeasure_eq_intervalIntegral' (T : ℝ≥0) (f : ℝ → ℝ) :
    ∫ s, f (s : ℝ) ∂timeMeasure T = ∫ u in (0 : ℝ)..T, f u := by
  have hmap :
      (timeMeasure T).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) T) := by
    rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
      Measure.restrict_restrict measurableSet_Ici,
      inter_eq_right.mpr fun u (hu : u ∈ Ioc (0 : ℝ) T) ↦ mem_Ici.mpr hu.1.le]
  by_cases hint : IntegrableOn f (Ioc (0 : ℝ) T) volume
  · rw [intervalIntegral.integral_of_le T.coe_nonneg, ← hmap,
      integral_map NNReal.continuous_coe.measurable.aemeasurable
        (by rw [hmap]; exact hint.aestronglyMeasurable)]
  · have hnot_dom : ¬ Integrable (fun s : ℝ≥0 ↦ f (s : ℝ)) (timeMeasure T) := fun h ↦
      hint (by rw [IntegrableOn, ← hmap]
               exact (NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff).mpr h)
    rw [intervalIntegral.integral_of_le T.coe_nonneg, integral_undef hnot_dom, integral_undef hint]

/-- **Exact entrywise covariance of the linear SDE fluctuation**: for any $t_1, t_2 \ge 0$ and
$i, j \in \mathrm{Fin}\,d$,
$\mathbb{E}[\tilde{y}_i(t_1)\tilde{y}_j(t_2)] = \int_0^{\min(t_1,t_2)}
(e^{(t_1 - s)\mathbf{A}}\mathbf{C}\mathbf{C}^T e^{(t_2 - s)\mathbf{A}^T})_{i j}\,ds$. -/
theorem integral_sdeLinearFluct_coord_mul {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (i j : Fin d) :
    ∫ ω, sdeLinearFluct A C W x t₁ ω i * sdeLinearFluct A C W x t₂ ω j ∂P =
      ∫ s in (0 : ℝ)..min t₁ t₂,
        (NormedSpace.exp ((t₁ - s) • A) * C * Cᵀ * NormedSpace.exp ((t₂ - s) • Aᵀ)) i j := by
  have := hW.isProbabilityMeasure
  let T : ℝ≥0 := max t₁.toNNReal t₂.toNNReal
  have ht₁T : t₁ ≤ (T : ℝ) := by
    rw [← Real.coe_toNNReal t₁ ht₁]; exact NNReal.coe_le_coe.mpr (le_max_left _ _)
  have ht₂T : t₂ ≤ (T : ℝ) := by
    rw [← Real.coe_toNNReal t₂ ht₂]; exact NNReal.coe_le_coe.mpr (le_max_right _ _)
  let F₁ : Fin m → Lp ℝ 2 P := fun k ↦
    (hW.coord_preBrownian k).wienerIntegralL2 T (sdeKernelLp A C i k t₁ T)
  let F₂ : Fin m → Lp ℝ 2 P := fun l ↦
    (hW.coord_preBrownian l).wienerIntegralL2 T (sdeKernelLp A C j l t₂ T)
  have hae1 := sdeLinearFluct_coord_ae_eq_sum_wienerIntegralL2 hW A C x ht₁ ht₁T i
  have hae2 := sdeLinearFluct_coord_ae_eq_sum_wienerIntegralL2 hW A C x ht₂ ht₂T j
  have hprod_ae :
      (fun ω ↦ sdeLinearFluct A C W x t₁ ω i * sdeLinearFluct A C W x t₂ ω j) =ᵐ[P]
        fun ω ↦ (∑ k : Fin m, F₁ k ω) * (∑ l : Fin m, F₂ l ω) := by
    filter_upwards [hae1, hae2] with ω h1 h2; rw [h1, h2]
  have hcov_eq :
      ∫ ω, sdeLinearFluct A C W x t₁ ω i * sdeLinearFluct A C W x t₂ ω j ∂P =
        cov[fun ω ↦ ∑ k : Fin m, F₁ k ω, fun ω ↦ ∑ l : Fin m, F₂ l ω; P] := by
    have hm1 : MemLp (fun ω ↦ ∑ k : Fin m, F₁ k ω) 2 P :=
      memLp_finsetSum Finset.univ fun k _ ↦ Lp.memLp _
    have hm2 : MemLp (fun ω ↦ ∑ l : Fin m, F₂ l ω) 2 P :=
      memLp_finsetSum Finset.univ fun l _ ↦ Lp.memLp _
    have hmean1 : ∫ ω, (∑ k : Fin m, F₁ k ω) ∂P = 0 := by
      rw [integral_finsetSum Finset.univ fun k _ ↦ (Lp.memLp _).integrable one_le_two]
      exact Finset.sum_eq_zero fun k _ ↦
        (hW.coord_preBrownian k).integral_wienerIntegralL2_eq_zero T _
    have hmean2 : ∫ ω, (∑ l : Fin m, F₂ l ω) ∂P = 0 := by
      rw [integral_finsetSum Finset.univ fun l _ ↦ (Lp.memLp _).integrable one_le_two]
      exact Finset.sum_eq_zero fun l _ ↦
        (hW.coord_preBrownian l).integral_wienerIntegralL2_eq_zero T _
    rw [integral_congr_ae hprod_ae]
    change ∫ ω, ((fun ω ↦ ∑ k : Fin m, F₁ k ω) * (fun ω ↦ ∑ l : Fin m, F₂ l ω)) ω ∂P = _
    rw [covariance_eq_sub hm1 hm2, hmean1, hmean2, mul_zero, sub_zero]
  have hcov_sum :
      cov[fun ω ↦ ∑ k : Fin m, F₁ k ω, fun ω ↦ ∑ l : Fin m, F₂ l ω; P] =
        ∑ k : Fin m, ⟪sdeKernelLp A C i k t₁ T, sdeKernelLp A C j k t₂ T⟫_ℝ := by
    have hsum_fn1 : (fun ω ↦ ∑ k : Fin m, F₁ k ω) = ∑ k : Fin m, ⇑(F₁ k) := by ext ω; simp
    have hsum_fn2 : (fun ω ↦ ∑ l : Fin m, F₂ l ω) = ∑ l : Fin m, ⇑(F₂ l) := by ext ω; simp
    rw [hsum_fn1, hsum_fn2, covariance_sum_sum (fun k ↦ Lp.memLp _) (fun l ↦ Lp.memLp _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · exact (hW.coord_preBrownian k).covariance_wienerIntegralL2 T _ _
    · intro l _ hlk
      exact covariance_wienerIntegralL2_coord_ne_eq_zero hW T hlk.symm _ _
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hinner_k : ∀ k : Fin m,
      ⟪sdeKernelLp A C i k t₁ T, sdeKernelLp A C j k t₂ T⟫_ℝ =
        ∫ s in (0 : ℝ)..min t₁ t₂,
          sdeLinearKernel A C t₁ s i k * sdeLinearKernel A C t₂ s j k := by
    intro k
    have hae : (fun s ↦ ⟪sdeKernelLp A C i k t₁ T s, sdeKernelLp A C j k t₂ T s⟫_ℝ) =ᵐ[
        timeMeasure T]
        (Ioc 0 (min t₁.toNNReal t₂.toNNReal)).indicator
          (fun s : ℝ≥0 ↦ sdeLinearKernel A C t₁ (s : ℝ) i k *
            sdeLinearKernel A C t₂ (s : ℝ) j k) := by
      filter_upwards [sdeKernelLp_coeFn A C i k t₁ T, sdeKernelLp_coeFn A C j k t₂ T] with s h1 h2
      rw [RCLike.inner_apply, conj_trivial, h1, h2]
      by_cases hs : s ∈ Ioc 0 (min t₁.toNNReal t₂.toNNReal)
      · have hs1 : s ∈ Ioc 0 t₁.toNNReal := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
        have hs2 : s ∈ Ioc 0 t₂.toNNReal := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
        simp only [Set.indicator_of_mem hs, Set.indicator_of_mem hs1, Set.indicator_of_mem hs2,
          mul_comm]
      · have hs_not : ¬(s ∈ Ioc 0 t₁.toNNReal ∧ s ∈ Ioc 0 t₂.toNNReal) := fun ⟨h1', h2'⟩ ↦
          hs ⟨h1'.1, le_min h1'.2 h2'.2⟩
        simp only [Set.indicator_of_notMem hs]
        by_cases h1' : s ∈ Ioc 0 t₁.toNNReal
        · have h2' : s ∉ Ioc 0 t₂.toNNReal := fun h2' ↦ hs_not ⟨h1', h2'⟩
          simp [h2']
        · simp [h1']
    rw [L2.inner_def, integral_congr_ae hae, integral_indicator measurableSet_Ioc,
      timeMeasure_restrict, min_eq_left (le_trans (min_le_left _ _) (le_max_left _ _)),
      integral_timeMeasure_eq_intervalIntegral' (min t₁.toNNReal t₂.toNNReal)
        (fun s : ℝ ↦ sdeLinearKernel A C t₁ s i k * sdeLinearKernel A C t₂ s j k)]
    have hmin_coe : ((min t₁.toNNReal t₂.toNNReal : ℝ≥0) : ℝ) = min t₁ t₂ := by
      rw [NNReal.coe_min, Real.coe_toNNReal t₁ ht₁, Real.coe_toNNReal t₂ ht₂]
    rw [hmin_coe]
  have hint_mat :
      (∑ k : Fin m, ∫ s in (0 : ℝ)..min t₁ t₂,
          sdeLinearKernel A C t₁ s i k * sdeLinearKernel A C t₂ s j k) =
        ∫ s in (0 : ℝ)..min t₁ t₂,
          (NormedSpace.exp ((t₁ - s) • A) * C * Cᵀ * NormedSpace.exp ((t₂ - s) • Aᵀ)) i j := by
    have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin m)),
        IntervalIntegrable (fun s ↦
          sdeLinearKernel A C t₁ s i k * sdeLinearKernel A C t₂ s j k) volume 0 (min t₁ t₂) :=
      fun k _ ↦ ((continuous_sdeLinearKernel_entry A C t₁ i k).mul
        (continuous_sdeLinearKernel_entry A C t₂ j k)).intervalIntegrable 0 (min t₁ t₂)
    rw [← intervalIntegral.integral_finsetSum hint_k]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hexpT : NormedSpace.exp ((t₂ - s) • Aᵀ) = (NormedSpace.exp ((t₂ - s) • A))ᵀ := by
      rw [← Matrix.exp_transpose, Matrix.transpose_smul]
    rw [hexpT]
    simp only [sdeLinearKernel_apply, Matrix.mul_assoc]
    have hmulT :
        ((NormedSpace.exp ((t₁ - s) • A) * (C * (Cᵀ * (NormedSpace.exp ((t₂ - s) • A))ᵀ)))) i j =
          ((NormedSpace.exp ((t₁ - s) • A) * C) *
            (NormedSpace.exp ((t₂ - s) • A) * C)ᵀ) i j := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hmulT, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.transpose_apply]
  rw [hcov_eq, hcov_sum]
  simp_rw [hinner_k]
  exact hint_mat

/-- **Vector inner-product trace covariance (`main.tex` Eq. l. 371)**: for all $t_1, t_2 \ge 0$,
$\mathbb{E}[\tilde{\mathbf{y}}(t_1)^T \tilde{\mathbf{y}}(t_2)] = \int_0^{\min(t_1, t_2)}
\mathrm{tr}\!\left(e^{(t_1 - s)\mathbf{A}} \mathbf{C}\mathbf{C}^T
e^{(t_2 - s)\mathbf{A}^T}\right) ds$. -/
theorem integral_sdeLinearFluct_dotProduct_eq_trace {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    ∫ ω, dotProduct (sdeLinearFluct A C W x t₁ ω) (sdeLinearFluct A C W x t₂ ω) ∂P =
      ∫ s in (0 : ℝ)..min t₁ t₂, Matrix.trace
        (NormedSpace.exp ((t₁ - s) • A) * C * Cᵀ * NormedSpace.exp ((t₂ - s) • Aᵀ)) := by
  have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun ω ↦
        sdeLinearFluct A C W x t₁ ω i * sdeLinearFluct A C W x t₂ ω i) P :=
    fun i _ ↦ (memLp_sdeLinearFluct_coord hW A C x ht₁ i).integrable_mul
      (memLp_sdeLinearFluct_coord hW A C x ht₂ i)
  have hdot : (fun ω ↦ dotProduct (sdeLinearFluct A C W x t₁ ω) (sdeLinearFluct A C W x t₂ ω)) =
      fun ω ↦ ∑ i : Fin d, sdeLinearFluct A C W x t₁ ω i * sdeLinearFluct A C W x t₂ ω i :=
    funext fun _ ↦ rfl
  rw [hdot, integral_finsetSum Finset.univ hint_i]
  simp_rw [integral_sdeLinearFluct_coord_mul hW A C x ht₁ ht₂]
  have hint_s : ∀ i ∈ (Finset.univ : Finset (Fin d)), IntervalIntegrable (fun s ↦
      (NormedSpace.exp ((t₁ - s) • A) * C * Cᵀ * NormedSpace.exp ((t₂ - s) • Aᵀ)) i i)
      volume 0 (min t₁ t₂) := by
    intro i _
    have hexp1 : Continuous (fun s : ℝ ↦ NormedSpace.exp ((t₁ - s) • A)) :=
      (continuous_matrixExp_smul_mat A).comp (continuous_const.sub continuous_id)
    have hexp2 : Continuous (fun s : ℝ ↦ NormedSpace.exp ((t₂ - s) • Aᵀ)) :=
      (continuous_matrixExp_smul_mat Aᵀ).comp (continuous_const.sub continuous_id)
    exact (continuous_matrix_mul
      (continuous_matrix_mul (continuous_matrix_mul hexp1 continuous_const) continuous_const)
      hexp2).matrix_elem i i |>.intervalIntegrable 0 (min t₁ t₂)
  rw [← intervalIntegral.integral_finsetSum hint_s]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [Matrix.trace, Matrix.diag_apply]

/-- Euclidean inner-product version of `integral_sdeLinearFluct_dotProduct_eq_trace`. -/
theorem integral_sdeLinearFluct_inner_eq_trace {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    ∫ ω, ⟪sdeLinearFluct A C W x t₁ ω, sdeLinearFluct A C W x t₂ ω⟫_ℝ ∂P =
      ∫ s in (0 : ℝ)..min t₁ t₂, Matrix.trace
        (NormedSpace.exp ((t₁ - s) • A) * C * Cᵀ * NormedSpace.exp ((t₂ - s) • Aᵀ)) := by
  have hinner : ∀ ω : Ω, ⟪sdeLinearFluct A C W x t₁ ω, sdeLinearFluct A C W x t₂ ω⟫_ℝ =
      dotProduct (sdeLinearFluct A C W x t₁ ω) (sdeLinearFluct A C W x t₂ ω) := fun ω ↦ by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  simp_rw [hinner]
  exact integral_sdeLinearFluct_dotProduct_eq_trace hW A C x ht₁ ht₂

end WienerBridgeAndTraceCovariance

end Papers.arxiv_2607_25950
