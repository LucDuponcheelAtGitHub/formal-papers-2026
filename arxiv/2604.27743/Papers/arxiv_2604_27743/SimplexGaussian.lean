module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Domb,
   "Why Self-Supervised Encoders Want to Be Normal", arXiv:2604.27743 (v2),
   https://arxiv.org/abs/2604.27743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import PaperLib.Analysis.Bochner.CramerWold
public import PaperLib.InformationTheory.Entropy.Differential

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Dirichlet-to-Gaussian Chain, Differential Entropies, and SIGReg (`arXiv:2604.27743`)

Formalization of Section 5 (Sections 5.3–5.4 and Table 1) of Yuval Domb,
*Why Self-Supervised Encoders Want to Be Normal* (`arXiv:2604.27743v2`), verified under standard
Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers. Appendix A (covering
numbers, effective dimension, and the scalar Gaussian Hellinger bound) lives in the companion leaf
`Papers.arxiv_2604_27743.MetricCovering`.

## Main declarations

- **Dirichlet-to-Gaussian chain (Section 5.3)**:
  - `map_pi_expMeasure_half_dirichletNormalize`: normalizing $K$ i.i.d. $\mathrm{Exp}(1/2)$
    variables yields the flat Dirichlet distribution $\mathrm{Dir}(1, \dots, 1)$.
  - `map_gaussianReal_prod_sq_add_sq` and `map_gaussianReal_prod_sq_add_sq_eq_chiSquared`:
    for $(Z_1, Z_2) \sim \mathcal{N}(0,1) \otimes \mathcal{N}(0,1)$,
    $Z_1^2 + Z_2^2 \sim \chi^2(2) = \mathrm{Exp}(1/2)$.
  - `gaussianPower`, `gaussianToSimplex`, `map_pi_gaussianPair_gaussianPower`, and
    `map_pi_gaussianPair_gaussianToSimplex`: composite $2K$-dimensional Gaussian-to-simplex map
    pushing $2K$ i.i.d. $\mathcal{N}(0,1)$ coordinates to $\mathrm{Dir}(1, \dots, 1)$.
- **Differential entropies and Table 1 overheads**:
  - `diffEntropy_gaussianReal_zero_one`, `diffEntropy_expMeasure_half`,
    `diffEntropy_uniformMeasure_two_pi`, `relDiffEntropy_pi_expMeasure_half`,
    `relDiffEntropy_pi_gaussianReal_zero_one`, and `relDiffEntropy_stdGaussian_fin`: exact
    canonical `InformationTheory.diffEntropy` and `InformationTheory.relDiffEntropy` evaluations.
  - `expHalfEntropy`, `isotropicGaussianEntropy`, `scaleEntropyOverhead`, `phaseEntropyOverhead`,
    `totalGaussianOverhead`, their identifications with canonical differential entropy, Gaussian
    maximum-entropy upper bounds for $\mathrm{Gamma}(K, 1)$ and $\chi^2(2K)$ scale variables
    (`scaleEntropyOverhead_eq_diffEntropy_gaussianReal`,
    `diffEntropy_gammaMeasure_one_le_scaleEntropyOverhead`,
    `diffEntropy_chiSquaredMeasure_two_mul`, `diffEntropy_chiSquaredMeasure_two_mul_le`,
    `diffEntropy_gammaMeasure_add_phase_le_totalGaussianOverhead`), and asymptotic vanishing
    `tendsto_scaleEntropyOverhead_div_atTop`.
- **Phase invariance, Cramér–Wold characterization, and SIGReg (Section 5.4)**:
  - `rotatePlane`, `phaseRotate`, `gaussianPower_phaseRotate`, `gaussianToSimplex_phaseRotate`:
    $SO(2)^K$ action and invariance of the squared radii and simplex projection.
  - `eq_stdGaussian_iff_forall_unit_directionalMarginal`: Cramér–Wold characterization of the
    isotropic standard Gaussian via unit-direction 1D marginals.
  - `sigregLoss`, `sigregLoss_nonneg`, `sigregLoss_eq_zero_iff`: empirical SIGReg objective.

## Source correspondence

- `main.tex`:
  - Section 5.3 (`\label{sec:simplex_to_euclidean}`, `\eqref{eq:exp_construction}`,
    `\eqref{eq:gaussian_exp}`, Table 1 `\label{tab:param}`, lines 1529–1592).
  - Section 5.4 (`\label{sec:sig_connection}`, `\eqref{eq:sigreg}`, lines 1638–1732).

## Formalization Notes

None in Section 5.
-/

public section

namespace Papers.arxiv_2604_27743

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal ENNReal RealInnerProductSpace

/-! ### Section 5.3: Exact Distributional Dirichlet-to-Gaussian Chain -/

/-- The exponential distribution $\mathrm{Exp}(1/2)$ is the pushforward of $\mathrm{Gamma}(1, 1)$
under scaling by $2$. -/
private theorem expMeasure_half_eq_map_gammaMeasure_one :
    expMeasure (1 / 2 : ℝ) = (gammaMeasure 1 1).map (2 * ·) := by
  have h1 : expMeasure (1 / 2 : ℝ) = chiSquaredMeasure 2 := chiSquaredMeasure_two.symm
  have h2 : chiSquaredMeasure 2 = gammaMeasure (2 / 2) (1 / 2) :=
    chiSquaredMeasure_eq_gammaMeasure (by norm_num)
  have h3 : (gammaMeasure 1 1).map (2 * ·) = gammaMeasure 1 (1 / 2) :=
    gammaMeasure_map_const_mul (by norm_num)
  rw [h1, h2, h3]
  norm_num

/-- Step 1 of the Dirichlet-to-Gaussian chain: normalizing $K$ i.i.d. $\mathrm{Exp}(1/2)$ random
variables via `TauCeti.Probability.dirichletNormalize` produces the flat Dirichlet distribution
$\mathrm{Dir}(1, \dots, 1)$. -/
theorem map_pi_expMeasure_half_dirichletNormalize {K : ℕ} (hK : 0 < K) :
    (Measure.pi fun _ : Fin K ↦ expMeasure (1 / 2 : ℝ)).map dirichletNormalize =
      dirichletMeasure (fun _ : Fin K ↦ (1 : ℝ)) := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  have hpi :
      (Measure.pi fun _ : Fin K ↦ expMeasure (1 / 2 : ℝ)) =
        (Measure.pi fun _ : Fin K ↦ gammaMeasure 1 1).map (fun x i ↦ 2 * x i) := by
    have hmul : ∀ _ : Fin K, AEMeasurable (fun x : ℝ ↦ 2 * x) (gammaMeasure 1 1) :=
      fun _ ↦ (measurable_const.mul measurable_id).aemeasurable
    have hfun : (fun _ : Fin K ↦ expMeasure (1 / 2 : ℝ)) =
        fun _ : Fin K ↦ (gammaMeasure 1 1).map (fun x : ℝ ↦ 2 * x) :=
      funext fun _ ↦ expMeasure_half_eq_map_gammaMeasure_one
    rw [hfun, ← Measure.pi_map_pi hmul]
  have hscale : Measurable (fun (x : Fin K → ℝ) i ↦ 2 * x i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)
  rw [hpi, Measure.map_map measurable_dirichletNormalize hscale]
  have hcomp : dirichletNormalize ∘ (fun (x : Fin K → ℝ) i ↦ 2 * x i) = dirichletNormalize := by
    funext x
    exact dirichletNormalize_const_mul two_ne_zero x
  rw [hcomp, ← dirichletMeasure_of_pos (a := fun _ : Fin K ↦ (1 : ℝ)) (fun _ ↦ one_pos)]

/-- Step 2 of the Dirichlet-to-Gaussian chain in chi-squared form: the sum of squares of two
independent standard normal random variables follows $\chi^2(2)$. -/
theorem map_gaussianReal_prod_sq_add_sq_eq_chiSquared :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) =
      chiSquaredMeasure 2 := by
  have hsq : Measurable (fun x : ℝ ↦ x ^ 2) := measurable_id.pow_const 2
  have hadd : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  have hcomp :
      (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) =
        (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ Prod.map (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ x ^ 2) :=
    rfl
  rw [hcomp, ← Measure.map_map hadd (hsq.prodMap hsq), ← Measure.map_prod_map _ _ hsq hsq,
    gaussianReal_map_sq]
  change (chiSquaredMeasure 1) ∗ (chiSquaredMeasure 1) = chiSquaredMeasure 2
  rw [chiSquaredMeasure_conv_chiSquaredMeasure zero_le_one zero_le_one]
  norm_num

/-- Step 2 of the Dirichlet-to-Gaussian chain: the sum of squares of two independent standard
normal random variables follows $\mathrm{Exp}(1/2)$. -/
theorem map_gaussianReal_prod_sq_add_sq :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) =
      expMeasure (1 / 2 : ℝ) := by
  rw [map_gaussianReal_prod_sq_add_sq_eq_chiSquared, chiSquaredMeasure_two]

/-- Squared Euclidean radius $X_k = Z_{k,1}^2 + Z_{k,2}^2$ of the $k$-th Gaussian pair
$(Z_{k,1}, Z_{k,2})$. -/
def gaussianPower {K : ℕ} (z : Fin K → ℝ × ℝ) (k : Fin K) : ℝ :=
  (z k).1 ^ 2 + (z k).2 ^ 2

/-- Definitional expansion of `gaussianPower`. -/
theorem gaussianPower_def {K : ℕ} (z : Fin K → ℝ × ℝ) :
    gaussianPower z = fun k ↦ (z k).1 ^ 2 + (z k).2 ^ 2 := by
  rfl

/-- Evaluation of `gaussianPower` at coordinate `k`. -/
@[simp, grind =]
theorem gaussianPower_apply {K : ℕ} (z : Fin K → ℝ × ℝ) (k : Fin K) :
    gaussianPower z k = (z k).1 ^ 2 + (z k).2 ^ 2 := by
  rfl

/-- Nonnegativity of `gaussianPower z k`. -/
theorem gaussianPower_nonneg {K : ℕ} (z : Fin K → ℝ × ℝ) (k : Fin K) :
    0 ≤ gaussianPower z k := by
  simp only [gaussianPower_apply]
  positivity

/-- The squared radius `gaussianPower z k` vanishes if and only if `z k = (0, 0)`. -/
theorem gaussianPower_eq_zero_iff {K : ℕ} (z : Fin K → ℝ × ℝ) (k : Fin K) :
    gaussianPower z k = 0 ↔ z k = (0, 0) := by
  simp only [gaussianPower_apply, Prod.ext_iff]
  constructor
  · intro h
    have h1 : (z k).1 ^ 2 = 0 := by nlinarith [sq_nonneg (z k).1, sq_nonneg (z k).2]
    have h2 : (z k).2 ^ 2 = 0 := by nlinarith [sq_nonneg (z k).1, sq_nonneg (z k).2]
    exact ⟨sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

/-- Homogeneity of `gaussianPower` under scalar multiplication. -/
@[simp, grind =]
theorem gaussianPower_smul {K : ℕ} (c : ℝ) (z : Fin K → ℝ × ℝ) :
    gaussianPower (c • z) = (c ^ 2) • gaussianPower z := by
  ext k
  simp only [gaussianPower_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Measurability of `gaussianPower`. -/
theorem measurable_gaussianPower (K : ℕ) : Measurable (gaussianPower (K := K)) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  have hk : Measurable (fun z : Fin K → ℝ × ℝ ↦ z k) := measurable_pi_apply k
  exact (measurable_fst.comp hk).pow_const 2 |>.add ((measurable_snd.comp hk).pow_const 2)

/-- Composite Gaussian-to-simplex map $\pi : (\mathrm{Fin}\,K \to \mathbb{R} \times \mathbb{R}) \to
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,K)$ composing squared radii with
`TauCeti.Probability.dirichletNormalize`. -/
noncomputable def gaussianToSimplex {K : ℕ} (w : Fin K → ℝ × ℝ) : EuclideanSpace ℝ (Fin K) :=
  dirichletNormalize (gaussianPower w)

/-- Definitional expansion of `gaussianToSimplex`. -/
theorem gaussianToSimplex_def {K : ℕ} (w : Fin K → ℝ × ℝ) :
    gaussianToSimplex w = dirichletNormalize (gaussianPower w) := by
  rfl

/-- Evaluation of `gaussianToSimplex` at coordinate `k`. -/
@[simp, grind =]
theorem gaussianToSimplex_apply {K : ℕ} (w : Fin K → ℝ × ℝ) (k : Fin K) :
    gaussianToSimplex w k =
      ((w k).1 ^ 2 + (w k).2 ^ 2) / ∑ j : Fin K, ((w j).1 ^ 2 + (w j).2 ^ 2) := by
  simp only [gaussianToSimplex_def, dirichletNormalize_apply, gaussianPower_apply]

/-- Coordinatewise nonnegativity of `gaussianToSimplex`. -/
theorem gaussianToSimplex_nonneg {K : ℕ} (w : Fin K → ℝ × ℝ) (k : Fin K) :
    0 ≤ gaussianToSimplex w k := by
  rw [gaussianToSimplex_apply]
  exact div_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- The coordinates of `gaussianToSimplex w` sum to $1$ whenever some pair $w_k \neq (0, 0)$. -/
theorem sum_gaussianToSimplex {K : ℕ} {w : Fin K → ℝ × ℝ} (hw : ∃ k, w k ≠ (0, 0)) :
    ∑ k : Fin K, gaussianToSimplex w k = 1 := by
  rcases hw with ⟨k, hk⟩
  have hk_pos : 0 < gaussianPower w k :=
    lt_of_le_of_ne (gaussianPower_nonneg w k)
      (Ne.symm ((gaussianPower_eq_zero_iff w k).not.mpr hk))
  have hsum_pos : 0 < ∑ j : Fin K, gaussianPower w j :=
    lt_of_lt_of_le hk_pos
      (Finset.single_le_sum (fun j _ ↦ gaussianPower_nonneg w j) (Finset.mem_univ k))
  exact sum_dirichletNormalize (ne_of_gt hsum_pos)

/-- For any vector $w$ with at least one nonzero pair $w_k \neq (0, 0)$, the coordinates of
`gaussianToSimplex w` lie in the canonical standard simplex `Convexity.StdSimplex ℝ (Fin K)`. -/
theorem gaussianToSimplex_mem_stdSimplex {K : ℕ} {w : Fin K → ℝ × ℝ} (hw : ∃ k, w k ≠ (0, 0)) :
    (EuclideanSpace.equiv (Fin K) ℝ) (gaussianToSimplex w) ∈
      Set.range (fun p : Convexity.StdSimplex ℝ (Fin K) ↦ (p.weights : Fin K → ℝ)) := by
  rcases hw with ⟨k, hk⟩
  have hk_pos : 0 < gaussianPower w k :=
    lt_of_le_of_ne (gaussianPower_nonneg w k)
      (Ne.symm ((gaussianPower_eq_zero_iff w k).not.mpr hk))
  have hsum_pos : 0 < ∑ j : Fin K, gaussianPower w j :=
    lt_of_lt_of_le hk_pos
      (Finset.single_le_sum (fun j _ ↦ gaussianPower_nonneg w j) (Finset.mem_univ k))
  rw [gaussianToSimplex_def]
  exact dirichletNormalize_mem_stdSimplex (gaussianPower_nonneg w) (ne_of_gt hsum_pos)

/-- Global scale invariance of `gaussianToSimplex` under nonzero scalar multiplication. -/
@[simp, grind =]
theorem gaussianToSimplex_smul {K : ℕ} (c : ℝ) (hc : c ≠ 0) (w : Fin K → ℝ × ℝ) :
    gaussianToSimplex (c • w) = gaussianToSimplex w := by
  rw [gaussianToSimplex_def, gaussianPower_smul]
  exact dirichletNormalize_const_mul (pow_ne_zero 2 hc) (gaussianPower w)

/-- Measurability of `gaussianToSimplex`. -/
theorem measurable_gaussianToSimplex (K : ℕ) : Measurable (gaussianToSimplex (K := K)) :=
  measurable_dirichletNormalize.comp (measurable_gaussianPower K)

/-- Coordinatewise squared-radius pushforward of $K$ independent standard bivariate Gaussians
equals the product of $K$ independent $\mathrm{Exp}(1/2)$ measures. -/
theorem map_pi_gaussianPair_gaussianPower (K : ℕ) :
    (Measure.pi fun _ : Fin K ↦
        (gaussianReal 0 1).prod (gaussianReal 0 1)).map gaussianPower =
      Measure.pi fun _ : Fin K ↦ expMeasure (1 / 2 : ℝ) := by
  have : IsProbabilityMeasure (expMeasure (1 / 2 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  have hm : ∀ _ : Fin K,
      AEMeasurable (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    fun _ ↦ ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).aemeasurable
  have hsf : ∀ _ : Fin K,
      SigmaFinite (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)) := by
    intro _
    rw [map_gaussianReal_prod_sq_add_sq]
    infer_instance
  have hfun : (fun _ : Fin K ↦ expMeasure (1 / 2 : ℝ)) =
      fun _ : Fin K ↦ ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) :=
    funext fun _ ↦ map_gaussianReal_prod_sq_add_sq.symm
  have hgp : gaussianPower (K := K) = fun z k ↦ (z k).1 ^ 2 + (z k).2 ^ 2 := rfl
  rw [hgp, hfun, Measure.pi_map_pi hm]

/-- Full Dirichlet-to-Gaussian chain theorem: pushing forward $K$ independent standard bivariate
Gaussian pairs ($2K$ i.i.d. $\mathcal{N}(0, 1)$ coordinates) through `gaussianToSimplex` produces
the flat Dirichlet distribution $\mathrm{Dir}(1, \dots, 1)$ exactly. -/
theorem map_pi_gaussianPair_gaussianToSimplex {K : ℕ} (hK : 0 < K) :
    (Measure.pi fun _ : Fin K ↦
        (gaussianReal 0 1).prod (gaussianReal 0 1)).map gaussianToSimplex =
      dirichletMeasure (fun _ : Fin K ↦ (1 : ℝ)) := by
  have hcomp : gaussianToSimplex (K := K) = dirichletNormalize ∘ gaussianPower := rfl
  rw [hcomp, ← Measure.map_map measurable_dirichletNormalize (measurable_gaussianPower K),
    map_pi_gaussianPair_gaussianPower K, map_pi_expMeasure_half_dirichletNormalize hK]

/-! ### Differential Entropies and Parameterization Overheads -/

/-- Helper: evaluate `InformationTheory.relDiffEntropy` on a measure with a measurable nonnegative
real density whose `f * log f` is integrable. -/
private theorem relDiffEntropy_withDensity_of_integrable {α : Type*} [MeasurableSpace α]
    {m : Measure α} [SigmaFinite m] {f : α → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_log : Integrable (fun x ↦ f x * Real.log (f x)) m) :
    InformationTheory.relDiffEntropy m (m.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      ((-∫ x, f x * Real.log (f x) ∂m : ℝ) : EReal) := by
  have hac : m.withDensity (fun x ↦ ENNReal.ofReal (f x)) ≪ m :=
    withDensity_absolutelyContinuous _ _
  have hrn : (m.withDensity fun x ↦ ENNReal.ofReal (f x)).rnDeriv m =ᵐ[m]
      fun x ↦ ENNReal.ofReal (f x) :=
    Measure.rnDeriv_withDensity m (ENNReal.measurable_ofReal.comp hf_meas)
  have hae :
      (fun x ↦ ((m.withDensity fun y ↦ ENNReal.ofReal (f y)).rnDeriv m x).toReal *
          Real.log ((m.withDensity fun y ↦ ENNReal.ofReal (f y)).rnDeriv m x).toReal) =ᵐ[m]
      fun x ↦ f x * Real.log (f x) :=
    hrn.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, ENNReal.toReal_ofReal (hf_nonneg x)]
  rw [InformationTheory.relDiffEntropy_of_integrable hac (hf_log.congr hae.symm),
    integral_congr_ae hae]

/-- Algebraic product rule for $x \mapsto x \log x$ on $\mathbb{R}$. -/
private theorem mul_log_mul_eq (a b : ℝ) :
    (a * b) * Real.log (a * b) = (a * Real.log a) * b + a * (b * Real.log b) := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [Real.log_mul ha hb]
  ring

/-- Helper: product densities integrate to $1$ and remain integrable with their $f \log f$
integrands on finite product spaces. -/
private theorem pi_density_integrable_and_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {f : α → ℝ}
    (hf_int : Integrable f μ) (hf_one : ∫ x, f x ∂μ = 1)
    (hf_log : Integrable (fun x ↦ f x * Real.log (f x)) μ) :
    ∀ n : ℕ,
      Integrable (fun x : Fin n → α ↦ ∏ i, f (x i)) (Measure.pi fun _ : Fin n ↦ μ) ∧
      (∫ x : Fin n → α, (∏ i, f (x i)) ∂(Measure.pi fun _ : Fin n ↦ μ)) = 1 ∧
      Integrable (fun x : Fin n → α ↦ (∏ i, f (x i)) * Real.log (∏ i, f (x i)))
        (Measure.pi fun _ : Fin n ↦ μ) ∧
      (∫ x : Fin n → α, (∏ i, f (x i)) * Real.log (∏ i, f (x i))
          ∂(Measure.pi fun _ : Fin n ↦ μ)) =
        (n : ℝ) * (∫ x, f x * Real.log (f x) ∂μ)
  | 0 => by
    have hprob : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 ↦ μ) := by
      constructor
      rw [Measure.pi_univ]
      simp
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  | n + 1 => by
    rcases pi_density_integrable_and_integral hf_int hf_one hf_log n with
      ⟨hg_int, hg_one, hg_log, hg_ent⟩
    let ν : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
    let g : (Fin n → α) → ℝ := fun y ↦ ∏ i, f (y i)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
    have he : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) ↦ μ) (μ.prod ν) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0
    have hprod_eq : ∀ x : Fin (n + 1) → α, (∏ i, f (x i)) = f (e x).1 * g (e x).2 := by
      intro x
      rw [Fin.prod_univ_succ]
      rfl
    have hint_fg : Integrable (fun p : α × (Fin n → α) ↦ f p.1 * g p.2) (μ.prod ν) :=
      hf_int.mul_prod hg_int
    have hint_flog_g :
        Integrable (fun p : α × (Fin n → α) ↦ (f p.1 * Real.log (f p.1)) * g p.2) (μ.prod ν) :=
      hf_log.mul_prod hg_int
    have hint_f_glog :
        Integrable (fun p : α × (Fin n → α) ↦ f p.1 * (g p.2 * Real.log (g p.2))) (μ.prod ν) :=
      hf_int.mul_prod hg_log
    have hlog_pt : ∀ x : Fin (n + 1) → α,
        (∏ i, f (x i)) * Real.log (∏ i, f (x i)) =
          (f (e x).1 * Real.log (f (e x).1)) * g (e x).2 +
            f (e x).1 * (g (e x).2 * Real.log (g (e x).2)) := by
      intro x
      rw [hprod_eq x]
      exact mul_log_mul_eq (f (e x).1) (g (e x).2)
    have hprod_fun : (fun x : Fin (n + 1) → α ↦ ∏ i, f (x i)) =
        (fun p : α × (Fin n → α) ↦ f p.1 * g p.2) ∘ e :=
      funext hprod_eq
    have hlog_fun :
        (fun x : Fin (n + 1) → α ↦ (∏ i, f (x i)) * Real.log (∏ i, f (x i))) =
          (fun p : α × (Fin n → α) ↦
            (f p.1 * Real.log (f p.1)) * g p.2 + f p.1 * (g p.2 * Real.log (g p.2))) ∘ e :=
      funext hlog_pt
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hprod_fun]
      exact (he.integrable_comp_emb e.measurableEmbedding).mpr hint_fg
    · simp_rw [hprod_eq]
      rw [he.integral_comp e.measurableEmbedding (fun p : α × (Fin n → α) ↦ f p.1 * g p.2),
        integral_prod_mul, hf_one, hg_one, mul_one]
    · rw [hlog_fun]
      exact (he.integrable_comp_emb e.measurableEmbedding).mpr (hint_flog_g.add hint_f_glog)
    · simp_rw [hlog_pt]
      rw [he.integral_comp e.measurableEmbedding
            (fun p : α × (Fin n → α) ↦
              (f p.1 * Real.log (f p.1)) * g p.2 + f p.1 * (g p.2 * Real.log (g p.2))),
        integral_add hint_flog_g hint_f_glog,
        integral_prod_mul (f := fun x ↦ f x * Real.log (f x)) (g := g),
        integral_prod_mul (f := f) (g := fun y ↦ g y * Real.log (g y)),
        hg_one, hf_one, mul_one, one_mul, hg_ent]
      push_cast
      ring

/-- Helper: pointwise expansion of $f(x) \log f(x)$ for the $\mathrm{Exp}(1/2)$ density. -/
private theorem exponentialPDFReal_half_mul_log (x : ℝ) :
    exponentialPDFReal (1 / 2 : ℝ) x * Real.log (exponentialPDFReal (1 / 2 : ℝ) x) =
      exponentialPDFReal (1 / 2 : ℝ) x * (-Real.log 2 - (1 / 2 : ℝ) * x) := by
  by_cases hx : 0 ≤ x
  · congr 1
    have hdef : exponentialPDFReal (1 / 2 : ℝ) x = (1 / 2 : ℝ) * Real.exp (-((1 / 2 : ℝ) * x)) := by
      simp [exponentialPDFReal, hx]
    rw [hdef, Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp,
      one_div, Real.log_inv]
    ring
  · have hzero : exponentialPDFReal (1 / 2 : ℝ) x = 0 := by
      simp [exponentialPDFReal, gammaPDFReal, hx]
    rw [hzero, zero_mul, zero_mul]

/-- Helper: integrability of $x \mapsto f(x) \log f(x)$ for the $\mathrm{Exp}(1/2)$ density. -/
private theorem integrable_exponentialPDFReal_half_mul_log :
    Integrable
      (fun x : ℝ ↦ exponentialPDFReal (1 / 2 : ℝ) x *
        Real.log (exponentialPDFReal (1 / 2 : ℝ) x)) volume := by
  have hfun :
      (fun x : ℝ ↦ exponentialPDFReal (1 / 2 : ℝ) x *
        Real.log (exponentialPDFReal (1 / 2 : ℝ) x)) =
      fun x : ℝ ↦ exponentialPDFReal (1 / 2 : ℝ) x • (-Real.log 2 - (1 / 2 : ℝ) * x) := by
    funext x
    exact exponentialPDFReal_half_mul_log x
  rw [hfun]
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have : IsProbabilityMeasure (expMeasure (1 / 2 : ℝ)) := isProbabilityMeasure_expMeasure hr
  have hid : Integrable (fun x : ℝ ↦ x) (expMeasure (1 / 2 : ℝ)) := by
    simpa using integrable_pow_expMeasure hr 1
  exact (integrable_expMeasure_iff hr).mp
    ((integrable_const _).sub (hid.const_mul (1 / 2 : ℝ)))

/-- Helper: exact integral $-\int f \log f = 1 + \log 2$ for the $\mathrm{Exp}(1/2)$ density. -/
private theorem integral_exponentialPDFReal_half_mul_log :
    ∫ x : ℝ, exponentialPDFReal (1 / 2 : ℝ) x *
      Real.log (exponentialPDFReal (1 / 2 : ℝ) x) ∂volume = -(1 + Real.log 2) := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have : IsProbabilityMeasure (expMeasure (1 / 2 : ℝ)) := isProbabilityMeasure_expMeasure hr
  have hfun :
      (fun x : ℝ ↦ exponentialPDFReal (1 / 2 : ℝ) x *
        Real.log (exponentialPDFReal (1 / 2 : ℝ) x)) =
      fun x : ℝ ↦ exponentialPDFReal (1 / 2 : ℝ) x • (-Real.log 2 - (1 / 2 : ℝ) * x) := by
    funext x
    exact exponentialPDFReal_half_mul_log x
  rw [hfun, ← integral_expMeasure_eq hr]
  have hid : Integrable (fun x : ℝ ↦ x) (expMeasure (1 / 2 : ℝ)) := by
    simpa using integrable_pow_expMeasure hr 1
  rw [integral_sub (integrable_const _) (hid.const_mul (1 / 2 : ℝ)), integral_const,
    integral_const_mul, integral_id_expMeasure hr]
  simp only [probReal_univ, one_smul]
  ring

/-- Canonical differential entropy of the standard normal distribution $\mathcal{N}(0, 1)$:
$h(\mathcal{N}(0, 1)) = \frac{1}{2}(1 + \log(2\pi))$. -/
theorem diffEntropy_gaussianReal_zero_one :
    InformationTheory.diffEntropy (gaussianReal 0 1) =
      (((1 / 2 : ℝ) * (1 + Real.log (2 * Real.pi)) : ℝ) : EReal) := by
  rw [InformationTheory.diffEntropy_gaussianReal 0 one_ne_zero]
  congr 1
  simp only [NNReal.coe_one, mul_one]
  rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos 1)), Real.log_exp]
  ring

/-- Canonical differential entropy of the $\mathrm{Exp}(1/2)$ distribution:
$h(\mathrm{Exp}(1/2)) = 1 + \log 2$. -/
theorem diffEntropy_expMeasure_half :
    InformationTheory.diffEntropy (expMeasure (1 / 2 : ℝ)) =
      ((1 + Real.log 2 : ℝ) : EReal) := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  rw [InformationTheory.diffEntropy_def, expMeasure_eq_withDensity]
  have hpdf : exponentialPDF (1 / 2 : ℝ) =
      fun x ↦ ENNReal.ofReal (exponentialPDFReal (1 / 2 : ℝ) x) := by
    funext x
    rfl
  rw [hpdf,
    relDiffEntropy_withDensity_of_integrable (measurable_exponentialPDFReal (1 / 2 : ℝ))
      (exponentialPDFReal_nonneg hr) integrable_exponentialPDFReal_half_mul_log,
    integral_exponentialPDFReal_half_mul_log, neg_neg]

/-- Canonical differential entropy of the uniform phase distribution on $(0, 2\pi]$:
$h(\mathrm{Unif}(0, 2\pi)) = \log(2\pi)$. -/
theorem diffEntropy_uniformMeasure_two_pi :
    InformationTheory.diffEntropy (uniformMeasure 0 (2 * Real.pi)) =
      ((Real.log (2 * Real.pi) : ℝ) : EReal) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [InformationTheory.diffEntropy_def, uniformMeasure_eq_withDensity]
  have hpdf : (fun x ↦ MeasureTheory.pdf.uniformPDF (Set.Ioc 0 (2 * Real.pi)) x volume) =
      fun x ↦ ENNReal.ofReal (uniformPDFReal 0 (2 * Real.pi) x) := by
    funext x
    exact uniformPDF_eq_ofReal_uniformPDFReal x
  have hnonneg : ∀ x, 0 ≤ uniformPDFReal 0 (2 * Real.pi) x := by
    intro x
    by_cases hx : x ∈ Set.Ioc 0 (2 * Real.pi)
    · rw [uniformPDFReal_of_mem hx, sub_zero]; positivity
    · rw [uniformPDFReal_of_notMem hx]
  have hfun :
      (fun x : ℝ ↦ uniformPDFReal 0 (2 * Real.pi) x *
        Real.log (uniformPDFReal 0 (2 * Real.pi) x)) =
      Set.indicator (Set.Ioc 0 (2 * Real.pi))
        (fun _ ↦ (2 * Real.pi)⁻¹ * (-Real.log (2 * Real.pi))) := by
    funext x
    by_cases hx : x ∈ Set.Ioc 0 (2 * Real.pi)
    · rw [Set.indicator_of_mem hx, uniformPDFReal_of_mem hx, sub_zero, Real.log_inv]
    · rw [Set.indicator_of_notMem hx, uniformPDFReal_of_notMem hx, zero_mul]
  have hint : Integrable (fun x : ℝ ↦ uniformPDFReal 0 (2 * Real.pi) x *
      Real.log (uniformPDFReal 0 (2 * Real.pi) x)) volume := by
    rw [hfun]
    exact (integrableOn_const
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Ioc
  rw [hpdf,
    relDiffEntropy_withDensity_of_integrable measurable_uniformPDFReal hnonneg hint]
  congr 1
  rw [hfun, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
    Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (le_of_lt hpi)]
  field_simp [ne_of_gt hpi]

/-- Canonical relative differential entropy of $K$ i.i.d. $\mathrm{Exp}(1/2)$ random variables:
$h(\mathrm{Exp}(1/2)^{\otimes K}) = K (1 + \log 2)$. -/
theorem relDiffEntropy_pi_expMeasure_half (K : ℕ) :
    InformationTheory.relDiffEntropy
        (Measure.pi fun _ : Fin K ↦ (volume : Measure ℝ))
        (Measure.pi fun _ : Fin K ↦ expMeasure (1 / 2 : ℝ)) =
      (((K : ℝ) * (1 + Real.log 2) : ℝ) : EReal) := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hprob : IsProbabilityMeasure (expMeasure (1 / 2 : ℝ)) := isProbabilityMeasure_expMeasure hr
  have hf_int : Integrable (exponentialPDFReal (1 / 2 : ℝ)) volume := by
    simpa using (integrable_expMeasure_iff hr).mp (integrable_const (1 : ℝ))
  have hf_one : ∫ x, exponentialPDFReal (1 / 2 : ℝ) x ∂volume = 1 := by
    have h := integral_expMeasure_eq hr (fun _ : ℝ ↦ (1 : ℝ))
    simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at h
    exact h.symm
  have hpi_meas :
      (Measure.pi fun _ : Fin K ↦ expMeasure (1 / 2 : ℝ)) =
        (Measure.pi fun _ : Fin K ↦ (volume : Measure ℝ)).withDensity
          fun x ↦ ENNReal.ofReal (∏ k : Fin K, exponentialPDFReal (1 / 2 : ℝ) (x k)) := by
    have hexp : ∀ _ : Fin K, expMeasure (1 / 2 : ℝ) =
        (volume : Measure ℝ).withDensity
          (fun t ↦ ENNReal.ofReal (exponentialPDFReal (1 / 2 : ℝ) t)) := by
      intro _
      rw [expMeasure_eq_withDensity]
      rfl
    have hsf : ∀ _ : Fin K, SigmaFinite
        ((volume : Measure ℝ).withDensity
          (fun t ↦ ENNReal.ofReal (exponentialPDFReal (1 / 2 : ℝ) t))) := fun k ↦ by
      rw [← hexp k]; infer_instance
    calc (Measure.pi fun _ : Fin K ↦ expMeasure (1 / 2 : ℝ))
        = Measure.pi fun _ : Fin K ↦ (volume : Measure ℝ).withDensity
            (fun t ↦ ENNReal.ofReal (exponentialPDFReal (1 / 2 : ℝ) t)) := by
          exact congrArg Measure.pi (funext hexp)
      _ = (Measure.pi fun _ : Fin K ↦ (volume : Measure ℝ)).withDensity
            fun x ↦ ∏ k : Fin K, ENNReal.ofReal (exponentialPDFReal (1 / 2 : ℝ) (x k)) :=
          TauCeti.pi_withDensity (fun _ : Fin K ↦ (volume : Measure ℝ))
            (fun _ ↦ ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal (1 / 2 : ℝ)))
      _ = (Measure.pi fun _ : Fin K ↦ (volume : Measure ℝ)).withDensity
            fun x ↦ ENNReal.ofReal (∏ k : Fin K, exponentialPDFReal (1 / 2 : ℝ) (x k)) := by
          congr 1; funext x
          exact (ENNReal.ofReal_prod_of_nonneg fun k _ ↦ exponentialPDFReal_nonneg hr (x k)).symm
  have hprod_meas : Measurable (fun x : Fin K → ℝ ↦ ∏ k, exponentialPDFReal (1 / 2 : ℝ) (x k)) :=
    Finset.measurable_prod _ fun k _ ↦
      (measurable_exponentialPDFReal (1 / 2 : ℝ)).comp (measurable_pi_apply k)
  have hprod_nn : ∀ x : Fin K → ℝ, 0 ≤ ∏ k, exponentialPDFReal (1 / 2 : ℝ) (x k) := fun x ↦
    Finset.prod_nonneg fun k _ ↦ exponentialPDFReal_nonneg hr (x k)
  have hpi_res := pi_density_integrable_and_integral hf_int hf_one
    integrable_exponentialPDFReal_half_mul_log K
  rw [hpi_meas, relDiffEntropy_withDensity_of_integrable hprod_meas hprod_nn hpi_res.2.2.1,
    hpi_res.2.2.2, integral_exponentialPDFReal_half_mul_log]
  congr 1
  ring

/-- Canonical relative differential entropy of $D$ i.i.d. $\mathcal{N}(0, 1)$ random variables:
$h(\mathcal{N}(0, 1)^{\otimes D}) = \frac{D}{2}(1 + \log(2\pi))$. -/
theorem relDiffEntropy_pi_gaussianReal_zero_one (D : ℕ) :
    InformationTheory.relDiffEntropy
        (Measure.pi fun _ : Fin D ↦ (volume : Measure ℝ))
        (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1) =
      (((D : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) : ℝ) : EReal) := by
  rw [InformationTheory.relDiffEntropy_pi_gaussianReal (fun _ : Fin D ↦ (0 : ℝ))
    (fun _ ↦ one_ne_zero)]
  congr 1
  simp only [NNReal.coe_one, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos 1)), Real.log_exp]
  ring

/-- Helper: pointwise expansion of $f(x) \log f(x)$ for the standard Gaussian density. -/
private theorem gaussianPDFReal_zero_one_mul_log (x : ℝ) :
    gaussianPDFReal 0 1 x * Real.log (gaussianPDFReal 0 1 x) =
      gaussianPDFReal 0 1 x * (-(1 / 2 : ℝ) * Real.log (2 * Real.pi) - x ^ 2 / 2) := by
  congr 1
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hsqrt_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hexp_pos : 0 < Real.exp (-x ^ 2 / 2) := Real.exp_pos _
  rw [Real.log_mul (inv_ne_zero (ne_of_gt hsqrt_pos)) (ne_of_gt hexp_pos),
    Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
  ring

/-- Helper: integrability of $x \mapsto \phi(x) \log \phi(x)$ for the standard normal density. -/
private theorem integrable_gaussianPDFReal_zero_one_mul_log :
    Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x * Real.log (gaussianPDFReal 0 1 x)) volume := by
  have hfun : (fun x : ℝ ↦ gaussianPDFReal 0 1 x * Real.log (gaussianPDFReal 0 1 x)) =
      fun x : ℝ ↦
        gaussianPDFReal 0 1 x • (-(1 / 2 : ℝ) * Real.log (2 * Real.pi) - x ^ 2 / 2) := by
    funext x
    exact gaussianPDFReal_zero_one_mul_log x
  rw [hfun]
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hg_int :
      Integrable (fun x : ℝ ↦ -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - x ^ 2 / 2)
        (gaussianReal 0 1) :=
    (integrable_const _).sub (hsq_int.div_const 2)
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero] at hg_int
  have hwd := (integrable_withDensity_iff_integrable_smul₀'
    (measurable_gaussianPDF 0 1).aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)).mp hg_int
  refine hwd.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [toReal_gaussianPDF]

/-- Helper: exact integral $\int \phi \log \phi = -\frac{1}{2}(1 + \log(2\pi))$ for standard
normal density $\phi$. -/
private theorem integral_gaussianPDFReal_zero_one_mul_log :
    ∫ x : ℝ, gaussianPDFReal 0 1 x * Real.log (gaussianPDFReal 0 1 x) ∂volume =
      -((1 / 2 : ℝ) * (1 + Real.log (2 * Real.pi))) := by
  have hfun : (fun x : ℝ ↦ gaussianPDFReal 0 1 x * Real.log (gaussianPDFReal 0 1 x)) =
      fun x : ℝ ↦
        gaussianPDFReal 0 1 x • (-(1 / 2 : ℝ) * Real.log (2 * Real.pi) - x ^ 2 / 2) := by
    funext x
    exact gaussianPDFReal_zero_one_mul_log x
  rw [hfun, ← integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero]
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [integral_sub (integrable_const _) (hsq_int.div_const 2), integral_const, integral_div,
    integral_sq_gaussianReal]
  simp only [probReal_univ, one_smul, NNReal.coe_one, sq, mul_zero, add_zero]
  ring

/-- Canonical relative differential entropy of the $D$-dimensional standard Gaussian
`stdGaussian (EuclideanSpace ℝ (Fin D))` with respect to Lebesgue measure:
$h(\mathcal{N}(0, I_D)) = \frac{D}{2}(1 + \log(2\pi))$. -/
theorem relDiffEntropy_stdGaussian_fin (D : ℕ) :
    InformationTheory.relDiffEntropy
        (volume : Measure (EuclideanSpace ℝ (Fin D)))
        (stdGaussian (EuclideanSpace ℝ (Fin D))) =
      (((D : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) : ℝ) : EReal) := by
  let f : EuclideanSpace ℝ (Fin D) → ℝ := fun x ↦
    (2 * Real.pi) ^ (-(D : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)
  have hf_eq : stdGaussian (EuclideanSpace ℝ (Fin D)) =
      (volume : Measure (EuclideanSpace ℝ (Fin D))).withDensity
        fun x ↦ ENNReal.ofReal (f x) := by
    simpa [f, Fintype.card_fin] using stdGaussian_eq_withDensity (ι := Fin D)
  have hf_meas : Measurable f := by
    refine measurable_const.mul (Real.measurable_exp.comp ?_)
    exact ((continuous_norm.measurable.pow_const 2).neg).div_const 2
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ by
    dsimp [f]; positivity
  have hpdf : ∀ x : Fin D → ℝ,
      f (WithLp.toLp 2 x) = ∏ d : Fin D, gaussianPDFReal 0 1 (x d) := by
    intro x
    rw [prod_gaussianPDFReal_zero_one]
    dsimp [f]
    simp only [Fintype.card_fin]
    congr 2
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin D → ℝ) → EuclideanSpace ℝ (Fin D))
      (Measure.pi fun _ : Fin D ↦ (volume : Measure ℝ)) volume :=
    PiLp.volume_preserving_toLp (Fin D)
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : (Fin D → ℝ) → EuclideanSpace ℝ (Fin D)) :=
    (MeasurableEquiv.toLp 2 (Fin D → ℝ)).measurableEmbedding
  have hpi_res := pi_density_integrable_and_integral (integrable_gaussianPDFReal 0 1)
    (integral_gaussianPDFReal_eq_one 0 one_ne_zero)
    integrable_gaussianPDFReal_zero_one_mul_log D
  have hcomp_eq :
      (fun x : EuclideanSpace ℝ (Fin D) ↦ f x * Real.log (f x)) ∘ (WithLp.toLp 2) =
        fun x : Fin D → ℝ ↦
          (∏ d : Fin D, gaussianPDFReal 0 1 (x d)) *
            Real.log (∏ d : Fin D, gaussianPDFReal 0 1 (x d)) := by
    funext x
    simp only [Function.comp_apply, hpdf x]
  have hf_log : Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ f x * Real.log (f x)) volume := by
    rw [← hmp.integrable_comp_emb hemb, hcomp_eq]
    exact hpi_res.2.2.1
  rw [hf_eq, relDiffEntropy_withDensity_of_integrable hf_meas hf_nn hf_log]
  congr 1
  rw [← hmp.integral_comp hemb (fun x : EuclideanSpace ℝ (Fin D) ↦ f x * Real.log (f x))]
  have hcongr :
      (fun x : Fin D → ℝ ↦ f (WithLp.toLp 2 x) * Real.log (f (WithLp.toLp 2 x))) =
        fun x : Fin D → ℝ ↦
          (∏ d : Fin D, gaussianPDFReal 0 1 (x d)) *
            Real.log (∏ d : Fin D, gaussianPDFReal 0 1 (x d)) := by
    funext x
    rw [hpdf x]
  rw [hcongr, hpi_res.2.2.2, integral_gaussianPDFReal_zero_one_mul_log]
  ring

/-- Differential entropy $K(1 + \log 2)$ of $K$ i.i.d. $\mathrm{Exp}(1/2)$ random variables. -/
noncomputable def expHalfEntropy (K : ℕ) : ℝ :=
  (K : ℝ) * (1 + Real.log 2)

/-- Definitional expansion of `expHalfEntropy`. -/
theorem expHalfEntropy_def (K : ℕ) :
    expHalfEntropy K = (K : ℝ) * (1 + Real.log 2) := by
  rfl

/-- Identification of `expHalfEntropy K` with the canonical relative differential entropy of
$K$ i.i.d. $\mathrm{Exp}(1/2)$ random variables. -/
theorem expHalfEntropy_eq_relDiffEntropy (K : ℕ) :
    ((expHalfEntropy K : ℝ) : EReal) =
      InformationTheory.relDiffEntropy
        (Measure.pi fun _ : Fin K ↦ (volume : Measure ℝ))
        (Measure.pi fun _ : Fin K ↦ expMeasure (1 / 2 : ℝ)) := by
  rw [expHalfEntropy_def, relDiffEntropy_pi_expMeasure_half]

/-- Differential entropy $K(1 + \log(2\pi))$ of $2K$ i.i.d. $\mathcal{N}(0, 1)$ random variables. -/
noncomputable def isotropicGaussianEntropy (K : ℕ) : ℝ :=
  (K : ℝ) * (1 + Real.log (2 * Real.pi))

/-- Definitional expansion of `isotropicGaussianEntropy`. -/
theorem isotropicGaussianEntropy_def (K : ℕ) :
    isotropicGaussianEntropy K = (K : ℝ) * (1 + Real.log (2 * Real.pi)) := by
  rfl

/-- Identification of `isotropicGaussianEntropy K` with the canonical relative differential
entropy of the standard Gaussian on `EuclideanSpace ℝ (Fin (2 * K))`. -/
theorem isotropicGaussianEntropy_eq_relDiffEntropy (K : ℕ) :
    ((isotropicGaussianEntropy K : ℝ) : EReal) =
      InformationTheory.relDiffEntropy
        (volume : Measure (EuclideanSpace ℝ (Fin (2 * K))))
        (stdGaussian (EuclideanSpace ℝ (Fin (2 * K)))) := by
  rw [isotropicGaussianEntropy_def, relDiffEntropy_stdGaussian_fin]
  congr 1
  push_cast
  ring

/-- Scale entropy overhead $\frac{1}{2}\log(2\pi e K)$ of the normalized $K$-dimensional
exponential radial scale relative to the flat Dirichlet prior. -/
noncomputable def scaleEntropyOverhead (K : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (K : ℝ))

/-- Definitional expansion of `scaleEntropyOverhead`. -/
theorem scaleEntropyOverhead_def (K : ℕ) :
    scaleEntropyOverhead K = (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (K : ℝ)) := by
  rfl

/-- Exact identification of `scaleEntropyOverhead K` ($K > 0$) with the canonical differential
entropy of the Gaussian $\mathcal{N}(K, K)$ matching the first two moments of the normalized scale
$\tilde{S} = \frac{1}{2}\sum_{k=1}^K X_k \sim \mathrm{Gamma}(K, 1)$. -/
theorem scaleEntropyOverhead_eq_diffEntropy_gaussianReal {K : ℕ} (hK : 0 < K) :
    ((scaleEntropyOverhead K : ℝ) : EReal) =
      InformationTheory.diffEntropy (gaussianReal (K : ℝ) (K : ℝ≥0)) := by
  have hKne : (K : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hK)
  rw [InformationTheory.diffEntropy_gaussianReal (K : ℝ) hKne, scaleEntropyOverhead_def]
  congr 1
  simp only [NNReal.coe_natCast, one_div]

/-- Gaussian maximum-entropy upper bound: the differential entropy of the normalized total scale
$\tilde{S} = \frac{1}{2}\sum_{k=1}^K X_k \sim \mathrm{Gamma}(K, 1)$ is bounded above by
`scaleEntropyOverhead K` for all $K > 0$. -/
theorem diffEntropy_gammaMeasure_one_le_scaleEntropyOverhead {K : ℕ} (hK : 0 < K) :
    InformationTheory.diffEntropy (gammaMeasure (K : ℝ) 1) ≤ (scaleEntropyOverhead K : EReal) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h1_pos : (0 : ℝ) < 1 := zero_lt_one
  have : IsProbabilityMeasure (gammaMeasure (K : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure hK_pos h1_pos
  have h2 : MemLp id 2 (gammaMeasure (K : ℝ) 1) := memLp_id_gammaMeasure hK_pos h1_pos
  have hvar : Var[id; gammaMeasure (K : ℝ) 1] ≤ (K : ℝ) := by
    rw [variance_id_gammaMeasure hK_pos h1_pos]
    simp
  have hle := InformationTheory.diffEntropy_le_of_variance_le h2 hK_pos hvar
  simpa [scaleEntropyOverhead_def, one_div] using hle

/-- Exact scale-shift relation between the unnormalized total scale
$S = \sum_{k=1}^K X_k \sim \chi^2(2K)$ and the normalized scale $\tilde{S} = S / 2 \sim
\mathrm{Gamma}(K, 1)$: $h(\chi^2(2K)) = h(\mathrm{Gamma}(K, 1)) + \log 2$. -/
theorem diffEntropy_chiSquaredMeasure_two_mul {K : ℕ} (hK : 0 < K) :
    InformationTheory.diffEntropy (chiSquaredMeasure (2 * K : ℝ)) =
      InformationTheory.diffEntropy (gammaMeasure (K : ℝ) 1) + (Real.log 2 : EReal) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by positivity
  have : IsProbabilityMeasure (gammaMeasure (K : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure hK_pos zero_lt_one
  have hmap : (gammaMeasure (K : ℝ) 1).map (fun x : ℝ ↦ (2 : ℝ) * x) =
      chiSquaredMeasure (2 * K : ℝ) := by
    rw [chiSquaredMeasure_eq_gammaMeasure h2K_pos, gammaMeasure_map_const_mul two_pos]
    have hdiv : 2 * (K : ℝ) / 2 = (K : ℝ) := by ring
    rw [hdiv]
  rw [← hmap, InformationTheory.diffEntropy_map_const_mul (a := (2 : ℝ)) two_ne_zero,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Gaussian maximum-entropy upper bound for the unnormalized total scale
$S = \sum_{k=1}^K X_k \sim \chi^2(2K)$: $h(\chi^2(2K)) \le \frac{1}{2}\log(2\pi e K) + \log 2$. -/
theorem diffEntropy_chiSquaredMeasure_two_mul_le {K : ℕ} (hK : 0 < K) :
    InformationTheory.diffEntropy (chiSquaredMeasure (2 * K : ℝ)) ≤
      ((scaleEntropyOverhead K + Real.log 2 : ℝ) : EReal) := by
  rw [diffEntropy_chiSquaredMeasure_two_mul hK, EReal.coe_add]
  exact add_le_add_left (diffEntropy_gammaMeasure_one_le_scaleEntropyOverhead hK) _

/-- Phase entropy overhead $K \log(2\pi)$ of the $2K$-dimensional Gaussian parameterization
resulting from the $K$ phase coordinates in $SO(2)^K$. -/
noncomputable def phaseEntropyOverhead (K : ℕ) : ℝ :=
  (K : ℝ) * Real.log (2 * Real.pi)

/-- Definitional expansion of `phaseEntropyOverhead`. -/
theorem phaseEntropyOverhead_def (K : ℕ) :
    phaseEntropyOverhead K = (K : ℝ) * Real.log (2 * Real.pi) := by
  rfl

/-- Identification of `phaseEntropyOverhead K` as $K$ times the canonical differential entropy of
a uniform phase angle on $(0, 2\pi]$. -/
theorem phaseEntropyOverhead_eq_mul_diffEntropy (K : ℕ) :
    ((phaseEntropyOverhead K : ℝ) : EReal) =
      (K : EReal) * InformationTheory.diffEntropy (uniformMeasure 0 (2 * Real.pi)) := by
  rw [phaseEntropyOverhead_def, diffEntropy_uniformMeasure_two_pi, ← EReal.coe_natCast,
    ← EReal.coe_mul]

/-- Total entropy overhead $\frac{1}{2}\log(2\pi e K) + K \log(2\pi)$ of the $2K$-dimensional
isotropic Gaussian parameterization relative to the flat Dirichlet prior. -/
noncomputable def totalGaussianOverhead (K : ℕ) : ℝ :=
  scaleEntropyOverhead K + phaseEntropyOverhead K

/-- Definitional expansion of `totalGaussianOverhead`. -/
theorem totalGaussianOverhead_def (K : ℕ) :
    totalGaussianOverhead K = scaleEntropyOverhead K + phaseEntropyOverhead K := by
  rfl

/-- Combined differential-entropy upper bound for the normalized radial scale
$\tilde{S} \sim \mathrm{Gamma}(K, 1)$ plus $K$ independent uniform phase angles on $(0, 2\pi]$. -/
theorem diffEntropy_gammaMeasure_add_phase_le_totalGaussianOverhead {K : ℕ} (hK : 0 < K) :
    InformationTheory.diffEntropy (gammaMeasure (K : ℝ) 1) +
        (K : EReal) * InformationTheory.diffEntropy (uniformMeasure 0 (2 * Real.pi)) ≤
      (totalGaussianOverhead K : EReal) := by
  rw [totalGaussianOverhead_def, EReal.coe_add, ← phaseEntropyOverhead_eq_mul_diffEntropy K]
  exact add_le_add_left (diffEntropy_gammaMeasure_one_le_scaleEntropyOverhead hK) _

/-- Decomposition of the $2K$-dimensional standard Gaussian entropy into $K$ plus the phase entropy
overhead $K \log(2\pi)$. -/
theorem isotropicGaussianEntropy_eq_add_phaseEntropyOverhead (K : ℕ) :
    isotropicGaussianEntropy K = (K : ℝ) + phaseEntropyOverhead K := by
  simp only [isotropicGaussianEntropy_def, phaseEntropyOverhead_def]
  ring

/-- The difference between the differential entropy of $2K$ i.i.d. $\mathcal{N}(0, 1)$ variables
and $K$ i.i.d. $\mathrm{Exp}(1/2)$ variables equals $K \log \pi$. -/
theorem isotropicGaussianEntropy_sub_expHalfEntropy (K : ℕ) :
    isotropicGaussianEntropy K - expHalfEntropy K = (K : ℝ) * Real.log Real.pi := by
  simp only [isotropicGaussianEntropy_def, expHalfEntropy_def]
  rw [Real.log_mul two_ne_zero (ne_of_gt Real.pi_pos)]
  ring

/-- The phase entropy overhead $K \log(2\pi)$ is strictly positive for $K > 0$. -/
theorem phaseEntropyOverhead_pos {K : ℕ} (hK : 0 < K) :
    0 < phaseEntropyOverhead K := by
  rw [phaseEntropyOverhead_def]
  apply mul_pos (Nat.cast_pos.mpr hK)
  apply Real.log_pos
  linarith [Real.two_le_pi]

/-- As $K \to \infty$, the scale entropy overhead $\frac{1}{2}\log(2\pi e K)$ vanishes relative
to the dimension $K$. -/
theorem tendsto_scaleEntropyOverhead_div_atTop :
    Filter.Tendsto (fun K : ℕ ↦ scaleEntropyOverhead K / (K : ℝ)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto
      (fun K : ℕ ↦ ((1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1)) / (K : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto
      (fun K : ℕ ↦ Real.log (K : ℝ) ^ 1 / (2 * (K : ℝ) + 0))
      Filter.atTop (nhds 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 2 0 1 two_ne_zero).comp tendsto_natCast_atTop_atTop
  have h12 : Filter.Tendsto
      (fun K : ℕ ↦
        ((1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1)) / (K : ℝ) +
          Real.log (K : ℝ) ^ 1 / (2 * (K : ℝ) + 0))
      Filter.atTop (nhds 0) := by
    simpa only [add_zero] using h1.add h2
  refine h12.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with K hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hc_pos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  simp only [scaleEntropyOverhead_def]
  rw [Real.log_mul (ne_of_gt hc_pos) (ne_of_gt hK_pos)]
  ring

/-! ### Section 5.4: Phase Invariance, Cramér–Wold Characterization, and SIGReg -/

/-- Counterclockwise planar rotation of a 2D vector $p = (p_1, p_2) \in \mathbb{R} \times
\mathbb{R}$ by angle $\theta \in \mathbb{R}$. -/
noncomputable def rotatePlane (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2)

/-- Definitional expansion of `rotatePlane`. -/
theorem rotatePlane_def (θ : ℝ) (p : ℝ × ℝ) :
    rotatePlane θ p =
      (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2) := by
  rfl

/-- First coordinate of `rotatePlane θ p`. -/
@[simp, grind =]
theorem rotatePlane_fst (θ : ℝ) (p : ℝ × ℝ) :
    (rotatePlane θ p).1 = Real.cos θ * p.1 - Real.sin θ * p.2 := by
  rfl

/-- Second coordinate of `rotatePlane θ p`. -/
@[simp, grind =]
theorem rotatePlane_snd (θ : ℝ) (p : ℝ × ℝ) :
    (rotatePlane θ p).2 = Real.sin θ * p.1 + Real.cos θ * p.2 := by
  rfl

/-- Rotating a planar vector by angle $0$ is the identity. -/
@[simp, grind =]
theorem rotatePlane_zero (p : ℝ × ℝ) :
    rotatePlane 0 p = p := by
  ext <;> simp [rotatePlane_def]

/-- Composition law for planar rotations: rotating by $\theta_2$ then $\theta_1$ equals rotating
by $\theta_1 + \theta_2$. -/
theorem rotatePlane_add (θ₁ θ₂ : ℝ) (p : ℝ × ℝ) :
    rotatePlane (θ₁ + θ₂) p = rotatePlane θ₁ (rotatePlane θ₂ p) := by
  ext <;> simp only [rotatePlane_fst, rotatePlane_snd, Real.cos_add, Real.sin_add] <;> ring

/-- Planar rotation preserves the squared Euclidean norm $p_1^2 + p_2^2$. -/
theorem rotatePlane_sq_add_sq (θ : ℝ) (p : ℝ × ℝ) :
    (rotatePlane θ p).1 ^ 2 + (rotatePlane θ p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  calc (rotatePlane θ p).1 ^ 2 + (rotatePlane θ p).2 ^ 2
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by
          simp only [rotatePlane_fst, rotatePlane_snd]; ring
    _ = p.1 ^ 2 + p.2 ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]

/-- Componentwise $SO(2)^K$ phase rotation of $w : \mathrm{Fin}\,K \to \mathbb{R} \times
\mathbb{R}$ by angles $\theta : \mathrm{Fin}\,K \to \mathbb{R}$. -/
noncomputable def phaseRotate {K : ℕ} (θ : Fin K → ℝ) (w : Fin K → ℝ × ℝ) (k : Fin K) :
    ℝ × ℝ :=
  rotatePlane (θ k) (w k)

/-- Definitional expansion of `phaseRotate`. -/
theorem phaseRotate_def {K : ℕ} (θ : Fin K → ℝ) (w : Fin K → ℝ × ℝ) :
    phaseRotate θ w = fun k ↦ rotatePlane (θ k) (w k) := by
  rfl

/-- Evaluation of `phaseRotate` at component `k`. -/
@[simp, grind =]
theorem phaseRotate_apply {K : ℕ} (θ : Fin K → ℝ) (w : Fin K → ℝ × ℝ) (k : Fin K) :
    phaseRotate θ w k = rotatePlane (θ k) (w k) := by
  rfl

/-- Invariance of the squared radii `gaussianPower` under the $SO(2)^K$ action `phaseRotate`. -/
@[simp, grind =]
theorem gaussianPower_phaseRotate {K : ℕ} (θ : Fin K → ℝ) (w : Fin K → ℝ × ℝ) :
    gaussianPower (phaseRotate θ w) = gaussianPower w := by
  ext k
  exact rotatePlane_sq_add_sq (θ k) (w k)

/-- Invariance of the Gaussian-to-simplex projection `gaussianToSimplex` under the $SO(2)^K$
phase action `phaseRotate`. -/
@[simp, grind =]
theorem gaussianToSimplex_phaseRotate {K : ℕ} (θ : Fin K → ℝ) (w : Fin K → ℝ × ℝ) :
    gaussianToSimplex (phaseRotate θ w) = gaussianToSimplex w := by
  simp only [gaussianToSimplex_def, gaussianPower_phaseRotate]

/-- Every unit-direction marginal of `stdGaussian (EuclideanSpace ℝ (Fin D))` is the standard
univariate normal distribution `gaussianReal 0 1`. -/
private theorem directionalMarginal_stdGaussian_of_norm_eq_one {D : ℕ}
    {a : EuclideanSpace ℝ (Fin D)} (ha : ‖a‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin D))).directionalMarginal a = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  funext s
  rw [charFun_directionalMarginal, charFun_stdGaussian, charFun_gaussianReal]
  have hnorm : (‖s • a‖ : ℂ) ^ 2 = (s : ℂ) ^ 2 := by
    rw [norm_smul, ha, mul_one, Real.norm_eq_abs]
    exact_mod_cast sq_abs s
  rw [hnorm]
  simp [neg_div]

/-- Cramér–Wold characterization of the isotropic standard Gaussian: a probability measure on
$\mathbb{R}^D$ equals `stdGaussian (EuclideanSpace ℝ (Fin D))` if and only if every 1D projection
along a unit vector $a \in \mathbb{R}^D$ with $\|a\| = 1$ follows $\mathcal{N}(0, 1)$. -/
theorem eq_stdGaussian_iff_forall_unit_directionalMarginal {D : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin D))) [IsProbabilityMeasure μ] :
    μ = stdGaussian (EuclideanSpace ℝ (Fin D)) ↔
      ∀ a : EuclideanSpace ℝ (Fin D), ‖a‖ = 1 →
        μ.directionalMarginal a = gaussianReal 0 1 := by
  constructor
  · rintro rfl a ha
    exact directionalMarginal_stdGaussian_of_norm_eq_one ha
  · intro h
    refine Measure.ext_of_forall_directionalMarginal_eq fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv, Measure.directionalMarginal_zero_right]
    · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      obtain ⟨a, ha_def⟩ : ∃ a : EuclideanSpace ℝ (Fin D), a = ‖v‖⁻¹ • v := ⟨_, rfl⟩
      have ha : ‖a‖ = 1 := by
        rw [ha_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
          inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
      have hv_eq : v = ‖v‖ • a := by
        rw [ha_def, smul_smul, mul_inv_cancel₀ (ne_of_gt hnorm_pos), one_smul]
      rw [hv_eq, Measure.directionalMarginal_smul, Measure.directionalMarginal_smul,
        h a ha, directionalMarginal_stdGaussian_of_norm_eq_one ha]

/-- Sketched Isotropic Gaussian Regularization (SIGReg) empirical objective: average of a 1D
Epps–Pulley normality test statistic over $M$ projection directions $a_1, \dots, a_M \in
\mathbb{R}^D$ evaluated on $N$ minibatch samples $w_1, \dots, w_N \in \mathbb{R}^D$. -/
noncomputable def sigregLoss {D M N : ℕ} (eppsPulley : (Fin N → ℝ) → ℝ)
    (a : Fin M → Fin D → ℝ) (w : Fin N → Fin D → ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, eppsPulley (fun n ↦ ∑ d : Fin D, a m d * w n d)

/-- Definitional expansion of `sigregLoss`. -/
theorem sigregLoss_def {D M N : ℕ} (eppsPulley : (Fin N → ℝ) → ℝ)
    (a : Fin M → Fin D → ℝ) (w : Fin N → Fin D → ℝ) :
    sigregLoss eppsPulley a w =
      (1 / (M : ℝ)) * ∑ m : Fin M, eppsPulley (fun n ↦ ∑ d : Fin D, a m d * w n d) := by
  rfl

/-- Nonnegativity of `sigregLoss` whenever the 1D test statistic `eppsPulley` is nonnegative. -/
theorem sigregLoss_nonneg {D M N : ℕ} {eppsPulley : (Fin N → ℝ) → ℝ}
    (hEP : ∀ s, 0 ≤ eppsPulley s) (a : Fin M → Fin D → ℝ) (w : Fin N → Fin D → ℝ) :
    0 ≤ sigregLoss eppsPulley a w :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hEP _)

/-- For $M > 0$ and a nonnegative test statistic `eppsPulley`, `sigregLoss` vanishes if and only if
the 1D test statistic vanishes along every sketched direction $m \in \mathrm{Fin}\,M$. -/
theorem sigregLoss_eq_zero_iff {D M N : ℕ} {eppsPulley : (Fin N → ℝ) → ℝ}
    (hM : 0 < M) (hEP : ∀ s, 0 ≤ eppsPulley s)
    (a : Fin M → Fin D → ℝ) (w : Fin N → Fin D → ℝ) :
    sigregLoss eppsPulley a w = 0 ↔
      ∀ m : Fin M, eppsPulley (fun n ↦ ∑ d : Fin D, a m d * w n d) = 0 := by
  rw [sigregLoss_def, mul_eq_zero]
  have hM_ne : (1 / (M : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (ne_of_gt hM))
  simp only [hM_ne, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ hEP _)]
  simp

end Papers.arxiv_2604_27743
