module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pablo Herrera, Jamie M. Taylor, Carlos Uriarte,
Ignacio Muga, David Pardo, and Kristoffer G. van der Zee, "RUNNs: Ritz-Uzawa Neural Networks for
Solving Variational Problems", arXiv:2603.12982 (v2), https://arxiv.org/abs/2603.12982.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.Quadrature.Stochastic.SiegelP3
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Gradient Variance Asymptotics Across Strong, Weak, and Ultra-Weak Formulations

Formalization of Section 4.3 (*Variance Analysis*) and Footnote 1 of Herrera, Taylor, Uriarte,
Muga, Pardo, and van der Zee, *RUNNs: Ritz-Uzawa Neural Networks for Solving Variational Problems*
(`arXiv:2603.12982v2`):

1. **Strong formulation passive variance reduction**: strong-form gradient integrand
   `strongGradIntegrand`, weighted collocation estimator `strongGradEstimator`, weighted
   Cauchy–Schwarz inequality (`strongGradEstimator_sq_le`), unbiasedness, and passive second-moment
   and variance bounds $4 C^2 |\Omega| \int_\Omega |B\delta - r^k|^2\,dx \to 0$ for both Stratified
   and Vanilla Monte Carlo.
2. **Weak and ultra-weak persistent gradient variance**: Euclidean (`weakGradIntegrand`), 1D
   (`weakGradIntegrand1D`), and adjoint (`ultraWeakGradIntegrand`) gradient integrands,
   parameter-sensitivity model `paramResidual` (Footnote 1), exact second-moment variance identities
   at exact solutions, and concrete strictly positive variance witnesses ($2 \pi^4 / N$ and
   $H^2_0(-1, 1)$ quartic bubble) at $u^*(x) = \sin(\pi x)$ on $(-1, 1)$.

## Main declarations

- `Papers.arxiv_2603_12982.strongGradIntegrand`, `Papers.arxiv_2603_12982.strongGradEstimator`,
  `Papers.arxiv_2603_12982.strongGradEstimator_sq_le`,
  `Papers.arxiv_2603_12982.variance_vanillaMC_strongGrad_le`,
  `Papers.arxiv_2603_12982.variance_stratifiedMC_strongGrad_le`,
  `Papers.arxiv_2603_12982.tendsto_variance_strongGrad_vanillaMC_zero`,
  `Papers.arxiv_2603_12982.tendsto_variance_strongGrad_stratifiedMC_zero`.
- `Papers.arxiv_2603_12982.weakGradIntegrand`, `Papers.arxiv_2603_12982.weakGradIntegrand1D`,
  `Papers.arxiv_2603_12982.paramResidual`,
  `Papers.arxiv_2603_12982.hasDerivAt_paramResidual_zero`,
  `Papers.arxiv_2603_12982.variance_vanillaMC_weakGrad_at_solution`,
  `Papers.arxiv_2603_12982.variance_vanillaMC_weakGrad1D_at_solution`,
  `Papers.arxiv_2603_12982.variance_vanillaMC_weakGrad1D_sin`,
  `Papers.arxiv_2603_12982.variance_vanillaMC_weakGrad1D_sin_pos`.
- `Papers.arxiv_2603_12982.ultraWeakGradIntegrand`,
  `Papers.arxiv_2603_12982.variance_vanillaMC_ultraWeakGrad_at_solution`,
  `Papers.arxiv_2603_12982.integral_ultraWeakGradIntegrand_sin_eq_zero`,
  `Papers.arxiv_2603_12982.variance_vanillaMC_ultraWeakGrad_sin_pos`.

## Source correspondence

From `main.tex` (`arXiv:2603.12982v2`):

- `\label{sec4.4:dloss}` and `\label{section:PINNs}` (Section 4.3, Strong Formulation,
  lines 623–642): `strongGradIntegrand`, `strongGradEstimator`, `strongGradEstimator_sq_le`,
  `integral_stratifiedMC_strongGrad`, `variance_le_secondMoment_stratifiedMC_strongGrad`,
  `secondMoment_stratifiedMC_strongGrad_le`, `variance_stratifiedMC_strongGrad_le`,
  `integral_vanillaMC_strongGrad`, `variance_le_secondMoment_vanillaMC_strongGrad`,
  `secondMoment_vanillaMC_strongGrad_le`, `variance_vanillaMC_strongGrad_le`,
  `tendsto_variance_strongGrad_vanillaMC_zero`, `tendsto_variance_strongGrad_stratifiedMC_zero`.
- `\label{sec:Loss_Discretization}`, and
  `\label{subsec:UzawaRitz1.0}` (Section 4.3, Weak Formulation and Footnote 1, lines 643–657):
  `weakGradIntegrand`, `weakGradIntegrand1D`, `paramResidual`, `hasDerivAt_paramResidual_zero`,
  `integral_vanillaMC_weakGrad_eq_zero`, `variance_vanillaMC_weakGrad_at_solution`,
  `integral_vanillaMC_weakGrad1D_eq_zero`, `variance_vanillaMC_weakGrad1D_at_solution`,
  `integral_weakGradIntegrand1D_sin_eq_zero`, `integral_vanillaMC_weakGrad1D_sin_eq_zero`,
  `variance_vanillaMC_weakGrad1D_sin`, `variance_vanillaMC_weakGrad1D_sin_pos`,
  `weakGrad1D_sin_productSpace_witness`.
- `\label{sec:Loss_Discretization}` and `\label{section:ultraweak}` (Section 4.3, Ultra-Weak,
  lines 658–668): `ultraWeakGradIntegrand`, `integral_vanillaMC_ultraWeakGrad_eq_zero`,
  `variance_vanillaMC_ultraWeakGrad_at_solution`, `integral_ultraWeakGradIntegrand_sin_eq_zero`,
  `integral_vanillaMC_ultraWeakGrad_sin_eq_zero`, `variance_vanillaMC_ultraWeakGrad_sin_pos`,
  `ultraWeakGrad_sin_productSpace_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_12982

open PaperLib MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Polynomial RealInnerProductSpace

/-! ### Strong Formulation Passive Variance Reduction -/

section StrongFormulationDefs

/-- Pointwise integrand $2 (B\delta(x) - r_k(x)) v(x)$ of the strong-form loss gradient along test
sensitivity $v = B(\partial_\theta \delta)$. -/
def strongGradIntegrand {E : Type*} (Bδ r_k v : E → ℝ) (x : E) : ℝ :=
  2 * (Bδ x - r_k x) * v x

/-- Weighted collocation estimator $\sum_i 2 w_i (B\delta(X_i(\omega)) - r_k(X_i(\omega)))
v(X_i(\omega))$ for the strong-form loss gradient. -/
def strongGradEstimator {E Ω_prob ι : Type*} [Fintype ι] (w : ι → ℝ) (Bδ r_k v : E → ℝ)
    (X : ι → Ω_prob → E) (ω : Ω_prob) : ℝ :=
  ∑ i : ι, 2 * w i * (Bδ (X i ω) - r_k (X i ω)) * v (X i ω)

theorem strongGradIntegrand_def {E : Type*} (Bδ r_k v : E → ℝ) (x : E) :
    strongGradIntegrand Bδ r_k v x = 2 * (Bδ x - r_k x) * v x := rfl

theorem strongGradEstimator_def {E Ω_prob ι : Type*} [Fintype ι] (w : ι → ℝ) (Bδ r_k v : E → ℝ)
    (X : ι → Ω_prob → E) (ω : Ω_prob) :
    strongGradEstimator w Bδ r_k v X ω =
      ∑ i : ι, 2 * w i * (Bδ (X i ω) - r_k (X i ω)) * v (X i ω) := rfl

@[simp, grind =] theorem strongGradIntegrand_self {E : Type*} (r_k v : E → ℝ) (x : E) :
    strongGradIntegrand r_k r_k v x = 0 := by simp [strongGradIntegrand_def]

@[simp, grind =] theorem strongGradIntegrand_zero_test {E : Type*} (Bδ r_k : E → ℝ) (x : E) :
    strongGradIntegrand Bδ r_k 0 x = 0 := by simp [strongGradIntegrand_def]

@[simp, grind =] theorem strongGradEstimator_zero_weights {E Ω_prob ι : Type*} [Fintype ι]
    (Bδ r_k v : E → ℝ) (X : ι → Ω_prob → E) (ω : Ω_prob) :
    strongGradEstimator (0 : ι → ℝ) Bδ r_k v X ω = 0 := by simp [strongGradEstimator_def]

@[simp, grind =] theorem strongGradEstimator_self {E Ω_prob ι : Type*} [Fintype ι] (w : ι → ℝ)
    (r_k v : E → ℝ) (X : ι → Ω_prob → E) (ω : Ω_prob) :
    strongGradEstimator w r_k r_k v X ω = 0 := by simp [strongGradEstimator_def]

@[simp, grind =] theorem strongGradEstimator_zero_test {E Ω_prob ι : Type*} [Fintype ι] (w : ι → ℝ)
    (Bδ r_k : E → ℝ) (X : ι → Ω_prob → E) (ω : Ω_prob) :
    strongGradEstimator w Bδ r_k 0 X ω = 0 := by simp [strongGradEstimator_def]

/-- Identification of the Vanilla Monte Carlo estimator of `strongGradIntegrand` with
`strongGradEstimator` at equal weights $w_i = \mathrm{vol}(\mathrm{Dom}) / N$. -/
theorem vanillaMCEstimator_strongGrad_eq {E Ω_prob : Type*} [MeasureSpace E] {N : ℕ}
    (Dom : Set E) (Bδ r_k v : E → ℝ) (X : Fin N → Ω_prob → E) (ω : Ω_prob) :
    Quadrature.vanillaMCEstimator Dom (strongGradIntegrand Bδ r_k v) X ω =
      strongGradEstimator (fun _ : Fin N ↦ volume.real Dom / N) Bδ r_k v X ω := by
  rw [Quadrature.vanillaMCEstimator_def, strongGradEstimator_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [strongGradIntegrand_def]; ring

/-- Identification of the Stratified Monte Carlo estimator of `strongGradIntegrand` with
`strongGradEstimator` indexed over $\Sigma k, \mathrm{Fin}(N_{\mathrm{str}}(k))$. -/
theorem stratifiedMCEstimator_strongGrad_eq {E Ω_prob κ : Type*} [MeasureSpace E] [Fintype κ]
    (I : κ → Set E) (N_str : κ → ℕ) (Bδ r_k v : E → ℝ)
    (X_str : ∀ k, Fin (N_str k) → Ω_prob → E) (ω : Ω_prob) :
    Quadrature.stratifiedMCEstimator I N_str (strongGradIntegrand Bδ r_k v) X_str ω =
      strongGradEstimator (fun p : Σ k : κ, Fin (N_str k) ↦ volume.real (I p.1) / N_str p.1)
        Bδ r_k v (fun p ↦ X_str p.1 p.2) ω := by
  rw [Quadrature.stratifiedMCEstimator_def, strongGradEstimator_def,
    ← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Quadrature.vanillaMCEstimator_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [strongGradIntegrand_def]; ring

/-- Pointwise weighted Cauchy-Schwarz inequality for `strongGradEstimator`: for $w_i \ge 0$,
$\bigl|\sum_i 2 w_i (B\delta(X_i(\omega)) - r_k(X_i(\omega))) v(X_i(\omega))\bigr|^2 \le
4 \bigl(\sum_i w_i |B\delta(X_i(\omega)) - r_k(X_i(\omega))|^2\bigr)
\bigl(\sum_i w_i |v(X_i(\omega))|^2\bigr)$. -/
theorem strongGradEstimator_sq_le {E Ω_prob ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i : ι, 0 ≤ w i) (Bδ r_k v : E → ℝ) (X : ι → Ω_prob → E) (ω : Ω_prob) :
    |strongGradEstimator w Bδ r_k v X ω| ^ 2 ≤
      4 * (∑ i : ι, w i * |Bδ (X i ω) - r_k (X i ω)| ^ 2) *
        (∑ i : ι, w i * |v (X i ω)| ^ 2) := by
  let a : ι → ℝ := fun i ↦ Real.sqrt (w i) * (Bδ (X i ω) - r_k (X i ω))
  let b : ι → ℝ := fun i ↦ Real.sqrt (w i) * v (X i ω)
  have hsum_eq : strongGradEstimator w Bδ r_k v X ω = 2 * ∑ i : ι, a i * b i := by
    rw [strongGradEstimator_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [a, b]
    calc 2 * w i * (Bδ (X i ω) - r_k (X i ω)) * v (X i ω)
        = 2 * ((Real.sqrt (w i) * Real.sqrt (w i)) *
            ((Bδ (X i ω) - r_k (X i ω)) * v (X i ω))) := by rw [Real.mul_self_sqrt (hw i)]; ring
      _ = 2 * (Real.sqrt (w i) * (Bδ (X i ω) - r_k (X i ω)) *
            (Real.sqrt (w i) * v (X i ω))) := by ring
  have ha_sq : ∑ i : ι, a i ^ 2 = ∑ i : ι, w i * |Bδ (X i ω) - r_k (X i ω)| ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by dsimp only [a]; rw [mul_pow, Real.sq_sqrt (hw i), sq_abs]
  have hb_sq : ∑ i : ι, b i ^ 2 = ∑ i : ι, w i * |v (X i ω)| ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by dsimp only [b]; rw [mul_pow, Real.sq_sqrt (hw i), sq_abs]
  rw [sq_abs, hsum_eq, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_assoc, ← ha_sq, ← hb_sq]
  exact mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b) (by norm_num)

end StrongFormulationDefs

section StratifiedStrongVariance

variable {E Ω_prob κ : Type*} [MeasureSpace E] [MeasurableSpace Ω_prob] {P : Measure Ω_prob}
  [Fintype κ]

private lemma ae_mem_of_isUniform {s : Set E} (hs : MeasurableSet s) {X : Ω_prob → E}
    (hX : pdf.IsUniform X s P) : ∀ᵐ ω ∂P, X ω ∈ s := by
  change P (X ⁻¹' sᶜ) = 0
  rw [hX.measure_preimage hs.compl, inter_compl_self, measure_empty, ENNReal.zero_div]

private lemma memLp_strongGradIntegrand {Dom : Set E} (hDom : MeasurableSet Dom)
    {Bδ r_k v : E → ℝ} {C : ℝ} (herr : MemLp (fun x ↦ Bδ x - r_k x) 2 (volume.restrict Dom))
    (hv_meas : AEStronglyMeasurable v (volume.restrict Dom)) (hv_bdd : ∀ x ∈ Dom, |v x| ≤ C) :
    MemLp (strongGradIntegrand Bδ r_k v) 2 (volume.restrict Dom) := by
  have hmeas : AEStronglyMeasurable (strongGradIntegrand Bδ r_k v) (volume.restrict Dom) :=
    (herr.aestronglyMeasurable.const_mul 2).mul hv_meas
  refine (herr.abs.const_mul (2 * |C|)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem hDom] with x hx
  simp only [strongGradIntegrand_def, Real.norm_eq_abs]
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  calc 2 * |Bδ x - r_k x| * |v x|
      ≤ 2 * |Bδ x - r_k x| * |C| :=
        mul_le_mul_of_nonneg_left ((hv_bdd x hx).trans (le_abs_self C)) (by positivity)
    _ = 2 * |C| * |Bδ x - r_k x| := by ring

private lemma memLp_stratifiedMC_strongGrad {I : κ → Set E} {Dom : Set E}
    (hDom : Dom = ⋃ k : κ, I k) (hmeas : ∀ k : κ, MeasurableSet (I k))
    (hvol : ∀ k : κ, 0 < volume (I k) ∧ volume (I k) < ⊤) {N_str : κ → ℕ}
    {Bδ r_k v : E → ℝ} {C : ℝ} (herr : MemLp (fun x ↦ Bδ x - r_k x) 2 (volume.restrict Dom))
    (hv_meas : AEStronglyMeasurable v (volume.restrict Dom)) (hv_bdd : ∀ x ∈ Dom, |v x| ≤ C)
    {X_str : ∀ k, Fin (N_str k) → Ω_prob → E} (hX : ∀ k j, pdf.IsUniform (X_str k j) (I k) P) :
    MemLp (Quadrature.stratifiedMCEstimator I N_str (strongGradIntegrand Bδ r_k v) X_str) 2 P := by
  have hL2 := memLp_strongGradIntegrand (hDom ▸ MeasurableSet.iUnion hmeas) herr hv_meas hv_bdd
  have heq : Quadrature.stratifiedMCEstimator I N_str (strongGradIntegrand Bδ r_k v) X_str =
      ∑ k : κ, Quadrature.vanillaMCEstimator (I k) (strongGradIntegrand Bδ r_k v) (X_str k) := by
    ext ω; simp [Quadrature.stratifiedMCEstimator_def, Finset.sum_apply]
  rw [heq]
  exact memLp_finsetSum' _ fun k _ ↦ Quadrature.memLp_vanillaMCEstimator (hvol k).1
    (hL2.mono_measure (Measure.restrict_mono (hDom ▸ subset_iUnion I k) le_rfl)) (hX k)

/-- Unbiasedness of the Stratified Monte Carlo strong-form gradient estimator over a finite
pairwise disjoint measurable partition $\mathrm{Dom} = \bigcup_k I_k$. -/
theorem integral_stratifiedMC_strongGrad {I : κ → Set E} {Dom : Set E}
    (hDom : Dom = ⋃ k : κ, I k) (hmeas : ∀ k : κ, MeasurableSet (I k))
    (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (I k₁) (I k₂))
    (hvol : ∀ k : κ, 0 < volume (I k) ∧ volume (I k) < ⊤)
    {N_str : κ → ℕ} (hN : ∀ k : κ, 1 ≤ N_str k) {Bδ r_k v : E → ℝ} {C : ℝ}
    (herr : MemLp (fun x ↦ Bδ x - r_k x) 2 (volume.restrict Dom))
    (hv_meas : AEStronglyMeasurable v (volume.restrict Dom)) (hv_bdd : ∀ x ∈ Dom, |v x| ≤ C)
    {X_str : ∀ k, Fin (N_str k) → Ω_prob → E} (hX : ∀ k j, pdf.IsUniform (X_str k j) (I k) P) :
    ∫ ω, Quadrature.stratifiedMCEstimator I N_str (strongGradIntegrand Bδ r_k v) X_str ω ∂P =
      ∫ x in Dom, strongGradIntegrand Bδ r_k v x := by
  have hDom_lt : volume Dom < ⊤ := hDom ▸
    (measure_iUnion_fintype_le volume I).trans_lt (ENNReal.sum_lt_top.2 fun k _ ↦ (hvol k).2)
  have hfin : IsFiniteMeasure (volume.restrict Dom) := ⟨by simp [hDom_lt]⟩
  exact Quadrature.integral_stratifiedMCEstimator hDom hmeas hdisj hvol hN
    ((memLp_strongGradIntegrand (hDom ▸ MeasurableSet.iUnion hmeas) herr hv_meas
      hv_bdd).integrable one_le_two) hX

/-- Variance-to-second-moment bound for the Stratified Monte Carlo strong-form gradient estimator:
$\mathrm{Var}_P[\widehat{g}_{\mathrm{strat}}] \le \mathbb{E}_P[|\widehat{g}_{\mathrm{strat}}|^2]$.
-/
theorem variance_le_secondMoment_stratifiedMC_strongGrad {I : κ → Set E} {Dom : Set E}
    (hDom : Dom = ⋃ k : κ, I k) (hmeas : ∀ k : κ, MeasurableSet (I k))
    (hvol : ∀ k : κ, 0 < volume (I k) ∧ volume (I k) < ⊤)
    {N_str : κ → ℕ} (hN : ∀ k : κ, 1 ≤ N_str k) {Bδ r_k v : E → ℝ} {C : ℝ}
    (herr : MemLp (fun x ↦ Bδ x - r_k x) 2 (volume.restrict Dom))
    (hv_meas : AEStronglyMeasurable v (volume.restrict Dom)) (hv_bdd : ∀ x ∈ Dom, |v x| ≤ C)
    {X_str : ∀ k, Fin (N_str k) → Ω_prob → E} (hX : ∀ k j, pdf.IsUniform (X_str k j) (I k) P) :
    Var[Quadrature.stratifiedMCEstimator I N_str (strongGradIntegrand Bδ r_k v) X_str; P] ≤
      ∫ ω, |Quadrature.stratifiedMCEstimator I N_str (strongGradIntegrand Bδ r_k v) X_str ω| ^ 2
        ∂P := by
  by_cases hκ : Nonempty κ
  · obtain ⟨k₀⟩ := hκ
    have hprob : IsProbabilityMeasure P :=
      (hX k₀ ⟨0, by have := hN k₀; omega⟩).isProbabilityMeasure (hvol k₀).1.ne' (hvol k₀).2.ne
    have hmem := memLp_stratifiedMC_strongGrad hDom hmeas hvol herr hv_meas hv_bdd hX
    simpa only [Pi.pow_apply, sq_abs] using variance_le_expectation_sq hmem.aestronglyMeasurable
  · have hemp : Finset.univ = (∅ : Finset κ) :=
      Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hκ)
    have hzero :
        Quadrature.stratifiedMCEstimator I N_str (strongGradIntegrand Bδ r_k v) X_str = 0 := by
      ext ω; simp [Quadrature.stratifiedMCEstimator_def, hemp]
    rw [hzero, variance_zero]; simp

/-- Second-moment passive bound for the Stratified Monte Carlo strong-form gradient estimator:
$\mathbb{E}_P[|\widehat{g}_{\mathrm{strat}}|^2] \le 4 C^2 \mathrm{vol}(\mathrm{Dom})
\int_{\mathrm{Dom}} |B\delta(x) - r_k(x)|^2\,dx$. -/
theorem secondMoment_stratifiedMC_strongGrad_le {I : κ → Set E} {Dom : Set E}
    (hDom : Dom = ⋃ k : κ, I k) (hmeas : ∀ k : κ, MeasurableSet (I k))
    (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (I k₁) (I k₂))
    (hvol : ∀ k : κ, 0 < volume (I k) ∧ volume (I k) < ⊤)
    {N_str : κ → ℕ} (hN : ∀ k : κ, 1 ≤ N_str k) {Bδ r_k v : E → ℝ} {C : ℝ}
    (herr : MemLp (fun x ↦ Bδ x - r_k x) 2 (volume.restrict Dom))
    (hv_meas : AEStronglyMeasurable v (volume.restrict Dom)) (hv_bdd : ∀ x ∈ Dom, |v x| ≤ C)
    {X_str : ∀ k, Fin (N_str k) → Ω_prob → E} (hX : ∀ k j, pdf.IsUniform (X_str k j) (I k) P) :
    ∫ ω, |Quadrature.stratifiedMCEstimator I N_str (strongGradIntegrand Bδ r_k v) X_str ω| ^ 2
        ∂P ≤
      4 * C ^ 2 * volume.real Dom * ∫ x in Dom, |Bδ x - r_k x| ^ 2 := by
  let ι := Σ k : κ, Fin (N_str k)
  let w : ι → ℝ := fun p ↦ volume.real (I p.1) / N_str p.1
  let X_flat : ι → Ω_prob → E := fun p ↦ X_str p.1 p.2
  let errSq : E → ℝ := fun x ↦ |Bδ x - r_k x| ^ 2
  have hw : ∀ p : ι, 0 ≤ w p := fun _ ↦ div_nonneg measureReal_nonneg (Nat.cast_nonneg _)
  have hsum_vol : ∑ k : κ, volume.real (I k) = volume.real Dom := by
    subst hDom
    rw [Measure.real, measure_iUnion hdisj hmeas, tsum_fintype,
      ENNReal.toReal_sum fun k _ ↦ (hvol k).2.ne]; rfl
  have hsum_w : ∑ p : ι, w p = volume.real Dom := by
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
    have hinner (k : κ) :
        ∑ _j : Fin (N_str k), volume.real (I k) / N_str k = volume.real (I k) := by
      have hNk0 : (N_str k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hN k; omega)
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hNk0]
    simp_rw [w, hinner, hsum_vol]
  have hmem_lhs :=
    (memLp_stratifiedMC_strongGrad hDom hmeas hvol herr hv_meas hv_bdd hX).abs.integrable_sq
  have herr_int : IntegrableOn errSq Dom volume := herr.abs.integrable_sq
  have hint_rhs : Integrable (fun ω ↦
      4 * C ^ 2 * volume.real Dom * Quadrature.stratifiedMCEstimator I N_str errSq X_str ω) P := by
    refine Integrable.const_mul ?_ _
    have heq : Quadrature.stratifiedMCEstimator I N_str errSq X_str =
        fun ω ↦ ∑ k : κ, Quadrature.vanillaMCEstimator (I k) errSq (X_str k) ω := by
      ext ω; rw [Quadrature.stratifiedMCEstimator_def]
    rw [heq]
    exact integrable_finsetSum _ fun k _ ↦ Quadrature.integrable_vanillaMCEstimator (hvol k).1
      (herr_int.mono_set (hDom ▸ subset_iUnion I k)) (hX k)
  have hae_mem : ∀ᵐ ω ∂P, ∀ p : ι, X_flat p ω ∈ Dom :=
    ae_all_iff.2 fun p ↦ (ae_mem_of_isUniform (hmeas p.1) (hX p.1 p.2)).mono fun _ hω ↦
      hDom ▸ mem_iUnion.2 ⟨p.1, hω⟩
  have hae_le : ∀ᵐ ω ∂P,
      |Quadrature.stratifiedMCEstimator I N_str (strongGradIntegrand Bδ r_k v) X_str ω| ^ 2 ≤
        4 * C ^ 2 * volume.real Dom * Quadrature.stratifiedMCEstimator I N_str errSq X_str ω := by
    filter_upwards [hae_mem] with ω hω
    rw [stratifiedMCEstimator_strongGrad_eq]
    have hv_sum : ∑ p : ι, w p * |v (X_flat p ω)| ^ 2 ≤ volume.real Dom * C ^ 2 := by
      calc ∑ p : ι, w p * |v (X_flat p ω)| ^ 2
          ≤ ∑ p : ι, w p * C ^ 2 := Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) (hv_bdd _ (hω p)) 2) (hw p)
        _ = volume.real Dom * C ^ 2 := by rw [← Finset.sum_mul, hsum_w]
    have herr_eq : ∑ p : ι, w p * |Bδ (X_flat p ω) - r_k (X_flat p ω)| ^ 2 =
        Quadrature.stratifiedMCEstimator I N_str errSq X_str ω := by
      rw [Quadrature.stratifiedMCEstimator_def, ← Finset.univ_sigma_univ, Finset.sum_sigma]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [w, X_flat, errSq, Quadrature.vanillaMCEstimator_def, Finset.mul_sum]
    refine (strongGradEstimator_sq_le hw Bδ r_k v X_flat ω).trans ?_
    refine (mul_le_mul_of_nonneg_left hv_sum (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun p _ ↦ mul_nonneg (hw p) (sq_nonneg _)))).trans_eq ?_
    rw [herr_eq]; ring
  calc ∫ ω, |Quadrature.stratifiedMCEstimator I N_str (strongGradIntegrand Bδ r_k v) X_str ω| ^ 2 ∂P
      ≤ ∫ ω, 4 * C ^ 2 * volume.real Dom *
          Quadrature.stratifiedMCEstimator I N_str errSq X_str ω ∂P :=
        integral_mono_ae hmem_lhs hint_rhs hae_le
    _ = 4 * C ^ 2 * volume.real Dom * ∫ x in Dom, |Bδ x - r_k x| ^ 2 := by
        rw [integral_const_mul,
          Quadrature.integral_stratifiedMCEstimator hDom hmeas hdisj hvol hN herr_int hX]

/-- Passive variance upper bound for the Stratified Monte Carlo strong-form gradient estimator:
$\mathrm{Var}_P[\widehat{g}_{\mathrm{strat}}] \le 4 C^2 \mathrm{vol}(\mathrm{Dom})
\int_{\mathrm{Dom}} |B\delta(x) - r_k(x)|^2\,dx$. -/
theorem variance_stratifiedMC_strongGrad_le {I : κ → Set E} {Dom : Set E}
    (hDom : Dom = ⋃ k : κ, I k) (hmeas : ∀ k : κ, MeasurableSet (I k))
    (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (I k₁) (I k₂))
    (hvol : ∀ k : κ, 0 < volume (I k) ∧ volume (I k) < ⊤)
    {N_str : κ → ℕ} (hN : ∀ k : κ, 1 ≤ N_str k) {Bδ r_k v : E → ℝ} {C : ℝ}
    (herr : MemLp (fun x ↦ Bδ x - r_k x) 2 (volume.restrict Dom))
    (hv_meas : AEStronglyMeasurable v (volume.restrict Dom)) (hv_bdd : ∀ x ∈ Dom, |v x| ≤ C)
    {X_str : ∀ k, Fin (N_str k) → Ω_prob → E} (hX : ∀ k j, pdf.IsUniform (X_str k j) (I k) P) :
    Var[Quadrature.stratifiedMCEstimator I N_str (strongGradIntegrand Bδ r_k v) X_str; P] ≤
      4 * C ^ 2 * volume.real Dom * ∫ x in Dom, |Bδ x - r_k x| ^ 2 :=
  (variance_le_secondMoment_stratifiedMC_strongGrad hDom hmeas hvol hN herr hv_meas hv_bdd
    hX).trans
    (secondMoment_stratifiedMC_strongGrad_le hDom hmeas hdisj hvol hN herr hv_meas hv_bdd hX)

/-- Passive variance reduction for the Stratified Monte Carlo strong-form gradient estimator: as
$\int_{\mathrm{Dom}} |B\delta_m(x) - r_k(x)|^2\,dx \to 0$ ($m \to \infty$) with $|v_m(x)| \le C$,
the stratified gradient estimator variance tends to $0$. -/
theorem tendsto_variance_strongGrad_stratifiedMC_zero {I : κ → Set E} {Dom : Set E}
    (hDom : Dom = ⋃ k : κ, I k) (hmeas : ∀ k : κ, MeasurableSet (I k))
    (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (I k₁) (I k₂))
    (hvol : ∀ k : κ, 0 < volume (I k) ∧ volume (I k) < ⊤)
    {N_str : κ → ℕ} (hN : ∀ k : κ, 1 ≤ N_str k)
    {Bδ_seq v : ℕ → E → ℝ} {r_k : E → ℝ} {C : ℝ}
    (herr : ∀ m, MemLp (fun x ↦ Bδ_seq m x - r_k x) 2 (volume.restrict Dom))
    (hv_meas : ∀ m, AEStronglyMeasurable (v m) (volume.restrict Dom))
    (hv_bdd : ∀ m, ∀ x ∈ Dom, |v m x| ≤ C) {X_str : ∀ k, Fin (N_str k) → Ω_prob → E}
    (hX : ∀ k j, pdf.IsUniform (X_str k j) (I k) P)
    (hconv : Tendsto (fun m ↦ ∫ x in Dom, |Bδ_seq m x - r_k x| ^ 2) atTop (nhds 0)) :
    Tendsto (fun m ↦ Var[Quadrature.stratifiedMCEstimator I N_str
      (strongGradIntegrand (Bδ_seq m) r_k (v m)) X_str; P]) atTop (nhds 0) := by
  have hupper : Tendsto (fun m ↦
      4 * C ^ 2 * volume.real Dom * ∫ x in Dom, |Bδ_seq m x - r_k x| ^ 2) atTop (nhds 0) := by
    simpa only [mul_zero] using hconv.const_mul (4 * C ^ 2 * volume.real Dom)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ variance_nonneg _ _)
    (fun m ↦ variance_stratifiedMC_strongGrad_le hDom hmeas hdisj hvol hN (herr m) (hv_meas m)
      (hv_bdd m) hX)

end StratifiedStrongVariance

section VanillaStrongVariance

private lemma stratifiedMC_unit_eq {E Ω_prob : Type*} [MeasureSpace E] {N : ℕ} (Dom : Set E)
    (L : E → ℝ) (X : Fin N → Ω_prob → E) :
    Quadrature.stratifiedMCEstimator (fun _ : Unit ↦ Dom) (fun _ : Unit ↦ N) L
      (fun _ : Unit ↦ X) = Quadrature.vanillaMCEstimator Dom L X := by
  ext ω; simp [Quadrature.stratifiedMCEstimator_def]

variable {E Ω_prob : Type*} [MeasureSpace E] [MeasurableSpace Ω_prob] {P : Measure Ω_prob}

/-- Unbiasedness of the Vanilla Monte Carlo strong-form gradient estimator on a measurable domain
$\mathrm{Dom}$ with $0 < \mathrm{vol}(\mathrm{Dom}) < \infty$, $B\delta - r_k \in
L^2(\mathrm{Dom})$, and $|v(x)| \le C$. -/
theorem integral_vanillaMC_strongGrad {N : ℕ} (hN : 1 ≤ N) {Dom : Set E} (hDom : MeasurableSet Dom)
    (hs0 : 0 < volume Dom) (hst : volume Dom < ⊤) {Bδ r_k v : E → ℝ} {C : ℝ}
    (herr : MemLp (fun x ↦ Bδ x - r_k x) 2 (volume.restrict Dom))
    (hv_meas : AEStronglyMeasurable v (volume.restrict Dom)) (hv_bdd : ∀ x ∈ Dom, |v x| ≤ C)
    {X : Fin N → Ω_prob → E} (hX : ∀ i : Fin N, pdf.IsUniform (X i) Dom P) :
    ∫ ω, Quadrature.vanillaMCEstimator Dom (strongGradIntegrand Bδ r_k v) X ω ∂P =
      ∫ x in Dom, strongGradIntegrand Bδ r_k v x := by
  simp_rw [← congrFun (stratifiedMC_unit_eq Dom _ X)]
  exact integral_stratifiedMC_strongGrad (iUnion_const Dom).symm (fun _ ↦ hDom)
    (fun _ _ hne ↦ (hne (Subsingleton.elim _ _)).elim) (fun _ ↦ ⟨hs0, hst⟩) (fun _ ↦ hN)
    herr hv_meas hv_bdd fun _ ↦ hX

/-- Variance-to-second-moment bound for the Vanilla Monte Carlo strong-form gradient estimator:
$\mathrm{Var}_P[\widehat{g}_{\mathrm{MC}}] \le \mathbb{E}_P[|\widehat{g}_{\mathrm{MC}}|^2]$. -/
theorem variance_le_secondMoment_vanillaMC_strongGrad {N : ℕ} (hN : 1 ≤ N) {Dom : Set E}
    (hDom : MeasurableSet Dom) (hs0 : 0 < volume Dom) (hst : volume Dom < ⊤)
    {Bδ r_k v : E → ℝ} {C : ℝ} (herr : MemLp (fun x ↦ Bδ x - r_k x) 2 (volume.restrict Dom))
    (hv_meas : AEStronglyMeasurable v (volume.restrict Dom)) (hv_bdd : ∀ x ∈ Dom, |v x| ≤ C)
    {X : Fin N → Ω_prob → E} (hX : ∀ i : Fin N, pdf.IsUniform (X i) Dom P) :
    Var[Quadrature.vanillaMCEstimator Dom (strongGradIntegrand Bδ r_k v) X; P] ≤
      ∫ ω, |Quadrature.vanillaMCEstimator Dom (strongGradIntegrand Bδ r_k v) X ω| ^ 2 ∂P := by
  rw [← stratifiedMC_unit_eq Dom _ X]
  exact variance_le_secondMoment_stratifiedMC_strongGrad (iUnion_const Dom).symm (fun _ ↦ hDom)
    (fun _ ↦ ⟨hs0, hst⟩) (fun _ ↦ hN) herr hv_meas hv_bdd fun _ ↦ hX

/-- Second-moment passive bound for the Vanilla Monte Carlo strong-form gradient estimator:
$\mathbb{E}_P[|\widehat{g}_{\mathrm{MC}}|^2] \le 4 C^2 \mathrm{vol}(\mathrm{Dom})
\int_{\mathrm{Dom}} |B\delta(x) - r_k(x)|^2\,dx$. -/
theorem secondMoment_vanillaMC_strongGrad_le {N : ℕ} (hN : 1 ≤ N) {Dom : Set E}
    (hDom : MeasurableSet Dom) (hs0 : 0 < volume Dom) (hst : volume Dom < ⊤)
    {Bδ r_k v : E → ℝ} {C : ℝ} (herr : MemLp (fun x ↦ Bδ x - r_k x) 2 (volume.restrict Dom))
    (hv_meas : AEStronglyMeasurable v (volume.restrict Dom)) (hv_bdd : ∀ x ∈ Dom, |v x| ≤ C)
    {X : Fin N → Ω_prob → E} (hX : ∀ i : Fin N, pdf.IsUniform (X i) Dom P) :
    ∫ ω, |Quadrature.vanillaMCEstimator Dom (strongGradIntegrand Bδ r_k v) X ω| ^ 2 ∂P ≤
      4 * C ^ 2 * volume.real Dom * ∫ x in Dom, |Bδ x - r_k x| ^ 2 := by
  simp_rw [← congrFun (stratifiedMC_unit_eq Dom _ X)]
  exact secondMoment_stratifiedMC_strongGrad_le (iUnion_const Dom).symm (fun _ ↦ hDom)
    (fun _ _ hne ↦ (hne (Subsingleton.elim _ _)).elim) (fun _ ↦ ⟨hs0, hst⟩) (fun _ ↦ hN)
    herr hv_meas hv_bdd fun _ ↦ hX

/-- Passive variance upper bound for the Vanilla Monte Carlo strong-form gradient estimator:
$\mathrm{Var}_P[\widehat{g}_{\mathrm{MC}}] \le 4 C^2 \mathrm{vol}(\mathrm{Dom})
\int_{\mathrm{Dom}} |B\delta(x) - r_k(x)|^2\,dx$. -/
theorem variance_vanillaMC_strongGrad_le {N : ℕ} (hN : 1 ≤ N) {Dom : Set E}
    (hDom : MeasurableSet Dom) (hs0 : 0 < volume Dom) (hst : volume Dom < ⊤)
    {Bδ r_k v : E → ℝ} {C : ℝ} (herr : MemLp (fun x ↦ Bδ x - r_k x) 2 (volume.restrict Dom))
    (hv_meas : AEStronglyMeasurable v (volume.restrict Dom)) (hv_bdd : ∀ x ∈ Dom, |v x| ≤ C)
    {X : Fin N → Ω_prob → E} (hX : ∀ i : Fin N, pdf.IsUniform (X i) Dom P) :
    Var[Quadrature.vanillaMCEstimator Dom (strongGradIntegrand Bδ r_k v) X; P] ≤
      4 * C ^ 2 * volume.real Dom * ∫ x in Dom, |Bδ x - r_k x| ^ 2 :=
  (variance_le_secondMoment_vanillaMC_strongGrad hN hDom hs0 hst herr hv_meas hv_bdd hX).trans
    (secondMoment_vanillaMC_strongGrad_le hN hDom hs0 hst herr hv_meas hv_bdd hX)

/-- Passive variance reduction for the Vanilla Monte Carlo strong-form gradient estimator: as
$\int_{\mathrm{Dom}} |B\delta_m(x) - r_k(x)|^2\,dx \to 0$ ($m \to \infty$) with $|v_m(x)| \le C$,
the Vanilla Monte Carlo gradient estimator variance tends to $0$. -/
theorem tendsto_variance_strongGrad_vanillaMC_zero {N : ℕ} (hN : 1 ≤ N) {Dom : Set E}
    (hDom : MeasurableSet Dom) (hs0 : 0 < volume Dom) (hst : volume Dom < ⊤)
    {Bδ_seq v : ℕ → E → ℝ} {r_k : E → ℝ} {C : ℝ}
    (herr : ∀ m, MemLp (fun x ↦ Bδ_seq m x - r_k x) 2 (volume.restrict Dom))
    (hv_meas : ∀ m, AEStronglyMeasurable (v m) (volume.restrict Dom))
    (hv_bdd : ∀ m, ∀ x ∈ Dom, |v m x| ≤ C) {X : Fin N → Ω_prob → E}
    (hX : ∀ i : Fin N, pdf.IsUniform (X i) Dom P)
    (hconv : Tendsto (fun m ↦ ∫ x in Dom, |Bδ_seq m x - r_k x| ^ 2) atTop (nhds 0)) :
    Tendsto (fun m ↦
      Var[Quadrature.vanillaMCEstimator Dom (strongGradIntegrand (Bδ_seq m) r_k (v m)) X; P])
      atTop (nhds 0) := by
  simp_rw [← stratifiedMC_unit_eq Dom _ X]
  exact tendsto_variance_strongGrad_stratifiedMC_zero (iUnion_const Dom).symm (fun _ ↦ hDom)
    (fun _ _ hne ↦ (hne (Subsingleton.elim _ _)).elim) (fun _ ↦ ⟨hs0, hst⟩) (fun _ ↦ hN)
    herr hv_meas hv_bdd (fun _ ↦ hX) hconv

end VanillaStrongVariance

/-! ### Weak Formulation Persistent Variance and Parameter Sensitivity -/

section WeakFormulationVariance

/-- Pointwise integrand $\langle \nabla u(x), \nabla v(x) \rangle_{\mathbb{R}} - f(x) v(x)$ of the
elliptic weak-form loss gradient on $d$-dimensional Euclidean space $\mathbb{R}^d$. -/
def weakGradIntegrand {d : ℕ} (gradU gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪gradU x, gradV x⟫ - f x * v x

/-- Pointwise integrand $u'(x) v'(x) - f(x) v(x)$ of the 1D Poisson weak-form loss gradient. -/
def weakGradIntegrand1D (u' f v v' : ℝ → ℝ) (x : ℝ) : ℝ :=
  u' x * v' x - f x * v x

/-- Linear single-parameter residual ansatz $r(x; \theta) = \theta \varphi(x)$ illustrating
non-vanishing parameter sensitivity $\partial_\theta r(x; 0) = \varphi(x)$ at $\theta = 0$. -/
def paramResidual {E : Type*} (φ : E → ℝ) (θ : ℝ) (x : E) : ℝ :=
  θ * φ x

theorem weakGradIntegrand_def {d : ℕ}
    (gradU gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    weakGradIntegrand gradU gradV f v x = ⟪gradU x, gradV x⟫ - f x * v x := rfl

theorem weakGradIntegrand1D_def (u' f v v' : ℝ → ℝ) (x : ℝ) :
    weakGradIntegrand1D u' f v v' x = u' x * v' x - f x * v x := rfl

theorem paramResidual_def {E : Type*} (φ : E → ℝ) (θ : ℝ) (x : E) :
    paramResidual φ θ x = θ * φ x := rfl

@[simp, grind =] theorem weakGradIntegrand_zero_test {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    weakGradIntegrand gradU 0 f 0 x = 0 := by simp [weakGradIntegrand_def]

@[simp, grind =] theorem weakGradIntegrand1D_zero_test (u' f : ℝ → ℝ) (x : ℝ) :
    weakGradIntegrand1D u' f 0 0 x = 0 := by simp [weakGradIntegrand1D_def]

@[simp, grind =] theorem paramResidual_zero {E : Type*} (φ : E → ℝ) :
    paramResidual φ 0 = 0 := by ext x; simp [paramResidual_def]

/-- At the optimum $\theta = 0$ where `paramResidual φ 0 = 0`, the derivative with respect to the
parameter $\theta$ equals the sensitivity mode $\varphi(x)$. -/
theorem hasDerivAt_paramResidual_zero {E : Type*} (φ : E → ℝ) (x : E) :
    HasDerivAt (fun θ ↦ paramResidual φ θ x) (φ x) 0 := by
  convert (hasDerivAt_id' (0 : ℝ)).const_mul (φ x) using 1
  · ext θ; rw [paramResidual_def, mul_comm]
  · ring

/-- Whenever $\varphi \ne 0$, the parameter sensitivity $x \mapsto \partial_\theta r(x; \theta)
|_{\theta = 0}$ of `paramResidual φ` is non-zero even though `paramResidual φ 0 = 0`. -/
theorem deriv_paramResidual_zero_ne_zero {E : Type*} {φ : E → ℝ} (hφ : φ ≠ 0) :
    (fun x ↦ deriv (fun θ ↦ paramResidual φ θ x) 0) ≠ 0 := by
  have heq : (fun x ↦ deriv (fun θ ↦ paramResidual φ θ x) 0) = φ := by
    ext x; exact (hasDerivAt_paramResidual_zero φ x).deriv
  rwa [heq]

private lemma integral_vanillaMC_eq_zero_of_sol {E Ω_prob : Type*} [MeasureSpace E]
    [MeasurableSpace Ω_prob] {P : Measure Ω_prob} {N : ℕ} (hN : 1 ≤ N) {Dom : Set E}
    (hs0 : 0 < volume Dom) (hst : volume Dom < ⊤) {g : E → ℝ}
    (hg : MemLp g 2 (volume.restrict Dom)) (hsol : ∫ x in Dom, g x = 0)
    {X : Fin N → Ω_prob → E} (hX : ∀ i : Fin N, pdf.IsUniform (X i) Dom P) :
    ∫ ω, Quadrature.vanillaMCEstimator Dom g X ω ∂P = 0 := by
  have hfin : IsFiniteMeasure (volume.restrict Dom) := ⟨by simp [hst]⟩
  rw [Quadrature.integral_vanillaMCEstimator hN hs0 hst (hg.integrable one_le_two) hX, hsol]

private lemma variance_vanillaMC_at_sol {E Ω_prob : Type*} [MeasureSpace E]
    [MeasurableSpace Ω_prob] {P : Measure Ω_prob} {N : ℕ} (hN : 1 ≤ N) {Dom : Set E}
    (hs0 : 0 < volume Dom) (hst : volume Dom < ⊤) {g : E → ℝ}
    (hg : MemLp g 2 (volume.restrict Dom)) (hsol : ∫ x in Dom, g x = 0)
    {X : Fin N → Ω_prob → E} (hX : ∀ i : Fin N, pdf.IsUniform (X i) Dom P)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) :
    Var[Quadrature.vanillaMCEstimator Dom g X; P] =
      (volume.real Dom / N) * ∫ x in Dom, |g x| ^ 2 := by
  rw [Quadrature.variance_vanillaMCEstimator hN hs0 hst hX hindep hg, hsol]
  simp_rw [sq_abs]; ring

/-- At any weak solution where $\int_{\mathrm{Dom}} (\langle \nabla u, \nabla v \rangle - f v) =
0$, the Vanilla Monte Carlo weak-gradient estimator has zero expectation. -/
theorem integral_vanillaMC_weakGrad_eq_zero {d : ℕ} {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} {N : ℕ} (hN : 1 ≤ N) {Dom : Set (EuclideanSpace ℝ (Fin d))}
    (hs0 : 0 < volume Dom) (hst : volume Dom < ⊤)
    {gradU gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL2 : MemLp (weakGradIntegrand gradU gradV f v) 2 (volume.restrict Dom))
    (hsol : ∫ x in Dom, weakGradIntegrand gradU gradV f v x = 0)
    {X : Fin N → Ω_prob → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ i : Fin N, pdf.IsUniform (X i) Dom P) :
    ∫ ω, Quadrature.vanillaMCEstimator Dom (weakGradIntegrand gradU gradV f v) X ω ∂P = 0 :=
  integral_vanillaMC_eq_zero_of_sol hN hs0 hst hL2 hsol hX

/-- Exact second-moment variance formula for the Vanilla Monte Carlo weak-gradient estimator at a
weak solution on $\mathbb{R}^d$. -/
theorem variance_vanillaMC_weakGrad_at_solution {d : ℕ} {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} {N : ℕ} (hN : 1 ≤ N) {Dom : Set (EuclideanSpace ℝ (Fin d))}
    (hs0 : 0 < volume Dom) (hst : volume Dom < ⊤)
    {gradU gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL2 : MemLp (weakGradIntegrand gradU gradV f v) 2 (volume.restrict Dom))
    (hsol : ∫ x in Dom, weakGradIntegrand gradU gradV f v x = 0)
    {X : Fin N → Ω_prob → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ i : Fin N, pdf.IsUniform (X i) Dom P)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) :
    Var[Quadrature.vanillaMCEstimator Dom (weakGradIntegrand gradU gradV f v) X; P] =
      (volume.real Dom / N) * ∫ x in Dom, |weakGradIntegrand gradU gradV f v x| ^ 2 :=
  variance_vanillaMC_at_sol hN hs0 hst hL2 hsol hX hindep

/-- At any 1D weak solution where $\int_{\mathrm{Dom}} (u' v' - f v) = 0$, the Vanilla Monte Carlo
weak-gradient estimator has zero expectation. -/
theorem integral_vanillaMC_weakGrad1D_eq_zero {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} {N : ℕ} (hN : 1 ≤ N) {Dom : Set ℝ} (hs0 : 0 < volume Dom)
    (hst : volume Dom < ⊤) {u' f v v' : ℝ → ℝ}
    (hL2 : MemLp (weakGradIntegrand1D u' f v v') 2 (volume.restrict Dom))
    (hsol : ∫ x in Dom, weakGradIntegrand1D u' f v v' x = 0)
    {X : Fin N → Ω_prob → ℝ} (hX : ∀ i : Fin N, pdf.IsUniform (X i) Dom P) :
    ∫ ω, Quadrature.vanillaMCEstimator Dom (weakGradIntegrand1D u' f v v') X ω ∂P = 0 :=
  integral_vanillaMC_eq_zero_of_sol hN hs0 hst hL2 hsol hX

/-- Exact second-moment variance formula for the 1D Vanilla Monte Carlo weak-gradient estimator at
a weak solution. -/
theorem variance_vanillaMC_weakGrad1D_at_solution {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} {N : ℕ} (hN : 1 ≤ N) {Dom : Set ℝ} (hs0 : 0 < volume Dom)
    (hst : volume Dom < ⊤) {u' f v v' : ℝ → ℝ}
    (hL2 : MemLp (weakGradIntegrand1D u' f v v') 2 (volume.restrict Dom))
    (hsol : ∫ x in Dom, weakGradIntegrand1D u' f v v' x = 0)
    {X : Fin N → Ω_prob → ℝ} (hX : ∀ i : Fin N, pdf.IsUniform (X i) Dom P)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) :
    Var[Quadrature.vanillaMCEstimator Dom (weakGradIntegrand1D u' f v v') X; P] =
      (volume.real Dom / N) * ∫ x in Dom, |weakGradIntegrand1D u' f v v' x| ^ 2 :=
  variance_vanillaMC_at_sol hN hs0 hst hL2 hsol hX hindep

/-- Integration-by-parts verification that any classical solution of $-u'' = f$ on $[-1, 1]$
satisfies $\int_{(-1, 1)} (u' v' - f v)\,dx = 0$ against every $C^1$ test function $v$ vanishing
at $\pm 1$. -/
theorem integral_weakGradIntegrand1D_of_hasDerivAt {u' f v v' : ℝ → ℝ}
    (hu' : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt u' (-f x) x)
    (hv : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt v (v' x) x)
    (hint : IntervalIntegrable (weakGradIntegrand1D u' f v v') volume (-1) 1)
    (hv_left : v (-1) = 0) (hv_right : v 1 = 0) :
    ∫ x in Ioo (-1 : ℝ) 1, weakGradIntegrand1D u' f v v' x = 0 := by
  have hderiv : ∀ x ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t ↦ u' t * v t) (weakGradIntegrand1D u' f v v' x) x := fun x hx ↦ by
    convert (hu' x hx).mul (hv x hx) using 1; rw [weakGradIntegrand1D_def]; ring
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hv_left, hv_right]
  ring

private lemma hasDerivAt_sin_pi_mul (x : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (Real.pi * t)) (Real.pi * Real.cos (Real.pi * x)) x := by
  convert ((hasDerivAt_id' x).const_mul Real.pi).sin using 1; ring

private lemma hasDerivAt_pi_cos_pi_mul (x : ℝ) :
    HasDerivAt (fun t ↦ Real.pi * Real.cos (Real.pi * t))
      (-(Real.pi ^ 2 * Real.sin (Real.pi * x))) x := by
  convert (((hasDerivAt_id' x).const_mul Real.pi).cos).const_mul Real.pi using 1; ring

private lemma memLp_continuous_Ioo_neg_one_one {g : ℝ → ℝ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
  (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2
    (((hg.pow 2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self)

private lemma isUniform_and_indep_pi_Ioo_neg_one_one (N : ℕ) :
    let P : Measure (Fin N → ℝ) := Measure.pi fun _ ↦ volume[|Ioo (-1 : ℝ) 1]
    (∀ i : Fin N, pdf.IsUniform (fun ω : Fin N → ℝ ↦ ω i) (Ioo (-1 : ℝ) 1) P) ∧
      Pairwise fun i j : Fin N ↦
        IndepFun (fun ω : Fin N → ℝ ↦ ω i) (fun ω : Fin N → ℝ ↦ ω j) P := by
  intro P
  have hs0 : (0 : ℝ≥0∞) < volume (Ioo (-1 : ℝ) 1) := by simp
  have hst : volume (Ioo (-1 : ℝ) 1) < ⊤ := by simp
  have hprob : IsProbabilityMeasure (volume[|Ioo (-1 : ℝ) 1]) :=
    cond_isProbabilityMeasure_of_finite hs0.ne' hst.ne
  refine ⟨fun i ↦ (measurePreserving_eval (fun _ : Fin N ↦ volume[|Ioo (-1 : ℝ) 1]) i).hasLaw, ?_⟩
  have hi := iIndepFun_pi (μ := fun _ : Fin N ↦ volume[|Ioo (-1 : ℝ) 1])
    (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)
  exact fun _ _ hij ↦ hi.indepFun hij

/-- Weak-solution verification on $(-1, 1)$ for $u^*(x) = \sin(\pi x)$, $(u^*)'(x) = \pi \cos(\pi
x)$, $f(x) = \pi^2 \sin(\pi x)$, and test mode $v(x) = \sin(\pi x)$. -/
theorem integral_weakGradIntegrand1D_sin_eq_zero :
    ∫ x in Ioo (-1 : ℝ) 1,
      weakGradIntegrand1D (fun x ↦ Real.pi * Real.cos (Real.pi * x))
        (fun x ↦ Real.pi ^ 2 * Real.sin (Real.pi * x))
        (fun x ↦ Real.sin (Real.pi * x)) (fun x ↦ Real.pi * Real.cos (Real.pi * x)) x = 0 := by
  set g := weakGradIntegrand1D (fun x ↦ Real.pi * Real.cos (Real.pi * x))
    (fun x ↦ Real.pi ^ 2 * Real.sin (Real.pi * x))
    (fun x ↦ Real.sin (Real.pi * x)) (fun x ↦ Real.pi * Real.cos (Real.pi * x))
  have hcont : Continuous g := by dsimp [g]; unfold weakGradIntegrand1D; fun_prop
  exact integral_weakGradIntegrand1D_of_hasDerivAt (fun x _ ↦ hasDerivAt_pi_cos_pi_mul x)
    (fun x _ ↦ hasDerivAt_sin_pi_mul x) (hcont.intervalIntegrable (-1) 1) (by simp) (by simp)

/-- Zero expectation of the Vanilla Monte Carlo weak-gradient estimator at $u^*(x) = \sin(\pi x)$
with test mode $v(x) = \sin(\pi x)$ on $(-1, 1)$. -/
theorem integral_vanillaMC_weakGrad1D_sin_eq_zero {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} {N : ℕ} (hN : 1 ≤ N) {X : Fin N → Ω_prob → ℝ}
    (hX : ∀ i : Fin N, pdf.IsUniform (X i) (Ioo (-1 : ℝ) 1) P) :
    ∫ ω, Quadrature.vanillaMCEstimator (Ioo (-1 : ℝ) 1)
      (weakGradIntegrand1D (fun x ↦ Real.pi * Real.cos (Real.pi * x))
        (fun x ↦ Real.pi ^ 2 * Real.sin (Real.pi * x))
        (fun x ↦ Real.sin (Real.pi * x))
        (fun x ↦ Real.pi * Real.cos (Real.pi * x))) X ω ∂P = 0 := by
  set g := weakGradIntegrand1D (fun x ↦ Real.pi * Real.cos (Real.pi * x))
    (fun x ↦ Real.pi ^ 2 * Real.sin (Real.pi * x))
    (fun x ↦ Real.sin (Real.pi * x)) (fun x ↦ Real.pi * Real.cos (Real.pi * x))
  have hcont : Continuous g := by dsimp [g]; unfold weakGradIntegrand1D; fun_prop
  exact integral_vanillaMC_weakGrad1D_eq_zero hN (by simp) (by simp)
    (memLp_continuous_Ioo_neg_one_one hcont) integral_weakGradIntegrand1D_sin_eq_zero hX

/-- Exact persistent variance $\mathrm{Var}_P[\widehat{g}] = \frac{2 \pi^4}{N}$ of the Vanilla
Monte Carlo weak-gradient estimator at $u^*(x) = \sin(\pi x)$ with $v(x) = \sin(\pi x)$ on
$(-1, 1)$. -/
theorem variance_vanillaMC_weakGrad1D_sin {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} {N : ℕ} (hN : 1 ≤ N) {X : Fin N → Ω_prob → ℝ}
    (hX : ∀ i : Fin N, pdf.IsUniform (X i) (Ioo (-1 : ℝ) 1) P)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) :
    Var[Quadrature.vanillaMCEstimator (Ioo (-1 : ℝ) 1)
      (weakGradIntegrand1D (fun x ↦ Real.pi * Real.cos (Real.pi * x))
        (fun x ↦ Real.pi ^ 2 * Real.sin (Real.pi * x))
        (fun x ↦ Real.sin (Real.pi * x)) (fun x ↦ Real.pi * Real.cos (Real.pi * x))) X; P] =
      2 * Real.pi ^ 4 / N := by
  let g := weakGradIntegrand1D (fun x ↦ Real.pi * Real.cos (Real.pi * x))
    (fun x ↦ Real.pi ^ 2 * Real.sin (Real.pi * x))
    (fun x ↦ Real.sin (Real.pi * x)) (fun x ↦ Real.pi * Real.cos (Real.pi * x))
  have hcont : Continuous g := by dsimp [g]; unfold weakGradIntegrand1D; fun_prop
  rw [variance_vanillaMC_weakGrad1D_at_solution hN (by simp) (by simp)
    (memLp_continuous_Ioo_neg_one_one hcont) integral_weakGradIntegrand1D_sin_eq_zero hX hindep]
  have hvol : volume.real (Ioo (-1 : ℝ) 1) = 2 := by
    simp [Measure.real, Real.volume_Ioo]; norm_num
  have hg_sq (x : ℝ) :
      |g x| ^ 2 = (Real.pi ^ 4 / 2) + (Real.pi ^ 4 / 2) * Real.cos (4 * Real.pi * x) := by
    have hcs : Real.cos (Real.pi * x) ^ 2 - Real.sin (Real.pi * x) ^ 2 =
        Real.cos (2 * (Real.pi * x)) := by
      linarith [Real.cos_two_mul (Real.pi * x), Real.sin_sq_add_cos_sq (Real.pi * x)]
    have hg_cos : g x = Real.pi ^ 2 * Real.cos (2 * (Real.pi * x)) := by
      dsimp [g]; rw [weakGradIntegrand1D_def]
      calc Real.pi * Real.cos (Real.pi * x) * (Real.pi * Real.cos (Real.pi * x)) -
            Real.pi ^ 2 * Real.sin (Real.pi * x) * Real.sin (Real.pi * x)
          = Real.pi ^ 2 * (Real.cos (Real.pi * x) ^ 2 - Real.sin (Real.pi * x) ^ 2) := by ring
        _ = Real.pi ^ 2 * Real.cos (2 * (Real.pi * x)) := by rw [hcs]
    have hcos_sq : Real.cos (2 * (Real.pi * x)) ^ 2 = (1 + Real.cos (4 * Real.pi * x)) / 2 := by
      have h2 := Real.cos_two_mul (2 * (Real.pi * x))
      rw [show 2 * (2 * (Real.pi * x)) = 4 * Real.pi * x by ring] at h2; linarith
    rw [sq_abs, hg_cos, mul_pow, hcos_sq]; ring
  let F : ℝ → ℝ := fun x ↦ (Real.pi ^ 4 / 2) * x + (Real.pi ^ 3 / 8) * Real.sin (4 * Real.pi * x)
  have hF : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt F (|g x| ^ 2) x := fun x _ ↦ by
    rw [hg_sq x]
    have h1 := (hasDerivAt_id' x).const_mul (Real.pi ^ 4 / 2)
    have h2 := (((hasDerivAt_id' x).const_mul (4 * Real.pi)).sin).const_mul (Real.pi ^ 3 / 8)
    convert h1.fun_add h2 using 1; ring
  have hint_sq : ∫ x in Ioo (-1 : ℝ) 1, |g x| ^ 2 = Real.pi ^ 4 := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((hcont.abs.pow 2).intervalIntegrable (-1) 1)]
    have hsin1 : Real.sin (4 * Real.pi * 1) = 0 := by simpa using Real.sin_nat_mul_pi 4
    have hsin_neg1 : Real.sin (4 * Real.pi * (-1 : ℝ)) = 0 := by
      rw [show 4 * Real.pi * (-1 : ℝ) = -(4 * Real.pi * 1) by ring, Real.sin_neg, hsin1, neg_zero]
    dsimp [F]; rw [hsin1, hsin_neg1]; ring
  rw [hvol, hint_sq]; ring

/-- Strict positivity $0 < \mathrm{Var}_P[\widehat{g}]$ of the Vanilla Monte Carlo weak-gradient
estimator variance at $u^*(x) = \sin(\pi x)$ on $(-1, 1)$. -/
theorem variance_vanillaMC_weakGrad1D_sin_pos {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} {N : ℕ} (hN : 1 ≤ N) {X : Fin N → Ω_prob → ℝ}
    (hX : ∀ i : Fin N, pdf.IsUniform (X i) (Ioo (-1 : ℝ) 1) P)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) :
    0 < Var[Quadrature.vanillaMCEstimator (Ioo (-1 : ℝ) 1)
      (weakGradIntegrand1D (fun x ↦ Real.pi * Real.cos (Real.pi * x))
        (fun x ↦ Real.pi ^ 2 * Real.sin (Real.pi * x))
        (fun x ↦ Real.sin (Real.pi * x)) (fun x ↦ Real.pi * Real.cos (Real.pi * x))) X; P] := by
  rw [variance_vanillaMC_weakGrad1D_sin hN hX hindep]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Concrete product-space witness on $(-1, 1)^N$ ($N \ge 1$) exhibiting simultaneous zero
expectation and strictly positive variance $2 \pi^4 / N$ for the Vanilla Monte Carlo weak-gradient
estimator at $u^*(x) = \sin(\pi x)$. -/
theorem weakGrad1D_sin_productSpace_witness {N : ℕ} (hN : 1 ≤ N) :
    let P : Measure (Fin N → ℝ) := Measure.pi fun _ ↦ volume[|Ioo (-1 : ℝ) 1]
    let gHat := Quadrature.vanillaMCEstimator (Ioo (-1 : ℝ) 1)
      (weakGradIntegrand1D (fun x ↦ Real.pi * Real.cos (Real.pi * x))
        (fun x ↦ Real.pi ^ 2 * Real.sin (Real.pi * x))
        (fun x ↦ Real.sin (Real.pi * x)) (fun x ↦ Real.pi * Real.cos (Real.pi * x)))
      (fun i ω ↦ ω i)
    ∫ ω, gHat ω ∂P = 0 ∧ Var[gHat; P] = 2 * Real.pi ^ 4 / N ∧ 0 < Var[gHat; P] := by
  intro P gHat
  obtain ⟨hX, hindep⟩ := isUniform_and_indep_pi_Ioo_neg_one_one N
  exact ⟨integral_vanillaMC_weakGrad1D_sin_eq_zero hN hX,
    variance_vanillaMC_weakGrad1D_sin hN hX hindep,
    variance_vanillaMC_weakGrad1D_sin_pos hN hX hindep⟩

end WeakFormulationVariance

/-! ### Ultra-Weak Formulation Persistent Variance -/

section UltraWeakFormulationVariance

/-- Pointwise integrand $-u(x) \Delta v(x) - f(x) v(x)$ of the Poisson ultra-weak loss gradient
$(u, B' v)_{L^2} - (f, v)_{L^2}$ with adjoint operator $B' = -\Delta$. -/
def ultraWeakGradIntegrand {E : Type*} (u lapV f v : E → ℝ) (x : E) : ℝ :=
  -u x * lapV x - f x * v x

theorem ultraWeakGradIntegrand_def {E : Type*} (u lapV f v : E → ℝ) (x : E) :
    ultraWeakGradIntegrand u lapV f v x = -u x * lapV x - f x * v x := rfl

@[simp, grind =] theorem ultraWeakGradIntegrand_zero_test {E : Type*} (u f : E → ℝ) (x : E) :
    ultraWeakGradIntegrand u 0 f 0 x = 0 := by simp [ultraWeakGradIntegrand_def]

@[simp, grind =] theorem ultraWeakGradIntegrand_zero_sol {E : Type*} (lapV v : E → ℝ) (x : E) :
    ultraWeakGradIntegrand 0 lapV 0 v x = 0 := by simp [ultraWeakGradIntegrand_def]

/-- At any ultra-weak solution where $\int_{\mathrm{Dom}} (-u \Delta v - f v) = 0$, the Vanilla
Monte Carlo ultra-weak gradient estimator has zero expectation. -/
theorem integral_vanillaMC_ultraWeakGrad_eq_zero {E Ω_prob : Type*} [MeasureSpace E]
    [MeasurableSpace Ω_prob] {P : Measure Ω_prob} {N : ℕ} (hN : 1 ≤ N) {Dom : Set E}
    (hs0 : 0 < volume Dom) (hst : volume Dom < ⊤) {u lapV f v : E → ℝ}
    (hL2 : MemLp (ultraWeakGradIntegrand u lapV f v) 2 (volume.restrict Dom))
    (hsol : ∫ x in Dom, ultraWeakGradIntegrand u lapV f v x = 0)
    {X : Fin N → Ω_prob → E} (hX : ∀ i : Fin N, pdf.IsUniform (X i) Dom P) :
    ∫ ω, Quadrature.vanillaMCEstimator Dom (ultraWeakGradIntegrand u lapV f v) X ω ∂P = 0 :=
  integral_vanillaMC_eq_zero_of_sol hN hs0 hst hL2 hsol hX

/-- Exact second-moment variance formula for the Vanilla Monte Carlo ultra-weak gradient estimator
at an ultra-weak solution. -/
theorem variance_vanillaMC_ultraWeakGrad_at_solution {E Ω_prob : Type*} [MeasureSpace E]
    [MeasurableSpace Ω_prob] {P : Measure Ω_prob} {N : ℕ} (hN : 1 ≤ N) {Dom : Set E}
    (hs0 : 0 < volume Dom) (hst : volume Dom < ⊤) {u lapV f v : E → ℝ}
    (hL2 : MemLp (ultraWeakGradIntegrand u lapV f v) 2 (volume.restrict Dom))
    (hsol : ∫ x in Dom, ultraWeakGradIntegrand u lapV f v x = 0)
    {X : Fin N → Ω_prob → E} (hX : ∀ i : Fin N, pdf.IsUniform (X i) Dom P)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) :
    Var[Quadrature.vanillaMCEstimator Dom (ultraWeakGradIntegrand u lapV f v) X; P] =
      (volume.real Dom / N) * ∫ x in Dom, |ultraWeakGradIntegrand u lapV f v x| ^ 2 :=
  variance_vanillaMC_at_sol hN hs0 hst hL2 hsol hX hindep

/-- Green's second identity verifying that any classical Dirichlet solution of $-u'' = f$ with
$u(\pm 1) = 0$ satisfies $\int_{(-1, 1)} (-u v'' - f v)\,dx = 0$ against every $C^2$ test function
$v$ with $v(\pm 1) = 0$. -/
theorem integral_ultraWeakGradIntegrand_of_hasDerivAt {u u' lapV f v v' : ℝ → ℝ}
    (hu : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt u (u' x) x)
    (hu' : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt u' (-f x) x)
    (hv : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt v (v' x) x)
    (hv' : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt v' (lapV x) x)
    (hint : IntervalIntegrable (ultraWeakGradIntegrand u lapV f v) volume (-1) 1)
    (hu_left : u (-1) = 0) (hu_right : u 1 = 0)
    (hv_left : v (-1) = 0) (hv_right : v 1 = 0) :
    ∫ x in Ioo (-1 : ℝ) 1, ultraWeakGradIntegrand u lapV f v x = 0 := by
  have hderiv : ∀ x ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t ↦ u' t * v t - u t * v' t) (ultraWeakGradIntegrand u lapV f v x) x :=
    fun x hx ↦ by
      convert ((hu' x hx).mul (hv x hx)).sub ((hu x hx).mul (hv' x hx)) using 1
      rw [ultraWeakGradIntegrand_def]; ring
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    hu_left, hu_right, hv_left, hv_right]
  ring

private lemma hasDerivAt_quarticBubble (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ 2) (4 * x ^ 3 - 4 * x) x := by
  have hpoly : (fun t : ℝ ↦ (1 - t ^ 2) ^ 2) = fun t ↦ 1 - 2 * t ^ 2 + t ^ 4 := by ext t; ring
  rw [hpoly]
  have h1 := (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 x).const_mul 2)
  convert h1.fun_add (hasDerivAt_pow 4 x) using 1; ring

private lemma hasDerivAt_quarticBubble_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 4 * t ^ 3 - 4 * t) (12 * x ^ 2 - 4) x := by
  have h1 := ((hasDerivAt_pow 3 x).const_mul 4).fun_sub ((hasDerivAt_id' x).const_mul 4)
  convert h1 using 1; ring

/-- Ultra-weak solution verification on $(-1, 1)$ for $u^*(x) = \sin(\pi x)$, $f(x) = \pi^2
\sin(\pi x)$, and $H^2_0(-1, 1)$ bubble test function $v(x) = (1 - x^2)^2$ ($\Delta v(x) =
12 x^2 - 4$). -/
theorem integral_ultraWeakGradIntegrand_sin_eq_zero :
    ∫ x in Ioo (-1 : ℝ) 1,
      ultraWeakGradIntegrand (fun x ↦ Real.sin (Real.pi * x)) (fun x ↦ 12 * x ^ 2 - 4)
        (fun x ↦ Real.pi ^ 2 * Real.sin (Real.pi * x)) (fun x ↦ (1 - x ^ 2) ^ 2) x = 0 := by
  set g := ultraWeakGradIntegrand (fun x ↦ Real.sin (Real.pi * x)) (fun x ↦ 12 * x ^ 2 - 4)
    (fun x ↦ Real.pi ^ 2 * Real.sin (Real.pi * x)) (fun x ↦ (1 - x ^ 2) ^ 2)
  have hcont : Continuous g := by dsimp [g]; unfold ultraWeakGradIntegrand; fun_prop
  exact integral_ultraWeakGradIntegrand_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_sin_pi_mul x) (fun x _ ↦ hasDerivAt_pi_cos_pi_mul x)
    (fun x _ ↦ hasDerivAt_quarticBubble x) (fun x _ ↦ hasDerivAt_quarticBubble_deriv x)
    (hcont.intervalIntegrable (-1) 1) (by simp) (by simp) (by norm_num) (by norm_num)

/-- Zero expectation of the Vanilla Monte Carlo ultra-weak gradient estimator at $u^*(x) =
\sin(\pi x)$ with test bubble $v(x) = (1 - x^2)^2$ on $(-1, 1)$. -/
theorem integral_vanillaMC_ultraWeakGrad_sin_eq_zero {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} {N : ℕ} (hN : 1 ≤ N) {X : Fin N → Ω_prob → ℝ}
    (hX : ∀ i : Fin N, pdf.IsUniform (X i) (Ioo (-1 : ℝ) 1) P) :
    ∫ ω, Quadrature.vanillaMCEstimator (Ioo (-1 : ℝ) 1)
      (ultraWeakGradIntegrand (fun x ↦ Real.sin (Real.pi * x)) (fun x ↦ 12 * x ^ 2 - 4)
        (fun x ↦ Real.pi ^ 2 * Real.sin (Real.pi * x)) (fun x ↦ (1 - x ^ 2) ^ 2)) X ω ∂P = 0 := by
  set g := ultraWeakGradIntegrand (fun x ↦ Real.sin (Real.pi * x)) (fun x ↦ 12 * x ^ 2 - 4)
    (fun x ↦ Real.pi ^ 2 * Real.sin (Real.pi * x)) (fun x ↦ (1 - x ^ 2) ^ 2)
  have hcont : Continuous g := by dsimp [g]; unfold ultraWeakGradIntegrand; fun_prop
  exact integral_vanillaMC_ultraWeakGrad_eq_zero hN (by simp) (by simp)
    (memLp_continuous_Ioo_neg_one_one hcont) integral_ultraWeakGradIntegrand_sin_eq_zero hX

/-- Persistent strictly positive variance $0 < \mathrm{Var}_P[\widehat{g}]$ of the Vanilla Monte
Carlo ultra-weak gradient estimator on $(-1, 1)$ at $u^*(x) = \sin(\pi x)$ with $f(x) = \pi^2
\sin(\pi x)$ and $v(x) = (1 - x^2)^2$ ($\Delta v(x) = 12 x^2 - 4$). -/
theorem variance_vanillaMC_ultraWeakGrad_sin_pos {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} {N : ℕ} (hN : 1 ≤ N) {X : Fin N → Ω_prob → ℝ}
    (hX : ∀ i : Fin N, pdf.IsUniform (X i) (Ioo (-1 : ℝ) 1) P)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) :
    0 < Var[Quadrature.vanillaMCEstimator (Ioo (-1 : ℝ) 1)
      (ultraWeakGradIntegrand (fun x ↦ Real.sin (Real.pi * x)) (fun x ↦ 12 * x ^ 2 - 4)
        (fun x ↦ Real.pi ^ 2 * Real.sin (Real.pi * x)) (fun x ↦ (1 - x ^ 2) ^ 2)) X; P] := by
  let g := ultraWeakGradIntegrand (fun x ↦ Real.sin (Real.pi * x)) (fun x ↦ 12 * x ^ 2 - 4)
    (fun x ↦ Real.pi ^ 2 * Real.sin (Real.pi * x)) (fun x ↦ (1 - x ^ 2) ^ 2)
  have hcont : Continuous g := by dsimp [g]; unfold ultraWeakGradIntegrand; fun_prop
  rw [variance_vanillaMC_ultraWeakGrad_at_solution hN (by simp) (by simp)
    (memLp_continuous_Ioo_neg_one_one hcont) integral_ultraWeakGradIntegrand_sin_eq_zero hX hindep]
  have hvol : volume.real (Ioo (-1 : ℝ) 1) = 2 := by
    simp [Measure.real, Real.volume_Ioo]; norm_num
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hg_half : g (1 / 2 : ℝ) < 0 := by
    have hsin : Real.sin (Real.pi * (1 / 2 : ℝ)) = 1 := by
      rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    dsimp [g]; rw [ultraWeakGradIntegrand_def, hsin]; nlinarith
  have hint_pos : 0 < ∫ x in Ioo (-1 : ℝ) 1, |g x| ^ 2 := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
      (hcont.abs.pow 2).continuousOn (fun _ _ ↦ sq_nonneg _) ⟨(1 / 2 : ℝ), by norm_num, ?_⟩
    exact pow_pos (abs_pos.mpr hg_half.ne) 2
  rw [hvol]
  exact mul_pos (div_pos two_pos hNpos) hint_pos

/-- Concrete product-space witness on $(-1, 1)^N$ ($N \ge 1$) exhibiting simultaneous zero
expectation and strictly positive persistent variance for the Vanilla Monte Carlo ultra-weak
gradient estimator at $u^*(x) = \sin(\pi x)$ with test bubble $v(x) = (1 - x^2)^2$. -/
theorem ultraWeakGrad_sin_productSpace_witness {N : ℕ} (hN : 1 ≤ N) :
    let P : Measure (Fin N → ℝ) := Measure.pi fun _ ↦ volume[|Ioo (-1 : ℝ) 1]
    let gHat := Quadrature.vanillaMCEstimator (Ioo (-1 : ℝ) 1)
      (ultraWeakGradIntegrand (fun x ↦ Real.sin (Real.pi * x)) (fun x ↦ 12 * x ^ 2 - 4)
        (fun x ↦ Real.pi ^ 2 * Real.sin (Real.pi * x)) (fun x ↦ (1 - x ^ 2) ^ 2))
      (fun i ω ↦ ω i)
    ∫ ω, gHat ω ∂P = 0 ∧ 0 < Var[gHat; P] := by
  intro P gHat
  obtain ⟨hX, hindep⟩ := isUniform_and_indep_pi_Ioo_neg_one_one N
  exact ⟨integral_vanillaMC_ultraWeakGrad_sin_eq_zero hN hX,
    variance_vanillaMC_ultraWeakGrad_sin_pos hN hX hindep⟩

end UltraWeakFormulationVariance

end Papers.arxiv_2603_12982
