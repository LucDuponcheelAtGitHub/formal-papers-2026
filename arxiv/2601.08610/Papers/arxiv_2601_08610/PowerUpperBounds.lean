module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxuan Guo, Panos Toulis, Yuhao Wang,
   "Finite-sample Valid Permutation Inference under Multi-way Clustering", arXiv:2601.08610
   (v2), https://arxiv.org/abs/2601.08610. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08610.ConcentrationBounds
public import Papers.arxiv_2601_08610.DyadicModel
public import Papers.arxiv_2601_08610.ProjectionBounds
public import Papers.arxiv_2601_08610.WeightedConcentration
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Random-Effects Moment Assumptions and Projection Cross-Term Upper Bounds

This module formalizes the two-way random-effects error model and moment conditions for asymptotic
power analysis, the discrepancy between strict positivity of cluster-effect moments and vanishing
cluster effects ($\eta = \xi = 0$), deterministic-vector projection concentration bounds, and
uniform asymptotic upper bounds for $|e^\top V V^\top \boldsymbol{\varepsilon}|$ in both the
general random-effects model and the i.i.d. specialization from Guo, Toulis, and Wang (2026),
*Finite-sample Valid Permutation Inference under Multi-way Clustering* (`arXiv:2601.08610v2`).

## Main declarations

* `IsZeroMeanLaw`, `IsRandomEffectsErrorModel`, `randomEffectsVec`: Zero-mean laws, joint error
  model, and stacked vector $A_1 \eta + A_2 \xi + \zeta$.
* `HasPosFiniteMoment`, `HasFiniteMoment`, `IsCovariateErrorMoment`, `IsErrorMomentAssumption`,
  `IsErrorMomentFinite`, `IsIidErrorMomentAssumption`: Outcome $(1+t)$-th moment conditions and
  covariate second-moment dominance.
* `not_isErrorMomentAssumption_of_dirac_zero`, `exists_iid_model_not_isErrorMomentAssumption`,
  `isRandomEffectsErrorModel_rademacher`, `isErrorMomentAssumption_rademacher`,
  `isIidErrorMomentAssumption_rademacher`: Discrepancy counterexample and Rademacher witnesses.
* `eventually_deterministic_proj_error_lt_one`, `measureReal_deterministic_proj_error_eq_one_le`:
  Deterministic-vector tail bounds for $w^\top V V^\top \boldsymbol{\varepsilon}$.
* `covariateNormConst`, `tendsto_measureReal_randomEffectsVec_normSq_gt_zero`,
  `tendsto_measureReal_randomEffectsVec_normSq_le_one`, `eventually_lemma1_upp_bound_lt_one`,
  `lemma1_upp_bound_lt_one`, `eventually_lemma1_upp_bound_eq_one`, `lemma1_upp_bound_eq_one`,
  `eventually_lemma3_upp_bound_iid_lt_one`, `lemma3_upp_bound_iid_lt_one`,
  `eventually_lemma3_upp_bound_iid_eq_one`, `lemma3_upp_bound_iid_eq_one`: Covariate norm bound
  and uniform/sequential upper bounds for $|e^\top V V^\top \boldsymbol{\varepsilon}|$.

## Source correspondence

* Section 4 (lines 388–407): Assumption 3 and
  Assumption 4.
* Appendix G.1 (lines 1270–1358): Step 1, Step 2, and Lemma 1.
* Appendix G.2 (lines 1506–1514): Lemma 3.

## Formalization Notes

* Assumption 4 (lines 397–407) requires $0 < \mathbb{E}|\eta_1|^{1+t}$ and
  $0 < \mathbb{E}|\xi_1|^{1+t}$ for $t \in [0, 1]$, whereas Theorem 3
  and Lemma 3 assume Assumption 4 jointly with $\eta = \xi = 0$ a.s.
  Since $1 + t \ge 1 > 0$, $\mu_\eta = \delta_0$ gives $\mathbb{E}|\eta_1|^{1+t} = 0$, making the
  literal conjunction vacuous (`not_isErrorMomentAssumption_of_dirac_zero`,
  `exists_iid_model_not_isErrorMomentAssumption`). Lemma 1 only uses `IsErrorMomentFinite`, and
  Lemma 3 holds under `IsIidErrorMomentAssumption` with $\mu_\eta = \mu_\xi = \delta_0$.
* Appendix G (Eq. (20), lines 1265–1267) invokes variance normalization bounds on
  $\eta^e, \xi^e, \zeta^e$; all bounds here are proved directly without variance normalization.
-/

public section

namespace Papers.arxiv_2601_08610

open Filter MeasureTheory Matrix Topology TauCeti.Probability
open scoped ENNReal Finset Matrix

/-! ### 1. Zero-Mean Random-Effects Laws, Moment Conditions, and Discrepancy Analysis -/

/-- Zero-mean probability law on $\mathbb{R}$ with integrable identity and vanishing mean. -/
def IsZeroMeanLaw (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ Integrable id ν ∧ ∫ x : ℝ, x ∂ν = 0

theorem isZeroMeanLaw_def (ν : Measure ℝ) :
    IsZeroMeanLaw ν = (IsProbabilityMeasure ν ∧ Integrable id ν ∧ ∫ x : ℝ, x ∂ν = 0) := by rfl

@[grind =] theorem isZeroMeanLaw_iff (ν : Measure ℝ) :
    IsZeroMeanLaw ν ↔ IsProbabilityMeasure ν ∧ Integrable id ν ∧ ∫ x : ℝ, x ∂ν = 0 := Iff.rfl

/-- Extract the `IsProbabilityMeasure` witness from `IsZeroMeanLaw`. -/
theorem IsZeroMeanLaw.isProbabilityMeasure {ν : Measure ℝ} (h : IsZeroMeanLaw ν) :
    IsProbabilityMeasure ν := h.1

/-- The point mass $\delta_0$ at $0 \in \mathbb{R}$ is a zero-mean probability law. -/
theorem isZeroMeanLaw_dirac_zero : IsZeroMeanLaw (Measure.dirac 0) :=
  ⟨inferInstance, integrable_dirac (by simp), by simp⟩

/-- The symmetric Rademacher distribution on $\{-1, +1\}$ is a zero-mean probability law. -/
theorem isZeroMeanLaw_rademacherMeasure : IsZeroMeanLaw rademacherMeasure :=
  ⟨inferInstance, integrable_rademacherMeasure id, integral_id_rademacherMeasure⟩

/-- Joint two-way random-effects error model with six zero-mean component distributions. -/
def IsRandomEffectsErrorModel (μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ) : Prop :=
  IsZeroMeanLaw μ_η ∧ IsZeroMeanLaw μ_ξ ∧ IsZeroMeanLaw μ_ζ ∧
    IsZeroMeanLaw μ_ηe ∧ IsZeroMeanLaw μ_ξe ∧ IsZeroMeanLaw μ_ζe

@[grind =] theorem isRandomEffectsErrorModel_iff (μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ) :
    IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe ↔
      IsZeroMeanLaw μ_η ∧ IsZeroMeanLaw μ_ξ ∧ IsZeroMeanLaw μ_ζ ∧
        IsZeroMeanLaw μ_ηe ∧ IsZeroMeanLaw μ_ξe ∧ IsZeroMeanLaw μ_ζe := Iff.rfl

/-- Stacked $n^2$-dimensional random-effects error vector $\eta_i + \xi_j + \zeta_{ij}$. -/
def randomEffectsVec (n : ℕ) (ω : RandomEffectsSpace n) : Fin (n ^ 2) → ℝ :=
  dyadicStackVec (randomEffectsError n ω)

theorem randomEffectsVec_def (n : ℕ) (ω : RandomEffectsSpace n) :
    randomEffectsVec n ω = dyadicStackVec (randomEffectsError n ω) := by rfl

@[simp, grind =] theorem randomEffectsVec_apply (n : ℕ) (ω : RandomEffectsSpace n)
    (r : Fin (n ^ 2)) : randomEffectsVec n ω r = ω.1 ((dyadicIdxEquiv n).symm r).1 +
      ω.2.1 ((dyadicIdxEquiv n).symm r).2 + ω.2.2 ((dyadicIdxEquiv n).symm r) := by
  simp [randomEffectsVec_def]

/-- Measurability of `randomEffectsVec n`. -/
theorem measurable_randomEffectsVec (n : ℕ) : Measurable (randomEffectsVec n) :=
  (measurable_dyadicStackVec n).comp (measurable_randomEffectsError n)

/-- Cluster-incidence decomposition $\boldsymbol{\varepsilon} = A_1 \eta + A_2 \xi + \zeta$. -/
theorem randomEffectsVec_eq_cluster_sum (n : ℕ) (ω : RandomEffectsSpace n) :
    randomEffectsVec n ω = (rowClusterMatrix n).mulVec ω.1 +
      (colClusterMatrix n).mulVec ω.2.1 + dyadicCellVec n ω.2.2 := by
  rw [randomEffectsVec_def, dyadicStackVec_randomEffectsError_eq]

/-- Positive finite absolute $p$-th moment condition $0 < \int |x|^p \,\mathrm{d}\nu < \infty$. -/
def HasPosFiniteMoment (ν : Measure ℝ) (p : ℝ) : Prop :=
  Integrable (fun x : ℝ ↦ |x| ^ p) ν ∧ 0 < ∫ x : ℝ, |x| ^ p ∂ν

@[grind =] theorem hasPosFiniteMoment_iff (ν : Measure ℝ) (p : ℝ) :
    HasPosFiniteMoment ν p ↔
      Integrable (fun x : ℝ ↦ |x| ^ p) ν ∧ 0 < ∫ x : ℝ, |x| ^ p ∂ν := Iff.rfl

/-- Finite absolute $p$-th moment condition $\int |x|^p \,\mathrm{d}\nu < \infty$. -/
def HasFiniteMoment (ν : Measure ℝ) (p : ℝ) : Prop := Integrable (fun x : ℝ ↦ |x| ^ p) ν

@[simp, grind =] theorem hasFiniteMoment_iff (ν : Measure ℝ) (p : ℝ) :
    HasFiniteMoment ν p ↔ Integrable (fun x : ℝ ↦ |x| ^ p) ν := Iff.rfl

private lemma integrable_sq_of_hasFiniteMoment_two {ν : Measure ℝ}
    (h : HasFiniteMoment ν (1 + 1)) : Integrable (fun x : ℝ ↦ x ^ 2) ν := by
  have hfun : (fun x : ℝ ↦ |x| ^ (1 + 1 : ℝ)) = fun x : ℝ ↦ x ^ 2 := by
    ext x; rw [show (1 + 1 : ℝ) = 2 by norm_num, Real.rpow_two, sq_abs]
  rwa [hasFiniteMoment_iff, hfun] at h

/-- Second-moment positivity, integrability, and variance dominance
$\mathbb{E}[(\zeta_{11}^e)^2] \ge \kappa (\mathbb{E}[(\eta_1^e)^2] + \mathbb{E}[(\xi_1^e)^2])$
for covariate error components with $\kappa > 0$. -/
def IsCovariateErrorMoment (μ_ηe μ_ξe μ_ζe : Measure ℝ) (κ : ℝ) : Prop :=
  0 < κ ∧ Integrable (fun x : ℝ ↦ x ^ 2) μ_ηe ∧ 0 < (∫ x : ℝ, x ^ 2 ∂μ_ηe) ∧
    Integrable (fun x : ℝ ↦ x ^ 2) μ_ξe ∧ 0 < (∫ x : ℝ, x ^ 2 ∂μ_ξe) ∧
    Integrable (fun x : ℝ ↦ x ^ 2) μ_ζe ∧ 0 < (∫ x : ℝ, x ^ 2 ∂μ_ζe) ∧
    κ * ((∫ x : ℝ, x ^ 2 ∂μ_ηe) + ∫ x : ℝ, x ^ 2 ∂μ_ξe) ≤ ∫ x : ℝ, x ^ 2 ∂μ_ζe

@[grind =] theorem isCovariateErrorMoment_iff (μ_ηe μ_ξe μ_ζe : Measure ℝ) (κ : ℝ) :
    IsCovariateErrorMoment μ_ηe μ_ξe μ_ζe κ ↔
      0 < κ ∧ Integrable (fun x : ℝ ↦ x ^ 2) μ_ηe ∧ 0 < (∫ x : ℝ, x ^ 2 ∂μ_ηe) ∧
        Integrable (fun x : ℝ ↦ x ^ 2) μ_ξe ∧ 0 < (∫ x : ℝ, x ^ 2 ∂μ_ξe) ∧
        Integrable (fun x : ℝ ↦ x ^ 2) μ_ζe ∧ 0 < (∫ x : ℝ, x ^ 2 ∂μ_ζe) ∧
        κ * ((∫ x : ℝ, x ^ 2 ∂μ_ηe) + ∫ x : ℝ, x ^ 2 ∂μ_ξe) ≤ ∫ x : ℝ, x ^ 2 ∂μ_ζe := Iff.rfl

/-- Verbatim moment assumption on outcome and covariate random-effects laws for $t \in [0, 1]$ and
$\kappa > 0$. -/
def IsErrorMomentAssumption (μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ) (t κ : ℝ) : Prop :=
  t ∈ Set.Icc (0 : ℝ) 1 ∧ HasPosFiniteMoment μ_η (1 + t) ∧ HasPosFiniteMoment μ_ξ (1 + t) ∧
    HasPosFiniteMoment μ_ζ (1 + t) ∧ IsCovariateErrorMoment μ_ηe μ_ξe μ_ζe κ

@[grind =] theorem isErrorMomentAssumption_iff (μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ)
    (t κ : ℝ) : IsErrorMomentAssumption μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe t κ ↔
      t ∈ Set.Icc (0 : ℝ) 1 ∧ HasPosFiniteMoment μ_η (1 + t) ∧ HasPosFiniteMoment μ_ξ (1 + t) ∧
        HasPosFiniteMoment μ_ζ (1 + t) ∧ IsCovariateErrorMoment μ_ηe μ_ξe μ_ζe κ := Iff.rfl

/-- Relaxed moment assumption requiring finite $(1+t)$-th moments on
$(\mu_\eta, \mu_\xi, \mu_\zeta)$ and `IsCovariateErrorMoment`. -/
def IsErrorMomentFinite (μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ) (t κ : ℝ) : Prop :=
  t ∈ Set.Icc (0 : ℝ) 1 ∧ HasFiniteMoment μ_η (1 + t) ∧ HasFiniteMoment μ_ξ (1 + t) ∧
    HasFiniteMoment μ_ζ (1 + t) ∧ IsCovariateErrorMoment μ_ηe μ_ξe μ_ζe κ

@[grind =] theorem isErrorMomentFinite_iff (μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ)
    (t κ : ℝ) : IsErrorMomentFinite μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe t κ ↔
      t ∈ Set.Icc (0 : ℝ) 1 ∧ HasFiniteMoment μ_η (1 + t) ∧ HasFiniteMoment μ_ξ (1 + t) ∧
        HasFiniteMoment μ_ζ (1 + t) ∧ IsCovariateErrorMoment μ_ηe μ_ξe μ_ζe κ := Iff.rfl

/-- `IsErrorMomentAssumption` implies `IsErrorMomentFinite`. -/
theorem IsErrorMomentAssumption.toFinite {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {t κ : ℝ}
    (h : IsErrorMomentAssumption μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe t κ) :
    IsErrorMomentFinite μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe t κ :=
  ⟨h.1, h.2.1.1, h.2.2.1.1, h.2.2.2.1.1, h.2.2.2.2⟩

/-- Moment assumption specialized to the cell-only ($\eta = \xi = 0$) outcome error regime. -/
def IsIidErrorMomentAssumption (μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ) (t κ : ℝ) : Prop :=
  t ∈ Set.Icc (0 : ℝ) 1 ∧ HasPosFiniteMoment μ_ζ (1 + t) ∧ IsCovariateErrorMoment μ_ηe μ_ξe μ_ζe κ

@[grind =] theorem isIidErrorMomentAssumption_iff (μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ) (t κ : ℝ) :
    IsIidErrorMomentAssumption μ_ζ μ_ηe μ_ξe μ_ζe t κ ↔
      t ∈ Set.Icc (0 : ℝ) 1 ∧ HasPosFiniteMoment μ_ζ (1 + t) ∧
        IsCovariateErrorMoment μ_ηe μ_ξe μ_ζe κ := Iff.rfl

/-- `IsIidErrorMomentAssumption` implies `IsErrorMomentFinite` when $\mu_\eta = \mu_\xi =
\delta_0$. -/
theorem IsIidErrorMomentAssumption.toErrorMomentFinite {μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {t κ : ℝ}
    (h : IsIidErrorMomentAssumption μ_ζ μ_ηe μ_ξe μ_ζe t κ) :
    IsErrorMomentFinite (Measure.dirac 0) (Measure.dirac 0) μ_ζ μ_ηe μ_ξe μ_ζe t κ :=
  ⟨h.1, integrable_dirac (by simp), integrable_dirac (by simp), h.2.1.1, h.2.2⟩

private lemma measure_pi_dirac {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    Measure.pi (fun i : ι ↦ Measure.dirac (f i)) = Measure.dirac f := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.dirac_apply' f (MeasurableSet.univ_pi hs)]
  by_cases hf : ∀ i : ι, f i ∈ s i
  · rw [Set.indicator_of_mem (fun i _ ↦ hf i), Pi.one_apply]; symm
    exact Finset.prod_eq_one fun i _ ↦ by
      rw [Measure.dirac_apply' (f i) (hs i), Set.indicator_of_mem (hf i), Pi.one_apply]
  · push Not at hf; obtain ⟨i₀, hi₀⟩ := hf
    rw [Set.indicator_of_notMem (s := Set.univ.pi s) fun h ↦ hi₀ (h i₀ (Set.mem_univ i₀))]; symm
    exact Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by rw [Measure.dirac_apply' (f i₀) (hs i₀), Set.indicator_of_notMem hi₀])

private lemma randomEffectsMeasure_dirac_zero_eq_map (n : ℕ) (μ_ζ : Measure ℝ) [SigmaFinite μ_ζ] :
    randomEffectsMeasure (n := n) (Measure.dirac 0) (Measure.dirac 0) μ_ζ =
      Measure.map (fun ζ : Fin n × Fin n → ℝ ↦ ((0 : Fin n → ℝ), (0 : Fin n → ℝ), ζ))
        (Measure.pi fun _ : Fin n × Fin n ↦ μ_ζ) := by
  rw [randomEffectsMeasure_def, measure_pi_dirac, Measure.dirac_prod, Measure.dirac_prod,
    Measure.map_map measurable_prodMk_left measurable_prodMk_left]; rfl

/-- Under $\mu_\eta = \mu_\xi = \delta_0$, the row and column random-effect vectors vanish a.s. -/
theorem ae_row_col_eq_zero_of_dirac_zero (n : ℕ) (μ_ζ : Measure ℝ) [SigmaFinite μ_ζ] :
    ∀ᵐ ω ∂randomEffectsMeasure (n := n) (Measure.dirac 0) (Measure.dirac 0) μ_ζ,
      ω.1 = 0 ∧ ω.2.1 = 0 := by
  rw [randomEffectsMeasure_dirac_zero_eq_map]
  exact (ae_map_iff (measurable_const.prodMk (measurable_const.prodMk measurable_id)).aemeasurable
    ((measurableSet_eq_fun measurable_fst measurable_const).inter
      (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const))).mpr
    (Eventually.of_forall fun _ ↦ ⟨rfl, rfl⟩)

/-- When $\mu_\eta = \delta_0$, `IsErrorMomentAssumption` fails since $1 + t \ne 0$ forces
$\int |x|^{1+t}\,\mathrm{d}\delta_0 = 0$. -/
theorem not_isErrorMomentAssumption_of_dirac_zero
    (μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ) (t κ : ℝ) :
    ¬ IsErrorMomentAssumption (Measure.dirac 0) μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe t κ := by
  intro h; have hpos := h.2.1.2
  rw [integral_dirac, abs_zero, Real.zero_rpow (by linarith [h.1.1])] at hpos
  exact lt_irrefl 0 hpos

private lemma hasPosFiniteMoment_rademacherMeasure (p : ℝ) :
    HasPosFiniteMoment rademacherMeasure p := by
  refine ⟨integrable_rademacherMeasure _, ?_⟩; rw [integral_rademacherMeasure]; norm_num

private lemma isCovariateErrorMoment_rademacherMeasure :
    IsCovariateErrorMoment rademacherMeasure rademacherMeasure rademacherMeasure (1 / 2) := by
  have h2 := integral_pow_rademacherMeasure 2; rw [ite_eq_left ⟨1, rfl⟩] at h2
  refine ⟨by norm_num, integrable_pow_rademacherMeasure 2, ?_,
    integrable_pow_rademacherMeasure 2, ?_, integrable_pow_rademacherMeasure 2, ?_, ?_⟩ <;> linarith

/-- Six i.i.d. Rademacher component laws satisfy `IsRandomEffectsErrorModel`. -/
theorem isRandomEffectsErrorModel_rademacher :
    IsRandomEffectsErrorModel rademacherMeasure rademacherMeasure rademacherMeasure
      rademacherMeasure rademacherMeasure rademacherMeasure :=
  ⟨isZeroMeanLaw_rademacherMeasure, isZeroMeanLaw_rademacherMeasure,
    isZeroMeanLaw_rademacherMeasure, isZeroMeanLaw_rademacherMeasure,
    isZeroMeanLaw_rademacherMeasure, isZeroMeanLaw_rademacherMeasure⟩

/-- Rademacher laws with $\kappa = 1 / 2$ satisfy `IsErrorMomentAssumption` on $[0, 1]$. -/
theorem isErrorMomentAssumption_rademacher {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsErrorMomentAssumption rademacherMeasure rademacherMeasure rademacherMeasure
      rademacherMeasure rademacherMeasure rademacherMeasure t (1 / 2) :=
  ⟨ht, hasPosFiniteMoment_rademacherMeasure (1 + t), hasPosFiniteMoment_rademacherMeasure (1 + t),
    hasPosFiniteMoment_rademacherMeasure (1 + t), isCovariateErrorMoment_rademacherMeasure⟩

/-- Rademacher laws with $\kappa = 1 / 2$ satisfy `IsIidErrorMomentAssumption` on $[0, 1]$. -/
theorem isIidErrorMomentAssumption_rademacher {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsIidErrorMomentAssumption rademacherMeasure rademacherMeasure rademacherMeasure
      rademacherMeasure t (1 / 2) :=
  ⟨ht, hasPosFiniteMoment_rademacherMeasure (1 + t), isCovariateErrorMoment_rademacherMeasure⟩

/-- Concrete Rademacher/Dirac model satisfying `IsRandomEffectsErrorModel`,
`IsIidErrorMomentAssumption`, and $\eta = \xi = 0$ a.s. while violating
`IsErrorMomentAssumption`. -/
theorem exists_iid_model_not_isErrorMomentAssumption {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ) (κ : ℝ),
      IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe ∧
      IsIidErrorMomentAssumption μ_ζ μ_ηe μ_ξe μ_ζe t κ ∧
      (∀ n : ℕ, ∀ᵐ ω ∂randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ, ω.1 = 0 ∧ ω.2.1 = 0) ∧
      ¬ IsErrorMomentAssumption μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe t κ :=
  ⟨Measure.dirac 0, Measure.dirac 0, rademacherMeasure, rademacherMeasure, rademacherMeasure,
    rademacherMeasure, 1 / 2,
    ⟨isZeroMeanLaw_dirac_zero, isZeroMeanLaw_dirac_zero, isZeroMeanLaw_rademacherMeasure,
      isZeroMeanLaw_rademacherMeasure, isZeroMeanLaw_rademacherMeasure,
      isZeroMeanLaw_rademacherMeasure⟩, isIidErrorMomentAssumption_rademacher ht,
    fun n ↦ ae_row_col_eq_zero_of_dirac_zero n rademacherMeasure,
    not_isErrorMomentAssumption_of_dirac_zero _ _ _ _ _ t (1 / 2)⟩

/-! ### 2. Step 1: Deterministic-Vector Projection Tail Bounds -/

private lemma integral_sq_nonneg (ν : Measure ℝ) : 0 ≤ ∫ x : ℝ, x ^ 2 ∂ν :=
  integral_nonneg fun x ↦ sq_nonneg x

private lemma tendsto_natCast_sq_atTop : Tendsto (fun n : ℕ ↦ ((n ^ 2 : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))

private lemma mul_rpow_eq_rpow_one_add {x : ℝ} (hx : 0 < x) (p : ℝ) : x * x ^ p = x ^ (1 + p) := by
  rw [Real.rpow_add hx 1 p, Real.rpow_one]

private lemma natCast_sq_rpow_half_eq (n : ℕ) {t : ℝ} (ht : (1 + t : ℝ) ≠ 0) :
    ((n ^ 2 : ℕ) : ℝ) ^ ((1 - t) / (2 * (1 + t))) = (n : ℝ) ^ ((1 - t) / (1 + t)) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1; push_cast; field_simp [ht]

private lemma measureReal_preimage_of_measurePreserving {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μa : Measure α} {μb : Measure β} {f : α → β}
    (hf : MeasurePreserving f μa μb) {s : Set β} (hs : MeasurableSet s) :
    μa.real (f ⁻¹' s) = μb.real s := by
  simp [measureReal_def, hf.measure_preimage hs.nullMeasurableSet]

private lemma measurePreserving_dyadicCellVec (n : ℕ) (ν : Measure ℝ) [SigmaFinite ν] :
    MeasurePreserving (dyadicCellVec n)
      (Measure.pi fun _ : Fin n × Fin n ↦ ν) (Measure.pi fun _ : Fin (n ^ 2) ↦ ν) := by
  convert measurePreserving_piCongrLeft (fun _ : Fin (n ^ 2) ↦ ν) (dyadicIdxEquiv n)
  ext ζ r; simp [dyadicCellVec_apply, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

private lemma measurePreserving_randomEffectsVec_dirac_zero (n : ℕ) (μ_ζ : Measure ℝ)
    [SigmaFinite μ_ζ] : MeasurePreserving (randomEffectsVec n)
      (randomEffectsMeasure (n := n) (Measure.dirac 0) (Measure.dirac 0) μ_ζ)
      (Measure.pi fun _ : Fin (n ^ 2) ↦ μ_ζ) := by
  let f : (Fin n × Fin n → ℝ) → RandomEffectsSpace n := fun ζ ↦ (0, 0, ζ)
  have hf : Measurable f := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  refine ⟨measurable_randomEffectsVec n, ?_⟩
  rw [randomEffectsMeasure_dirac_zero_eq_map, Measure.map_map (measurable_randomEffectsVec n) hf]
  have hcomp : randomEffectsVec n ∘ f = dyadicCellVec n := by ext ζ r; simp [f, dyadicCellVec_apply]
  rw [hcomp]; exact (measurePreserving_dyadicCellVec n μ_ζ).map_eq

private lemma measureReal_randomEffectsMeasure_le_sum {n : ℕ} {μ₁ μ₂ μ₃ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃]
    {A : Set (RandomEffectsSpace n)} {S₁ : Set (Fin n → ℝ)} (hS₁ : MeasurableSet S₁)
    {S₂ : Set (Fin n → ℝ)} (hS₂ : MeasurableSet S₂)
    {S₃ : Set (Fin (n ^ 2) → ℝ)} (hS₃ : MeasurableSet S₃)
    (hsub : A ⊆ (Prod.fst ⁻¹' S₁) ∪ (Prod.fst ∘ Prod.snd ⁻¹' S₂) ∪
      ((dyadicCellVec n ∘ Prod.snd ∘ Prod.snd) ⁻¹' S₃)) :
    (randomEffectsMeasure (n := n) μ₁ μ₂ μ₃).real A ≤
      (Measure.pi fun _ : Fin n ↦ μ₁).real S₁ + (Measure.pi fun _ : Fin n ↦ μ₂).real S₂ +
        (Measure.pi fun _ : Fin (n ^ 2) ↦ μ₃).real S₃ := by
  have hmp₁ : MeasurePreserving Prod.fst (randomEffectsMeasure (n := n) μ₁ μ₂ μ₃)
      (Measure.pi fun _ : Fin n ↦ μ₁) := by
    rw [randomEffectsMeasure_def]; exact measurePreserving_fst
  have hmp₂ : MeasurePreserving (Prod.fst ∘ Prod.snd) (randomEffectsMeasure (n := n) μ₁ μ₂ μ₃)
      (Measure.pi fun _ : Fin n ↦ μ₂) := by
    rw [randomEffectsMeasure_def]; exact measurePreserving_fst.comp measurePreserving_snd
  have hmp₃ : MeasurePreserving (dyadicCellVec n ∘ Prod.snd ∘ Prod.snd)
      (randomEffectsMeasure (n := n) μ₁ μ₂ μ₃) (Measure.pi fun _ : Fin (n ^ 2) ↦ μ₃) := by
    rw [randomEffectsMeasure_def]
    exact (measurePreserving_dyadicCellVec n μ₃).comp
      (measurePreserving_snd.comp measurePreserving_snd)
  rw [← measureReal_preimage_of_measurePreserving hmp₁ hS₁,
    ← measureReal_preimage_of_measurePreserving hmp₂ hS₂,
    ← measureReal_preimage_of_measurePreserving hmp₃ hS₃]
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))

private lemma measurable_weighted_sum {m : ℕ} (a : Fin m → ℝ) :
    Measurable (fun u : Fin m → ℝ ↦ ∑ i : Fin m, a i * u i) :=
  Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)

private lemma measurableSet_gt_abs_weighted_sum {m : ℕ} (a : Fin m → ℝ) (c : ℝ) :
    MeasurableSet {v : Fin m → ℝ | c < |∑ i : Fin m, a i * v i|} :=
  measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_weighted_sum a))

private lemma dotProduct_proj_eq_sum {n r : ℕ} (V : Matrix (Fin (n ^ 2)) (Fin r) ℝ)
    (w v : Fin (n ^ 2) → ℝ) :
    dotProduct w ((V * Vᵀ).mulVec v) = ∑ s : Fin (n ^ 2), ((V * Vᵀ).mulVec w s) * v s := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose]; rfl

private lemma sum_proj_mulVec_sq_le_sqrt_sq {n r : ℕ} {V : Matrix (Fin (n ^ 2)) (Fin r) ℝ}
    (hV : Vᵀ * V = 1) (w : Fin (n ^ 2) → ℝ) :
    ∑ s : Fin (n ^ 2), ((V * Vᵀ).mulVec w s) ^ 2 ≤
      (Real.sqrt (∑ s : Fin (n ^ 2), (w s) ^ 2)) ^ 2 :=
  (sum_mulVec_proj_sq_le_of_transpose_mul_self hV w).trans_eq
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm

private lemma sum_rowCluster_proj_sq_le {n r : ℕ} {V : Matrix (Fin (n ^ 2)) (Fin r) ℝ}
    (hV : Vᵀ * V = 1) (w : Fin (n ^ 2) → ℝ) :
    ∑ i : Fin n, ((rowClusterMatrix n)ᵀ.mulVec ((V * Vᵀ).mulVec w) i) ^ 2 ≤
      (Real.sqrt (n : ℝ) * Real.sqrt (∑ s : Fin (n ^ 2), (w s) ^ 2)) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (sum_rowClusterMatrix_transpose_mulVec_sq_le n _).trans
    (mul_le_mul_of_nonneg_left (sum_proj_mulVec_sq_le_sqrt_sq hV w) (Nat.cast_nonneg n))

private lemma sum_colCluster_proj_sq_le {n r : ℕ} {V : Matrix (Fin (n ^ 2)) (Fin r) ℝ}
    (hV : Vᵀ * V = 1) (w : Fin (n ^ 2) → ℝ) :
    ∑ j : Fin n, ((colClusterMatrix n)ᵀ.mulVec ((V * Vᵀ).mulVec w) j) ^ 2 ≤
      (Real.sqrt (n : ℝ) * Real.sqrt (∑ s : Fin (n ^ 2), (w s) ^ 2)) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (sum_colClusterMatrix_transpose_mulVec_sq_le n _).trans
    (mul_le_mul_of_nonneg_left (sum_proj_mulVec_sq_le_sqrt_sq hV w) (Nat.cast_nonneg n))

private lemma measureReal_det_proj_three_split_le {n r : ℕ} {μ_η μ_ξ μ_ζ : Measure ℝ}
    [IsProbabilityMeasure μ_η] [IsProbabilityMeasure μ_ξ] [IsProbabilityMeasure μ_ζ]
    (V : Matrix (Fin (n ^ 2)) (Fin r) ℝ) (w : Fin (n ^ 2) → ℝ) (c : ℝ) :
    (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ).real
      {ω | 3 * c < |dotProduct w ((V * Vᵀ).mulVec (randomEffectsVec n ω))|} ≤
      (Measure.pi fun _ : Fin n ↦ μ_η).real
        {v | c < |∑ i : Fin n, ((rowClusterMatrix n)ᵀ.mulVec ((V * Vᵀ).mulVec w) i) * v i|} +
      (Measure.pi fun _ : Fin n ↦ μ_ξ).real
        {v | c < |∑ j : Fin n, ((colClusterMatrix n)ᵀ.mulVec ((V * Vᵀ).mulVec w) j) * v j|} +
      (Measure.pi fun _ : Fin (n ^ 2) ↦ μ_ζ).real
        {v | c < |∑ s : Fin (n ^ 2), ((V * Vᵀ).mulVec w s) * v s|} := by
  let u := (V * Vᵀ).mulVec w
  let a₁ := (rowClusterMatrix n)ᵀ.mulVec u; let a₂ := (colClusterMatrix n)ᵀ.mulVec u
  refine measureReal_randomEffectsMeasure_le_sum
    (measurableSet_gt_abs_weighted_sum a₁ c) (measurableSet_gt_abs_weighted_sum a₂ c)
    (measurableSet_gt_abs_weighted_sum u c) fun ω hω ↦ ?_
  change 3 * c < _ at hω
  have hdecomp : dotProduct w ((V * Vᵀ).mulVec (randomEffectsVec n ω)) =
      (∑ i : Fin n, a₁ i * ω.1 i) + (∑ j : Fin n, a₂ j * ω.2.1 j) +
      (∑ s : Fin (n ^ 2), u s * dyadicCellVec n ω.2.2 s) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
      Matrix.transpose_transpose, randomEffectsVec_eq_cluster_sum, dotProduct_add, dotProduct_add,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]; rfl
  rw [hdecomp] at hω; by_contra hnot
  simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred, Function.comp_apply,
    not_or, not_lt] at hnot
  linarith [abs_add_le ((∑ i : Fin n, a₁ i * ω.1 i) + ∑ j : Fin n, a₂ j * ω.2.1 j)
      (∑ s : Fin (n ^ 2), u s * dyadicCellVec n ω.2.2 s),
    abs_add_le (∑ i : Fin n, a₁ i * ω.1 i) (∑ j : Fin n, a₂ j * ω.2.1 j),
    hnot.1.1, hnot.1.2, hnot.2]

private lemma measureReal_det_iid_proj_eq {n r : ℕ} (μ_ζ : Measure ℝ) [SigmaFinite μ_ζ]
    (V : Matrix (Fin (n ^ 2)) (Fin r) ℝ) (w : Fin (n ^ 2) → ℝ) (c : ℝ) :
    (randomEffectsMeasure (n := n) (Measure.dirac 0) (Measure.dirac 0) μ_ζ).real
      {ω | c < |dotProduct w ((V * Vᵀ).mulVec (randomEffectsVec n ω))|} =
    (Measure.pi fun _ : Fin (n ^ 2) ↦ μ_ζ).real
      {v | c < |∑ s : Fin (n ^ 2), ((V * Vᵀ).mulVec w s) * v s|} := by
  let S := {v : Fin (n ^ 2) → ℝ | c < |∑ s : Fin (n ^ 2), ((V * Vᵀ).mulVec w s) * v s|}
  have hpre : {ω : RandomEffectsSpace n |
      c < |dotProduct w ((V * Vᵀ).mulVec (randomEffectsVec n ω))|} =
      randomEffectsVec n ⁻¹' S := by
    ext ω; simp only [Set.mem_ofPred, Set.mem_preimage, S, dotProduct_proj_eq_sum V w]
  rw [hpre, measureReal_preimage_of_measurePreserving (s := S)
    (measurePreserving_randomEffectsVec_dirac_zero n μ_ζ)
    (measurableSet_gt_abs_weighted_sum ((V * Vᵀ).mulVec w) c)]

private lemma measureReal_pi_weighted_chebyshev_gt_le {m : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hmean : ∫ x : ℝ, x ∂ν = 0)
    (hsq : Integrable (fun x : ℝ ↦ x ^ 2) ν) {B : ℝ} (hB : 0 ≤ B)
    {a : Fin m → ℝ} (ha : ∑ i : Fin m, (a i) ^ 2 ≤ B ^ 2) {K : ℝ} (hK : 0 < K) :
    (Measure.pi fun _ : Fin m ↦ ν).real {v | K * B < |∑ i : Fin m, a i * v i|} ≤
      (∫ x : ℝ, x ^ 2 ∂ν) / K ^ 2 := by
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have ha0 (i : Fin m) : a i = 0 := sq_eq_zero_iff.mp (le_antisymm
      ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j)) (Finset.mem_univ i)).trans
        (by simpa using ha)) (sq_nonneg _))
    rw [show {v : Fin m → ℝ | K * 0 < |∑ i : Fin m, a i * v i|} = ∅ by ext v; simp [ha0],
      measureReal_empty]; exact div_nonneg (integral_sq_nonneg ν) (sq_nonneg K)
  · have hsub : {v : Fin m → ℝ | K * B < |∑ i : Fin m, a i * v i|} ⊆
        {v : Fin m → ℝ | K * B ≤ |∑ i : Fin m, a i * v i|} := fun _ (hv : K * B < _) ↦ hv.le
    have h1 := (measureReal_mono hsub).trans (measureReal_abs_ge_le_integral_sq_div
      (measurable_weighted_sum a) (integrable_pi_sq_weighted_sum_comp measurable_id hsq a)
      (mul_pos hK hB_pos))
    have h2 := integral_pi_sq_weighted_sum_comp_eq measurable_id hmean hsq a
    simp only [id_eq] at h2; rw [h2] at h1
    exact (h1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (integral_sq_nonneg ν)) (sq_nonneg _))).trans_eq
      (by field_simp [hK.ne', hB_pos.ne'])

/-- Uniform eventual deterministic-vector bound for $t \in [0, 1)$: eventually in $n$, uniformly
over $r$, $V \in \mathbb{R}^{n^2 \times r}$ with $V^\top V = I_r$, and $w \in \mathbb{R}^{n^2}$,
$\mathbb{P}(|w^\top V V^\top \boldsymbol{\varepsilon}| > \delta \|w\|_2 n^{1/(1+t)}) \le
\varepsilon_{\mathrm{prob}}$. -/
theorem eventually_deterministic_proj_error_lt_one {μ_η μ_ξ μ_ζ : Measure ℝ}
    (hη : IsZeroMeanLaw μ_η) (hξ : IsZeroMeanLaw μ_ξ) (hζ : IsZeroMeanLaw μ_ζ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hm_η : HasFiniteMoment μ_η (1 + t)) (hm_ξ : HasFiniteMoment μ_ξ (1 + t))
    (hm_ζ : HasFiniteMoment μ_ζ (1 + t)) {δ ε_prob : ℝ} (hδ : 0 < δ) (hε : 0 < ε_prob) :
    ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (V : Matrix (Fin (n ^ 2)) (Fin r) ℝ), Vᵀ * V = 1 →
      ∀ w : Fin (n ^ 2) → ℝ, (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ).real
        {ω | δ * Real.sqrt (∑ s : Fin (n ^ 2), (w s) ^ 2) * (n : ℝ) ^ (1 / (1 + t)) <
          |dotProduct w ((V * Vᵀ).mulVec (randomEffectsVec n ω))|} ≤ ε_prob := by
  rcases hη with ⟨_, _, hη0⟩; rcases hξ with ⟨_, _, hξ0⟩; rcases hζ with ⟨_, _, hζ0⟩
  have hn_t : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hδ3 : 0 < δ / 3 := by positivity
  have hε3 : 0 < ε_prob / 3 := by positivity
  filter_upwards [eventually_measureReal_weighted_sum_l1AddT_lt hn_t hη0 ht0 ht1 hm_η hδ3 hε3,
    eventually_measureReal_weighted_sum_l1AddT_lt hn_t hξ0 ht0 ht1 hm_ξ hδ3 hε3,
    eventually_measureReal_weighted_sum_l1AddT_lt tendsto_natCast_sq_atTop hζ0 ht0 ht1 hm_ζ hδ3 hε3,
    eventually_ge_atTop (1 : ℕ)] with n h1 h2 h3 hn1 r V hV w
  let Ww := Real.sqrt (∑ s : Fin (n ^ 2), (w s) ^ 2)
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  have ht1_ne : (1 + t : ℝ) ≠ 0 := by linarith
  have hexp1 : (δ / 3) * (Real.sqrt (n : ℝ) * Ww) * (n : ℝ) ^ ((1 - t) / (2 * (1 + t))) =
      (δ / 3) * Ww * (n : ℝ) ^ (1 / (1 + t)) := by
    rw [Real.sqrt_eq_rpow, show (δ / 3) * ((n : ℝ) ^ (1 / 2 : ℝ) * Ww) *
        (n : ℝ) ^ ((1 - t) / (2 * (1 + t))) =
        (δ / 3) * Ww * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ ((1 - t) / (2 * (1 + t)))) by ring,
      ← Real.rpow_add hn_pos]; congr 2; field_simp [ht1_ne]; ring
  have hexp3_le : (δ / 3) * Ww * ((n ^ 2 : ℕ) : ℝ) ^ ((1 - t) / (2 * (1 + t))) ≤
      (δ / 3) * Ww * (n : ℝ) ^ (1 / (1 + t)) := by
    rw [natCast_sq_rpow_half_eq n ht1_ne]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1)
      (div_le_div_of_nonneg_right (by linarith) (by positivity))) (by positivity)
  let c : ℝ := (δ / 3) * Ww * (n : ℝ) ^ (1 / (1 + t))
  have hsplit := measureReal_det_proj_three_split_le (μ_η := μ_η) (μ_ξ := μ_ξ) (μ_ζ := μ_ζ) V w c
  rw [show 3 * c = δ * Ww * (n : ℝ) ^ (1 / (1 + t)) by dsimp [c]; ring] at hsplit
  have hb₁ := h1 (Real.sqrt (n : ℝ) * Ww) (by positivity) _ (sum_rowCluster_proj_sq_le hV w)
  have hb₂ := h2 (Real.sqrt (n : ℝ) * Ww) (by positivity) _ (sum_colCluster_proj_sq_le hV w)
  rw [hexp1] at hb₁ hb₂
  have hsub3 : {v : Fin (n ^ 2) → ℝ | c < |∑ s : Fin (n ^ 2), ((V * Vᵀ).mulVec w s) * v s|} ⊆
      {v : Fin (n ^ 2) → ℝ | (δ / 3) * Ww * ((n ^ 2 : ℕ) : ℝ) ^ ((1 - t) / (2 * (1 + t))) <
        |∑ s : Fin (n ^ 2), ((V * Vᵀ).mulVec w s) * v s|} := fun _ hv ↦ hexp3_le.trans_lt hv
  have hb₃ := (measureReal_mono hsub3).trans
    (h3 Ww (Real.sqrt_nonneg _) _ (sum_proj_mulVec_sq_le_sqrt_sq hV w))
  linarith

/-- Finite-sample deterministic-vector Chebyshev tail bound for $t = 1$: for $n \ge 1$,
$V^\top V = I_r$, $w \in \mathbb{R}^{n^2}$, and $M > 0$,
$\mathbb{P}(|w^\top V V^\top \boldsymbol{\varepsilon}| > M \|w\|_2 n^{1/2}) \le
9 (\mathbb{E}[\eta_1^2] + \mathbb{E}[\xi_1^2] + \mathbb{E}[\zeta_{11}^2]) / M^2$. -/
theorem measureReal_deterministic_proj_error_eq_one_le {μ_η μ_ξ μ_ζ : Measure ℝ}
    (hη : IsZeroMeanLaw μ_η) (hξ : IsZeroMeanLaw μ_ξ) (hζ : IsZeroMeanLaw μ_ζ)
    (hη2 : Integrable (fun x : ℝ ↦ x ^ 2) μ_η) (hξ2 : Integrable (fun x : ℝ ↦ x ^ 2) μ_ξ)
    (hζ2 : Integrable (fun x : ℝ ↦ x ^ 2) μ_ζ) {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    {V : Matrix (Fin (n ^ 2)) (Fin r) ℝ} (hV : Vᵀ * V = 1)
    (w : Fin (n ^ 2) → ℝ) {M : ℝ} (hM : 0 < M) :
    (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ).real
      {ω | M * Real.sqrt (∑ s : Fin (n ^ 2), (w s) ^ 2) * (n : ℝ) ^ (1 / 2 : ℝ) <
        |dotProduct w ((V * Vᵀ).mulVec (randomEffectsVec n ω))|} ≤
      (9 * ((∫ x : ℝ, x ^ 2 ∂μ_η) + (∫ x : ℝ, x ^ 2 ∂μ_ξ) + ∫ x : ℝ, x ^ 2 ∂μ_ζ)) / M ^ 2 := by
  rcases hη with ⟨_, _, hη0⟩; rcases hξ with ⟨_, _, hξ0⟩; rcases hζ with ⟨_, _, hζ0⟩
  let Ww : ℝ := Real.sqrt (∑ s : Fin (n ^ 2), (w s) ^ 2)
  let B : ℝ := Real.sqrt (n : ℝ) * Ww
  have hB : 0 ≤ B := by positivity
  have hu_le_B : ∑ s : Fin (n ^ 2), ((V * Vᵀ).mulVec w s) ^ 2 ≤ B ^ 2 := by
    rw [show B ^ 2 = (n : ℝ) * Ww ^ 2 by dsimp [B]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]]
    exact (sum_proj_mulVec_sq_le_sqrt_sq hV w).trans
      (le_mul_of_one_le_left (sq_nonneg Ww) (Nat.one_le_cast.mpr hn))
  have hsplit := measureReal_det_proj_three_split_le (μ_η := μ_η) (μ_ξ := μ_ξ) (μ_ζ := μ_ζ)
    V w ((M / 3) * B)
  rw [show 3 * ((M / 3) * B) = M * Ww * (n : ℝ) ^ (1 / 2 : ℝ) by
    dsimp [B]; rw [Real.sqrt_eq_rpow]; ring] at hsplit
  have hM3 : 0 < M / 3 := by positivity
  exact (hsplit.trans (add_le_add (add_le_add
    (measureReal_pi_weighted_chebyshev_gt_le hη0 hη2 hB (sum_rowCluster_proj_sq_le hV w) hM3)
    (measureReal_pi_weighted_chebyshev_gt_le hξ0 hξ2 hB (sum_colCluster_proj_sq_le hV w) hM3))
    (measureReal_pi_weighted_chebyshev_gt_le hζ0 hζ2 hB hu_le_B hM3))).trans_eq (by ring)

private lemma eventually_det_iid_lt_one {μ_ζ : Measure ℝ} (hζ : IsZeroMeanLaw μ_ζ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hm_ζ : HasFiniteMoment μ_ζ (1 + t))
    {δ ε_prob : ℝ} (hδ : 0 < δ) (hε : 0 < ε_prob) :
    ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (V : Matrix (Fin (n ^ 2)) (Fin r) ℝ), Vᵀ * V = 1 →
      ∀ w : Fin (n ^ 2) → ℝ,
        (randomEffectsMeasure (n := n) (Measure.dirac 0) (Measure.dirac 0) μ_ζ).real
          {ω | δ * Real.sqrt (∑ s : Fin (n ^ 2), (w s) ^ 2) * (n : ℝ) ^ ((1 - t) / (1 + t)) <
            |dotProduct w ((V * Vᵀ).mulVec (randomEffectsVec n ω))|} ≤ ε_prob := by
  rcases hζ with ⟨_, _, hζ0⟩
  filter_upwards [eventually_measureReal_weighted_sum_l1AddT_lt tendsto_natCast_sq_atTop
    hζ0 ht0 ht1 hm_ζ hδ hε] with n hn r V hV w
  rw [measureReal_det_iid_proj_eq]
  have hb := hn (Real.sqrt (∑ s : Fin (n ^ 2), (w s) ^ 2)) (Real.sqrt_nonneg _) _
    (sum_proj_mulVec_sq_le_sqrt_sq hV w)
  rwa [natCast_sq_rpow_half_eq n (by linarith)] at hb

private lemma measureReal_det_iid_eq_one_le {μ_ζ : Measure ℝ} (hζ : IsZeroMeanLaw μ_ζ)
    (hζ2 : Integrable (fun x : ℝ ↦ x ^ 2) μ_ζ) (n r : ℕ)
    {V : Matrix (Fin (n ^ 2)) (Fin r) ℝ} (hV : Vᵀ * V = 1)
    (w : Fin (n ^ 2) → ℝ) {M : ℝ} (hM : 0 < M) :
    (randomEffectsMeasure (n := n) (Measure.dirac 0) (Measure.dirac 0) μ_ζ).real
      {ω | M * Real.sqrt (∑ s : Fin (n ^ 2), (w s) ^ 2) <
        |dotProduct w ((V * Vᵀ).mulVec (randomEffectsVec n ω))|} ≤
      (∫ x : ℝ, x ^ 2 ∂μ_ζ) / M ^ 2 := by
  rcases hζ with ⟨_, _, hζ0⟩; rw [measureReal_det_iid_proj_eq]
  exact measureReal_pi_weighted_chebyshev_gt_le hζ0 hζ2 (Real.sqrt_nonneg _)
    (sum_proj_mulVec_sq_le_sqrt_sq hV w) hM

/-! ### 3. Step 2: Covariate Error Norm Bound and Uniform Cross-Term Upper Bounds -/

/-- Explicit positive constant
$B_e = \sqrt{3 ((\mathbb{E}[(\eta_1^e)^2] + 1) + (\mathbb{E}[(\xi_1^e)^2] + 1) +
(\mathbb{E}[(\zeta_{11}^e)^2] + 1))}$ controlling $\|e\|_2 \le B_e n$ on the weak-law event. -/
noncomputable def covariateNormConst (μ_ηe μ_ξe μ_ζe : Measure ℝ) : ℝ :=
  Real.sqrt (3 * (((∫ x : ℝ, x ^ 2 ∂μ_ηe) + 1) + ((∫ x : ℝ, x ^ 2 ∂μ_ξe) + 1) +
    ((∫ x : ℝ, x ^ 2 ∂μ_ζe) + 1)))

theorem covariateNormConst_def (μ_ηe μ_ξe μ_ζe : Measure ℝ) :
    covariateNormConst μ_ηe μ_ξe μ_ζe =
      Real.sqrt (3 * (((∫ x : ℝ, x ^ 2 ∂μ_ηe) + 1) + ((∫ x : ℝ, x ^ 2 ∂μ_ξe) + 1) +
        ((∫ x : ℝ, x ^ 2 ∂μ_ζe) + 1))) := by rfl

/-- `covariateNormConst` is strictly positive for all measures. -/
theorem covariateNormConst_pos (μ_ηe μ_ξe μ_ζe : Measure ℝ) :
    0 < covariateNormConst μ_ηe μ_ξe μ_ζe := by
  rw [covariateNormConst_def]
  exact Real.sqrt_pos.mpr (by
    linarith [integral_sq_nonneg μ_ηe, integral_sq_nonneg μ_ξe, integral_sq_nonneg μ_ζe])

private lemma measurable_normSq_randomEffectsVec (n : ℕ) :
    Measurable fun ω_e : RandomEffectsSpace n ↦
      ∑ s : Fin (n ^ 2), (randomEffectsVec n ω_e s) ^ 2 :=
  Finset.measurable_sum Finset.univ fun s _ ↦
    ((measurable_pi_apply s).comp (measurable_randomEffectsVec n)).pow_const 2

private lemma measurableSet_gt_sum_sq {m : ℕ} (c : ℝ) :
    MeasurableSet {v : Fin m → ℝ | c < ∑ i : Fin m, (v i) ^ 2} :=
  measurableSet_lt measurable_const
    (Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const 2)

private lemma tendsto_measureReal_sum_sq_gt_zero {m : ℕ → ℕ}
    (hm_t : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hsq : Integrable (fun x : ℝ ↦ x ^ 2) ν) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (m n) ↦ ν).real
      {u : Fin (m n) → ℝ | ((∫ y : ℝ, y ^ 2 ∂ν) + 1) * (m n : ℝ) < ∑ i : Fin (m n), (u i) ^ 2})
      atTop (𝓝 0) := by
  have ha (n : ℕ) (i : Fin (m n)) : |(1 : ℝ) / (m n : ℝ)| ≤ 1 / (m n : ℝ) := by
    rw [abs_of_nonneg (by positivity)]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_measureReal_weighted_sq_centered hm_t hsq ha zero_lt_one)
  filter_upwards [hm_t.eventually_gt_atTop 0] with n hm_pos
  refine measureReal_mono fun u (hu : ((∫ y : ℝ, y ^ 2 ∂ν) + 1) * (m n : ℝ) < _) ↦ ?_
  change (1 : ℝ) ≤ _
  have hsum : (∑ i : Fin (m n), ((1 : ℝ) / (m n : ℝ)) * ((u i) ^ 2 - ∫ y : ℝ, y ^ 2 ∂ν)) =
      (∑ i : Fin (m n), (u i) ^ 2) / (m n : ℝ) - ∫ y : ℝ, y ^ 2 ∂ν := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [hm_pos.ne', div_eq_inv_mul]
  rw [hsum]; have hdiv := (lt_div_iff₀ hm_pos).mpr hu
  exact (by linarith : (1 : ℝ) ≤ (∑ i : Fin (m n), (u i) ^ 2) / (m n : ℝ) -
    ∫ y : ℝ, y ^ 2 ∂ν).trans (le_abs_self _)

/-- Weak-law tail bound $\mathbb{P}(\|e\|_2^2 > B_e^2 n^2) \to 0$ under finite second moments. -/
theorem tendsto_measureReal_randomEffectsVec_normSq_gt_zero {μ_ηe μ_ξe μ_ζe : Measure ℝ}
    [IsProbabilityMeasure μ_ηe] [IsProbabilityMeasure μ_ξe] [IsProbabilityMeasure μ_ζe]
    (hηe2 : Integrable (fun x : ℝ ↦ x ^ 2) μ_ηe) (hξe2 : Integrable (fun x : ℝ ↦ x ^ 2) μ_ξe)
    (hζe2 : Integrable (fun x : ℝ ↦ x ^ 2) μ_ζe) :
    Tendsto (fun n : ℕ ↦ (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).real
      {ω_e | (covariateNormConst μ_ηe μ_ξe μ_ζe) ^ 2 * (n : ℝ) ^ 2 <
        ∑ s : Fin (n ^ 2), (randomEffectsVec n ω_e s) ^ 2}) atTop (𝓝 0) := by
  have hn_t : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (by
    simpa using ((tendsto_measureReal_sum_sq_gt_zero hn_t hηe2).add
      (tendsto_measureReal_sum_sq_gt_zero hn_t hξe2)).add
      (tendsto_measureReal_sum_sq_gt_zero tendsto_natCast_sq_atTop hζe2))
  have hB_sq : (covariateNormConst μ_ηe μ_ξe μ_ζe) ^ 2 =
      3 * (((∫ x : ℝ, x ^ 2 ∂μ_ηe) + 1) + ((∫ x : ℝ, x ^ 2 ∂μ_ξe) + 1) +
        ((∫ x : ℝ, x ^ 2 ∂μ_ζe) + 1)) := by
    rw [covariateNormConst_def, Real.sq_sqrt]
    linarith [integral_sq_nonneg μ_ηe, integral_sq_nonneg μ_ξe, integral_sq_nonneg μ_ζe]
  refine measureReal_randomEffectsMeasure_le_sum (measurableSet_gt_sum_sq _)
    (measurableSet_gt_sum_sq _) (measurableSet_gt_sum_sq _) fun ω_e hω ↦ ?_
  change _ < _ at hω; by_contra hnot
  simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred, Function.comp_apply,
    not_or, not_lt] at hnot
  have hpt (s : Fin (n ^ 2)) : (randomEffectsVec n ω_e s) ^ 2 ≤
      3 * (((rowClusterMatrix n).mulVec ω_e.1 s) ^ 2 +
        ((colClusterMatrix n).mulVec ω_e.2.1 s) ^ 2 + (dyadicCellVec n ω_e.2.2 s) ^ 2) := by
    have heq := congrFun (randomEffectsVec_eq_cluster_sum n ω_e) s
    simp only [Pi.add_apply] at heq; rw [heq]
    nlinarith [sq_nonneg ((rowClusterMatrix n).mulVec ω_e.1 s -
        (colClusterMatrix n).mulVec ω_e.2.1 s),
      sq_nonneg ((rowClusterMatrix n).mulVec ω_e.1 s - dyadicCellVec n ω_e.2.2 s),
      sq_nonneg ((colClusterMatrix n).mulVec ω_e.2.1 s - dyadicCellVec n ω_e.2.2 s)]
  have hsum_le : (∑ s : Fin (n ^ 2), (randomEffectsVec n ω_e s) ^ 2) ≤
      3 * ((n : ℝ) * (∑ i : Fin n, (ω_e.1 i) ^ 2) + (n : ℝ) * (∑ j : Fin n, (ω_e.2.1 j) ^ 2) +
        ∑ s : Fin (n ^ 2), (dyadicCellVec n ω_e.2.2 s) ^ 2) :=
    (Finset.sum_le_sum fun s _ ↦ hpt s).trans_eq (by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        sum_rowClusterMatrix_mulVec_sq, sum_colClusterMatrix_mulVec_sq])
  rw [hB_sq] at hω
  nlinarith [hω.trans_le hsum_le, mul_le_mul_of_nonneg_left hnot.1.1 (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left hnot.1.2 (Nat.cast_nonneg n), hnot.2]

/-- High-probability norm bound $\mathbb{P}(\|e\|_2^2 \le B_e^2 n^2) \to 1$ as $n \to \infty$. -/
theorem tendsto_measureReal_randomEffectsVec_normSq_le_one {μ_ηe μ_ξe μ_ζe : Measure ℝ}
    [IsProbabilityMeasure μ_ηe] [IsProbabilityMeasure μ_ξe] [IsProbabilityMeasure μ_ζe]
    (hηe2 : Integrable (fun x : ℝ ↦ x ^ 2) μ_ηe) (hξe2 : Integrable (fun x : ℝ ↦ x ^ 2) μ_ξe)
    (hζe2 : Integrable (fun x : ℝ ↦ x ^ 2) μ_ζe) :
    Tendsto (fun n : ℕ ↦ (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).real
      {ω_e | ∑ s : Fin (n ^ 2), (randomEffectsVec n ω_e s) ^ 2 ≤
        (covariateNormConst μ_ηe μ_ξe μ_ζe) ^ 2 * (n : ℝ) ^ 2}) atTop (𝓝 1) := by
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_measureReal_randomEffectsVec_normSq_gt_zero hηe2 hξe2 hζe2)
  rw [sub_zero] at h1; refine h1.congr fun n ↦ ?_
  let E : Set (RandomEffectsSpace n) :=
    {ω_e | ∑ s : Fin (n ^ 2), (randomEffectsVec n ω_e s) ^ 2 ≤
      (covariateNormConst μ_ηe μ_ξe μ_ζe) ^ 2 * (n : ℝ) ^ 2}
  have hEc : Eᶜ = {ω_e | (covariateNormConst μ_ηe μ_ξe μ_ζe) ^ 2 * (n : ℝ) ^ 2 <
      ∑ s : Fin (n ^ 2), (randomEffectsVec n ω_e s) ^ 2} := by ext ω_e; simp [E]
  rw [← hEc, probReal_compl_eq_one_sub
    (measurableSet_le (measurable_normSq_randomEffectsVec n) measurable_const)]; ring

private lemma measurableSet_prod_proj_ge (n : ℕ) {r : ℕ}
    (V : Matrix (Fin (n ^ 2)) (Fin r) ℝ) (c : ℝ) :
    MeasurableSet {p : RandomEffectsSpace n × RandomEffectsSpace n |
      c ≤ |dotProduct (randomEffectsVec n p.1) ((V * Vᵀ).mulVec (randomEffectsVec n p.2))|} := by
  have hv1 : Measurable fun p : RandomEffectsSpace n × RandomEffectsSpace n ↦
      randomEffectsVec n p.1 := (measurable_randomEffectsVec n).comp measurable_fst
  have hv2 : Measurable fun p : RandomEffectsSpace n × RandomEffectsSpace n ↦
      (V * Vᵀ).mulVec (randomEffectsVec n p.2) :=
    (Measurable.of_eval fun s ↦ Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul (measurable_pi_apply k)).comp
      ((measurable_randomEffectsVec n).comp measurable_snd)
  exact measurableSet_le measurable_const (continuous_abs.measurable.comp
    (Finset.measurable_sum Finset.univ fun s _ ↦
      ((measurable_pi_apply s).comp hv1).mul ((measurable_pi_apply s).comp hv2)))

private lemma eventually_prod_proj_ge_le_of_det {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {κ : ℝ}
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe)
    (hCov : IsCovariateErrorMoment μ_ηe μ_ξe μ_ζe κ)
    {K : ℝ} (hK : 0 < K) {scale c : ℕ → ℝ} {ε_prob : ℝ} (hε : 0 < ε_prob)
    (hscale : ∀ n : ℕ, 1 ≤ n → 0 < scale n)
    (hc : ∀ n : ℕ, 1 ≤ n →
      c n = (2 * covariateNormConst μ_ηe μ_ξe μ_ζe * K) * ((n : ℝ) * scale n))
    (hdet : ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (V : Matrix (Fin (n ^ 2)) (Fin r) ℝ), Vᵀ * V = 1 →
      ∀ w : Fin (n ^ 2) → ℝ, (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ).real
        {ω | K * Real.sqrt (∑ s : Fin (n ^ 2), (w s) ^ 2) * scale n <
          |dotProduct w ((V * Vᵀ).mulVec (randomEffectsVec n ω))|} ≤ ε_prob / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (V : Matrix (Fin (n ^ 2)) (Fin r) ℝ), Vᵀ * V = 1 →
      ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
        (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)).real
        {p | c n ≤ |dotProduct (randomEffectsVec n p.1)
          ((V * Vᵀ).mulVec (randomEffectsVec n p.2))|} ≤ ε_prob := by
  have := hMod.2.2.2.1.1; have := hMod.2.2.2.2.1.1; have := hMod.2.2.2.2.2.1
  have := hMod.1.1; have := hMod.2.1.1; have := hMod.2.2.1.1
  let B := covariateNormConst μ_ηe μ_ξe μ_ζe
  have hB : 0 < B := covariateNormConst_pos μ_ηe μ_ξe μ_ζe
  have hε2 : 0 < ε_prob / 2 := half_pos hε
  filter_upwards [hdet, (tendsto_measureReal_randomEffectsVec_normSq_gt_zero
      hCov.2.1 hCov.2.2.2.1 hCov.2.2.2.2.2.1).eventually (gt_mem_nhds hε2),
    eventually_ge_atTop (1 : ℕ)] with n hn_det hnorm hn1 r V hV
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsc_pos := hscale n hn1
  let E : Set (RandomEffectsSpace n) :=
    {ω_e | ∑ s : Fin (n ^ 2), (randomEffectsVec n ω_e s) ^ 2 ≤ B ^ 2 * (n : ℝ) ^ 2}
  have hEc : Eᶜ = {ω_e | B ^ 2 * (n : ℝ) ^ 2 <
      ∑ s : Fin (n ^ 2), (randomEffectsVec n ω_e s) ^ 2} := by ext ω_e; simp [E]
  have hsec : ∀ ω_e ∈ E, (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ).real
      (Prod.mk ω_e ⁻¹' {p | c n ≤ |dotProduct (randomEffectsVec n p.1)
        ((V * Vᵀ).mulVec (randomEffectsVec n p.2))|}) ≤ ε_prob / 2 := fun ω_e hω_e ↦ by
    have hω_sq : ∑ s : Fin (n ^ 2), (randomEffectsVec n ω_e s) ^ 2 ≤ (B * (n : ℝ)) ^ 2 := by
      rw [mul_pow]; exact hω_e
    have hsqrt := Real.sqrt_le_iff.mpr ⟨by positivity, hω_sq⟩
    have hlt : K * Real.sqrt (∑ s : Fin (n ^ 2), (randomEffectsVec n ω_e s) ^ 2) * scale n <
        c n := by
      have h1 : K * Real.sqrt (∑ s : Fin (n ^ 2), (randomEffectsVec n ω_e s) ^ 2) * scale n ≤
          (B * K) * ((n : ℝ) * scale n) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt hK.le)
          hsc_pos.le).trans_eq (by ring)
      rw [hc n hn1]
      exact h1.trans_lt
        (mul_lt_mul_of_pos_right (by linarith [mul_pos hB hK]) (mul_pos hn_pos hsc_pos))
    have hsub_sec : Prod.mk ω_e ⁻¹' {p : RandomEffectsSpace n × RandomEffectsSpace n | c n ≤
        |dotProduct (randomEffectsVec n p.1) ((V * Vᵀ).mulVec (randomEffectsVec n p.2))|} ⊆
        {ω | K * Real.sqrt (∑ s : Fin (n ^ 2), (randomEffectsVec n ω_e s) ^ 2) * scale n <
          |dotProduct (randomEffectsVec n ω_e) ((V * Vᵀ).mulVec (randomEffectsVec n ω))|} :=
      fun _ hω ↦ hlt.trans_le hω
    exact (measureReal_mono hsub_sec).trans (hn_det r V hV (randomEffectsVec n ω_e))
  have hprod := measureReal_prod_le_of_section_le
    (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe) (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)
    (measurableSet_prod_proj_ge n V (c n))
    (measurableSet_le (measurable_normSq_randomEffectsVec n) measurable_const) hε2.le hsec
  rw [hEc] at hprod
  have hnorm' : (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).real
      {ω_e | B ^ 2 * (n : ℝ) ^ 2 < ∑ s : Fin (n ^ 2), (randomEffectsVec n ω_e s) ^ 2} <
      ε_prob / 2 := hnorm
  linarith

private lemma exists_pos_div_sq_le {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ M' > 0, C / M' ^ 2 ≤ ε / 2 := by
  refine ⟨Real.sqrt (2 * (C + 1) / ε), Real.sqrt_pos.mpr (by positivity), ?_⟩
  rw [Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
  have hrew : (ε / 2) * (2 * (C + 1) / ε) = C + 1 := by field_simp [hε.ne']
  linarith

private lemma tendsto_zero_of_eventually_le {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hev : ∀ ε > 0, ∀ᶠ n in atTop, f n ≤ ε) : Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hev (ε / 2) (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf n)]; linarith

/-- Uniform eventual upper bound for $|e^\top V V^\top \boldsymbol{\varepsilon}|$ at rate
$n^{(2+t)/(1+t)}$ for $t \in [0, 1)$ under `IsRandomEffectsErrorModel` and `IsErrorMomentFinite`. -/
theorem eventually_lemma1_upp_bound_lt_one {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {t κ : ℝ}
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsErrorMomentFinite μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe t κ)
    (ht1 : t < 1) {δ ε_prob : ℝ} (hδ : 0 < δ) (hε : 0 < ε_prob) :
    ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (V : Matrix (Fin (n ^ 2)) (Fin r) ℝ), Vᵀ * V = 1 →
      ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
        (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)).real
        {p | δ * (n : ℝ) ^ ((2 + t) / (1 + t)) ≤
          |dotProduct (randomEffectsVec n p.1) ((V * Vᵀ).mulVec (randomEffectsVec n p.2))|} ≤
        ε_prob := by
  have hB : 0 < covariateNormConst μ_ηe μ_ξe μ_ζe := covariateNormConst_pos _ _ _
  refine eventually_prod_proj_ge_le_of_det hMod hMom.2.2.2.2 (div_pos hδ (mul_pos zero_lt_two hB))
    hε (fun n hn ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) (fun n hn ↦ ?_)
    (eventually_deterministic_proj_error_lt_one hMod.1 hMod.2.1 hMod.2.2.1 hMom.1.1 ht1
      hMom.2.1 hMom.2.2.1 hMom.2.2.2.1 (div_pos hδ (mul_pos zero_lt_two hB)) (half_pos hε))
  have ht1_ne : (1 + t : ℝ) ≠ 0 := by linarith [hMom.1.1]
  rw [mul_rpow_eq_rpow_one_add (Nat.cast_pos.mpr hn),
    show 1 + 1 / (1 + t) = (2 + t) / (1 + t) by field_simp [ht1_ne]; ring]
  field_simp [hB.ne']

/-- Sequential convergence $|e^\top V_n V_n^\top \boldsymbol{\varepsilon}| = o_p(n^{(2+t)/(1+t)})$
for $t \in [0, 1)$ under `IsRandomEffectsErrorModel` and `IsErrorMomentFinite`. -/
theorem lemma1_upp_bound_lt_one_finite {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {t κ : ℝ}
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsErrorMomentFinite μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe t κ)
    (ht1 : t < 1) {r : ℕ → ℕ} {V : (n : ℕ) → Matrix (Fin (n ^ 2)) (Fin (r n)) ℝ}
    (hV : ∀ n : ℕ, (V n)ᵀ * V n = 1) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
      (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)).real {p | δ * (n : ℝ) ^ ((2 + t) / (1 + t)) ≤
        |dotProduct (randomEffectsVec n p.1) ((V n * (V n)ᵀ).mulVec (randomEffectsVec n p.2))|})
      atTop (𝓝 0) :=
  tendsto_zero_of_eventually_le (fun _ ↦ measureReal_nonneg) fun _ hε ↦
    (eventually_lemma1_upp_bound_lt_one hMod hMom ht1 hδ hε).mono fun n hn ↦ hn (r n) (V n) (hV n)

/-- Sequential convergence $|e^\top V_n V_n^\top \boldsymbol{\varepsilon}| = o_p(n^{(2+t)/(1+t)})$
for $t \in [0, 1)$ under `IsRandomEffectsErrorModel` and `IsErrorMomentAssumption`. -/
theorem lemma1_upp_bound_lt_one {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {t κ : ℝ}
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsErrorMomentAssumption μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe t κ)
    (ht1 : t < 1) {r : ℕ → ℕ} {V : (n : ℕ) → Matrix (Fin (n ^ 2)) (Fin (r n)) ℝ}
    (hV : ∀ n : ℕ, (V n)ᵀ * V n = 1) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
      (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)).real {p | δ * (n : ℝ) ^ ((2 + t) / (1 + t)) ≤
        |dotProduct (randomEffectsVec n p.1) ((V n * (V n)ᵀ).mulVec (randomEffectsVec n p.2))|})
      atTop (𝓝 0) :=
  lemma1_upp_bound_lt_one_finite hMod hMom.toFinite ht1 hV hδ

/-- Uniform stochastic boundedness $|e^\top V V^\top \boldsymbol{\varepsilon}| = O_p(n^{3/2})$ for
$t = 1$ under `IsRandomEffectsErrorModel` and `IsErrorMomentFinite`. -/
theorem eventually_lemma1_upp_bound_eq_one {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {κ : ℝ}
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsErrorMomentFinite μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe 1 κ) {ε_prob : ℝ} (hε : 0 < ε_prob) :
    ∃ M > 0, ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (V : Matrix (Fin (n ^ 2)) (Fin r) ℝ), Vᵀ * V = 1 →
      ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
        (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)).real
        {p | M * (n : ℝ) ^ (3 / 2 : ℝ) ≤
          |dotProduct (randomEffectsVec n p.1) ((V * Vᵀ).mulVec (randomEffectsVec n p.2))|} ≤
        ε_prob := by
  have hB : 0 < covariateNormConst μ_ηe μ_ξe μ_ζe := covariateNormConst_pos _ _ _
  have hC : 0 ≤ 9 * ((∫ x : ℝ, x ^ 2 ∂μ_η) + (∫ x : ℝ, x ^ 2 ∂μ_ξ) + ∫ x : ℝ, x ^ 2 ∂μ_ζ) := by
    linarith [integral_sq_nonneg μ_η, integral_sq_nonneg μ_ξ, integral_sq_nonneg μ_ζ]
  obtain ⟨M', hM', hCM'⟩ := exists_pos_div_sq_le hC hε
  refine ⟨2 * covariateNormConst μ_ηe μ_ξe μ_ζe * M', by positivity,
    eventually_prod_proj_ge_le_of_det hMod hMom.2.2.2.2 hM' hε
      (scale := fun n ↦ (n : ℝ) ^ (1 / 2 : ℝ))
      (fun n hn ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (1 / 2 : ℝ)) (fun n hn ↦ ?_) ?_⟩
  · rw [mul_rpow_eq_rpow_one_add (Nat.cast_pos.mpr hn), show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1 r V hV w
    exact (measureReal_deterministic_proj_error_eq_one_le hMod.1 hMod.2.1 hMod.2.2.1
      (integrable_sq_of_hasFiniteMoment_two hMom.2.1)
      (integrable_sq_of_hasFiniteMoment_two hMom.2.2.1)
      (integrable_sq_of_hasFiniteMoment_two hMom.2.2.2.1) hn1 r hV w hM').trans hCM'

/-- Sequential stochastic boundedness $|e^\top V_n V_n^\top \boldsymbol{\varepsilon}| =
O_p(n^{3/2})$ for $t = 1$ under `IsRandomEffectsErrorModel` and `IsErrorMomentAssumption`. -/
theorem lemma1_upp_bound_eq_one {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {κ : ℝ}
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsErrorMomentAssumption μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe 1 κ)
    {r : ℕ → ℕ} {V : (n : ℕ) → Matrix (Fin (n ^ 2)) (Fin (r n)) ℝ}
    (hV : ∀ n : ℕ, (V n)ᵀ * V n = 1) {ε_prob : ℝ} (hε : 0 < ε_prob) :
    ∃ M > 0, ∀ᶠ n : ℕ in atTop, ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
      (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)).real {p | M * (n : ℝ) ^ (3 / 2 : ℝ) ≤
        |dotProduct (randomEffectsVec n p.1) ((V n * (V n)ᵀ).mulVec (randomEffectsVec n p.2))|} ≤
      ε_prob := by
  obtain ⟨M, hM, hev⟩ := eventually_lemma1_upp_bound_eq_one hMod hMom.toFinite hε
  exact ⟨M, hM, hev.mono fun n hn ↦ hn (r n) (V n) (hV n)⟩

/-- Uniform eventual upper bound in the i.i.d. specialization ($\mu_\eta = \mu_\xi = \delta_0$) at
rate $n^{2/(1+t)}$ for $t \in [0, 1)$. -/
theorem eventually_lemma3_upp_bound_iid_lt_one {μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {t κ : ℝ}
    (hMod : IsRandomEffectsErrorModel (Measure.dirac 0) (Measure.dirac 0) μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsIidErrorMomentAssumption μ_ζ μ_ηe μ_ξe μ_ζe t κ)
    (ht1 : t < 1) {δ ε_prob : ℝ} (hδ : 0 < δ) (hε : 0 < ε_prob) :
    ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (V : Matrix (Fin (n ^ 2)) (Fin r) ℝ), Vᵀ * V = 1 →
      ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
        (randomEffectsMeasure (n := n) (Measure.dirac 0) (Measure.dirac 0) μ_ζ)).real
        {p | δ * (n : ℝ) ^ (2 / (1 + t)) ≤
          |dotProduct (randomEffectsVec n p.1) ((V * Vᵀ).mulVec (randomEffectsVec n p.2))|} ≤
        ε_prob := by
  have hB : 0 < covariateNormConst μ_ηe μ_ξe μ_ζe := covariateNormConst_pos _ _ _
  refine eventually_prod_proj_ge_le_of_det hMod hMom.2.2 (div_pos hδ (mul_pos zero_lt_two hB))
    hε (fun n hn ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) (fun n hn ↦ ?_)
    (eventually_det_iid_lt_one hMod.2.2.1 hMom.1.1 ht1 hMom.2.1.1
      (div_pos hδ (mul_pos zero_lt_two hB)) (half_pos hε))
  have ht1_ne : (1 + t : ℝ) ≠ 0 := by linarith [hMom.1.1]
  rw [mul_rpow_eq_rpow_one_add (Nat.cast_pos.mpr hn),
    show 1 + (1 - t) / (1 + t) = 2 / (1 + t) by field_simp [ht1_ne]; ring]
  field_simp [hB.ne']

/-- Sequential convergence $|e^\top V_n V_n^\top \boldsymbol{\varepsilon}| = o_p(n^{2/(1+t)})$ for
$t \in [0, 1)$ when $\mu_\eta = \mu_\xi = \delta_0$. -/
theorem lemma3_upp_bound_iid_lt_one {μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {t κ : ℝ}
    (hMod : IsRandomEffectsErrorModel (Measure.dirac 0) (Measure.dirac 0) μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsIidErrorMomentAssumption μ_ζ μ_ηe μ_ξe μ_ζe t κ)
    (ht1 : t < 1) {r : ℕ → ℕ} {V : (n : ℕ) → Matrix (Fin (n ^ 2)) (Fin (r n)) ℝ}
    (hV : ∀ n : ℕ, (V n)ᵀ * V n = 1) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
      (randomEffectsMeasure (n := n) (Measure.dirac 0) (Measure.dirac 0) μ_ζ)).real
        {p | δ * (n : ℝ) ^ (2 / (1 + t)) ≤
          |dotProduct (randomEffectsVec n p.1) ((V n * (V n)ᵀ).mulVec (randomEffectsVec n p.2))|})
      atTop (𝓝 0) :=
  tendsto_zero_of_eventually_le (fun _ ↦ measureReal_nonneg) fun _ hε ↦
    (eventually_lemma3_upp_bound_iid_lt_one hMod hMom ht1 hδ hε).mono fun n hn ↦
      hn (r n) (V n) (hV n)

/-- Uniform stochastic boundedness $|e^\top V V^\top \boldsymbol{\varepsilon}| = O_p(n)$ for
$t = 1$ when $\mu_\eta = \mu_\xi = \delta_0$. -/
theorem eventually_lemma3_upp_bound_iid_eq_one {μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {κ : ℝ}
    (hMod : IsRandomEffectsErrorModel (Measure.dirac 0) (Measure.dirac 0) μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsIidErrorMomentAssumption μ_ζ μ_ηe μ_ξe μ_ζe 1 κ) {ε_prob : ℝ} (hε : 0 < ε_prob) :
    ∃ M > 0, ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (V : Matrix (Fin (n ^ 2)) (Fin r) ℝ), Vᵀ * V = 1 →
      ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
        (randomEffectsMeasure (n := n) (Measure.dirac 0) (Measure.dirac 0) μ_ζ)).real
        {p | M * (n : ℝ) ≤
          |dotProduct (randomEffectsVec n p.1) ((V * Vᵀ).mulVec (randomEffectsVec n p.2))|} ≤
        ε_prob := by
  have hB : 0 < covariateNormConst μ_ηe μ_ξe μ_ζe := covariateNormConst_pos _ _ _
  obtain ⟨M', hM', hCM'⟩ := exists_pos_div_sq_le (integral_sq_nonneg μ_ζ) hε
  refine ⟨2 * covariateNormConst μ_ηe μ_ξe μ_ζe * M', by positivity,
    eventually_prod_proj_ge_le_of_det hMod hMom.2.2 hM' hε
      (scale := fun _ ↦ 1) (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ by ring) ?_⟩
  refine Eventually.of_forall fun n r V hV w ↦ ?_
  simpa [mul_one] using (measureReal_det_iid_eq_one_le hMod.2.2.1
    (integrable_sq_of_hasFiniteMoment_two hMom.2.1.1) n r hV w hM').trans hCM'

/-- Sequential stochastic boundedness $|e^\top V_n V_n^\top \boldsymbol{\varepsilon}| = O_p(n)$
for $t = 1$ when $\mu_\eta = \mu_\xi = \delta_0$. -/
theorem lemma3_upp_bound_iid_eq_one {μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {κ : ℝ}
    (hMod : IsRandomEffectsErrorModel (Measure.dirac 0) (Measure.dirac 0) μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsIidErrorMomentAssumption μ_ζ μ_ηe μ_ξe μ_ζe 1 κ)
    {r : ℕ → ℕ} {V : (n : ℕ) → Matrix (Fin (n ^ 2)) (Fin (r n)) ℝ}
    (hV : ∀ n : ℕ, (V n)ᵀ * V n = 1) {ε_prob : ℝ} (hε : 0 < ε_prob) :
    ∃ M > 0, ∀ᶠ n : ℕ in atTop, ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
      (randomEffectsMeasure (n := n) (Measure.dirac 0) (Measure.dirac 0) μ_ζ)).real
        {p | M * (n : ℝ) ≤
          |dotProduct (randomEffectsVec n p.1) ((V n * (V n)ᵀ).mulVec (randomEffectsVec n p.2))|} ≤
      ε_prob := by
  obtain ⟨M, hM, hev⟩ := eventually_lemma3_upp_bound_iid_eq_one hMod hMom hε
  exact ⟨M, hM, hev.mono fun n hn ↦ hn (r n) (V n) (hV n)⟩

end Papers.arxiv_2601_08610
