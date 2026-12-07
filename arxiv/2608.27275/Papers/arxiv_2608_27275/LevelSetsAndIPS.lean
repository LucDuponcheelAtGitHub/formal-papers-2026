module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rubén Aylwin and José Pinto,
"A Multilevel Interacting Particle System Method for the estimation of Failure Probabilities",
arXiv:2608.27275 (v1), https://arxiv.org/abs/2608.27275.
Original paper copyright (c) 2026 Rubén Aylwin and José Pinto, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Filtering.FeynmanKacSemigroup
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Papers.arxiv_2608_27275.MonteCarlo

import Mathlib.Probability.Kernel.Integral

/-!
# Active Level Sets, Feynman–Kac Conditional Flows, and Subset Accept–Reject Transitions

Conditional multilevel expectation decompositions, active level-set hierarchies, Feynman–Kac path
and McKean interaction representations, and reversible subset accept–reject Markov transitions from
Rubén Aylwin and José Pinto, *A Multilevel Interacting Particle System Method for the estimation of
Failure Probabilities* (`arXiv:2608.27275v1`, Section 1.2 and Sections 4.1--4.3 up to
Eq. (25)).

## Main declarations

- **Conditional multilevel decomposition & active level sets**:
  `integral_failureIndicator_eq_sum_mlmcLevelDiff`,
  `measureReal_lt_zero_eq_sum_mlmcLevelDiff_failureIndicator`,
  `failureIndicator_succ_sub_eq_zero_of_abs_gt`,
  `condLevelSet`,
  `integral_cond_eq_inv_measureReal_smul_setIntegral`,
  `integral_cond_eq_inv_measureReal_mul_setIntegral`,
  `isProbabilityMeasure_cond_and_integral_indicator`,
  `integral_failureIndicator_sub_eq_cond_mul_measureReal`,
  `integral_mlmcLevelDiff_failureIndicator_eq_cond_mul_measureReal`,
  `measureReal_eq_prod_cond_of_nested`, `finiteActiveLevelSet`,
  `activeBand_subset_finiteActiveLevelSet`,
  `finiteActiveLevelSet_succ_subset`,
  `activeBand_and_nested_finiteActiveLevelSet`, `mlipsTailBeta`,
  `mlipsActiveSet`, `mlipsActiveSet_eq_closed_band`,
  `mlipsTailBeta_pos`, `finiteActiveLevelSet_mlipsTailBeta_eq`,
  `activeBand_subset_mlipsActiveSet`,
  `mlipsActiveSet_succ_subset`, `abs_le_of_mem_mlipsActiveSet`,
  `exists_measureReal_mlipsActiveSet_le`,
  `exists_subseq_tendsto_zero_of_mem_mlipsActiveSet`,
  `exists_subseq_tendsto_zero_of_mem_mlipsActiveSet_compact`.
- **Markov invariance, Feynman–Kac flows & subset accept–reject transitions**:
  `invariant_iff_measureReal_eq_integral`,
  `markovChainPathMeasure`,
  `isProbabilityMeasure_markovChainPathMeasure`,
  `map_eval_last_markovChainPathMeasure_of_invariant`,
  `isFiniteMeasure_feynmanKacUnnormFlow_of_nonneg`,
  `measureEval_feynmanKacUnnormFlow_eq_path_integral`,
  `feynmanKacFlow_eq_smul_feynmanKacUnnormFlow`,
  `isProbabilityMeasure_feynmanKacFlow_of_pos`,
  `measureEval_feynmanKacFlow_eq_div_unnorm`,
  `measureEval_feynmanKacFlow_eq_path_integral_div`,
  `feynmanKacSelectionKernel`, `feynmanKacInteractionKernel`,
  `feynmanKacInteractionKernel_compMeasure`,
  `feynmanKacFlow_succ_eq_bind_interactionKernel`,
  `subsetAcceptRejectKernel`,
  `subsetAcceptRejectKernel_of_notMem`,
  `subsetAcceptRejectKernel_of_mem`,
  `isMarkovKernel_subsetAcceptRejectKernel`,
  `isReversible_subsetAcceptRejectKernel`,
  `invariant_subsetAcceptRejectKernel`,
  `isReversible_subsetAcceptRejectKernel_restrict`,
  `invariant_subsetAcceptRejectKernel_restrict`,
  `isReversible_subsetAcceptRejectKernel_cond`,
  `invariant_subsetAcceptRejectKernel_cond`,
  `subsetAcceptRejectKernel_pos_of_mem_of_pos`,
  `subsetAcceptRejectKernel_pos_of_nonempty_interior`,
  `feynmanKacUnnormFlow_indicator_eq_restrict`,
  `feynmanKacUnnormFlow_subsetAcceptReject_indicator_eq_restrict`,
  `measureEval_feynmanKacUnnormFlow_indicator_one`,
  `measureEval_feynmanKacUnnormFlow_indicator_eq`,
  `feynmanKacFlow_indicator_eq_cond`,
  `feynmanKacFlow_subsetAcceptReject_indicator_eq_cond`,
  `measureEval_feynmanKacFlow_mlmcLevelDiff_eq_cond`,
  `measureEval_feynmanKacFlow_indicator_eq_cond_real`,
  `sum_measureEval_feynmanKacUnnormFlow_mlmcLevelDiff_eq`,
  `sum_measureEval_feynmanKacUnnormFlow_subsetAcceptReject_mlmcLevelDiff_eq`,
  `symmetricUnitInterval_subsetAcceptReject_invariance_counterexample`.

## Source correspondence

- `article_arx.tex` (`arXiv:2608.27275v1`):
  - Section 1.2 (lines 139--158): `invariant_iff_measureReal_eq_integral`,
    `markovChainPathMeasure`,
    `map_eval_last_markovChainPathMeasure_of_invariant`.
  - Section 4.1 (line 462; Eqs. (18)--(21), Propositions 12 and 13):
    `integral_failureIndicator_eq_sum_mlmcLevelDiff`,
    `measureReal_lt_zero_eq_sum_mlmcLevelDiff_failureIndicator`,
    `failureIndicator_succ_sub_eq_zero_of_abs_gt`,
    `condLevelSet`,
    `integral_failureIndicator_sub_eq_cond_mul_measureReal`,
    `integral_mlmcLevelDiff_failureIndicator_eq_cond_mul_measureReal`,
    `measureReal_eq_prod_cond_of_nested`,
    `finiteActiveLevelSet`,
    `activeBand_and_nested_finiteActiveLevelSet`,
    `integral_cond_eq_inv_measureReal_mul_setIntegral`,
    `mlipsTailBeta`, `mlipsActiveSet`,
    `exists_measureReal_mlipsActiveSet_le`,
    `exists_subseq_tendsto_zero_of_mem_mlipsActiveSet`,
    `exists_subseq_tendsto_zero_of_mem_mlipsActiveSet_compact`.
  - Section 4.2 and Section 4.3 (Definition 14, Eq. (22), Remark 15, Eq. (25),
    lines 559--702):
    `measureEval_feynmanKacUnnormFlow_eq_path_integral`,
    `feynmanKacFlow_eq_smul_feynmanKacUnnormFlow`,
    `measureEval_feynmanKacFlow_eq_div_unnorm`,
    `feynmanKacSelectionKernel`, `feynmanKacInteractionKernel`,
    `subsetAcceptRejectKernel`,
    `invariant_subsetAcceptRejectKernel_cond`,
    `subsetAcceptRejectKernel_pos_of_mem_of_pos`,
    `feynmanKacUnnormFlow_indicator_eq_restrict`,
    `feynmanKacFlow_indicator_eq_cond`,
    `sum_measureEval_feynmanKacUnnormFlow_mlmcLevelDiff_eq`.

## Formalization Notes

- **Conditional-measure index in the motivating prose of Section 4.3 (`arXiv:2608.27275v1`,
  lines 684, 693)**: For $1$-indexed $\mu$-reversible proposals
  $\{\widetilde{M}_\ell\}_{\ell \in \mathbb{N}}$, Section 4.3 states that $\mu_\ell$ is
  $\widetilde{M}_\ell$-invariant (line 684) and that $M_\ell$ in Eq. (25) preserves
  $\mu$ and $\mu_\ell$ (line 693). Because Eq. (25) restricts proposals to
  $\mathcal{A}_{\ell - 1}$, the conditional measure preserved by $M_\ell$ is
  $\mu_{\ell - 1} = \mu(\cdot \mid \mathcal{A}_{\ell - 1})$ rather than $\mu_\ell$ (matching
  Proposition 1 of Cérou et al., 2012, and lines 698--699), while unconstrained $\mu$-reversible
  proposals $\widetilde{M}_\ell$ need not preserve $\mu_{\ell - 1}$ or $\mu_\ell$
  (`symmetricUnitInterval_subsetAcceptReject_invariance_counterexample`; repaired
  in `invariant_subsetAcceptRejectKernel_cond`).
-/

public section

open Finset Filter MeasureTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace Papers.arxiv_2608_27275

open ProbabilityTheory

/-! ### Conditional expectation of multilevel failure-indicator contributions -/

section PureLevelDiff
variable {P : Type*}

/-- Under `HasQoIApproxRate G GApprox CG α q`, any $y \in \mathcal{P}$ satisfying
$C_G \alpha^{q \ell} (\alpha^q + 1) < |G_\ell(y)|$ has $\mathbb{H}_{G_{\ell + 1}}(y) -
\mathbb{H}_{G_\ell}(y) = 0$. -/
theorem failureIndicator_succ_sub_eq_zero_of_abs_gt {G : P → ℝ} {GApprox : ℕ → P → ℝ}
    {CG α q : ℝ} (happrox : HasQoIApproxRate G GApprox CG α q) {ℓ : ℕ} {y : P}
    (hy : CG * α ^ (q * (ℓ : ℝ)) * (α ^ q + 1) < |GApprox ℓ y|) :
    failureIndicator (GApprox (ℓ + 1)) y - failureIndicator (GApprox ℓ) y = 0 := by
  obtain ⟨_, hα0, _, _, hbound⟩ := hasQoIApproxRate_iff.mp happrox
  have hexp : α ^ (q * ((ℓ + 1 : ℕ) : ℝ)) = α ^ (q * (ℓ : ℝ)) * α ^ q := by
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.rpow_add hα0]
  have hdiff : |GApprox ℓ y - GApprox (ℓ + 1) y| ≤ CG * α ^ (q * (ℓ : ℝ)) * (α ^ q + 1) := by
    calc |GApprox ℓ y - GApprox (ℓ + 1) y|
        ≤ |GApprox ℓ y - G y| + |G y - GApprox (ℓ + 1) y| := abs_sub_le _ _ _
      _ = |G y - GApprox ℓ y| + |G y - GApprox (ℓ + 1) y| := by rw [abs_sub_comm]
      _ ≤ CG * α ^ (q * (ℓ : ℝ)) + CG * α ^ (q * ((ℓ + 1 : ℕ) : ℝ)) :=
          add_le_add (hbound ℓ y) (hbound (ℓ + 1) y)
      _ = CG * α ^ (q * (ℓ : ℝ)) * (α ^ q + 1) := by rw [hexp]; ring
  by_contra hne
  exact not_le_of_gt hy (abs_le_of_failureIndicator_ne hdiff fun heq ↦ hne (by linarith))

/-- Shifted conditioning level-set sequence mapping $0 \mapsto \mathrm{Set.univ}$ ($A_{-1} = P$) and
$\ell + 1 \mapsto A_\ell$. -/
def condLevelSet (A : ℕ → Set P) : ℕ → Set P
  | 0 => Set.univ
  | ℓ + 1 => A ℓ

lemma condLevelSet_def (A : ℕ → Set P) (ℓ : ℕ) :
    condLevelSet A ℓ = if ℓ = 0 then Set.univ else A (ℓ - 1) := by cases ℓ <;> rfl
@[simp, grind =] lemma condLevelSet_zero (A : ℕ → Set P) : condLevelSet A 0 = Set.univ := by rfl
@[simp, grind =] lemma condLevelSet_succ (A : ℕ → Set P) (ℓ : ℕ) :
    condLevelSet A (ℓ + 1) = A ℓ := by rfl
lemma condLevelSet_of_pos (A : ℕ → Set P) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    condLevelSet A ℓ = A (ℓ - 1) := by cases ℓ with | zero => omega | succ _ => rfl

end PureLevelDiff

section MeasurableConditional
variable {P : Type*} [MeasurableSpace P]

/-- Telescoping expectation identity for approximate failure indicators on a finite measure space.
-/
theorem integral_failureIndicator_eq_sum_mlmcLevelDiff (μ : Measure P) [IsFiniteMeasure μ]
    {GApprox : ℕ → P → ℝ} (hGApprox : ∀ ℓ : ℕ, Measurable (GApprox ℓ)) (L : ℕ) :
    ∫ y, failureIndicator (GApprox L) y ∂μ =
      ∑ ℓ ∈ range (L + 1), ∫ y, mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) ℓ y ∂μ :=
  integral_sum_mlmcLevelDiff_eq (L := L + 1) (Nat.succ_pos L)
    fun ℓ _ ↦ integrable_failureIndicator (hGApprox ℓ)

/-- Telescoping representation of $\mu(\{y \in \mathcal{P} \mid G_L(y) < 0\})$ over multilevel
failure-indicator differences across $0 \le \ell \le L$. -/
theorem measureReal_lt_zero_eq_sum_mlmcLevelDiff_failureIndicator (μ : Measure P)
    [IsFiniteMeasure μ] {GApprox : ℕ → P → ℝ} (hGApprox : ∀ ℓ : ℕ, Measurable (GApprox ℓ))
    (L : ℕ) :
    μ.real {y : P | GApprox L y < 0} =
      ∑ ℓ ∈ range (L + 1), ∫ y, mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) ℓ y ∂μ := by
  rw [measureReal_lt_zero_eq_integral_failureIndicator μ (hGApprox L),
    integral_failureIndicator_eq_sum_mlmcLevelDiff μ hGApprox L]

/-- Measurability of `condLevelSet A ℓ` whenever $A_p$ is measurable for every $p < \ell$. -/
lemma measurableSet_condLevelSet {A : ℕ → Set P} {ℓ : ℕ}
    (hA : ∀ p < ℓ, MeasurableSet (A p)) : MeasurableSet (condLevelSet A ℓ) := by
  cases ℓ with | zero => exact MeasurableSet.univ | succ k => exact hA k (Nat.lt_succ_self k)

/-- Vector-valued Bochner conditional expectation identity:
$\int f\,\mathrm{d}\mu[|s] = (\mu.\mathrm{real}\,s)^{-1} \bullet \int_s f\,\mathrm{d}\mu$. -/
theorem integral_cond_eq_inv_measureReal_smul_setIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure P) (s : Set P) (f : P → E) :
    ∫ y, f y ∂μ[|s] = (μ.real s)⁻¹ • ∫ y in s, f y ∂μ := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, measureReal_def]

/-- Real-valued conditional expectation identity:
$\int f\,\mathrm{d}\mu[|s] = (\mu.\mathrm{real}\,s)^{-1} \int_s f\,\mathrm{d}\mu$. -/
theorem integral_cond_eq_inv_measureReal_mul_setIntegral (μ : Measure P) (s : Set P) (f : P → ℝ) :
    ∫ y, f y ∂μ[|s] = (μ.real s)⁻¹ * ∫ y in s, f y ∂μ := by
  simpa only [smul_eq_mul] using integral_cond_eq_inv_measureReal_smul_setIntegral μ s f

/-- On a probability space $(\mathcal{P}, \mu)$, conditioning on a measurable set $s$ with
$\mu(s) > 0$ yields a probability measure $\mu[|s]$ satisfying
$\int f\,\mathrm{d}\mu[|s] = (\mu.\mathrm{real}\,s)^{-1} \int \mathbf{1}_s f\,\mathrm{d}\mu$. -/
theorem isProbabilityMeasure_cond_and_integral_indicator {μ : Measure P} [IsProbabilityMeasure μ]
    {s : Set P} (hs : MeasurableSet s) (hpos : 0 < μ s) :
    IsProbabilityMeasure (μ[|s]) ∧
      ∀ f : P → ℝ, ∫ y, f y ∂μ[|s] = (μ.real s)⁻¹ * ∫ y, s.indicator f y ∂μ :=
  ⟨cond_isProbabilityMeasure hpos.ne', fun f ↦ by
    rw [integral_cond_eq_inv_measureReal_mul_setIntegral, integral_indicator hs]⟩

private lemma integral_cond_mul_measureReal_eq_setIntegral {μ : Measure P} [IsFiniteMeasure μ]
    (s : Set P) (f : P → ℝ) : (∫ y, f y ∂μ[|s]) * μ.real s = ∫ y in s, f y ∂μ := by
  rcases eq_or_ne (μ s) 0 with h0 | hne
  · simp [Measure.real, h0, Measure.restrict_eq_zero.mpr h0]
  · have hreal_ne : μ.real s ≠ 0 := (ENNReal.toReal_pos hne (measure_ne_top μ s)).ne'
    rw [integral_cond_eq_inv_measureReal_mul_setIntegral, mul_comm, ← mul_assoc,
      mul_inv_cancel₀ hreal_ne, one_mul]

/-- Conditional expectation factorization for consecutive failure indicators on a probability space
under `HasQoIApproxRate G GApprox CG α q` when $A_\ell$ contains the active transition band. -/
theorem integral_failureIndicator_sub_eq_cond_mul_measureReal {μ : Measure P}
    [IsProbabilityMeasure μ] {G : P → ℝ} {GApprox : ℕ → P → ℝ}
    (hGApprox : ∀ k : ℕ, Measurable (GApprox k)) {CG α q : ℝ}
    (happrox : HasQoIApproxRate G GApprox CG α q) {A : ℕ → Set P} {ℓ : ℕ}
    (hA_meas : MeasurableSet (A ℓ))
    (hA_sub : {y : P | |GApprox ℓ y| ≤ CG * α ^ (q * (ℓ : ℝ)) * (α ^ q + 1)} ⊆ A ℓ) :
    ∫ y, (failureIndicator (GApprox (ℓ + 1)) y - failureIndicator (GApprox ℓ) y) ∂μ =
      (∫ y, (failureIndicator (GApprox (ℓ + 1)) y - failureIndicator (GApprox ℓ) y) ∂μ[|A ℓ]) *
        μ.real (A ℓ) := by
  let g : P → ℝ := fun y ↦ failureIndicator (GApprox (ℓ + 1)) y - failureIndicator (GApprox ℓ) y
  have hg_int : Integrable g μ :=
    (integrable_failureIndicator (hGApprox (ℓ + 1))).sub (integrable_failureIndicator (hGApprox ℓ))
  rw [integral_cond_mul_measureReal_eq_setIntegral (A ℓ) g, ← integral_add_compl hA_meas hg_int]
  have hcompl : ∫ y in (A ℓ)ᶜ, g y ∂μ = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
      failureIndicator_succ_sub_eq_zero_of_abs_gt happrox (not_le.mp fun hle ↦ hy (hA_sub hle))
  rw [hcompl, add_zero]

/-- Unified conditional expectation factorization for `mlmcLevelDiff` across all
$\ell \in \mathbb{N}$ (including $\ell = 0$ via `condLevelSet A 0 = Set.univ`). -/
theorem integral_mlmcLevelDiff_failureIndicator_eq_cond_mul_measureReal {μ : Measure P}
    [IsProbabilityMeasure μ] {G : P → ℝ} {GApprox : ℕ → P → ℝ}
    (hGApprox : ∀ k : ℕ, Measurable (GApprox k)) {CG α q : ℝ}
    (happrox : HasQoIApproxRate G GApprox CG α q) {A : ℕ → Set P} (ℓ : ℕ)
    (hA_meas : ∀ p < ℓ, MeasurableSet (A p))
    (hA_sub : ∀ p < ℓ, {y : P | |GApprox p y| ≤ CG * α ^ (q * (p : ℝ)) * (α ^ q + 1)} ⊆ A p) :
    ∫ y, mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) ℓ y ∂μ =
      (∫ y, mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) ℓ y ∂μ[|condLevelSet A ℓ]) *
        μ.real (condLevelSet A ℓ) := by
  cases ℓ with
  | zero => simp
  | succ k =>
    simp only [mlmcLevelDiff_succ, condLevelSet_succ]
    exact integral_failureIndicator_sub_eq_cond_mul_measureReal hGApprox happrox
      (hA_meas k (Nat.lt_succ_self k)) (hA_sub k (Nat.lt_succ_self k))

/-- Nested subset-simulation product identity on a probability space $(\mathcal{P}, \mu)$: if
$A_0, \dots, A_\ell$ are measurable and $A_{p + 1} \subseteq A_p$ for every $p < \ell$, then
$\mu.\mathrm{real}(A_\ell) =
\prod_{p = 0}^\ell (\mu[|\mathrm{condLevelSet}\,A\,p]).\mathrm{real}(A_p)$. -/
theorem measureReal_eq_prod_cond_of_nested {μ : Measure P} [IsProbabilityMeasure μ]
    {A : ℕ → Set P} {ℓ : ℕ} (hA_meas : ∀ p ≤ ℓ, MeasurableSet (A p))
    (hA_nest : ∀ p < ℓ, A (p + 1) ⊆ A p) :
    μ.real (A ℓ) = ∏ p ∈ range (ℓ + 1), (μ[|condLevelSet A p]).real (A p) := by
  induction ℓ with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ← ih (fun p hp ↦ hA_meas p (Nat.le_succ_of_le hp))
      (fun p hp ↦ hA_nest p (Nat.lt_succ_of_lt hp)), condLevelSet_succ]
    have hmul : μ[A (k + 1) | A k] * μ (A k) = μ (A (k + 1)) := by
      rw [cond_mul_eq_inter (hA_meas k (Nat.le_succ k)) (A (k + 1)) μ,
        inter_eq_self_of_subset_right (hA_nest k (Nat.lt_succ_self k))]
    have h_toReal := congrArg ENNReal.toReal hmul
    rw [ENNReal.toReal_mul, mul_comm] at h_toReal; exact h_toReal.symm

end MeasurableConditional

/-! ### Finite-horizon and $L$-independent active level sets -/

section PureActiveLevelSets
variable {P : Type*}

/-- Finite-horizon active level set $\mathcal{A}_\ell = \{y \in \mathcal{P} \mid |G_\ell(y)| \le
C_G(\alpha^q + 1) \sum_{j = \ell}^{L - 1} \alpha^{q j} + \beta_\ell\}$. -/
noncomputable def finiteActiveLevelSet (GApprox : ℕ → P → ℝ) (CG α q : ℝ) (L : ℕ)
    (β : ℕ → ℝ) (ℓ : ℕ) : Set P :=
  {y : P | |GApprox ℓ y| ≤ CG * (α ^ q + 1) * (∑ j ∈ Ico ℓ L, α ^ (q * (j : ℝ))) + β ℓ}

lemma finiteActiveLevelSet_def (GApprox : ℕ → P → ℝ) (CG α q : ℝ) (L : ℕ) (β : ℕ → ℝ) (ℓ : ℕ) :
    finiteActiveLevelSet GApprox CG α q L β ℓ =
      {y : P | |GApprox ℓ y| ≤ CG * (α ^ q + 1) * (∑ j ∈ Ico ℓ L, α ^ (q * (j : ℝ))) + β ℓ} := by
  rfl
@[simp, grind =] lemma mem_finiteActiveLevelSet {GApprox : ℕ → P → ℝ} {CG α q : ℝ} {L : ℕ}
    {β : ℕ → ℝ} {ℓ : ℕ} {y : P} :
    y ∈ finiteActiveLevelSet GApprox CG α q L β ℓ ↔
      |GApprox ℓ y| ≤ CG * (α ^ q + 1) * (∑ j ∈ Ico ℓ L, α ^ (q * (j : ℝ))) + β ℓ := Iff.rfl

/-- Under `HasQoIApproxRate G GApprox CG α q`, for $\ell < L$ and $\beta_\ell \ge 0$, the active
transition band is contained in `finiteActiveLevelSet GApprox CG α q L β ℓ`. -/
theorem activeBand_subset_finiteActiveLevelSet {G : P → ℝ} {GApprox : ℕ → P → ℝ} {CG α q : ℝ}
    (happrox : HasQoIApproxRate G GApprox CG α q) {L : ℕ} {β : ℕ → ℝ} {ℓ : ℕ}
    (hℓ : ℓ < L) (hβ : 0 ≤ β ℓ) :
    {y : P | |GApprox ℓ y| ≤ CG * α ^ (q * (ℓ : ℝ)) * (α ^ q + 1)} ⊆
      finiteActiveLevelSet GApprox CG α q L β ℓ := by
  obtain ⟨hCG, hα0, _, _, _⟩ := hasQoIApproxRate_iff.mp happrox
  intro y hy; rw [mem_finiteActiveLevelSet, sum_eq_sum_Ico_succ_bot hℓ]
  have hsum : 0 ≤ ∑ j ∈ Ico (ℓ + 1) L, α ^ (q * (j : ℝ)) :=
    sum_nonneg fun _ _ ↦ Real.rpow_nonneg hα0.le _
  have hfac : 0 ≤ CG * (α ^ q + 1) := mul_nonneg hCG.le (by linarith [Real.rpow_nonneg hα0.le q])
  exact hy.trans (by nlinarith)

/-- Under `HasQoIApproxRate G GApprox CG α q`, if $\ell + 1 < L$ and
$\beta_{\ell + 1} \le \beta_\ell$, then `finiteActiveLevelSet` satisfies
$\mathcal{A}_{\ell + 1} \subseteq \mathcal{A}_\ell$. -/
theorem finiteActiveLevelSet_succ_subset {G : P → ℝ} {GApprox : ℕ → P → ℝ} {CG α q : ℝ}
    (happrox : HasQoIApproxRate G GApprox CG α q) {L : ℕ} {β : ℕ → ℝ} {ℓ : ℕ}
    (hℓ : ℓ + 1 < L) (hβ : β (ℓ + 1) ≤ β ℓ) :
    finiteActiveLevelSet GApprox CG α q L β (ℓ + 1) ⊆
      finiteActiveLevelSet GApprox CG α q L β ℓ := by
  obtain ⟨_, hα0, _, _, hbound⟩ := hasQoIApproxRate_iff.mp happrox
  intro y hy; rw [mem_finiteActiveLevelSet] at hy ⊢
  have hexp : α ^ (q * ((ℓ + 1 : ℕ) : ℝ)) = α ^ (q * (ℓ : ℝ)) * α ^ q := by
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.rpow_add hα0]
  have h1 := abs_sub_le (GApprox ℓ y) (G y) (GApprox (ℓ + 1) y)
  have h2 := abs_add_le (GApprox ℓ y - GApprox (ℓ + 1) y) (GApprox (ℓ + 1) y)
  rw [sub_add_cancel] at h2
  have h3 : |GApprox ℓ y - G y| = |G y - GApprox ℓ y| := abs_sub_comm _ _
  have h4 := hbound ℓ y; have h5 := hbound (ℓ + 1) y; rw [hexp] at h5
  rw [sum_eq_sum_Ico_succ_bot (Nat.lt_of_succ_lt hℓ)]; linarith

/-- Combined active-band containment and decreasing-level nesting of `finiteActiveLevelSet` for any
positive non-increasing finite sequence $\{\beta_\ell\}_{\ell = 0}^{L - 1}$. -/
theorem activeBand_and_nested_finiteActiveLevelSet {G : P → ℝ} {GApprox : ℕ → P → ℝ} {CG α q : ℝ}
    (happrox : HasQoIApproxRate G GApprox CG α q) {L : ℕ} {β : ℕ → ℝ}
    (hβ_pos : ∀ ℓ < L, 0 < β ℓ) (hβ_mono : ∀ ℓ, ℓ + 1 < L → β (ℓ + 1) ≤ β ℓ) :
    (∀ ℓ < L, {y : P | |GApprox ℓ y| ≤ CG * α ^ (q * (ℓ : ℝ)) * (α ^ q + 1)} ⊆
      finiteActiveLevelSet GApprox CG α q L β ℓ) ∧
    (∀ ℓ, ℓ + 1 < L →
      finiteActiveLevelSet GApprox CG α q L β (ℓ + 1) ⊆
        finiteActiveLevelSet GApprox CG α q L β ℓ) :=
  ⟨fun ℓ hℓ ↦ activeBand_subset_finiteActiveLevelSet happrox hℓ (hβ_pos ℓ hℓ).le,
    fun ℓ hℓ ↦ finiteActiveLevelSet_succ_subset happrox hℓ (hβ_mono ℓ hℓ)⟩

/-- Tail geometric remainder $\beta_L = C_G(\alpha^q + 1) \sum_{j = 0}^\infty \alpha^{q(L + j)}$. -/
noncomputable def mlipsTailBeta (CG α q : ℝ) (L : ℕ) : ℝ :=
  CG * (α ^ q + 1) * ∑' j : ℕ, α ^ (q * ((L + j : ℕ) : ℝ))

lemma mlipsTailBeta_def (CG α q : ℝ) (L : ℕ) :
    mlipsTailBeta CG α q L = CG * (α ^ q + 1) * ∑' j : ℕ, α ^ (q * ((L + j : ℕ) : ℝ)) := by
  rfl

/-- $L$-independent active level set $\mathcal{A}_\ell = \{y \in \mathcal{P} \mid |G_\ell(y)| \le
C_G(\alpha^q + 1) \sum_{j = 0}^\infty \alpha^{q(\ell + j)}\}$. -/
noncomputable def mlipsActiveSet (GApprox : ℕ → P → ℝ) (CG α q : ℝ) (ℓ : ℕ) : Set P :=
  {y : P | |GApprox ℓ y| ≤ CG * (α ^ q + 1) * ∑' j : ℕ, α ^ (q * ((ℓ + j : ℕ) : ℝ))}

lemma mlipsActiveSet_def (GApprox : ℕ → P → ℝ) (CG α q : ℝ) (ℓ : ℕ) :
    mlipsActiveSet GApprox CG α q ℓ =
      {y : P | |GApprox ℓ y| ≤ CG * (α ^ q + 1) * ∑' j : ℕ, α ^ (q * ((ℓ + j : ℕ) : ℝ))} := by
  rfl
@[simp, grind =] lemma mem_mlipsActiveSet {GApprox : ℕ → P → ℝ} {CG α q : ℝ} {ℓ : ℕ} {y : P} :
    y ∈ mlipsActiveSet GApprox CG α q ℓ ↔
      |GApprox ℓ y| ≤ CG * (α ^ q + 1) * ∑' j : ℕ, α ^ (q * ((ℓ + j : ℕ) : ℝ)) := Iff.rfl

private lemma rpow_add_nat_eq {α : ℝ} (hα0 : 0 < α) (q : ℝ) (k j : ℕ) :
    α ^ (q * ((k + j : ℕ) : ℝ)) = α ^ (q * (k : ℝ)) * (α ^ q) ^ j := by
  rw [Nat.cast_add, mul_add, Real.rpow_add hα0, Real.rpow_mul hα0.le q (j : ℝ), Real.rpow_natCast]

private lemma summable_rpow_add_nat {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq : 0 < q) (k : ℕ) :
    Summable (fun j : ℕ ↦ α ^ (q * ((k + j : ℕ) : ℝ))) := by
  simp_rw [rpow_add_nat_eq hα0 q k]
  exact (summable_geometric_of_lt_one (Real.rpow_nonneg hα0.le q)
    (Real.rpow_lt_one hα0.le hα1 hq)).mul_left _

private lemma tsum_rpow_add_nat_eq {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq : 0 < q) (k : ℕ) :
    (∑' j : ℕ, α ^ (q * ((k + j : ℕ) : ℝ))) = α ^ (q * (k : ℝ)) / (1 - α ^ q) := by
  simp_rw [rpow_add_nat_eq hα0 q k]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.rpow_nonneg hα0.le q)
    (Real.rpow_lt_one hα0.le hα1 hq), div_eq_mul_inv]

/-- Closed-form geometric-series formula for `mlipsTailBeta` when $\alpha \in (0, 1)$ and $q > 0$.
-/
theorem mlipsTailBeta_eq_div (CG : ℝ) {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq : 0 < q) (L : ℕ) :
    mlipsTailBeta CG α q L = CG * (α ^ q + 1) / (1 - α ^ q) * α ^ (q * (L : ℝ)) := by
  rw [mlipsTailBeta_def, tsum_rpow_add_nat_eq hα0 hα1 hq L]; ring

/-- Strict positivity of `mlipsTailBeta` when $C_G > 0$, $\alpha \in (0, 1)$, and $q > 0$. -/
theorem mlipsTailBeta_pos {CG α q : ℝ} (hCG : 0 < CG) (hα0 : 0 < α) (hα1 : α < 1) (hq : 0 < q)
    (L : ℕ) : 0 < mlipsTailBeta CG α q L := by
  rw [mlipsTailBeta_eq_div CG hα0 hα1 hq L]
  have h1 : 0 < 1 - α ^ q := sub_pos.mpr (Real.rpow_lt_one hα0.le hα1 hq)
  have h2 : 0 < α ^ q + 1 := by linarith [Real.rpow_pos_of_pos hα0 q]
  have h3 : 0 < α ^ (q * (L : ℝ)) := Real.rpow_pos_of_pos hα0 _
  positivity

/-- Closed-form geometric band characterization of `mlipsActiveSet` for $\alpha \in (0, 1)$ and
$q > 0$. -/
theorem mlipsActiveSet_eq_closed_band (GApprox : ℕ → P → ℝ) (CG : ℝ) {α q : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq : 0 < q) (ℓ : ℕ) :
    mlipsActiveSet GApprox CG α q ℓ =
      {y : P | |GApprox ℓ y| ≤ CG * (α ^ q + 1) / (1 - α ^ q) * α ^ (q * (ℓ : ℝ))} := by
  ext y; rw [mem_mlipsActiveSet, tsum_rpow_add_nat_eq hα0 hα1 hq ℓ, Set.mem_ofPred_eq]
  rw [show CG * (α ^ q + 1) * (α ^ (q * (ℓ : ℝ)) / (1 - α ^ q)) =
    CG * (α ^ q + 1) / (1 - α ^ q) * α ^ (q * (ℓ : ℝ)) by ring]

/-- $L$-independence identity: choosing $\beta \equiv \mathrm{mlipsTailBeta}$ in
`finiteActiveLevelSet` recovers `mlipsActiveSet` for every $\ell < L$. -/
theorem finiteActiveLevelSet_mlipsTailBeta_eq (GApprox : ℕ → P → ℝ) (CG : ℝ) {α q : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq : 0 < q) {ℓ L : ℕ} (hℓ : ℓ < L) :
    finiteActiveLevelSet GApprox CG α q L (fun _ ↦ mlipsTailBeta CG α q L) ℓ =
      mlipsActiveSet GApprox CG α q ℓ := by
  ext y
  have hsum_split : (∑' j : ℕ, α ^ (q * ((ℓ + j : ℕ) : ℝ))) =
      (∑ j ∈ Ico ℓ L, α ^ (q * (j : ℝ))) + ∑' j : ℕ, α ^ (q * ((L + j : ℕ) : ℝ)) := by
    rw [← (summable_rpow_add_nat hα0 hα1 hq ℓ).sum_add_tsum_nat_add (L - ℓ)]; congr 1
    · rw [sum_Ico_eq_sum_range]
    · exact tsum_congr fun j ↦ by rw [show ℓ + (j + (L - ℓ)) = L + j by omega]
  simp only [mem_finiteActiveLevelSet, mem_mlipsActiveSet, mlipsTailBeta_def, hsum_split, mul_add]

/-- Under `HasQoIApproxRate G GApprox CG α q`, the active transition band at every level
$\ell \in \mathbb{N}$ is contained in `mlipsActiveSet GApprox CG α q ℓ`. -/
theorem activeBand_subset_mlipsActiveSet {G : P → ℝ} {GApprox : ℕ → P → ℝ} {CG α q : ℝ}
    (happrox : HasQoIApproxRate G GApprox CG α q) (ℓ : ℕ) :
    {y : P | |GApprox ℓ y| ≤ CG * α ^ (q * (ℓ : ℝ)) * (α ^ q + 1)} ⊆
      mlipsActiveSet GApprox CG α q ℓ := by
  obtain ⟨hCG, hα0, hα1, hq, _⟩ := hasQoIApproxRate_iff.mp happrox
  rw [← finiteActiveLevelSet_mlipsTailBeta_eq GApprox CG hα0 hα1 hq (Nat.lt_succ_self ℓ)]
  exact activeBand_subset_finiteActiveLevelSet happrox (Nat.lt_succ_self ℓ)
    (mlipsTailBeta_pos hCG hα0 hα1 hq (ℓ + 1)).le

/-- Under `HasQoIApproxRate G GApprox CG α q`, `mlipsActiveSet` forms a decreasing sequence of sets
$\mathcal{A}_{\ell + 1} \subseteq \mathcal{A}_\ell$ across all $\ell \in \mathbb{N}$. -/
theorem mlipsActiveSet_succ_subset {G : P → ℝ} {GApprox : ℕ → P → ℝ} {CG α q : ℝ}
    (happrox : HasQoIApproxRate G GApprox CG α q) (ℓ : ℕ) :
    mlipsActiveSet GApprox CG α q (ℓ + 1) ⊆ mlipsActiveSet GApprox CG α q ℓ := by
  obtain ⟨_, hα0, hα1, hq, _⟩ := hasQoIApproxRate_iff.mp happrox
  have h1 : ℓ + 1 < ℓ + 2 := Nat.lt_succ_self (ℓ + 1)
  have h0 : ℓ < ℓ + 2 := Nat.lt_succ_of_lt (Nat.lt_succ_self ℓ)
  rw [← finiteActiveLevelSet_mlipsTailBeta_eq GApprox CG hα0 hα1 hq h1,
    ← finiteActiveLevelSet_mlipsTailBeta_eq GApprox CG hα0 hα1 hq h0]
  exact finiteActiveLevelSet_succ_subset happrox h1 le_rfl

/-- Pointwise exact-QoI bound on `mlipsActiveSet` under `HasQoIApproxRate G GApprox CG α q`. -/
theorem abs_le_of_mem_mlipsActiveSet {G : P → ℝ} {GApprox : ℕ → P → ℝ} {CG α q : ℝ}
    (happrox : HasQoIApproxRate G GApprox CG α q) {ℓ : ℕ} {y : P}
    (hy : y ∈ mlipsActiveSet GApprox CG α q ℓ) :
    |G y| ≤ (CG + CG * (α ^ q + 1) / (1 - α ^ q)) * α ^ (q * (ℓ : ℝ)) := by
  obtain ⟨_, hα0, hα1, hq, hbound⟩ := hasQoIApproxRate_iff.mp happrox
  rw [mlipsActiveSet_eq_closed_band GApprox CG hα0 hα1 hq ℓ] at hy
  have htri : |G y| ≤ |G y - GApprox ℓ y| + |GApprox ℓ y| := by
    simpa only [sub_add_cancel] using abs_add_le (G y - GApprox ℓ y) (GApprox ℓ y)
  have h1 := hbound ℓ y
  have h2 : |GApprox ℓ y| ≤ CG * (α ^ q + 1) / (1 - α ^ q) * α ^ (q * (ℓ : ℝ)) := hy
  linarith

end PureActiveLevelSets

section MeasurableActiveLevelSets
variable {P : Type*} [MeasurableSpace P]

/-- Measurability of `finiteActiveLevelSet` when $G_\ell$ is measurable. -/
lemma measurableSet_finiteActiveLevelSet {GApprox : ℕ → P → ℝ} {CG α q : ℝ} {L : ℕ}
    {β : ℕ → ℝ} {ℓ : ℕ} (hGApprox : Measurable (GApprox ℓ)) :
    MeasurableSet (finiteActiveLevelSet GApprox CG α q L β ℓ) :=
  measurableSet_le (continuous_abs.measurable.comp hGApprox) measurable_const

/-- Measurability of `mlipsActiveSet` when $G_\ell$ is measurable. -/
lemma measurableSet_mlipsActiveSet {GApprox : ℕ → P → ℝ} {CG α q : ℝ} {ℓ : ℕ}
    (hGApprox : Measurable (GApprox ℓ)) : MeasurableSet (mlipsActiveSet GApprox CG α q ℓ) :=
  measurableSet_le (continuous_abs.measurable.comp hGApprox) measurable_const

/-- Geometric probability decay $\mu.\mathrm{real}(\mathcal{A}_\ell) \le C \alpha^{q \ell}$ on a
probability space under `HasQoIApproxRate` and `HasThresholdRegularity`. -/
theorem exists_measureReal_mlipsActiveSet_le {μ : Measure P} [IsProbabilityMeasure μ]
    {G : P → ℝ} {GApprox : ℕ → P → ℝ} {CG α q ε₀ : ℝ}
    (happrox : HasQoIApproxRate G GApprox CG α q) (hreg : HasThresholdRegularity μ G ε₀ CG) :
    ∃ C > 0, ∀ ℓ : ℕ, μ.real (mlipsActiveSet GApprox CG α q ℓ) ≤ C * α ^ (q * (ℓ : ℝ)) := by
  obtain ⟨hCG, hα0, hα1, hq, _⟩ := hasQoIApproxRate_iff.mp happrox
  obtain ⟨hε₀, _, Creg, hCreg_pos, hCreg⟩ := hasThresholdRegularity_iff.mp hreg
  let K : ℝ := CG + CG * (α ^ q + 1) / (1 - α ^ q)
  have hK_pos : 0 < K := by
    dsimp only [K]
    have h1 : 0 < 1 - α ^ q := sub_pos.mpr (Real.rpow_lt_one hα0.le hα1 hq)
    have h2 : 0 < α ^ q + 1 := by linarith [Real.rpow_pos_of_pos hα0 q]
    positivity
  have hpow_zero : Tendsto (fun ℓ : ℕ ↦ 2 * K * (α ^ q) ^ ℓ) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hα0.le q)
        (Real.rpow_lt_one hα0.le hα1 hq)).const_mul (2 * K)
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.mp (hpow_zero.eventually (gt_mem_nhds hε₀))
  let C : ℝ := max (2 * Creg * K) (α ^ (-q * (ℓ₀ : ℝ)))
  refine ⟨C, lt_max_of_lt_left (by positivity), fun ℓ ↦ ?_⟩
  by_cases hge : ℓ₀ ≤ ℓ
  · let ε : ℝ := 2 * K * α ^ (q * (ℓ : ℝ))
    have hr_pos : 0 < α ^ (q * (ℓ : ℝ)) := Real.rpow_pos_of_pos hα0 _
    have hε_pos : 0 < ε := by dsimp only [ε]; positivity
    have hε_lt : ε < ε₀ := by
      dsimp only [ε]; rw [Real.rpow_mul hα0.le, Real.rpow_natCast]; exact hℓ₀ ℓ hge
    have hsub : mlipsActiveSet GApprox CG α q ℓ ⊆ {y : P | G y ∈ Ioo (-ε) ε} := fun y hy ↦
      abs_lt.mp (lt_of_le_of_lt (abs_le_of_mem_mlipsActiveSet happrox hy)
        (by dsimp only [ε, K] at *; nlinarith))
    calc μ.real (mlipsActiveSet GApprox CG α q ℓ)
        ≤ μ.real {y : P | G y ∈ Ioo (-ε) ε} :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
      _ ≤ Creg * ε := hCreg ε hε_pos hε_lt
      _ = (2 * Creg * K) * α ^ (q * (ℓ : ℝ)) := by dsimp only [ε]; ring
      _ ≤ C * α ^ (q * (ℓ : ℝ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hr_pos.le
  · have hle : (ℓ : ℝ) ≤ (ℓ₀ : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt (not_le.mp hge))
    have hr_ge : α ^ (q * (ℓ₀ : ℝ)) ≤ α ^ (q * (ℓ : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hα0 hα1.le (mul_le_mul_of_nonneg_left hle hq.le)
    have hone : 1 ≤ α ^ (-q * (ℓ₀ : ℝ)) * α ^ (q * (ℓ : ℝ)) := by
      calc (1 : ℝ) = α ^ (-q * (ℓ₀ : ℝ)) * α ^ (q * (ℓ₀ : ℝ)) := by
            rw [← Real.rpow_add hα0]; ring_nf; exact (Real.rpow_zero α).symm
        _ ≤ α ^ (-q * (ℓ₀ : ℝ)) * α ^ (q * (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_left hr_ge (Real.rpow_nonneg hα0.le _)
    calc μ.real (mlipsActiveSet GApprox CG α q ℓ)
        ≤ μ.real Set.univ := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ _))
      _ = 1 := probReal_univ
      _ ≤ α ^ (-q * (ℓ₀ : ℝ)) * α ^ (q * (ℓ : ℝ)) := hone
      _ ≤ C * α ^ (q * (ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hα0.le _)

end MeasurableActiveLevelSets

section CompactAccumulation
variable {P : Type*} [TopologicalSpace P]

/-- Subsequential zero-level accumulation on a sequentially compact space $\mathcal{P}$: under
`HasQoIApproxRate G GApprox CG α q` and continuity of $G$, every sequence
$y_\ell \in \mathcal{A}_\ell$ admits a convergent subsequence $y_{\varphi(k)} \to y_*$ with
$G(y_*) = 0$. -/
theorem exists_subseq_tendsto_zero_of_mem_mlipsActiveSet [SeqCompactSpace P] {G : P → ℝ}
    {GApprox : ℕ → P → ℝ} {CG α q : ℝ} (happrox : HasQoIApproxRate G GApprox CG α q)
    (hG_cont : Continuous G) {y : ℕ → P} (hy : ∀ ℓ : ℕ, y ℓ ∈ mlipsActiveSet GApprox CG α q ℓ) :
    ∃ (yLim : P) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (y ∘ φ) atTop (nhds yLim) ∧ G yLim = 0 := by
  obtain ⟨_, hα0, hα1, hq, _⟩ := hasQoIApproxRate_iff.mp happrox
  obtain ⟨yLim, φ, hφ_mono, hφ_lim⟩ := SeqCompactSpace.tendsto_subseq y
  refine ⟨yLim, φ, hφ_mono, hφ_lim, ?_⟩
  let K : ℝ := CG + CG * (α ^ q + 1) / (1 - α ^ q)
  have hlim_abs : Tendsto (fun k : ℕ ↦ |G (y (φ k))|) atTop (nhds |G yLim|) :=
    (continuous_abs.comp hG_cont).continuousAt.tendsto.comp hφ_lim
  have hpow_base : Tendsto (fun n : ℕ ↦ (α ^ q) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hα0.le q)
      (Real.rpow_lt_one hα0.le hα1 hq)
  have hpow_zero : Tendsto (fun k : ℕ ↦ K * (α ^ q) ^ φ k) atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (hpow_base.comp hφ_mono.tendsto_atTop).const_mul K
  have hzero : Tendsto (fun k : ℕ ↦ |G (y (φ k))|) atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hpow_zero
    rw [← Real.rpow_natCast (α ^ q), ← Real.rpow_mul hα0.le]
    exact abs_le_of_mem_mlipsActiveSet happrox (hy (φ k))
  exact abs_eq_zero.mp (tendsto_nhds_unique hlim_abs hzero)

/-- Subsequential zero-level accumulation on a compact first-countable space $\mathcal{P}$ (in
particular any compact subset of $\mathbb{R}^s$). -/
theorem exists_subseq_tendsto_zero_of_mem_mlipsActiveSet_compact [CompactSpace P]
    [FirstCountableTopology P] {G : P → ℝ} {GApprox : ℕ → P → ℝ} {CG α q : ℝ}
    (happrox : HasQoIApproxRate G GApprox CG α q) (hG_cont : Continuous G)
    {y : ℕ → P} (hy : ∀ ℓ : ℕ, y ℓ ∈ mlipsActiveSet GApprox CG α q ℓ) :
    ∃ (yLim : P) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (y ∘ φ) atTop (nhds yLim) ∧ G yLim = 0 :=
  exists_subseq_tendsto_zero_of_mem_mlipsActiveSet happrox hG_cont hy

end CompactAccumulation

/-! ### Markov invariance, path measures, and Feynman–Kac prediction flows -/

section MarkovInvarianceAndFeynmanKac
variable {P : Type*} [MeasurableSpace P]

/-- Setwise real-expectation characterization of `ProbabilityTheory.Kernel.Invariant` for a Markov
kernel $M$ and probability measure $\mu$. -/
theorem invariant_iff_measureReal_eq_integral {M : Kernel P P} [IsMarkovKernel M]
    {μ : Measure P} [IsProbabilityMeasure μ] :
    Kernel.Invariant M μ ↔ ∀ A : Set P, MeasurableSet A → μ.real A = ∫ x, (M x).real A ∂μ := by
  have hbind_real : ∀ A : Set P, MeasurableSet A → (M ∘ₘ μ).real A = ∫ x, (M x).real A ∂μ := by
    intro A hA
    have hint : Integrable (fun x ↦ (M x).real A) μ := Kernel.IsMarkovKernel.integrable μ M hA
    have hofReal : ENNReal.ofReal (∫ x, (M x).real A ∂μ) = (M ∘ₘ μ) A := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ measureReal_nonneg),
        Measure.bind_apply hA (Kernel.aemeasurable M)]
      exact lintegral_congr fun _ ↦ ofReal_measureReal
    rw [measureReal_def, ← hofReal,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  refine ⟨fun hinv A hA ↦ ?_, fun hreal ↦ ?_⟩
  · conv_lhs => rw [← hinv.def]
    exact hbind_real A hA
  · ext A hA
    have heq : (M ∘ₘ μ).real A = μ.real A := by rw [hbind_real A hA, hreal A hA]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (M ∘ₘ μ) A)
      (measure_ne_top μ A)).mp heq

private lemma measurable_snoc_prod (ℓ : ℕ) :
    Measurable (fun p : (Fin (ℓ + 1) → P) × P ↦ Fin.snoc (α := fun _ ↦ P) p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.snoc_last] using measurable_snd
  · simpa only [Fin.snoc_castSucc, Function.comp_def] using
      (measurable_pi_apply j).comp measurable_fst

private lemma isBoundedMeasurable_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : β → ℝ} (hf : IsBoundedMeasurable f) {g : α → β} (hg : Measurable g) :
    IsBoundedMeasurable (fun x ↦ f (g x)) := by
  rcases hf with ⟨hfm, M, hM⟩; exact ⟨hfm.comp hg, M, fun x ↦ hM (g x)⟩

/-- Finite-horizon path distribution on $\mathrm{Fin}(\ell + 1) \to P$ of a non-homogeneous Markov
chain with initial measure $\mu$ and transition kernels $M_0, M_1, \dots$
($M_p : x_p \mapsto x_{p+1}$). -/
noncomputable def markovChainPathMeasure (μ : Measure P) (M : ℕ → Kernel P P) :
    ∀ ℓ : ℕ, Measure (Fin (ℓ + 1) → P)
  | 0 => μ.map (fun x _ ↦ x)
  | ℓ + 1 =>
      ((markovChainPathMeasure μ M ℓ) ⊗ₘ
        Kernel.comap (M ℓ) (fun x : Fin (ℓ + 1) → P ↦ x (Fin.last ℓ))
          (measurable_pi_apply (Fin.last ℓ))).map
        (fun p : (Fin (ℓ + 1) → P) × P ↦ Fin.snoc (α := fun _ ↦ P) p.1 p.2)

@[simp] lemma markovChainPathMeasure_zero (μ : Measure P) (M : ℕ → Kernel P P) :
    markovChainPathMeasure μ M 0 = μ.map (fun x _ ↦ x) := by
  rfl
@[simp] lemma markovChainPathMeasure_succ (μ : Measure P) (M : ℕ → Kernel P P) (ℓ : ℕ) :
    markovChainPathMeasure μ M (ℓ + 1) =
      ((markovChainPathMeasure μ M ℓ) ⊗ₘ
        Kernel.comap (M ℓ) (fun x : Fin (ℓ + 1) → P ↦ x (Fin.last ℓ))
          (measurable_pi_apply (Fin.last ℓ))).map
        (fun p : (Fin (ℓ + 1) → P) × P ↦ Fin.snoc (α := fun _ ↦ P) p.1 p.2) := by
  rfl

/-- `markovChainPathMeasure μ M ℓ` is a probability measure whenever $\mu$ is a probability measure
and every transition $M_k$ is a Markov kernel. -/
theorem isProbabilityMeasure_markovChainPathMeasure (μ : Measure P) [IsProbabilityMeasure μ]
    {M : ℕ → Kernel P P} (hM : ∀ k : ℕ, IsMarkovKernel (M k)) (ℓ : ℕ) :
    IsProbabilityMeasure (markovChainPathMeasure μ M ℓ) := by
  induction ℓ with
  | zero =>
    have hm : Measurable (fun x : P ↦ fun _ : Fin 1 ↦ x) :=
      Measurable.of_eval (f := fun x (_ : Fin 1) ↦ x) fun _ ↦ measurable_id
    exact ⟨by rw [markovChainPathMeasure_zero, Measure.map_apply hm MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  | succ k ih =>
    have : IsMarkovKernel (M k) := hM k
    have : IsMarkovKernel (Kernel.comap (M k) (fun x : Fin (k + 1) → P ↦ x (Fin.last k))
      (measurable_pi_apply (Fin.last k))) := inferInstance
    exact ⟨by rw [markovChainPathMeasure_succ,
      Measure.map_apply (measurable_snoc_prod k) MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- If every transition $M_k$ leaves $\mu$ invariant, then the terminal coordinate $x_\ell$ under
`markovChainPathMeasure μ M ℓ` has distribution $\mu$. -/
theorem map_eval_last_markovChainPathMeasure_of_invariant {μ : Measure P} [IsProbabilityMeasure μ]
    {M : ℕ → Kernel P P} (hM : ∀ k : ℕ, IsMarkovKernel (M k))
    (hinv : ∀ k : ℕ, Kernel.Invariant (M k) μ) (ℓ : ℕ) :
    (markovChainPathMeasure μ M ℓ).map (fun x : Fin (ℓ + 1) → P ↦ x (Fin.last ℓ)) = μ := by
  induction ℓ with
  | zero =>
    have hm : Measurable (fun x : P ↦ fun _ : Fin 1 ↦ x) :=
      Measurable.of_eval (f := fun x (_ : Fin 1) ↦ x) fun _ ↦ measurable_id
    rw [markovChainPathMeasure_zero, Measure.map_map (measurable_pi_apply (Fin.last 0)) hm]
    exact Measure.map_id
  | succ k ih =>
    have : IsProbabilityMeasure (markovChainPathMeasure μ M k) :=
      isProbabilityMeasure_markovChainPathMeasure μ hM k
    have : IsMarkovKernel (M k) := hM k
    let κ : Kernel (Fin (k + 1) → P) P := Kernel.comap (M k)
      (fun x : Fin (k + 1) → P ↦ x (Fin.last k)) (measurable_pi_apply (Fin.last k))
    have : IsMarkovKernel κ := inferInstance
    rw [markovChainPathMeasure_succ,
      Measure.map_map (measurable_pi_apply (Fin.last (k + 1))) (measurable_snoc_prod k)]
    have hcomp : ((fun x : Fin (k + 2) → P ↦ x (Fin.last (k + 1))) ∘
        fun p : (Fin (k + 1) → P) × P ↦ Fin.snoc (α := fun _ ↦ P) p.1 p.2) = Prod.snd := by
      ext p; simp
    rw [hcomp, ← Measure.snd, Measure.snd_compProd]; ext s hs
    calc (κ ∘ₘ markovChainPathMeasure μ M k) s
        = ∫⁻ a, (M k (a (Fin.last k))) s ∂markovChainPathMeasure μ M k :=
          Measure.bind_apply hs κ.aemeasurable
      _ = ∫⁻ y, (M k y) s ∂((markovChainPathMeasure μ M k).map (fun a ↦ a (Fin.last k))) :=
          (lintegral_map ((M k).measurable_coe hs) (measurable_pi_apply (Fin.last k))).symm
      _ = (M k ∘ₘ μ) s := by rw [ih, Measure.bind_apply hs (M k).aemeasurable]
      _ = μ s := by rw [(hinv k).def]

/-- Under nonnegative bounded measurable potentials $G_k \ge 0$ (without assuming $G_k > 0$),
`feynmanKacUnnormFlow μ M G ℓ` is a finite measure at every level $\ell \in \mathbb{N}$. -/
theorem isFiniteMeasure_feynmanKacUnnormFlow_of_nonneg (μ : Measure P) [IsProbabilityMeasure μ]
    {M : ℕ → Kernel P P} (hM : ∀ k : ℕ, IsMarkovKernel (M k))
    {G : ℕ → P → ℝ} (hG_bm : ∀ k : ℕ, IsBoundedMeasurable (G k)) (ℓ : ℕ) :
    IsFiniteMeasure (feynmanKacUnnormFlow μ M G ℓ) := by
  induction ℓ with
  | zero => rw [feynmanKacUnnormFlow_zero]; infer_instance
  | succ k ih =>
    have : IsMarkovKernel (M k) := hM k
    obtain ⟨_, C, hC⟩ := hG_bm k
    have : IsFiniteMeasure
        ((feynmanKacUnnormFlow μ M G k).withDensity fun x ↦ ENNReal.ofReal (G k x)) := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      calc ∫⁻ x, ENNReal.ofReal (G k x) ∂feynmanKacUnnormFlow μ M G k
          ≤ ∫⁻ _, ENNReal.ofReal (max C 0) ∂feynmanKacUnnormFlow μ M G k :=
            lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
              (((le_abs_self _).trans (hC x)).trans (le_max_left C 0))
        _ = ENNReal.ofReal (max C 0) * feynmanKacUnnormFlow μ M G k Set.univ :=
            MeasureTheory.lintegral_const _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    rw [feynmanKacUnnormFlow_succ]; infer_instance

section FeynmanKacNonnegFlows
variable {μ : Measure P} [IsProbabilityMeasure μ] {M : ℕ → Kernel P P} {G : ℕ → P → ℝ}

private lemma measureEval_feynmanKacUnnormFlow_succ_eq (hM : ∀ k : ℕ, IsMarkovKernel (M k))
    (hG_bm : ∀ k : ℕ, IsBoundedMeasurable (G k)) (hG_nonneg : ∀ (k : ℕ) (x : P), 0 ≤ G k x)
    (ℓ : ℕ) {f : P → ℝ} (hf : IsBoundedMeasurable f) :
    measureEval (feynmanKacUnnormFlow μ M G (ℓ + 1)) f =
      measureEval (feynmanKacUnnormFlow μ M G ℓ) (fun y ↦ G ℓ y * kernelMarkovOp (M ℓ) f y) := by
  have : IsFiniteMeasure (feynmanKacUnnormFlow μ M G (ℓ + 1)) :=
    isFiniteMeasure_feynmanKacUnnormFlow_of_nonneg μ hM hG_bm (ℓ + 1)
  have hf_int : Integrable f (feynmanKacUnnormFlow μ M G (ℓ + 1)) := hf.integrable_finite
  rw [feynmanKacUnnormFlow_succ] at hf_int ⊢
  rw [measureEval_bind hf_int, measureEval_apply,
    integral_withDensity_eq_integral_toReal_smul (hG_bm ℓ).1.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), measureEval_apply]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hG_nonneg ℓ y), smul_eq_mul]

/-- Path-product expectation representation of the unnormalized Feynman–Kac prediction measure
$\gamma_\ell(f)$ for nonnegative bounded measurable potentials $G_k \ge 0$. -/
theorem measureEval_feynmanKacUnnormFlow_eq_path_integral (hM : ∀ k : ℕ, IsMarkovKernel (M k))
    (hG_bm : ∀ k : ℕ, IsBoundedMeasurable (G k)) (hG_nonneg : ∀ (k : ℕ) (x : P), 0 ≤ G k x)
    (ℓ : ℕ) {f : P → ℝ} (hf : IsBoundedMeasurable f) :
    measureEval (feynmanKacUnnormFlow μ M G ℓ) f =
      ∫ x, f (x (Fin.last ℓ)) * (∏ p : Fin ℓ, G p.1 (x p.castSucc))
        ∂markovChainPathMeasure μ M ℓ := by
  induction ℓ generalizing f with
  | zero =>
    rw [feynmanKacUnnormFlow_zero, markovChainPathMeasure_zero, measureEval_apply]
    simp_rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    have hmeas_const : Measurable (fun x : P ↦ fun _ : Fin 1 ↦ x) :=
      Measurable.of_eval (f := fun x (_ : Fin 1) ↦ x) fun _ ↦ measurable_id
    have hm : Measurable (fun x : Fin 1 → P ↦ f (x (Fin.last 0))) :=
      (isBoundedMeasurable_comp hf (measurable_pi_apply (Fin.last 0))).1
    rw [integral_map hmeas_const.aemeasurable hm.aestronglyMeasurable]
  | succ k ih =>
    have : IsMarkovKernel (M k) := hM k
    have : IsProbabilityMeasure (markovChainPathMeasure μ M k) :=
      isProbabilityMeasure_markovChainPathMeasure μ hM k
    let κ : Kernel (Fin (k + 1) → P) P := Kernel.comap (M k)
      (fun x : Fin (k + 1) → P ↦ x (Fin.last k)) (measurable_pi_apply (Fin.last k))
    have : IsMarkovKernel κ := inferInstance
    have hg_bm : IsBoundedMeasurable (fun y ↦ G k y * kernelMarkovOp (M k) f y) :=
      (hG_bm k).mul (isBoundedMeasurable_kernelMarkovOp (M k) hf)
    rw [measureEval_feynmanKacUnnormFlow_succ_eq hM hG_bm hG_nonneg k hf, ih hg_bm]
    let F : (Fin (k + 2) → P) → ℝ :=
      fun w ↦ f (w (Fin.last (k + 1))) * ∏ p : Fin (k + 1), G p.1 (w p.castSucc)
    have hF_bm : IsBoundedMeasurable F := by
      refine (isBoundedMeasurable_comp hf (measurable_pi_apply (Fin.last (k + 1)))).mul ?_
      have hprod_bm : ∀ s : Finset (Fin (k + 1)),
          IsBoundedMeasurable (fun w : Fin (k + 2) → P ↦ ∏ p ∈ s, G p.1 (w p.castSucc)) := by
        intro s; classical
        refine Finset.induction_on s (by simpa using isBoundedMeasurable_const (1 : ℝ)) ?_
        intro p s hp hs_bm; simp_rw [prod_insert hp]
        exact (isBoundedMeasurable_comp (hG_bm p.1) (measurable_pi_apply p.castSucc)).mul hs_bm
      exact hprod_bm univ
    have : IsProbabilityMeasure (markovChainPathMeasure μ M (k + 1)) :=
      isProbabilityMeasure_markovChainPathMeasure μ hM (k + 1)
    have hF_int_map : Integrable F (markovChainPathMeasure μ M (k + 1)) := hF_bm.integrable_finite
    rw [markovChainPathMeasure_succ] at hF_int_map ⊢
    rw [integral_map (measurable_snoc_prod k).aemeasurable hF_int_map.aestronglyMeasurable]
    have hcomp_int :
        Integrable (fun p : (Fin (k + 1) → P) × P ↦ F (Fin.snoc (α := fun _ ↦ P) p.1 p.2))
          (markovChainPathMeasure μ M k ⊗ₘ κ) :=
      (isBoundedMeasurable_comp hF_bm (measurable_snoc_prod k)).integrable_finite
    rw [Measure.integral_compProd hcomp_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [F, κ, Kernel.comap_apply, kernelMarkovOp_apply]
    have hprod_snoc : ∀ z : P,
        (∏ p : Fin (k + 1), G p.1 (Fin.snoc (α := fun _ ↦ P) x z p.castSucc)) =
          G k (x (Fin.last k)) * ∏ p : Fin k, G p.1 (x p.castSucc) := fun z ↦ by
      simp_rw [Fin.snoc_castSucc]; rw [Fin.prod_univ_castSucc]; simp [mul_comm]
    simp_rw [Fin.snoc_last, hprod_snoc, integral_mul_const]; ring

/-- Path-product normalizing-constant identity:
$\gamma_\ell(1) = \int \prod_{p = 0}^{\ell - 1} G_p(x_p)\,\mathrm{d}\mathbb{P}_{\mu, M}(x)$. -/
theorem measureEval_feynmanKacUnnormFlow_one_eq_path_integral (hM : ∀ k : ℕ, IsMarkovKernel (M k))
    (hG_bm : ∀ k : ℕ, IsBoundedMeasurable (G k)) (hG_nonneg : ∀ (k : ℕ) (x : P), 0 ≤ G k x)
    (ℓ : ℕ) :
    measureEval (feynmanKacUnnormFlow μ M G ℓ) 1 =
      ∫ x, (∏ p : Fin ℓ, G p.1 (x p.castSucc)) ∂markovChainPathMeasure μ M ℓ := by
  have h1_bm : IsBoundedMeasurable (1 : P → ℝ) := isBoundedMeasurable_const 1
  simpa using measureEval_feynmanKacUnnormFlow_eq_path_integral hM hG_bm hG_nonneg ℓ h1_bm

private lemma feynmanKacFlow_smul_and_prob_of_pos (hM : ∀ k : ℕ, IsMarkovKernel (M k))
    (hG_bm : ∀ k : ℕ, IsBoundedMeasurable (G k)) (hG_nonneg : ∀ (k : ℕ) (x : P), 0 ≤ G k x)
    {ℓ : ℕ} (hpos : 0 < measureEval (feynmanKacUnnormFlow μ M G ℓ) 1) :
    feynmanKacFlow μ M G ℓ =
        (ENNReal.ofReal (measureEval (feynmanKacUnnormFlow μ M G ℓ) 1))⁻¹ •
          feynmanKacUnnormFlow μ M G ℓ ∧
      IsProbabilityMeasure (feynmanKacFlow μ M G ℓ) := by
  induction ℓ with
  | zero =>
    refine ⟨?_, by rw [feynmanKacFlow_zero]; infer_instance⟩
    rw [feynmanKacFlow_zero, feynmanKacUnnormFlow_zero]; simp
  | succ k ih =>
    have : IsMarkovKernel (M k) := hM k
    have hγk_fin : IsFiniteMeasure (feynmanKacUnnormFlow μ M G k) :=
      isFiniteMeasure_feynmanKacUnnormFlow_of_nonneg μ hM hG_bm k
    have h1_bm : IsBoundedMeasurable (1 : P → ℝ) := isBoundedMeasurable_const 1
    have hγ_succ : measureEval (feynmanKacUnnormFlow μ M G (k + 1)) 1 =
        measureEval (feynmanKacUnnormFlow μ M G k) (G k) := by
      rw [measureEval_feynmanKacUnnormFlow_succ_eq hM hG_bm hG_nonneg k h1_bm]
      congr 1; ext y; simp [kernelMarkovOp_apply]
    have hγG_pos : 0 < measureEval (feynmanKacUnnormFlow μ M G k) (G k) := hγ_succ ▸ hpos
    have hγ1_pos : 0 < measureEval (feynmanKacUnnormFlow μ M G k) 1 := by
      refine lt_of_le_of_ne (integral_nonneg fun _ ↦ zero_le_one) fun hzero ↦ hγG_pos.ne' ?_
      have huniv_real : (feynmanKacUnnormFlow μ M G k).real Set.univ = 0 := by
        simpa [measureEval_apply] using hzero.symm
      have huniv_zero : feynmanKacUnnormFlow μ M G k Set.univ = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp huniv_real).resolve_right (measure_ne_top _ _)
      simp [Measure.measure_univ_eq_zero.mp huniv_zero]
    obtain ⟨hη_eq, hη_prob⟩ := ih hγ1_pos
    have hηG_eq : measureEval (feynmanKacFlow μ M G k) (G k) =
        (measureEval (feynmanKacUnnormFlow μ M G k) 1)⁻¹ *
          measureEval (feynmanKacUnnormFlow μ M G k) (G k) := by
      rw [hη_eq, measureEval_smul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hγ1_pos.le]
    have hηG_pos : 0 < measureEval (feynmanKacFlow μ M G k) (G k) := by rw [hηG_eq]; positivity
    have : IsProbabilityMeasure (boltzmannGibbs (G k) (feynmanKacFlow μ M G k)) :=
      isProbabilityMeasure_boltzmannGibbs (hG_nonneg k) (hG_bm k).integrable_finite hηG_pos
    have hflow_prob : IsProbabilityMeasure (feynmanKacFlow μ M G (k + 1)) := by
      rw [feynmanKacFlow_succ, feynmanKacStep_def]; infer_instance
    refine ⟨?_, hflow_prob⟩
    have hprod_eq : ENNReal.ofReal (measureEval (feynmanKacFlow μ M G k) (G k)) *
        ENNReal.ofReal (measureEval (feynmanKacUnnormFlow μ M G k) 1) =
        ENNReal.ofReal (measureEval (feynmanKacUnnormFlow μ M G (k + 1)) 1) := by
      rw [← ENNReal.ofReal_mul hηG_pos.le, hηG_eq, hγ_succ]; congr 1; field_simp [hγ1_pos.ne']
    have hinv_prod :
        (ENNReal.ofReal (measureEval (feynmanKacFlow μ M G k) (G k)))⁻¹ *
          (ENNReal.ofReal (measureEval (feynmanKacUnnormFlow μ M G k) 1))⁻¹ =
        (ENNReal.ofReal (measureEval (feynmanKacUnnormFlow μ M G (k + 1)) 1))⁻¹ := by
      rw [← hprod_eq, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hηG_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top)]
    have hbg_eq : boltzmannGibbs (G k) (feynmanKacFlow μ M G k) =
        (ENNReal.ofReal (measureEval (feynmanKacUnnormFlow μ M G (k + 1)) 1))⁻¹ •
          (feynmanKacUnnormFlow μ M G k).withDensity (fun x ↦ ENNReal.ofReal (G k x)) := by
      have hwd : (feynmanKacFlow μ M G k).withDensity (fun x ↦ ENNReal.ofReal (G k x)) =
          (ENNReal.ofReal (measureEval (feynmanKacUnnormFlow μ M G k) 1))⁻¹ •
            (feynmanKacUnnormFlow μ M G k).withDensity (fun x ↦ ENNReal.ofReal (G k x)) := by
        rw [hη_eq, withDensity_smul_measure]
      rw [boltzmannGibbs_of_pos hηG_pos, hwd, smul_smul, hinv_prod]
    rw [feynmanKacFlow_succ, feynmanKacStep_def, hbg_eq, feynmanKacUnnormFlow_succ]; ext s hs
    rw [Measure.bind_apply hs (M k).aemeasurable, lintegral_smul_measure, smul_apply,
      Measure.bind_apply hs (M k).aemeasurable]

/-- Measure-level normalization identity $\eta_\ell = \gamma_\ell(1)^{-1} \gamma_\ell$ for
nonnegative bounded measurable potentials $G_k \ge 0$ whenever $\gamma_\ell(1) > 0$. -/
theorem feynmanKacFlow_eq_smul_feynmanKacUnnormFlow (hM : ∀ k : ℕ, IsMarkovKernel (M k))
    (hG_bm : ∀ k : ℕ, IsBoundedMeasurable (G k)) (hG_nonneg : ∀ (k : ℕ) (x : P), 0 ≤ G k x)
    {ℓ : ℕ} (hpos : 0 < measureEval (feynmanKacUnnormFlow μ M G ℓ) 1) :
    feynmanKacFlow μ M G ℓ =
      (ENNReal.ofReal (measureEval (feynmanKacUnnormFlow μ M G ℓ) 1))⁻¹ •
        feynmanKacUnnormFlow μ M G ℓ :=
  (feynmanKacFlow_smul_and_prob_of_pos hM hG_bm hG_nonneg hpos).1

/-- Under nonnegative bounded measurable potentials $G_k \ge 0$, positivity of $\gamma_\ell(1) > 0$
implies that `feynmanKacFlow μ M G ℓ` is a probability measure. -/
theorem isProbabilityMeasure_feynmanKacFlow_of_pos (hM : ∀ k : ℕ, IsMarkovKernel (M k))
    (hG_bm : ∀ k : ℕ, IsBoundedMeasurable (G k)) (hG_nonneg : ∀ (k : ℕ) (x : P), 0 ≤ G k x)
    {ℓ : ℕ} (hpos : 0 < measureEval (feynmanKacUnnormFlow μ M G ℓ) 1) :
    IsProbabilityMeasure (feynmanKacFlow μ M G ℓ) :=
  (feynmanKacFlow_smul_and_prob_of_pos hM hG_bm hG_nonneg hpos).2

/-- Observable ratio identity $\eta_\ell(f) = \gamma_\ell(f) / \gamma_\ell(1)$ for nonnegative
bounded measurable potentials $G_k \ge 0$ whenever $\gamma_\ell(1) > 0$. -/
theorem measureEval_feynmanKacFlow_eq_div_unnorm (hM : ∀ k : ℕ, IsMarkovKernel (M k))
    (hG_bm : ∀ k : ℕ, IsBoundedMeasurable (G k)) (hG_nonneg : ∀ (k : ℕ) (x : P), 0 ≤ G k x)
    {ℓ : ℕ} (hpos : 0 < measureEval (feynmanKacUnnormFlow μ M G ℓ) 1) (f : P → ℝ) :
    measureEval (feynmanKacFlow μ M G ℓ) f =
      measureEval (feynmanKacUnnormFlow μ M G ℓ) f /
        measureEval (feynmanKacUnnormFlow μ M G ℓ) 1 := by
  rw [feynmanKacFlow_eq_smul_feynmanKacUnnormFlow hM hG_bm hG_nonneg hpos, measureEval_smul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le, inv_mul_eq_div]

/-- Path-product ratio formula for the normalized Feynman–Kac prediction measure $\eta_\ell(f)$
whenever $\gamma_\ell(1) > 0$ and $f$ is bounded measurable. -/
theorem measureEval_feynmanKacFlow_eq_path_integral_div (hM : ∀ k : ℕ, IsMarkovKernel (M k))
    (hG_bm : ∀ k : ℕ, IsBoundedMeasurable (G k)) (hG_nonneg : ∀ (k : ℕ) (x : P), 0 ≤ G k x)
    {ℓ : ℕ} (hpos : 0 < measureEval (feynmanKacUnnormFlow μ M G ℓ) 1)
    {f : P → ℝ} (hf : IsBoundedMeasurable f) :
    measureEval (feynmanKacFlow μ M G ℓ) f =
      (∫ x, f (x (Fin.last ℓ)) * (∏ p : Fin ℓ, G p.1 (x p.castSucc))
        ∂markovChainPathMeasure μ M ℓ) /
      (∫ x, (∏ p : Fin ℓ, G p.1 (x p.castSucc)) ∂markovChainPathMeasure μ M ℓ) := by
  rw [measureEval_feynmanKacFlow_eq_div_unnorm hM hG_bm hG_nonneg hpos f,
    measureEval_feynmanKacUnnormFlow_eq_path_integral hM hG_bm hG_nonneg ℓ hf,
    measureEval_feynmanKacUnnormFlow_one_eq_path_integral hM hG_bm hG_nonneg ℓ]

end FeynmanKacNonnegFlows

/-- Boltzmann–Gibbs selection kernel $S_{\ell, \eta}(x, \mathrm{d}y) = \Psi_G(\eta)(\mathrm{d}y)$.
-/
noncomputable def feynmanKacSelectionKernel (G : P → ℝ) (η : Measure P) : Kernel P P :=
  Kernel.const P (boltzmannGibbs G η)

lemma feynmanKacSelectionKernel_def (G : P → ℝ) (η : Measure P) :
    feynmanKacSelectionKernel G η = Kernel.const P (boltzmannGibbs G η) := by
  rfl
@[simp, grind =] lemma feynmanKacSelectionKernel_apply (G : P → ℝ) (η : Measure P) (x : P) :
    feynmanKacSelectionKernel G η x = boltzmannGibbs G η := by
  rfl

/-- McKean selection-mutation interaction kernel $K_{\ell, \eta} = M \circ_k S_{\ell, \eta}$. -/
noncomputable def feynmanKacInteractionKernel (M : Kernel P P) (G : P → ℝ)
    (η : Measure P) : Kernel P P := M ∘ₖ feynmanKacSelectionKernel G η

lemma feynmanKacInteractionKernel_def (M : Kernel P P) (G : P → ℝ) (η : Measure P) :
    feynmanKacInteractionKernel M G η = M ∘ₖ feynmanKacSelectionKernel G η := by
  rfl
@[simp, grind =] lemma feynmanKacInteractionKernel_apply (M : Kernel P P) (G : P → ℝ)
    (η : Measure P) (x : P) : feynmanKacInteractionKernel M G η x = feynmanKacStep M G η := by
  rw [feynmanKacInteractionKernel_def, feynmanKacSelectionKernel_def, Kernel.comp_const,
    Kernel.const_apply, feynmanKacStep_def]

/-- Integrating `feynmanKacInteractionKernel M G η` against a probability measure $\eta$ recovers
the one-step Feynman–Kac update `feynmanKacStep M G η`. -/
theorem feynmanKacInteractionKernel_compMeasure (M : Kernel P P) (G : P → ℝ) (η : Measure P)
    [IsProbabilityMeasure η] : feynmanKacInteractionKernel M G η ∘ₘ η = feynmanKacStep M G η := by
  ext s hs; rw [Measure.bind_apply hs (feynmanKacInteractionKernel M G η).aemeasurable]
  simp only [feynmanKacInteractionKernel_apply, MeasureTheory.lintegral_const, measure_univ,
    mul_one]

/-- Nonlinear McKean evolution identity $\eta_{\ell + 1} = K_{\ell, \eta_\ell} \circ_m \eta_\ell$
when $\eta_\ell = \mathrm{feynmanKacFlow}\,\mu\,M\,G\,\ell$ is a probability measure. -/
theorem feynmanKacFlow_succ_eq_bind_interactionKernel (μ : Measure P) (M : ℕ → Kernel P P)
    (G : ℕ → P → ℝ) (ℓ : ℕ) (hprob : IsProbabilityMeasure (feynmanKacFlow μ M G ℓ)) :
    feynmanKacFlow μ M G (ℓ + 1) =
      feynmanKacInteractionKernel (M ℓ) (G ℓ) (feynmanKacFlow μ M G ℓ) ∘ₘ
        feynmanKacFlow μ M G ℓ := by
  rw [feynmanKacFlow_succ, ← feynmanKacInteractionKernel_compMeasure]

end MarkovInvarianceAndFeynmanKac

/-! ### Subset accept–reject Markov transitions and conditional Feynman–Kac flows -/

section SubsetAcceptReject
variable {P : Type*} [MeasurableSpace P]

/-- Subset accept–reject Markov transition kernel on $S \subseteq \mathcal{P}$ built from an
auxiliary proposal kernel $\widetilde{M}$. -/
noncomputable def subsetAcceptRejectKernel (Mtilde : Kernel P P) (S : Set P) : Kernel P P :=
  acceptRejectKernel Mtilde (fun x y ↦ (S ×ˢ S).indicator 1 (x, y))

lemma subsetAcceptRejectKernel_def (Mtilde : Kernel P P) (S : Set P) :
    subsetAcceptRejectKernel Mtilde S =
      acceptRejectKernel Mtilde (fun x y ↦ (S ×ˢ S).indicator 1 (x, y)) := by
  rfl

private lemma measurable_uncurry_prodIndicator {S : Set P} (hS : MeasurableSet S) :
    Measurable (Function.uncurry fun x y : P ↦ (S ×ˢ S).indicator (1 : P × P → ℝ≥0∞) (x, y)) :=
  measurable_const.indicator (hS.prod hS)

/-- Outside $S$, `subsetAcceptRejectKernel Mtilde S x` reduces to the Dirac measure $\delta_x$. -/
theorem subsetAcceptRejectKernel_of_notMem (Mtilde : Kernel P P) [IsMarkovKernel Mtilde]
    {S : Set P} (hS : MeasurableSet S) {x : P} (hx : x ∉ S) :
    subsetAcceptRejectKernel Mtilde S x = Measure.dirac x := by
  rw [subsetAcceptRejectKernel_def,
    acceptRejectKernel_apply Mtilde (measurable_uncurry_prodIndicator hS) x]
  have hzero : (fun y : P ↦ (S ×ˢ S).indicator (1 : P × P → ℝ≥0∞) (x, y)) = 0 := by
    ext y; simp [hx]
  have hrej : acceptRejectRejectionProb Mtilde
      (fun x' y' ↦ (S ×ˢ S).indicator (1 : P × P → ℝ≥0∞) (x', y')) x = 1 := by
    rw [acceptRejectRejectionProb_apply]; simp [hx]
  rw [hzero, withDensity_zero, zero_add, hrej, one_smul]

/-- Inside $S$, `subsetAcceptRejectKernel Mtilde S x` equals
$(\widetilde{M} x)|_S + \widetilde{M}(x, S^c)\,\delta_x$. -/
theorem subsetAcceptRejectKernel_of_mem (Mtilde : Kernel P P) [IsMarkovKernel Mtilde]
    {S : Set P} (hS : MeasurableSet S) {x : P} (hx : x ∈ S) :
    subsetAcceptRejectKernel Mtilde S x =
      (Mtilde x).restrict S + (Mtilde x Sᶜ) • Measure.dirac x := by
  rw [subsetAcceptRejectKernel_def,
    acceptRejectKernel_apply Mtilde (measurable_uncurry_prodIndicator hS) x]
  have hacc : (fun y : P ↦ (S ×ˢ S).indicator (1 : P × P → ℝ≥0∞) (x, y)) = S.indicator 1 := by
    ext y; by_cases hy : y ∈ S <;> simp [hx, hy]
  have hrej_fn : (fun y : P ↦ 1 - (S ×ˢ S).indicator (1 : P × P → ℝ≥0∞) (x, y)) =
      Sᶜ.indicator 1 := by ext y; by_cases hy : y ∈ S <;> simp [hx, hy]
  rw [hacc, withDensity_indicator_one hS, acceptRejectRejectionProb_apply, hrej_fn,
    lintegral_indicator_one hS.compl]

/-- Whenever $\widetilde{M}$ is a Markov kernel and $S$ is measurable,
`subsetAcceptRejectKernel Mtilde S` is a Markov kernel. -/
theorem isMarkovKernel_subsetAcceptRejectKernel (Mtilde : Kernel P P) [IsMarkovKernel Mtilde]
    {S : Set P} (hS : MeasurableSet S) : IsMarkovKernel (subsetAcceptRejectKernel Mtilde S) :=
  isMarkovKernel_acceptRejectKernel Mtilde (measurable_uncurry_prodIndicator hS)
    fun x y ↦ by by_cases h : (x, y) ∈ S ×ˢ S <;> simp [h]

private lemma setLIntegral_prodIndicator_eq (Mtilde : Kernel P P) {S : Set P}
    (hS : MeasurableSet S) (B : Set P) (x : P) :
    (∫⁻ y in B, (S ×ˢ S).indicator (1 : P × P → ℝ≥0∞) (x, y) ∂(Mtilde x)) =
      S.indicator (fun z ↦ Mtilde z (B ∩ S)) x := by
  by_cases hx : x ∈ S
  · have hfn : (fun y : P ↦ (S ×ˢ S).indicator (1 : P × P → ℝ≥0∞) (x, y)) = S.indicator 1 := by
      ext y; by_cases hy : y ∈ S <;> simp [hx, hy]
    rw [hfn, indicator_of_mem hx, lintegral_indicator_one hS, Measure.restrict_apply hS, inter_comm]
  · have hfn : (fun y : P ↦ (S ×ˢ S).indicator (1 : P × P → ℝ≥0∞) (x, y)) = 0 := by
      ext y; simp [hx]
    rw [hfn, indicator_of_notMem hx]; exact lintegral_zero

/-- Reversibility of `subsetAcceptRejectKernel Mtilde S` with respect to $\mu$. -/
theorem isReversible_subsetAcceptRejectKernel {Mtilde : Kernel P P} [IsSFiniteKernel Mtilde]
    {S : Set P} (hS : MeasurableSet S) {μ : Measure P} (hrev : Mtilde.IsReversible μ) :
    (subsetAcceptRejectKernel Mtilde S).IsReversible μ := by
  refine isReversible_acceptRejectKernel_of_accepted (measurable_uncurry_prodIndicator hS) ?_
  intro A B hA hB
  simp_rw [setLIntegral_prodIndicator_eq Mtilde hS B, setLIntegral_prodIndicator_eq Mtilde hS A]
  rw [lintegral_indicator hS, lintegral_indicator hS, Measure.restrict_restrict hS,
    Measure.restrict_restrict hS, inter_comm S A, inter_comm S B]
  exact hrev (hA.inter hS) (hB.inter hS)

/-- Invariance of $\mu$ under `subsetAcceptRejectKernel Mtilde S` for $\mu$-reversible Markov
$\widetilde{M}$. -/
theorem invariant_subsetAcceptRejectKernel {Mtilde : Kernel P P} [IsMarkovKernel Mtilde]
    {S : Set P} (hS : MeasurableSet S) {μ : Measure P} (hrev : Mtilde.IsReversible μ) :
    Kernel.Invariant (subsetAcceptRejectKernel Mtilde S) μ := by
  have : IsMarkovKernel (subsetAcceptRejectKernel Mtilde S) :=
    isMarkovKernel_subsetAcceptRejectKernel Mtilde hS
  exact (isReversible_subsetAcceptRejectKernel hS hrev).invariant

/-- Reversibility of `subsetAcceptRejectKernel Mtilde S` with respect to $\mu|_S$. -/
theorem isReversible_subsetAcceptRejectKernel_restrict {Mtilde : Kernel P P}
    [IsSFiniteKernel Mtilde] {S : Set P} (hS : MeasurableSet S) {μ : Measure P}
    (hrev : Mtilde.IsReversible μ) :
    (subsetAcceptRejectKernel Mtilde S).IsReversible (μ.restrict S) := by
  refine isReversible_acceptRejectKernel_of_accepted (measurable_uncurry_prodIndicator hS) ?_
  intro A B hA hB
  simp_rw [setLIntegral_prodIndicator_eq Mtilde hS B, setLIntegral_prodIndicator_eq Mtilde hS A]
  rw [Measure.restrict_restrict hA, Measure.restrict_restrict hB,
    setLIntegral_congr_fun (hA.inter hS) (fun _ hx ↦ indicator_of_mem hx.2 _),
    setLIntegral_congr_fun (hB.inter hS) (fun _ hx ↦ indicator_of_mem hx.2 _)]
  exact hrev (hA.inter hS) (hB.inter hS)

/-- Restricted-measure invariance $\mathrm{subsetAcceptRejectKernel}\,\widetilde{M}\,S \circ_m
\mu|_S = \mu|_S$ for $\mu$-reversible Markov $\widetilde{M}$. -/
theorem invariant_subsetAcceptRejectKernel_restrict {Mtilde : Kernel P P} [IsMarkovKernel Mtilde]
    {S : Set P} (hS : MeasurableSet S) {μ : Measure P} (hrev : Mtilde.IsReversible μ) :
    subsetAcceptRejectKernel Mtilde S ∘ₘ μ.restrict S = μ.restrict S := by
  have : IsMarkovKernel (subsetAcceptRejectKernel Mtilde S) :=
    isMarkovKernel_subsetAcceptRejectKernel Mtilde hS
  exact (isReversible_subsetAcceptRejectKernel_restrict hS hrev).invariant.def

/-- Reversibility of `subsetAcceptRejectKernel Mtilde S` with respect to $\mu[|S]$. -/
theorem isReversible_subsetAcceptRejectKernel_cond {Mtilde : Kernel P P} [IsSFiniteKernel Mtilde]
    {S : Set P} (hS : MeasurableSet S) {μ : Measure P} (hrev : Mtilde.IsReversible μ) :
    (subsetAcceptRejectKernel Mtilde S).IsReversible (μ[|S]) :=
  isReversible_smul_measure (isReversible_subsetAcceptRejectKernel_restrict hS hrev) (μ S)⁻¹

/-- Conditional-measure invariance of `subsetAcceptRejectKernel Mtilde S` with respect to $\mu[|S]$
for $\mu$-reversible Markov $\widetilde{M}$. -/
theorem invariant_subsetAcceptRejectKernel_cond {Mtilde : Kernel P P} [IsMarkovKernel Mtilde]
    {S : Set P} (hS : MeasurableSet S) {μ : Measure P} (hrev : Mtilde.IsReversible μ) :
    Kernel.Invariant (subsetAcceptRejectKernel Mtilde S) (μ[|S]) :=
  invariant_smul_measure (invariant_subsetAcceptRejectKernel_restrict hS hrev) (μ S)⁻¹

/-- Subset accessibility: if $A \subseteq S$ are measurable, $x \in S$, and
$\widetilde{M}(x, A) > 0$, then $\mathrm{subsetAcceptRejectKernel}\,\widetilde{M}\,S\,x\,A > 0$. -/
theorem subsetAcceptRejectKernel_pos_of_mem_of_pos {Mtilde : Kernel P P} [IsSFiniteKernel Mtilde]
    {S A : Set P} (hS : MeasurableSet S) (hA : MeasurableSet A) (hAS : A ⊆ S) {x : P}
    (hx : x ∈ S) (hpos : 0 < Mtilde x A) : 0 < subsetAcceptRejectKernel Mtilde S x A := by
  rw [subsetAcceptRejectKernel_def,
    acceptRejectKernel_apply' Mtilde (measurable_uncurry_prodIndicator hS) x hA,
    setLIntegral_prodIndicator_eq Mtilde hS A x, indicator_of_mem hx,
    inter_eq_self_of_subset_left hAS]
  exact lt_of_lt_of_le hpos le_self_add

private lemma isBoundedMeasurable_setIndicator_one {S : Set P} (hS : MeasurableSet S) :
    IsBoundedMeasurable (S.indicator (1 : P → ℝ)) :=
  isBoundedMeasurable_indicator hS (isBoundedMeasurable_const (1 : ℝ))

/-- Exact restricted-measure identity for indicator-potential Feynman–Kac unnormalized flows:
`feynmanKacUnnormFlow μ M (fun k ↦ (A k).indicator 1) ℓ = μ.restrict (condLevelSet A ℓ)`. -/
theorem feynmanKacUnnormFlow_indicator_eq_restrict (μ : Measure P) {M : ℕ → Kernel P P}
    {A : ℕ → Set P} (hA_meas : ∀ k : ℕ, MeasurableSet (A k))
    (hA_nest : ∀ k : ℕ, A (k + 1) ⊆ A k)
    (hM_inv : ∀ k : ℕ, M k ∘ₘ μ.restrict (A k) = μ.restrict (A k)) (ℓ : ℕ) :
    feynmanKacUnnormFlow μ M (fun k ↦ (A k).indicator 1) ℓ = μ.restrict (condLevelSet A ℓ) := by
  induction ℓ with
  | zero => simp
  | succ k ih =>
    rw [feynmanKacUnnormFlow_succ, ih]
    have hwd : (fun x : P ↦ ENNReal.ofReal ((A k).indicator (1 : P → ℝ) x)) =
        (A k).indicator (1 : P → ℝ≥0∞) := by ext x; by_cases hx : x ∈ A k <;> simp [hx]
    have hinter : A k ∩ condLevelSet A k = A k := by
      cases k with | zero => simp | succ m => exact inter_eq_self_of_subset_left (hA_nest m)
    rw [hwd, withDensity_indicator_one (hA_meas k), Measure.restrict_restrict (hA_meas k),
      hinter, hM_inv k, condLevelSet_succ]

/-- Specialization of `feynmanKacUnnormFlow_indicator_eq_restrict` to `subsetAcceptRejectKernel`. -/
theorem feynmanKacUnnormFlow_subsetAcceptReject_indicator_eq_restrict (μ : Measure P)
    {Mtilde : ℕ → Kernel P P} [∀ k : ℕ, IsMarkovKernel (Mtilde k)]
    (hrev : ∀ k : ℕ, (Mtilde k).IsReversible μ) {A : ℕ → Set P}
    (hA_meas : ∀ k : ℕ, MeasurableSet (A k)) (hA_nest : ∀ k : ℕ, A (k + 1) ⊆ A k) (ℓ : ℕ) :
    feynmanKacUnnormFlow μ (fun k ↦ subsetAcceptRejectKernel (Mtilde k) (A k))
      (fun k ↦ (A k).indicator 1) ℓ = μ.restrict (condLevelSet A ℓ) :=
  feynmanKacUnnormFlow_indicator_eq_restrict μ hA_meas hA_nest
    (fun k ↦ invariant_subsetAcceptRejectKernel_restrict (hA_meas k) (hrev k)) ℓ

/-- Normalizing-constant identity
$\gamma_\ell(1) = \mu.\mathrm{real}(\mathrm{condLevelSet}\,A\,\ell)$ for indicator-potential
Feynman–Kac flows. -/
theorem measureEval_feynmanKacUnnormFlow_indicator_one (μ : Measure P) {M : ℕ → Kernel P P}
    {A : ℕ → Set P} (hA_meas : ∀ k : ℕ, MeasurableSet (A k))
    (hA_nest : ∀ k : ℕ, A (k + 1) ⊆ A k)
    (hM_inv : ∀ k : ℕ, M k ∘ₘ μ.restrict (A k) = μ.restrict (A k)) (ℓ : ℕ) :
    measureEval (feynmanKacUnnormFlow μ M (fun k ↦ (A k).indicator 1) ℓ) 1 =
      μ.real (condLevelSet A ℓ) := by
  rw [feynmanKacUnnormFlow_indicator_eq_restrict μ hA_meas hA_nest hM_inv ℓ, measureEval_apply]
  simp

/-- Unnormalized Feynman–Kac expectation identity for indicator potentials on a finite measure
space: $\gamma_\ell(f) = (\int f\,\mathrm{d}\mu[|\mathrm{condLevelSet}\,A\,\ell])\,
\mu.\mathrm{real}(\mathrm{condLevelSet}\,A\,\ell)$. -/
theorem measureEval_feynmanKacUnnormFlow_indicator_eq {μ : Measure P} [IsFiniteMeasure μ]
    {M : ℕ → Kernel P P} {A : ℕ → Set P} (hA_meas : ∀ k : ℕ, MeasurableSet (A k))
    (hA_nest : ∀ k : ℕ, A (k + 1) ⊆ A k)
    (hM_inv : ∀ k : ℕ, M k ∘ₘ μ.restrict (A k) = μ.restrict (A k)) (ℓ : ℕ) (f : P → ℝ) :
    measureEval (feynmanKacUnnormFlow μ M (fun k ↦ (A k).indicator 1) ℓ) f =
      (∫ y, f y ∂μ[|condLevelSet A ℓ]) * μ.real (condLevelSet A ℓ) := by
  rw [feynmanKacUnnormFlow_indicator_eq_restrict μ hA_meas hA_nest hM_inv ℓ, measureEval_apply,
    integral_cond_mul_measureReal_eq_setIntegral]

/-- Normalized Feynman–Kac conditional-measure identity
$\eta_\ell = \mu[|\mathrm{condLevelSet}\,A\,\ell]$ when $\mu(\mathrm{condLevelSet}\,A\,\ell) > 0$.
-/
theorem feynmanKacFlow_indicator_eq_cond {μ : Measure P} [IsProbabilityMeasure μ]
    {M : ℕ → Kernel P P} (hM : ∀ k : ℕ, IsMarkovKernel (M k)) {A : ℕ → Set P}
    (hA_meas : ∀ k : ℕ, MeasurableSet (A k)) (hA_nest : ∀ k : ℕ, A (k + 1) ⊆ A k)
    (hM_inv : ∀ k : ℕ, M k ∘ₘ μ.restrict (A k) = μ.restrict (A k)) {ℓ : ℕ}
    (hpos : 0 < μ (condLevelSet A ℓ)) :
    feynmanKacFlow μ M (fun k ↦ (A k).indicator 1) ℓ = μ[|condLevelSet A ℓ] := by
  have hγ1 : 0 < measureEval (feynmanKacUnnormFlow μ M (fun k ↦ (A k).indicator 1) ℓ) 1 := by
    rw [measureEval_feynmanKacUnnormFlow_indicator_one μ hA_meas hA_nest hM_inv ℓ]
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top μ _)
  rw [feynmanKacFlow_eq_smul_feynmanKacUnnormFlow hM
    (fun k ↦ isBoundedMeasurable_setIndicator_one (hA_meas k))
    (fun k x ↦ by by_cases hx : x ∈ A k <;> simp [hx]) hγ1,
    measureEval_feynmanKacUnnormFlow_indicator_one μ hA_meas hA_nest hM_inv ℓ,
    feynmanKacUnnormFlow_indicator_eq_restrict μ hA_meas hA_nest hM_inv ℓ, ofReal_measureReal]
  rfl

/-- Specialization of `feynmanKacFlow_indicator_eq_cond` to `subsetAcceptRejectKernel`. -/
theorem feynmanKacFlow_subsetAcceptReject_indicator_eq_cond {μ : Measure P}
    [IsProbabilityMeasure μ] {Mtilde : ℕ → Kernel P P} [∀ k : ℕ, IsMarkovKernel (Mtilde k)]
    (hrev : ∀ k : ℕ, (Mtilde k).IsReversible μ) {A : ℕ → Set P}
    (hA_meas : ∀ k : ℕ, MeasurableSet (A k)) (hA_nest : ∀ k : ℕ, A (k + 1) ⊆ A k) {ℓ : ℕ}
    (hpos : 0 < μ (condLevelSet A ℓ)) :
    feynmanKacFlow μ (fun k ↦ subsetAcceptRejectKernel (Mtilde k) (A k))
      (fun k ↦ (A k).indicator 1) ℓ = μ[|condLevelSet A ℓ] :=
  feynmanKacFlow_indicator_eq_cond
    (fun k ↦ isMarkovKernel_subsetAcceptRejectKernel (Mtilde k) (hA_meas k))
    hA_meas hA_nest (fun k ↦ invariant_subsetAcceptRejectKernel_restrict (hA_meas k) (hrev k)) hpos

/-- Conditional multilevel contribution identity: evaluating $\eta_\ell$ on
$\Delta_\ell(\mathbb{H}_{G_\bullet})$ equals
$\int \Delta_\ell(\mathbb{H}_{G_\bullet})\,\mathrm{d}\mu[|\mathrm{condLevelSet}\,A\,\ell]$. -/
theorem measureEval_feynmanKacFlow_mlmcLevelDiff_eq_cond {μ : Measure P} [IsProbabilityMeasure μ]
    {M : ℕ → Kernel P P} (hM : ∀ k : ℕ, IsMarkovKernel (M k)) {A : ℕ → Set P}
    (hA_meas : ∀ k : ℕ, MeasurableSet (A k)) (hA_nest : ∀ k : ℕ, A (k + 1) ⊆ A k)
    (hM_inv : ∀ k : ℕ, M k ∘ₘ μ.restrict (A k) = μ.restrict (A k))
    (GApprox : ℕ → P → ℝ) {ℓ : ℕ} (hpos : 0 < μ (condLevelSet A ℓ)) :
    measureEval (feynmanKacFlow μ M (fun k ↦ (A k).indicator 1) ℓ)
        (mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) ℓ) =
      ∫ y, mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) ℓ y ∂μ[|condLevelSet A ℓ] := by
  rw [feynmanKacFlow_indicator_eq_cond hM hA_meas hA_nest hM_inv hpos, measureEval_apply]

/-- Conditional transition-probability identity: evaluating $\eta_\ell$ on $\mathbf{1}_{A_\ell}$
recovers $(\mu[|\mathrm{condLevelSet}\,A\,\ell]).\mathrm{real}(A_\ell)$. -/
theorem measureEval_feynmanKacFlow_indicator_eq_cond_real {μ : Measure P} [IsProbabilityMeasure μ]
    {M : ℕ → Kernel P P} (hM : ∀ k : ℕ, IsMarkovKernel (M k)) {A : ℕ → Set P}
    (hA_meas : ∀ k : ℕ, MeasurableSet (A k)) (hA_nest : ∀ k : ℕ, A (k + 1) ⊆ A k)
    (hM_inv : ∀ k : ℕ, M k ∘ₘ μ.restrict (A k) = μ.restrict (A k)) {ℓ : ℕ}
    (hpos : 0 < μ (condLevelSet A ℓ)) :
    measureEval (feynmanKacFlow μ M (fun k ↦ (A k).indicator 1) ℓ) ((A ℓ).indicator 1) =
      (μ[|condLevelSet A ℓ]).real (A ℓ) := by
  rw [feynmanKacFlow_indicator_eq_cond hM hA_meas hA_nest hM_inv hpos, measureEval_apply,
    integral_indicator_one (hA_meas ℓ)]

/-- Exact multilevel Feynman–Kac telescoping identity on `mlipsActiveSet` recovering
$\int \mathbb{H}_{G_L}\,\mathrm{d}\mu$. -/
theorem sum_measureEval_feynmanKacUnnormFlow_mlmcLevelDiff_eq {μ : Measure P}
    [IsProbabilityMeasure μ] {G : P → ℝ} {GApprox : ℕ → P → ℝ}
    (hGApprox : ∀ k : ℕ, Measurable (GApprox k)) {CG α q : ℝ}
    (happrox : HasQoIApproxRate G GApprox CG α q) {M : ℕ → Kernel P P}
    (hM_inv : ∀ k : ℕ, M k ∘ₘ μ.restrict (mlipsActiveSet GApprox CG α q k) =
      μ.restrict (mlipsActiveSet GApprox CG α q k))
    (L : ℕ) :
    (∑ ℓ ∈ range (L + 1),
      measureEval
        (feynmanKacUnnormFlow μ M (fun k ↦ (mlipsActiveSet GApprox CG α q k).indicator 1) ℓ)
        (mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) ℓ)) =
      ∫ y, failureIndicator (GApprox L) y ∂μ := by
  let A : ℕ → Set P := mlipsActiveSet GApprox CG α q
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦ measurableSet_mlipsActiveSet (hGApprox k)
  have hA_nest : ∀ k : ℕ, A (k + 1) ⊆ A k := mlipsActiveSet_succ_subset happrox
  have hA_sub : ∀ k : ℕ,
      {y : P | |GApprox k y| ≤ CG * α ^ (q * (k : ℝ)) * (α ^ q + 1)} ⊆ A k :=
    activeBand_subset_mlipsActiveSet happrox
  rw [integral_failureIndicator_eq_sum_mlmcLevelDiff μ hGApprox L]
  refine sum_congr rfl fun ℓ _ ↦ ?_
  rw [measureEval_feynmanKacUnnormFlow_indicator_eq hA_meas hA_nest hM_inv ℓ,
    ← integral_mlmcLevelDiff_failureIndicator_eq_cond_mul_measureReal hGApprox happrox ℓ
      (fun p _ ↦ hA_meas p) (fun p _ ↦ hA_sub p)]

/-- Specialization of `sum_measureEval_feynmanKacUnnormFlow_mlmcLevelDiff_eq` to
`subsetAcceptRejectKernel` driven by $\mu$-reversible Markov proposals $\widetilde{M}_k$. -/
theorem sum_measureEval_feynmanKacUnnormFlow_subsetAcceptReject_mlmcLevelDiff_eq {μ : Measure P}
    [IsProbabilityMeasure μ] {G : P → ℝ} {GApprox : ℕ → P → ℝ}
    (hGApprox : ∀ k : ℕ, Measurable (GApprox k)) {CG α q : ℝ}
    (happrox : HasQoIApproxRate G GApprox CG α q) {Mtilde : ℕ → Kernel P P}
    [∀ k : ℕ, IsMarkovKernel (Mtilde k)] (hrev : ∀ k : ℕ, (Mtilde k).IsReversible μ) (L : ℕ) :
    (∑ ℓ ∈ range (L + 1),
      measureEval
        (feynmanKacUnnormFlow μ
          (fun k ↦ subsetAcceptRejectKernel (Mtilde k) (mlipsActiveSet GApprox CG α q k))
          (fun k ↦ (mlipsActiveSet GApprox CG α q k).indicator 1) ℓ)
        (mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) ℓ)) =
      ∫ y, failureIndicator (GApprox L) y ∂μ :=
  sum_measureEval_feynmanKacUnnormFlow_mlmcLevelDiff_eq hGApprox happrox
    (fun k ↦ invariant_subsetAcceptRejectKernel_restrict
      (measurableSet_mlipsActiveSet (hGApprox k)) (hrev k)) L

end SubsetAcceptReject

section TopologicalAccessibility

/-- Open-interior accessibility criterion: if $\widetilde{M}(x, \cdot)$ assigns positive measure to
every nonempty open subset of $\mathcal{P}$ and $A \subseteq S$ is measurable with nonempty
interior, then $\mathrm{subsetAcceptRejectKernel}\,\widetilde{M}\,S\,x\,A > 0$ for every $x \in S$.
-/
theorem subsetAcceptRejectKernel_pos_of_nonempty_interior {P : Type*} [TopologicalSpace P]
    [MeasurableSpace P] {Mtilde : Kernel P P} [IsSFiniteKernel Mtilde] {S A : Set P}
    (hS : MeasurableSet S) (hA : MeasurableSet A) (hAS : A ⊆ S) {x : P} (hx : x ∈ S)
    (hopen : ∀ U : Set P, IsOpen U → U.Nonempty → 0 < Mtilde x U)
    (hint : (interior A).Nonempty) : 0 < subsetAcceptRejectKernel Mtilde S x A :=
  subsetAcceptRejectKernel_pos_of_mem_of_pos hS hA hAS hx
    (lt_of_lt_of_le (hopen (interior A) isOpen_interior hint) (measure_mono interior_subset))

end TopologicalAccessibility

/-! ### Conditional-measure invariance counterexample on `Set.Icc (-1 : ℝ) 1` -/

section Counterexample

private lemma symmetricUnitIntervalMeasure_abs_le {r : ℝ} (hr1 : r ≤ 1) :
    symmetricUnitIntervalMeasure {y : Set.Icc (-1 : ℝ) 1 | |y.1| ≤ r} = ENNReal.ofReal r := by
  rw [symmetricUnitIntervalMeasure_def, smul_apply, smul_eq_mul]
  have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  rw [hemb.comap_apply]
  have himg : (Subtype.val '' {y : Set.Icc (-1 : ℝ) 1 | |y.1| ≤ r}) = Set.Icc (-r) r := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact abs_le.mp hy
    · rintro ⟨hx1, hx2⟩; exact ⟨⟨x, by linarith, by linarith⟩, abs_le.mpr ⟨hx1, hx2⟩, rfl⟩
  have hsub : Set.Icc (-r) r ⊆ Set.Icc (-1 : ℝ) 1 :=
    fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [himg, Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left hsub,
    Real.volume_Icc, show r - -r = 2 * r by ring, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat, ENNReal.inv_mul_cancel_left (by norm_num) (by norm_num)]

/-- Concrete verification on `Set.Icc (-1 : ℝ) 1` equipped with
`symmetricUnitIntervalMeasure` ($G(y) = G_\ell(y) = y$, $\alpha = 1/2$,
$q = 1$, $C_G = 1/12$, so $A_0 = [-1/4, 1/4]$ and $A_1 = [-1/8, 1/8]$, with $\mu$-reversible
proposal $\widetilde{M} = \mathrm{const}(\mu)$): `M₀ := subsetAcceptRejectKernel Mtilde (A 0)`
preserves both $\mu$ and $\mu[|A_0]$, whereas neither $\widetilde{M}$ nor $M_0$ leaves $\mu[|A_1]$
invariant. -/
theorem symmetricUnitInterval_subsetAcceptReject_invariance_counterexample :
    let P := Set.Icc (-1 : ℝ) 1
    let μ := symmetricUnitIntervalMeasure
    let G : P → ℝ := Subtype.val
    let GApprox : ℕ → P → ℝ := fun _ y ↦ y.1
    let A : ℕ → Set P := mlipsActiveSet GApprox (1 / 12) (1 / 2) 1
    let Mtilde : Kernel P P := Kernel.const P μ
    let M0 : Kernel P P := subsetAcceptRejectKernel Mtilde (A 0)
    Continuous G ∧ (∀ ℓ : ℕ, Measurable (GApprox ℓ)) ∧
      HasQoIApproxRate G GApprox (1 / 12) (1 / 2) 1 ∧
      HasThresholdRegularity μ G 1 (1 / 12) ∧ Mtilde.IsReversible μ ∧
      Kernel.Invariant M0 μ ∧ Kernel.Invariant M0 (μ[|A 0]) ∧
      ¬ Kernel.Invariant Mtilde (μ[|A 0]) ∧ ¬ Kernel.Invariant Mtilde (μ[|A 1]) ∧
      ¬ Kernel.Invariant M0 (μ[|A 1]) := by
  dsimp only
  let P := Set.Icc (-1 : ℝ) 1; let μ := symmetricUnitIntervalMeasure
  let G : P → ℝ := Subtype.val; let GApprox : ℕ → P → ℝ := fun _ y ↦ y.1
  let A : ℕ → Set P := mlipsActiveSet GApprox (1 / 12) (1 / 2) 1
  let Mtilde : Kernel P P := Kernel.const P μ
  let M0 : Kernel P P := subsetAcceptRejectKernel Mtilde (A 0)
  have happrox : HasQoIApproxRate G GApprox (1 / 12) (1 / 2) 1 := by
    rw [hasQoIApproxRate_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun ℓ y ↦ ?_⟩
    simp only [G, GApprox, sub_self, abs_zero]; positivity
  have hreg : HasThresholdRegularity μ G 1 (1 / 12) := by
    rw [hasThresholdRegularity_iff]
    refine ⟨zero_lt_one, by norm_num, 1, zero_lt_one, fun ε hε0 hε1 ↦ ?_⟩
    have hsub : {y : P | G y ∈ Set.Ioo (-ε) ε} ⊆ {y : P | |y.1| ≤ ε} :=
      fun _ hy ↦ abs_le.mpr ⟨hy.1.le, hy.2.le⟩
    calc μ.real {y : P | G y ∈ Set.Ioo (-ε) ε}
        ≤ μ.real {y : P | |y.1| ≤ ε} :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
      _ = 1 * ε := by
          rw [one_mul, Measure.real]
          dsimp only [μ]
          rw [symmetricUnitIntervalMeasure_abs_le hε1.le, ENNReal.toReal_ofReal hε0.le]
  have hrev : Mtilde.IsReversible μ := fun _ _ _ _ ↦ by simp [Mtilde, mul_comm]
  have hA0_meas : MeasurableSet (A 0) := measurableSet_mlipsActiveSet measurable_subtype_coe
  have hA1_meas : MeasurableSet (A 1) := measurableSet_mlipsActiveSet measurable_subtype_coe
  have hA0_eq : A 0 = {y : P | |y.1| ≤ 1 / 4} := by
    change mlipsActiveSet GApprox (1 / 12) (1 / 2) 1 0 = _
    rw [mlipsActiveSet_eq_closed_band GApprox (1 / 12) (by norm_num) (by norm_num) (by norm_num) 0]
    norm_num [GApprox]
  have hA1_eq : A 1 = {y : P | |y.1| ≤ 1 / 8} := by
    change mlipsActiveSet GApprox (1 / 12) (1 / 2) 1 1 = _
    rw [mlipsActiveSet_eq_closed_band GApprox (1 / 12) (by norm_num) (by norm_num) (by norm_num) 1]
    norm_num [GApprox]
  have hμA0 : μ (A 0) = ENNReal.ofReal (1 / 4) :=
    hA0_eq ▸ symmetricUnitIntervalMeasure_abs_le (by norm_num)
  have hμA1 : μ (A 1) = ENNReal.ofReal (1 / 8) :=
    hA1_eq ▸ symmetricUnitIntervalMeasure_abs_le (by norm_num)
  have hμA1_ne : μ (A 1) ≠ 0 := by rw [hμA1]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hcond1_self : (μ[|A 1]) (A 1) = 1 := cond_apply_self hμA1_ne (measure_ne_top μ _)
  have hnot_Mtilde : ∀ {S : Set P} {r : ℝ}, MeasurableSet S → μ S = ENNReal.ofReal r →
      0 < r → r < 1 → ¬ Kernel.Invariant Mtilde (μ[|S]) := by
    intro S r hS_m hμS hr0 hr1 hinv
    have hS_ne : μ S ≠ 0 := by rw [hμS]; exact (ENNReal.ofReal_pos.mpr hr0).ne'
    have : IsProbabilityMeasure (μ[|S]) := cond_isProbabilityMeasure hS_ne
    have heval := congrArg (fun ν : Measure P ↦ ν S) hinv.def
    rw [Measure.bind_apply hS_m Mtilde.aemeasurable, cond_apply_self hS_ne (measure_ne_top μ _)]
      at heval
    simp only [Mtilde, Kernel.const_apply, MeasureTheory.lintegral_const, measure_univ, mul_one,
      hμS] at heval
    have hlt : ENNReal.ofReal r < (1 : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hr1
    exact hlt.ne heval
  have hnot_M0_A1 : ¬ Kernel.Invariant M0 (μ[|A 1]) := by
    intro hinv
    have hsub10 : A 1 ⊆ A 0 := mlipsActiveSet_succ_subset happrox 0
    have heval := congrArg (fun ν : Measure P ↦ ν (A 1)) hinv.def
    rw [Measure.bind_apply hA1_meas M0.aemeasurable, hcond1_self] at heval
    have hae : ∀ᵐ x ∂(μ[|A 1]), M0 x (A 1) = ENNReal.ofReal (7 / 8) := by
      filter_upwards [ae_cond_mem hA1_meas] with x hx1
      rw [subsetAcceptRejectKernel_of_mem Mtilde hA0_meas (hsub10 hx1), add_apply,
        Measure.restrict_apply hA1_meas, inter_eq_self_of_subset_left hsub10, smul_apply,
        Measure.dirac_apply' x hA1_meas, indicator_of_mem hx1, Pi.one_apply, smul_eq_mul, mul_one]
      simp only [Mtilde, Kernel.const_apply]
      rw [measure_compl hA0_meas (measure_ne_top μ _), measure_univ, hμA1, hμA0,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [lintegral_congr_ae hae, MeasureTheory.lintegral_const,
      (cond_isProbabilityMeasure hμA1_ne).measure_univ, mul_one] at heval
    have hlt : ENNReal.ofReal (7 / 8) < (1 : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    exact hlt.ne heval
  exact ⟨continuous_subtype_val, fun _ ↦ measurable_subtype_coe, happrox, hreg, hrev,
    invariant_subsetAcceptRejectKernel hA0_meas hrev,
    invariant_subsetAcceptRejectKernel_cond hA0_meas hrev,
    hnot_Mtilde hA0_meas hμA0 (by norm_num) (by norm_num),
    hnot_Mtilde hA1_meas hμA1 (by norm_num) (by norm_num), hnot_M0_A1⟩

end Counterexample

end Papers.arxiv_2608_27275
