module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesc Molina, Albert Guillen i Fabregas,
   "Mismatch Capacity under Stochastic Decoding", arXiv:2604.17964 (v1),
   https://arxiv.org/abs/2604.17964. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_17964.Defs

/-!
# Information-Spectrum Limits, Operational Capacities, and Uniform Integrability

Formalizes tail probabilities, information-spectrum limits in probability (Definition 4
and Han's `limsup` repair), spectral matched and
mismatched information rates, operational channel and mismatch capacities, strong converse and
`\varepsilon`-mismatch capacity definitions, and PMF-sequence
uniform integrability from Sections 2–3 of Molina and Guillén i Fàbregas,
*Mismatch Capacity under Stochastic Decoding* (`arXiv:2604.17964v1`).

## Main declarations

- `Papers.arxiv_2604_17964.probLe`, `Papers.arxiv_2604_17964.probGe`,
  `Papers.arxiv_2604_17964.probGt`, `Papers.arxiv_2604_17964.probLt`,
  `Papers.arxiv_2604_17964.toReal_toOuterMeasure_mono`,
  `Papers.arxiv_2604_17964.toReal_toOuterMeasure_union_le`,
  `Papers.arxiv_2604_17964.markov_pmf_le`.
- `Papers.arxiv_2604_17964.pliminf`, `Papers.arxiv_2604_17964.plimsup`,
  `Papers.arxiv_2604_17964.plimsupHan`, `Papers.arxiv_2604_17964.epsPliminf`.
- `Papers.arxiv_2604_17964.spectralInfInfoRate`,
  `Papers.arxiv_2604_17964.spectralSupInfoRate`,
  `Papers.arxiv_2604_17964.spectralSupInfoRateHan`,
  `Papers.arxiv_2604_17964.spectralInfMismatchRate`,
  `Papers.arxiv_2604_17964.spectralSupMismatchRate`,
  `Papers.arxiv_2604_17964.spectralSupMismatchRateHan`,
  `Papers.arxiv_2604_17964.epsSpectralInfMismatchRate`.
- `Papers.arxiv_2604_17964.IsStochAchievableRate`, `Papers.arxiv_2604_17964.mismatchCapacity`,
  `Papers.arxiv_2604_17964.isStochAchievableRate_iff_injective`,
  `Papers.arxiv_2604_17964.IsDetAchievableRate`, `Papers.arxiv_2604_17964.channelCapacity`,
  `Papers.arxiv_2604_17964.IsEpsStochAchievableRate`,
  `Papers.arxiv_2604_17964.epsMismatchCapacity`,
  `Papers.arxiv_2604_17964.HasStrongConverse`.
- `Papers.arxiv_2604_17964.IsPMFSeqUniformIntegrable`,
  `Papers.arxiv_2604_17964.IsNormMismatchUI`.

## Source correspondence

In `TIT_vsub.tex`:
- Definition 4, Eq. (7): `pliminf`, `plimsup`
  (literal `liminf` text), `plimsupHan` (Han's `limsup` repair).
- Definition 5, Definition 6: `IsDetAchievableRate`, `channelCapacity`,
  `IsStochAchievableRate`, `isStochAchievableRate_iff_injective`, `mismatchCapacity`.
- Eqs. (12)–(13):
  `spectralInfMismatchRate`, `spectralSupMismatchRate`, `spectralSupMismatchRateHan`.
- Section 3 Obs. 3–4: `HasStrongConverse`, `epsPliminf`, `epsSpectralInfMismatchRate`,
  `IsEpsStochAchievableRate`, `epsMismatchCapacity`.

## Formalization Notes

- Definition 4 literally writes
  `\liminf_{n\to\infty} \Pr[X_n \ge \alpha] = 0` instead of
  `\limsup_{n\to\infty} \Pr[X_n \ge \alpha] = 0`; `plimsup` preserves the literal text, while
  `plimsupHan` formalizes Han's standard `\limsup` operator needed for the strong converse in
  Section 3 Observation 3.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2604_17964

/-! ### Tail probabilities and Markov inequality on `PMF` -/

section TailProbabilities

variable {α : Type*}

/-- Probability `Pr_μ[f ≤ r]` for an `EReal`-valued random variable under `μ : PMF α`. -/
@[nolint defsWithUnderscore]
def probLe (μ : PMF α) (f : α → EReal) (r : ℝ) : ℝ :=
  (μ.toOuterMeasure {x | f x ≤ (r : EReal)}).toReal

/-- Definitional unfolding of `probLe`. -/
theorem probLe_def (μ : PMF α) (f : α → EReal) (r : ℝ) :
    probLe μ f r = (μ.toOuterMeasure {x | f x ≤ (r : EReal)}).toReal := by rfl

/-- Probability `Pr_μ[r ≤ f]` for an `EReal`-valued random variable under `μ : PMF α`. -/
@[nolint defsWithUnderscore]
def probGe (μ : PMF α) (f : α → EReal) (r : ℝ) : ℝ :=
  (μ.toOuterMeasure {x | (r : EReal) ≤ f x}).toReal

/-- Definitional unfolding of `probGe`. -/
theorem probGe_def (μ : PMF α) (f : α → EReal) (r : ℝ) :
    probGe μ f r = (μ.toOuterMeasure {x | (r : EReal) ≤ f x}).toReal := by rfl

/-- Probability `Pr_μ[r < f]` for an `EReal`-valued random variable under `μ : PMF α`. -/
@[nolint defsWithUnderscore]
def probGt (μ : PMF α) (f : α → EReal) (r : ℝ) : ℝ :=
  (μ.toOuterMeasure {x | (r : EReal) < f x}).toReal

/-- Definitional unfolding of `probGt`. -/
theorem probGt_def (μ : PMF α) (f : α → EReal) (r : ℝ) :
    probGt μ f r = (μ.toOuterMeasure {x | (r : EReal) < f x}).toReal := by rfl

/-- Probability `Pr_μ[f < r]` for an `EReal`-valued random variable under `μ : PMF α`. -/
@[nolint defsWithUnderscore]
def probLt (μ : PMF α) (f : α → EReal) (r : ℝ) : ℝ :=
  (μ.toOuterMeasure {x | f x < (r : EReal)}).toReal

/-- Definitional unfolding of `probLt`. -/
theorem probLt_def (μ : PMF α) (f : α → EReal) (r : ℝ) :
    probLt μ f r = (μ.toOuterMeasure {x | f x < (r : EReal)}).toReal := by rfl

private lemma pmf_toOuterMeasure_univ (μ : PMF α) : μ.toOuterMeasure Set.univ = 1 := by
  rw [PMF.toOuterMeasure_apply]
  simp [μ.tsum_coe]

private lemma pmf_toOuterMeasure_le_one (μ : PMF α) (s : Set α) : μ.toOuterMeasure s ≤ 1 :=
  (μ.toOuterMeasure.mono (Set.subset_univ s)).trans_eq (pmf_toOuterMeasure_univ μ)

private lemma pmf_toOuterMeasure_ne_top (μ : PMF α) (s : Set α) : μ.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one μ s)

/-- `0 ≤ probLe μ f r`. -/
theorem probLe_nonneg (μ : PMF α) (f : α → EReal) (r : ℝ) : 0 ≤ probLe μ f r :=
  ENNReal.toReal_nonneg

/-- `probLe μ f r ≤ 1`. -/
theorem probLe_le_one (μ : PMF α) (f : α → EReal) (r : ℝ) : probLe μ f r ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using pmf_toOuterMeasure_le_one μ _)

/-- `0 ≤ probGe μ f r`. -/
theorem probGe_nonneg (μ : PMF α) (f : α → EReal) (r : ℝ) : 0 ≤ probGe μ f r :=
  ENNReal.toReal_nonneg

/-- `probGe μ f r ≤ 1`. -/
theorem probGe_le_one (μ : PMF α) (f : α → EReal) (r : ℝ) : probGe μ f r ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using pmf_toOuterMeasure_le_one μ _)

/-- `0 ≤ probGt μ f r`. -/
theorem probGt_nonneg (μ : PMF α) (f : α → EReal) (r : ℝ) : 0 ≤ probGt μ f r :=
  ENNReal.toReal_nonneg

/-- `probGt μ f r ≤ 1`. -/
theorem probGt_le_one (μ : PMF α) (f : α → EReal) (r : ℝ) : probGt μ f r ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using pmf_toOuterMeasure_le_one μ _)

/-- `0 ≤ probLt μ f r`. -/
theorem probLt_nonneg (μ : PMF α) (f : α → EReal) (r : ℝ) : 0 ≤ probLt μ f r :=
  ENNReal.toReal_nonneg

/-- `probLt μ f r ≤ 1`. -/
theorem probLt_le_one (μ : PMF α) (f : α → EReal) (r : ℝ) : probLt μ f r ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using pmf_toOuterMeasure_le_one μ _)

/-- `probLe μ f r + probGt μ f r = 1`. -/
theorem probLe_add_probGt (μ : PMF α) (f : α → EReal) (r : ℝ) :
    probLe μ f r + probGt μ f r = 1 := by
  rw [probLe_def, probGt_def,
    ← ENNReal.toReal_add (pmf_toOuterMeasure_ne_top μ _) (pmf_toOuterMeasure_ne_top μ _),
    PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
  have hpt : ∀ x : α,
      {x | f x ≤ (r : EReal)}.indicator (⇑μ) x +
        {x | (r : EReal) < f x}.indicator (⇑μ) x = μ x := fun x ↦ by
    by_cases hx : f x ≤ (r : EReal)
    · have hx' : ¬ (r : EReal) < f x := not_lt.mpr hx
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, hx']
    · have hx' : (r : EReal) < f x := lt_of_not_ge hx
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, hx']
  simp_rw [hpt, μ.tsum_coe, ENNReal.toReal_one]

/-- `probLt μ f r + probGe μ f r = 1`. -/
theorem probLt_add_probGe (μ : PMF α) (f : α → EReal) (r : ℝ) :
    probLt μ f r + probGe μ f r = 1 := by
  rw [probLt_def, probGe_def,
    ← ENNReal.toReal_add (pmf_toOuterMeasure_ne_top μ _) (pmf_toOuterMeasure_ne_top μ _),
    PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
  have hpt : ∀ x : α,
      {x | f x < (r : EReal)}.indicator (⇑μ) x +
        {x | (r : EReal) ≤ f x}.indicator (⇑μ) x = μ x := fun x ↦ by
    by_cases hx : f x < (r : EReal)
    · have hx' : ¬ (r : EReal) ≤ f x := not_le.mpr hx
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, hx']
    · have hx' : (r : EReal) ≤ f x := le_of_not_gt hx
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, hx']
  simp_rw [hpt, μ.tsum_coe, ENNReal.toReal_one]

/-- `probLe μ f r = 1 - probGt μ f r`. -/
theorem probLe_eq_one_sub_probGt (μ : PMF α) (f : α → EReal) (r : ℝ) :
    probLe μ f r = 1 - probGt μ f r := by
  linarith [probLe_add_probGt μ f r]

/-- `probGt μ f r = 1 - probLe μ f r`. -/
theorem probGt_eq_one_sub_probLe (μ : PMF α) (f : α → EReal) (r : ℝ) :
    probGt μ f r = 1 - probLe μ f r := by
  linarith [probLe_add_probGt μ f r]

/-- `probLe μ f` is monotone non-decreasing in the threshold `r`. -/
theorem probLe_mono {μ : PMF α} {f : α → EReal} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    probLe μ f r₁ ≤ probLe μ f r₂ := by
  refine ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top μ _) (μ.toOuterMeasure.mono fun x hx ↦ ?_)
  exact le_trans hx (EReal.coe_le_coe_iff.mpr h)

/-- `probGe μ f` is antitone in the threshold `r`. -/
theorem probGe_anti {μ : PMF α} {f : α → EReal} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    probGe μ f r₂ ≤ probGe μ f r₁ := by
  refine ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top μ _) (μ.toOuterMeasure.mono fun x hx ↦ ?_)
  exact le_trans (EReal.coe_le_coe_iff.mpr h) hx

/-- `probGt μ f r ≤ probGe μ f r`. -/
theorem probGt_le_probGe (μ : PMF α) (f : α → EReal) (r : ℝ) :
    probGt μ f r ≤ probGe μ f r :=
  ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top μ _)
    (μ.toOuterMeasure.mono fun _ hx ↦ le_of_lt (Set.mem_ofPred_eq.mp hx))

/-- If `r₁ < r₂`, then `1 ≤ probLe μ f r₂ + probGe μ f r₁`. -/
theorem probLe_add_probGe_ge_one {μ : PMF α} {f : α → EReal} {r₁ r₂ : ℝ} (h : r₁ < r₂) :
    1 ≤ probLe μ f r₂ + probGe μ f r₁ := by
  have hsub : {x | (r₂ : EReal) < f x} ⊆ {x | (r₁ : EReal) ≤ f x} := fun x hx ↦
    le_of_lt (lt_trans (EReal.coe_lt_coe_iff.mpr h) hx)
  have hle : probGt μ f r₂ ≤ probGe μ f r₁ :=
    ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top μ _) (μ.toOuterMeasure.mono hsub)
  linarith [probLe_add_probGt μ f r₂]

/-- Antitonicity of `probLe` under pointwise function dominance. -/
theorem probLe_mono_fun {μ : PMF α} {f g : α → EReal} (h : ∀ x, f x ≤ g x) (r : ℝ) :
    probLe μ g r ≤ probLe μ f r :=
  ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top μ _)
    (μ.toOuterMeasure.mono fun x hx ↦ le_trans (h x) hx)

/-- Monotonicity of `probGe` under pointwise function dominance. -/
theorem probGe_mono_fun {μ : PMF α} {f g : α → EReal} (h : ∀ x, f x ≤ g x) (r : ℝ) :
    probGe μ f r ≤ probGe μ g r :=
  ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top μ _)
    (μ.toOuterMeasure.mono fun x hx ↦ le_trans hx (h x))

/-- Subset monotonicity for `PMF.toOuterMeasure.toReal`. -/
theorem toReal_toOuterMeasure_mono {μ : PMF α} {s t : Set α} (hst : s ⊆ t) :
    (μ.toOuterMeasure s).toReal ≤ (μ.toOuterMeasure t).toReal :=
  ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top μ t) (μ.toOuterMeasure.mono hst)

/-- Union bound for `PMF.toOuterMeasure.toReal`. -/
theorem toReal_toOuterMeasure_union_le (μ : PMF α) (s t : Set α) :
    (μ.toOuterMeasure (s ∪ t)).toReal ≤
      (μ.toOuterMeasure s).toReal + (μ.toOuterMeasure t).toReal := by
  have hu : μ.toOuterMeasure (s ∪ t) ≤ μ.toOuterMeasure s + μ.toOuterMeasure t := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
    refine tsum_le_tsum fun x ↦ ?_
    by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;> simp [hxs, hxt]
  calc (μ.toOuterMeasure (s ∪ t)).toReal
      ≤ (μ.toOuterMeasure s + μ.toOuterMeasure t).toReal :=
        ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨pmf_toOuterMeasure_ne_top μ s, pmf_toOuterMeasure_ne_top μ t⟩) hu
    _ = (μ.toOuterMeasure s).toReal + (μ.toOuterMeasure t).toReal :=
        ENNReal.toReal_add (pmf_toOuterMeasure_ne_top μ s) (pmf_toOuterMeasure_ne_top μ t)

/-- Markov's inequality on `PMF α` for `ℝ≥0∞`-valued functions. -/
theorem markov_pmf_le (μ : PMF α) (g : α → ℝ≥0∞) (c : ℝ≥0∞) :
    c * μ.toOuterMeasure {x | c ≤ g x} ≤ ∑' x : α, μ x * g x := by
  rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x ↦ ?_
  by_cases hx : c ≤ g x
  · simp only [Set.mem_ofPred_eq, hx, Set.indicator_of_mem]
    rw [mul_comm c (μ x)]
    exact mul_le_mul_of_nonneg_left hx zero_le
  · simp [hx, Set.indicator_of_notMem]

/-- Real-valued Markov bound on `PMF α` when `c > 0` and `c ≠ ⊤`. -/
theorem toReal_toOuterMeasure_ge_le_of_markov (μ : PMF α) (g : α → ℝ≥0∞) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) {B : ℝ≥0∞} (hB : (∑' x : α, μ x * g x) ≤ B)
    (hBtop : B ≠ ⊤) :
    (μ.toOuterMeasure {x | c ≤ g x}).toReal ≤ (B / c).toReal := by
  have hmul : μ.toOuterMeasure {x | c ≤ g x} ≤ B / c :=
    ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hctop) |>.mpr
      (by simpa [mul_comm] using (markov_pmf_le μ g c).trans hB)
  exact ENNReal.toReal_mono (ENNReal.div_ne_top hBtop hc0) hmul

end TailProbabilities

/-! ### Information-spectrum operators `pliminf`, `plimsup`, `plimsupHan`, and `epsPliminf` -/

section InformationSpectrumLimits

private lemma isBoundedUnder_le_of_le {u : ℕ → ℝ} {C : ℝ} (hC : ∀ n, u n ≤ C) :
    IsBoundedUnder (· ≤ ·) atTop u :=
  ⟨C, Eventually.of_forall (f := atTop) hC⟩

private lemma isBoundedUnder_ge_of_le {u : ℕ → ℝ} {c : ℝ} (hc : ∀ n, c ≤ u n) :
    IsBoundedUnder (· ≥ ·) atTop u :=
  ⟨c, Eventually.of_forall (f := atTop) hc⟩

/-- For a bounded non-negative sequence `u : ℕ → ℝ`,
`limsup u atTop = 0 ↔ Tendsto u atTop (𝓝 0)`. -/
theorem limsup_eq_zero_iff_tendsto_of_nonneg {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n) {C : ℝ}
    (hC : ∀ n, u n ≤ C) :
    Filter.limsup u atTop = 0 ↔ Tendsto u atTop (𝓝 0) := by
  have hle : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_le_of_le hC
  have hge : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_ge_of_le h0
  constructor
  · intro hsup
    have hinf0 : 0 ≤ Filter.liminf u atTop :=
      Filter.le_liminf_of_le hle.isCoboundedUnder_ge (Eventually.of_forall (f := atTop) h0)
    exact tendsto_of_le_liminf_of_limsup_le hinf0 hsup.le hle hge
  · exact Filter.Tendsto.limsup_eq

/-- For a bounded non-negative sequence, `0 ≤ limsup u atTop`. -/
theorem limsup_nonneg_of_nonneg {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n) {C : ℝ} (hC : ∀ n, u n ≤ C) :
    0 ≤ Filter.limsup u atTop := by
  have hle : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_le_of_le hC
  have hge : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_ge_of_le h0
  exact le_trans
    (Filter.le_liminf_of_le hle.isCoboundedUnder_ge (Eventually.of_forall (f := atTop) h0))
    (Filter.liminf_le_limsup hle hge)

/-- If a bounded sequence satisfies `c < limsup u atTop`, then `∃ᶠ n, c ≤ u n`. -/
theorem frequently_le_of_lt_limsup {u : ℕ → ℝ} {c₀ : ℝ} (hc₀ : ∀ n, c₀ ≤ u n)
    {c : ℝ} (hc : c < Filter.limsup u atTop) :
    ∃ᶠ n in atTop, c ≤ u n := by
  have hge : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_ge_of_le hc₀
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  have hsup_le : Filter.limsup u atTop ≤ c :=
    Filter.limsup_le_of_le hge.isCoboundedUnder_le (hnot.mono fun _ hn ↦ le_of_not_ge hn)
  exact not_lt_of_ge hsup_le hc

/-- Limit inferior in probability `\pliminf X_n`. -/
@[nolint defsWithUnderscore]
def pliminf {Ω : ℕ → Type*} (μ : ∀ n, PMF (Ω n)) (X : ∀ n, Ω n → EReal) : EReal :=
  sSup ((fun α : ℝ ↦ (α : EReal)) ''
    {α : ℝ | Filter.limsup (fun n ↦ probLe (μ n) (X n) α) atTop = 0})

/-- Definitional unfolding of `pliminf`. -/
theorem pliminf_def {Ω : ℕ → Type*} (μ : ∀ n, PMF (Ω n)) (X : ∀ n, Ω n → EReal) :
    pliminf μ X = sSup ((fun α : ℝ ↦ (α : EReal)) ''
      {α : ℝ | Filter.limsup (fun n ↦ probLe (μ n) (X n) α) atTop = 0}) := by rfl

/-- Literal paper `\plimsup X_n` using `\liminf`. -/
@[nolint defsWithUnderscore]
def plimsup {Ω : ℕ → Type*} (μ : ∀ n, PMF (Ω n)) (X : ∀ n, Ω n → EReal) : EReal :=
  sInf ((fun α : ℝ ↦ (α : EReal)) ''
    {α : ℝ | Filter.liminf (fun n ↦ probGe (μ n) (X n) α) atTop = 0})

/-- Definitional unfolding of `plimsup`. -/
theorem plimsup_def {Ω : ℕ → Type*} (μ : ∀ n, PMF (Ω n)) (X : ∀ n, Ω n → EReal) :
    plimsup μ X = sInf ((fun α : ℝ ↦ (α : EReal)) ''
      {α : ℝ | Filter.liminf (fun n ↦ probGe (μ n) (X n) α) atTop = 0}) := by rfl

/-- Han's standard limit superior in probability using `\limsup` (`\cite[pp. 14]{HanInfoSpec}`). -/
@[nolint defsWithUnderscore]
def plimsupHan {Ω : ℕ → Type*} (μ : ∀ n, PMF (Ω n)) (X : ∀ n, Ω n → EReal) : EReal :=
  sInf ((fun α : ℝ ↦ (α : EReal)) ''
    {α : ℝ | Filter.limsup (fun n ↦ probGe (μ n) (X n) α) atTop = 0})

/-- Definitional unfolding of `plimsupHan`. -/
theorem plimsupHan_def {Ω : ℕ → Type*} (μ : ∀ n, PMF (Ω n)) (X : ∀ n, Ω n → EReal) :
    plimsupHan μ X = sInf ((fun α : ℝ ↦ (α : EReal)) ''
      {α : ℝ | Filter.limsup (fun n ↦ probGe (μ n) (X n) α) atTop = 0}) := by rfl

/-- `\varepsilon`-limit inferior in probability (`\pliminf` with asymptotic tail threshold
`\varepsilon`). -/
@[nolint defsWithUnderscore]
def epsPliminf (ε : ℝ) {Ω : ℕ → Type*} (μ : ∀ n, PMF (Ω n)) (X : ∀ n, Ω n → EReal) : EReal :=
  sSup ((fun α : ℝ ↦ (α : EReal)) ''
    {α : ℝ | Filter.limsup (fun n ↦ probLe (μ n) (X n) α) atTop ≤ ε})

/-- Definitional unfolding of `epsPliminf`. -/
theorem epsPliminf_def (ε : ℝ) {Ω : ℕ → Type*} (μ : ∀ n, PMF (Ω n)) (X : ∀ n, Ω n → EReal) :
    epsPliminf ε μ X = sSup ((fun α : ℝ ↦ (α : EReal)) ''
      {α : ℝ | Filter.limsup (fun n ↦ probLe (μ n) (X n) α) atTop ≤ ε}) := by rfl

section
variable {Ω : ℕ → Type*} (μ : ∀ n, PMF (Ω n)) (X : ∀ n, Ω n → EReal)

/-- At `ε = 0`, `epsPliminf` reduces to `pliminf`. -/
@[simp] theorem epsPliminf_zero : epsPliminf 0 μ X = pliminf μ X := by
  rw [epsPliminf_def, pliminf_def]
  congr 1; ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine exists_congr fun α ↦ and_congr_left fun _ ↦ ?_
  have hge := limsup_nonneg_of_nonneg (fun n ↦ probLe_nonneg (μ n) (X n) α)
    (fun n ↦ probLe_le_one (μ n) (X n) α)
  exact ⟨fun h ↦ le_antisymm h hge, fun h ↦ h.le⟩

/-- `pliminf ≤ epsPliminf ε` for any `0 ≤ ε`. -/
theorem pliminf_le_epsPliminf {ε : ℝ} (hε : 0 ≤ ε) : pliminf μ X ≤ epsPliminf ε μ X := by
  rw [pliminf_def, epsPliminf_def]
  refine sSup_le_sSup ?_
  rintro x ⟨α, hα, rfl⟩
  exact ⟨α, hα.le.trans hε, rfl⟩

/-- If `Tendsto (probLe (μ n) (X n) α) atTop (𝓝 0)`, then `(α : EReal) ≤ pliminf μ X`. -/
theorem coe_le_pliminf_of_tendsto {α : ℝ}
    (h : Tendsto (fun n ↦ probLe (μ n) (X n) α) atTop (𝓝 0)) :
    (α : EReal) ≤ pliminf μ X := by
  rw [pliminf_def]
  refine le_sSup ⟨α, ?_, rfl⟩
  exact (limsup_eq_zero_iff_tendsto_of_nonneg (fun n ↦ probLe_nonneg (μ n) (X n) α)
    (fun n ↦ probLe_le_one (μ n) (X n) α)).mpr h

/-- If `(r : EReal) < pliminf μ X`, then `probLe (μ n) (X n) r → 0`. -/
theorem tendsto_probLe_zero_of_coe_lt_pliminf {r : ℝ} (hr : (r : EReal) < pliminf μ X) :
    Tendsto (fun n ↦ probLe (μ n) (X n) r) atTop (𝓝 0) := by
  rw [pliminf_def, lt_sSup_iff] at hr
  rcases hr with ⟨x, ⟨α, hα, rfl⟩, hrx⟩
  have hlt : r < α := EReal.coe_lt_coe_iff.mp hrx
  have ht : Tendsto (fun n ↦ probLe (μ n) (X n) α) atTop (𝓝 0) :=
    (limsup_eq_zero_iff_tendsto_of_nonneg (fun n ↦ probLe_nonneg (μ n) (X n) α)
      (fun n ↦ probLe_le_one (μ n) (X n) α)).mp hα
  exact squeeze_zero (fun n ↦ probLe_nonneg (μ n) (X n) r)
    (fun n ↦ probLe_mono hlt.le) ht

/-- Characterization of `(r : EReal) < pliminf μ X`. -/
theorem coe_lt_pliminf_iff {r : ℝ} :
    (r : EReal) < pliminf μ X ↔
      ∃ α : ℝ, r < α ∧ Tendsto (fun n ↦ probLe (μ n) (X n) α) atTop (𝓝 0) := by
  constructor
  · intro hr
    obtain ⟨y, hry, hy⟩ := EReal.exists_between_coe_real hr
    exact ⟨y, EReal.coe_lt_coe_iff.mp hry, tendsto_probLe_zero_of_coe_lt_pliminf μ X hy⟩
  · rintro ⟨α, hlt, ht⟩
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt) (coe_le_pliminf_of_tendsto μ X ht)

/-- If `pliminf μ X < (r : EReal)`, then `∃ δ > 0, ∃ᶠ n, δ ≤ probLe (μ n) (X n) r`. -/
theorem frequently_probLe_pos_of_pliminf_lt_coe {r : ℝ} (hr : pliminf μ X < (r : EReal)) :
    ∃ δ > 0, ∃ᶠ n in atTop, δ ≤ probLe (μ n) (X n) r := by
  have hne : Filter.limsup (fun n ↦ probLe (μ n) (X n) r) atTop ≠ 0 := by
    intro h0
    have hle : (r : EReal) ≤ pliminf μ X := by
      rw [pliminf_def]
      exact le_sSup ⟨r, h0, rfl⟩
    exact not_lt_of_ge hle hr
  have hpos : 0 < Filter.limsup (fun n ↦ probLe (μ n) (X n) r) atTop :=
    lt_of_le_of_ne (limsup_nonneg_of_nonneg (fun n ↦ probLe_nonneg (μ n) (X n) r)
      (fun n ↦ probLe_le_one (μ n) (X n) r)) hne.symm
  refine ⟨Filter.limsup (fun n ↦ probLe (μ n) (X n) r) atTop / 2, half_pos hpos, ?_⟩
  exact frequently_le_of_lt_limsup (fun n ↦ probLe_nonneg (μ n) (X n) r) (half_lt_self hpos)

/-- If `Tendsto (probGe (μ n) (X n) α) atTop (𝓝 0)`, then `plimsupHan μ X ≤ (α : EReal)`. -/
theorem plimsupHan_le_coe_of_tendsto {α : ℝ}
    (h : Tendsto (fun n ↦ probGe (μ n) (X n) α) atTop (𝓝 0)) :
    plimsupHan μ X ≤ (α : EReal) := by
  rw [plimsupHan_def]
  refine sInf_le ⟨α, ?_, rfl⟩
  exact (limsup_eq_zero_iff_tendsto_of_nonneg (fun n ↦ probGe_nonneg (μ n) (X n) α)
    (fun n ↦ probGe_le_one (μ n) (X n) α)).mpr h

/-- If `plimsupHan μ X < (r : EReal)`, then `probGe (μ n) (X n) r → 0`. -/
theorem tendsto_probGe_zero_of_plimsupHan_lt_coe {r : ℝ} (hr : plimsupHan μ X < (r : EReal)) :
    Tendsto (fun n ↦ probGe (μ n) (X n) r) atTop (𝓝 0) := by
  rw [plimsupHan_def, sInf_lt_iff] at hr
  rcases hr with ⟨x, ⟨α, hα, rfl⟩, hxr⟩
  have hlt : α < r := EReal.coe_lt_coe_iff.mp hxr
  have ht : Tendsto (fun n ↦ probGe (μ n) (X n) α) atTop (𝓝 0) :=
    (limsup_eq_zero_iff_tendsto_of_nonneg (fun n ↦ probGe_nonneg (μ n) (X n) α)
      (fun n ↦ probGe_le_one (μ n) (X n) α)).mp hα
  exact squeeze_zero (fun n ↦ probGe_nonneg (μ n) (X n) r)
    (fun n ↦ probGe_anti hlt.le) ht

/-- If `(r : EReal) < plimsupHan μ X`, then `∃ δ > 0, ∃ᶠ n, δ ≤ probGe (μ n) (X n) r`. -/
theorem frequently_probGe_pos_of_coe_lt_plimsupHan {r : ℝ} (hr : (r : EReal) < plimsupHan μ X) :
    ∃ δ > 0, ∃ᶠ n in atTop, δ ≤ probGe (μ n) (X n) r := by
  have hne : Filter.limsup (fun n ↦ probGe (μ n) (X n) r) atTop ≠ 0 := by
    intro h0
    have hle : plimsupHan μ X ≤ (r : EReal) := by
      rw [plimsupHan_def]
      exact sInf_le ⟨r, h0, rfl⟩
    exact not_lt_of_ge hle hr
  have hpos : 0 < Filter.limsup (fun n ↦ probGe (μ n) (X n) r) atTop :=
    lt_of_le_of_ne (limsup_nonneg_of_nonneg (fun n ↦ probGe_nonneg (μ n) (X n) r)
      (fun n ↦ probGe_le_one (μ n) (X n) r)) hne.symm
  refine ⟨Filter.limsup (fun n ↦ probGe (μ n) (X n) r) atTop / 2, half_pos hpos, ?_⟩
  exact frequently_le_of_lt_limsup (fun n ↦ probGe_nonneg (μ n) (X n) r) (half_lt_self hpos)

/-- For Han's `limsup`, `pliminf μ X ≤ plimsupHan μ X`. -/
theorem pliminf_le_plimsupHan : pliminf μ X ≤ plimsupHan μ X := by
  rw [pliminf_def, plimsupHan_def]
  refine sSup_le ?_
  rintro x ⟨α, hα, rfl⟩
  refine le_sInf ?_
  rintro y ⟨β, hβ, rfl⟩
  rw [EReal.coe_le_coe_iff]
  by_contra hba
  have hlt : β < α := lt_of_not_ge hba
  have htα : Tendsto (fun n ↦ probLe (μ n) (X n) α) atTop (𝓝 0) :=
    (limsup_eq_zero_iff_tendsto_of_nonneg (fun n ↦ probLe_nonneg (μ n) (X n) α)
      (fun n ↦ probLe_le_one (μ n) (X n) α)).mp hα
  have htβ : Tendsto (fun n ↦ probGe (μ n) (X n) β) atTop (𝓝 0) :=
    (limsup_eq_zero_iff_tendsto_of_nonneg (fun n ↦ probGe_nonneg (μ n) (X n) β)
      (fun n ↦ probGe_le_one (μ n) (X n) β)).mp hβ
  have hsum0 : Tendsto (fun n ↦ probLe (μ n) (X n) α + probGe (μ n) (X n) β) atTop (𝓝 0) := by
    simpa using htα.add htβ
  have hge1 : ∀ n, 1 ≤ probLe (μ n) (X n) α + probGe (μ n) (X n) β :=
    fun n ↦ probLe_add_probGe_ge_one hlt
  have h1 : (1 : ℝ) ≤ 0 := ge_of_tendsto hsum0 (Eventually.of_forall (f := atTop) hge1)
  linarith

/-- If `(r : EReal) < epsPliminf ε μ X`, then `limsup (probLe (μ n) (X n) r) ≤ ε`. -/
theorem limsup_probLe_le_of_coe_lt_epsPliminf {ε r : ℝ}
    (hr : (r : EReal) < epsPliminf ε μ X) :
    Filter.limsup (fun n ↦ probLe (μ n) (X n) r) atTop ≤ ε := by
  rw [epsPliminf_def, lt_sSup_iff] at hr
  rcases hr with ⟨x, ⟨α, hα, rfl⟩, hrx⟩
  have hlt : r < α := EReal.coe_lt_coe_iff.mp hrx
  have hle : Filter.limsup (fun n ↦ probLe (μ n) (X n) r) atTop ≤
      Filter.limsup (fun n ↦ probLe (μ n) (X n) α) atTop :=
    Filter.limsup_le_limsup (Eventually.of_forall (f := atTop) fun n ↦ probLe_mono hlt.le)
      (isBoundedUnder_ge_of_le fun n ↦ probLe_nonneg (μ n) (X n) r).isCoboundedUnder_le
      (isBoundedUnder_le_of_le fun n ↦ probLe_le_one (μ n) (X n) α)
  exact hle.trans hα

/-- If `epsPliminf ε μ X < (r : EReal)`, then `∃ δ > ε, ∃ᶠ n, δ ≤ probLe (μ n) (X n) r`. -/
theorem frequently_probLe_gt_of_epsPliminf_lt_coe {ε r : ℝ}
    (hr : epsPliminf ε μ X < (r : EReal)) :
    ∃ δ > ε, ∃ᶠ n in atTop, δ ≤ probLe (μ n) (X n) r := by
  have hgt : ε < Filter.limsup (fun n ↦ probLe (μ n) (X n) r) atTop := by
    by_contra hle
    have hmem : (r : EReal) ≤ epsPliminf ε μ X := by
      rw [epsPliminf_def]
      exact le_sSup ⟨r, le_of_not_gt hle, rfl⟩
    exact not_lt_of_ge hmem hr
  let δ := (ε + Filter.limsup (fun n ↦ probLe (μ n) (X n) r) atTop) / 2
  have hδ1 : ε < δ := by dsimp [δ]; linarith
  have hδ2 : δ < Filter.limsup (fun n ↦ probLe (μ n) (X n) r) atTop := by dsimp [δ]; linarith
  exact ⟨δ, hδ1, frequently_le_of_lt_limsup (fun n ↦ probLe_nonneg (μ n) (X n) r) hδ2⟩

/-- Monotonicity of `pliminf` under pointwise dominance. -/
theorem pliminf_mono {X Y : ∀ n, Ω n → EReal} (h : ∀ n ω, X n ω ≤ Y n ω) :
    pliminf μ X ≤ pliminf μ Y := by
  rw [pliminf_def, pliminf_def]
  refine sSup_le ?_
  rintro x ⟨α, hα, rfl⟩
  refine le_sSup ⟨α, ?_, rfl⟩
  have htX : Tendsto (fun n ↦ probLe (μ n) (X n) α) atTop (𝓝 0) :=
    (limsup_eq_zero_iff_tendsto_of_nonneg (fun n ↦ probLe_nonneg (μ n) (X n) α)
      (fun n ↦ probLe_le_one (μ n) (X n) α)).mp hα
  have htY : Tendsto (fun n ↦ probLe (μ n) (Y n) α) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ probLe_nonneg (μ n) (Y n) α)
      (fun n ↦ probLe_mono_fun (h n) α) htX
  exact (limsup_eq_zero_iff_tendsto_of_nonneg (fun n ↦ probLe_nonneg (μ n) (Y n) α)
    (fun n ↦ probLe_le_one (μ n) (Y n) α)).mpr htY

/-- Monotonicity of `plimsupHan` under pointwise dominance. -/
theorem plimsupHan_mono {X Y : ∀ n, Ω n → EReal} (h : ∀ n ω, X n ω ≤ Y n ω) :
    plimsupHan μ X ≤ plimsupHan μ Y := by
  rw [plimsupHan_def, plimsupHan_def]
  refine le_sInf ?_
  rintro y ⟨α, hα, rfl⟩
  refine sInf_le ⟨α, ?_, rfl⟩
  have htY : Tendsto (fun n ↦ probGe (μ n) (Y n) α) atTop (𝓝 0) :=
    (limsup_eq_zero_iff_tendsto_of_nonneg (fun n ↦ probGe_nonneg (μ n) (Y n) α)
      (fun n ↦ probGe_le_one (μ n) (Y n) α)).mp hα
  have htX : Tendsto (fun n ↦ probGe (μ n) (X n) α) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ probGe_nonneg (μ n) (X n) α)
      (fun n ↦ probGe_mono_fun (h n) α) htY
  exact (limsup_eq_zero_iff_tendsto_of_nonneg (fun n ↦ probGe_nonneg (μ n) (X n) α)
    (fun n ↦ probGe_le_one (μ n) (X n) α)).mpr htX

end

end InformationSpectrumLimits

/-! ### Spectral rates and operational capacities -/

section SpectralRatesAndCapacities

variable {X Y : Type*}

/-- Spectral inf-information rate `\underline{I}(X; Y) = \pliminf (1/n) i(X^n, Y^n)`. -/
@[nolint defsWithUnderscore]
def spectralInfInfoRate (W : ChannelSeq X Y) (P : InputDistSeq X) : EReal :=
  pliminf (fun n ↦ channelJointPMF (P n) (W n)) (normMatchedDensity W P)

/-- Definitional unfolding of `spectralInfInfoRate`. -/
theorem spectralInfInfoRate_def (W : ChannelSeq X Y) (P : InputDistSeq X) :
    spectralInfInfoRate W P =
      pliminf (fun n ↦ channelJointPMF (P n) (W n)) (normMatchedDensity W P) := by rfl

/-- Spectral sup-information rate `\overline{I}(X; Y)` (literal `eq:plimsupDef`). -/
@[nolint defsWithUnderscore]
def spectralSupInfoRate (W : ChannelSeq X Y) (P : InputDistSeq X) : EReal :=
  plimsup (fun n ↦ channelJointPMF (P n) (W n)) (normMatchedDensity W P)

/-- Definitional unfolding of `spectralSupInfoRate`. -/
theorem spectralSupInfoRate_def (W : ChannelSeq X Y) (P : InputDistSeq X) :
    spectralSupInfoRate W P =
      plimsup (fun n ↦ channelJointPMF (P n) (W n)) (normMatchedDensity W P) := by rfl

/-- Han's spectral sup-information rate `\overline{I}_{Han}(X; Y)`. -/
@[nolint defsWithUnderscore]
def spectralSupInfoRateHan (W : ChannelSeq X Y) (P : InputDistSeq X) : EReal :=
  plimsupHan (fun n ↦ channelJointPMF (P n) (W n)) (normMatchedDensity W P)

/-- Definitional unfolding of `spectralSupInfoRateHan`. -/
theorem spectralSupInfoRateHan_def (W : ChannelSeq X Y) (P : InputDistSeq X) :
    spectralSupInfoRateHan W P =
      plimsupHan (fun n ↦ channelJointPMF (P n) (W n)) (normMatchedDensity W P) := by rfl

/-- Spectral mismatched inf-information rate `\underline{I}_q(X; Y)`. -/
@[nolint defsWithUnderscore]
def spectralInfMismatchRate (W : ChannelSeq X Y) (q : MetricSeq X Y) (P : InputDistSeq X) :
    EReal :=
  pliminf (fun n ↦ channelJointPMF (P n) (W n)) (normMismatchDensity q P)

/-- Definitional unfolding of `spectralInfMismatchRate`. -/
theorem spectralInfMismatchRate_def (W : ChannelSeq X Y) (q : MetricSeq X Y)
    (P : InputDistSeq X) :
    spectralInfMismatchRate W q P =
      pliminf (fun n ↦ channelJointPMF (P n) (W n)) (normMismatchDensity q P) := by rfl

/-- Spectral mismatched sup-information rate `\overline{I}_q(X; Y)` (literal `eq:plimsupDef`). -/
@[nolint defsWithUnderscore]
def spectralSupMismatchRate (W : ChannelSeq X Y) (q : MetricSeq X Y) (P : InputDistSeq X) :
    EReal :=
  plimsup (fun n ↦ channelJointPMF (P n) (W n)) (normMismatchDensity q P)

/-- Definitional unfolding of `spectralSupMismatchRate`. -/
theorem spectralSupMismatchRate_def (W : ChannelSeq X Y) (q : MetricSeq X Y)
    (P : InputDistSeq X) :
    spectralSupMismatchRate W q P =
      plimsup (fun n ↦ channelJointPMF (P n) (W n)) (normMismatchDensity q P) := by rfl

/-- Han's spectral mismatched sup-information rate `\overline{I}_{q,Han}(X; Y)`. -/
@[nolint defsWithUnderscore]
def spectralSupMismatchRateHan (W : ChannelSeq X Y) (q : MetricSeq X Y) (P : InputDistSeq X) :
    EReal :=
  plimsupHan (fun n ↦ channelJointPMF (P n) (W n)) (normMismatchDensity q P)

/-- Definitional unfolding of `spectralSupMismatchRateHan`. -/
theorem spectralSupMismatchRateHan_def (W : ChannelSeq X Y) (q : MetricSeq X Y)
    (P : InputDistSeq X) :
    spectralSupMismatchRateHan W q P =
      plimsupHan (fun n ↦ channelJointPMF (P n) (W n)) (normMismatchDensity q P) := by rfl

/-- `\varepsilon`-spectral mismatched inf-information rate `\underline{I}_q^\varepsilon(X; Y)`. -/
@[nolint defsWithUnderscore]
def epsSpectralInfMismatchRate (ε : ℝ) (W : ChannelSeq X Y) (q : MetricSeq X Y)
    (P : InputDistSeq X) : EReal :=
  epsPliminf ε (fun n ↦ channelJointPMF (P n) (W n)) (normMismatchDensity q P)

/-- Definitional unfolding of `epsSpectralInfMismatchRate`. -/
theorem epsSpectralInfMismatchRate_def (ε : ℝ) (W : ChannelSeq X Y) (q : MetricSeq X Y)
    (P : InputDistSeq X) :
    epsSpectralInfMismatchRate ε W q P =
      epsPliminf ε (fun n ↦ channelJointPMF (P n) (W n)) (normMismatchDensity q P) := by rfl

private lemma normMismatchDensity_matched_fun (W : ChannelSeq X Y) (P : InputDistSeq X) :
    normMismatchDensity (fun k ↦ matchedMetric (W k)) P = normMatchedDensity W P := by
  funext n z
  exact normMismatchDensity_matched W P n z

@[simp] theorem spectralInfMismatchRate_matched (W : ChannelSeq X Y) (P : InputDistSeq X) :
    spectralInfMismatchRate W (fun k ↦ matchedMetric (W k)) P = spectralInfInfoRate W P := by
  rw [spectralInfMismatchRate_def, spectralInfInfoRate_def, normMismatchDensity_matched_fun]

@[simp] theorem spectralSupMismatchRate_matched (W : ChannelSeq X Y) (P : InputDistSeq X) :
    spectralSupMismatchRate W (fun k ↦ matchedMetric (W k)) P = spectralSupInfoRate W P := by
  rw [spectralSupMismatchRate_def, spectralSupInfoRate_def, normMismatchDensity_matched_fun]

@[simp] theorem spectralSupMismatchRateHan_matched (W : ChannelSeq X Y) (P : InputDistSeq X) :
    spectralSupMismatchRateHan W (fun k ↦ matchedMetric (W k)) P =
      spectralSupInfoRateHan W P := by
  rw [spectralSupMismatchRateHan_def, spectralSupInfoRateHan_def,
    normMismatchDensity_matched_fun]

@[simp] theorem epsSpectralInfMismatchRate_zero (W : ChannelSeq X Y) (q : MetricSeq X Y)
    (P : InputDistSeq X) :
    epsSpectralInfMismatchRate 0 W q P = spectralInfMismatchRate W q P := by
  rw [epsSpectralInfMismatchRate_def, spectralInfMismatchRate_def, epsPliminf_zero]

/-- A rate `R ≥ 0` is achievable under mismatched stochastic likelihood decoding `(W, q)` if there
exist `(n, M_n)` codes with `liminf (1/n) log M_n ≥ R` and `stochErrorProb → 0`. -/
@[nolint defsWithUnderscore]
def IsStochAchievableRate (W : ChannelSeq X Y) (q : MetricSeq X Y) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (C : ∀ n, StochasticCode X n (M n)),
    (R : EReal) ≤ Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop ∧
      Tendsto (fun n ↦ stochErrorProb (W n) (q n) (hM n) (C n).encoder) atTop (𝓝 0)

/-- Definitional unfolding of `IsStochAchievableRate`. -/
theorem isStochAchievableRate_def (W : ChannelSeq X Y) (q : MetricSeq X Y) (R : ℝ) :
    IsStochAchievableRate W q R = (0 ≤ R ∧ ∃ (M : ℕ → ℕ) (hM : ∀ n, 0 < M n)
      (C : ∀ n, StochasticCode X n (M n)),
      (R : EReal) ≤ Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop ∧
        Tendsto (fun n ↦ stochErrorProb (W n) (q n) (hM n) (C n).encoder) atTop (𝓝 0)) := by rfl

/-- Operational mismatch capacity `\widetilde{C}_q(W)` in `EReal`. -/
@[nolint defsWithUnderscore]
def mismatchCapacity (W : ChannelSeq X Y) (q : MetricSeq X Y) : EReal :=
  sSup ((fun R : ℝ ↦ (R : EReal)) '' {R : ℝ | IsStochAchievableRate W q R})

/-- Definitional unfolding of `mismatchCapacity`. -/
theorem mismatchCapacity_def (W : ChannelSeq X Y) (q : MetricSeq X Y) :
    mismatchCapacity W q =
      sSup ((fun R : ℝ ↦ (R : EReal)) '' {R : ℝ | IsStochAchievableRate W q R}) := by rfl

/-- A rate `R ≥ 0` is achievable over `W` under arbitrary deterministic decoding if there exist
codes with `liminf (1/n) log M_n ≥ R` and `detErrorProb → 0`. -/
@[nolint defsWithUnderscore]
def IsDetAchievableRate (W : ChannelSeq X Y) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (C : ∀ n, StochasticCode X n (M n))
    (dec : ∀ n, (Fin n → Y) → Fin (M n)),
    (R : EReal) ≤ Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop ∧
      Tendsto (fun n ↦ detErrorProb (W n) (hM n) (C n).encoder (dec n)) atTop (𝓝 0)

/-- Definitional unfolding of `IsDetAchievableRate`. -/
theorem isDetAchievableRate_def (W : ChannelSeq X Y) (R : ℝ) :
    IsDetAchievableRate W R = (0 ≤ R ∧ ∃ (M : ℕ → ℕ) (hM : ∀ n, 0 < M n)
      (C : ∀ n, StochasticCode X n (M n)) (dec : ∀ n, (Fin n → Y) → Fin (M n)),
      (R : EReal) ≤ Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop ∧
        Tendsto (fun n ↦ detErrorProb (W n) (hM n) (C n).encoder (dec n)) atTop (𝓝 0)) := by
  rfl

/-- Operational general channel capacity `C(W)` in `EReal`. -/
@[nolint defsWithUnderscore]
def channelCapacity (W : ChannelSeq X Y) : EReal :=
  sSup ((fun R : ℝ ↦ (R : EReal)) '' {R : ℝ | IsDetAchievableRate W R})

/-- Definitional unfolding of `channelCapacity`. -/
theorem channelCapacity_def (W : ChannelSeq X Y) :
    channelCapacity W =
      sSup ((fun R : ℝ ↦ (R : EReal)) '' {R : ℝ | IsDetAchievableRate W R}) := by rfl

/-- A rate `R ≥ 0` is `\varepsilon`-achievable under stochastic decoding if `limsup Pe ≤ ε`. -/
@[nolint defsWithUnderscore]
def IsEpsStochAchievableRate (ε : ℝ) (W : ChannelSeq X Y) (q : MetricSeq X Y) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (C : ∀ n, StochasticCode X n (M n)),
    (R : EReal) ≤ Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop ∧
      Filter.limsup (fun n ↦ stochErrorProb (W n) (q n) (hM n) (C n).encoder) atTop ≤ ε

/-- Definitional unfolding of `IsEpsStochAchievableRate`. -/
theorem isEpsStochAchievableRate_def (ε : ℝ) (W : ChannelSeq X Y) (q : MetricSeq X Y) (R : ℝ) :
    IsEpsStochAchievableRate ε W q R = (0 ≤ R ∧ ∃ (M : ℕ → ℕ) (hM : ∀ n, 0 < M n)
      (C : ∀ n, StochasticCode X n (M n)),
      (R : EReal) ≤ Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop ∧
        Filter.limsup (fun n ↦ stochErrorProb (W n) (q n) (hM n) (C n).encoder)
          atTop ≤ ε) := by rfl

/-- `\varepsilon`-mismatch capacity `\widetilde{C}_q^\varepsilon(W)` in `EReal`. -/
@[nolint defsWithUnderscore]
def epsMismatchCapacity (ε : ℝ) (W : ChannelSeq X Y) (q : MetricSeq X Y) : EReal :=
  sSup ((fun R : ℝ ↦ (R : EReal)) '' {R : ℝ | IsEpsStochAchievableRate ε W q R})

/-- Definitional unfolding of `epsMismatchCapacity`. -/
theorem epsMismatchCapacity_def (ε : ℝ) (W : ChannelSeq X Y) (q : MetricSeq X Y) :
    epsMismatchCapacity ε W q =
      sSup ((fun R : ℝ ↦ (R : EReal)) '' {R : ℝ | IsEpsStochAchievableRate ε W q R}) := by rfl

/-- Strong converse property for `(W, q)`: every code sequence with rate strictly above
`mismatchCapacity W q` has `stochErrorProb → 1`. -/
@[nolint defsWithUnderscore]
def HasStrongConverse (W : ChannelSeq X Y) (q : MetricSeq X Y) : Prop :=
  ∀ (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (C : ∀ n, StochasticCode X n (M n)),
    mismatchCapacity W q < Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop →
      Tendsto (fun n ↦ stochErrorProb (W n) (q n) (hM n) (C n).encoder) atTop (𝓝 1)

/-- Definitional unfolding of `HasStrongConverse`. -/
theorem hasStrongConverse_def (W : ChannelSeq X Y) (q : MetricSeq X Y) :
    HasStrongConverse W q =
      (∀ (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (C : ∀ n, StochasticCode X n (M n)),
        mismatchCapacity W q < Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop →
          Tendsto (fun n ↦ stochErrorProb (W n) (q n) (hM n) (C n).encoder) atTop (𝓝 1)) := by
  rfl

/-- At `ε = 0`, `IsEpsStochAchievableRate` agrees with `IsStochAchievableRate`. -/
theorem isEpsStochAchievableRate_zero_iff (W : ChannelSeq X Y) (q : MetricSeq X Y) (R : ℝ) :
    IsEpsStochAchievableRate 0 W q R ↔ IsStochAchievableRate W q R := by
  simp only [isEpsStochAchievableRate_def, isStochAchievableRate_def]
  refine and_congr_right fun _ ↦ exists_congr fun M ↦ exists_congr fun hM ↦
    exists_congr fun C ↦ and_congr_right fun _ ↦ ?_
  have hge := limsup_nonneg_of_nonneg
    (fun n ↦ stochErrorProb_nonneg (W n) (q n) (hM n) (C n).encoder)
    (fun n ↦ stochErrorProb_le_one (W n) (q n) (hM n) (C n).encoder)
  rw [← limsup_eq_zero_iff_tendsto_of_nonneg
    (fun n ↦ stochErrorProb_nonneg (W n) (q n) (hM n) (C n).encoder)
    (fun n ↦ stochErrorProb_le_one (W n) (q n) (hM n) (C n).encoder)]
  exact ⟨fun h ↦ le_antisymm h hge, fun h ↦ h.le⟩

/-- At `ε = 0`, `epsMismatchCapacity` equals `mismatchCapacity`. -/
@[simp] theorem epsMismatchCapacity_zero (W : ChannelSeq X Y) (q : MetricSeq X Y) :
    epsMismatchCapacity 0 W q = mismatchCapacity W q := by
  simp [epsMismatchCapacity_def, mismatchCapacity_def, isEpsStochAchievableRate_zero_iff]

/-- Operational stochastic achievability is unchanged when codebooks are restricted to
distinct codewords (`Function.Injective (C n).encoder`), as in Definition 1 (`TIT_vsub.tex:188`).
-/
theorem isStochAchievableRate_iff_injective (W : ChannelSeq X Y) (q : MetricSeq X Y) (R : ℝ) :
    IsStochAchievableRate W q R ↔
      (0 ≤ R ∧ ∃ (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (C : ∀ n, StochasticCode X n (M n)),
        (∀ n, Function.Injective (C n).encoder) ∧
        (R : EReal) ≤ Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop ∧
        Tendsto (fun n ↦ stochErrorProb (W n) (q n) (hM n) (C n).encoder) atTop (𝓝 0)) := by
  classical
  constructor
  · rintro ⟨hR, M, hM, C, hR_lim, herr⟩
    let U : ∀ n : ℕ, Finset (Fin (M n)) := fun n ↦
      Finset.univ.filter fun m ↦ ∀ m', (C n).encoder m' = (C n).encoder m → m' = m
    have hU_bound : ∀ n : ℕ,
        ((M n : ℝ) - ((U n).card : ℝ)) / (2 * (M n : ℝ)) ≤
          stochErrorProb (W n) (q n) (hM n) (C n).encoder := fun n ↦ by
      let enc := (C n).encoder
      have hdup : ∀ m : Fin (M n), m ∉ U n →
          (2 : ℝ≥0∞)⁻¹ ≤ ∑' y : Fin n → Y,
            W n (enc m) y * (1 - stochDecoderProb (q n) enc m y) := fun m hm ↦ by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hm
        rcases hm with ⟨m', hm'_eq, hm'_ne⟩
        have hpt : ∀ y : Fin n → Y,
            (2 : ℝ≥0∞)⁻¹ ≤ 1 - stochDecoderProb (q n) enc m y := fun y ↦ by
          by_cases hq0 : q n (enc m) y = 0
          · rw [stochDecoderProb_eq_zero_of_metric_zero (q n) enc hq0, tsub_zero]
            exact ENNReal.inv_le_one.mpr (by norm_num)
          · have hq_pos : (0 : ℝ≥0∞) < (q n (enc m) y : ℝ≥0∞) :=
              ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hq0)
            have hden_ge : (2 : ℝ≥0∞) * (q n (enc m) y : ℝ≥0∞) ≤
                (stochDecoderDenom (q n) enc y : ℝ≥0∞) := by
              calc (2 : ℝ≥0∞) * (q n (enc m) y : ℝ≥0∞)
                  = (q n (enc m) y : ℝ≥0∞) + (q n (enc m') y : ℝ≥0∞) := by
                    rw [two_mul, show enc m' = enc m from hm'_eq]
                _ ≤ (stochDecoderDenom (q n) enc y : ℝ≥0∞) := by
                    rw [stochDecoderDenom_def, ENNReal.ofNNReal_finsetSum]
                    exact Finset.add_le_sum (f := fun j : Fin (M n) ↦ (q n (enc j) y : ℝ≥0∞))
                      (fun _ _ ↦ zero_le) (Finset.mem_univ m) (Finset.mem_univ m')
                      (Ne.symm hm'_ne)
            have hp_le : stochDecoderProb (q n) enc m y ≤ (2 : ℝ≥0∞)⁻¹ := by
              rw [stochDecoderProb_def, ENNReal.div_le_iff_le_mul
                (Or.inl (lt_of_lt_of_le (ENNReal.mul_pos (by norm_num) hq_pos.ne') hden_ge).ne')
                (Or.inl ENNReal.coe_ne_top)]
              calc (q n (enc m) y : ℝ≥0∞)
                  = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * (q n (enc m) y : ℝ≥0∞)) := by
                    rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
                _ ≤ (2 : ℝ≥0∞)⁻¹ * (stochDecoderDenom (q n) enc y : ℝ≥0∞) :=
                    mul_le_mul_of_nonneg_left hden_ge zero_le
            have h1 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
              rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
            have hp_ne_top : stochDecoderProb (q n) enc m y ≠ ⊤ :=
              ne_top_of_le_ne_top (by norm_num) hp_le
            exact ENNReal.le_sub_of_add_le_left hp_ne_top (h1 ▸ add_le_add_left hp_le _)
        calc (2 : ℝ≥0∞)⁻¹
            = ∑' y : Fin n → Y, W n (enc m) y * (2 : ℝ≥0∞)⁻¹ := by
              rw [ENNReal.tsum_mul_right, (W n (enc m)).tsum_coe, one_mul]
          _ ≤ ∑' y : Fin n → Y, W n (enc m) y * (1 - stochDecoderProb (q n) enc m y) :=
              tsum_le_tsum fun y ↦ mul_le_mul_of_nonneg_left (hpt y) zero_le
      let errE : ℝ≥0∞ := (M n : ℝ≥0∞)⁻¹ * ∑ m : Fin (M n), ∑' y : Fin n → Y,
        W n (enc m) y * (1 - stochDecoderProb (q n) enc m y)
      have herr_eq : stochErrorProb (W n) (q n) (hM n) enc = errE.toReal :=
        stochErrorProb_eq_tsum (W n) (q n) (hM n) enc
      have herr_top : errE ≠ ⊤ := by
        have h1 : errE ≤ 1 := by
          calc errE
              ≤ (M n : ℝ≥0∞)⁻¹ * ∑ _m : Fin (M n), (1 : ℝ≥0∞) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) zero_le
                exact (tsum_le_tsum fun y ↦ mul_le_of_le_one_right zero_le tsub_le_self).trans_eq
                  (W n (enc m)).tsum_coe
            _ = 1 := by
                simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (hM n).ne')
                  (ENNReal.natCast_ne_top (M n))]
        exact ne_top_of_le_ne_top ENNReal.one_ne_top h1
      have hcard_le : (U n).card ≤ M n :=
        (Finset.card_le_univ (U n)).trans_eq (Fintype.card_fin (M n))
      have hcompl_card : (Finset.univ \ U n).card = M n - (U n).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hsum_ge : (((M n - (U n).card : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹) *
          (M n : ℝ≥0∞)⁻¹ ≤ errE := by
        have h1 : (∑ m ∈ Finset.univ \ U n, (2 : ℝ≥0∞)⁻¹) ≤
            ∑ m : Fin (M n), ∑' y : Fin n → Y,
              W n (enc m) y * (1 - stochDecoderProb (q n) enc m y) := by
          calc (∑ m ∈ Finset.univ \ U n, (2 : ℝ≥0∞)⁻¹)
              ≤ ∑ m ∈ Finset.univ \ U n, ∑' y : Fin n → Y,
                  W n (enc m) y * (1 - stochDecoderProb (q n) enc m y) :=
                Finset.sum_le_sum fun m hm ↦ hdup m (Finset.mem_sdiff.mp hm).2
            _ ≤ ∑ m : Fin (M n), ∑' y : Fin n → Y,
                  W n (enc m) y * (1 - stochDecoderProb (q n) enc m y) :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        rw [Finset.sum_const, hcompl_card, nsmul_eq_mul] at h1
        rw [mul_comm _ (M n : ℝ≥0∞)⁻¹]
        exact mul_le_mul_of_nonneg_left h1 zero_le
      have hreal := ENNReal.toReal_mono herr_top hsum_ge
      rw [herr_eq]
      refine le_trans ?_ hreal
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        show (2 : ℝ≥0∞).toReal = 2 from rfl, Nat.cast_sub hcard_le]
      have hM_ne : (M n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM n).ne'
      field_simp [hM_ne]
      exact le_rfl
    have hgood : ∀ n : ℕ, stochErrorProb (W n) (q n) (hM n) (C n).encoder < 1 / 4 →
        (M n : ℝ) / 2 < ((U n).card : ℝ) ∧ 0 < (U n).card := fun n hn ↦ by
      have hb := (hU_bound n).trans_lt hn
      have hMpos : (0 : ℝ) < M n := Nat.cast_pos.mpr (hM n)
      have hlt : (M n : ℝ) / 2 < ((U n).card : ℝ) := by
        rw [div_lt_iff₀ (by positivity)] at hb
        linarith
      have hcard_pos : 0 < (U n).card := by
        by_contra h0
        have h0' : ((U n).card : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_not_pos h0
        linarith
      exact ⟨hlt, hcard_pos⟩
    let M' : ℕ → ℕ := fun n ↦
      if stochErrorProb (W n) (q n) (hM n) (C n).encoder < 1 / 4 then (U n).card else 1
    have hM' : ∀ n, 0 < M' n := fun n ↦ by
      dsimp only [M']
      split_ifs with h
      · exact (hgood n h).2
      · exact zero_lt_one
    let eOf : ∀ n, stochErrorProb (W n) (q n) (hM n) (C n).encoder < 1 / 4 →
        Fin (M' n) ≃ U n := fun n h ↦
      (Equiv.cast (congrArg Fin
        (show M' n = (U n).card by dsimp only [M']; simp only [h, ↓reduceIte]))).trans
        (U n).equivFin.symm
    let C' : ∀ n, StochasticCode X n (M' n) := fun n ↦
      if h : stochErrorProb (W n) (q n) (hM n) (C n).encoder < 1 / 4 then
        ⟨fun i ↦ (C n).encoder (eOf n h i).1⟩
      else ⟨fun _ ↦ (C n).encoder ⟨0, hM n⟩⟩
    refine ⟨hR, M', hM', C', ?_, ?_, ?_⟩
    · intro n
      dsimp only [C']
      split_ifs with h
      · intro i j hij
        have hi : (eOf n h i).1 ∈ U n := (eOf n h i).2
        have huniq := (Finset.mem_filter.mp hi).2 (eOf n h j).1 hij.symm
        exact (eOf n h).injective (Subtype.ext huniq.symm)
      · intro i j _
        have hM'1 : M' n = 1 := by dsimp only [M']; simp only [h, ↓reduceIte]
        have hi0 : i.1 = 0 := by omega
        have hj0 : j.1 = 0 := by omega
        exact Fin.ext (hi0.trans hj0.symm)
    · have hev_rate : ∀ᶠ n : ℕ in atTop,
          ((codeRate n (M n) - (n : ℝ)⁻¹ * Real.log 2 : ℝ) : EReal) ≤
            (codeRate n (M' n) : EReal) := by
        refine ((eventually_ge_atTop 1).and
            (herr.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).mono
          fun n ⟨hn1, herr_lt⟩ ↦ ?_
        rw [EReal.coe_le_coe_iff]
        have hM'n : M' n = (U n).card := by dsimp only [M']; simp only [herr_lt, ↓reduceIte]
        have hhalf : (M n : ℝ) / 2 ≤ (M' n : ℝ) := by
          rw [hM'n]; exact (hgood n herr_lt).1.le
        have hlog := Real.log_le_log (div_pos (Nat.cast_pos.mpr (hM n)) zero_lt_two) hhalf
        rw [Real.log_div (Nat.cast_ne_zero.mpr (hM n).ne') (by norm_num)] at hlog
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        rw [codeRate_def, codeRate_def]
        have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)
        linarith
      by_contra hnot
      have hlt : Filter.liminf (fun n ↦ (codeRate n (M' n) : EReal)) atTop < (R : EReal) :=
        lt_of_not_ge hnot
      have hex : ∃ r : ℝ, Filter.liminf (fun n ↦ (codeRate n (M' n) : EReal)) atTop < (r : EReal) ∧
          r < R := by
        cases hlim : Filter.liminf (fun n ↦ (codeRate n (M' n) : EReal)) atTop with
        | bot => exact ⟨R - 1, hlim ▸ EReal.bot_lt_coe _, sub_one_lt R⟩
        | top => exact absurd (hlim ▸ hlt) (not_lt_of_ge le_top)
        | coe b =>
          have hbR : b < R := EReal.coe_lt_coe_iff.mp (hlim ▸ hlt)
          refine ⟨(b + R) / 2, ?_, by linarith⟩
          rw [EReal.coe_lt_coe_iff]
          linarith
      rcases hex with ⟨r, hr_gt, hrR⟩
      set δ : ℝ := (R - r) / 2
      have hδ : 0 < δ := half_pos (sub_pos.mpr hrR)
      have hrδ : (r + δ : EReal) < (R : EReal) := EReal.coe_lt_coe_iff.mpr (by dsimp [δ]; linarith)
      have hev_M : ∀ᶠ n : ℕ in atTop, (r + δ : EReal) < (codeRate n (M n) : EReal) :=
        Filter.eventually_lt_of_lt_liminf (hrδ.trans_le hR_lim)
          ⟨⊥, Eventually.of_forall fun _ ↦ bot_le⟩
      have hev_log : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * Real.log 2 ≤ δ := by
        have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log 2) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (Real.log 2)
        exact ht.eventually (Iic_mem_nhds hδ)
      have hev_le : ∀ᶠ n : ℕ in atTop, (r : EReal) ≤ (codeRate n (M' n) : EReal) :=
        (hev_rate.and (hev_M.and hev_log)).mono fun n ⟨hrate, hM_gt, hlog⟩ ↦ by
          have hM_gt' : r + δ < codeRate n (M n) := EReal.coe_lt_coe_iff.mp hM_gt
          have hrate' : codeRate n (M n) - (n : ℝ)⁻¹ * Real.log 2 ≤ codeRate n (M' n) :=
            EReal.coe_le_coe_iff.mp hrate
          exact EReal.coe_le_coe_iff.mpr (by linarith)
      have hle_lim : (r : EReal) ≤ Filter.liminf (fun n ↦ (codeRate n (M' n) : EReal)) atTop :=
        Filter.le_liminf_of_le ⟨⊤, fun _ _ ↦ le_top⟩ hev_le
      exact not_lt_of_ge hle_lim hr_gt
    · have herr_bound : ∀ᶠ n in atTop,
          stochErrorProb (W n) (q n) (hM' n) (C' n).encoder ≤
            2 * stochErrorProb (W n) (q n) (hM n) (C n).encoder := by
        refine (herr.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono
          fun n herr_lt ↦ ?_
        have hM'n : M' n = (U n).card := by dsimp only [M']; simp only [herr_lt, ↓reduceIte]
        let e : Fin (M' n) ≃ U n := eOf n herr_lt
        have hC'eq : (C' n).encoder = fun i ↦ (C n).encoder (e i).1 := by
          funext i
          dsimp only [C', e]
          split_ifs with h
          · rfl
          · exact absurd herr_lt h
        have hden_le : ∀ y : Fin n → Y,
            (stochDecoderDenom (q n) (C' n).encoder y : ℝ≥0∞) ≤
              (stochDecoderDenom (q n) (C n).encoder y : ℝ≥0∞) := fun y ↦ by
          rw [stochDecoderDenom_def, stochDecoderDenom_def, hC'eq,
            ENNReal.ofNNReal_finsetSum, ENNReal.ofNNReal_finsetSum]
          have hsum_eq : (∑ i : Fin (M' n), (q n ((C n).encoder (e i).1) y : ℝ≥0∞)) =
              ∑ m ∈ U n, (q n ((C n).encoder m) y : ℝ≥0∞) := by
            rw [← Finset.sum_coe_sort (U n)]
            exact Fintype.sum_equiv e _ (fun m ↦ (q n ((C n).encoder m.1) y : ℝ≥0∞))
              fun _ ↦ rfl
          rw [hsum_eq]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have hprob_ge : ∀ (i : Fin (M' n)) (y : Fin n → Y),
            stochDecoderProb (q n) (C n).encoder (e i).1 y ≤
              stochDecoderProb (q n) (C' n).encoder i y := fun i y ↦ by
          by_cases hq0 : q n ((C' n).encoder i) y = 0
          · have hq0' : q n ((C n).encoder (e i).1) y = 0 := by
              rw [hC'eq] at hq0; exact hq0
            rw [stochDecoderProb_eq_zero_of_metric_zero (q n) _ hq0']
            exact zero_le
          · have hq_pos : (0 : ℝ≥0∞) < (q n ((C' n).encoder i) y : ℝ≥0∞) :=
              ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hq0)
            have hden'_pos : (0 : ℝ≥0∞) < (stochDecoderDenom (q n) (C' n).encoder y : ℝ≥0∞) := by
              rw [stochDecoderDenom_def, ENNReal.ofNNReal_finsetSum]
              exact hq_pos.trans_le (Finset.single_le_sum
                (f := fun j : Fin (M' n) ↦ (q n ((C' n).encoder j) y : ℝ≥0∞))
                (fun _ _ ↦ zero_le) (Finset.mem_univ i))
            have hden' : (stochDecoderDenom (q n) (fun i ↦ (C n).encoder (e i).1) y : ℝ≥0∞) ≤
                (stochDecoderDenom (q n) (C n).encoder y : ℝ≥0∞) := hC'eq ▸ hden_le y
            rw [stochDecoderProb_def, stochDecoderProb_def, hC'eq]
            exact ENNReal.div_le_div_left hden' _
        let errE' : ℝ≥0∞ := (M' n : ℝ≥0∞)⁻¹ * ∑ i : Fin (M' n), ∑' y : Fin n → Y,
          W n ((C' n).encoder i) y * (1 - stochDecoderProb (q n) (C' n).encoder i y)
        let errE : ℝ≥0∞ := (M n : ℝ≥0∞)⁻¹ * ∑ m : Fin (M n), ∑' y : Fin n → Y,
          W n ((C n).encoder m) y * (1 - stochDecoderProb (q n) (C n).encoder m y)
        have hsum_le : (∑ i : Fin (M' n), ∑' y : Fin n → Y,
              W n ((C' n).encoder i) y * (1 - stochDecoderProb (q n) (C' n).encoder i y)) ≤
            ∑ m : Fin (M n), ∑' y : Fin n → Y,
              W n ((C n).encoder m) y * (1 - stochDecoderProb (q n) (C n).encoder m y) := by
          have h1 : (∑ i : Fin (M' n), ∑' y : Fin n → Y,
                W n ((C' n).encoder i) y * (1 - stochDecoderProb (q n) (C' n).encoder i y)) ≤
              ∑ i : Fin (M' n), ∑' y : Fin n → Y,
                W n ((C n).encoder (e i).1) y *
                  (1 - stochDecoderProb (q n) (C n).encoder (e i).1 y) := by
            refine Finset.sum_le_sum fun i _ ↦ tsum_le_tsum fun y ↦ ?_
            have hsub := tsub_le_tsub_left (hprob_ge i y) 1
            rw [hC'eq] at hsub ⊢
            exact mul_le_mul_of_nonneg_left hsub zero_le
          refine h1.trans ?_
          have h2 : (∑ i : Fin (M' n), ∑' y : Fin n → Y,
                W n ((C n).encoder (e i).1) y *
                  (1 - stochDecoderProb (q n) (C n).encoder (e i).1 y)) =
              ∑ m ∈ U n, ∑' y : Fin n → Y,
                W n ((C n).encoder m) y * (1 - stochDecoderProb (q n) (C n).encoder m y) := by
            rw [← Finset.sum_coe_sort (U n)]
            exact Fintype.sum_equiv e _
              (fun m ↦ ∑' y : Fin n → Y,
                W n ((C n).encoder m.1) y * (1 - stochDecoderProb (q n) (C n).encoder m.1 y))
              fun _ ↦ rfl
          rw [h2]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have herr_top : errE ≠ ⊤ := by
          have h1 : errE ≤ 1 := by
            calc errE
                ≤ (M n : ℝ≥0∞)⁻¹ * ∑ _m : Fin (M n), (1 : ℝ≥0∞) := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) zero_le
                  exact (tsum_le_tsum fun y ↦ mul_le_of_le_one_right zero_le tsub_le_self).trans_eq
                    (W n ((C n).encoder m)).tsum_coe
              _ = 1 := by
                  simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (hM n).ne')
                    (ENNReal.natCast_ne_top (M n))]
          exact ne_top_of_le_ne_top ENNReal.one_ne_top h1
        have hM_le : (M n : ℝ≥0∞) ≤ 2 * (M' n : ℝ≥0∞) := by
          have hreal : (M n : ℝ) ≤ 2 * (M' n : ℝ) := by
            rw [hM'n]; linarith [(hgood n herr_lt).1]
          have h1 : ENNReal.ofReal (M n : ℝ) ≤ ENNReal.ofReal (2 * (M' n : ℝ)) :=
            ENNReal.ofReal_le_ofReal hreal
          simpa [ENNReal.ofReal_mul] using h1
        have hinv_le : (M' n : ℝ≥0∞)⁻¹ ≤ 2 * (M n : ℝ≥0∞)⁻¹ := by
          have hM'ne0 : (M' n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (hM' n).ne'
          have hM'top : (M' n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
          have hMne0 : (M n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (hM n).ne'
          have hMtop : (M n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
          have hM'_mul : (1 : ℝ≥0∞) ≤ (M' n : ℝ≥0∞) * (2 * (M n : ℝ≥0∞)⁻¹) := by
            calc (1 : ℝ≥0∞)
                = (M n : ℝ≥0∞) * (M n : ℝ≥0∞)⁻¹ := (ENNReal.mul_inv_cancel hMne0 hMtop).symm
              _ ≤ (2 * (M' n : ℝ≥0∞)) * (M n : ℝ≥0∞)⁻¹ := mul_le_mul_of_nonneg_right hM_le zero_le
              _ = (M' n : ℝ≥0∞) * (2 * (M n : ℝ≥0∞)⁻¹) := by ring
          calc (M' n : ℝ≥0∞)⁻¹
              = (M' n : ℝ≥0∞)⁻¹ * 1 := (mul_one _).symm
            _ ≤ (M' n : ℝ≥0∞)⁻¹ * ((M' n : ℝ≥0∞) * (2 * (M n : ℝ≥0∞)⁻¹)) :=
                mul_le_mul_of_nonneg_left hM'_mul zero_le
            _ = 2 * (M n : ℝ≥0∞)⁻¹ := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hM'ne0 hM'top, one_mul]
        have herr'_le : errE' ≤ 2 * errE := by
          calc errE'
              ≤ (M' n : ℝ≥0∞)⁻¹ * ∑ m : Fin (M n), ∑' y : Fin n → Y,
                  W n ((C n).encoder m) y * (1 - stochDecoderProb (q n) (C n).encoder m y) :=
                mul_le_mul_of_nonneg_left hsum_le zero_le
            _ ≤ (2 * (M n : ℝ≥0∞)⁻¹) * ∑ m : Fin (M n), ∑' y : Fin n → Y,
                  W n ((C n).encoder m) y * (1 - stochDecoderProb (q n) (C n).encoder m y) :=
                mul_le_mul_of_nonneg_right hinv_le zero_le
            _ = 2 * errE := by dsimp [errE]; ring
        have h2top : 2 * errE ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) herr_top
        have htoReal : (2 * errE).toReal = 2 * errE.toReal := by
          rw [ENNReal.toReal_mul]; norm_num
        rw [stochErrorProb_eq_tsum (W n) (q n) (hM' n) (C' n).encoder,
          stochErrorProb_eq_tsum (W n) (q n) (hM n) (C n).encoder]
        exact (ENNReal.toReal_mono h2top herr'_le).trans_eq htoReal
      refine squeeze_zero' (Eventually.of_forall fun n ↦ stochErrorProb_nonneg _ _ _ _)
        herr_bound ?_
      simpa using herr.const_mul (2 : ℝ)
  · rintro ⟨hR, M, hM, C, _, hR_lim, herr⟩
    exact ⟨hR, M, hM, C, hR_lim, herr⟩

end SpectralRatesAndCapacities

/-! ### Uniform integrability for sequences of PMF-induced random variables -/

section UniformIntegrabilityDefs

/-- Uniform integrability of a sequence of real-valued random variables `Z n` on varying discrete
spaces `Ω n` equipped with probability mass functions `μ n`. -/
@[nolint defsWithUnderscore]
def IsPMFSeqUniformIntegrable {Ω : ℕ → Type*} (μ : ∀ n, PMF (Ω n))
    (Z : ∀ n, Ω n → ℝ) : Prop :=
  ∀ ε > 0, ∃ K > (0 : ℝ), ∀ n : ℕ,
    (∑' ω : Ω n, (μ n ω).toReal * (if K ≤ |Z n ω| then |Z n ω| else 0)) ≤ ε

/-- Definitional unfolding of `IsPMFSeqUniformIntegrable`. -/
theorem isPMFSeqUniformIntegrable_def {Ω : ℕ → Type*} (μ : ∀ n, PMF (Ω n))
    (Z : ∀ n, Ω n → ℝ) :
    IsPMFSeqUniformIntegrable μ Z = (∀ ε > 0, ∃ K > (0 : ℝ), ∀ n : ℕ,
      (∑' ω : Ω n, (μ n ω).toReal * (if K ≤ |Z n ω| then |Z n ω| else 0)) ≤ ε) := by rfl

/-- Uniform integrability and a.s. finiteness of normalized mismatched information densities under
`P_{X^n} W^n` for `n ≥ 1`. -/
@[nolint defsWithUnderscore]
def IsNormMismatchUI {X Y : Type*} (W : ChannelSeq X Y) (q : MetricSeq X Y)
    (P : InputDistSeq X) : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∀ x y, P n x * W n x y ≠ 0 →
      q n x y ≠ 0 ∧ mismatchedDenom (P n) (q n) y ≠ ⊤) ∧
    IsPMFSeqUniformIntegrable (fun n ↦ channelJointPMF (P n) (W n))
      (normMismatchDensityReal q P)

/-- Definitional unfolding of `IsNormMismatchUI`. -/
theorem isNormMismatchUI_def {X Y : Type*} (W : ChannelSeq X Y) (q : MetricSeq X Y)
    (P : InputDistSeq X) :
    IsNormMismatchUI W q P =
      ((∀ n : ℕ, 1 ≤ n → ∀ x y, P n x * W n x y ≠ 0 →
          q n x y ≠ 0 ∧ mismatchedDenom (P n) (q n) y ≠ ⊤) ∧
        IsPMFSeqUniformIntegrable (fun n ↦ channelJointPMF (P n) (W n))
          (normMismatchDensityReal q P)) := by rfl

end UniformIntegrabilityDefs

end Papers.arxiv_2604_17964
