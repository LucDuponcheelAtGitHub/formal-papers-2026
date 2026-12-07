module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangyuan Lin, Noah Krever, Jakub Černý,
   Lily Xu, "Not All Mislabels Are Equal: Efficient Task-Aware Auditing with Confidence
   Sequences", arXiv:2610.33262 (v1), https://arxiv.org/abs/2610.33262. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33262.AuditProcess
public import TauCeti.Probability.Distributions.Dirichlet.Moments
public import TauCeti.Probability.Distributions.DirichletMultinomial.Moments

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Dirichlet.Measurability
import TauCeti.Probability.Moments.Mixture

/-!
# Bayesian Hierarchical Model and Two-Level Shrinkage Predictions

This module formalizes the two-level shrinkage prediction hierarchy and the hierarchical
Dirichlet–multinomial Bayesian auditing model from `arXiv:2610.33262v2`:

- **Two-level shrinkage predictions (`app:linear`, `eq:pred-row`, `eq:pred-stratum`)**: smoothed
  pooled verified-label shares `pooledVerifiedShare` (`\bar g_t`) and `addOnePooledShare`, row
  priors `rowPriorVec`, audited row/stratum totals (`rowVerifiedTotal`, `stratumVerifiedTotal`),
  and predictions `rowShrinkagePred` (`q_{r,t}`) and `stratumShrinkagePred` (`q_{g,t}`), with
  simplex membership, `ℱ n`-predictability under `IsAdaptiveAudit`, and the Kenya (`β = 0.8,
  κ_r = 2, κ_c = 1`) and Bayesian (`β = 0.5, κ_r = 2, κ_c = 0.5`) presets.
- **Hierarchical Dirichlet–multinomial posterior (`sec:bayes`, `app:bayes-settings`)**:
  `rowPosteriorMeasure`, `stratumPosteriorMeasure`, `stratumRemCountsMeasure`,
  `hierarchicalStratumMeasure`, and `hierarchicalRemCountsMeasure` built on
  `TauCeti.Probability.dirichletMeasure` and `TauCeti.Probability.dirichletMultinomialMeasure`,
  posterior mean identities matching `rowShrinkagePred` and `stratumShrinkagePred`, expected
  remaining counts `M_{g,t} * q_{g,t}(s)` and overdispersed Dirichlet–multinomial variance,
  concentration dominance, and light-audit variance adjustment `1 + 1 / (n_{g,t} + κ_c)`.
- **Posterior imputation and credible intervals (`sec:bayes`, `app:bayes-settings`)**:
  `imputedConfusionMatrix`, generalized-inverse empirical quantiles `empiricalQuantile`, and
  `bayesCredibleInterval` (`2.25th` and `97.75th` percentiles over `400` posterior draws).

## Main declarations

- `Papers.arxiv_2610_33262.pooledVerifiedShare`, `Papers.arxiv_2610_33262.addOnePooledShare`,
  `Papers.arxiv_2610_33262.pooledVerifiedShare_eq_of_card_le`,
  `Papers.arxiv_2610_33262.rowPriorVec`, `Papers.arxiv_2610_33262.rowVerifiedTotal`,
  `Papers.arxiv_2610_33262.stratumVerifiedTotal`,
  `Papers.arxiv_2610_33262.rowShrinkagePred`, `Papers.arxiv_2610_33262.stratumShrinkagePred`
- `Papers.arxiv_2610_33262.IsAdaptiveAudit.stronglyMeasurable_pooledVerifiedShare`,
  `Papers.arxiv_2610_33262.IsAdaptiveAudit.stronglyMeasurable_rowShrinkagePred`,
  `Papers.arxiv_2610_33262.IsAdaptiveAudit.stronglyMeasurable_stratumShrinkagePred`
- `Papers.arxiv_2610_33262.rowPosteriorMeasure`,
  `Papers.arxiv_2610_33262.stratumPosteriorMeasure`,
  `Papers.arxiv_2610_33262.stratumRemCountsMeasure`,
  `Papers.arxiv_2610_33262.hierarchicalStratumMeasure`,
  `Papers.arxiv_2610_33262.hierarchicalRemCountsMeasure`,
  `Papers.arxiv_2610_33262.integral_eval_rowPosteriorMeasure`,
  `Papers.arxiv_2610_33262.integral_eval_stratumPosteriorMeasure`,
  `Papers.arxiv_2610_33262.integral_stratumRemCountsMeasure`,
  `Papers.arxiv_2610_33262.variance_stratumRemCountsMeasure`
- `Papers.arxiv_2610_33262.priorWeight`, `Papers.arxiv_2610_33262.lightAuditVarScale`,
  `Papers.arxiv_2610_33262.imputedConfusionMatrix`, `Papers.arxiv_2610_33262.empiricalQuantile`,
  `Papers.arxiv_2610_33262.bayesCredibleInterval`

## Source correspondence

- `appendices/confidence_sequences_appendices.tex` (`\label{app:linear}`, `\eqref{eq:pred-row}`,
  `\eqref{eq:pred-stratum}`), `sections/bayesian.tex`, and
  `appendices/algos_experiments.tex` (`app:bayes-settings`, `tab:bayes-settings`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Convexity Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_33262

/-! ### Private partition and shrinkage-ratio helpers -/

private lemma card_partition_fiber {α β : Type*} [Fintype β] [DecidableEq β] (S : Finset α)
    (f : α → β) : ∑ b : β, #{i ∈ S | f i = b} = S.card := by
  classical
  have hpart : S = Finset.univ.biUnion (fun b : β ↦ S.filter fun i ↦ f i = b) := by ext i; simp
  have hdisj : ∀ b₁ ∈ (Finset.univ : Finset β), ∀ b₂ ∈ (Finset.univ : Finset β), b₁ ≠ b₂ →
      Disjoint (S.filter fun i ↦ f i = b₁) (S.filter fun i ↦ f i = b₂) := fun b₁ _ b₂ _ hne ↦
    Finset.disjoint_left.mpr fun i h₁ h₂ ↦ by
      simp only [Finset.mem_filter] at h₁ h₂
      exact hne (h₁.2.symm.trans h₂.2)
  conv_rhs => rw [hpart, Finset.card_biUnion hdisj]

private lemma card_filter_partition_label {I L : Type*} [Fintype L] [DecidableEq L]
    (A : Finset I) (P : I → Prop) [DecidablePred P] (v : I → L) :
    ∑ s : L, #{i ∈ A | P i ∧ v i = s} = #{i ∈ A | P i} := by
  simpa [Finset.filter_filter] using card_partition_fiber (A.filter P) v

private lemma card_filter_partition_stratum {I L G : Type*} [Fintype I] [Fintype L] [Fintype G]
    [DecidableEq L] [DecidableEq G] (pop : LabeledPopulation I L G) (B : Finset I)
    (Q : I → Prop) [DecidablePred Q] (r : L) :
    #{i ∈ B | pop.submitted i = r ∧ Q i} =
      ∑ g ∈ Finset.univ.filter (fun g : G ↦ pop.stratumRow g = r),
        #{i ∈ B | pop.stratum i = g ∧ Q i} := by
  classical
  have hpart : B.filter (fun i ↦ pop.submitted i = r ∧ Q i) =
      (Finset.univ.filter (fun g : G ↦ pop.stratumRow g = r)).biUnion
        (fun g ↦ B.filter (fun i ↦ pop.stratum i = g ∧ Q i)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hB, hy, hq⟩ ↦ ⟨pop.stratum i, (pop.submitted_eq_stratumRow i).symm.trans hy,
      hB, rfl, hq⟩, fun ⟨g, hg, hB, hs, hq⟩ ↦ ⟨hB, (pop.submitted_eq_stratumRow i).trans
        (hs ▸ hg), hq⟩⟩
  have hdisj : ∀ g₁ ∈ Finset.univ.filter (fun g : G ↦ pop.stratumRow g = r),
      ∀ g₂ ∈ Finset.univ.filter (fun g : G ↦ pop.stratumRow g = r), g₁ ≠ g₂ →
      Disjoint (B.filter fun i ↦ pop.stratum i = g₁ ∧ Q i)
        (B.filter fun i ↦ pop.stratum i = g₂ ∧ Q i) := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun i h₁ h₂ ↦ by
      simp only [Finset.mem_filter] at h₁ h₂
      exact hne (h₁.2.1.symm.trans h₂.2.1)
  rw [hpart, Finset.card_biUnion hdisj]

private lemma shrinkageRatio_nonneg {L : Type*} [Fintype L] (c : L → ℕ) (κ : ℝ)
    (p : L → ℝ) (hκ : 0 < κ) (hp : ∀ s, 0 ≤ p s) (s : L) :
    0 ≤ ((c s : ℝ) + κ * p s) / ((∑ t : L, (c t : ℝ)) + κ) :=
  div_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg hκ.le (hp s)))
    (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hκ).le

private lemma shrinkageRatio_pos {L : Type*} [Fintype L] (c : L → ℕ) (κ : ℝ)
    (p : L → ℝ) (hκ : 0 < κ) (hp : ∀ s, 0 < p s) (s : L) :
    0 < ((c s : ℝ) + κ * p s) / ((∑ t : L, (c t : ℝ)) + κ) :=
  div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (mul_pos hκ (hp s)))
    (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hκ)

private lemma sum_shrinkageRatio {L : Type*} [Fintype L] (c : L → ℕ) (κ : ℝ)
    (p : L → ℝ) (hκ : 0 < κ) (hp : ∑ s : L, p s = 1) :
    ∑ s : L, ((c s : ℝ) + κ * p s) / ((∑ t : L, (c t : ℝ)) + κ) = 1 := by
  have hden : 0 < (∑ t : L, (c t : ℝ)) + κ :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hκ
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hp, mul_one, div_self hden.ne']

/-! ### Smoothed pooled verified-label shares and row priors -/

section PooledShares

variable {I L : Type*} [Fintype L] [DecidableEq L]

/-- General Dirichlet-smoothed pooled share `(α + O_{t-1, s}) / (|L| * α + #A)`. -/
noncomputable def smoothedPooledShare (α : ℝ) (v : I → L) (A : Finset I) (s : L) : ℝ :=
  (α + (auditedVerifiedCount v A s : ℝ)) / ((Fintype.card L : ℝ) * α + (A.card : ℝ))

lemma smoothedPooledShare_def (α : ℝ) (v : I → L) (A : Finset I) (s : L) :
    smoothedPooledShare α v A s =
      (α + (auditedVerifiedCount v A s : ℝ)) / ((Fintype.card L : ℝ) * α + (A.card : ℝ)) := by rfl

/-- Pooled verified-label share (`app:linear`): `\bar g_t(s) = (1/|L| + O_{t-1, s}) / (1 + #A)`.
-/
noncomputable def pooledVerifiedShare (v : I → L) (A : Finset I) (s : L) : ℝ :=
  (1 / (Fintype.card L : ℝ) + (auditedVerifiedCount v A s : ℝ)) / (1 + (A.card : ℝ))

lemma pooledVerifiedShare_def (v : I → L) (A : Finset I) (s : L) :
    pooledVerifiedShare v A s =
      (1 / (Fintype.card L : ℝ) + (auditedVerifiedCount v A s : ℝ)) / (1 + (A.card : ℝ)) := by rfl

/-- Add-one smoothed pooled share (`app:bayes-settings`): `(1 + O_{t-1, s}) / (|L| + #A)`. -/
noncomputable def addOnePooledShare (v : I → L) (A : Finset I) (s : L) : ℝ :=
  (1 + (auditedVerifiedCount v A s : ℝ)) / ((Fintype.card L : ℝ) + (A.card : ℝ))

lemma addOnePooledShare_def (v : I → L) (A : Finset I) (s : L) :
    addOnePooledShare v A s =
      (1 + (auditedVerifiedCount v A s : ℝ)) / ((Fintype.card L : ℝ) + (A.card : ℝ)) := by rfl

lemma pooledVerifiedShare_eq_smoothed [Nonempty L] (v : I → L) (A : Finset I) (s : L) :
    pooledVerifiedShare v A s = smoothedPooledShare (1 / (Fintype.card L : ℝ)) v A s := by
  have hL : (Fintype.card L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [pooledVerifiedShare_def, smoothedPooledShare_def, mul_one_div_cancel hL]

lemma addOnePooledShare_eq_smoothed (v : I → L) (A : Finset I) (s : L) :
    addOnePooledShare v A s = smoothedPooledShare 1 v A s := by
  simp [addOnePooledShare_def, smoothedPooledShare_def]

lemma smoothedPooledShare_pos [Nonempty L] {α : ℝ} (hα : 0 < α) (v : I → L) (A : Finset I)
    (s : L) : 0 < smoothedPooledShare α v A s := by
  have hL : (0 : ℝ) < Fintype.card L := Nat.cast_pos.mpr Fintype.card_pos
  rw [smoothedPooledShare_def]
  exact div_pos (add_pos_of_pos_of_nonneg hα (Nat.cast_nonneg _))
    (add_pos_of_pos_of_nonneg (mul_pos hL hα) (Nat.cast_nonneg _))

@[simp]
theorem sum_smoothedPooledShare [Nonempty L] {α : ℝ} (hα : 0 < α) (v : I → L) (A : Finset I) :
    ∑ s : L, smoothedPooledShare α v A s = 1 := by
  have hL : (0 : ℝ) < Fintype.card L := Nat.cast_pos.mpr Fintype.card_pos
  have hden : 0 < (Fintype.card L : ℝ) * α + (A.card : ℝ) :=
    add_pos_of_pos_of_nonneg (mul_pos hL hα) (Nat.cast_nonneg _)
  simp only [smoothedPooledShare_def, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hsum : (∑ s : L, (auditedVerifiedCount v A s : ℝ)) = (A.card : ℝ) := by
    exact_mod_cast sum_auditedVerifiedCount v A
  rw [hsum, div_self hden.ne']

lemma pooledVerifiedShare_pos [Nonempty L] (v : I → L) (A : Finset I) (s : L) :
    0 < pooledVerifiedShare v A s := by
  have hL : (0 : ℝ) < Fintype.card L := Nat.cast_pos.mpr Fintype.card_pos
  exact (pooledVerifiedShare_eq_smoothed v A s).symm ▸
    smoothedPooledShare_pos (one_div_pos.mpr hL) v A s

lemma pooledVerifiedShare_nonneg (v : I → L) (A : Finset I) (s : L) :
    0 ≤ pooledVerifiedShare v A s := by
  rw [pooledVerifiedShare_def]
  exact div_nonneg (add_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    (add_nonneg zero_le_one (Nat.cast_nonneg _))

@[simp]
theorem sum_pooledVerifiedShare [Nonempty L] (v : I → L) (A : Finset I) :
    ∑ s : L, pooledVerifiedShare v A s = 1 := by
  have hL : (0 : ℝ) < Fintype.card L := Nat.cast_pos.mpr Fintype.card_pos
  simp_rw [pooledVerifiedShare_eq_smoothed]
  exact sum_smoothedPooledShare (one_div_pos.mpr hL) v A

theorem pooledVerifiedShare_mem_stdSimplex [Nonempty L] (v : I → L) (A : Finset I) :
    pooledVerifiedShare v A ∈ Set.range (fun t : StdSimplex ℝ L ↦ ⇑t.weights) := by
  rw [StdSimplex.mem_range_toFun_comp_weights_iff]
  exact ⟨fun s ↦ pooledVerifiedShare_nonneg v A s, sum_pooledVerifiedShare v A⟩

lemma addOnePooledShare_pos [Nonempty L] (v : I → L) (A : Finset I) (s : L) :
    0 < addOnePooledShare v A s :=
  (addOnePooledShare_eq_smoothed v A s).symm ▸ smoothedPooledShare_pos one_pos v A s

@[simp]
theorem sum_addOnePooledShare [Nonempty L] (v : I → L) (A : Finset I) :
    ∑ s : L, addOnePooledShare v A s = 1 := by
  simp_rw [addOnePooledShare_eq_smoothed]; exact sum_smoothedPooledShare one_pos v A

theorem pooledVerifiedShare_eq_of_card_eq {v : I → L} {A : Finset I} {n : ℕ}
    (hcard : A.card = n) (s : L) :
    pooledVerifiedShare v A s =
      (1 / (Fintype.card L : ℝ) + (auditedVerifiedCount v A s : ℝ)) / (1 + (n : ℝ)) := by
  rw [pooledVerifiedShare_def, hcard]

end PooledShares

/-- On `IsAdaptiveAudit` with `n ≤ N`, the denominator `1 + #(audited n)` matches `1 + n`
from `app:linear` almost surely. -/
theorem pooledVerifiedShare_eq_of_card_le {I L G Ω : Type*} [Fintype I] [Fintype L] [Fintype G]
    [DecidableEq I] [DecidableEq L] [DecidableEq G] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {pop : LabeledPopulation I L G}
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (v : I → L) {n : ℕ}
    (hn : n ≤ Fintype.card I) (s : L) :
    ∀ᵐ ω ∂P, pooledVerifiedShare v (audited n ω) s =
      (1 / (Fintype.card L : ℝ) +
        ∑ r : L, (rowVerifiedCount pop v (audited n ω) r s : ℝ)) / (1 + (n : ℝ)) := by
  filter_upwards [hAudit.ae_audited_card_eq_min n] with ω hcard
  have hmin : (audited n ω).card = n := hcard.trans (Nat.min_eq_left hn)
  have hsum : (auditedVerifiedCount v (audited n ω) s : ℝ) =
      ∑ r : L, (rowVerifiedCount pop v (audited n ω) r s : ℝ) := by
    exact_mod_cast (sum_rowVerifiedCount_rows pop v (audited n ω) s).symm
  rw [pooledVerifiedShare_def, hmin, hsum]

section RowPrior

variable {L : Type*} [DecidableEq L]

/-- Row-level prior distribution `β e_r + (1 - β) \bar g` (`eq:pred-row`). -/
def rowPriorVec (β : ℝ) (r : L) (gbar : L → ℝ) (s : L) : ℝ :=
  β * (if s = r then 1 else 0) + (1 - β) * gbar s

lemma rowPriorVec_def (β : ℝ) (r : L) (gbar : L → ℝ) (s : L) :
    rowPriorVec β r gbar s = β * (if s = r then 1 else 0) + (1 - β) * gbar s := by rfl

lemma rowPriorVec_nonneg {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (r : L) {gbar : L → ℝ}
    (hg : ∀ s, 0 ≤ gbar s) (s : L) : 0 ≤ rowPriorVec β r gbar s := by
  rw [rowPriorVec_def]
  refine add_nonneg (mul_nonneg hβ0 ?_) (mul_nonneg (sub_nonneg.mpr hβ1) (hg s))
  split_ifs <;> norm_num

lemma rowPriorVec_pos {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (r : L) {gbar : L → ℝ}
    (hg : ∀ s, 0 < gbar s) (s : L) : 0 < rowPriorVec β r gbar s := by
  rw [rowPriorVec_def]
  refine add_pos_of_nonneg_of_pos (mul_nonneg hβ0 ?_) (mul_pos (sub_pos.mpr hβ1) (hg s))
  split_ifs <;> norm_num

@[simp]
theorem sum_rowPriorVec [Fintype L] (β : ℝ) (r : L) {gbar : L → ℝ} (hg : ∑ s : L, gbar s = 1) :
    ∑ s : L, rowPriorVec β r gbar s = 1 := by
  simp only [rowPriorVec_def, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, mul_one, hg]
  ring

theorem rowPriorVec_mem_stdSimplex [Fintype L] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (r : L)
    {gbar : L → ℝ} (hg0 : ∀ s, 0 ≤ gbar s) (hg1 : ∑ s : L, gbar s = 1) :
    rowPriorVec β r gbar ∈ Set.range (fun t : StdSimplex ℝ L ↦ ⇑t.weights) := by
  rw [StdSimplex.mem_range_toFun_comp_weights_iff]
  exact ⟨fun s ↦ rowPriorVec_nonneg hβ0 hβ1 r hg0 s, sum_rowPriorVec β r hg1⟩

end RowPrior

/-! ### Row/stratum totals and two-level shrinkage predictions (`eq:pred-row`, `eq:pred-stratum`) -/

section RowAndStratumPred

variable {I L G : Type*} [Fintype I] [Fintype L] [Fintype G] [DecidableEq L]

/-- Total audited records in submitted row `r`: `n_{r,t} = ∑_s A_{r,t}(s)` (`app:linear`). -/
def rowVerifiedTotal (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I) (r : L) : ℕ :=
  ∑ s : L, rowVerifiedCount pop v A r s

lemma rowVerifiedTotal_def (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I) (r : L) :
    rowVerifiedTotal pop v A r = ∑ s : L, rowVerifiedCount pop v A r s := by rfl

theorem rowVerifiedTotal_eq_card_filter (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) (r : L) : rowVerifiedTotal pop v A r = #{i ∈ A | pop.submitted i = r} := by
  classical
  simp only [rowVerifiedTotal_def, rowVerifiedCount_def]
  exact card_filter_partition_label A (fun i ↦ pop.submitted i = r) v

@[simp]
theorem sum_rowVerifiedTotal (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I) :
    ∑ r : L, rowVerifiedTotal pop v A r = A.card := by
  simp only [rowVerifiedTotal_def]
  rw [Finset.sum_comm]
  simp_rw [sum_rowVerifiedCount_rows, sum_auditedVerifiedCount]

/-- Row-level shrinkage prediction with explicit pooled composition `gbar`:
`(A_{r,t}(s) + κ_r (β e_r(s) + (1 - β) gbar(s))) / (n_{r,t} + κ_r)`. -/
noncomputable def rowShrinkagePredWith (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) (β κr : ℝ) (gbar : L → ℝ) (r s : L) : ℝ :=
  ((rowVerifiedCount pop v A r s : ℝ) + κr * rowPriorVec β r gbar s) /
    ((rowVerifiedTotal pop v A r : ℝ) + κr)

lemma rowShrinkagePredWith_def (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (β κr : ℝ) (gbar : L → ℝ) (r s : L) :
    rowShrinkagePredWith pop v A β κr gbar r s =
      ((rowVerifiedCount pop v A r s : ℝ) + κr * rowPriorVec β r gbar s) /
        ((rowVerifiedTotal pop v A r : ℝ) + κr) := by rfl

/-- Row-level shrinkage prediction `q_{r,t}` (`eq:pred-row`). -/
noncomputable def rowShrinkagePred (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (β κr : ℝ) (r s : L) : ℝ :=
  rowShrinkagePredWith pop v A β κr (pooledVerifiedShare v A) r s

lemma rowShrinkagePred_def (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (β κr : ℝ) (r s : L) :
    rowShrinkagePred pop v A β κr r s =
      ((rowVerifiedCount pop v A r s : ℝ) + κr * rowPriorVec β r (pooledVerifiedShare v A) s) /
        ((rowVerifiedTotal pop v A r : ℝ) + κr) := by rfl

lemma rowShrinkagePredWith_nonneg (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    {β κr : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hκ : 0 < κr) {gbar : L → ℝ}
    (hg : ∀ s, 0 ≤ gbar s) (r s : L) : 0 ≤ rowShrinkagePredWith pop v A β κr gbar r s := by
  rw [rowShrinkagePredWith_def, rowVerifiedTotal_def, Nat.cast_sum]
  exact shrinkageRatio_nonneg _ κr _ hκ (fun t ↦ rowPriorVec_nonneg hβ0 hβ1 r hg t) s

theorem sum_rowShrinkagePredWith (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (β : ℝ) {κr : ℝ} (hκ : 0 < κr) {gbar : L → ℝ} (hg : ∑ s : L, gbar s = 1) (r : L) :
    ∑ s : L, rowShrinkagePredWith pop v A β κr gbar r s = 1 := by
  simp_rw [rowShrinkagePredWith_def, rowVerifiedTotal_def, Nat.cast_sum]
  exact sum_shrinkageRatio _ κr _ hκ (sum_rowPriorVec β r hg)

lemma rowShrinkagePred_nonneg (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    {β κr : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hκ : 0 < κr) (r s : L) :
    0 ≤ rowShrinkagePred pop v A β κr r s :=
  rowShrinkagePredWith_nonneg pop v A hβ0 hβ1 hκ (fun t ↦ pooledVerifiedShare_nonneg v A t) r s

lemma rowShrinkagePred_pos (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    {β κr : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hκ : 0 < κr) (r s : L) :
    0 < rowShrinkagePred pop v A β κr r s := by
  let _ : Nonempty L := pop.nonemptyLabels
  rw [rowShrinkagePred_def, rowVerifiedTotal_def, Nat.cast_sum]
  exact shrinkageRatio_pos _ κr _ hκ
    (fun t ↦ rowPriorVec_pos hβ0 hβ1 r (fun u ↦ pooledVerifiedShare_pos v A u) t) s

@[simp]
theorem sum_rowShrinkagePred (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (β : ℝ) {κr : ℝ} (hκ : 0 < κr) (r : L) :
    ∑ s : L, rowShrinkagePred pop v A β κr r s = 1 := by
  let _ : Nonempty L := pop.nonemptyLabels
  exact sum_rowShrinkagePredWith pop v A β hκ (sum_pooledVerifiedShare v A) r

theorem rowShrinkagePred_mem_stdSimplex (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) {β κr : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hκ : 0 < κr) (r : L) :
    rowShrinkagePred pop v A β κr r ∈ Set.range (fun t : StdSimplex ℝ L ↦ ⇑t.weights) := by
  rw [StdSimplex.mem_range_toFun_comp_weights_iff]
  exact ⟨fun s ↦ rowShrinkagePred_nonneg pop v A hβ0 hβ1 hκ r s,
    sum_rowShrinkagePred pop v A β hκ r⟩

lemma rowShrinkagePred_le_one (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    {β κr : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hκ : 0 < κr) (r s : L) :
    rowShrinkagePred pop v A β κr r s ≤ 1 := by
  rw [← sum_rowShrinkagePred pop v A β hκ r]
  exact Finset.single_le_sum (fun t _ ↦ rowShrinkagePred_nonneg pop v A hβ0 hβ1 hκ r t)
    (Finset.mem_univ s)

section StratumPred

variable [DecidableEq G]

/-- Total audited records in stratum `g`: `n_{g,t} = ∑_s A_{g,t}(s)` (`app:linear`,
`app:bayes-settings`). -/
def stratumVerifiedTotal (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I) (g : G) :
    ℕ := ∑ s : L, stratumVerifiedCount pop v A g s

lemma stratumVerifiedTotal_def (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (g : G) : stratumVerifiedTotal pop v A g = ∑ s : L, stratumVerifiedCount pop v A g s := by
  rfl

theorem stratumVerifiedTotal_eq_card_filter (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) (g : G) : stratumVerifiedTotal pop v A g = #{i ∈ A | pop.stratum i = g} := by
  classical
  simp only [stratumVerifiedTotal_def, stratumVerifiedCount_def]
  exact card_filter_partition_label A (fun i ↦ pop.stratum i = g) v

@[simp]
theorem sum_stratumVerifiedTotal (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I) :
    ∑ g : G, stratumVerifiedTotal pop v A g = A.card := by
  simp_rw [stratumVerifiedTotal_eq_card_filter]
  exact card_partition_fiber A pop.stratum

theorem stratumVerifiedTotal_add_remSize [DecidableEq I] (pop : LabeledPopulation I L G)
    (v : I → L) (A : Finset I) (g : G) :
    stratumVerifiedTotal pop v A g + remSize pop A g = #{i : I | pop.stratum i = g} := by
  rw [stratumVerifiedTotal_eq_card_filter, remSize_def, remRecords_def]
  have hdisj : Disjoint (A.filter fun i ↦ pop.stratum i = g)
      (Finset.univ.filter fun i ↦ pop.stratum i = g ∧ i ∉ A) :=
    Finset.disjoint_left.mpr fun i h₁ h₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂; exact h₂.2 h₁.1
  have hunion : A.filter (fun i ↦ pop.stratum i = g) ∪
      Finset.univ.filter (fun i ↦ pop.stratum i = g ∧ i ∉ A) =
      Finset.univ.filter (fun i ↦ pop.stratum i = g) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Stratum-level shrinkage prediction with explicit row predictions `qRow`:
`(A_{g,t}(s) + κ_c qRow(r(g), s)) / (n_{g,t} + κ_c)`. -/
noncomputable def stratumShrinkagePredWith (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) (κc : ℝ) (qRow : L → L → ℝ) (g : G) (s : L) : ℝ :=
  ((stratumVerifiedCount pop v A g s : ℝ) + κc * qRow (pop.stratumRow g) s) /
    ((stratumVerifiedTotal pop v A g : ℝ) + κc)

lemma stratumShrinkagePredWith_def (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (κc : ℝ) (qRow : L → L → ℝ) (g : G) (s : L) :
    stratumShrinkagePredWith pop v A κc qRow g s =
      ((stratumVerifiedCount pop v A g s : ℝ) + κc * qRow (pop.stratumRow g) s) /
        ((stratumVerifiedTotal pop v A g : ℝ) + κc) := by rfl

/-- Stratum-level shrinkage prediction `q_{g,t}` (`eq:pred-stratum`). -/
noncomputable def stratumShrinkagePred (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (β κr κc : ℝ) (g : G) (s : L) : ℝ :=
  stratumShrinkagePredWith pop v A κc (rowShrinkagePred pop v A β κr) g s

lemma stratumShrinkagePred_def (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (β κr κc : ℝ) (g : G) (s : L) :
    stratumShrinkagePred pop v A β κr κc g s =
      ((stratumVerifiedCount pop v A g s : ℝ) +
          κc * rowShrinkagePred pop v A β κr (pop.stratumRow g) s) /
        ((stratumVerifiedTotal pop v A g : ℝ) + κc) := by rfl

lemma stratumShrinkagePredWith_nonneg (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    {κc : ℝ} (hκ : 0 < κc) {qRow : L → L → ℝ} (hq : ∀ r s, 0 ≤ qRow r s) (g : G) (s : L) :
    0 ≤ stratumShrinkagePredWith pop v A κc qRow g s := by
  rw [stratumShrinkagePredWith_def, stratumVerifiedTotal_def, Nat.cast_sum]
  exact shrinkageRatio_nonneg _ κc _ hκ (hq _) s

theorem sum_stratumShrinkagePredWith (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    {κc : ℝ} (hκ : 0 < κc) {qRow : L → L → ℝ} (hq : ∀ r, ∑ s : L, qRow r s = 1) (g : G) :
    ∑ s : L, stratumShrinkagePredWith pop v A κc qRow g s = 1 := by
  simp_rw [stratumShrinkagePredWith_def, stratumVerifiedTotal_def, Nat.cast_sum]
  exact sum_shrinkageRatio _ κc _ hκ (hq (pop.stratumRow g))

lemma stratumShrinkagePred_nonneg (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    {β κr κc : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hκr : 0 < κr) (hκc : 0 < κc) (g : G) (s : L) :
    0 ≤ stratumShrinkagePred pop v A β κr κc g s :=
  stratumShrinkagePredWith_nonneg pop v A hκc
    (fun r t ↦ rowShrinkagePred_nonneg pop v A hβ0 hβ1 hκr r t) g s

lemma stratumShrinkagePred_pos (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    {β κr κc : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hκr : 0 < κr) (hκc : 0 < κc) (g : G) (s : L) :
    0 < stratumShrinkagePred pop v A β κr κc g s := by
  rw [stratumShrinkagePred_def, stratumVerifiedTotal_def, Nat.cast_sum]
  exact shrinkageRatio_pos _ κc _ hκc
    (fun t ↦ rowShrinkagePred_pos pop v A hβ0 hβ1 hκr (pop.stratumRow g) t) s

@[simp]
theorem sum_stratumShrinkagePred (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (β : ℝ) {κr κc : ℝ} (hκr : 0 < κr) (hκc : 0 < κc) (g : G) :
    ∑ s : L, stratumShrinkagePred pop v A β κr κc g s = 1 :=
  sum_stratumShrinkagePredWith pop v A hκc (sum_rowShrinkagePred pop v A β hκr) g

theorem stratumShrinkagePred_mem_stdSimplex (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) {β κr κc : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hκr : 0 < κr) (hκc : 0 < κc)
    (g : G) :
    stratumShrinkagePred pop v A β κr κc g ∈ Set.range (fun t : StdSimplex ℝ L ↦ ⇑t.weights) := by
  rw [StdSimplex.mem_range_toFun_comp_weights_iff]
  exact ⟨fun s ↦ stratumShrinkagePred_nonneg pop v A hβ0 hβ1 hκr hκc g s,
    sum_stratumShrinkagePred pop v A β hκr hκc g⟩

lemma stratumShrinkagePred_le_one (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    {β κr κc : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hκr : 0 < κr) (hκc : 0 < κc) (g : G) (s : L) :
    stratumShrinkagePred pop v A β κr κc g s ≤ 1 := by
  rw [← sum_stratumShrinkagePred pop v A β hκr hκc g]
  exact Finset.single_le_sum
    (fun t _ ↦ stratumShrinkagePred_nonneg pop v A hβ0 hβ1 hκr hκc g t) (Finset.mem_univ s)

end StratumPred

end RowAndStratumPred

/-! ### `ℱ n`-predictability under `IsAdaptiveAudit` and parameter presets -/

section Predictability

variable {I L G Ω : Type*} [Fintype I] [Fintype L] [Fintype G] [DecidableEq I] [DecidableEq G]
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
  {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I}
  {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}

private lemma sm_div_pred {f g : Ω → ℝ} {m : MeasurableSpace Ω}
    (hf : StronglyMeasurable[m] f) (hg : StronglyMeasurable[m] g) :
    StronglyMeasurable[m] (fun ω ↦ f ω / g ω) := by
  simpa only [div_eq_mul_inv] using hf.fun_mul hg.fun_inv₀

private lemma stronglyMeasurable_card_audited_filter
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ)
    (Q : I → Prop) [DecidablePred Q] :
    StronglyMeasurable[ℱ n] (fun ω ↦ (#((audited n ω).filter Q) : ℝ)) := by
  have heq : (fun ω ↦ (#((audited n ω).filter Q) : ℝ)) =
      fun ω ↦ ∑ i ∈ audited n ω, if Q i then (1 : ℝ) else 0 := by
    ext ω; rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [heq]
  exact hAudit.stronglyMeasurable_sum_audited n fun _ ↦ stronglyMeasurable_const

lemma IsAdaptiveAudit.stronglyMeasurable_audited_card
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) :
    StronglyMeasurable[ℱ n] (fun ω ↦ ((audited n ω).card : ℝ)) := by
  have heq : (fun ω ↦ ((audited n ω).card : ℝ)) =
      fun ω ↦ (#((audited n ω).filter fun _ ↦ True) : ℝ) := by ext ω; simp
  rw [heq]
  exact stronglyMeasurable_card_audited_filter hAudit n (fun _ ↦ True)

section WithDecidableL

variable [DecidableEq L]

lemma IsAdaptiveAudit.stronglyMeasurable_auditedVerifiedCount
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (v : I → L) (s : L) :
    StronglyMeasurable[ℱ n] (fun ω ↦ (auditedVerifiedCount v (audited n ω) s : ℝ)) := by
  simp_rw [auditedVerifiedCount_def]
  exact stronglyMeasurable_card_audited_filter hAudit n (fun i ↦ v i = s)

lemma IsAdaptiveAudit.stronglyMeasurable_rowVerifiedCount
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (v : I → L) (r s : L) :
    StronglyMeasurable[ℱ n] (fun ω ↦ (rowVerifiedCount pop v (audited n ω) r s : ℝ)) := by
  simp_rw [rowVerifiedCount_def]
  exact stronglyMeasurable_card_audited_filter hAudit n (fun i ↦ pop.submitted i = r ∧ v i = s)

lemma IsAdaptiveAudit.stronglyMeasurable_stratumVerifiedCount
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (v : I → L) (g : G) (s : L) :
    StronglyMeasurable[ℱ n] (fun ω ↦ (stratumVerifiedCount pop v (audited n ω) g s : ℝ)) := by
  simp_rw [stratumVerifiedCount_def]
  exact stronglyMeasurable_card_audited_filter hAudit n (fun i ↦ pop.stratum i = g ∧ v i = s)

lemma IsAdaptiveAudit.stronglyMeasurable_rowVerifiedTotal
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (v : I → L) (r : L) :
    StronglyMeasurable[ℱ n] (fun ω ↦ (rowVerifiedTotal pop v (audited n ω) r : ℝ)) := by
  simp_rw [rowVerifiedTotal_def, Nat.cast_sum]
  exact Finset.stronglyMeasurable_fun_sum _ fun s _ ↦
    hAudit.stronglyMeasurable_rowVerifiedCount n v r s

lemma IsAdaptiveAudit.stronglyMeasurable_stratumVerifiedTotal
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (v : I → L) (g : G) :
    StronglyMeasurable[ℱ n] (fun ω ↦ (stratumVerifiedTotal pop v (audited n ω) g : ℝ)) := by
  simp_rw [stratumVerifiedTotal_def, Nat.cast_sum]
  exact Finset.stronglyMeasurable_fun_sum _ fun s _ ↦
    hAudit.stronglyMeasurable_stratumVerifiedCount n v g s

theorem IsAdaptiveAudit.stronglyMeasurable_pooledVerifiedShare
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (v : I → L) (s : L) :
    StronglyMeasurable[ℱ n] (fun ω ↦ pooledVerifiedShare v (audited n ω) s) := by
  simp_rw [pooledVerifiedShare_def]
  exact sm_div_pred
    (stronglyMeasurable_const.fun_add (hAudit.stronglyMeasurable_auditedVerifiedCount n v s))
    (stronglyMeasurable_const.fun_add (hAudit.stronglyMeasurable_audited_card n))

theorem IsAdaptiveAudit.stronglyMeasurable_addOnePooledShare
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (v : I → L) (s : L) :
    StronglyMeasurable[ℱ n] (fun ω ↦ addOnePooledShare v (audited n ω) s) := by
  simp_rw [addOnePooledShare_def]
  exact sm_div_pred
    (stronglyMeasurable_const.fun_add (hAudit.stronglyMeasurable_auditedVerifiedCount n v s))
    (stronglyMeasurable_const.fun_add (hAudit.stronglyMeasurable_audited_card n))

theorem IsAdaptiveAudit.stronglyMeasurable_rowShrinkagePredWith
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (v : I → L) (β κr : ℝ)
    {gbar : Ω → L → ℝ} (hg : ∀ s, StronglyMeasurable[ℱ n] (fun ω ↦ gbar ω s)) (r s : L) :
    StronglyMeasurable[ℱ n]
      (fun ω ↦ rowShrinkagePredWith pop v (audited n ω) β κr (gbar ω) r s) := by
  simp_rw [rowShrinkagePredWith_def, rowPriorVec_def]
  have hprior : StronglyMeasurable[ℱ n]
      (fun ω ↦ β * (if s = r then (1 : ℝ) else 0) + (1 - β) * gbar ω s) :=
    stronglyMeasurable_const.fun_add (stronglyMeasurable_const.fun_mul (hg s))
  exact sm_div_pred
    ((hAudit.stronglyMeasurable_rowVerifiedCount n v r s).fun_add
      (stronglyMeasurable_const.fun_mul hprior))
    ((hAudit.stronglyMeasurable_rowVerifiedTotal n v r).fun_add stronglyMeasurable_const)

theorem IsAdaptiveAudit.stronglyMeasurable_rowShrinkagePred
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (v : I → L) (β κr : ℝ)
    (r s : L) :
    StronglyMeasurable[ℱ n] (fun ω ↦ rowShrinkagePred pop v (audited n ω) β κr r s) :=
  hAudit.stronglyMeasurable_rowShrinkagePredWith n v β κr
    (hAudit.stronglyMeasurable_pooledVerifiedShare n v) r s

theorem IsAdaptiveAudit.stronglyMeasurable_stratumShrinkagePredWith
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (v : I → L) (κc : ℝ)
    {qRow : Ω → L → L → ℝ} (hq : ∀ r s, StronglyMeasurable[ℱ n] (fun ω ↦ qRow ω r s))
    (g : G) (s : L) :
    StronglyMeasurable[ℱ n]
      (fun ω ↦ stratumShrinkagePredWith pop v (audited n ω) κc (qRow ω) g s) := by
  simp_rw [stratumShrinkagePredWith_def]
  exact sm_div_pred
    ((hAudit.stronglyMeasurable_stratumVerifiedCount n v g s).fun_add
      (stronglyMeasurable_const.fun_mul (hq (pop.stratumRow g) s)))
    ((hAudit.stronglyMeasurable_stratumVerifiedTotal n v g).fun_add stronglyMeasurable_const)

theorem IsAdaptiveAudit.stronglyMeasurable_stratumShrinkagePred
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (v : I → L) (β κr κc : ℝ)
    (g : G) (s : L) :
    StronglyMeasurable[ℱ n]
      (fun ω ↦ stratumShrinkagePred pop v (audited n ω) β κr κc g s) :=
  hAudit.stronglyMeasurable_stratumShrinkagePredWith n v κc
    (hAudit.stronglyMeasurable_rowShrinkagePred n v β κr) g s

/-- Using `stratumShrinkagePred` as the predictable predictor keeps the IPW observation `Z_t`
conditionally unbiased for `linearScore pop D v`. -/
theorem IsAdaptiveAudit.ipwObs_condExp_eq_stratumShrinkagePred [IsProbabilityMeasure P]
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (D : L → L → ℝ) (v : I → L)
    {β κr κc : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hκr : 0 < κr) (hκc : 0 < κc) :
    P[(fun ω ↦ ipwObsAt pop D v (audited n ω)
        (stratumShrinkagePred pop v (audited n ω) β κr κc) (pi n ω) (rec n ω)) | ℱ n] =ᵐ[P]
      fun _ ↦ linearScore pop D v := by
  refine ipwObs_condExp_eq hAudit n D v
    (hAudit.stronglyMeasurable_stratumShrinkagePred n v β κr κc) ⟨1, Eventually.of_forall ?_⟩
  intro ω g s
  exact abs_le.mpr
    ⟨by linarith [stratumShrinkagePred_nonneg pop v (audited n ω) hβ0 hβ1 hκr hκc g s],
     stratumShrinkagePred_le_one pop v (audited n ω) hβ0 hβ1 hκr hκc g s⟩

end WithDecidableL

end Predictability

section Presets

variable {I L G : Type*} [Fintype I] [Fintype L] [Fintype G] [DecidableEq L] [DecidableEq G]

/-- Kenya preset (`app:linear`): `β = 0.8`, `κ_r = 2`, `κ_c = 1`. -/
theorem kenya_preset_valid (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I) (g : G) :
    stratumShrinkagePred pop v A (4 / 5 : ℝ) 2 1 g ∈
      Set.range (fun t : StdSimplex ℝ L ↦ ⇑t.weights) :=
  stratumShrinkagePred_mem_stdSimplex pop v A (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) g

/-- At `t = 1` (`A = ∅`), the Kenya preset places `0.8` on `r(g)` and `0.2 / |L|` uniformly. -/
theorem kenya_preset_empty (pop : LabeledPopulation I L G) (v : I → L) (g : G) (s : L) :
    stratumShrinkagePred pop v ∅ (4 / 5 : ℝ) 2 1 g s =
      (4 / 5 : ℝ) * (if s = pop.stratumRow g then 1 else 0) +
        (1 / 5 : ℝ) * (1 / (Fintype.card L : ℝ)) := by
  have hr : ∀ r t, rowVerifiedCount pop v ∅ r t = 0 := fun r t ↦ by simp [rowVerifiedCount_def]
  have hs : ∀ t, stratumVerifiedCount pop v ∅ g t = 0 := fun t ↦ by
    simp [stratumVerifiedCount_def]
  simp only [stratumShrinkagePred_def, rowShrinkagePred_def, stratumVerifiedTotal_def,
    rowVerifiedTotal_def, hr, hs, Nat.cast_zero, Finset.sum_const_zero, zero_add,
    pooledVerifiedShare_def, auditedVerifiedCount_empty, Finset.card_empty, add_zero,
    rowPriorVec_def]
  ring

/-- Bayesian preset (`app:bayes-settings`): `β = 0.5`, `κ_r = 2`, `κ_c = 0.5` with add-one
smoothed pooled composition `addOnePooledShare`. -/
theorem bayesian_preset_valid (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (g : G) :
    stratumShrinkagePredWith pop v A (1 / 2 : ℝ)
        (rowShrinkagePredWith pop v A (1 / 2 : ℝ) 2 (addOnePooledShare v A)) g ∈
      Set.range (fun t : StdSimplex ℝ L ↦ ⇑t.weights) := by
  let _ : Nonempty L := pop.nonemptyLabels
  rw [StdSimplex.mem_range_toFun_comp_weights_iff]
  refine ⟨fun s ↦ stratumShrinkagePredWith_nonneg pop v A (by norm_num) ?_ g s,
    sum_stratumShrinkagePredWith pop v A (by norm_num) ?_ g⟩
  · exact fun r s ↦ rowShrinkagePredWith_nonneg pop v A (by norm_num) (by norm_num) (by norm_num)
      (fun t ↦ (addOnePooledShare_pos v A t).le) r s
  · exact fun r ↦ sum_rowShrinkagePredWith pop v A (1 / 2 : ℝ) (by norm_num)
      (sum_addOnePooledShare v A) r

end Presets

/-! ### Hierarchical Dirichlet–multinomial Bayesian model (`sec:bayes`) -/

section HierarchicalBayes

variable {I L G : Type*} [Fintype I] [Fintype L] [Fintype G] [DecidableEq L]

/-- Row-level Dirichlet posterior concentration `κ_r (β e_r + (1 - β) \bar g) + A_{r,t}`. -/
noncomputable def rowPosteriorConc (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (β κr : ℝ) (gbar : L → ℝ) (r s : L) : ℝ :=
  κr * rowPriorVec β r gbar s + (rowVerifiedCount pop v A r s : ℝ)

lemma rowPosteriorConc_def (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (β κr : ℝ) (gbar : L → ℝ) (r s : L) :
    rowPosteriorConc pop v A β κr gbar r s =
      κr * rowPriorVec β r gbar s + (rowVerifiedCount pop v A r s : ℝ) := by rfl

lemma rowPosteriorConc_pos (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    {β κr : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hκ : 0 < κr) {gbar : L → ℝ}
    (hg : ∀ s, 0 < gbar s) (r s : L) : 0 < rowPosteriorConc pop v A β κr gbar r s := by
  rw [rowPosteriorConc_def]
  exact add_pos_of_pos_of_nonneg (mul_pos hκ (rowPriorVec_pos hβ0 hβ1 r hg s))
    (Nat.cast_nonneg _)

@[simp]
theorem sum_rowPosteriorConc (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (β κr : ℝ) {gbar : L → ℝ} (hg : ∑ s : L, gbar s = 1) (r : L) :
    ∑ s : L, rowPosteriorConc pop v A β κr gbar r s = (rowVerifiedTotal pop v A r : ℝ) + κr := by
  simp only [rowPosteriorConc_def, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_rowPriorVec β r hg, mul_one, rowVerifiedTotal_def, Nat.cast_sum]
  ring

/-- Row-level Dirichlet posterior measure on `EuclideanSpace ℝ L` (`sec:bayes`). -/
noncomputable def rowPosteriorMeasure (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (β κr : ℝ) (gbar : L → ℝ) (r : L) : Measure (EuclideanSpace ℝ L) :=
  TauCeti.Probability.dirichletMeasure (rowPosteriorConc pop v A β κr gbar r)

lemma rowPosteriorMeasure_def (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (β κr : ℝ) (gbar : L → ℝ) (r : L) :
    rowPosteriorMeasure pop v A β κr gbar r =
      TauCeti.Probability.dirichletMeasure (rowPosteriorConc pop v A β κr gbar r) := by rfl

theorem isProbabilityMeasure_rowPosteriorMeasure (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) {β κr : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hκ : 0 < κr) {gbar : L → ℝ}
    (hg : ∀ s, 0 < gbar s) (r : L) :
    IsProbabilityMeasure (rowPosteriorMeasure pop v A β κr gbar r) := by
  let _ : Nonempty L := pop.nonemptyLabels
  rw [rowPosteriorMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_dirichletMeasure
    (rowPosteriorConc_pos pop v A hβ0 hβ1 hκ hg r)

/-- **Row posterior mean identity (`app:linear`, `sec:bayes`)**: the mean of the row-level
Dirichlet posterior equals `rowShrinkagePredWith`. -/
@[simp]
theorem integral_eval_rowPosteriorMeasure (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) {β κr : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hκ : 0 < κr) {gbar : L → ℝ}
    (hg0 : ∀ t, 0 < gbar t) (hg1 : ∑ t : L, gbar t = 1) (r s : L) :
    ∫ θ, θ s ∂rowPosteriorMeasure pop v A β κr gbar r =
      rowShrinkagePredWith pop v A β κr gbar r s := by
  rw [rowPosteriorMeasure_def,
    TauCeti.Probability.integral_eval_dirichletMeasure
      (rowPosteriorConc_pos pop v A hβ0 hβ1 hκ hg0 r) s,
    sum_rowPosteriorConc pop v A β κr hg1 r, rowPosteriorConc_def, rowShrinkagePredWith_def]
  ring_nf

/-- Specialization of `integral_eval_rowPosteriorMeasure` to `pooledVerifiedShare`, recovering
`q_{r,t}` (`eq:pred-row`). -/
theorem integral_eval_rowPosteriorMeasure_pooled (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) {β κr : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hκ : 0 < κr) (r s : L) :
    ∫ θ, θ s ∂rowPosteriorMeasure pop v A β κr (pooledVerifiedShare v A) r =
      rowShrinkagePred pop v A β κr r s := by
  let _ : Nonempty L := pop.nonemptyLabels
  exact integral_eval_rowPosteriorMeasure pop v A hβ0 hβ1 hκ
    (fun t ↦ pooledVerifiedShare_pos v A t) (sum_pooledVerifiedShare v A) r s

section StratumBayes

variable [DecidableEq G]

/-- Stratum-level Dirichlet posterior concentration `κ_c θ_r + A_{g,t}`. -/
noncomputable def stratumPosteriorConc (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (κc : ℝ) (θr : L → ℝ) (g : G) (s : L) : ℝ :=
  κc * θr s + (stratumVerifiedCount pop v A g s : ℝ)

lemma stratumPosteriorConc_def (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (κc : ℝ) (θr : L → ℝ) (g : G) (s : L) :
    stratumPosteriorConc pop v A κc θr g s =
      κc * θr s + (stratumVerifiedCount pop v A g s : ℝ) := by rfl

lemma stratumPosteriorConc_pos (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    {κc : ℝ} (hκ : 0 < κc) {θr : L → ℝ} (hθ : ∀ s, 0 < θr s) (g : G) (s : L) :
    0 < stratumPosteriorConc pop v A κc θr g s := by
  rw [stratumPosteriorConc_def]
  exact add_pos_of_pos_of_nonneg (mul_pos hκ (hθ s)) (Nat.cast_nonneg _)

@[simp]
theorem sum_stratumPosteriorConc (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (κc : ℝ) {θr : L → ℝ} (hθ : ∑ s : L, θr s = 1) (g : G) :
    ∑ s : L, stratumPosteriorConc pop v A κc θr g s =
      (stratumVerifiedTotal pop v A g : ℝ) + κc := by
  simp only [stratumPosteriorConc_def, Finset.sum_add_distrib, ← Finset.mul_sum, hθ, mul_one,
    stratumVerifiedTotal_def, Nat.cast_sum]
  ring

/-- Stratum-level Dirichlet posterior measure `θ_g | θ_{r(g)}` (`sec:bayes`). -/
noncomputable def stratumPosteriorMeasure (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) (κc : ℝ) (θr : L → ℝ) (g : G) : Measure (EuclideanSpace ℝ L) :=
  TauCeti.Probability.dirichletMeasure (stratumPosteriorConc pop v A κc θr g)

lemma stratumPosteriorMeasure_def (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (κc : ℝ) (θr : L → ℝ) (g : G) :
    stratumPosteriorMeasure pop v A κc θr g =
      TauCeti.Probability.dirichletMeasure (stratumPosteriorConc pop v A κc θr g) := by rfl

theorem isProbabilityMeasure_stratumPosteriorMeasure (pop : LabeledPopulation I L G)
    (v : I → L) (A : Finset I) {κc : ℝ} (hκ : 0 < κc) {θr : L → ℝ}
    (hθ : ∀ s, 0 < θr s) (g : G) :
    IsProbabilityMeasure (stratumPosteriorMeasure pop v A κc θr g) := by
  let _ : Nonempty L := pop.nonemptyLabels
  rw [stratumPosteriorMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_dirichletMeasure
    (stratumPosteriorConc_pos pop v A hκ hθ g)

/-- **Stratum posterior mean identity (`app:linear`, `sec:bayes`)**: conditional on `θ_r`, the
Dirichlet posterior mean of `θ_g(s)` equals `(A_{g,t}(s) + κ_c θ_r(s)) / (n_{g,t} + κ_c)`. -/
@[simp]
theorem integral_eval_stratumPosteriorMeasure (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) {κc : ℝ} (hκ : 0 < κc) {θr : L → ℝ} (hθ0 : ∀ t, 0 < θr t)
    (hθ1 : ∑ t : L, θr t = 1) (g : G) (s : L) :
    ∫ θ, θ s ∂stratumPosteriorMeasure pop v A κc θr g =
      ((stratumVerifiedCount pop v A g s : ℝ) + κc * θr s) /
        ((stratumVerifiedTotal pop v A g : ℝ) + κc) := by
  rw [stratumPosteriorMeasure_def,
    TauCeti.Probability.integral_eval_dirichletMeasure
      (stratumPosteriorConc_pos pop v A hκ hθ0 g) s,
    sum_stratumPosteriorConc pop v A κc hθ1 g, stratumPosteriorConc_def]
  ring_nf

/-- When centered at `q_{r(g), t}`, the stratum posterior mean recovers `stratumShrinkagePred`
(`eq:pred-stratum`). -/
theorem integral_eval_stratumPosteriorMeasure_plugIn (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) {β κr κc : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hκr : 0 < κr) (hκc : 0 < κc)
    (g : G) (s : L) :
    ∫ θ, θ s ∂stratumPosteriorMeasure pop v A κc
        (rowShrinkagePred pop v A β κr (pop.stratumRow g)) g =
      stratumShrinkagePred pop v A β κr κc g s := by
  rw [integral_eval_stratumPosteriorMeasure pop v A hκc
      (fun t ↦ rowShrinkagePred_pos pop v A hβ0 hβ1 hκr (pop.stratumRow g) t)
      (sum_rowShrinkagePred pop v A β hκr (pop.stratumRow g)) g s,
    stratumShrinkagePred_def]

/-- Predictive Dirichlet–multinomial law of remaining verified counts in stratum `g` conditional
on `θ_r` (`sec:bayes`): `DirMult(M_{g,t}, κ_c θ_r + A_{g,t})`. -/
noncomputable def stratumRemCountsMeasure [DecidableEq I] (pop : LabeledPopulation I L G)
    (v : I → L) (A : Finset I) (κc : ℝ) (θr : L → ℝ) (g : G) : Measure (L → ℕ) :=
  let _ : Nonempty L := pop.nonemptyLabels
  TauCeti.Probability.dirichletMultinomialMeasure (remSize pop A g)
    (stratumPosteriorConc pop v A κc θr g)

lemma stratumRemCountsMeasure_def [DecidableEq I] (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) (κc : ℝ) (θr : L → ℝ) (g : G) :
    stratumRemCountsMeasure pop v A κc θr g =
      let _ : Nonempty L := pop.nonemptyLabels
      TauCeti.Probability.dirichletMultinomialMeasure (remSize pop A g)
        (stratumPosteriorConc pop v A κc θr g) := by rfl

theorem isProbabilityMeasure_stratumRemCountsMeasure [DecidableEq I]
    (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I) {κc : ℝ} (hκ : 0 < κc)
    {θr : L → ℝ} (hθ : ∀ s, 0 < θr s) (g : G) :
    IsProbabilityMeasure (stratumRemCountsMeasure pop v A κc θr g) := by
  let _ : Nonempty L := pop.nonemptyLabels
  rw [stratumRemCountsMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_dirichletMultinomialMeasure
    (stratumPosteriorConc_pos pop v A hκ hθ g) (remSize pop A g)

/-- Expected Euclidean vector of remaining verified counts in stratum `g`. -/
theorem integral_id_map_stratumRemCountsMeasure [DecidableEq I] (pop : LabeledPopulation I L G)
    (v : I → L) (A : Finset I) {κc : ℝ} (hκ : 0 < κc) {θr : L → ℝ} (hθ0 : ∀ t, 0 < θr t)
    (hθ1 : ∑ t : L, θr t = 1) (g : G) :
    ∫ z, z ∂((stratumRemCountsMeasure pop v A κc θr g).map
        TauCeti.Probability.multinomialToEuclidean) =
      (EuclideanSpace.equiv L ℝ).symm (fun s ↦
        (remSize pop A g : ℝ) *
          (((stratumVerifiedCount pop v A g s : ℝ) + κc * θr s) /
            ((stratumVerifiedTotal pop v A g : ℝ) + κc))) := by
  let _ : Nonempty L := pop.nonemptyLabels
  rw [stratumRemCountsMeasure_def,
    TauCeti.Probability.integral_id_map_multinomialToEuclidean_dirichletMultinomialMeasure
      (stratumPosteriorConc_pos pop v A hκ hθ0 g) (remSize pop A g)]
  congr 1; ext s
  rw [sum_stratumPosteriorConc pop v A κc hθ1 g, stratumPosteriorConc_def]
  ring_nf

/-- Expected remaining verified count of label `s` in stratum `g`. -/
theorem integral_stratumRemCountsMeasure [DecidableEq I] (pop : LabeledPopulation I L G)
    (v : I → L) (A : Finset I) {κc : ℝ} (hκ : 0 < κc) {θr : L → ℝ} (hθ0 : ∀ t, 0 < θr t)
    (hθ1 : ∑ t : L, θr t = 1) (g : G) (s : L) :
    ∫ k, (k s : ℝ) ∂stratumRemCountsMeasure pop v A κc θr g =
      (remSize pop A g : ℝ) *
        (((stratumVerifiedCount pop v A g s : ℝ) + κc * θr s) /
          ((stratumVerifiedTotal pop v A g : ℝ) + κc)) := by
  let _ : Nonempty L := pop.nonemptyLabels
  have _ : IsProbabilityMeasure
      ((TauCeti.Probability.dirichletMultinomialMeasure (remSize pop A g)
        (stratumPosteriorConc pop v A κc θr g)).map
          TauCeti.Probability.multinomialToEuclidean) :=
    let _ := TauCeti.Probability.isProbabilityMeasure_dirichletMultinomialMeasure
      (stratumPosteriorConc_pos pop v A hκ hθ0 g) (remSize pop A g)
    (Measure.isProbabilityMeasure_map_iff
      TauCeti.Probability.measurable_multinomialToEuclidean.aemeasurable).mpr inferInstance
  have hint : Integrable id ((stratumRemCountsMeasure pop v A κc θr g).map
      TauCeti.Probability.multinomialToEuclidean) := by
    rw [stratumRemCountsMeasure_def]
    exact (TauCeti.Probability.memLp_id_map_multinomialToEuclidean_dirichletMultinomialMeasure
      (remSize pop A g) (stratumPosteriorConc pop v A κc θr g)).integrable one_le_two
  have hmap : ∫ z, z s ∂((stratumRemCountsMeasure pop v A κc θr g).map
      TauCeti.Probability.multinomialToEuclidean) =
      ∫ k, (k s : ℝ) ∂stratumRemCountsMeasure pop v A κc θr g := by
    rw [integral_map TauCeti.Probability.measurable_multinomialToEuclidean.aemeasurable
      (by fun_prop)]
    simp [TauCeti.Probability.multinomialToEuclidean_apply]
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) s).integral_comp_comm hint
  simp only [EuclideanSpace.coe_proj, id_eq] at hproj
  rw [← hmap, hproj, integral_id_map_stratumRemCountsMeasure pop v A hκ hθ0 hθ1 g]
  simp

theorem integral_stratumRemCountsMeasure_plugIn [DecidableEq I] (pop : LabeledPopulation I L G)
    (v : I → L) (A : Finset I) {β κr κc : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hκr : 0 < κr)
    (hκc : 0 < κc) (g : G) (s : L) :
    ∫ k, (k s : ℝ) ∂stratumRemCountsMeasure pop v A κc
        (rowShrinkagePred pop v A β κr (pop.stratumRow g)) g =
      (remSize pop A g : ℝ) * stratumShrinkagePred pop v A β κr κc g s := by
  rw [integral_stratumRemCountsMeasure pop v A hκc
      (fun t ↦ rowShrinkagePred_pos pop v A hβ0 hβ1 hκr (pop.stratumRow g) t)
      (sum_rowShrinkagePred pop v A β hκr (pop.stratumRow g)) g s,
    stratumShrinkagePred_def]

/-- Variance of the remaining verified count `k s` in stratum `g` under `stratumRemCountsMeasure`
(showing the overdispersion factor `(n_{g,t} + κ_c + M_{g,t}) / (n_{g,t} + κ_c + 1)`). -/
theorem variance_stratumRemCountsMeasure [DecidableEq I] (pop : LabeledPopulation I L G)
    (v : I → L) (A : Finset I) {κc : ℝ} (hκ : 0 < κc) {θr : L → ℝ} (hθ0 : ∀ t, 0 < θr t)
    (hθ1 : ∑ t : L, θr t = 1) (g : G) (s : L) :
    let q_s := ((stratumVerifiedCount pop v A g s : ℝ) + κc * θr s) /
      ((stratumVerifiedTotal pop v A g : ℝ) + κc)
    Var[fun k : L → ℕ ↦ (k s : ℝ); stratumRemCountsMeasure pop v A κc θr g] =
      (remSize pop A g : ℝ) * q_s * (1 - q_s) *
        (((stratumVerifiedTotal pop v A g : ℝ) + κc + (remSize pop A g : ℝ)) /
          ((stratumVerifiedTotal pop v A g : ℝ) + κc + 1)) := by
  let _ : Nonempty L := pop.nonemptyLabels
  have hcomp : (fun z : EuclideanSpace ℝ L ↦ z s) ∘
      TauCeti.Probability.multinomialToEuclidean = fun k : L → ℕ ↦ (k s : ℝ) :=
    funext fun k ↦ TauCeti.Probability.multinomialToEuclidean_apply k s
  have hvar : Var[fun z : EuclideanSpace ℝ L ↦ z s;
      (stratumRemCountsMeasure pop v A κc θr g).map
        TauCeti.Probability.multinomialToEuclidean] =
      Var[fun k : L → ℕ ↦ (k s : ℝ); stratumRemCountsMeasure pop v A κc θr g] := by
    rw [variance_map (by fun_prop)
      TauCeti.Probability.measurable_multinomialToEuclidean.aemeasurable, hcomp]
  rw [← hvar, stratumRemCountsMeasure_def,
    TauCeti.Probability.variance_eval_map_multinomialToEuclidean_dirichletMultinomialMeasure
      (stratumPosteriorConc_pos pop v A hκ hθ0 g) (remSize pop A g) s,
    sum_stratumPosteriorConc pop v A κc hθ1 g, stratumPosteriorConc_def]
  have hq : (κc * θr s + (stratumVerifiedCount pop v A g s : ℝ)) /
      ((stratumVerifiedTotal pop v A g : ℝ) + κc) =
      ((stratumVerifiedCount pop v A g s : ℝ) + κc * θr s) /
        ((stratumVerifiedTotal pop v A g : ℝ) + κc) := by ring
  rw [hq]
  ring

/-- Marginal two-level Bayesian posterior law for stratum `g` integrating out `θ_{r(g)}`
against `rowPosteriorMeasure` (`sec:bayes`). -/
noncomputable def hierarchicalStratumMeasure (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) (β κr κc : ℝ) (gbar : L → ℝ) (g : G) : Measure (EuclideanSpace ℝ L) :=
  (rowPosteriorMeasure pop v A β κr gbar (pop.stratumRow g)).bind
    (fun θr ↦ stratumPosteriorMeasure pop v A κc (fun s ↦ θr s) g)

lemma hierarchicalStratumMeasure_def (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I)
    (β κr κc : ℝ) (gbar : L → ℝ) (g : G) :
    hierarchicalStratumMeasure pop v A β κr κc gbar g =
      (rowPosteriorMeasure pop v A β κr gbar (pop.stratumRow g)).bind
        (fun θr ↦ stratumPosteriorMeasure pop v A κc (fun s ↦ θr s) g) := by rfl

/-- Marginal two-level Bayesian predictive law for remaining verified counts in stratum `g`
(`sec:bayes`). -/
noncomputable def hierarchicalRemCountsMeasure [DecidableEq I] (pop : LabeledPopulation I L G)
    (v : I → L) (A : Finset I) (β κr κc : ℝ) (gbar : L → ℝ) (g : G) : Measure (L → ℕ) :=
  (rowPosteriorMeasure pop v A β κr gbar (pop.stratumRow g)).bind
    (fun θr ↦ stratumRemCountsMeasure pop v A κc (fun s ↦ θr s) g)

lemma hierarchicalRemCountsMeasure_def [DecidableEq I] (pop : LabeledPopulation I L G)
    (v : I → L) (A : Finset I) (β κr κc : ℝ) (gbar : L → ℝ) (g : G) :
    hierarchicalRemCountsMeasure pop v A β κr κc gbar g =
      (rowPosteriorMeasure pop v A β κr gbar (pop.stratumRow g)).bind
        (fun θr ↦ stratumRemCountsMeasure pop v A κc (fun s ↦ θr s) g) := by rfl

private lemma measurable_stratumPosteriorConc (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) (κc : ℝ) (g : G) :
    Measurable fun θr : EuclideanSpace ℝ L ↦ stratumPosteriorConc pop v A κc (fun s ↦ θr s) g := by
  refine Measurable.of_eval fun s ↦ ?_
  simp only [stratumPosteriorConc_def]
  exact (measurable_const.mul (PiLp.continuous_apply 2 _ s).measurable).add measurable_const

private lemma measurable_stratumPosteriorMeasure (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) (κc : ℝ) (g : G) :
    Measurable fun θr : EuclideanSpace ℝ L ↦
      stratumPosteriorMeasure pop v A κc (fun s ↦ θr s) g := by
  simp_rw [stratumPosteriorMeasure_def]
  exact TauCeti.Probability.measurable_dirichletMeasure.comp
    (measurable_stratumPosteriorConc pop v A κc g)

private lemma measurable_stratumRemCountsMeasure [DecidableEq I] (pop : LabeledPopulation I L G)
    (v : I → L) (A : Finset I) (κc : ℝ) (g : G) :
    Measurable fun θr : EuclideanSpace ℝ L ↦
      stratumRemCountsMeasure pop v A κc (fun s ↦ θr s) g := by
  let _ : Nonempty L := pop.nonemptyLabels
  simp_rw [stratumRemCountsMeasure_def]
  exact TauCeti.Probability.measurable_dirichletMultinomialMeasure.comp
    (measurable_const.prodMk (measurable_stratumPosteriorConc pop v A κc g))

theorem isProbabilityMeasure_hierarchicalStratumMeasure (pop : LabeledPopulation I L G)
    (v : I → L) (A : Finset I) {β κr κc : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hκr : 0 < κr)
    (hκc : 0 < κc) {gbar : L → ℝ} (hg : ∀ s, 0 < gbar s) (g : G) :
    IsProbabilityMeasure (hierarchicalStratumMeasure pop v A β κr κc gbar g) := by
  let _ := isProbabilityMeasure_rowPosteriorMeasure pop v A hβ0 hβ1 hκr hg (pop.stratumRow g)
  rw [hierarchicalStratumMeasure_def]
  refine isProbabilityMeasure_bind (measurable_stratumPosteriorMeasure pop v A κc g).aemeasurable ?_
  filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure] with θr hθr
  exact isProbabilityMeasure_stratumPosteriorMeasure pop v A hκc hθr g

theorem isProbabilityMeasure_hierarchicalRemCountsMeasure [DecidableEq I]
    (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I) {β κr κc : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hκr : 0 < κr) (hκc : 0 < κc) {gbar : L → ℝ}
    (hg : ∀ s, 0 < gbar s) (g : G) :
    IsProbabilityMeasure (hierarchicalRemCountsMeasure pop v A β κr κc gbar g) := by
  let _ := isProbabilityMeasure_rowPosteriorMeasure pop v A hβ0 hβ1 hκr hg (pop.stratumRow g)
  rw [hierarchicalRemCountsMeasure_def]
  refine isProbabilityMeasure_bind (measurable_stratumRemCountsMeasure pop v A κc g).aemeasurable ?_
  filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure] with θr hθr
  exact isProbabilityMeasure_stratumRemCountsMeasure pop v A hκc hθr g

private lemma integral_affine_rowPosteriorMeasure (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) {β κr κc : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hκr : 0 < κr)
    {gbar : L → ℝ} (hg0 : ∀ t, 0 < gbar t) (hg1 : ∑ t : L, gbar t = 1) (g : G) (s : L) :
    ∫ θr : EuclideanSpace ℝ L,
        ((stratumVerifiedCount pop v A g s : ℝ) + κc * θr s) /
          ((stratumVerifiedTotal pop v A g : ℝ) + κc)
        ∂rowPosteriorMeasure pop v A β κr gbar (pop.stratumRow g) =
      stratumShrinkagePredWith pop v A κc (rowShrinkagePredWith pop v A β κr gbar) g s := by
  let _ : Nonempty L := pop.nonemptyLabels
  have _ : IsProbabilityMeasure (rowPosteriorMeasure pop v A β κr gbar (pop.stratumRow g)) :=
    isProbabilityMeasure_rowPosteriorMeasure pop v A hβ0 hβ1 hκr hg0 (pop.stratumRow g)
  have hint_s : Integrable (fun θr : EuclideanSpace ℝ L ↦ θr s)
      (rowPosteriorMeasure pop v A β κr gbar (pop.stratumRow g)) := by
    have _ : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure
        (rowPosteriorConc pop v A β κr gbar (pop.stratumRow g))) :=
      TauCeti.Probability.isProbabilityMeasure_dirichletMeasure
        (rowPosteriorConc_pos pop v A hβ0 hβ1 hκr hg0 (pop.stratumRow g))
    rw [rowPosteriorMeasure_def]
    exact (TauCeti.Probability.memLp_eval_dirichletMeasure s 1).integrable le_rfl
  rw [integral_div, integral_add (integrable_const _) (hint_s.const_mul κc), integral_const,
    probReal_univ, one_smul, integral_const_mul,
    integral_eval_rowPosteriorMeasure pop v A hβ0 hβ1 hκr hg0 hg1 (pop.stratumRow g) s,
    stratumShrinkagePredWith_def]

/-- **Marginal hierarchical stratum posterior mean**: marginalizing `θ_r ~ rowPosteriorMeasure`
gives mean equal to the two-level shrinkage prediction `stratumShrinkagePredWith`. -/
theorem integral_eval_hierarchicalStratumMeasure (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) {β κr κc : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hκr : 0 < κr) (hκc : 0 < κc)
    {gbar : L → ℝ} (hg0 : ∀ t, 0 < gbar t) (hg1 : ∑ t : L, gbar t = 1) (g : G) (s : L) :
    ∫ θ, θ s ∂hierarchicalStratumMeasure pop v A β κr κc gbar g =
      stratumShrinkagePredWith pop v A κc (rowShrinkagePredWith pop v A β κr gbar) g s := by
  let _ : Nonempty L := pop.nonemptyLabels
  let μr := TauCeti.Probability.dirichletMeasure
    (rowPosteriorConc pop v A β κr gbar (pop.stratumRow g))
  let K : EuclideanSpace ℝ L → Measure (EuclideanSpace ℝ L) :=
    fun θr ↦ stratumPosteriorMeasure pop v A κc (fun t ↦ θr t) g
  have _ : IsProbabilityMeasure μr := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure
    (rowPosteriorConc_pos pop v A hβ0 hβ1 hκr hg0 (pop.stratumRow g))
  have hK : Measurable K := measurable_stratumPosteriorMeasure pop v A κc g
  have hint : Integrable (fun θ : EuclideanSpace ℝ L ↦ θ s) (μr.bind K) := by
    rw [Measure.integrable_bind_iff hK (by fun_prop)]
    refine ⟨?_, ?_⟩
    · filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure] with θr hθr
      have _ := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure
        (stratumPosteriorConc_pos pop v A hκc hθr g)
      exact (TauCeti.Probability.memLp_eval_dirichletMeasure s 1).integrable le_rfl
    · have hm : AEStronglyMeasurable (fun θr : EuclideanSpace ℝ L ↦ ∫ θ, ‖θ s‖ ∂K θr) μr :=
        AEStronglyMeasurable.integral_kernel_comp (κ := Kernel.const Unit μr) (η := ⟨K, hK⟩)
          (a := ()) (f := fun θ : EuclideanSpace ℝ L ↦ ‖θ s‖) (by fun_prop)
      refine Integrable.of_bound hm 1 ?_
      filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure] with θr hθr
      have _ := isProbabilityMeasure_stratumPosteriorMeasure pop v A hκc hθr g
      have _ := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure
        (stratumPosteriorConc_pos pop v A hκc hθr g)
      have hnorm : ∀ᵐ θ ∂K θr, ‖θ s‖ ≤ (1 : ℝ) := by
        rw [show K θr = TauCeti.Probability.dirichletMeasure
          (stratumPosteriorConc pop v A κc (fun t ↦ θr t) g) from rfl]
        filter_upwards [TauCeti.Probability.ae_norm_le_one_dirichletMeasure] with θ hθ
        exact (PiLp.norm_apply_le θ s).trans hθ
      have hint_norm : Integrable (fun θ : EuclideanSpace ℝ L ↦ ‖θ s‖) (K θr) :=
        (TauCeti.Probability.memLp_eval_dirichletMeasure s 1).norm.integrable le_rfl
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ θ, ‖θ s‖ ∂K θr ≤ ∫ _ : EuclideanSpace ℝ L, (1 : ℝ) ∂K θr :=
            integral_mono_ae hint_norm (integrable_const _) hnorm
        _ = 1 := by simp
  rw [hierarchicalStratumMeasure_def, rowPosteriorMeasure_def,
    Measure.integral_bind hK.aemeasurable hint]
  have hae : (fun θr : EuclideanSpace ℝ L ↦ ∫ θ, θ s ∂K θr) =ᵐ[μr]
      fun θr ↦ ((stratumVerifiedCount pop v A g s : ℝ) + κc * θr s) /
        ((stratumVerifiedTotal pop v A g : ℝ) + κc) := by
    filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure,
      TauCeti.Probability.ae_sum_eq_one_dirichletMeasure] with θr hpos hsum
    exact integral_eval_stratumPosteriorMeasure pop v A hκc hpos hsum g s
  rw [integral_congr_ae hae]
  dsimp only [μr]
  rw [← rowPosteriorMeasure_def]
  exact integral_affine_rowPosteriorMeasure pop v A hβ0 hβ1 hκr hg0 hg1 g s

theorem integral_eval_hierarchicalStratumMeasure_pooled (pop : LabeledPopulation I L G)
    (v : I → L) (A : Finset I) {β κr κc : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hκr : 0 < κr)
    (hκc : 0 < κc) (g : G) (s : L) :
    ∫ θ, θ s ∂hierarchicalStratumMeasure pop v A β κr κc (pooledVerifiedShare v A) g =
      stratumShrinkagePred pop v A β κr κc g s := by
  let _ : Nonempty L := pop.nonemptyLabels
  exact integral_eval_hierarchicalStratumMeasure pop v A hβ0 hβ1 hκr hκc
    (fun t ↦ pooledVerifiedShare_pos v A t) (sum_pooledVerifiedShare v A) g s

/-- **Marginal hierarchical remaining-counts expectation**: under the two-level Bayesian
hierarchy, expected remaining counts equal `M_{g,t} * stratumShrinkagePredWith`. -/
theorem integral_hierarchicalRemCountsMeasure [DecidableEq I] (pop : LabeledPopulation I L G)
    (v : I → L) (A : Finset I) {β κr κc : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hκr : 0 < κr)
    (hκc : 0 < κc) {gbar : L → ℝ} (hg0 : ∀ t, 0 < gbar t) (hg1 : ∑ t : L, gbar t = 1)
    (g : G) (s : L) :
    ∫ k, (k s : ℝ) ∂hierarchicalRemCountsMeasure pop v A β κr κc gbar g =
      (remSize pop A g : ℝ) *
        stratumShrinkagePredWith pop v A κc (rowShrinkagePredWith pop v A β κr gbar) g s := by
  let _ : Nonempty L := pop.nonemptyLabels
  let μr := TauCeti.Probability.dirichletMeasure
    (rowPosteriorConc pop v A β κr gbar (pop.stratumRow g))
  let K : EuclideanSpace ℝ L → Measure (L → ℕ) :=
    fun θr ↦ stratumRemCountsMeasure pop v A κc (fun t ↦ θr t) g
  have _ : IsProbabilityMeasure μr := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure
    (rowPosteriorConc_pos pop v A hβ0 hβ1 hκr hg0 (pop.stratumRow g))
  have hK : Measurable K := measurable_stratumRemCountsMeasure pop v A κc g
  have hmeas_f : Measurable (fun k : L → ℕ ↦ (k s : ℝ)) :=
    measurable_from_nat.comp (measurable_pi_apply s)
  have hint : Integrable (fun k : L → ℕ ↦ (k s : ℝ)) (μr.bind K) := by
    rw [Measure.integrable_bind_iff hK hmeas_f.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun θr ↦
        TauCeti.Probability.integrable_dirichletMultinomialMeasure _ _ _, ?_⟩
    have hm : AEStronglyMeasurable (fun θr : EuclideanSpace ℝ L ↦ ∫ k, ‖(k s : ℝ)‖ ∂K θr) μr :=
      AEStronglyMeasurable.integral_kernel_comp (κ := Kernel.const Unit μr) (η := ⟨K, hK⟩)
        (a := ()) (f := fun k : L → ℕ ↦ ‖(k s : ℝ)‖) hmeas_f.norm.aestronglyMeasurable
    refine Integrable.of_bound hm (remSize pop A g : ℝ) ?_
    filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure,
      TauCeti.Probability.ae_sum_eq_one_dirichletMeasure] with θr hpos hsum
    have hq_le : ((stratumVerifiedCount pop v A g s : ℝ) + κc * θr s) /
        ((stratumVerifiedTotal pop v A g : ℝ) + κc) ≤ 1 := by
      have hθ_le : θr s ≤ 1 := hsum ▸
        Finset.single_le_sum (fun t _ ↦ (hpos t).le) (Finset.mem_univ s)
      have hcnt_le : (stratumVerifiedCount pop v A g s : ℝ) ≤ stratumVerifiedTotal pop v A g := by
        exact_mod_cast Finset.single_le_sum (f := fun t ↦ stratumVerifiedCount pop v A g t)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
      rw [div_le_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hκc)]
      nlinarith
    rw [show (fun k : L → ℕ ↦ ‖(k s : ℝ)‖) = fun k : L → ℕ ↦ (k s : ℝ) from funext fun _ ↦
        by simp, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
      integral_stratumRemCountsMeasure pop v A hκc hpos hsum g s]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hq_le
  rw [hierarchicalRemCountsMeasure_def, rowPosteriorMeasure_def,
    Measure.integral_bind hK.aemeasurable hint]
  have hae : (fun θr : EuclideanSpace ℝ L ↦ ∫ k, (k s : ℝ) ∂K θr) =ᵐ[μr]
      fun θr ↦ (remSize pop A g : ℝ) *
        (((stratumVerifiedCount pop v A g s : ℝ) + κc * θr s) /
          ((stratumVerifiedTotal pop v A g : ℝ) + κc)) := by
    filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure,
      TauCeti.Probability.ae_sum_eq_one_dirichletMeasure] with θr hpos hsum
    exact integral_stratumRemCountsMeasure pop v A hκc hpos hsum g s
  rw [integral_congr_ae hae, integral_const_mul]
  dsimp only [μr]
  rw [← rowPosteriorMeasure_def,
    integral_affine_rowPosteriorMeasure pop v A hβ0 hβ1 hκr hg0 hg1 g s]

end StratumBayes

end HierarchicalBayes

/-! ### Concentration dominance, light-audit variance scaling, and posterior credible intervals -/

section DominanceAndIntervals

/-- Weight assigned to the hierarchical prior after `n` audits at concentration `κ`. -/
noncomputable def priorWeight (κ : ℝ) (n : ℕ) : ℝ := κ / ((n : ℝ) + κ)

lemma priorWeight_def (κ : ℝ) (n : ℕ) : priorWeight κ n = κ / ((n : ℝ) + κ) := by rfl

@[simp]
lemma priorWeight_zero {κ : ℝ} (hκ : κ ≠ 0) : priorWeight κ 0 = 1 := by
  simp [priorWeight_def, hκ]

lemma priorWeight_pos {κ : ℝ} (hκ : 0 < κ) (n : ℕ) : 0 < priorWeight κ n :=
  div_pos hκ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hκ)

theorem strictAnti_priorWeight {κ : ℝ} (hκ : 0 < κ) : StrictAnti (priorWeight κ) := by
  intro m n hmn
  have hm : 0 < (m : ℝ) + κ := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hκ
  have hlt : (m : ℝ) + κ < (n : ℝ) + κ := by
    have hmnr : (m : ℝ) < n := Nat.cast_lt.mpr hmn
    linarith
  exact div_lt_div_of_pos_left hκ hm hlt

theorem tendsto_priorWeight_atTop (κ : ℝ) : Tendsto (priorWeight κ) atTop (𝓝 0) :=
  (tendsto_const_nhds (x := κ)).div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Convex-combination decomposition of `stratumShrinkagePred` (`sec:bayes`, `app:linear`). -/
theorem stratumShrinkagePred_eq_convex_comb {I L G : Type*} [Fintype I] [Fintype L] [Fintype G]
    [DecidableEq L] [DecidableEq G] (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) {β κr κc : ℝ} (hκc : 0 < κc) (g : G) (s : L)
    (hn : 0 < stratumVerifiedTotal pop v A g) :
    stratumShrinkagePred pop v A β κr κc g s =
      (1 - priorWeight κc (stratumVerifiedTotal pop v A g)) *
          ((stratumVerifiedCount pop v A g s : ℝ) / (stratumVerifiedTotal pop v A g : ℝ)) +
        priorWeight κc (stratumVerifiedTotal pop v A g) *
          rowShrinkagePred pop v A β κr (pop.stratumRow g) s := by
  have hn_pos : (0 : ℝ) < stratumVerifiedTotal pop v A g := Nat.cast_pos.mpr hn
  have hden : (0 : ℝ) < (stratumVerifiedTotal pop v A g : ℝ) + κc := add_pos hn_pos hκc
  rw [stratumShrinkagePred_def, priorWeight_def]
  field_simp [hn_pos.ne', hden.ne']
  ring

/-- Local verified-label counts dominate the shared row prior at rate `κ_c / (n_{g,t} + κ_c)`. -/
theorem abs_stratumShrinkagePred_sub_emp_le {I L G : Type*} [Fintype I] [Fintype L] [Fintype G]
    [DecidableEq L] [DecidableEq G] (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) {β κr κc : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hκr : 0 < κr)
    (hκc : 0 < κc) (g : G) (s : L) (hn : 0 < stratumVerifiedTotal pop v A g) :
    |stratumShrinkagePred pop v A β κr κc g s -
        (stratumVerifiedCount pop v A g s : ℝ) / (stratumVerifiedTotal pop v A g : ℝ)| ≤
      priorWeight κc (stratumVerifiedTotal pop v A g) := by
  have hn_pos : (0 : ℝ) < stratumVerifiedTotal pop v A g := Nat.cast_pos.mpr hn
  have hcnt_le : (stratumVerifiedCount pop v A g s : ℝ) ≤ stratumVerifiedTotal pop v A g := by
    exact_mod_cast Finset.single_le_sum (f := fun t ↦ stratumVerifiedCount pop v A g t)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
  have hemp0 : 0 ≤ (stratumVerifiedCount pop v A g s : ℝ) / stratumVerifiedTotal pop v A g :=
    div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hemp1 : (stratumVerifiedCount pop v A g s : ℝ) / stratumVerifiedTotal pop v A g ≤ 1 :=
    (div_le_one hn_pos).mpr hcnt_le
  have hq0 := rowShrinkagePred_nonneg pop v A hβ0 hβ1 hκr (pop.stratumRow g) s
  have hq1 := rowShrinkagePred_le_one pop v A hβ0 hβ1 hκr (pop.stratumRow g) s
  rw [stratumShrinkagePred_eq_convex_comb pop v A hκc g s hn]
  set w := priorWeight κc (stratumVerifiedTotal pop v A g)
  set emp := (stratumVerifiedCount pop v A g s : ℝ) / stratumVerifiedTotal pop v A g
  set q := rowShrinkagePred pop v A β κr (pop.stratumRow g) s
  rw [show (1 - w) * emp + w * q - emp = w * (q - emp) by ring,
    abs_mul, abs_of_pos (priorWeight_pos hκc _)]
  exact mul_le_of_le_one_right (priorWeight_pos hκc _).le (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Light-audit variance inflation factor `1 + 1 / (n_{g,t} + κ_c)` (`app:bayes-settings`). -/
noncomputable def lightAuditVarScale (κc : ℝ) (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + κc)

lemma lightAuditVarScale_def (κc : ℝ) (n : ℕ) :
    lightAuditVarScale κc n = 1 + 1 / ((n : ℝ) + κc) := by rfl

lemma one_lt_lightAuditVarScale {κc : ℝ} (hκc : 0 < κc) (n : ℕ) :
    1 < lightAuditVarScale κc n := by
  rw [lightAuditVarScale_def]
  exact lt_add_of_pos_right 1
    (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hκc))

lemma lightAuditVarScale_zero {κc : ℝ} : lightAuditVarScale κc 0 = 1 + 1 / κc := by
  simp [lightAuditVarScale_def]

lemma lightAuditVarScale_bayesian_preset_zero : lightAuditVarScale (1 / 2 : ℝ) 0 = 3 := by
  rw [lightAuditVarScale_zero]
  norm_num

theorem strictAnti_lightAuditVarScale {κc : ℝ} (hκc : 0 < κc) :
    StrictAnti (lightAuditVarScale κc) := by
  intro m n hmn
  have hm : 0 < (m : ℝ) + κc := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hκc
  have hlt : (m : ℝ) + κc < (n : ℝ) + κc := by
    have hmnr : (m : ℝ) < n := Nat.cast_lt.mpr hmn
    linarith
  simp only [lightAuditVarScale_def]
  exact add_lt_add_right (one_div_lt_one_div_of_lt hm hlt) 1

theorem tendsto_lightAuditVarScale_atTop (κc : ℝ) :
    Tendsto (lightAuditVarScale κc) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := κc))))
  rw [show lightAuditVarScale κc = fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + κc) from
    funext (lightAuditVarScale_def κc)]
  simpa only [add_zero] using h

/-- Complete imputed confusion matrix combining audited stratum counts `A_{g,t}` with imputed
remaining counts `remCounts g` (`sec:bayes`). -/
def imputedConfusionMatrix {I L G : Type*} [Fintype I] [Fintype L] [Fintype G]
    [DecidableEq L] [DecidableEq G] (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) (remCounts : G → L → ℕ) (r s : L) : ℝ :=
  ∑ g ∈ Finset.univ.filter (fun g : G ↦ pop.stratumRow g = r),
    ((stratumVerifiedCount pop v A g s : ℝ) + (remCounts g s : ℝ))

lemma imputedConfusionMatrix_def {I L G : Type*} [Fintype I] [Fintype L] [Fintype G]
    [DecidableEq L] [DecidableEq G] (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) (remCounts : G → L → ℕ) (r s : L) :
    imputedConfusionMatrix pop v A remCounts r s =
      ∑ g ∈ Finset.univ.filter (fun g : G ↦ pop.stratumRow g = r),
        ((stratumVerifiedCount pop v A g s : ℝ) + (remCounts g s : ℝ)) := by rfl

lemma imputedConfusionMatrix_nonneg {I L G : Type*} [Fintype I] [Fintype L] [Fintype G]
    [DecidableEq L] [DecidableEq G] (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) (remCounts : G → L → ℕ) (r s : L) :
    0 ≤ imputedConfusionMatrix pop v A remCounts r s :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Every posterior imputed dataset agrees with all verified labels observed so far. -/
theorem imputedConfusionMatrix_eq_audited_add_rem {I L G : Type*} [Fintype I] [Fintype L]
    [Fintype G] [DecidableEq L] [DecidableEq G] (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) (remCounts : G → L → ℕ) (r s : L) :
    imputedConfusionMatrix pop v A remCounts r s =
      (rowVerifiedCount pop v A r s : ℝ) +
        ∑ g ∈ Finset.univ.filter (fun g : G ↦ pop.stratumRow g = r), (remCounts g s : ℝ) := by
  rw [imputedConfusionMatrix_def, Finset.sum_add_distrib]
  congr 1
  have hnat : rowVerifiedCount pop v A r s =
      ∑ g ∈ Finset.univ.filter (fun g : G ↦ pop.stratumRow g = r),
        stratumVerifiedCount pop v A g s := by
    rw [rowVerifiedCount_def]
    simp_rw [stratumVerifiedCount_def]
    exact card_filter_partition_stratum pop A (fun i ↦ v i = s) r
  exact_mod_cast hnat.symm

theorem sum_imputedConfusionMatrix_row {I L G : Type*} [Fintype I] [Fintype L] [Fintype G]
    [DecidableEq I] [DecidableEq L] [DecidableEq G] (pop : LabeledPopulation I L G)
    (v : I → L) (A : Finset I) {remCounts : G → L → ℕ}
    (hrem : ∀ g : G, ∑ s : L, remCounts g s = remSize pop A g) (r : L) :
    ∑ s : L, imputedConfusionMatrix pop v A remCounts r s = (rowCount pop r : ℝ) := by
  classical
  simp only [imputedConfusionMatrix_def]
  rw [Finset.sum_comm]
  have hrow : ∀ g ∈ Finset.univ.filter (fun g : G ↦ pop.stratumRow g = r),
      ∑ s : L, ((stratumVerifiedCount pop v A g s : ℝ) + (remCounts g s : ℝ)) =
        (#{i : I | pop.stratum i = g} : ℝ) := fun g _ ↦ by
    rw [Finset.sum_add_distrib]
    have h1 : (∑ s : L, (stratumVerifiedCount pop v A g s : ℝ)) =
        (stratumVerifiedTotal pop v A g : ℝ) := by
      exact_mod_cast (stratumVerifiedTotal_def pop v A g).symm
    have h2 : (∑ s : L, (remCounts g s : ℝ)) = (remSize pop A g : ℝ) := by exact_mod_cast hrem g
    rw [h1, h2]
    exact_mod_cast stratumVerifiedTotal_add_remSize pop v A g
  rw [Finset.sum_congr rfl hrow]
  have hnat : rowCount pop r =
      ∑ g ∈ Finset.univ.filter (fun g : G ↦ pop.stratumRow g = r),
        #{i : I | pop.stratum i = g} := by
    have h := card_filter_partition_stratum pop Finset.univ (fun _ ↦ True) r
    simpa [rowCount_def] using h
  exact_mod_cast hnat.symm

theorem matrixTotal_imputedConfusionMatrix {I L G : Type*} [Fintype I] [Fintype L]
    [Fintype G] [DecidableEq I] [DecidableEq L] [DecidableEq G]
    (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I) {remCounts : G → L → ℕ}
    (hrem : ∀ g : G, ∑ s : L, remCounts g s = remSize pop A g) :
    matrixTotal (imputedConfusionMatrix pop v A remCounts) = (Fintype.card I : ℝ) := by
  rw [matrixTotal_def]
  simp_rw [sum_imputedConfusionMatrix_row pop v A hrem]
  exact_mod_cast sum_rowCount pop

theorem hillShannonDiversity_imputedConfusionMatrix_bounds {I L G : Type*} [Fintype I]
    [Fintype L] [Fintype G] [DecidableEq I] [DecidableEq L] [DecidableEq G]
    (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I) {remCounts : G → L → ℕ}
    (hrem : ∀ g : G, ∑ s : L, remCounts g s = remSize pop A g) :
    1 ≤ hillShannonDiversity (correctedProp (imputedConfusionMatrix pop v A remCounts)) ∧
      hillShannonDiversity (correctedProp (imputedConfusionMatrix pop v A remCounts)) ≤
        Fintype.card L := by
  let _ : Nonempty L := pop.nonemptyLabels
  have htot : 0 < matrixTotal (imputedConfusionMatrix pop v A remCounts) := by
    rw [matrixTotal_imputedConfusionMatrix pop v A hrem, ← popSize_def pop]
    exact Nat.cast_pos.mpr (popSize_pos pop)
  have hmem := correctedProp_mem_stdSimplex (imputedConfusionMatrix_nonneg pop v A remCounts) htot
  rw [StdSimplex.mem_range_toFun_comp_weights_iff] at hmem
  exact hillShannonDiversity_bounds hmem.1 hmem.2

/-- Generalized-inverse empirical `q`-quantile of a nonempty draw vector `draws : Fin M → ℝ`. -/
noncomputable def empiricalQuantile {M : ℕ} [NeZero M] (draws : Fin M → ℝ) (q : ℝ) : ℝ :=
  (draws ∘ Tuple.sort draws)
    ⟨min (M - 1) (Nat.ceil (q * M) - 1),
      lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (NeZero.pos M) Nat.one_pos)⟩

lemma empiricalQuantile_def {M : ℕ} [NeZero M] (draws : Fin M → ℝ) (q : ℝ) :
    empiricalQuantile draws q = (draws ∘ Tuple.sort draws)
      ⟨min (M - 1) (Nat.ceil (q * M) - 1),
        lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (NeZero.pos M) Nat.one_pos)⟩ := by rfl

theorem monotone_empiricalQuantile {M : ℕ} [NeZero M] (draws : Fin M → ℝ) :
    Monotone (empiricalQuantile draws) := by
  intro q₁ q₂ hq
  simp only [empiricalQuantile_def]
  refine Tuple.monotone_sort draws ?_
  change min (M - 1) (Nat.ceil (q₁ * M) - 1) ≤ min (M - 1) (Nat.ceil (q₂ * M) - 1)
  have hmul : q₁ * M ≤ q₂ * M := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg M)
  exact min_le_min_left (M - 1) (Nat.sub_le_sub_right (Nat.ceil_mono hmul) 1)

/-- Generalized-inverse characterization of `empiricalQuantile` for `q ∈ (0, 1]`. -/
theorem empiricalQuantile_le_iff {M : ℕ} [NeZero M] (draws : Fin M → ℝ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (a : ℝ) :
    empiricalQuantile draws q ≤ a ↔
      q ≤ (#{i : Fin M | draws i ≤ a} : ℝ) / (M : ℝ) := by
  have hM : 0 < M := NeZero.pos M
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hceil_pos : 0 < Nat.ceil (q * M) := Nat.ceil_pos.mpr (mul_pos hq0 hMR)
  have hceil_le : Nat.ceil (q * M) ≤ M :=
    Nat.ceil_le.mpr (mul_le_of_le_one_left hMR.le hq1)
  have hmin : min (M - 1) (Nat.ceil (q * M) - 1) = Nat.ceil (q * M) - 1 :=
    min_eq_right (Nat.sub_le_sub_right hceil_le 1)
  let j : Fin M := ⟨min (M - 1) (Nat.ceil (q * M) - 1),
    lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM Nat.one_pos)⟩
  have hj_succ : (j : ℕ) + 1 = Nat.ceil (q * M) := by
    change min (M - 1) (Nat.ceil (q * M) - 1) + 1 = Nat.ceil (q * M)
    rw [hmin]
    exact Nat.sub_add_cancel hceil_pos
  have hcard : #{i : Fin M | (draws ∘ Tuple.sort draws) i ≤ a} = #{i : Fin M | draws i ≤ a} :=
    Finset.card_bij (fun i _ ↦ Tuple.sort draws i) (fun i hi ↦ by simpa using hi)
      (fun _ _ _ _ h ↦ (Tuple.sort draws).injective h)
      (fun i hi ↦ ⟨(Tuple.sort draws).symm i, by simpa using hi, by simp⟩)
  rw [empiricalQuantile_def]
  change (draws ∘ Tuple.sort draws) j ≤ a ↔ q ≤ (#{i : Fin M | draws i ≤ a} : ℝ) / (M : ℝ)
  rw [← Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort draws), hcard,
    Nat.lt_iff_add_one_le, hj_succ, Nat.ceil_le, le_div_iff₀ hMR]

theorem empiricalQuantile_comp_perm {M : ℕ} [NeZero M] (draws : Fin M → ℝ)
    (σ : Equiv.Perm (Fin M)) (q : ℝ) :
    empiricalQuantile (draws ∘ σ) q = empiricalQuantile draws q := by
  simp only [empiricalQuantile_def]
  exact congrFun Tuple.comp_perm_comp_sort_eq_comp_sort _

theorem empiricalQuantile_mem_Icc {M : ℕ} [NeZero M] {draws : Fin M → ℝ} {a b : ℝ}
    (h : ∀ i, draws i ∈ Set.Icc a b) (q : ℝ) :
    empiricalQuantile draws q ∈ Set.Icc a b := h _

/-- Empirical Bayesian credible interval `[Q_{α/2}, Q_{1 - α/2}]` (`sec:bayes`,
`app:bayes-settings`). -/
noncomputable def bayesCredibleInterval {M : ℕ} [NeZero M] (α : ℝ) (draws : Fin M → ℝ) :
    ℝ × ℝ :=
  (empiricalQuantile draws (α / 2), empiricalQuantile draws (1 - α / 2))

lemma bayesCredibleInterval_def {M : ℕ} [NeZero M] (α : ℝ) (draws : Fin M → ℝ) :
    bayesCredibleInterval α draws =
      (empiricalQuantile draws (α / 2), empiricalQuantile draws (1 - α / 2)) := by rfl

theorem bayesCredibleInterval_le {M : ℕ} [NeZero M] {α : ℝ} (hα : α ≤ 1)
    (draws : Fin M → ℝ) :
    (bayesCredibleInterval α draws).1 ≤ (bayesCredibleInterval α draws).2 := by
  rw [bayesCredibleInterval_def]
  exact monotone_empiricalQuantile draws (by linarith)

/-- At `M = 400` draws and `α = 0.045` (`95.5%`), `bayesCredibleInterval` picks the `2.25th`
(`9 / 400`) and `97.75th` (`391 / 400`) empirical quantiles (`sec:bayes`, `tab:bayes-settings`). -/
theorem bayesCredibleInterval_default (draws : Fin 400 → ℝ) :
    bayesCredibleInterval (45 / 1000 : ℝ) draws =
      (empiricalQuantile draws (9 / 400 : ℝ), empiricalQuantile draws (391 / 400 : ℝ)) ∧
    (bayesCredibleInterval (45 / 1000 : ℝ) draws).1 ≤
      (bayesCredibleInterval (45 / 1000 : ℝ) draws).2 := by
  refine ⟨?_, bayesCredibleInterval_le (by norm_num) draws⟩
  rw [bayesCredibleInterval_def]
  congr 2 <;> norm_num

/-- Equivalence between the 5% relative half-width stopping rule and `U - L ≤ log (21 / 19)`
(`tab:bayes-settings`, `ent:prop:report`). -/
theorem bayesCredibleInterval_stopping_iff (L U : ℝ) :
    relMarginOfError (Real.exp L) (Real.exp U) ≤ (5 / 100 : ℝ) ↔
      U - L ≤ Real.log (21 / 19 : ℝ) :=
  relMarginOfError_exp_le_five_pct_iff L U

end DominanceAndIntervals

end Papers.arxiv_2610_33262
