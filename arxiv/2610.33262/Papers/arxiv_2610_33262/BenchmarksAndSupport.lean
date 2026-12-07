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

public import Papers.arxiv_2610_33262.LinearConfidenceSequence
public import PaperLib.Probability.Concentration.Serfling

/-!
# Serfling Benchmark, Ratio Matrices, CIFAR-10N Tail Reductions, and Support Bounds

This module formalizes the remaining linear-audit benchmarks, matrix reductions, and
support-based sample-complexity lower bounds from `arXiv:2610.33262v2`:

- **Serfling finite-population benchmark (`sec:linear`)**: `serflingHalfWidth`,
  `serfling_mislabel_tail_le`, and `serfling_mislabel_coverage` via
  `ProbabilityTheory.powersetCard_serfling_tail_lt`.
- **Recall and `F₁` ratio matrices (`sec:linear`, `app:scores`)**: `recallNumeratorMatrix`,
  `recallDenomMatrix`, `ratioScore_recall_eq`, `f1NumeratorMatrix`, `f1DenomMatrix`, and
  `ratioScore_f1_eq`.
- **CIFAR-10N worst-three reduction (`app:cifar-tail-settings`)**: `subsetPrecisionMatrix`,
  `subsetTaxonomicMatrix`, `worstKPrecision_eq_inf_linearScore`,
  `worstKTaxonomicRisk_eq_sup_linearScore`, and `card_powersetCard_ten_three` (`120`).
- **Support-based scores (`app:scores`)**: `unseenSpecies_expected_reviews_ge_of_coupling`,
  `unseenSpecies_expected_reviews_ge_one_sub`, and `one_verified_record_certifies_presence`.

## Main declarations

- `Papers.arxiv_2610_33262.serflingHalfWidth`,
  `Papers.arxiv_2610_33262.serfling_mislabel_tail_le`,
  `Papers.arxiv_2610_33262.serfling_mislabel_coverage`
- `Papers.arxiv_2610_33262.recallNumeratorMatrix`,
  `Papers.arxiv_2610_33262.recallDenomMatrix`,
  `Papers.arxiv_2610_33262.ratioScore_recall_eq`,
  `Papers.arxiv_2610_33262.f1NumeratorMatrix`,
  `Papers.arxiv_2610_33262.f1DenomMatrix`,
  `Papers.arxiv_2610_33262.ratioScore_f1_eq`
- `Papers.arxiv_2610_33262.subsetPrecisionMatrix`,
  `Papers.arxiv_2610_33262.subsetTaxonomicMatrix`,
  `Papers.arxiv_2610_33262.worstKPrecision_eq_inf_linearScore`,
  `Papers.arxiv_2610_33262.worstKTaxonomicRisk_eq_sup_linearScore`,
  `Papers.arxiv_2610_33262.card_powersetCard_ten_three`
- `Papers.arxiv_2610_33262.unseenSpecies_expected_reviews_ge_of_coupling`,
  `Papers.arxiv_2610_33262.unseenSpecies_expected_reviews_ge_one_sub`,
  `Papers.arxiv_2610_33262.one_verified_record_certifies_presence`

## Source correspondence

- `sections/auditing_linear.tex`,
  `appendices/algos_experiments.tex`,
  `appendices/confidence_sequences_appendices.tex`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2610_33262

/-! ### Serfling finite-population benchmark (`sec:linear`) -/

section SerflingBenchmark

/-- Fixed-horizon Serfling half-width `ε_n = √((1 - (n - 1) / N) * log(2 / α) / (2 n))`
(`sec:linear`). -/
noncomputable def serflingHalfWidth (N n : ℕ) (α : ℝ) : ℝ :=
  Real.sqrt ((1 - ((n : ℝ) - 1) / (N : ℝ)) * Real.log (2 / α) / (2 * (n : ℝ)))

lemma serflingHalfWidth_def (N n : ℕ) (α : ℝ) :
    serflingHalfWidth N n α =
      Real.sqrt ((1 - ((n : ℝ) - 1) / (N : ℝ)) * Real.log (2 / α) / (2 * (n : ℝ))) := by rfl

lemma serflingHalfWidth_nonneg (N n : ℕ) (α : ℝ) : 0 ≤ serflingHalfWidth N n α :=
  Real.sqrt_nonneg _

/-- **Serfling mislabel tail bound (`sec:linear`)**: for a fixed sample size `1 ≤ s ≤ N` drawn
uniformly without replacement from `I`, the empirical mislabel fraction `X̄_s` differs from the
true mislabel rate `θ⋆` by more than `serflingHalfWidth N s α` with probability at most `α`. -/
theorem serfling_mislabel_tail_le {I L G : Type*} [Fintype I] [Fintype L] [Fintype G]
    [DecidableEq L] (pop : LabeledPopulation I L G) (v : I → L) {s : ℕ}
    (hs1 : 1 ≤ s) (hsN : s ≤ Fintype.card I) {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    let μ : Measure (Finset I) :=
      uniformOn ((Finset.univ : Finset I).powersetCard s : Set (Finset I))
    let xBar : Finset I → ℝ := fun Q ↦ (∑ i ∈ Q, mislabelMatrix L (pop.submitted i) (v i)) / s
    let θ := linearScore pop (mislabelMatrix L) v
    μ.real {Q | serflingHalfWidth (Fintype.card I) s α < |xBar Q - θ|} ≤ α := by
  classical
  intro μ xBar θ
  have hN_pos : (0 : ℝ) < Fintype.card I := by
    have h := popSize_pos pop; rw [popSize_def] at h; exact Nat.cast_pos.mpr h
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hlog_nn : 0 ≤ Real.log (2 / α) := Real.log_nonneg ((one_le_div hα0).mpr hα2)
  have hfpc_pos : 0 < 1 - ((s : ℝ) - 1) / (Fintype.card I : ℝ) := by
    rw [sub_pos, div_lt_one hN_pos]
    have hs_le : (s : ℝ) ≤ Fintype.card I := by exact_mod_cast hsN
    linarith
  have hsq : serflingHalfWidth (Fintype.card I) s α ^ 2 =
      (1 - ((s : ℝ) - 1) / (Fintype.card I : ℝ)) * Real.log (2 / α) / (2 * (s : ℝ)) := by
    rw [serflingHalfWidth_def]
    exact Real.sq_sqrt (div_nonneg (mul_nonneg hfpc_pos.le hlog_nn) (by positivity))
  let r : ℝ := (s : ℝ) * serflingHalfWidth (Fintype.card I) s α
  have hr_nn : 0 ≤ r := mul_nonneg hs_pos.le (serflingHalfWidth_nonneg _ _ _)
  have hserf := ProbabilityTheory.powersetCard_serfling_tail_lt (A := (Finset.univ : Finset I))
    (s := s) hs1 (by simpa using hsN) (x := fun i ↦ mislabelMatrix L (pop.submitted i) (v i))
    (a := 0) (b := 1) (r := r) zero_le_one (fun i _ ↦ mislabelMatrix_mem_Icc _ _) hr_nn
  have hevent : {Q : Finset I | serflingHalfWidth (Fintype.card I) s α < |xBar Q - θ|} =
      {Q : Finset I | r < |(∑ i ∈ Q, mislabelMatrix L (pop.submitted i) (v i)) -
        (s : ℝ) * ((∑ i ∈ (Finset.univ : Finset I), mislabelMatrix L (pop.submitted i) (v i)) /
          (#(Finset.univ : Finset I) : ℝ))|} := by
    ext Q
    simp only [Set.mem_ofPred_eq, Finset.card_univ]
    have hid : xBar Q - θ = ((∑ i ∈ Q, mislabelMatrix L (pop.submitted i) (v i)) -
        (s : ℝ) * ((∑ i : I, mislabelMatrix L (pop.submitted i) (v i)) / (Fintype.card I : ℝ))) /
        (s : ℝ) := by
      dsimp only [xBar, θ]
      rw [linearScore_def]
      field_simp [hs_pos.ne']
    rw [hid, abs_div, abs_of_pos hs_pos, lt_div_iff₀ hs_pos, mul_comm]
  have hexp_eq : 2 * Real.exp (-2 * r ^ 2 / ((s : ℝ) * ((1 : ℝ) - 0) ^ 2 *
      (1 - ((s : ℝ) - 1) / (#(Finset.univ : Finset I) : ℝ)))) = α := by
    simp only [Finset.card_univ, sub_zero, one_pow, mul_one]
    have hsub_ne : (Fintype.card I : ℝ) - ((s : ℝ) - 1) ≠ 0 := by
      have hlt : ((s : ℝ) - 1) < Fintype.card I := (div_lt_one hN_pos).mp (sub_pos.mp hfpc_pos)
      linarith
    have hrhs : -2 * r ^ 2 / ((s : ℝ) * (1 - ((s : ℝ) - 1) / (Fintype.card I : ℝ))) =
        -Real.log (2 / α) := by
      dsimp only [r]
      rw [mul_pow, hsq]
      field_simp [hs_pos.ne', hfpc_pos.ne', hsub_ne]
    rw [hrhs, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hα0)]
    field_simp [hα0.ne']
  rw [hevent]
  exact hserf.trans_eq hexp_eq

/-- **Serfling fixed-sample coverage (`sec:linear`)**: for `1 ≤ s ≤ N` and `0 < α ≤ 2`,
`1 - α ≤ P{|X̄_s - θ⋆| ≤ ε_s}`. -/
theorem serfling_mislabel_coverage {I L G : Type*} [Fintype I] [Fintype L] [Fintype G]
    [DecidableEq L] (pop : LabeledPopulation I L G) (v : I → L) {s : ℕ}
    (hs1 : 1 ≤ s) (hsN : s ≤ Fintype.card I) {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    let μ : Measure (Finset I) :=
      uniformOn ((Finset.univ : Finset I).powersetCard s : Set (Finset I))
    let xBar : Finset I → ℝ := fun Q ↦ (∑ i ∈ Q, mislabelMatrix L (pop.submitted i) (v i)) / s
    let θ := linearScore pop (mislabelMatrix L) v
    1 - α ≤ μ.real {Q | |xBar Q - θ| ≤ serflingHalfWidth (Fintype.card I) s α} := by
  classical
  intro μ xBar θ
  have hne : ((Finset.univ : Finset I).powersetCard s).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hsN)
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn ((Finset.univ : Finset I).powersetCard s).finite_toSet hne
  have htail := serfling_mislabel_tail_le pop v hs1 hsN hα0 hα2
  have hcompl : {Q : Finset I | |xBar Q - θ| ≤ serflingHalfWidth (Fintype.card I) s α}ᶜ =
      {Q : Finset I | serflingHalfWidth (Fintype.card I) s α < |xBar Q - θ|} := by
    ext Q; simp [not_le]
  have hle : (1 : ℝ) ≤ μ.real {Q | |xBar Q - θ| ≤ serflingHalfWidth (Fintype.card I) s α} +
      μ.real {Q | |xBar Q - θ| ≤ serflingHalfWidth (Fintype.card I) s α}ᶜ := by
    simpa only [Set.union_compl_self, probReal_univ] using measureReal_union_le (μ := μ)
      {Q | |xBar Q - θ| ≤ serflingHalfWidth (Fintype.card I) s α}
      {Q | |xBar Q - θ| ≤ serflingHalfWidth (Fintype.card I) s α}ᶜ
  rw [hcompl] at hle
  linarith

end SerflingBenchmark

/-! ### Ratio score matrices for recall and `F₁` (`sec:linear`, `app:scores`) -/

section RecallAndF1

variable {L : Type*} [DecidableEq L]

/-- Numerator contribution matrix `U_{rs} = 1{r = s₀ ∧ s = s₀}` for recall of species `s₀`. -/
def recallNumeratorMatrix (s₀ r s : L) : ℝ := if r = s₀ ∧ s = s₀ then 1 else 0

/-- Denominator contribution matrix `W_{rs} = 1{s = s₀}` for recall of species `s₀`. -/
def recallDenomMatrix (s₀ _r s : L) : ℝ := if s = s₀ then 1 else 0

lemma recallNumeratorMatrix_apply (s₀ r s : L) :
    recallNumeratorMatrix s₀ r s = if r = s₀ ∧ s = s₀ then 1 else 0 := by rfl

lemma recallDenomMatrix_apply (s₀ r s : L) :
    recallDenomMatrix s₀ r s = if s = s₀ then 1 else 0 := by rfl

/-- `ratioScore` of `(recallNumeratorMatrix s₀, recallDenomMatrix s₀)` equals class recall
`C_{s₀, s₀} / ∑_r C_{r, s₀}` (`sec:linear`, `app:scores`). -/
theorem ratioScore_recall_eq [Fintype L] (s₀ : L) (C : L → L → ℝ) :
    ratioScore (recallNumeratorMatrix s₀) (recallDenomMatrix s₀) C =
      C s₀ s₀ / ∑ r : L, C r s₀ := by
  rw [ratioScore_def, matrixInner_def, matrixInner_def]
  have hnum : (∑ r : L, ∑ s : L, recallNumeratorMatrix s₀ r s * C r s) = C s₀ s₀ := by
    simp [recallNumeratorMatrix_apply, ite_and]
  have hden : (∑ r : L, ∑ s : L, recallDenomMatrix s₀ r s * C r s) = ∑ r : L, C r s₀ := by
    simp [recallDenomMatrix_apply]
  rw [hnum, hden]

/-- Numerator contribution matrix `U_{rs} = 2 * 1{r = s₀ ∧ s = s₀}` for the `F₁` score of `s₀`. -/
def f1NumeratorMatrix (s₀ r s : L) : ℝ := if r = s₀ ∧ s = s₀ then 2 else 0

/-- Denominator contribution matrix `W_{rs} = 1{r = s₀} + 1{s = s₀}` for the `F₁` score of `s₀`. -/
def f1DenomMatrix (s₀ r s : L) : ℝ := (if r = s₀ then 1 else 0) + (if s = s₀ then 1 else 0)

lemma f1NumeratorMatrix_apply (s₀ r s : L) :
    f1NumeratorMatrix s₀ r s = if r = s₀ ∧ s = s₀ then 2 else 0 := by rfl

lemma f1DenomMatrix_apply (s₀ r s : L) :
    f1DenomMatrix s₀ r s = (if r = s₀ then 1 else 0) + (if s = s₀ then 1 else 0) := by rfl

/-- `ratioScore` of `(f1NumeratorMatrix s₀, f1DenomMatrix s₀)` equals the class `F₁` score
`2 C_{s₀, s₀} / (∑_s C_{s₀, s} + ∑_r C_{r, s₀})` (`sec:linear`, `app:scores`). -/
theorem ratioScore_f1_eq [Fintype L] (s₀ : L) (C : L → L → ℝ) :
    ratioScore (f1NumeratorMatrix s₀) (f1DenomMatrix s₀) C =
      (2 * C s₀ s₀) / ((∑ s : L, C s₀ s) + (∑ r : L, C r s₀)) := by
  rw [ratioScore_def, matrixInner_def, matrixInner_def]
  have hnum : (∑ r : L, ∑ s : L, f1NumeratorMatrix s₀ r s * C r s) = 2 * C s₀ s₀ := by
    simp [f1NumeratorMatrix_apply, ite_and]
  have hden : (∑ r : L, ∑ s : L, f1DenomMatrix s₀ r s * C r s) =
      (∑ s : L, C s₀ s) + (∑ r : L, C r s₀) := by
    simp only [f1DenomMatrix_apply, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    congr 1
    · simp
    · rw [Finset.sum_comm]; simp
  rw [hnum, hden]

end RecallAndF1

/-! ### CIFAR-10N worst-three reduction to fixed three-row linear averages
(`app:cifar-tail-settings`) -/

section CifarTailReduction

section Matrices

variable {L : Type*} [DecidableEq L]

/-- Fixed contribution matrix whose linear score equals the `k`-class average precision on subset
`S ⊆ R` (`app:cifar-tail-settings`). -/
noncomputable def subsetPrecisionMatrix (N : ℕ) (rowN : L → ℕ) (k : ℕ) (S : Finset L)
    (r s : L) : ℝ :=
  if r ∈ S ∧ r = s then (N : ℝ) / ((k : ℝ) * (rowN r : ℝ)) else 0

lemma subsetPrecisionMatrix_apply (N : ℕ) (rowN : L → ℕ) (k : ℕ) (S : Finset L) (r s : L) :
    subsetPrecisionMatrix N rowN k S r s =
      if r ∈ S ∧ r = s then (N : ℝ) / ((k : ℝ) * (rowN r : ℝ)) else 0 := by rfl

/-- Fixed contribution matrix whose linear score equals the `k`-class average taxonomic risk on
subset `S ⊆ R` (`app:cifar-tail-settings`). -/
noncomputable def subsetTaxonomicMatrix (N : ℕ) (rowN : L → ℕ) (k : ℕ) (d : L → L → ℝ)
    (S : Finset L) (r s : L) : ℝ :=
  if r ∈ S then ((N : ℝ) * d r s) / ((k : ℝ) * (rowN r : ℝ)) else 0

lemma subsetTaxonomicMatrix_apply (N : ℕ) (rowN : L → ℕ) (k : ℕ) (d : L → L → ℝ)
    (S : Finset L) (r s : L) :
    subsetTaxonomicMatrix N rowN k d S r s =
      if r ∈ S then ((N : ℝ) * d r s) / ((k : ℝ) * (rowN r : ℝ)) else 0 := by rfl

end Matrices

variable {I L G : Type*} [Fintype I] [Fintype L] [Fintype G] [DecidableEq L]

theorem linearScore_subsetPrecisionMatrix_eq (pop : LabeledPopulation I L G) (v : I → L)
    {k : ℕ} (hk : 0 < k) {S : Finset L} (hS : S ⊆ submittedLabels pop) :
    linearScore pop (subsetPrecisionMatrix (Fintype.card I) (rowCount pop) k S) v =
      (∑ r ∈ S, classPrecision (fun a b ↦ (confusionMatrix pop v a b : ℝ)) r) / (k : ℝ) := by
  have hN_pos : (0 : ℝ) < Fintype.card I := by
    have h := popSize_pos pop; rw [popSize_def] at h; exact Nat.cast_pos.mpr h
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [linearScore_eq_confusion_sum]
  have hterm : ∀ r : L, ∑ s : L, (confusionMatrix pop v r s : ℝ) *
      subsetPrecisionMatrix (Fintype.card I) (rowCount pop) k S r s =
      if r ∈ S then ((Fintype.card I : ℝ) * (confusionMatrix pop v r r : ℝ)) /
        ((k : ℝ) * (rowCount pop r : ℝ)) else 0 := fun r ↦ by
    by_cases hr : r ∈ S
    · simp only [hr, ↓reduceIte, subsetPrecisionMatrix_apply, true_and]
      rw [Finset.sum_eq_single r (fun s _ hne ↦ by simp [Ne.symm hne]) (fun h ↦ by simp at h)]
      simp only [↓reduceIte]; ring
    · simp [subsetPrecisionMatrix_apply, hr]
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrow_pos : (0 : ℝ) < rowCount pop r := Nat.cast_pos.mpr (rowCount_pos_of_mem (hS hr))
  have hsum_row : ∑ s : L, (confusionMatrix pop v r s : ℝ) = (rowCount pop r : ℝ) := by
    exact_mod_cast sum_confusionMatrix_row pop v r
  rw [classPrecision_def, hsum_row]
  field_simp [hN_pos.ne', hk_pos.ne', hrow_pos.ne']

theorem linearScore_subsetTaxonomicMatrix_eq (pop : LabeledPopulation I L G) (v : I → L)
    {k : ℕ} (hk : 0 < k) (d : L → L → ℝ) {S : Finset L} (hS : S ⊆ submittedLabels pop) :
    linearScore pop (subsetTaxonomicMatrix (Fintype.card I) (rowCount pop) k d S) v =
      (∑ r ∈ S, classTaxonomicRisk d (fun a b ↦ (confusionMatrix pop v a b : ℝ)) r) / (k : ℝ) := by
  have hN_pos : (0 : ℝ) < Fintype.card I := by
    have h := popSize_pos pop; rw [popSize_def] at h; exact Nat.cast_pos.mpr h
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [linearScore_eq_confusion_sum]
  have hterm : ∀ r : L, ∑ s : L, (confusionMatrix pop v r s : ℝ) *
      subsetTaxonomicMatrix (Fintype.card I) (rowCount pop) k d S r s =
      if r ∈ S then ((Fintype.card I : ℝ) * ∑ s : L, (confusionMatrix pop v r s : ℝ) * d r s) /
        ((k : ℝ) * (rowCount pop r : ℝ)) else 0 := fun r ↦ by
    by_cases hr : r ∈ S
    · simp only [hr, ↓reduceIte, subsetTaxonomicMatrix_apply, mul_div_assoc', ← Finset.sum_div]
      congr 1
      calc ∑ s : L, (confusionMatrix pop v r s : ℝ) * ((Fintype.card I : ℝ) * d r s)
          = ∑ s : L, (Fintype.card I : ℝ) * ((confusionMatrix pop v r s : ℝ) * d r s) :=
              Finset.sum_congr rfl fun s _ ↦ by ring
        _ = (Fintype.card I : ℝ) * ∑ s : L, (confusionMatrix pop v r s : ℝ) * d r s :=
              (Finset.mul_sum _ _ _).symm
    · simp [subsetTaxonomicMatrix_apply, hr]
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrow_pos : (0 : ℝ) < rowCount pop r := Nat.cast_pos.mpr (rowCount_pos_of_mem (hS hr))
  have hsum_row : ∑ s : L, (confusionMatrix pop v r s : ℝ) = (rowCount pop r : ℝ) := by
    exact_mod_cast sum_confusionMatrix_row pop v r
  rw [classTaxonomicRisk_def, hsum_row]
  field_simp [hN_pos.ne', hk_pos.ne', hrow_pos.ne']

/-- **Worst-`k` precision as minimum over fixed `k`-row linear scores (`app:cifar-tail-settings`)**:
`g_prec(C⋆) = min_{S ⊆ R, |S| = k} linearScore pop (subsetPrecisionMatrix N rowN k S) v`. -/
theorem worstKPrecision_eq_inf_linearScore (pop : LabeledPopulation I L G) (v : I → L)
    {R : Finset L} (hRsub : R ⊆ submittedLabels pop) {k : ℕ} (hk : 0 < k) (hR : k ≤ R.card) :
    worstKPrecision R k hk hR (fun r s ↦ (confusionMatrix pop v r s : ℝ)) =
      (R.powersetCard k).inf' (Finset.powersetCard_nonempty.mpr hR)
        fun S ↦ linearScore pop (subsetPrecisionMatrix (Fintype.card I) (rowCount pop) k S) v := by
  rw [worstKPrecision_def]
  refine Finset.inf'_congr _ rfl fun S hS ↦ ?_
  exact (linearScore_subsetPrecisionMatrix_eq pop v hk
    ((Finset.mem_powersetCard.mp hS).1.trans hRsub)).symm

/-- **Worst-`k` taxonomic risk as maximum over fixed `k`-row linear scores
(`app:cifar-tail-settings`)**:
`g_tax(C⋆) = max_{S ⊆ R, |S| = k} linearScore pop (subsetTaxonomicMatrix N rowN k d S) v`. -/
theorem worstKTaxonomicRisk_eq_sup_linearScore (pop : LabeledPopulation I L G) (v : I → L)
    {R : Finset L} (hRsub : R ⊆ submittedLabels pop) {k : ℕ} (hk : 0 < k) (hR : k ≤ R.card)
    (d : L → L → ℝ) :
    worstKTaxonomicRisk R k hk hR d (fun r s ↦ (confusionMatrix pop v r s : ℝ)) =
      (R.powersetCard k).sup' (Finset.powersetCard_nonempty.mpr hR)
        fun S ↦
          linearScore pop (subsetTaxonomicMatrix (Fintype.card I) (rowCount pop) k d S) v := by
  rw [worstKTaxonomicRisk_def]
  refine Finset.sup'_congr _ rfl fun S hS ↦ ?_
  exact (linearScore_subsetTaxonomicMatrix_eq pop v hk d
    ((Finset.mem_powersetCard.mp hS).1.trans hRsub)).symm

/-- Exact count `\binom{10}{3} = 120` of three-row subsets in CIFAR-10N
(`app:cifar-tail-settings`). -/
theorem card_powersetCard_ten_three :
    ((Finset.univ : Finset (Fin 10)).powersetCard 3).card = 120 := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

end CifarTailReduction

/-! ### Support-based scores: unseen-species lower bound and single-record presence
(`app:scores`) -/

section SupportBounds

private lemma measureReal_mono_ae_sup {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {s t : Set Ω} (hst : ∀ᵐ ω ∂P, ω ∈ s → ω ∈ t) : P.real s ≤ P.real t :=
  ENNReal.toReal_mono (measure_ne_top P t) (measure_mono_ae
    (hst.mono fun _ hω ↦ by simpa only [le_Prop_eq] using hω))

/-- **Unseen-species sample complexity lower bound (`app:scores`)**: any procedure declaring an
absent species absent at review time `T` with error probability at most `α` under every
single-record alternative `P_alt i` (coupled with null `P₀` via `μ i` so both agree whenever
record `i` is not reviewed by `T`) requires `N * (P₀{declaresAbsent} - α) ≤ 𝔼_{P₀}[T]`. -/
theorem unseenSpecies_expected_reviews_ge_of_coupling {I Ω : Type*} [Fintype I]
    {mΩ : MeasurableSpace Ω} {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    (P_alt : I → Measure Ω) (T : Ω → ℕ)
    (hT_int : Integrable (fun ω ↦ (T ω : ℝ)) P₀) (reviewed : ℕ → Ω → Finset I)
    (hrev_card : ∀ ω, (reviewed (T ω) ω).card ≤ T ω)
    (hrev_m : ∀ i : I, MeasurableSet {ω | i ∈ reviewed (T ω) ω})
    (declaresAbsent : Ω → Prop) (hdec_m : MeasurableSet {ω | declaresAbsent ω})
    (μ : I → Measure (Ω × Ω)) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ_fst : ∀ i, Measure.map Prod.fst (μ i) = P₀)
    (hμ_snd : ∀ i, Measure.map Prod.snd (μ i) = P_alt i)
    (hagree : ∀ i, ∀ᵐ p ∂(μ i), declaresAbsent p.1 ∧ i ∉ reviewed (T p.1) p.1 →
      declaresAbsent p.2)
    {α : ℝ} (herr : ∀ i, (P_alt i).real {ω | declaresAbsent ω} ≤ α) :
    (Fintype.card I : ℝ) * (P₀.real {ω | declaresAbsent ω} - α) ≤ ∫ ω, (T ω : ℝ) ∂P₀ := by
  have hsingle : ∀ i : I, P₀.real {ω | declaresAbsent ω} - α ≤
      P₀.real {ω | i ∈ reviewed (T ω) ω} := fun i ↦ by
    have hm_ev : MeasurableSet {ω | declaresAbsent ω ∧ i ∉ reviewed (T ω) ω} :=
      hdec_m.inter (hrev_m i).compl
    have hP₀_eq : P₀.real {ω | declaresAbsent ω ∧ i ∉ reviewed (T ω) ω} =
        (μ i).real {p : Ω × Ω | declaresAbsent p.1 ∧ i ∉ reviewed (T p.1) p.1} := by
      rw [measureReal_def, ← hμ_fst i, Measure.map_apply measurable_fst hm_ev]
      rfl
    have hPalt_eq : (P_alt i).real {ω | declaresAbsent ω} =
        (μ i).real {p : Ω × Ω | declaresAbsent p.2} := by
      rw [measureReal_def, ← hμ_snd i, Measure.map_apply measurable_snd hdec_m]
      rfl
    have hnot : P₀.real {ω | declaresAbsent ω ∧ i ∉ reviewed (T ω) ω} ≤ α := by
      rw [hP₀_eq]
      exact (measureReal_mono_ae_sup (hagree i)).trans (hPalt_eq ▸ herr i)
    have hsub : {ω | declaresAbsent ω} ⊆
        {ω | declaresAbsent ω ∧ i ∉ reviewed (T ω) ω} ∪ {ω | i ∈ reviewed (T ω) ω} :=
      fun ω hω ↦ by
        by_cases hmem : i ∈ reviewed (T ω) ω
        · exact Or.inr hmem
        · exact Or.inl ⟨hω, hmem⟩
    have hunion := (measureReal_mono hsub (measure_ne_top P₀ _)).trans (measureReal_union_le _ _)
    linarith
  have hsum_ge : (Fintype.card I : ℝ) * (P₀.real {ω | declaresAbsent ω} - α) ≤
      ∑ i : I, P₀.real {ω | i ∈ reviewed (T ω) ω} := by
    calc (Fintype.card I : ℝ) * (P₀.real {ω | declaresAbsent ω} - α)
        = ∑ _i : I, (P₀.real {ω | declaresAbsent ω} - α) := by simp [mul_sub]
      _ ≤ ∑ i : I, P₀.real {ω | i ∈ reviewed (T ω) ω} :=
          Finset.sum_le_sum fun i _ ↦ hsingle i
  have hind_eq : ∀ i : I, P₀.real {ω | i ∈ reviewed (T ω) ω} =
      ∫ ω, {ω' | i ∈ reviewed (T ω') ω'}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P₀ := fun i ↦ by
    exact (integral_indicator_one (hrev_m i)).symm
  have hint_ind : ∀ i ∈ (Finset.univ : Finset I),
      Integrable (fun ω ↦ {ω' | i ∈ reviewed (T ω') ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) P₀ :=
    fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hrev_m i)
  have hsum_int : ∑ i : I, P₀.real {ω | i ∈ reviewed (T ω) ω} =
      ∫ ω, (∑ i : I, {ω' | i ∈ reviewed (T ω') ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P₀ := by
    simp_rw [hind_eq]
    exact (integral_finsetSum Finset.univ hint_ind).symm
  have hle_T : ∫ ω, (∑ i : I, {ω' | i ∈ reviewed (T ω') ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P₀ ≤
      ∫ ω, (T ω : ℝ) ∂P₀ := by
    refine integral_mono (integrable_finsetSum Finset.univ hint_ind) hT_int fun ω ↦ ?_
    classical
    have hcard_eq : (∑ i : I, {ω' | i ∈ reviewed (T ω') ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) =
        ((reviewed (T ω) ω).card : ℝ) := by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard_eq]
    exact_mod_cast hrev_card ω
  exact hsum_ge.trans (hsum_int ▸ hle_T)

/-- Exact `(1 - α) N ≤ 𝔼_{P₀}[T]` corollary when the procedure declares absent almost surely
under the null `P₀` (`app:scores`). -/
theorem unseenSpecies_expected_reviews_ge_one_sub {I Ω : Type*} [Fintype I]
    {mΩ : MeasurableSpace Ω} {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    (P_alt : I → Measure Ω) (T : Ω → ℕ)
    (hT_int : Integrable (fun ω ↦ (T ω : ℝ)) P₀) (reviewed : ℕ → Ω → Finset I)
    (hrev_card : ∀ ω, (reviewed (T ω) ω).card ≤ T ω)
    (hrev_m : ∀ i : I, MeasurableSet {ω | i ∈ reviewed (T ω) ω})
    (declaresAbsent : Ω → Prop) (hdec_m : MeasurableSet {ω | declaresAbsent ω})
    (hnull : ∀ᵐ ω ∂P₀, declaresAbsent ω)
    (μ : I → Measure (Ω × Ω)) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ_fst : ∀ i, Measure.map Prod.fst (μ i) = P₀)
    (hμ_snd : ∀ i, Measure.map Prod.snd (μ i) = P_alt i)
    (hagree : ∀ i, ∀ᵐ p ∂(μ i), declaresAbsent p.1 ∧ i ∉ reviewed (T p.1) p.1 →
      declaresAbsent p.2)
    {α : ℝ} (herr : ∀ i, (P_alt i).real {ω | declaresAbsent ω} ≤ α) :
    (1 - α) * (Fintype.card I : ℝ) ≤ ∫ ω, (T ω : ℝ) ∂P₀ := by
  have hP0_one : P₀.real {ω | declaresAbsent ω} = 1 := by
    have heq : {ω | declaresAbsent ω} =ᵐ[P₀] (Set.univ : Set Ω) := by
      filter_upwards [hnull] with ω hω
      simp [hω]
    rw [measureReal_congr heq, probReal_univ]
  have h := unseenSpecies_expected_reviews_ge_of_coupling P_alt T hT_int reviewed hrev_card
    hrev_m declaresAbsent hdec_m μ hμ_fst hμ_snd hagree herr
  rw [hP0_one, mul_comm] at h
  exact h

/-- **Presence certification (`app:scores`)**: a single audited record `i ∈ A` with verified label
`v i = s` deterministically certifies that species `s` is present (`1 ≤ ∑_r C⋆_{rs}`,
`speciesPresent C⋆ s = 1`, `0 < p^\star_s`). -/
theorem one_verified_record_certifies_presence {I L G : Type*} [Fintype I] [Fintype L]
    [Fintype G] [DecidableEq L] (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) {s : L} (hex : ∃ i ∈ A, v i = s) :
    let C : L → L → ℝ := fun r t ↦ (confusionMatrix pop v r t : ℝ)
    1 ≤ auditedVerifiedCount v A s ∧ 1 ≤ colAbundance C s ∧ speciesPresent C s = 1 ∧
      1 / (Fintype.card I : ℝ) ≤ correctedProp C s := by
  intro C
  obtain ⟨i, hiA, hiv⟩ := hex
  have haud_pos : 1 ≤ auditedVerifiedCount v A s := by
    rw [auditedVerifiedCount_def]
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiA, hiv⟩⟩
  have hcol_ge : (1 : ℝ) ≤ colAbundance C s := by
    rw [colAbundance_def]
    have hle := auditedVerifiedCount_le_confusionMatrix_sum pop v A s
    have hnat : 1 ≤ ∑ r : L, confusionMatrix pop v r s := haud_pos.trans hle
    dsimp only [C]
    exact_mod_cast hnat
  have hpres : speciesPresent C s = 1 := by
    classical
    rw [speciesPresent_apply]
    simp [lt_of_lt_of_le zero_lt_one hcol_ge]
  have htot : matrixTotal C = (Fintype.card I : ℝ) := by
    rw [matrixTotal_def]; dsimp only [C]; exact_mod_cast sum_confusionMatrix_all pop v
  have hprop : 1 / (Fintype.card I : ℝ) ≤ correctedProp C s := by
    rw [correctedProp_def, htot, one_div, inv_eq_one_div]
    exact div_le_div_of_nonneg_right hcol_ge (Nat.cast_nonneg _)
  exact ⟨haud_pos, hcol_ge, hpres, hprop⟩

end SupportBounds

end Papers.arxiv_2610_33262
