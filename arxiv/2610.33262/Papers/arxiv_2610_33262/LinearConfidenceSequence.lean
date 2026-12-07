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
public import PaperLib.Statistics.Sequential.ConfidenceSequence

/-!
# Confidence Sequences for Auditing Linear and Ratio Score Functions

This module formalizes Ville's inequality (`lem:ville`), predictable range bounds for
prediction-corrected IPW observations (`app:linear-proofs`), the two-sided linear betting
confidence sequence (`thm:linear-cs`), predictable plug-in variance stakes and optimal stake
selection (`eq:stakes`), grid monotonicity (`app:linear-proofs`), and the extension to ratio
scores (`app:scores`) from `arXiv:2610.33262v2`.

## Main declarations

- `Papers.arxiv_2610_33262.ville_supermartingale_ge_le`,
  `Papers.arxiv_2610_33262.ville_supermartingale_one_div_le`
- `Papers.arxiv_2610_33262.ipwLowerBound`, `Papers.arxiv_2610_33262.ipwUpperBound`,
  `Papers.arxiv_2610_33262.ipwLowerBound_le_ipwObsAt`,
  `Papers.arxiv_2610_33262.ipwObsAt_le_ipwUpperBound`,
  `Papers.arxiv_2610_33262.stronglyMeasurable_ipwLowerBound`,
  `Papers.arxiv_2610_33262.stronglyMeasurable_ipwUpperBound`
- `Papers.arxiv_2610_33262.linearPlusEProcess`,
  `Papers.arxiv_2610_33262.linearMinusEProcess`,
  `Papers.arxiv_2610_33262.linearPlusEProcess_isTestMartingale`,
  `Papers.arxiv_2610_33262.linearMinusEProcess_isTestMartingale`,
  `Papers.arxiv_2610_33262.linearConfSet`, `Papers.arxiv_2610_33262.linearConfSet_coverage`,
  `Papers.arxiv_2610_33262.isConfidenceSequence_linearConfSet`
- `Papers.arxiv_2610_33262.runningMeanZ`, `Papers.arxiv_2610_33262.runningVarZ`,
  `Papers.arxiv_2610_33262.horizonStake`, `Papers.arxiv_2610_33262.cappedPlusStake`,
  `Papers.arxiv_2610_33262.cappedMinusStake`, `Papers.arxiv_2610_33262.optimal_stake_bound`,
  `Papers.arxiv_2610_33262.optimal_stake_eq`
- `Papers.arxiv_2610_33262.gridConfSet`, `Papers.arxiv_2610_33262.gridConfSet_coverage`
- `Papers.arxiv_2610_33262.ratioDiffMatrix`, `Papers.arxiv_2610_33262.ratioIpwObsAt`,
  `Papers.arxiv_2610_33262.ratioIpwObs_condExp_zero`, `Papers.arxiv_2610_33262.ratioConfSet`,
  `Papers.arxiv_2610_33262.ratioConfSet_coverage`

## Source correspondence

- `appendices/confidence_sequences_appendices.tex`.
- `sections/auditing_linear.tex`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2610_33262

/-! ### Ville's inequality (`lem:ville`) -/

section VilleInequality

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}

/-- **Lemma `lem:ville` (Threshold form)**: for a nonnegative supermartingale `(W_t)` with
`∫ W_0 ≤ 1` on a finite measure space, `P.real {ω | ∃ t : ℕ, c ≤ W t ω} ≤ 1 / c` for `c > 0`.
-/
theorem ville_supermartingale_ge_le_of_integral_le [IsFiniteMeasure P]
    [SigmaFiniteFiltration P ℱ] {W : ℕ → Ω → ℝ} (hW : Supermartingale W ℱ P)
    (hnn : ∀ t, 0 ≤ᵐ[P] W t) (hinit : ∫ ω, W 0 ω ∂P ≤ 1) {c : ℝ} (hc : 0 < c) :
    P.real {ω | ∃ t : ℕ, c ≤ W t ω} ≤ 1 / c :=
  (hW.measureReal_exists_ge_le_div hnn hc).trans (div_le_div_of_nonneg_right hinit hc.le)

/-- **Lemma `lem:ville` (Exact `W 0 = 1` form)**: for a nonnegative supermartingale `(W_t)` with
`W 0 = 1` on a probability space, `P.real {ω | ∃ t : ℕ, c ≤ W t ω} ≤ 1 / c` for every `c > 0`. -/
theorem ville_supermartingale_ge_le [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ}
    (hW : Supermartingale W ℱ P) (hnn : ∀ t, 0 ≤ᵐ[P] W t) (hW0 : W 0 = 1) {c : ℝ}
    (hc : 0 < c) :
    P.real {ω | ∃ t : ℕ, c ≤ W t ω} ≤ 1 / c := by
  have hint : ∫ ω, W 0 ω ∂P ≤ 1 := by simp [hW0]
  exact ville_supermartingale_ge_le_of_integral_le hW hnn hint hc

/-- **Lemma `lem:ville` (Reciprocal level `1 / α` form, `∫ W 0 ≤ 1`)**: for a nonnegative
supermartingale `(W_t)` with `∫ W_0 ≤ 1`, `P.real {ω | ∃ t : ℕ, 1 / α ≤ W t ω} ≤ α` for `α > 0`.
-/
theorem ville_supermartingale_one_div_le_of_integral_le [IsFiniteMeasure P]
    [SigmaFiniteFiltration P ℱ] {W : ℕ → Ω → ℝ} (hW : Supermartingale W ℱ P)
    (hnn : ∀ t, 0 ≤ᵐ[P] W t) (hinit : ∫ ω, W 0 ω ∂P ≤ 1) {α : ℝ} (hα : 0 < α) :
    P.real {ω | ∃ t : ℕ, 1 / α ≤ W t ω} ≤ α :=
  hW.measureReal_exists_one_div_le_le hnn hinit hα

/-- **Lemma `lem:ville` (Reciprocal level `1 / α` form, `W 0 = 1`)**: for a nonnegative
supermartingale `(W_t)` with `W 0 = 1` on a probability space,
`P.real {ω | ∃ t : ℕ, 1 / α ≤ W t ω} ≤ α` for every `α > 0`. -/
theorem ville_supermartingale_one_div_le [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ}
    (hW : Supermartingale W ℱ P) (hnn : ∀ t, 0 ≤ᵐ[P] W t) (hW0 : W 0 = 1) {α : ℝ}
    (hα : 0 < α) :
    P.real {ω | ∃ t : ℕ, 1 / α ≤ W t ω} ≤ α := by
  have hint : ∫ ω, W 0 ω ∂P ≤ 1 := by simp [hW0]
  exact ville_supermartingale_one_div_le_of_integral_le hW hnn hint hα

end VilleInequality

/-! ### Predictable range bounds for IPW observations (`app:linear-proofs`) -/

section StratumExtremal

variable {I L G : Type*} [Fintype I] [Fintype L] [Fintype G]

/-- Minimum possible score contribution `min_v D_{r(g), v}` in stratum `g`. -/
def stratumMinContrib (pop : LabeledPopulation I L G) (D : L → L → ℝ) (g : G) : ℝ :=
  Finset.univ.inf' (@Finset.univ_nonempty L _ pop.nonemptyLabels) fun s : L ↦ D (pop.stratumRow g) s

lemma stratumMinContrib_def (pop : LabeledPopulation I L G) (D : L → L → ℝ) (g : G) :
    stratumMinContrib pop D g =
      Finset.univ.inf' (@Finset.univ_nonempty L _ pop.nonemptyLabels)
        fun s : L ↦ D (pop.stratumRow g) s := by rfl

lemma stratumMinContrib_le (pop : LabeledPopulation I L G) (D : L → L → ℝ) (g : G) (s : L) :
    stratumMinContrib pop D g ≤ D (pop.stratumRow g) s := by
  rw [stratumMinContrib_def]; exact Finset.inf'_le _ (Finset.mem_univ s)

lemma nonneg_stratumMinContrib_of_Icc (pop : LabeledPopulation I L G) {D : L → L → ℝ}
    (hD : ∀ r s, D r s ∈ Set.Icc (0 : ℝ) 1) (g : G) : 0 ≤ stratumMinContrib pop D g := by
  rw [stratumMinContrib_def, Finset.le_inf'_iff]; exact fun s _ ↦ (hD _ s).1

/-- Maximum possible score contribution `max_v D_{r(g), v}` in stratum `g`. -/
def stratumMaxContrib (pop : LabeledPopulation I L G) (D : L → L → ℝ) (g : G) : ℝ :=
  Finset.univ.sup' (@Finset.univ_nonempty L _ pop.nonemptyLabels) fun s : L ↦ D (pop.stratumRow g) s

lemma stratumMaxContrib_def (pop : LabeledPopulation I L G) (D : L → L → ℝ) (g : G) :
    stratumMaxContrib pop D g =
      Finset.univ.sup' (@Finset.univ_nonempty L _ pop.nonemptyLabels)
        fun s : L ↦ D (pop.stratumRow g) s := by rfl

lemma le_stratumMaxContrib (pop : LabeledPopulation I L G) (D : L → L → ℝ) (g : G) (s : L) :
    D (pop.stratumRow g) s ≤ stratumMaxContrib pop D g := by
  rw [stratumMaxContrib_def]
  exact Finset.le_sup' (fun s : L ↦ D (pop.stratumRow g) s) (Finset.mem_univ s)

lemma stratumMaxContrib_le_one_of_Icc (pop : LabeledPopulation I L G) {D : L → L → ℝ}
    (hD : ∀ r s, D r s ∈ Set.Icc (0 : ℝ) 1) (g : G) : stratumMaxContrib pop D g ≤ 1 := by
  rw [stratumMaxContrib_def, Finset.sup'_le_iff]; exact fun s _ ↦ (hD _ s).2

end StratumExtremal

private lemma stronglyMeasurable_finset_inf' {G Ω : Type*} {m : MeasurableSpace Ω}
    (S : Finset G) (hS : S.Nonempty) {f : G → Ω → ℝ} (hf : ∀ g, StronglyMeasurable[m] (f g)) :
    StronglyMeasurable[m] (fun ω ↦ S.inf' hS fun g ↦ f g ω) := by
  classical
  revert hS
  refine Finset.induction_on S (fun h ↦ by simp at h) fun a s _ ih hne ↦ ?_
  by_cases hs : s.Nonempty
  · exact (funext fun ω ↦ Finset.inf'_insert hs fun g ↦ f g ω) ▸ (hf a).inf (ih hs)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs, hf a]

private lemma stronglyMeasurable_finset_sup' {G Ω : Type*} {m : MeasurableSpace Ω}
    (S : Finset G) (hS : S.Nonempty) {f : G → Ω → ℝ} (hf : ∀ g, StronglyMeasurable[m] (f g)) :
    StronglyMeasurable[m] (fun ω ↦ S.sup' hS fun g ↦ f g ω) := by
  classical
  revert hS
  refine Finset.induction_on S (fun h ↦ by simp at h) fun a s _ ih hne ↦ ?_
  by_cases hs : s.Nonempty
  · exact (funext fun ω ↦ Finset.sup'_insert hs fun g ↦ f g ω) ▸ (hf a).sup (ih hs)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs, hf a]

private lemma stronglyMeasurable_predStratumMean_here {I L G Ω : Type*}
    [Fintype I] [Fintype L] [Fintype G] {m : MeasurableSpace Ω}
    (pop : LabeledPopulation I L G) (D : L → L → ℝ) {q : Ω → G → L → ℝ}
    (hq_m : ∀ g s, StronglyMeasurable[m] (fun ω ↦ q ω g s)) (g : G) :
    StronglyMeasurable[m] (fun ω ↦ predStratumMean pop D (q ω) g) := by
  have heq : (fun ω ↦ predStratumMean pop D (q ω) g) =
      fun ω ↦ ∑ s : L, D (pop.stratumRow g) s * q ω g s :=
    funext fun ω ↦ predStratumMean_def pop D (q ω) g
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum _ fun s _ ↦ stronglyMeasurable_const.fun_mul (hq_m g s)

section RangeBounds

variable {I L G : Type*} [Fintype I] [Fintype L] [Fintype G] [DecidableEq I] [DecidableEq G]

/-- Strata with strictly positive remaining unaudited record count `M_{g,t} > 0`. -/
def activeStrata (pop : LabeledPopulation I L G) (A : Finset I) : Finset G :=
  Finset.univ.filter fun g : G ↦ 0 < remSize pop A g

lemma activeStrata_def (pop : LabeledPopulation I L G) (A : Finset I) :
    activeStrata pop A = Finset.univ.filter fun g : G ↦ 0 < remSize pop A g := by rfl

@[simp]
lemma mem_activeStrata_iff (pop : LabeledPopulation I L G) (A : Finset I) (g : G) :
    g ∈ activeStrata pop A ↔ 0 < remSize pop A g := by simp [activeStrata_def]

@[simp]
lemma activeStrata_univ (pop : LabeledPopulation I L G) :
    activeStrata pop Finset.univ = ∅ := by ext g; simp

lemma activeStrata_nonempty_iff (pop : LabeledPopulation I L G) (A : Finset I) :
    (activeStrata pop A).Nonempty ↔ A ≠ Finset.univ := by
  simpa [Finset.Nonempty] using exists_remSize_pos_iff pop A

/-- Minimum residual IPW shift `(M_{g,t} / (N π_{g,t})) (min_v D_{r(g),v} - d_{r(g)}ᵀ q_{g,t})`
for stratum `g`. -/
noncomputable def ipwLowerOffset (pop : LabeledPopulation I L G) (D : L → L → ℝ)
    (A : Finset I) (q : G → L → ℝ) (π : G → ℝ) (g : G) : ℝ :=
  ((remSize pop A g : ℝ) / ((Fintype.card I : ℝ) * π g)) *
    (stratumMinContrib pop D g - predStratumMean pop D q g)

lemma ipwLowerOffset_def (pop : LabeledPopulation I L G) (D : L → L → ℝ)
    (A : Finset I) (q : G → L → ℝ) (π : G → ℝ) (g : G) :
    ipwLowerOffset pop D A q π g = ((remSize pop A g : ℝ) / ((Fintype.card I : ℝ) * π g)) *
      (stratumMinContrib pop D g - predStratumMean pop D q g) := by rfl

/-- Maximum residual IPW shift `(M_{g,t} / (N π_{g,t})) (max_v D_{r(g),v} - d_{r(g)}ᵀ q_{g,t})`
for stratum `g`. -/
noncomputable def ipwUpperOffset (pop : LabeledPopulation I L G) (D : L → L → ℝ)
    (A : Finset I) (q : G → L → ℝ) (π : G → ℝ) (g : G) : ℝ :=
  ((remSize pop A g : ℝ) / ((Fintype.card I : ℝ) * π g)) *
    (stratumMaxContrib pop D g - predStratumMean pop D q g)

lemma ipwUpperOffset_def (pop : LabeledPopulation I L G) (D : L → L → ℝ)
    (A : Finset I) (q : G → L → ℝ) (π : G → ℝ) (g : G) :
    ipwUpperOffset pop D A q π g = ((remSize pop A g : ℝ) / ((Fintype.card I : ℝ) * π g)) *
      (stratumMaxContrib pop D g - predStratumMean pop D q g) := by rfl

/-- Predictable lower bound `\underline{Z}_t` (`app:linear-proofs`) on the next IPW audit
observation `Z_t`. Equals `linearScore` when `A = Finset.univ`. -/
noncomputable def ipwLowerBound (pop : LabeledPopulation I L G) (D : L → L → ℝ)
    (v : I → L) (A : Finset I) (q : G → L → ℝ) (π : G → ℝ) : ℝ :=
  predScoreEst pop D v A q +
    if h : (activeStrata pop A).Nonempty then
      (activeStrata pop A).inf' h (ipwLowerOffset pop D A q π)
    else 0

lemma ipwLowerBound_def (pop : LabeledPopulation I L G) (D : L → L → ℝ)
    (v : I → L) (A : Finset I) (q : G → L → ℝ) (π : G → ℝ) :
    ipwLowerBound pop D v A q π = predScoreEst pop D v A q +
      if h : (activeStrata pop A).Nonempty then
        (activeStrata pop A).inf' h (ipwLowerOffset pop D A q π)
      else 0 := by rfl

@[simp]
lemma ipwLowerBound_univ (pop : LabeledPopulation I L G) (D : L → L → ℝ)
    (v : I → L) (q : G → L → ℝ) (π : G → ℝ) :
    ipwLowerBound pop D v Finset.univ q π = linearScore pop D v := by
  simp [ipwLowerBound_def, predScoreEst_def, linearScore_def]

/-- Predictable upper bound `\overline{Z}_t` (`app:linear-proofs`) on the next IPW audit
observation `Z_t`. Equals `linearScore` when `A = Finset.univ`. -/
noncomputable def ipwUpperBound (pop : LabeledPopulation I L G) (D : L → L → ℝ)
    (v : I → L) (A : Finset I) (q : G → L → ℝ) (π : G → ℝ) : ℝ :=
  predScoreEst pop D v A q +
    if h : (activeStrata pop A).Nonempty then
      (activeStrata pop A).sup' h (ipwUpperOffset pop D A q π)
    else 0

lemma ipwUpperBound_def (pop : LabeledPopulation I L G) (D : L → L → ℝ)
    (v : I → L) (A : Finset I) (q : G → L → ℝ) (π : G → ℝ) :
    ipwUpperBound pop D v A q π = predScoreEst pop D v A q +
      if h : (activeStrata pop A).Nonempty then
        (activeStrata pop A).sup' h (ipwUpperOffset pop D A q π)
      else 0 := by rfl

@[simp]
lemma ipwUpperBound_univ (pop : LabeledPopulation I L G) (D : L → L → ℝ)
    (v : I → L) (q : G → L → ℝ) (π : G → ℝ) :
    ipwUpperBound pop D v Finset.univ q π = linearScore pop D v := by
  simp [ipwUpperBound_def, predScoreEst_def, linearScore_def]

private lemma ipwObsAt_rem_setup (pop : LabeledPopulation I L G) {A : Finset I}
    (hA : A ≠ Finset.univ) {j : I} (hj : j ∉ A) {π : G → ℝ}
    (hpi : ∀ g, 0 < remSize pop A g → 0 < π g) :
    (activeStrata pop A).Nonempty ∧ pop.stratum j ∈ activeStrata pop A ∧
      0 ≤ (remSize pop A (pop.stratum j) : ℝ) / ((Fintype.card I : ℝ) * π (pop.stratum j)) := by
  have hne := (activeStrata_nonempty_iff pop A).mpr hA
  have hrem_pos := (remSize_pos_iff pop A (pop.stratum j)).mpr ⟨j, rfl, hj⟩
  have hmem := (mem_activeStrata_iff pop A (pop.stratum j)).mpr hrem_pos
  have hN_pos : (0 : ℝ) < Fintype.card I :=
    Nat.cast_pos.mpr (@Fintype.card_pos I _ pop.nonemptyRecords)
  exact ⟨hne, hmem, div_nonneg (Nat.cast_nonneg _) (mul_pos hN_pos (hpi _ hrem_pos)).le⟩

/-- Pointwise lower range bound (`app:linear-proofs`): `\underline{Z}_t ≤ Z_t` whenever either
`A = Finset.univ` or `j ∉ A` and `π_{g,t} > 0` on remaining strata. -/
theorem ipwLowerBound_le_ipwObsAt (pop : LabeledPopulation I L G) (D : L → L → ℝ)
    (v : I → L) (A : Finset I) (q : G → L → ℝ) (π : G → ℝ) (j : I)
    (hj : A ≠ Finset.univ → j ∉ A) (hpi : ∀ g, 0 < remSize pop A g → 0 < π g) :
    ipwLowerBound pop D v A q π ≤ ipwObsAt pop D v A q π j := by
  by_cases hA : A = Finset.univ
  · subst hA; rw [ipwLowerBound_univ, ipwObsAt_univ]
  · obtain ⟨hne, hmem, hwt_nn⟩ := ipwObsAt_rem_setup pop hA (hj hA) hpi
    have hmin_le : stratumMinContrib pop D (pop.stratum j) ≤ D (pop.submitted j) (v j) := by
      rw [pop.submitted_eq_stratumRow j]; exact stratumMinContrib_le pop D (pop.stratum j) (v j)
    have hoff_le : ipwLowerOffset pop D A q π (pop.stratum j) ≤
        ((remSize pop A (pop.stratum j) : ℝ) / ((Fintype.card I : ℝ) * π (pop.stratum j))) *
          (D (pop.submitted j) (v j) - predStratumMean pop D q (pop.stratum j)) := by
      rw [ipwLowerOffset_def]; exact mul_le_mul_of_nonneg_left (sub_le_sub_right hmin_le _) hwt_nn
    rw [ipwLowerBound_def, ipwObsAt_def]; simp only [hne, ↓reduceDIte]
    exact add_le_add_right ((Finset.inf'_le (ipwLowerOffset pop D A q π) hmem).trans hoff_le) _

/-- Pointwise upper range bound (`app:linear-proofs`): `Z_t ≤ \overline{Z}_t` whenever either
`A = Finset.univ` or `j ∉ A` and `π_{g,t} > 0` on remaining strata. -/
theorem ipwObsAt_le_ipwUpperBound (pop : LabeledPopulation I L G) (D : L → L → ℝ)
    (v : I → L) (A : Finset I) (q : G → L → ℝ) (π : G → ℝ) (j : I)
    (hj : A ≠ Finset.univ → j ∉ A) (hpi : ∀ g, 0 < remSize pop A g → 0 < π g) :
    ipwObsAt pop D v A q π j ≤ ipwUpperBound pop D v A q π := by
  by_cases hA : A = Finset.univ
  · subst hA; rw [ipwUpperBound_univ, ipwObsAt_univ]
  · obtain ⟨hne, hmem, hwt_nn⟩ := ipwObsAt_rem_setup pop hA (hj hA) hpi
    have hle_max : D (pop.submitted j) (v j) ≤ stratumMaxContrib pop D (pop.stratum j) := by
      rw [pop.submitted_eq_stratumRow j]; exact le_stratumMaxContrib pop D (pop.stratum j) (v j)
    have hoff_le : ((remSize pop A (pop.stratum j) : ℝ) /
          ((Fintype.card I : ℝ) * π (pop.stratum j))) *
          (D (pop.submitted j) (v j) - predStratumMean pop D q (pop.stratum j)) ≤
        ipwUpperOffset pop D A q π (pop.stratum j) := by
      rw [ipwUpperOffset_def]; exact mul_le_mul_of_nonneg_left (sub_le_sub_right hle_max _) hwt_nn
    rw [ipwUpperBound_def, ipwObsAt_def]; simp only [hne, ↓reduceDIte]
    exact add_le_add_right (hoff_le.trans (Finset.le_sup' (ipwUpperOffset pop D A q π) hmem)) _

/-- Specialization of `ipwLowerOffset` for `[0, 1]`-valued contributions `D r s ∈ [0, 1]`. -/
theorem ipwLowerOffset_ge_of_Icc (pop : LabeledPopulation I L G) {D : L → L → ℝ}
    (hD : ∀ r s, D r s ∈ Set.Icc (0 : ℝ) 1) (A : Finset I) (q : G → L → ℝ)
    {π : G → ℝ} {g : G} (hpi : 0 ≤ π g) :
    ((remSize pop A g : ℝ) / ((Fintype.card I : ℝ) * π g)) * (0 - predStratumMean pop D q g) ≤
      ipwLowerOffset pop D A q π g := by
  rw [ipwLowerOffset_def]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (nonneg_stratumMinContrib_of_Icc pop hD g) _)
    (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hpi))

/-- Specialization of `ipwUpperOffset` for `[0, 1]`-valued contributions `D r s ∈ [0, 1]`. -/
theorem ipwUpperOffset_le_of_Icc (pop : LabeledPopulation I L G) {D : L → L → ℝ}
    (hD : ∀ r s, D r s ∈ Set.Icc (0 : ℝ) 1) (A : Finset I) (q : G → L → ℝ)
    {π : G → ℝ} {g : G} (hpi : 0 ≤ π g) :
    ipwUpperOffset pop D A q π g ≤
      ((remSize pop A g : ℝ) / ((Fintype.card I : ℝ) * π g)) * (1 - predStratumMean pop D q g) := by
  rw [ipwUpperOffset_def]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (stratumMaxContrib_le_one_of_Icc pop hD g) _)
    (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hpi))

/-- Specialization of `ipwLowerOffset_ge_of_Icc` to `mislabelMatrix`. -/
theorem ipwLowerOffset_mislabelMatrix_ge [DecidableEq L] (pop : LabeledPopulation I L G)
    (A : Finset I) (q : G → L → ℝ) {π : G → ℝ} {g : G} (hpi : 0 ≤ π g) :
    ((remSize pop A g : ℝ) / ((Fintype.card I : ℝ) * π g)) *
        (0 - predStratumMean pop (mislabelMatrix L) q g) ≤
      ipwLowerOffset pop (mislabelMatrix L) A q π g :=
  ipwLowerOffset_ge_of_Icc pop (fun r s ↦ mislabelMatrix_mem_Icc r s) A q hpi

/-- Specialization of `ipwUpperOffset_le_of_Icc` to `mislabelMatrix`. -/
theorem ipwUpperOffset_mislabelMatrix_le [DecidableEq L] (pop : LabeledPopulation I L G)
    (A : Finset I) (q : G → L → ℝ) {π : G → ℝ} {g : G} (hpi : 0 ≤ π g) :
    ipwUpperOffset pop (mislabelMatrix L) A q π g ≤
      ((remSize pop A g : ℝ) / ((Fintype.card I : ℝ) * π g)) *
        (1 - predStratumMean pop (mislabelMatrix L) q g) :=
  ipwUpperOffset_le_of_Icc pop (fun r s ↦ mislabelMatrix_mem_Icc r s) A q hpi

private lemma sm_div_here {Ω : Type*} {m : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : StronglyMeasurable[m] f) (hg : StronglyMeasurable[m] g) :
    StronglyMeasurable[m] (fun ω ↦ f ω / g ω) := by
  simpa only [div_eq_mul_inv] using hf.fun_mul hg.fun_inv₀

private lemma stronglyMeasurable_predScoreEst_step {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} (pop : LabeledPopulation I L G)
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (D : L → L → ℝ) (v : I → L)
    {q : Ω → G → L → ℝ} (hq_m : ∀ g s, StronglyMeasurable[ℱ n] (fun ω ↦ q ω g s)) :
    StronglyMeasurable[ℱ n] (fun ω ↦ predScoreEst pop D v (audited n ω) (q ω)) := by
  have heq : (fun ω ↦ predScoreEst pop D v (audited n ω) (q ω)) =
      fun ω ↦ ((∑ i ∈ audited n ω, D (pop.submitted i) (v i)) +
        ∑ g : G, (remSize pop (audited n ω) g : ℝ) * predStratumMean pop D (q ω) g) /
        (Fintype.card I : ℝ) := funext fun ω ↦ predScoreEst_def pop D v (audited n ω) (q ω)
  rw [heq]
  exact sm_div_here
    ((hAudit.stronglyMeasurable_sum_audited n (f := fun _ i ↦ D (pop.submitted i) (v i))
        fun _ ↦ stronglyMeasurable_const).fun_add
      (Finset.stronglyMeasurable_fun_sum _ fun g _ ↦
        (hAudit.stronglyMeasurable_remSize n g).fun_mul
          (stronglyMeasurable_predStratumMean_here pop D hq_m g)))
    stronglyMeasurable_const

private lemma measurableSet_activeStrata_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} (pop : LabeledPopulation I L G)
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (S : Finset G) :
    MeasurableSet[ℱ n] {ω | activeStrata pop (audited n ω) = S} := by
  have hm (g : G) : MeasurableSet[ℱ n] {ω | 0 < remSize pop (audited n ω) g} := by
    simpa only [Nat.cast_pos (α := ℝ)] using @measurableSet_lt _ _ _ _ _ (ℱ n) _ _ _ _ _
      (@measurable_const ℝ Ω _ (ℱ n) 0) (hAudit.stronglyMeasurable_remSize n g).measurable
  have heq : {ω | activeStrata pop (audited n ω) = S} =
      (⋂ g ∈ S, {ω | 0 < remSize pop (audited n ω) g}) ∩
        (⋂ g ∈ Sᶜ, {ω | 0 < remSize pop (audited n ω) g}ᶜ) := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_compl, mem_compl_iff,
      Finset.ext_iff, mem_activeStrata_iff]
    exact ⟨fun h ↦ ⟨fun g hg ↦ (h g).mpr hg, fun g hg hpos ↦ hg ((h g).mp hpos)⟩,
      fun ⟨h1, h2⟩ g ↦ ⟨fun hpos ↦ by_contra fun hg ↦ h2 g hg hpos, fun hg ↦ h1 g hg⟩⟩
  rw [heq]
  exact (MeasurableSet.biInter (Finset.countable_toSet S) fun g _ ↦ hm g).inter
    (MeasurableSet.biInter (Finset.countable_toSet Sᶜ) fun g _ ↦ (hm g).compl)

private lemma stronglyMeasurable_ipwBound_aux {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} (pop : LabeledPopulation I L G)
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (D : L → L → ℝ) (v : I → L)
    {q : Ω → G → L → ℝ} (hq_m : ∀ g s, StronglyMeasurable[ℱ n] (fun ω ↦ q ω g s))
    (c : G → ℝ) (agg : (S : Finset G) → S.Nonempty → (G → ℝ) → ℝ)
    (hagg_sm : ∀ (S : Finset G) (hS : S.Nonempty) (f : G → Ω → ℝ),
      (∀ g, StronglyMeasurable[ℱ n] (f g)) → StronglyMeasurable[ℱ n] fun ω ↦ agg S hS (f · ω)) :
    StronglyMeasurable[ℱ n] fun ω ↦
      predScoreEst pop D v (audited n ω) (q ω) +
        if h : (activeStrata pop (audited n ω)).Nonempty then
          agg (activeStrata pop (audited n ω)) h (fun g ↦
            ((remSize pop (audited n ω) g : ℝ) / ((Fintype.card I : ℝ) * pi n ω g)) *
              (c g - predStratumMean pop D (q ω) g))
        else 0 := by
  let f (g : G) (ω : Ω) : ℝ :=
    ((remSize pop (audited n ω) g : ℝ) / ((Fintype.card I : ℝ) * pi n ω g)) *
      (c g - predStratumMean pop D (q ω) g)
  have hf (g : G) : StronglyMeasurable[ℱ n] (f g) :=
    (sm_div_here (hAudit.stronglyMeasurable_remSize n g)
      (stronglyMeasurable_const.fun_mul (hAudit.pi_measurable n g))).fun_mul
      (stronglyMeasurable_const.fun_sub (stronglyMeasurable_predStratumMean_here pop D hq_m g))
  refine (stronglyMeasurable_predScoreEst_step pop hAudit n D v hq_m).fun_add ?_
  rw [show (fun ω ↦ if h : (activeStrata pop (audited n ω)).Nonempty then
      agg (activeStrata pop (audited n ω)) h (fun g ↦ f g ω) else 0) =
    fun ω ↦ ∑ S : Finset G, {ω | activeStrata pop (audited n ω) = S}.indicator
      (fun ω ↦ if h : S.Nonempty then agg S h (fun g ↦ f g ω) else 0) ω from by
    ext ω
    rw [Finset.sum_eq_single (activeStrata pop (audited n ω))
      (fun S _ hS ↦ Set.indicator_of_notMem (by simp [Ne.symm hS]) _)
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    simp]
  refine Finset.stronglyMeasurable_fun_sum _ fun S _ ↦ StronglyMeasurable.indicator ?_
    (measurableSet_activeStrata_eq pop hAudit n S)
  by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte]
  · exact hagg_sm S hS f hf
  · exact stronglyMeasurable_const

/-- Predictability of `ipwLowerBound`: `\underline{Z}_t` is `ℱ_{t-1}`-strongly measurable. -/
theorem stronglyMeasurable_ipwLowerBound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} (pop : LabeledPopulation I L G)
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (D : L → L → ℝ) (v : I → L)
    {q : Ω → G → L → ℝ} (hq_m : ∀ g s, StronglyMeasurable[ℱ n] (fun ω ↦ q ω g s)) :
    StronglyMeasurable[ℱ n]
      (fun ω ↦ ipwLowerBound pop D v (audited n ω) (q ω) (pi n ω)) := by
  simpa only [ipwLowerBound_def, ipwLowerOffset_def] using
    stronglyMeasurable_ipwBound_aux pop hAudit n D v hq_m (stratumMinContrib pop D)
      (fun S hS g ↦ S.inf' hS g) (fun S hS _ hf ↦ stronglyMeasurable_finset_inf' S hS hf)

/-- Predictability of `ipwUpperBound`: `\overline{Z}_t` is `ℱ_{t-1}`-strongly measurable. -/
theorem stronglyMeasurable_ipwUpperBound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} (pop : LabeledPopulation I L G)
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (D : L → L → ℝ) (v : I → L)
    {q : Ω → G → L → ℝ} (hq_m : ∀ g s, StronglyMeasurable[ℱ n] (fun ω ↦ q ω g s)) :
    StronglyMeasurable[ℱ n]
      (fun ω ↦ ipwUpperBound pop D v (audited n ω) (q ω) (pi n ω)) := by
  simpa only [ipwUpperBound_def, ipwUpperOffset_def] using
    stronglyMeasurable_ipwBound_aux pop hAudit n D v hq_m (stratumMaxContrib pop D)
      (fun S hS g ↦ S.sup' hS g) (fun S hS _ hf ↦ stronglyMeasurable_finset_sup' S hS hf)

/-- Almost-sure lower and upper range bounds along an `IsAdaptiveAudit` process. -/
theorem ae_ipwBounds_of_isAdaptiveAudit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} (pop : LabeledPopulation I L G)
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (D : L → L → ℝ)
    (v : I → L) (q : Ω → G → L → ℝ) :
    ∀ᵐ ω ∂P,
      ipwLowerBound pop D v (audited n ω) (q ω) (pi n ω) ≤
        ipwObsAt pop D v (audited n ω) (q ω) (pi n ω) (rec n ω) ∧
      ipwObsAt pop D v (audited n ω) (q ω) (pi n ω) (rec n ω) ≤
        ipwUpperBound pop D v (audited n ω) (q ω) (pi n ω) := by
  have hpi_all := ae_all_iff.mpr (hAudit.pi_pos_of_rem_pos n)
  filter_upwards [hAudit.rec_notMem_audited n, hpi_all] with ω hrec hpi
  exact ⟨ipwLowerBound_le_ipwObsAt pop D v (audited n ω) (q ω) (pi n ω) (rec n ω) hrec hpi,
    ipwObsAt_le_ipwUpperBound pop D v (audited n ω) (q ω) (pi n ω) (rec n ω) hrec hpi⟩

end RangeBounds

/-! ### Linear betting e-processes and Theorem `thm:linear-cs` -/

section LinearEProcesses

/-- Upper-tail linear betting e-process `E^+_t(m) = ∏_{i < t} (1 + λ^+_i(m) (Z_i - m))`
(`sections/auditing_linear.tex`). -/
def linearPlusEProcess {Ω : Type*} (Z : ℕ → Ω → ℝ) (lamPlus : ℕ → Ω → ℝ → ℝ) (m : ℝ) :
    ℕ → Ω → ℝ :=
  bettingWealthProcess Z (fun n ω ↦ lamPlus n ω m) m

lemma linearPlusEProcess_def {Ω : Type*} (Z : ℕ → Ω → ℝ) (lamPlus : ℕ → Ω → ℝ → ℝ) (m : ℝ) :
    linearPlusEProcess Z lamPlus m = bettingWealthProcess Z (fun n ω ↦ lamPlus n ω m) m := by rfl

@[simp]
lemma linearPlusEProcess_zero {Ω : Type*} (Z : ℕ → Ω → ℝ) (lamPlus : ℕ → Ω → ℝ → ℝ) (m : ℝ) :
    linearPlusEProcess Z lamPlus m 0 = 1 :=
  bettingWealthProcess_zero Z (fun n ω ↦ lamPlus n ω m) m

@[simp]
lemma linearPlusEProcess_succ {Ω : Type*} (Z : ℕ → Ω → ℝ) (lamPlus : ℕ → Ω → ℝ → ℝ)
    (m : ℝ) (n : ℕ) (ω : Ω) :
    linearPlusEProcess Z lamPlus m (n + 1) ω =
      linearPlusEProcess Z lamPlus m n ω * (1 + lamPlus n ω m * (Z n ω - m)) :=
  bettingWealthProcess_succ Z (fun n ω ↦ lamPlus n ω m) m n ω

theorem linearPlusEProcess_eq_prod {Ω : Type*} (Z : ℕ → Ω → ℝ) (lamPlus : ℕ → Ω → ℝ → ℝ)
    (m : ℝ) (t : ℕ) (ω : Ω) :
    linearPlusEProcess Z lamPlus m t ω = ∏ i ∈ Finset.range t, (1 + lamPlus i ω m * (Z i ω - m)) :=
  bettingWealthProcess_eq_prod Z (fun n ω ↦ lamPlus n ω m) m t ω

/-- Lower-tail linear betting e-process `E^-_t(m) = ∏_{i < t} (1 - λ^-_i(m) (Z_i - m))`
(`sections/auditing_linear.tex`). -/
def linearMinusEProcess {Ω : Type*} (Z : ℕ → Ω → ℝ) (lamMinus : ℕ → Ω → ℝ → ℝ) (m : ℝ) :
    ℕ → Ω → ℝ :=
  bettingWealthProcess Z (fun n ω ↦ -lamMinus n ω m) m

lemma linearMinusEProcess_def {Ω : Type*} (Z : ℕ → Ω → ℝ) (lamMinus : ℕ → Ω → ℝ → ℝ) (m : ℝ) :
    linearMinusEProcess Z lamMinus m = bettingWealthProcess Z (fun n ω ↦ -lamMinus n ω m) m := by
  rfl

@[simp]
lemma linearMinusEProcess_zero {Ω : Type*} (Z : ℕ → Ω → ℝ) (lamMinus : ℕ → Ω → ℝ → ℝ) (m : ℝ) :
    linearMinusEProcess Z lamMinus m 0 = 1 :=
  bettingWealthProcess_zero Z (fun n ω ↦ -lamMinus n ω m) m

@[simp]
lemma linearMinusEProcess_succ {Ω : Type*} (Z : ℕ → Ω → ℝ) (lamMinus : ℕ → Ω → ℝ → ℝ)
    (m : ℝ) (n : ℕ) (ω : Ω) :
    linearMinusEProcess Z lamMinus m (n + 1) ω =
      linearMinusEProcess Z lamMinus m n ω * (1 - lamMinus n ω m * (Z n ω - m)) := by
  simp only [linearMinusEProcess_def, bettingWealthProcess_succ, neg_mul, ← sub_eq_add_neg]

theorem linearMinusEProcess_eq_prod {Ω : Type*} (Z : ℕ → Ω → ℝ) (lamMinus : ℕ → Ω → ℝ → ℝ)
    (m : ℝ) (t : ℕ) (ω : Ω) :
    linearMinusEProcess Z lamMinus m t ω =
      ∏ i ∈ Finset.range t, (1 - lamMinus i ω m * (Z i ω - m)) := by
  simp only [linearMinusEProcess_def, bettingWealthProcess_eq_prod, neg_mul, ← sub_eq_add_neg]

/-- Factor positivity for upper-tail stakes (`app:linear-proofs`): if `0 ≤ λ^+`, `l ≤ z`, and
`l < m → λ^+ ≤ 0.9 / (m - l)`, then `0.1 ≤ 1 + λ^+ (z - m)`. -/
theorem one_add_mul_sub_ge_one_tenth {lam l z m : ℝ} (hlam : 0 ≤ lam) (hlz : l ≤ z)
    (hcap : l < m → lam ≤ (9 / 10 : ℝ) / (m - l)) :
    (1 / 10 : ℝ) ≤ 1 + lam * (z - m) := by
  by_cases hlm : l < m
  · have hmul : lam * (m - l) ≤ 9 / 10 := (le_div_iff₀ (sub_pos.mpr hlm)).mp (hcap hlm)
    have hprod : -(lam * (m - l)) ≤ lam * (z - m) := by
      simpa only [mul_neg] using mul_le_mul_of_nonneg_left (by linarith : -(m - l) ≤ z - m) hlam
    linarith
  · have hprod : 0 ≤ lam * (z - m) := mul_nonneg hlam (by linarith)
    linarith

/-- Factor positivity for lower-tail stakes (`app:linear-proofs`): if `0 ≤ λ^-`, `z ≤ u`, and
`m < u → λ^- ≤ 0.9 / (u - m)`, then `0.1 ≤ 1 - λ^- (z - m)`. -/
theorem one_sub_mul_sub_ge_one_tenth {lam u z m : ℝ} (hlam : 0 ≤ lam) (hzu : z ≤ u)
    (hcap : m < u → lam ≤ (9 / 10 : ℝ) / (u - m)) : (1 / 10 : ℝ) ≤ 1 - lam * (z - m) := by
  have h := one_add_mul_sub_ge_one_tenth (l := -u) (z := -z) (m := -m) hlam (neg_le_neg hzu)
    (fun hlt ↦ by convert hcap (by linarith) using 2; ring)
  linarith

private lemma one_add_mul_sub_nonneg {lam l z m : ℝ} (hlam : 0 ≤ lam) (hlz : l ≤ z)
    (hcap : l < m → lam ≤ (9 / 10 : ℝ) / (m - l)) : 0 ≤ 1 + lam * (z - m) := by
  linarith [one_add_mul_sub_ge_one_tenth hlam hlz hcap]

private lemma one_sub_mul_sub_nonneg {lam u z m : ℝ} (hlam : 0 ≤ lam) (hzu : z ≤ u)
    (hcap : m < u → lam ≤ (9 / 10 : ℝ) / (u - m)) : 0 ≤ 1 - lam * (z - m) := by
  linarith [one_sub_mul_sub_ge_one_tenth hlam hzu hcap]

/-- Two-sided linear confidence set `I_t = {m | ∀ s ≤ t, E^+_s(m) < 2/α ∧ E^-_s(m) < 2/α}`
(`thm:linear-cs`). -/
def linearConfSet {Ω : Type*} (Z : ℕ → Ω → ℝ) (lamPlus lamMinus : ℕ → Ω → ℝ → ℝ)
    (α : ℝ) (t : ℕ) (ω : Ω) : Set ℝ :=
  {m | ∀ s ≤ t,
    linearPlusEProcess Z lamPlus m s ω < 2 / α ∧ linearMinusEProcess Z lamMinus m s ω < 2 / α}

lemma linearConfSet_def {Ω : Type*} (Z : ℕ → Ω → ℝ) (lamPlus lamMinus : ℕ → Ω → ℝ → ℝ)
    (α : ℝ) (t : ℕ) (ω : Ω) :
    linearConfSet Z lamPlus lamMinus α t ω = {m | ∀ s ≤ t,
      linearPlusEProcess Z lamPlus m s ω < 2 / α ∧
        linearMinusEProcess Z lamMinus m s ω < 2 / α} := by rfl

@[simp]
lemma mem_linearConfSet_iff {Ω : Type*} {Z : ℕ → Ω → ℝ}
    {lamPlus lamMinus : ℕ → Ω → ℝ → ℝ} {α : ℝ} {t : ℕ} {ω : Ω} {m : ℝ} :
    m ∈ linearConfSet Z lamPlus lamMinus α t ω ↔ ∀ s ≤ t,
      linearPlusEProcess Z lamPlus m s ω < 2 / α ∧
        linearMinusEProcess Z lamMinus m s ω < 2 / α := Iff.rfl

theorem linearConfSet_antitone {Ω : Type*} (Z : ℕ → Ω → ℝ)
    (lamPlus lamMinus : ℕ → Ω → ℝ → ℝ) (α : ℝ) (ω : Ω) :
    Antitone (fun t ↦ linearConfSet Z lamPlus lamMinus α t ω) :=
  fun _ _ hst _ hm u hu ↦ hm u (hu.trans hst)

/-- Equivalence between `linearConfSet` and the intersection of two running-intersection
e-process confidence sequences at significance level `α / 2`. -/
theorem linearConfSet_eq_runningIntersection {Ω : Type*} (Z : ℕ → Ω → ℝ)
    (lamPlus lamMinus : ℕ → Ω → ℝ → ℝ) (α : ℝ) (t : ℕ) (ω : Ω) :
    linearConfSet Z lamPlus lamMinus α t ω =
      runningIntersection
          (eProcessConfidenceSeq (fun m ↦ linearPlusEProcess Z lamPlus m) (α / 2)) t ω ∩
        runningIntersection
          (eProcessConfidenceSeq (fun m ↦ linearMinusEProcess Z lamMinus m) (α / 2)) t ω := by
  ext m
  simp only [mem_linearConfSet_iff, mem_inter_iff, mem_runningIntersection_iff,
    mem_eProcessConfidenceSeq_iff, one_div_div]
  exact ⟨fun h ↦ ⟨fun s hs ↦ (h s hs).1, fun s hs ↦ (h s hs).2⟩,
    fun ⟨h1, h2⟩ s hs ↦ ⟨h1 s hs, h2 s hs⟩⟩

private lemma two_eProcess_miscoverage_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P] {E₁ E₂ : ℕ → Ω → ℝ}
    (hE₁ : IsEProcess E₁ ℱ P) (hE₂ : IsEProcess E₂ ℱ P) {α : ℝ} (hα : 0 < α) :
    P.real {ω | ∃ t : ℕ, ∃ s ≤ t, ¬ (E₁ s ω < 2 / α ∧ E₂ s ω < 2 / α)} ≤ α := by
  have hsub : {ω | ∃ t : ℕ, ∃ s ≤ t, ¬ (E₁ s ω < 2 / α ∧ E₂ s ω < 2 / α)} ⊆
      {ω | ∃ s : ℕ, 1 / (α / 2) ≤ E₁ s ω} ∪ {ω | ∃ s : ℕ, 1 / (α / 2) ≤ E₂ s ω} := by
    rintro ω ⟨_, s, _, hs⟩; rw [not_and_or, not_lt, not_lt, ← one_div_div α 2] at hs
    exact hs.imp (fun h1 ↦ ⟨s, h1⟩) (fun h2 ↦ ⟨s, h2⟩)
  have h1 := hE₁.measureReal_exists_one_div_le (half_pos hα)
  have h2 := hE₂.measureReal_exists_one_div_le (half_pos hα)
  linarith [(measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)]

private lemma two_eProcess_coverage {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {E₁ E₂ : ℕ → Ω → ℝ}
    (hE₁ : IsEProcess E₁ ℱ P) (hE₂ : IsEProcess E₂ ℱ P) {α : ℝ} (hα : 0 < α) :
    1 - α ≤ P.real {ω | ∀ t : ℕ, ∀ s ≤ t, E₁ s ω < 2 / α ∧ E₂ s ω < 2 / α} := by
  have hmeas_step (s : ℕ) : MeasurableSet {ω | E₁ s ω < 2 / α ∧ E₂ s ω < 2 / α} :=
    ((measurableSet_lt ((hE₁.stronglyAdapted s).mono (ℱ.le s)).measurable measurable_const).inter
      (measurableSet_lt ((hE₂.stronglyAdapted s).mono (ℱ.le s)).measurable measurable_const))
  have hmeas_all : MeasurableSet {ω | ∀ t : ℕ, ∀ s ≤ t, E₁ s ω < 2 / α ∧ E₂ s ω < 2 / α} := by
    have heq : {ω | ∀ t : ℕ, ∀ s ≤ t, E₁ s ω < 2 / α ∧ E₂ s ω < 2 / α} =
        ⋂ t : ℕ, ⋂ s ∈ Set.Iic t, {ω | E₁ s ω < 2 / α ∧ E₂ s ω < 2 / α} := by ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun t ↦
      MeasurableSet.biInter (Set.to_countable _) fun s _ ↦ hmeas_step s
  have hcompl : {ω | ∀ t : ℕ, ∀ s ≤ t, E₁ s ω < 2 / α ∧ E₂ s ω < 2 / α}ᶜ =
      {ω | ∃ t : ℕ, ∃ s ≤ t, ¬ (E₁ s ω < 2 / α ∧ E₂ s ω < 2 / α)} := by ext ω; simp [not_forall]
  have hmisc := two_eProcess_miscoverage_le hE₁ hE₂ hα
  rw [← hcompl, measureReal_compl hmeas_all, probReal_univ] at hmisc; linarith

/-- Intersection of two `IsConfidenceSequence`s at levels `α₁` and `α₂` gives a confidence
sequence at level `α₁ + α₂`. -/
theorem IsConfidenceSequence.inter {Ω Θ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Θ → Measure Ω} {C₁ C₂ : ℕ → Ω → Set Θ} {α₁ α₂ : ℝ}
    [∀ θ, IsFiniteMeasure (P θ)]
    (h₁ : IsConfidenceSequence ℱ P C₁ α₁) (h₂ : IsConfidenceSequence ℱ P C₂ α₂) :
    IsConfidenceSequence ℱ P (fun t ω ↦ C₁ t ω ∩ C₂ t ω) (α₁ + α₂) := by
  refine ⟨fun θ n ↦ (h₁.measurableSet_mem θ n).inter (h₂.measurableSet_mem θ n), fun θ ↦ ?_⟩
  have hsub : {ω | ∃ n : ℕ, θ ∉ C₁ n ω ∩ C₂ n ω} ⊆
      {ω | ∃ n : ℕ, θ ∉ C₁ n ω} ∪ {ω | ∃ n : ℕ, θ ∉ C₂ n ω} := by
    rintro ω ⟨n, hn⟩; rw [Set.mem_inter_iff, not_and_or] at hn
    exact hn.imp (fun h ↦ ⟨n, h⟩) (fun h ↦ ⟨n, h⟩)
  exact ((measureReal_mono hsub (measure_ne_top (P θ) _)).trans (measureReal_union_le _ _)).trans
    (add_le_add (h₁.measureReal_exists_notMem_le θ) (h₂.measureReal_exists_notMem_le θ))

/-- Two-sided e-process inversion theorem: intersecting running intersections of two e-process
confidence sequences at level `α / 2` yields a `(1 - α)`-confidence sequence. -/
theorem isConfidenceSequence_two_sided_eProcess {Ω Θ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Θ → Measure Ω} [∀ θ, IsFiniteMeasure (P θ)]
    {E₁ E₂ : Θ → ℕ → Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hE₁ : ∀ θ, IsEProcess (E₁ θ) ℱ (P θ)) (hE₂ : ∀ θ, IsEProcess (E₂ θ) ℱ (P θ)) :
    IsConfidenceSequence ℱ P (fun t ω ↦ runningIntersection (eProcessConfidenceSeq E₁ (α / 2)) t ω ∩
      runningIntersection (eProcessConfidenceSeq E₂ (α / 2)) t ω) α := by
  have h₁ := (isConfidenceSequence_eProcessConfidenceSeq (half_pos hα) hE₁).runningIntersection
  have h₂ := (isConfidenceSequence_eProcessConfidenceSeq (half_pos hα) hE₂).runningIntersection
  simpa only [add_halves] using IsConfidenceSequence.inter h₁ h₂

section StochasticLinearCS

variable {I L G : Type*} [Fintype I] [Fintype L] [Fintype G] [DecidableEq I] [DecidableEq G]
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}

/-- Strong `ℱ (n + 1)`-measurability of the `n`-th linear IPW observation `Z_n`. -/
theorem stronglyMeasurable_ipwObs_step (pop : LabeledPopulation I L G)
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (D : L → L → ℝ) (v : I → L)
    {q : ℕ → Ω → G → L → ℝ} (hq_m : ∀ n g s, StronglyMeasurable[ℱ n] (fun ω ↦ q n ω g s)) :
    StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ ipwObsAt pop D v (audited n ω) (q n ω) (pi n ω) (rec n ω)) := by
  simp_rw [ipwObsAt_eq_generalIpwObsAt]
  exact hAudit.stronglyMeasurable_generalIpwObs n (D := fun _ r s ↦ D r s)
    (fun _ _ ↦ stronglyMeasurable_const) v (stronglyMeasurable_predStratumMean_here pop D (hq_m n))

/-- Upper-tail linear betting process `E^+_t(θ⋆)` is a test martingale under `P`. -/
theorem linearPlusEProcess_isTestMartingale [IsProbabilityMeasure P]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
    {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (D : L → L → ℝ)
    (v : I → L) {q : ℕ → Ω → G → L → ℝ}
    (hq_m : ∀ n g s, StronglyMeasurable[ℱ n] (fun ω ↦ q n ω g s))
    (hq_bdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q n ω g s| ≤ C) {lamPlus : ℕ → Ω → ℝ → ℝ}
    (hlam_m : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ lamPlus n ω (linearScore pop D v)))
    (hfac : ∀ n, ∀ᵐ ω ∂P, 0 ≤ 1 + lamPlus n ω (linearScore pop D v) *
      (ipwObsAt pop D v (audited n ω) (q n ω) (pi n ω) (rec n ω) - linearScore pop D v)) :
    IsTestMartingale (linearPlusEProcess
      (fun n ω ↦ ipwObsAt pop D v (audited n ω) (q n ω) (pi n ω) (rec n ω))
      lamPlus (linearScore pop D v)) ℱ P :=
  isTestMartingale_bettingWealthProcess
    (fun n ↦ stronglyMeasurable_ipwObs_step pop hAudit n D v hq_m)
    (fun n ↦ ipwObs_integrable hAudit n D v (hq_m n) (hq_bdd n))
    hlam_m hfac (fun n ↦ ipwObs_condExp_eq hAudit n D v (hq_m n) (hq_bdd n))

/-- Upper-tail linear betting process `E^+_t(θ⋆)` is a test martingale under predictable stakes
satisfying the `0.9 / (θ⋆ - \underline{Z}_t)` cap. -/
theorem linearPlusEProcess_isTestMartingale_of_cap [IsProbabilityMeasure P]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
    {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (D : L → L → ℝ)
    (v : I → L) {q : ℕ → Ω → G → L → ℝ}
    (hq_m : ∀ n g s, StronglyMeasurable[ℱ n] (fun ω ↦ q n ω g s))
    (hq_bdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q n ω g s| ≤ C) {lamPlus : ℕ → Ω → ℝ → ℝ}
    (hlam_m : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ lamPlus n ω (linearScore pop D v)))
    (hlam_nn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ lamPlus n ω (linearScore pop D v))
    (hcap : ∀ n, ∀ᵐ ω ∂P,
      ipwLowerBound pop D v (audited n ω) (q n ω) (pi n ω) < linearScore pop D v →
        lamPlus n ω (linearScore pop D v) ≤ (9 / 10 : ℝ) /
          (linearScore pop D v - ipwLowerBound pop D v (audited n ω) (q n ω) (pi n ω))) :
    IsTestMartingale (linearPlusEProcess
      (fun n ω ↦ ipwObsAt pop D v (audited n ω) (q n ω) (pi n ω) (rec n ω))
      lamPlus (linearScore pop D v)) ℱ P := by
  refine linearPlusEProcess_isTestMartingale hAudit D v hq_m hq_bdd hlam_m fun n ↦ ?_
  filter_upwards [ae_ipwBounds_of_isAdaptiveAudit pop hAudit n D v (q n), hlam_nn n, hcap n]
    with ω hbd hnn hc; exact one_add_mul_sub_nonneg hnn hbd.1 hc

/-- Lower-tail linear betting process `E^-_t(θ⋆)` is a test martingale under `P`. -/
theorem linearMinusEProcess_isTestMartingale [IsProbabilityMeasure P]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
    {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (D : L → L → ℝ)
    (v : I → L) {q : ℕ → Ω → G → L → ℝ}
    (hq_m : ∀ n g s, StronglyMeasurable[ℱ n] (fun ω ↦ q n ω g s))
    (hq_bdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q n ω g s| ≤ C) {lamMinus : ℕ → Ω → ℝ → ℝ}
    (hlam_m : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ lamMinus n ω (linearScore pop D v)))
    (hfac : ∀ n, ∀ᵐ ω ∂P, 0 ≤ 1 - lamMinus n ω (linearScore pop D v) *
      (ipwObsAt pop D v (audited n ω) (q n ω) (pi n ω) (rec n ω) - linearScore pop D v)) :
    IsTestMartingale (linearMinusEProcess
      (fun n ω ↦ ipwObsAt pop D v (audited n ω) (q n ω) (pi n ω) (rec n ω))
      lamMinus (linearScore pop D v)) ℱ P := by
  have hfac' : ∀ n, ∀ᵐ ω ∂P, 0 ≤ 1 + (-lamMinus n ω (linearScore pop D v)) *
      (ipwObsAt pop D v (audited n ω) (q n ω) (pi n ω) (rec n ω) - linearScore pop D v) :=
    fun n ↦ by filter_upwards [hfac n] with ω hω; linarith
  exact isTestMartingale_bettingWealthProcess
    (fun n ↦ stronglyMeasurable_ipwObs_step pop hAudit n D v hq_m)
    (fun n ↦ ipwObs_integrable hAudit n D v (hq_m n) (hq_bdd n))
    (fun n ↦ (hlam_m n).neg) hfac' (fun n ↦ ipwObs_condExp_eq hAudit n D v (hq_m n) (hq_bdd n))

/-- Lower-tail linear betting process `E^-_t(θ⋆)` is a test martingale under predictable stakes
satisfying the `0.9 / (\overline{Z}_t - θ⋆)` cap. -/
theorem linearMinusEProcess_isTestMartingale_of_cap [IsProbabilityMeasure P]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
    {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (D : L → L → ℝ)
    (v : I → L) {q : ℕ → Ω → G → L → ℝ}
    (hq_m : ∀ n g s, StronglyMeasurable[ℱ n] (fun ω ↦ q n ω g s))
    (hq_bdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q n ω g s| ≤ C) {lamMinus : ℕ → Ω → ℝ → ℝ}
    (hlam_m : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ lamMinus n ω (linearScore pop D v)))
    (hlam_nn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ lamMinus n ω (linearScore pop D v))
    (hcap : ∀ n, ∀ᵐ ω ∂P,
      linearScore pop D v < ipwUpperBound pop D v (audited n ω) (q n ω) (pi n ω) →
        lamMinus n ω (linearScore pop D v) ≤ (9 / 10 : ℝ) /
          (ipwUpperBound pop D v (audited n ω) (q n ω) (pi n ω) - linearScore pop D v)) :
    IsTestMartingale (linearMinusEProcess
      (fun n ω ↦ ipwObsAt pop D v (audited n ω) (q n ω) (pi n ω) (rec n ω))
      lamMinus (linearScore pop D v)) ℱ P := by
  refine linearMinusEProcess_isTestMartingale hAudit D v hq_m hq_bdd hlam_m fun n ↦ ?_
  filter_upwards [ae_ipwBounds_of_isAdaptiveAudit pop hAudit n D v (q n), hlam_nn n, hcap n]
    with ω hbd hnn hc; exact one_sub_mul_sub_nonneg hnn hbd.2 hc

private lemma linearConfSet_isEProcesses [IsProbabilityMeasure P]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
    {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (D : L → L → ℝ)
    (v : I → L) {q : ℕ → Ω → G → L → ℝ}
    (hq_m : ∀ n g s, StronglyMeasurable[ℱ n] (fun ω ↦ q n ω g s))
    (hq_bdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q n ω g s| ≤ C) {lamPlus lamMinus : ℕ → Ω → ℝ → ℝ}
    (hp_m : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ lamPlus n ω (linearScore pop D v)))
    (hm_m : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ lamMinus n ω (linearScore pop D v)))
    (hp_fac : ∀ n, ∀ᵐ ω ∂P, 0 ≤ 1 + lamPlus n ω (linearScore pop D v) *
      (ipwObsAt pop D v (audited n ω) (q n ω) (pi n ω) (rec n ω) - linearScore pop D v))
    (hm_fac : ∀ n, ∀ᵐ ω ∂P, 0 ≤ 1 - lamMinus n ω (linearScore pop D v) *
      (ipwObsAt pop D v (audited n ω) (q n ω) (pi n ω) (rec n ω) - linearScore pop D v)) :
    let Z := fun n ω ↦ ipwObsAt pop D v (audited n ω) (q n ω) (pi n ω) (rec n ω)
    IsEProcess (linearPlusEProcess Z lamPlus (linearScore pop D v)) ℱ P ∧
      IsEProcess (linearMinusEProcess Z lamMinus (linearScore pop D v)) ℱ P :=
  ⟨(linearPlusEProcess_isTestMartingale hAudit D v hq_m hq_bdd hp_m hp_fac).isEProcess,
   (linearMinusEProcess_isTestMartingale hAudit D v hq_m hq_bdd hm_m hm_fac).isEProcess⟩

/-- **Theorem `thm:linear-cs` (Miscoverage bound)**: for any labeling `v : I → L` and `0 < α`,
`P.real {ω | ∃ t, θ⋆ ∉ I_t(ω)} ≤ α`. -/
theorem linearConfSet_miscoverage_le [IsProbabilityMeasure P]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
    {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (D : L → L → ℝ)
    (v : I → L) {q : ℕ → Ω → G → L → ℝ}
    (hq_m : ∀ n g s, StronglyMeasurable[ℱ n] (fun ω ↦ q n ω g s))
    (hq_bdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q n ω g s| ≤ C) {lamPlus lamMinus : ℕ → Ω → ℝ → ℝ}
    (hp_m : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ lamPlus n ω (linearScore pop D v)))
    (hm_m : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ lamMinus n ω (linearScore pop D v)))
    (hp_fac : ∀ n, ∀ᵐ ω ∂P, 0 ≤ 1 + lamPlus n ω (linearScore pop D v) *
      (ipwObsAt pop D v (audited n ω) (q n ω) (pi n ω) (rec n ω) - linearScore pop D v))
    (hm_fac : ∀ n, ∀ᵐ ω ∂P, 0 ≤ 1 - lamMinus n ω (linearScore pop D v) *
      (ipwObsAt pop D v (audited n ω) (q n ω) (pi n ω) (rec n ω) - linearScore pop D v))
    {α : ℝ} (hα : 0 < α) :
    P.real {ω | ∃ t : ℕ, linearScore pop D v ∉
      linearConfSet (fun n ω ↦ ipwObsAt pop D v (audited n ω) (q n ω) (pi n ω) (rec n ω))
        lamPlus lamMinus α t ω} ≤ α := by
  let Z := fun n ω ↦ ipwObsAt pop D v (audited n ω) (q n ω) (pi n ω) (rec n ω)
  obtain ⟨hEp, hEm⟩ := linearConfSet_isEProcesses hAudit D v hq_m hq_bdd hp_m hm_m hp_fac hm_fac
  have heq : {ω | ∃ t : ℕ, linearScore pop D v ∉ linearConfSet Z lamPlus lamMinus α t ω} =
      {ω | ∃ t : ℕ, ∃ s ≤ t, ¬ (linearPlusEProcess Z lamPlus (linearScore pop D v) s ω < 2 / α ∧
        linearMinusEProcess Z lamMinus (linearScore pop D v) s ω < 2 / α)} := by
    ext ω; simp [mem_linearConfSet_iff]
  exact heq ▸ two_eProcess_miscoverage_le hEp hEm hα

/-- **Theorem `thm:linear-cs` (`sections/auditing_linear.tex`)**: for every labeling `v : I → L`
and `0 < α`, `1 - α ≤ P.real {ω | ∀ t, θ⋆ ∈ I_t(ω)}`. -/
theorem linearConfSet_coverage [IsProbabilityMeasure P]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
    {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (D : L → L → ℝ)
    (v : I → L) {q : ℕ → Ω → G → L → ℝ}
    (hq_m : ∀ n g s, StronglyMeasurable[ℱ n] (fun ω ↦ q n ω g s))
    (hq_bdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q n ω g s| ≤ C) {lamPlus lamMinus : ℕ → Ω → ℝ → ℝ}
    (hp_m : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ lamPlus n ω (linearScore pop D v)))
    (hm_m : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ lamMinus n ω (linearScore pop D v)))
    (hp_fac : ∀ n, ∀ᵐ ω ∂P, 0 ≤ 1 + lamPlus n ω (linearScore pop D v) *
      (ipwObsAt pop D v (audited n ω) (q n ω) (pi n ω) (rec n ω) - linearScore pop D v))
    (hm_fac : ∀ n, ∀ᵐ ω ∂P, 0 ≤ 1 - lamMinus n ω (linearScore pop D v) *
      (ipwObsAt pop D v (audited n ω) (q n ω) (pi n ω) (rec n ω) - linearScore pop D v))
    {α : ℝ} (hα : 0 < α) :
    1 - α ≤ P.real {ω | ∀ t : ℕ, linearScore pop D v ∈
      linearConfSet (fun n ω ↦ ipwObsAt pop D v (audited n ω) (q n ω) (pi n ω) (rec n ω))
        lamPlus lamMinus α t ω} := by
  obtain ⟨hEp, hEm⟩ := linearConfSet_isEProcesses hAudit D v hq_m hq_bdd hp_m hm_m hp_fac hm_fac
  simpa only [mem_linearConfSet_iff] using two_eProcess_coverage hEp hEm hα

end StochasticLinearCS

/-- **`IsConfidenceSequence` bridge for `thm:linear-cs`**: for any parameter family `v : Θ → I → L`
with adaptive audit laws `P : Θ → Measure Ω` (`q` bounded under each `P θ`, predictable stakes
keeping factors nonnegative), the pulled-back linear confidence sets form an `IsConfidenceSequence`
at level `α`. -/
theorem isConfidenceSequence_linearConfSet {I L G Ω Θ : Type*} [Fintype I] [Fintype L] [Fintype G]
    [DecidableEq I] [DecidableEq G] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {Pθ : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (Pθ θ)] (pop : LabeledPopulation I L G)
    (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I) (pi : ℕ → Ω → G → ℝ)
    (hAudit : ∀ θ, IsAdaptiveAudit ℱ (Pθ θ) pop audited rec pi) (D : L → L → ℝ)
    (v : Θ → I → L) {q : ℕ → Ω → G → L → ℝ}
    (hq_m : ∀ n g s, StronglyMeasurable[ℱ n] (fun ω ↦ q n ω g s))
    (hq_bdd : ∀ θ n, ∃ C : ℝ, ∀ᵐ ω ∂(Pθ θ), ∀ g s, |q n ω g s| ≤ C)
    (lamPlus lamMinus : ℕ → Ω → ℝ → ℝ)
    (hp_m : ∀ θ n, StronglyMeasurable[ℱ n] (fun ω ↦ lamPlus n ω (linearScore pop D (v θ))))
    (hm_m : ∀ θ n, StronglyMeasurable[ℱ n] (fun ω ↦ lamMinus n ω (linearScore pop D (v θ))))
    (hp_fac : ∀ θ n, ∀ᵐ ω ∂(Pθ θ), 0 ≤ 1 + lamPlus n ω (linearScore pop D (v θ)) *
      (ipwObsAt pop D (v θ) (audited n ω) (q n ω) (pi n ω) (rec n ω) -
        linearScore pop D (v θ)))
    (hm_fac : ∀ θ n, ∀ᵐ ω ∂(Pθ θ), 0 ≤ 1 - lamMinus n ω (linearScore pop D (v θ)) *
      (ipwObsAt pop D (v θ) (audited n ω) (q n ω) (pi n ω) (rec n ω) -
        linearScore pop D (v θ)))
    {α : ℝ} (hα : 0 < α) :
    IsConfidenceSequence ℱ Pθ
      (fun t ω ↦ {θ : Θ | linearScore pop D (v θ) ∈ linearConfSet
        (fun n ω ↦ ipwObsAt pop D (v θ) (audited n ω) (q n ω) (pi n ω) (rec n ω))
        lamPlus lamMinus α t ω}) α := by
  let Z : Θ → ℕ → Ω → ℝ :=
    fun θ n ω ↦ ipwObsAt pop D (v θ) (audited n ω) (q n ω) (pi n ω) (rec n ω)
  let E₁ : Θ → ℕ → Ω → ℝ := fun θ ↦ linearPlusEProcess (Z θ) lamPlus (linearScore pop D (v θ))
  let E₂ : Θ → ℕ → Ω → ℝ := fun θ ↦ linearMinusEProcess (Z θ) lamMinus (linearScore pop D (v θ))
  have hE : ∀ θ, IsEProcess (E₁ θ) ℱ (Pθ θ) ∧ IsEProcess (E₂ θ) ℱ (Pθ θ) := fun θ ↦
    linearConfSet_isEProcesses (hAudit θ) D (v θ) hq_m (hq_bdd θ) (hp_m θ) (hm_m θ)
      (hp_fac θ) (hm_fac θ)
  have hcs := isConfidenceSequence_two_sided_eProcess hα (fun θ ↦ (hE θ).1) (fun θ ↦ (hE θ).2)
  have hset : (fun t ω ↦ {θ : Θ | linearScore pop D (v θ) ∈
        linearConfSet (Z θ) lamPlus lamMinus α t ω}) =
      fun t ω ↦ runningIntersection (eProcessConfidenceSeq E₁ (α / 2)) t ω ∩
        runningIntersection (eProcessConfidenceSeq E₂ (α / 2)) t ω := by
    ext t ω θ
    simp only [Set.mem_ofPred_eq, mem_linearConfSet_iff, mem_inter_iff, mem_runningIntersection_iff,
      mem_eProcessConfidenceSeq_iff, one_div_div]
    exact ⟨fun h ↦ ⟨fun s hs ↦ (h s hs).1, fun s hs ↦ (h s hs).2⟩,
      fun ⟨h1, h2⟩ s hs ↦ ⟨h1 s hs, h2 s hs⟩⟩
  exact hset ▸ hcs

end LinearEProcesses

/-! ### Experimental plug-in stakes and optimal stake selection (`eq:stakes`) -/

section ExperimentalStakes

section StakeDefs

variable {Ω : Type*}

/-- Running empirical mean `\hat{θ}^Z_i` of past IPW observations (`app:linear-proofs`):
`\hat{θ}^Z_0 = \hat{θ}_0` and `\hat{θ}^Z_i = i⁻¹ ∑_{j < i} Z_j` for `i ≥ 1` (0-indexed `Z`). -/
noncomputable def runningMeanZ (Z : ℕ → Ω → ℝ) (th0 : Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  match i with
  | 0 => th0 ω
  | k + 1 => (∑ j ∈ Finset.range (k + 1), Z j ω) / ((k + 1 : ℕ) : ℝ)

lemma runningMeanZ_def (Z : ℕ → Ω → ℝ) (th0 : Ω → ℝ) (i : ℕ) (ω : Ω) :
    runningMeanZ Z th0 i ω = match i with
      | 0 => th0 ω
      | k + 1 => (∑ j ∈ Finset.range (k + 1), Z j ω) / ((k + 1 : ℕ) : ℝ) := by rfl

@[simp]
lemma runningMeanZ_zero (Z : ℕ → Ω → ℝ) (th0 : Ω → ℝ) (ω : Ω) :
    runningMeanZ Z th0 0 ω = th0 ω := by rw [runningMeanZ_def]

@[simp]
lemma runningMeanZ_succ (Z : ℕ → Ω → ℝ) (th0 : Ω → ℝ) (k : ℕ) (ω : Ω) :
    runningMeanZ Z th0 (k + 1) ω =
      (∑ j ∈ Finset.range (k + 1), Z j ω) / ((k + 1 : ℕ) : ℝ) := by rw [runningMeanZ_def]

/-- Running empirical variance estimate `\hat{v}_t` with `1/4` baseline (`app:linear-proofs`,
at 0-indexed step `n` corresponding to `t = n + 1`):
`\hat{v}_{n+1} = (n + 1)⁻¹ (1/4 + ∑_{i < n} (Z_i - \hat{θ}^Z_i)²)`. -/
noncomputable def runningVarZ (Z : ℕ → Ω → ℝ) (th0 : Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ((1 / 4 : ℝ) + ∑ i ∈ Finset.range n, (Z i ω - runningMeanZ Z th0 i ω) ^ 2) / ((n + 1 : ℕ) : ℝ)

lemma runningVarZ_def (Z : ℕ → Ω → ℝ) (th0 : Ω → ℝ) (n : ℕ) (ω : Ω) :
    runningVarZ Z th0 n ω =
      ((1 / 4 : ℝ) + ∑ i ∈ Finset.range n, (Z i ω - runningMeanZ Z th0 i ω) ^ 2) /
        ((n + 1 : ℕ) : ℝ) := by rfl

@[simp]
lemma runningVarZ_zero (Z : ℕ → Ω → ℝ) (th0 : Ω → ℝ) (ω : Ω) :
    runningVarZ Z th0 0 ω = 1 / 4 := by simp [runningVarZ_def]

lemma runningVarZ_ge (Z : ℕ → Ω → ℝ) (th0 : Ω → ℝ) (n : ℕ) (ω : Ω) :
    (1 / (4 * ((n + 1 : ℕ) : ℝ))) ≤ runningVarZ Z th0 n ω := by
  rw [runningVarZ_def]
  have hsum := Finset.sum_nonneg (s := Finset.range n)
    fun i _ ↦ sq_nonneg (Z i ω - runningMeanZ Z th0 i ω)
  have hden : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  calc (1 / (4 * ((n + 1 : ℕ) : ℝ))) = (1 / 4 : ℝ) / ((n + 1 : ℕ) : ℝ) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hden.le

lemma runningVarZ_pos (Z : ℕ → Ω → ℝ) (th0 : Ω → ℝ) (n : ℕ) (ω : Ω) : 0 < runningVarZ Z th0 n ω :=
  lt_of_lt_of_le (one_div_pos.mpr (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.succ_pos n))))
    (runningVarZ_ge Z th0 n ω)

/-- Plug-in fixed-horizon betting stake `λ_t = √(2 log(2/α) / (n⋆ \hat{v}_t))` (`eq:stakes`). -/
noncomputable def horizonStake (α nStar : ℝ) (Z : ℕ → Ω → ℝ) (th0 : Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (2 * Real.log (2 / α) / (nStar * runningVarZ Z th0 n ω))

lemma horizonStake_def (α nStar : ℝ) (Z : ℕ → Ω → ℝ) (th0 : Ω → ℝ) (n : ℕ) (ω : Ω) :
    horizonStake α nStar Z th0 n ω =
      Real.sqrt (2 * Real.log (2 / α) / (nStar * runningVarZ Z th0 n ω)) := by rfl

lemma horizonStake_nonneg (α nStar : ℝ) (Z : ℕ → Ω → ℝ) (th0 : Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ horizonStake α nStar Z th0 n ω := Real.sqrt_nonneg _

/-- Upper-tail capped betting stake `λ^+_t(m) = min(λ_t, 0.9 / (m - \underline{Z}_t))`, with the
cap dropped when `m ≤ \underline{Z}_t` (`eq:stakes`). -/
noncomputable def cappedPlusStake (lam l : Ω → ℝ) (m : ℝ) (ω : Ω) : ℝ :=
  if l ω < m then min (lam ω) ((9 / 10 : ℝ) / (m - l ω)) else lam ω

lemma cappedPlusStake_apply (lam l : Ω → ℝ) (m : ℝ) (ω : Ω) :
    cappedPlusStake lam l m ω =
      if l ω < m then min (lam ω) ((9 / 10 : ℝ) / (m - l ω)) else lam ω := by rfl

/-- Lower-tail capped betting stake `λ^-_t(m) = min(λ_t, 0.9 / (\overline{Z}_t - m))`, with the
cap dropped when `\overline{Z}_t ≤ m` (`eq:stakes`). -/
noncomputable def cappedMinusStake (lam u : Ω → ℝ) (m : ℝ) (ω : Ω) : ℝ :=
  if m < u ω then min (lam ω) ((9 / 10 : ℝ) / (u ω - m)) else lam ω

lemma cappedMinusStake_apply (lam u : Ω → ℝ) (m : ℝ) (ω : Ω) :
    cappedMinusStake lam u m ω =
      if m < u ω then min (lam ω) ((9 / 10 : ℝ) / (u ω - m)) else lam ω := by rfl

lemma cappedPlusStake_nonneg {lam l : Ω → ℝ} {m : ℝ} {ω : Ω} (hlam : 0 ≤ lam ω) :
    0 ≤ cappedPlusStake lam l m ω := by
  rw [cappedPlusStake_apply]; split_ifs with h
  · exact le_min hlam (div_nonneg (by norm_num) (sub_pos.mpr h).le)
  · exact hlam

lemma cappedMinusStake_nonneg {lam u : Ω → ℝ} {m : ℝ} {ω : Ω} (hlam : 0 ≤ lam ω) :
    0 ≤ cappedMinusStake lam u m ω := by
  rw [cappedMinusStake_apply]; split_ifs with h
  · exact le_min hlam (div_nonneg (by norm_num) (sub_pos.mpr h).le)
  · exact hlam

lemma cappedPlusStake_le_cap {lam l : Ω → ℝ} {m : ℝ} {ω : Ω} (h : l ω < m) :
    cappedPlusStake lam l m ω ≤ (9 / 10 : ℝ) / (m - l ω) := by
  simp only [cappedPlusStake_apply, h, ↓reduceIte]; exact min_le_right _ _

lemma cappedMinusStake_le_cap {lam u : Ω → ℝ} {m : ℝ} {ω : Ω} (h : m < u ω) :
    cappedMinusStake lam u m ω ≤ (9 / 10 : ℝ) / (u ω - m) := by
  simp only [cappedMinusStake_apply, h, ↓reduceIte]; exact min_le_right _ _

theorem one_add_cappedPlusStake_mul_sub_ge {lam l : Ω → ℝ} {m z : ℝ} {ω : Ω}
    (hlam : 0 ≤ lam ω) (hlz : l ω ≤ z) : (1 / 10 : ℝ) ≤ 1 + cappedPlusStake lam l m ω * (z - m) :=
  one_add_mul_sub_ge_one_tenth (cappedPlusStake_nonneg hlam) hlz cappedPlusStake_le_cap

theorem one_sub_cappedMinusStake_mul_sub_ge {lam u : Ω → ℝ} {m z : ℝ} {ω : Ω}
    (hlam : 0 ≤ lam ω) (hzu : z ≤ u ω) : (1 / 10 : ℝ) ≤ 1 - cappedMinusStake lam u m ω * (z - m) :=
  one_sub_mul_sub_ge_one_tenth (cappedMinusStake_nonneg hlam) hzu cappedMinusStake_le_cap

end StakeDefs

section StakeMeasurability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}

private lemma stronglyMeasurable_ite_here {m : MeasurableSpace Ω} {p : Ω → Prop}
    [DecidablePred p] (hp : MeasurableSet[m] {ω | p ω}) {f g : Ω → ℝ}
    (hf : StronglyMeasurable[m] f) (hg : StronglyMeasurable[m] g) :
    StronglyMeasurable[m] (fun ω ↦ if p ω then f ω else g ω) := by
  have heq : (fun ω ↦ if p ω then f ω else g ω) =
      fun ω ↦ {ω | p ω}.indicator f ω + {ω | p ω}ᶜ.indicator g ω := by
    ext ω; by_cases h : p ω <;> simp [h]
  exact heq ▸ (hf.indicator hp).fun_add (hg.indicator hp.compl)

/-- Predictability of `runningMeanZ`: for all `i ≤ n`, `\hat{θ}^Z_i` is `ℱ n`-measurable. -/
theorem stronglyMeasurable_runningMeanZ_le {Z : ℕ → Ω → ℝ} {th0 : Ω → ℝ}
    (hth0 : StronglyMeasurable[ℱ 0] th0) (hZ : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Z j))
    {i n : ℕ} (hin : i ≤ n) : StronglyMeasurable[ℱ n] (runningMeanZ Z th0 i) := by
  cases i with
  | zero =>
    have heq : runningMeanZ Z th0 0 = th0 := funext fun ω ↦ runningMeanZ_zero Z th0 ω
    exact heq ▸ hth0.mono (ℱ.mono (Nat.zero_le n))
  | succ k =>
    have heq : runningMeanZ Z th0 (k + 1) =
        fun ω ↦ (∑ j ∈ Finset.range (k + 1), Z j ω) / ((k + 1 : ℕ) : ℝ) :=
      funext fun ω ↦ runningMeanZ_succ Z th0 k ω
    rw [heq]
    exact (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      (hZ j).mono (ℱ.mono ((Finset.mem_range.mp hj).trans_le hin))).div stronglyMeasurable_const

/-- Predictability of `runningVarZ`: `\hat{v}_{n+1}` is `ℱ n`-strongly measurable. -/
theorem stronglyMeasurable_runningVarZ {Z : ℕ → Ω → ℝ} {th0 : Ω → ℝ}
    (hth0 : StronglyMeasurable[ℱ 0] th0) (hZ : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Z j))
    (n : ℕ) : StronglyMeasurable[ℱ n] (runningVarZ Z th0 n) := by
  have heq : runningVarZ Z th0 n =
      fun ω ↦ ((1 / 4 : ℝ) + ∑ i ∈ Finset.range n, (Z i ω - runningMeanZ Z th0 i ω) ^ 2) /
        ((n + 1 : ℕ) : ℝ) := funext fun ω ↦ runningVarZ_def Z th0 n ω
  have hsum : StronglyMeasurable[ℱ n] fun ω ↦
      ∑ i ∈ Finset.range n, (Z i ω - runningMeanZ Z th0 i ω) ^ 2 := by
    refine Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ ?_
    have hin : i + 1 ≤ n := Finset.mem_range.mp hi
    exact (((hZ i).mono (ℱ.mono hin)).fun_sub
      (stronglyMeasurable_runningMeanZ_le hth0 hZ (Nat.le_of_succ_le hin))).fun_pow 2
  exact heq ▸ (stronglyMeasurable_const.fun_add hsum).div stronglyMeasurable_const

/-- Predictability of `horizonStake`: `λ_{n+1}` is `ℱ n`-strongly measurable. -/
theorem stronglyMeasurable_horizonStake (α nStar : ℝ) {Z : ℕ → Ω → ℝ} {th0 : Ω → ℝ}
    (hth0 : StronglyMeasurable[ℱ 0] th0) (hZ : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Z j))
    (n : ℕ) : StronglyMeasurable[ℱ n] (horizonStake α nStar Z th0 n) := by
  have heq : horizonStake α nStar Z th0 n =
      fun ω ↦ Real.sqrt (2 * Real.log (2 / α) / (nStar * runningVarZ Z th0 n ω)) :=
    funext fun ω ↦ horizonStake_def α nStar Z th0 n ω
  exact heq ▸ Real.continuous_sqrt.comp_stronglyMeasurable (stronglyMeasurable_const.div
    (stronglyMeasurable_const.fun_mul (stronglyMeasurable_runningVarZ hth0 hZ n)))

private lemma stronglyMeasurable_capped_aux {n : ℕ} {lam d : Ω → ℝ} {p : Ω → Prop}
    [DecidablePred p] (hp : MeasurableSet[ℱ n] {ω | p ω})
    (hlam : StronglyMeasurable[ℱ n] lam) (hd : StronglyMeasurable[ℱ n] d) :
    StronglyMeasurable[ℱ n]
      (fun ω ↦ if p ω then min (lam ω) ((9 / 10 : ℝ) / d ω) else lam ω) :=
  stronglyMeasurable_ite_here hp
    (@StronglyMeasurable.inf _ _ _ _ (ℱ n) _ _ _ hlam (stronglyMeasurable_const.div hd)) hlam

/-- Predictability of `cappedPlusStake`: `λ^+_t(m)` is `ℱ_{t-1}`-strongly measurable. -/
theorem stronglyMeasurable_cappedPlusStake {n : ℕ} {lam l : Ω → ℝ} {m : ℝ}
    (hlam : StronglyMeasurable[ℱ n] lam) (hl : StronglyMeasurable[ℱ n] l) :
    StronglyMeasurable[ℱ n] (cappedPlusStake lam l m) :=
  (funext fun ω ↦ cappedPlusStake_apply lam l m ω) ▸ stronglyMeasurable_capped_aux
    (@measurableSet_lt _ _ _ _ _ (ℱ n) _ _ _ _ _ hl.measurable (@measurable_const ℝ Ω _ (ℱ n) m))
    hlam (stronglyMeasurable_const.fun_sub hl)

/-- Predictability of `cappedMinusStake`: `λ^-_t(m)` is `ℱ_{t-1}`-strongly measurable. -/
theorem stronglyMeasurable_cappedMinusStake {n : ℕ} {lam u : Ω → ℝ} {m : ℝ}
    (hlam : StronglyMeasurable[ℱ n] lam) (hu : StronglyMeasurable[ℱ n] u) :
    StronglyMeasurable[ℱ n] (cappedMinusStake lam u m) :=
  (funext fun ω ↦ cappedMinusStake_apply lam u m ω) ▸ stronglyMeasurable_capped_aux
    (@measurableSet_lt _ _ _ _ _ (ℱ n) _ _ _ _ _ (@measurable_const ℝ Ω _ (ℱ n) m) hu.measurable)
    hlam (hu.fun_sub stronglyMeasurable_const)

end StakeMeasurability

section OptimalStakeLemma

/-- **Optimal stake lower bound (`app:linear-proofs`)**: for `0 < α ≤ 2`, `0 < n`, `0 < v`, and
`0 < lam`, the margin threshold `log(2/α) / (n λ) + λ v / 2` is bounded below by
`√(2 v log(2/α) / n)`. -/
theorem optimal_stake_bound {α n v lam : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hn : 0 < n) (hv : 0 < v) (hlam : 0 < lam) :
    Real.sqrt (2 * v * Real.log (2 / α) / n) ≤ Real.log (2 / α) / (n * lam) + lam * v / 2 := by
  have hlog : 0 ≤ Real.log (2 / α) := Real.log_nonneg ((one_le_div hα0).mpr hα2)
  have hprod : 2 * v * Real.log (2 / α) / n =
      4 * ((Real.log (2 / α) / (n * lam)) * (lam * v / 2)) := by
    field_simp [hn.ne', hlam.ne']; ring
  rw [hprod, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  have ha : 0 ≤ Real.log (2 / α) / (n * lam) := div_nonneg hlog (mul_pos hn hlam).le
  have hb : 0 ≤ lam * v / 2 := div_nonneg (mul_pos hlam hv).le (by norm_num)
  nlinarith [sq_nonneg (Real.sqrt (Real.log (2 / α) / (n * lam)) - Real.sqrt (lam * v / 2)),
    Real.mul_self_sqrt ha, Real.mul_self_sqrt hb, Real.sqrt_mul ha (lam * v / 2)]

/-- **Optimal stake attainment (`app:linear-proofs`)**: for `0 < α < 2`, `0 < n`, and `0 < v`,
the stake `λ = √(2 log(2/α) / (n v))` attains equality `log(2/α) / (n λ) + λ v / 2 =
√(2 v log(2/α) / n)`. -/
theorem optimal_stake_eq {α n v : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hn : 0 < n) (hv : 0 < v) :
    let lam := Real.sqrt (2 * Real.log (2 / α) / (n * v))
    Real.log (2 / α) / (n * lam) + lam * v / 2 = Real.sqrt (2 * v * Real.log (2 / α) / n) := by
  intro lam
  have hlog : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα0).mpr hα2)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hlog) (mul_pos hn hv))
  have hlam_sq : lam ^ 2 = 2 * Real.log (2 / α) / (n * v) :=
    Real.sq_sqrt (div_pos (mul_pos two_pos hlog) (mul_pos hn hv)).le
  have hlhs_nn : 0 ≤ Real.log (2 / α) / (n * lam) + lam * v / 2 := by positivity
  rw [← Real.sqrt_sq hlhs_nn, eq_comm]; congr 1
  calc 2 * v * Real.log (2 / α) / n
      = (lam * v) ^ 2 := by rw [mul_pow, hlam_sq]; field_simp [hn.ne', hv.ne']
    _ = (Real.log (2 / α) / (n * lam) + lam * v / 2) ^ 2 := by
        have hrel : Real.log (2 / α) / (n * lam) = lam * v / 2 := by
          rw [div_eq_div_iff (mul_pos hn hlam_pos).ne' (by norm_num : (2 : ℝ) ≠ 0)]
          calc Real.log (2 / α) * 2
              = n * v * (2 * Real.log (2 / α) / (n * v)) := by field_simp [hn.ne', hv.ne']
            _ = n * v * lam ^ 2 := by rw [← hlam_sq]
            _ = lam * v * (n * lam) := by ring
        rw [hrel]; ring

end OptimalStakeLemma

end ExperimentalStakes

/-! ### Grid monotonicity and finite-grid interval coverage (`app:linear-proofs`) -/

section GridMonotonicity

theorem linearPlusFactor_antitoneOn {lam z : ℝ} (hlam : 0 ≤ lam) (s : Set ℝ) :
    AntitoneOn (fun m ↦ 1 + lam * (z - m)) s := fun _ _ _ _ hm ↦ by nlinarith

theorem linearMinusFactor_monotoneOn {lam z : ℝ} (hlam : 0 ≤ lam) (s : Set ℝ) :
    MonotoneOn (fun m ↦ 1 - lam * (z - m)) s := fun _ _ _ _ hm ↦ by nlinarith

private lemma prod_range_le_prod_range {t : ℕ} {f g : ℕ → ℝ}
    (hf : ∀ i < t, 0 ≤ f i) (hfg : ∀ i < t, f i ≤ g i) :
    ∏ i ∈ Finset.range t, f i ≤ ∏ i ∈ Finset.range t, g i := by
  induction t with
  | zero => simp
  | succ k ih =>
    have hf' : ∀ i < k, 0 ≤ f i := fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)
    have h2 : 0 ≤ ∏ i ∈ Finset.range k, g i := Finset.prod_nonneg fun i hi ↦
      (hf' i (Finset.mem_range.mp hi)).trans (hfg i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    simp only [Finset.prod_range_succ]
    exact mul_le_mul (ih hf' fun i hi ↦ hfg i (Nat.lt_succ_of_lt hi))
      (hfg k (Nat.lt_succ_self k)) (hf k (Nat.lt_succ_self k)) h2

/-- With `m`-independent stakes `lamPlus`, `E^+_t(m)` is antitone in `m` whenever the factors at
`mHi` remain nonnegative (`app:linear-proofs`). -/
theorem linearPlusEProcess_le_of_le {Ω : Type*} (Z : ℕ → Ω → ℝ) (lamPlus : ℕ → Ω → ℝ)
    {m mHi : ℝ} (hm : m ≤ mHi) {t : ℕ} {ω : Ω} (hlam : ∀ i < t, 0 ≤ lamPlus i ω)
    (hfac : ∀ i < t, 0 ≤ 1 + lamPlus i ω * (Z i ω - mHi)) :
    linearPlusEProcess Z (fun i ω _ ↦ lamPlus i ω) mHi t ω ≤
      linearPlusEProcess Z (fun i ω _ ↦ lamPlus i ω) m t ω := by
  simp only [linearPlusEProcess_eq_prod]
  exact prod_range_le_prod_range hfac fun i hi ↦ by nlinarith [hlam i hi]

/-- With `m`-independent stakes `lamMinus`, `E^-_t(m)` is monotone in `m` whenever the factors at
`mLo` remain nonnegative (`app:linear-proofs`). -/
theorem linearMinusEProcess_le_of_le {Ω : Type*} (Z : ℕ → Ω → ℝ) (lamMinus : ℕ → Ω → ℝ)
    {mLo m : ℝ} (hm : mLo ≤ m) {t : ℕ} {ω : Ω} (hlam : ∀ i < t, 0 ≤ lamMinus i ω)
    (hfac : ∀ i < t, 0 ≤ 1 - lamMinus i ω * (Z i ω - mLo)) :
    linearMinusEProcess Z (fun i ω _ ↦ lamMinus i ω) mLo t ω ≤
      linearMinusEProcess Z (fun i ω _ ↦ lamMinus i ω) m t ω := by
  simp only [linearMinusEProcess_eq_prod]
  exact prod_range_le_prod_range hfac fun i hi ↦ by nlinarith [hlam i hi]

/-- Grid-cell survival (`app:linear-proofs`): on `[mLo, mHi]`, if `m ∈ [mLo, mHi]` is in `I_t`
under constant cell stakes `(lamPlus, lamMinus)` safe at `(mHi, mLo)`, then `mHi` survives `E^+`
and `mLo` survives `E^-` through time `t`. -/
theorem gridIntervalSurvives_of_mem {Ω : Type*} {Z : ℕ → Ω → ℝ}
    {lamPlus lamMinus : ℕ → Ω → ℝ} {mLo m mHi α : ℝ} {t : ℕ} {ω : Ω}
    (hm : m ∈ Set.Icc mLo mHi)
    (hp_nn : ∀ i < t, 0 ≤ lamPlus i ω) (hp_fac : ∀ i < t, 0 ≤ 1 + lamPlus i ω * (Z i ω - mHi))
    (hm_nn : ∀ i < t, 0 ≤ lamMinus i ω) (hm_fac : ∀ i < t, 0 ≤ 1 - lamMinus i ω * (Z i ω - mLo))
    (hmem : m ∈ linearConfSet Z (fun i ω _ ↦ lamPlus i ω) (fun i ω _ ↦ lamMinus i ω) α t ω) :
    ∀ s ≤ t, linearPlusEProcess Z (fun i ω _ ↦ lamPlus i ω) mHi s ω < 2 / α ∧
        linearMinusEProcess Z (fun i ω _ ↦ lamMinus i ω) mLo s ω < 2 / α := by
  intro s hs
  have h1 := linearPlusEProcess_le_of_le Z lamPlus hm.2 (t := s) (ω := ω)
    (fun i hi ↦ hp_nn i (hi.trans_le hs)) (fun i hi ↦ hp_fac i (hi.trans_le hs))
  have h2 := linearMinusEProcess_le_of_le Z lamMinus hm.1 (t := s) (ω := ω)
    (fun i hi ↦ hm_nn i (hi.trans_le hs)) (fun i hi ↦ hm_fac i (hi.trans_le hs))
  exact ⟨h1.trans_lt (hmem s hs).1, h2.trans_lt (hmem s hs).2⟩

/-- Uniform grid point `m_j = j / M` on `[0, 1]` (`M = 2000` in experiments). -/
noncomputable def gridPoint (M j : ℕ) : ℝ := (j : ℝ) / (M : ℝ)

lemma gridPoint_def (M j : ℕ) : gridPoint M j = (j : ℝ) / (M : ℝ) := by rfl

lemma exists_gridPoint_Icc_of_mem_Icc {M : ℕ} (hM : 0 < M) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : ∃ j < M, θ ∈ Set.Icc (gridPoint M j) (gridPoint M (j + 1)) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt
  · refine ⟨M - 1, Nat.sub_lt hM zero_lt_one, ?_, ?_⟩
    · rw [gridPoint_def]; exact div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le M 1) hM_pos.le
    · rw [gridPoint_def, show M - 1 + 1 = M by omega, div_self hM_pos.ne']
  · let j : ℕ := Nat.floor (θ * M)
    have hj_lt : j < M := Nat.floor_lt (mul_nonneg hθ.1 hM_pos.le) |>.mpr
      (by simpa only [one_mul] using mul_lt_mul_of_pos_right hlt hM_pos)
    refine ⟨j, hj_lt, ?_, ?_⟩
    · rw [gridPoint_def, div_le_iff₀ hM_pos]; exact Nat.floor_le (mul_nonneg hθ.1 hM_pos.le)
    · rw [gridPoint_def, le_div_iff₀ hM_pos, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one (θ * M)).le

/-- Grid-evaluated linear confidence set (`app:linear-proofs`): union of all grid intervals
`[j/M, (j+1)/M]` (`j < M`) whose right endpoint survives `E^+` and left endpoint survives `E^-`.
-/
noncomputable def gridConfSet {Ω : Type*} (M : ℕ) (Z : ℕ → Ω → ℝ)
    (lamPlus lamMinus : ℕ → ℕ → Ω → ℝ) (α : ℝ) (t : ℕ) (ω : Ω) : Set ℝ :=
  ⋃ j ∈ Finset.range M,
    if ∀ s ≤ t, linearPlusEProcess Z (fun i ω _ ↦ lamPlus j i ω) (gridPoint M (j + 1)) s ω <
          2 / α ∧
        linearMinusEProcess Z (fun i ω _ ↦ lamMinus j i ω) (gridPoint M j) s ω < 2 / α
    then Set.Icc (gridPoint M j) (gridPoint M (j + 1)) else ∅

lemma gridConfSet_def {Ω : Type*} (M : ℕ) (Z : ℕ → Ω → ℝ)
    (lamPlus lamMinus : ℕ → ℕ → Ω → ℝ) (α : ℝ) (t : ℕ) (ω : Ω) :
    gridConfSet M Z lamPlus lamMinus α t ω = ⋃ j ∈ Finset.range M,
      if ∀ s ≤ t, linearPlusEProcess Z (fun i ω _ ↦ lamPlus j i ω)
          (gridPoint M (j + 1)) s ω < 2 / α ∧
          linearMinusEProcess Z (fun i ω _ ↦ lamMinus j i ω) (gridPoint M j) s ω < 2 / α
      then Set.Icc (gridPoint M j) (gridPoint M (j + 1)) else ∅ := by rfl

@[simp]
lemma mem_gridConfSet_iff {Ω : Type*} {M : ℕ} {Z : ℕ → Ω → ℝ}
    {lamPlus lamMinus : ℕ → ℕ → Ω → ℝ} {α : ℝ} {t : ℕ} {ω : Ω} {m : ℝ} :
    m ∈ gridConfSet M Z lamPlus lamMinus α t ω ↔ ∃ j < M,
      (∀ s ≤ t, linearPlusEProcess Z (fun i ω _ ↦ lamPlus j i ω) (gridPoint M (j + 1)) s ω <
          2 / α ∧
        linearMinusEProcess Z (fun i ω _ ↦ lamMinus j i ω) (gridPoint M j) s ω < 2 / α) ∧
      m ∈ Set.Icc (gridPoint M j) (gridPoint M (j + 1)) := by
  simp only [gridConfSet_def, Set.mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨j, hjM, hm⟩; split_ifs at hm with hsurv
    · exact ⟨j, hjM, hsurv, hm⟩
    · simp at hm
  · rintro ⟨j, hjM, hsurv, hm⟩
    exact ⟨j, hjM, by rw [ite_eq_left_iff.mpr fun h ↦ (h hsurv).elim]; exact hm⟩

/-- **Exact grid coverage (`app:linear-proofs`)**: for `[0, 1]`-valued contributions `D`, using
endpoint-capped constant cell stakes on `[j/M, (j+1)/M]` (`M > 0`), `gridConfSet` covers
`θ⋆` uniformly over all `t` with probability at least `1 - α`. -/
theorem gridConfSet_coverage {I L G Ω : Type*} [Fintype I] [Fintype L] [Fintype G]
    [DecidableEq I] [DecidableEq G] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {pop : LabeledPopulation I L G}
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) {D : L → L → ℝ}
    (hD : ∀ r s, D r s ∈ Set.Icc (0 : ℝ) 1) (v : I → L) {q : ℕ → Ω → G → L → ℝ}
    (hq_m : ∀ n g s, StronglyMeasurable[ℱ n] (fun ω ↦ q n ω g s))
    (hq_bdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q n ω g s| ≤ C)
    {lam : ℕ → Ω → ℝ} (hlam_m : ∀ n, StronglyMeasurable[ℱ n] (lam n))
    (hlam_nn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ lam n ω) {M : ℕ} (hM : 0 < M) {α : ℝ} (hα : 0 < α) :
    let Z := fun n ω ↦ ipwObsAt pop D v (audited n ω) (q n ω) (pi n ω) (rec n ω)
    let l := fun n ω ↦ ipwLowerBound pop D v (audited n ω) (q n ω) (pi n ω)
    let u := fun n ω ↦ ipwUpperBound pop D v (audited n ω) (q n ω) (pi n ω)
    let lamPlus := fun j n ω ↦ cappedPlusStake (lam n) (l n) (gridPoint M (j + 1)) ω
    let lamMinus := fun j n ω ↦ cappedMinusStake (lam n) (u n) (gridPoint M j) ω
    1 - α ≤
      P.real {ω | ∀ t : ℕ, linearScore pop D v ∈ gridConfSet M Z lamPlus lamMinus α t ω} := by
  intro Z l u lamPlus lamMinus
  obtain ⟨j, hjM, hj_mem⟩ := exists_gridPoint_Icc_of_mem_Icc hM (linearScore_mem_Icc pop hD v)
  have hl_m (n : ℕ) := stronglyMeasurable_ipwLowerBound pop hAudit n D v (hq_m n)
  have hu_m (n : ℕ) := stronglyMeasurable_ipwUpperBound pop hAudit n D v (hq_m n)
  have hp_m (n : ℕ) : StronglyMeasurable[ℱ n] (lamPlus j n) :=
    stronglyMeasurable_cappedPlusStake (hlam_m n) (hl_m n)
  have hm_m (n : ℕ) : StronglyMeasurable[ℱ n] (lamMinus j n) :=
    stronglyMeasurable_cappedMinusStake (hlam_m n) (hu_m n)
  have hp_fac (n : ℕ) :
      ∀ᵐ ω ∂P, 0 ≤ 1 + lamPlus j n ω * (Z n ω - linearScore pop D v) := by
    filter_upwards [ae_ipwBounds_of_isAdaptiveAudit pop hAudit n D v (q n), hlam_nn n]
      with ω hbd hnn
    refine one_add_mul_sub_nonneg (cappedPlusStake_nonneg hnn) hbd.1 fun hlθ ↦ ?_
    exact (cappedPlusStake_le_cap (lam := lam n) (l := l n)
      (lt_of_lt_of_le hlθ hj_mem.2)).trans
      (div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr hlθ) (sub_le_sub_right hj_mem.2 _))
  have hm_fac (n : ℕ) :
      ∀ᵐ ω ∂P, 0 ≤ 1 - lamMinus j n ω * (Z n ω - linearScore pop D v) := by
    filter_upwards [ae_ipwBounds_of_isAdaptiveAudit pop hAudit n D v (q n), hlam_nn n]
      with ω hbd hnn
    refine one_sub_mul_sub_nonneg (cappedMinusStake_nonneg hnn) hbd.2 fun hθu ↦ ?_
    exact (cappedMinusStake_le_cap (lam := lam n) (u := u n)
      (lt_of_le_of_lt hj_mem.1 hθu)).trans
      (div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr hθu) (sub_le_sub_left hj_mem.1 _))
  have hcov := linearConfSet_coverage hAudit D v hq_m hq_bdd
    (lamPlus := fun n ω _ ↦ lamPlus j n ω) (lamMinus := fun n ω _ ↦ lamMinus j n ω)
    hp_m hm_m hp_fac hm_fac hα
  have hgood : ∀ᵐ ω ∂P, ∀ i : ℕ, (l i ω ≤ Z i ω ∧ Z i ω ≤ u i ω) ∧ 0 ≤ lam i ω := by
    rw [ae_all_iff]; intro i
    filter_upwards [ae_ipwBounds_of_isAdaptiveAudit pop hAudit i D v (q i), hlam_nn i]
      with ω h1 h2; exact ⟨h1, h2⟩
  let Gset := {ω | ∀ t : ℕ, linearScore pop D v ∈ linearConfSet Z
    (fun n ω _ ↦ lamPlus j n ω) (fun n ω _ ↦ lamMinus j n ω) α t ω}
  let Good := {ω | ∀ i : ℕ, (l i ω ≤ Z i ω ∧ Z i ω ≤ u i ω) ∧ 0 ≤ lam i ω}
  let Tset := {ω | ∀ t : ℕ, linearScore pop D v ∈ gridConfSet M Z lamPlus lamMinus α t ω}
  have hsub1 : Gset ⊆ (Gset ∩ Good) ∪ Goodᶜ := fun ω hω ↦ by
    by_cases hg : ω ∈ Good <;> [exact Or.inl ⟨hω, hg⟩; exact Or.inr hg]
  have hsub2 : Gset ∩ Good ⊆ Tset := by
    rintro ω ⟨hG, hg⟩ t; rw [mem_gridConfSet_iff]
    refine ⟨j, hjM, gridIntervalSurvives_of_mem hj_mem ?_ ?_ ?_ ?_ (hG t), hj_mem⟩
    · exact fun i _ ↦ cappedPlusStake_nonneg (hg i).2
    · intro i _
      have h1 := one_add_cappedPlusStake_mul_sub_ge (lam := lam i) (l := l i)
        (m := gridPoint M (j + 1)) (z := Z i ω) (hg i).2 (hg i).1.1
      dsimp only [lamPlus]; linarith
    · exact fun i _ ↦ cappedMinusStake_nonneg (hg i).2
    · intro i _
      have h2 := one_sub_cappedMinusStake_mul_sub_ge (lam := lam i) (u := u i)
        (m := gridPoint M j) (z := Z i ω) (hg i).2 (hg i).1.2
      dsimp only [lamMinus]; linarith
  have hnull : P.real Goodᶜ = 0 := by
    rw [measureReal_def]; dsimp only [Good]
    rw [Set.compl_ofPred, ae_iff.mp hgood, ENNReal.toReal_zero]
  linarith [(measureReal_mono hsub1 (measure_ne_top P _)).trans (measureReal_union_le _ _),
    measureReal_mono hsub2 (measure_ne_top P _)]

end GridMonotonicity

/-! ### Ratio score confidence sequences (`app:scores`) -/

section RatioConfidenceSequence

/-- Residual contribution matrix `U - ρ W` for a ratio score `⟨U, C⟩ / ⟨W, C⟩` (`app:scores`). -/
def ratioDiffMatrix {L : Type*} (U W : L → L → ℝ) (ρ : ℝ) (r s : L) : ℝ := U r s - ρ * W r s

lemma ratioDiffMatrix_apply {L : Type*} (U W : L → L → ℝ) (ρ : ℝ) (r s : L) :
    ratioDiffMatrix U W ρ r s = U r s - ρ * W r s := by rfl

/-- At the true ratio score `ρ⋆ = ⟨U, C⋆⟩ / ⟨W, C⋆⟩`, the linear score of `U - ρ⋆ W` is `0`. -/
theorem linearScore_ratioDiffMatrix_eq_zero {I L G : Type*} [Fintype I] [Fintype L] [Fintype G]
    [DecidableEq L] (pop : LabeledPopulation I L G) (U W : L → L → ℝ) (v : I → L)
    (hW : 0 < matrixInner W (fun r s ↦ (confusionMatrix pop v r s : ℝ))) :
    linearScore pop (ratioDiffMatrix U W
      (ratioScore U W (fun r s ↦ (confusionMatrix pop v r s : ℝ)))) v = 0 := by
  let C : L → L → ℝ := fun r s ↦ (confusionMatrix pop v r s : ℝ)
  let ρ := ratioScore U W C
  have hzero : matrixInner (fun r s ↦ U r s - ρ * W r s) C = 0 :=
    (ratioScore_eq_iff_linear_zero hW ρ).mp rfl
  rw [linearScore_eq_confusion_sum]
  have hsum : (∑ r : L, ∑ s : L, C r s * ratioDiffMatrix U W ρ r s) =
      matrixInner (fun r s ↦ U r s - ρ * W r s) C := by
    rw [matrixInner_def]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
      rw [ratioDiffMatrix_apply, mul_comm]
  rw [hsum, hzero, zero_div]

section RatioAudit

variable {I L G : Type*} [Fintype I] [Fintype L] [Fintype G] [DecidableEq I] [DecidableEq G]

/-- Prediction-corrected IPW observation for testing candidate ratio score `ρ` (`app:scores`). -/
noncomputable def ratioIpwObsAt (pop : LabeledPopulation I L G) (U W : L → L → ℝ) (ρ : ℝ)
    (v : I → L) (A : Finset I) (q : G → L → ℝ) (π : G → ℝ) (j : I) : ℝ :=
  ipwObsAt pop (ratioDiffMatrix U W ρ) v A q π j

lemma ratioIpwObsAt_def (pop : LabeledPopulation I L G) (U W : L → L → ℝ) (ρ : ℝ)
    (v : I → L) (A : Finset I) (q : G → L → ℝ) (π : G → ℝ) (j : I) :
    ratioIpwObsAt pop U W ρ v A q π j = ipwObsAt pop (ratioDiffMatrix U W ρ) v A q π j := by rfl

/-- **Ratio score conditional unbiasedness (`app:scores`)**: at the true ratio score
`ρ⋆ = ⟨U, C⋆⟩ / ⟨W, C⋆⟩`, `E[Z^ratio_t(ρ⋆) | ℱ_{t-1}] = 0` almost surely. -/
theorem ratioIpwObs_condExp_zero [DecidableEq L] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
    {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ)
    (U W : L → L → ℝ) (v : I → L)
    (hW : 0 < matrixInner W (fun r s ↦ (confusionMatrix pop v r s : ℝ)))
    {q : Ω → G → L → ℝ} (hq_m : ∀ g s, StronglyMeasurable[ℱ n] (fun ω ↦ q ω g s))
    (hq_bdd : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q ω g s| ≤ C) :
    let ρ := ratioScore U W (fun r s ↦ (confusionMatrix pop v r s : ℝ))
    P[(fun ω ↦ ratioIpwObsAt pop U W ρ v (audited n ω) (q ω) (pi n ω) (rec n ω)) | ℱ n] =ᵐ[P]
      0 := by
  intro ρ; simp_rw [ratioIpwObsAt_def]
  refine (ipwObs_condExp_eq hAudit n (ratioDiffMatrix U W ρ) v hq_m hq_bdd).trans ?_
  rw [linearScore_ratioDiffMatrix_eq_zero pop U W v hW]; exact Eventually.of_forall fun _ ↦ rfl

end RatioAudit

/-- Upper-tail ratio e-process `E^+_t(ρ) = ∏_{i < t} (1 + λ^+_i(ρ) Z_i(ρ))` (`app:scores`). -/
def ratioPlusEProcess {Ω : Type*} (Z : ℝ → ℕ → Ω → ℝ) (lamPlus : ℕ → Ω → ℝ → ℝ) (ρ : ℝ) :
    ℕ → Ω → ℝ := bettingWealthProcess (Z ρ) (fun n ω ↦ lamPlus n ω ρ) 0

lemma ratioPlusEProcess_def {Ω : Type*} (Z : ℝ → ℕ → Ω → ℝ) (lamPlus : ℕ → Ω → ℝ → ℝ) (ρ : ℝ) :
    ratioPlusEProcess Z lamPlus ρ = bettingWealthProcess (Z ρ) (fun n ω ↦ lamPlus n ω ρ) 0 := by rfl

@[simp]
lemma ratioPlusEProcess_zero {Ω : Type*} (Z : ℝ → ℕ → Ω → ℝ) (lamPlus : ℕ → Ω → ℝ → ℝ) (ρ : ℝ) :
    ratioPlusEProcess Z lamPlus ρ 0 = 1 :=
  bettingWealthProcess_zero (Z ρ) (fun n ω ↦ lamPlus n ω ρ) 0

@[simp]
lemma ratioPlusEProcess_succ {Ω : Type*} (Z : ℝ → ℕ → Ω → ℝ) (lamPlus : ℕ → Ω → ℝ → ℝ)
    (ρ : ℝ) (n : ℕ) (ω : Ω) :
    ratioPlusEProcess Z lamPlus ρ (n + 1) ω =
      ratioPlusEProcess Z lamPlus ρ n ω * (1 + lamPlus n ω ρ * Z ρ n ω) := by
  simp [ratioPlusEProcess_def]

/-- Lower-tail ratio e-process `E^-_t(ρ) = ∏_{i < t} (1 - λ^-_i(ρ) Z_i(ρ))` (`app:scores`). -/
def ratioMinusEProcess {Ω : Type*} (Z : ℝ → ℕ → Ω → ℝ) (lamMinus : ℕ → Ω → ℝ → ℝ) (ρ : ℝ) :
    ℕ → Ω → ℝ := bettingWealthProcess (Z ρ) (fun n ω ↦ -lamMinus n ω ρ) 0

lemma ratioMinusEProcess_def {Ω : Type*} (Z : ℝ → ℕ → Ω → ℝ) (lamMinus : ℕ → Ω → ℝ → ℝ) (ρ : ℝ) :
    ratioMinusEProcess Z lamMinus ρ =
      bettingWealthProcess (Z ρ) (fun n ω ↦ -lamMinus n ω ρ) 0 := by rfl

@[simp]
lemma ratioMinusEProcess_zero {Ω : Type*} (Z : ℝ → ℕ → Ω → ℝ) (lamMinus : ℕ → Ω → ℝ → ℝ) (ρ : ℝ) :
    ratioMinusEProcess Z lamMinus ρ 0 = 1 :=
  bettingWealthProcess_zero (Z ρ) (fun n ω ↦ -lamMinus n ω ρ) 0

@[simp]
lemma ratioMinusEProcess_succ {Ω : Type*} (Z : ℝ → ℕ → Ω → ℝ) (lamMinus : ℕ → Ω → ℝ → ℝ)
    (ρ : ℝ) (n : ℕ) (ω : Ω) :
    ratioMinusEProcess Z lamMinus ρ (n + 1) ω =
      ratioMinusEProcess Z lamMinus ρ n ω * (1 - lamMinus n ω ρ * Z ρ n ω) := by
  simp [ratioMinusEProcess_def, sub_eq_add_neg]

/-- Two-sided ratio confidence set `I^ratio_t` (`app:scores`). -/
def ratioConfSet {Ω : Type*} (Z : ℝ → ℕ → Ω → ℝ) (lamPlus lamMinus : ℕ → Ω → ℝ → ℝ)
    (α : ℝ) (t : ℕ) (ω : Ω) : Set ℝ :=
  {ρ | ∀ s ≤ t, ratioPlusEProcess Z lamPlus ρ s ω < 2 / α ∧
    ratioMinusEProcess Z lamMinus ρ s ω < 2 / α}

lemma ratioConfSet_def {Ω : Type*} (Z : ℝ → ℕ → Ω → ℝ) (lamPlus lamMinus : ℕ → Ω → ℝ → ℝ)
    (α : ℝ) (t : ℕ) (ω : Ω) :
    ratioConfSet Z lamPlus lamMinus α t ω =
      {ρ | ∀ s ≤ t, ratioPlusEProcess Z lamPlus ρ s ω < 2 / α ∧
        ratioMinusEProcess Z lamMinus ρ s ω < 2 / α} := by rfl

@[simp]
lemma mem_ratioConfSet_iff {Ω : Type*} {Z : ℝ → ℕ → Ω → ℝ}
    {lamPlus lamMinus : ℕ → Ω → ℝ → ℝ} {α : ℝ} {t : ℕ} {ω : Ω} {ρ : ℝ} :
    ρ ∈ ratioConfSet Z lamPlus lamMinus α t ω ↔
      ∀ s ≤ t, ratioPlusEProcess Z lamPlus ρ s ω < 2 / α ∧
        ratioMinusEProcess Z lamMinus ρ s ω < 2 / α := Iff.rfl

/-- **Anytime-valid coverage for ratio scores (`app:scores`)**: for every labeling `v` with
`⟨W, C⋆⟩ > 0`, predictable stakes keeping `1 + λ^+ Z(ρ⋆)` and `1 - λ^- Z(ρ⋆)` nonnegative yield
`1 - α ≤ P.real {ω | ∀ t, ρ⋆ ∈ I^ratio_t(ω)}`. -/
theorem ratioConfSet_coverage {I L G Ω : Type*} [Fintype I] [Fintype L] [Fintype G]
    [DecidableEq I] [DecidableEq G] [DecidableEq L] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
    {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (U W : L → L → ℝ)
    (v : I → L) (hW : 0 < matrixInner W (fun r s ↦ (confusionMatrix pop v r s : ℝ)))
    {q : ℕ → Ω → G → L → ℝ} (hq_m : ∀ n g s, StronglyMeasurable[ℱ n] (fun ω ↦ q n ω g s))
    (hq_bdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q n ω g s| ≤ C) {lamPlus lamMinus : ℕ → Ω → ℝ → ℝ}
    (hp_m : ∀ n, StronglyMeasurable[ℱ n]
      (fun ω ↦ lamPlus n ω (ratioScore U W (fun r s ↦ (confusionMatrix pop v r s : ℝ)))))
    (hm_m : ∀ n, StronglyMeasurable[ℱ n]
      (fun ω ↦ lamMinus n ω (ratioScore U W (fun r s ↦ (confusionMatrix pop v r s : ℝ)))))
    (hp_fac : ∀ n, ∀ᵐ ω ∂P, 0 ≤ 1 + lamPlus n ω
        (ratioScore U W (fun r s ↦ (confusionMatrix pop v r s : ℝ))) *
      ratioIpwObsAt pop U W (ratioScore U W (fun r s ↦ (confusionMatrix pop v r s : ℝ)))
        v (audited n ω) (q n ω) (pi n ω) (rec n ω))
    (hm_fac : ∀ n, ∀ᵐ ω ∂P, 0 ≤ 1 - lamMinus n ω
        (ratioScore U W (fun r s ↦ (confusionMatrix pop v r s : ℝ))) *
      ratioIpwObsAt pop U W (ratioScore U W (fun r s ↦ (confusionMatrix pop v r s : ℝ)))
        v (audited n ω) (q n ω) (pi n ω) (rec n ω))
    {α : ℝ} (hα : 0 < α) :
    let ρ := ratioScore U W (fun r s ↦ (confusionMatrix pop v r s : ℝ))
    let Z := fun r n ω ↦ ratioIpwObsAt pop U W r v (audited n ω) (q n ω) (pi n ω) (rec n ω)
    1 - α ≤ P.real {ω | ∀ t : ℕ, ρ ∈ ratioConfSet Z lamPlus lamMinus α t ω} := by
  intro ρ Z
  have hZ_m (n : ℕ) : StronglyMeasurable[ℱ (n + 1)] (Z ρ n) :=
    stronglyMeasurable_ipwObs_step pop hAudit n (ratioDiffMatrix U W ρ) v hq_m
  have hZ_int (n : ℕ) : Integrable (Z ρ n) P :=
    ipwObs_integrable hAudit n (ratioDiffMatrix U W ρ) v (hq_m n) (hq_bdd n)
  have hZ_ce (n : ℕ) : P[Z ρ n | ℱ n] =ᵐ[P] fun _ ↦ (0 : ℝ) :=
    ratioIpwObs_condExp_zero hAudit n U W v hW (hq_m n) (hq_bdd n)
  have hp_fac' (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ 1 + lamPlus n ω ρ * (Z ρ n ω - 0) := by
    filter_upwards [hp_fac n] with ω hω; simpa only [sub_zero] using hω
  have hm_fac' (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ 1 + (-lamMinus n ω ρ) * (Z ρ n ω - 0) := by
    filter_upwards [hm_fac n] with ω hω; linarith
  have hEp : IsEProcess (ratioPlusEProcess Z lamPlus ρ) ℱ P :=
    (isTestMartingale_bettingWealthProcess hZ_m hZ_int hp_m hp_fac' hZ_ce).isEProcess
  have hEm : IsEProcess (ratioMinusEProcess Z lamMinus ρ) ℱ P :=
    (isTestMartingale_bettingWealthProcess hZ_m hZ_int (fun n ↦ (hm_m n).neg) hm_fac'
      hZ_ce).isEProcess
  simpa only [mem_ratioConfSet_iff] using two_eProcess_coverage hEp hEm hα

end RatioConfidenceSequence

end Papers.arxiv_2610_33262
