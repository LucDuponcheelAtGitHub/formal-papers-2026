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

public import Papers.arxiv_2610_33262.DatasetAndScores
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Martingale.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Adaptive Sequential Audit Process, Unbiasedness, and Conditional Variance

This module formalizes the finite-population adaptive sequential audit model and the conditional
expectation and variance laws (`lem:unbiased`, `eq:split`, `eq:score-estimator`, `eq:Zt`,
`eq:varZ`) from `arXiv:2610.33262v2`:

- **Remaining stratum counts and moments**: `remRecords`, `remSize` (`M_{g,t}`), `remMean`
  (`μ_{g,t}`), `remVar` (`σ²_{g,t}`), audited verified-label counts (`O_{t,s}`, `A_{r,t}(s)`,
  `A_{g,t}(s)`), and the finite-population score split `linearScore_split` (`eq:split`).
- **Prediction-corrected IPW audit observations**: `predStratumMean`, `predScoreEst`
  (`θ̂_{t-1}`, `eq:score-estimator`), `predStratumError` (`b_{g,t}`), `generalIpwObsAt`, and
  `ipwObsAt` (`Z_t`, `eq:Zt`).
- **Adaptive sequential audit process (`IsAdaptiveAudit`)**: filtered probability space
  `(Ω, ℱ, P)` with predictable sampling probabilities `π_{g,t}` (`π_{g,t} > 0` whenever
  `M_{g,t} > 0`) and without-replacement uniform selection within each chosen stratum.
- **Unbiasedness and conditional variance (`lem:unbiased`, `eq:varZ`)**: `generalIpwObs_integrable`,
  `generalIpwObs_condExp_eq` (used for both linear scores and entropy cross-entropies),
  `ipwObs_condExp_eq`, `ipwObs_condVar_eq`, and `ipwObs_memLp_two_of_inv_pi_bdd`.

## Main declarations

- `Papers.arxiv_2610_33262.remRecords`, `Papers.arxiv_2610_33262.remSize`,
  `Papers.arxiv_2610_33262.remMean`, `Papers.arxiv_2610_33262.remVar`,
  `Papers.arxiv_2610_33262.linearScore_split`
- `Papers.arxiv_2610_33262.auditedVerifiedCount`,
  `Papers.arxiv_2610_33262.rowVerifiedCount`,
  `Papers.arxiv_2610_33262.stratumVerifiedCount`
- `Papers.arxiv_2610_33262.predStratumMean`,
  `Papers.arxiv_2610_33262.predScoreEst`, `Papers.arxiv_2610_33262.predStratumError`,
  `Papers.arxiv_2610_33262.generalIpwObsAt`, `Papers.arxiv_2610_33262.ipwObsAt`
- `Papers.arxiv_2610_33262.IsAdaptiveAudit`
- `Papers.arxiv_2610_33262.generalIpwObs_integrable`,
  `Papers.arxiv_2610_33262.generalIpwObs_condExp_eq`,
  `Papers.arxiv_2610_33262.ipwObs_condExp_eq`, `Papers.arxiv_2610_33262.ipwObs_condVar_eq`

## Source correspondence

- `sections/auditing_linear.tex` and
  `appendices/confidence_sequences_appendices.tex`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2610_33262

/-! ### Remaining stratum sets, audited counts, and score splitting -/

section DeterministicAudit

variable {I L G : Type*} [Fintype I] [Fintype L] [Fintype G]

/-- Unaudited records remaining in stratum `g` given audited set `A : Finset I`. -/
def remRecords [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G) (A : Finset I)
    (g : G) : Finset I :=
  Finset.univ.filter fun i ↦ pop.stratum i = g ∧ i ∉ A

lemma remRecords_def [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    (A : Finset I) (g : G) :
    remRecords pop A g = Finset.univ.filter fun i ↦ pop.stratum i = g ∧ i ∉ A := by rfl

@[simp]
lemma mem_remRecords_iff [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    (A : Finset I) (g : G) (i : I) :
    i ∈ remRecords pop A g ↔ pop.stratum i = g ∧ i ∉ A := by
  simp [remRecords_def]

@[simp]
lemma remRecords_univ [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G) (g : G) :
    remRecords pop Finset.univ g = ∅ := by
  ext i; simp

/-- Remaining unaudited record count `M_{g,t} = #(g \ A)` in stratum `g`. -/
def remSize [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G) (A : Finset I)
    (g : G) : ℕ :=
  (remRecords pop A g).card

lemma remSize_def [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G) (A : Finset I)
    (g : G) :
    remSize pop A g = (remRecords pop A g).card := by rfl

@[simp]
lemma remSize_univ [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G) (g : G) :
    remSize pop Finset.univ g = 0 := by
  simp [remSize_def]

lemma remSize_pos_iff [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    (A : Finset I) (g : G) :
    0 < remSize pop A g ↔ ∃ i : I, pop.stratum i = g ∧ i ∉ A := by
  simp [remSize_def, Finset.card_pos, Finset.Nonempty]

lemma exists_remSize_pos_iff [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    (A : Finset I) :
    (∃ g : G, 0 < remSize pop A g) ↔ A ≠ Finset.univ := by
  simp only [remSize_pos_iff, ne_eq, Finset.eq_univ_iff_forall, not_forall]
  exact ⟨fun ⟨_, i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨pop.stratum i, i, rfl, hi⟩⟩

/-- Sum of `f i` over `remRecords` grouped by stratum recovers the sum over `Finset.univ \ A`. -/
theorem sum_remRecords_stratum [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    (A : Finset I) {M : Type*} [AddCommMonoid M] (f : I → M) :
    ∑ g : G, ∑ i ∈ remRecords pop A g, f i = ∑ i ∈ Finset.univ \ A, f i := by
  have hpart : Finset.univ \ A = Finset.univ.biUnion (fun g : G ↦ remRecords pop A g) := by
    ext i; simp
  rw [hpart, Finset.sum_biUnion]
  intro g₁ _ g₂ _ hne
  refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
  simp only [mem_remRecords_iff] at hi₁ hi₂
  exact hne (hi₁.1.symm.trans hi₂.1)

/-- Total remaining records across strata equals `N - #A`. -/
theorem sum_remSize [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    (A : Finset I) :
    ∑ g : G, remSize pop A g = Fintype.card I - A.card := by
  have h1 : ∑ g : G, remSize pop A g = ∑ i ∈ Finset.univ \ A, (1 : ℕ) := by
    simp only [remSize_def, Finset.card_eq_sum_ones]
    exact sum_remRecords_stratum pop A (fun _ ↦ 1)
  rw [h1, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]

theorem sum_remSize_cast [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    (A : Finset I) :
    ∑ g : G, (remSize pop A g : ℝ) = (Fintype.card I : ℝ) - (A.card : ℝ) := by
  have hcard : A.card ≤ Fintype.card I := A.card_le_univ
  have hnat := sum_remSize pop A
  have hreal : (∑ g : G, (remSize pop A g : ℝ)) = ((Fintype.card I - A.card : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rwa [Nat.cast_sub hcard] at hreal

/-- Remaining stratum mean `μ_{g,t} = M_{g,t}⁻¹ ∑_{i ∈ g \ A} D_{y_i, v_i}`. -/
noncomputable def remMean [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    (D : L → L → ℝ) (v : I → L) (A : Finset I) (g : G) : ℝ :=
  (∑ i ∈ remRecords pop A g, D (pop.submitted i) (v i)) / (remSize pop A g : ℝ)

lemma remMean_def [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    (D : L → L → ℝ) (v : I → L) (A : Finset I) (g : G) :
    remMean pop D v A g =
      (∑ i ∈ remRecords pop A g, D (pop.submitted i) (v i)) / (remSize pop A g : ℝ) := by rfl

lemma remSize_mul_remMean [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    (D : L → L → ℝ) (v : I → L) (A : Finset I) (g : G) :
    (remSize pop A g : ℝ) * remMean pop D v A g =
      ∑ i ∈ remRecords pop A g, D (pop.submitted i) (v i) := by
  rw [remMean_def]
  by_cases h0 : remSize pop A g = 0
  · have hemp : remRecords pop A g = ∅ := Finset.card_eq_zero.mp (by simpa [remSize_def] using h0)
    simp [h0, hemp]
  · have hne : (remSize pop A g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    exact mul_div_cancel₀ _ hne

/-- Remaining stratum variance `σ²_{g,t} = M_{g,t}⁻¹ ∑_{i ∈ g \ A} (D_{y_i, v_i} - μ_{g,t})²`. -/
noncomputable def remVar [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    (D : L → L → ℝ) (v : I → L) (A : Finset I) (g : G) : ℝ :=
  (∑ i ∈ remRecords pop A g, (D (pop.submitted i) (v i) - remMean pop D v A g) ^ 2) /
    (remSize pop A g : ℝ)

lemma remVar_def [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    (D : L → L → ℝ) (v : I → L) (A : Finset I) (g : G) :
    remVar pop D v A g =
      (∑ i ∈ remRecords pop A g, (D (pop.submitted i) (v i) - remMean pop D v A g) ^ 2) /
        (remSize pop A g : ℝ) := by rfl

lemma remVar_nonneg [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    (D : L → L → ℝ) (v : I → L) (A : Finset I) (g : G) :
    0 ≤ remVar pop D v A g :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Variance-bias decomposition within remaining records of stratum `g` (`app:linear-proofs`). -/
theorem sum_remRecords_sq_sub [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    (D : L → L → ℝ) (v : I → L) (A : Finset I) (g : G) (m : ℝ) :
    ∑ i ∈ remRecords pop A g, (D (pop.submitted i) (v i) - m) ^ 2 =
      (remSize pop A g : ℝ) * (remVar pop D v A g + (remMean pop D v A g - m) ^ 2) := by
  by_cases h0 : remSize pop A g = 0
  · have hemp : remRecords pop A g = ∅ := Finset.card_eq_zero.mp (by simpa [remSize_def] using h0)
    simp [h0, hemp]
  · have hpos : (0 : ℝ) < remSize pop A g := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hsum0 : ∑ i ∈ remRecords pop A g, (D (pop.submitted i) (v i) - remMean pop D v A g) =
        0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← remSize_def,
        remSize_mul_remMean, sub_self]
    have hvar : (remSize pop A g : ℝ) * remVar pop D v A g =
        ∑ i ∈ remRecords pop A g, (D (pop.submitted i) (v i) - remMean pop D v A g) ^ 2 := by
      rw [remVar_def, mul_div_cancel₀ _ hpos.ne']
    have hexp : ∀ i ∈ remRecords pop A g,
        (D (pop.submitted i) (v i) - m) ^ 2 =
          (D (pop.submitted i) (v i) - remMean pop D v A g) ^ 2 +
            2 * (remMean pop D v A g - m) * (D (pop.submitted i) (v i) - remMean pop D v A g) +
            (remMean pop D v A g - m) ^ 2 := fun i _ ↦ by ring
    calc ∑ i ∈ remRecords pop A g, (D (pop.submitted i) (v i) - m) ^ 2
        = ∑ i ∈ remRecords pop A g,
            ((D (pop.submitted i) (v i) - remMean pop D v A g) ^ 2 +
              2 * (remMean pop D v A g - m) *
                (D (pop.submitted i) (v i) - remMean pop D v A g) +
              (remMean pop D v A g - m) ^ 2) := Finset.sum_congr rfl hexp
      _ = (remSize pop A g : ℝ) * remVar pop D v A g +
            2 * (remMean pop D v A g - m) * 0 +
            (remSize pop A g : ℝ) * (remMean pop D v A g - m) ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum0, Finset.sum_const,
            nsmul_eq_mul, ← remSize_def, hvar]
      _ = (remSize pop A g : ℝ) * (remVar pop D v A g + (remMean pop D v A g - m) ^ 2) := by
          ring

/-- **Score split identity (`eq:split`)**:
`N θ⋆ = ∑_{i ∈ A} D_{y_i, v_i} + ∑_g M_{g,t} μ_{g,t}`. -/
theorem linearScore_split [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    (D : L → L → ℝ) (v : I → L) (A : Finset I) :
    (Fintype.card I : ℝ) * linearScore pop D v =
      (∑ i ∈ A, D (pop.submitted i) (v i)) +
        ∑ g : G, (remSize pop A g : ℝ) * remMean pop D v A g := by
  have hN : (Fintype.card I : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (@Fintype.card_pos I _ pop.nonemptyRecords).ne'
  rw [linearScore_def, mul_div_cancel₀ _ hN]
  simp_rw [remSize_mul_remMean]
  rw [sum_remRecords_stratum, add_comm]
  exact (Finset.sum_sdiff (Finset.subset_univ A)).symm

end DeterministicAudit

section AuditedCounts

/-- Audited count `O_{t,s} = #{i ∈ A | v_i = s}` verified with label `s`. -/
def auditedVerifiedCount {I L : Type*} [DecidableEq L] (v : I → L) (A : Finset I)
    (s : L) : ℕ :=
  #{i ∈ A | v i = s}

lemma auditedVerifiedCount_def {I L : Type*} [DecidableEq L] (v : I → L) (A : Finset I)
    (s : L) :
    auditedVerifiedCount v A s = #{i ∈ A | v i = s} := by rfl

@[simp]
lemma auditedVerifiedCount_empty {I L : Type*} [DecidableEq L] (v : I → L) (s : L) :
    auditedVerifiedCount v ∅ s = 0 := by
  simp [auditedVerifiedCount_def]

@[simp]
theorem sum_auditedVerifiedCount {I L : Type*} [Fintype L] [DecidableEq L]
    (v : I → L) (A : Finset I) :
    ∑ s : L, auditedVerifiedCount v A s = A.card := by
  classical
  simp only [auditedVerifiedCount_def]
  have hpart : A = Finset.univ.biUnion (fun s : L ↦ A.filter fun i ↦ v i = s) := by
    ext i; simp
  have hdisj : ∀ s₁ ∈ (Finset.univ : Finset L), ∀ s₂ ∈ (Finset.univ : Finset L), s₁ ≠ s₂ →
      Disjoint (A.filter fun i ↦ v i = s₁) (A.filter fun i ↦ v i = s₂) := by
    intro s₁ _ s₂ _ hne
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    simp only [Finset.mem_filter] at hi₁ hi₂
    exact hne (hi₁.2.symm.trans hi₂.2)
  calc ∑ s : L, #{i ∈ A | v i = s}
      = (Finset.univ.biUnion (fun s : L ↦ A.filter fun i ↦ v i = s)).card :=
        (Finset.card_biUnion hdisj).symm
    _ = A.card := by rw [← hpart]

/-- Every audited verified count `O_{t,s}` is bounded above by the true species abundance
`∑_r C⋆_{rs}`. -/
theorem auditedVerifiedCount_le_confusionMatrix_sum {I L G : Type*}
    [Fintype I] [Fintype L] [Fintype G] [DecidableEq L]
    (pop : LabeledPopulation I L G) (v : I → L) (A : Finset I) (s : L) :
    auditedVerifiedCount v A s ≤ ∑ r : L, confusionMatrix pop v r s := by
  classical
  simp only [auditedVerifiedCount_def, confusionMatrix_def]
  have hsub : A.filter (fun i ↦ v i = s) ⊆ Finset.univ.filter (fun i ↦ v i = s) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2
  have hpart : Finset.univ.filter (fun i : I ↦ v i = s) =
      Finset.univ.biUnion
        (fun r : L ↦ Finset.univ.filter fun i ↦ pop.submitted i = r ∧ v i = s) := by
    ext i; simp
  have hdisj : ∀ r₁ ∈ (Finset.univ : Finset L), ∀ r₂ ∈ (Finset.univ : Finset L), r₁ ≠ r₂ →
      Disjoint (Finset.univ.filter fun i ↦ pop.submitted i = r₁ ∧ v i = s)
        (Finset.univ.filter fun i ↦ pop.submitted i = r₂ ∧ v i = s) := by
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    simp only [Finset.mem_filter] at hi₁ hi₂
    exact hne (hi₁.2.1.symm.trans hi₂.2.1)
  calc (A.filter (fun i ↦ v i = s)).card
      ≤ (Finset.univ.filter (fun i : I ↦ v i = s)).card := Finset.card_le_card hsub
    _ = (Finset.univ.biUnion fun r : L ↦
          Finset.univ.filter fun i ↦ pop.submitted i = r ∧ v i = s).card := by rw [← hpart]
    _ = ∑ r : L, #{i : I | pop.submitted i = r ∧ v i = s} := Finset.card_biUnion hdisj

end AuditedCounts

section DeterministicAudit

variable {I L G : Type*} [Fintype I] [Fintype L] [Fintype G]

/-- Audited verified count `A_{r,t}(s)` in submitted row `r`. -/
def rowVerifiedCount [DecidableEq L] (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) (r s : L) : ℕ :=
  #{i ∈ A | pop.submitted i = r ∧ v i = s}

lemma rowVerifiedCount_def [DecidableEq L] (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) (r s : L) :
    rowVerifiedCount pop v A r s = #{i ∈ A | pop.submitted i = r ∧ v i = s} := by rfl

theorem sum_rowVerifiedCount_rows [DecidableEq L] (pop : LabeledPopulation I L G) (v : I → L)
    (A : Finset I) (s : L) :
    ∑ r : L, rowVerifiedCount pop v A r s = auditedVerifiedCount v A s := by
  classical
  simp only [rowVerifiedCount_def, auditedVerifiedCount_def]
  have hpart : A.filter (fun i ↦ v i = s) =
      Finset.univ.biUnion (fun r : L ↦ A.filter fun i ↦ pop.submitted i = r ∧ v i = s) := by
    ext i; simp [and_comm]
  have hdisj : ∀ r₁ ∈ (Finset.univ : Finset L), ∀ r₂ ∈ (Finset.univ : Finset L), r₁ ≠ r₂ →
      Disjoint (A.filter fun i ↦ pop.submitted i = r₁ ∧ v i = s)
        (A.filter fun i ↦ pop.submitted i = r₂ ∧ v i = s) := by
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    simp only [Finset.mem_filter] at hi₁ hi₂
    exact hne (hi₁.2.1.symm.trans hi₂.2.1)
  rw [hpart, Finset.card_biUnion hdisj]

/-- Audited verified count `A_{g,t}(s)` in stratum `g`. -/
def stratumVerifiedCount [DecidableEq L] [DecidableEq G] (pop : LabeledPopulation I L G)
    (v : I → L) (A : Finset I) (g : G) (s : L) : ℕ :=
  #{i ∈ A | pop.stratum i = g ∧ v i = s}

lemma stratumVerifiedCount_def [DecidableEq L] [DecidableEq G] (pop : LabeledPopulation I L G)
    (v : I → L) (A : Finset I) (g : G) (s : L) :
    stratumVerifiedCount pop v A g s = #{i ∈ A | pop.stratum i = g ∧ v i = s} := by rfl

/-- Predicted stratum contribution `d_{r(g)}ᵀ q_{g,t} = ∑_s D_{r(g), s} q_{g,t}(s)`. -/
def predStratumMean (pop : LabeledPopulation I L G) (D : L → L → ℝ) (q : G → L → ℝ)
    (g : G) : ℝ :=
  ∑ s : L, D (pop.stratumRow g) s * q g s

lemma predStratumMean_def (pop : LabeledPopulation I L G) (D : L → L → ℝ) (q : G → L → ℝ)
    (g : G) :
    predStratumMean pop D q g = ∑ s : L, D (pop.stratumRow g) s * q g s := by rfl

/-- Full-dataset score estimator (`eq:score-estimator`):
`θ̂_{t-1} = N⁻¹ (∑_{i ∈ A} D_{y_i, v_i} + ∑_g M_{g,t} d_{r(g)}ᵀ q_{g,t})`. -/
noncomputable def predScoreEst [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    (D : L → L → ℝ) (v : I → L) (A : Finset I) (q : G → L → ℝ) : ℝ :=
  ((∑ i ∈ A, D (pop.submitted i) (v i)) +
      ∑ g : G, (remSize pop A g : ℝ) * predStratumMean pop D q g) /
    (Fintype.card I : ℝ)

lemma predScoreEst_def [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    (D : L → L → ℝ) (v : I → L) (A : Finset I) (q : G → L → ℝ) :
    predScoreEst pop D v A q =
      ((∑ i ∈ A, D (pop.submitted i) (v i)) +
          ∑ g : G, (remSize pop A g : ℝ) * predStratumMean pop D q g) /
        (Fintype.card I : ℝ) := by rfl

/-- Stratum-level prediction error `b_{g,t} = μ_{g,t} - d_{r(g)}ᵀ q_{g,t}` (`lem:unbiased`). -/
noncomputable def predStratumError [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    (D : L → L → ℝ) (v : I → L) (A : Finset I) (q : G → L → ℝ) (g : G) : ℝ :=
  remMean pop D v A g - predStratumMean pop D q g

lemma predStratumError_def [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    (D : L → L → ℝ) (v : I → L) (A : Finset I) (q : G → L → ℝ) (g : G) :
    predStratumError pop D v A q g = remMean pop D v A g - predStratumMean pop D q g := by rfl

/-- General prediction-corrected IPW audit observation with an arbitrary stratum baseline
`muHat : G → ℝ` (covering both linear scores `eq:Zt` and entropy cross-entropies `ent:eq:ZU`,
`ent:eq:Zp`). When `A = Finset.univ`, `remSize` is zero so the correction vanishes. -/
noncomputable def generalIpwObsAt [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    (D : L → L → ℝ) (v : I → L) (A : Finset I) (muHat : G → ℝ) (π : G → ℝ) (j : I) : ℝ :=
  ((∑ i ∈ A, D (pop.submitted i) (v i)) + ∑ g : G, (remSize pop A g : ℝ) * muHat g) /
      (Fintype.card I : ℝ) +
    ((remSize pop A (pop.stratum j) : ℝ) / ((Fintype.card I : ℝ) * π (pop.stratum j))) *
      (D (pop.submitted j) (v j) - muHat (pop.stratum j))

lemma generalIpwObsAt_def [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    (D : L → L → ℝ) (v : I → L) (A : Finset I) (muHat : G → ℝ) (π : G → ℝ) (j : I) :
    generalIpwObsAt pop D v A muHat π j =
      ((∑ i ∈ A, D (pop.submitted i) (v i)) + ∑ g : G, (remSize pop A g : ℝ) * muHat g) /
          (Fintype.card I : ℝ) +
        ((remSize pop A (pop.stratum j) : ℝ) / ((Fintype.card I : ℝ) * π (pop.stratum j))) *
          (D (pop.submitted j) (v j) - muHat (pop.stratum j)) := by rfl

/-- Prediction-corrected IPW observation `Z_t` (`eq:Zt`) for linear score auditing:
`Z_t = θ̂_{t-1} + (M_{G_t, t} / (N π_{G_t, t})) (D_{r(G_t), V_t} - d_{r(G_t)}ᵀ q_{G_t, t})`. -/
noncomputable def ipwObsAt [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    (D : L → L → ℝ) (v : I → L) (A : Finset I) (q : G → L → ℝ) (π : G → ℝ) (j : I) : ℝ :=
  generalIpwObsAt pop D v A (predStratumMean pop D q) π j

lemma ipwObsAt_def [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    (D : L → L → ℝ) (v : I → L) (A : Finset I) (q : G → L → ℝ) (π : G → ℝ) (j : I) :
    ipwObsAt pop D v A q π j =
      predScoreEst pop D v A q +
        ((remSize pop A (pop.stratum j) : ℝ) / ((Fintype.card I : ℝ) * π (pop.stratum j))) *
          (D (pop.submitted j) (v j) - predStratumMean pop D q (pop.stratum j)) := by rfl

lemma ipwObsAt_eq_generalIpwObsAt [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    (D : L → L → ℝ) (v : I → L) (A : Finset I) (q : G → L → ℝ) (π : G → ℝ) (j : I) :
    ipwObsAt pop D v A q π j = generalIpwObsAt pop D v A (predStratumMean pop D q) π j := by
  rfl

lemma ipwObsAt_univ [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    (D : L → L → ℝ) (v : I → L) (q : G → L → ℝ) (π : G → ℝ) (j : I) :
    ipwObsAt pop D v Finset.univ q π j = linearScore pop D v := by
  simp [ipwObsAt_def, predScoreEst_def, linearScore_def]

end DeterministicAudit

private lemma matrix_abs_bound {L : Type*} [Finite L] [Nonempty L] (D : L → L → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r s, |D r s| ≤ B := by
  let _ := Fintype.ofFinite L
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun r : L ↦ Finset.univ.sup' Finset.univ_nonempty fun s : L ↦ |D r s|
  have hB : ∀ r s, |D r s| ≤ B := fun r s ↦
    (Finset.le_sup' (fun s ↦ |D r s|) (Finset.mem_univ s)).trans
      (Finset.le_sup' (fun r ↦ Finset.univ.sup' Finset.univ_nonempty fun s ↦ |D r s|)
        (Finset.mem_univ r))
  exact ⟨B, (abs_nonneg _).trans (hB (Classical.arbitrary L) (Classical.arbitrary L)), hB⟩

private lemma stronglyMeasurable_predStratumMean {I L G Ω : Type*}
    [Fintype I] [Fintype L] [Fintype G] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} (pop : LabeledPopulation I L G) (D : L → L → ℝ) (n : ℕ)
    {q : Ω → G → L → ℝ} (hq_m : ∀ g s, StronglyMeasurable[ℱ n] (fun ω ↦ q ω g s)) (g : G) :
    StronglyMeasurable[ℱ n] (fun ω ↦ predStratumMean pop D (q ω) g) :=
  Finset.stronglyMeasurable_fun_sum _ fun s _ ↦ stronglyMeasurable_const.fun_mul (hq_m g s)

private lemma abs_predStratumMean_le {I L G : Type*} [Fintype I] [Fintype L] [Fintype G]
    (pop : LabeledPopulation I L G) (D : L → L → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ r s, |D r s| ≤ B) (q : G → L → ℝ) {C : ℝ} (hC : ∀ g s, |q g s| ≤ C) (g : G) :
    |predStratumMean pop D q g| ≤ (Fintype.card L : ℝ) * B * max C 0 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ s : L, |D (pop.stratumRow g) s * q g s|
      ≤ ∑ _s : L, B * max C 0 := Finset.sum_le_sum fun s _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hB _ _) ((hC g s).trans (le_max_left _ _)) (abs_nonneg _) hB0
    _ = (Fintype.card L : ℝ) * B * max C 0 := by simp [mul_assoc]

private lemma abs_predScoreEst_gen_le {I L G : Type*} [Fintype I] [Fintype L] [Fintype G]
    [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G) (D : L → L → ℝ)
    (v : I → L) (A : Finset I) (muHat : G → ℝ) {B C : ℝ}
    (hB : ∀ r s, |D r s| ≤ B) (hC : ∀ g, |muHat g| ≤ C) :
    |((∑ i ∈ A, D (pop.submitted i) (v i)) +
        ∑ g : G, (remSize pop A g : ℝ) * muHat g) / (Fintype.card I : ℝ)| ≤
      max B 0 + max C 0 := by
  have hN : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr (@Fintype.card_pos I _ pop.nonemptyRecords)
  have h1 : |∑ i ∈ A, D (pop.submitted i) (v i)| ≤ (A.card : ℝ) * max B 0 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ A, |D (pop.submitted i) (v i)|
        ≤ ∑ _i ∈ A, max B 0 := Finset.sum_le_sum fun i _ ↦ (hB _ _).trans (le_max_left _ _)
      _ = (A.card : ℝ) * max B 0 := by simp
  have h2 : |∑ g : G, (remSize pop A g : ℝ) * muHat g| ≤
      ((Fintype.card I : ℝ) - (A.card : ℝ)) * max C 0 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ g : G, |(remSize pop A g : ℝ) * muHat g|
        = ∑ g : G, (remSize pop A g : ℝ) * |muHat g| := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ ∑ g : G, (remSize pop A g : ℝ) * max C 0 :=
          Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left
            ((hC g).trans (le_max_left _ _)) (Nat.cast_nonneg _)
      _ = (∑ g : G, (remSize pop A g : ℝ)) * max C 0 := by rw [← Finset.sum_mul]
      _ = ((Fintype.card I : ℝ) - (A.card : ℝ)) * max C 0 := by rw [sum_remSize_cast]
  have hcard_le : (A.card : ℝ) ≤ Fintype.card I := by exact_mod_cast A.card_le_univ
  rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
  calc |∑ i ∈ A, D (pop.submitted i) (v i) + ∑ g : G, (remSize pop A g : ℝ) * muHat g|
      ≤ |∑ i ∈ A, D (pop.submitted i) (v i)| +
          |∑ g : G, (remSize pop A g : ℝ) * muHat g| := abs_add_le _ _
    _ ≤ (A.card : ℝ) * max B 0 + ((Fintype.card I : ℝ) - (A.card : ℝ)) * max C 0 :=
        add_le_add h1 h2
    _ ≤ (Fintype.card I : ℝ) * max B 0 + (Fintype.card I : ℝ) * max C 0 := by
        nlinarith [le_max_right B 0, le_max_right C 0, Nat.cast_nonneg (α := ℝ) A.card]
    _ = (max B 0 + max C 0) * (Fintype.card I : ℝ) := by ring

private lemma predStratumMean_bdd {I L G Ω : Type*} [Fintype I] [Fintype L] [Fintype G]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} (pop : LabeledPopulation I L G)
    (D : L → L → ℝ) {q : Ω → G → L → ℝ}
    (hq_bdd : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q ω g s| ≤ C) :
    (∃ B₀ : ℝ, ∀ᵐ (_ : Ω) ∂P, ∀ r s, |D r s| ≤ B₀) ∧
      ∃ C₀ : ℝ, ∀ᵐ ω ∂P, ∀ g, |predStratumMean pop D (q ω) g| ≤ C₀ := by
  have : Nonempty L := pop.nonemptyLabels
  obtain ⟨C, hC⟩ := hq_bdd
  obtain ⟨B, hB0, hB⟩ := matrix_abs_bound D
  refine ⟨⟨B, Eventually.of_forall fun _ ↦ hB⟩, ⟨(Fintype.card L : ℝ) * B * max C 0, ?_⟩⟩
  filter_upwards [hC] with ω hCω g
  exact abs_predStratumMean_le pop D hB0 hB (q ω) hCω g

/-! ### Adaptive sequential audit probability space and Lemma `lem:unbiased` -/

section StochasticAudit

variable {I L G : Type*} [Fintype I] [Fintype L] [Fintype G] [DecidableEq I] [DecidableEq G]

/-- An adaptive sequential stratified without-replacement audit process on a filtered probability
space `(Ω, ℱ, P)`. At step `n` (representing the `(n + 1)`-th audit `t = n + 1`), `audited n`
is the pre-audit set `𝒜_{t-1}`, `pi n` is the predictable stratum sampling distribution `π_{·,t}`
with `π_{g,t} > 0` whenever `M_{g,t} > 0`, and `rec n` selects an unaudited record uniformly
within its stratum after drawing stratum `G_t ~ π_{·,t}`. -/
structure IsAdaptiveAudit {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (P : Measure Ω) (pop : LabeledPopulation I L G)
    (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I) (pi : ℕ → Ω → G → ℝ) : Prop where
  audited_zero : ∀ ω, audited 0 ω = ∅
  audited_succ : ∀ n ω, audited (n + 1) ω = insert (rec n ω) (audited n ω)
  rec_measurable : ∀ n (i : I), MeasurableSet[ℱ (n + 1)] {ω | rec n ω = i}
  pi_measurable : ∀ n g, StronglyMeasurable[ℱ n] (fun ω ↦ pi n ω g)
  pi_nonneg : ∀ n g, ∀ᵐ ω ∂P, 0 ≤ pi n ω g
  pi_sum_eq_one : ∀ n, ∀ᵐ ω ∂P, audited n ω ≠ Finset.univ → ∑ g : G, pi n ω g = 1
  pi_pos_of_rem_pos : ∀ n g, ∀ᵐ ω ∂P,
    0 < remSize pop (audited n ω) g → 0 < pi n ω g
  rec_notMem_audited : ∀ n, ∀ᵐ ω ∂P,
    audited n ω ≠ Finset.univ → rec n ω ∉ audited n ω
  condExp_indicator_rec_eq : ∀ n (i : I),
    P[(fun ω ↦ if audited n ω ≠ Finset.univ ∧ rec n ω = i then (1 : ℝ) else 0) | ℱ n] =ᵐ[P]
      fun ω ↦ if i ∉ audited n ω then
        pi n ω (pop.stratum i) / (remSize pop (audited n ω) (pop.stratum i) : ℝ)
      else 0

private lemma sm_div {Ω : Type*} {m : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : StronglyMeasurable[m] f) (hg : StronglyMeasurable[m] g) :
    StronglyMeasurable[m] (fun ω ↦ f ω / g ω) := by
  simpa only [div_eq_mul_inv] using hf.fun_mul hg.fun_inv₀

lemma IsAdaptiveAudit.measurableSet_mem_audited {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {pop : LabeledPopulation I L G}
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (h : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (i : I) :
    MeasurableSet[ℱ n] {ω | i ∈ audited n ω} := by
  induction n with
  | zero =>
    have heq : {ω | i ∈ audited 0 ω} = ∅ := by ext ω; simp [h.audited_zero]
    rw [heq]
    exact @MeasurableSet.empty _ (ℱ 0)
  | succ n ih =>
    have heq : {ω | i ∈ audited (n + 1) ω} = {ω | rec n ω = i} ∪ {ω | i ∈ audited n ω} := by
      ext ω; simp [h.audited_succ, Finset.mem_insert, eq_comm]
    rw [heq]
    exact (h.rec_measurable n i).union (ℱ.mono n.le_succ _ ih)

lemma IsAdaptiveAudit.measurableSet_audited_ne_univ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {pop : LabeledPopulation I L G}
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (h : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) :
    MeasurableSet[ℱ n] {ω | audited n ω ≠ Finset.univ} := by
  have heq : {ω | audited n ω ≠ Finset.univ} = ⋃ i : I, {ω | i ∈ audited n ω}ᶜ := by
    ext ω; simp [Finset.eq_univ_iff_forall]
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦ (h.measurableSet_mem_audited n i).compl

lemma IsAdaptiveAudit.stronglyMeasurable_remSize {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {pop : LabeledPopulation I L G}
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (h : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (g : G) :
    StronglyMeasurable[ℱ n] (fun ω ↦ (remSize pop (audited n ω) g : ℝ)) := by
  have heq : (fun ω ↦ (remSize pop (audited n ω) g : ℝ)) =
      fun ω ↦ ∑ i ∈ Finset.univ.filter (fun i : I ↦ pop.stratum i = g),
        {ω | i ∈ audited n ω}ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    simp only [remSize_def, remRecords_def, Finset.card_eq_sum_ones, Nat.cast_sum]
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hs : pop.stratum i = g <;> by_cases hmem : i ∈ audited n ω <;> simp [hs, hmem]
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    stronglyMeasurable_const.indicator (h.measurableSet_mem_audited n i).compl

lemma IsAdaptiveAudit.stronglyMeasurable_sum_audited {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {pop : LabeledPopulation I L G}
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (h : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) {f : Ω → I → ℝ}
    (hf : ∀ i : I, StronglyMeasurable[ℱ n] (fun ω ↦ f ω i)) :
    StronglyMeasurable[ℱ n] (fun ω ↦ ∑ i ∈ audited n ω, f ω i) := by
  have heq : (fun ω ↦ ∑ i ∈ audited n ω, f ω i) =
      fun ω ↦ ∑ i : I, {ω | i ∈ audited n ω}.indicator (fun ω ↦ f ω i) ω := by
    ext ω
    have hfilt : audited n ω = Finset.univ.filter (fun i ↦ i ∈ audited n ω) := by ext i; simp
    conv_lhs => rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hmem : i ∈ audited n ω <;> simp [hmem]
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    (hf i).indicator (h.measurableSet_mem_audited n i)

theorem IsAdaptiveAudit.audited_card_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {pop : LabeledPopulation I L G}
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (h : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (ω : Ω) :
    (audited n ω).card ≤ n := by
  induction n with
  | zero => simp [h.audited_zero]
  | succ n ih =>
    rw [h.audited_succ]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)

theorem IsAdaptiveAudit.ae_audited_card_eq_min {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {pop : LabeledPopulation I L G}
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (h : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) :
    ∀ᵐ ω ∂P, (audited n ω).card = min n (Fintype.card I) := by
  induction n with
  | zero =>
    exact Eventually.of_forall fun ω ↦ by simp [h.audited_zero]
  | succ n ih =>
    filter_upwards [ih, h.rec_notMem_audited n] with ω hcard hrec
    rw [h.audited_succ]
    by_cases huniv : audited n ω = Finset.univ
    · rw [huniv, Finset.insert_eq_self.mpr (Finset.mem_univ _), Finset.card_univ]
      rw [huniv, Finset.card_univ] at hcard
      have hle : Fintype.card I ≤ n := by omega
      omega
    · have hnot : rec n ω ∉ audited n ω := hrec huniv
      have hlt : (audited n ω).card < Fintype.card I := by
        exact (Finset.card_lt_iff_ne_univ (audited n ω)).mpr huniv
      rw [Finset.card_insert_of_notMem hnot, hcard]
      omega

theorem IsAdaptiveAudit.stronglyMeasurable_generalIpwObs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {pop : LabeledPopulation I L G}
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (h : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) {D : Ω → L → L → ℝ}
    (hD : ∀ r s, StronglyMeasurable[ℱ n] (fun ω ↦ D ω r s)) (v : I → L)
    {muHat : Ω → G → ℝ} (hmu : ∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ muHat ω g)) :
    StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ generalIpwObsAt pop (D ω) v (audited n ω) (muHat ω) (pi n ω) (rec n ω)) := by
  let coeff (i : I) (ω : Ω) : ℝ :=
    ((remSize pop (audited n ω) (pop.stratum i) : ℝ) /
        ((Fintype.card I : ℝ) * pi n ω (pop.stratum i))) *
      (D ω (pop.submitted i) (v i) - muHat ω (pop.stratum i))
  have hcoeff_m (i : I) : StronglyMeasurable[ℱ n] (coeff i) :=
    (sm_div (h.stronglyMeasurable_remSize n _)
      (stronglyMeasurable_const.fun_mul (h.pi_measurable n _))).fun_mul
      ((hD _ _).fun_sub (hmu _))
  have htheta_m : StronglyMeasurable[ℱ n] (fun ω ↦
      ((∑ i ∈ audited n ω, D ω (pop.submitted i) (v i)) +
        ∑ g : G, (remSize pop (audited n ω) g : ℝ) * muHat ω g) / (Fintype.card I : ℝ)) :=
    sm_div ((h.stronglyMeasurable_sum_audited n (fun i ↦ hD _ _)).fun_add
      (Finset.stronglyMeasurable_fun_sum _ fun g _ ↦
        (h.stronglyMeasurable_remSize n g).fun_mul (hmu g))) stronglyMeasurable_const
  have heq : (fun ω ↦ generalIpwObsAt pop (D ω) v (audited n ω) (muHat ω) (pi n ω) (rec n ω)) =
      fun ω ↦ ((∑ i ∈ audited n ω, D ω (pop.submitted i) (v i)) +
          ∑ g : G, (remSize pop (audited n ω) g : ℝ) * muHat ω g) / (Fintype.card I : ℝ) +
        ∑ i : I, {ω | rec n ω = i}.indicator (coeff i) ω := by
    ext ω
    rw [generalIpwObsAt_def, Finset.sum_eq_single (rec n ω)
      (fun i _ hi ↦ Set.indicator_of_notMem (by simp [hi.symm]) _)
      (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
    simp [coeff]
  rw [heq]
  exact (htheta_m.mono (ℱ.mono n.le_succ)).fun_add
    (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      ((hcoeff_m i).mono (ℱ.mono n.le_succ)).indicator (h.rec_measurable n i))

private lemma stronglyMeasurable_ind_rec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {pop : LabeledPopulation I L G}
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (i : I) :
    StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ if audited n ω ≠ Finset.univ ∧ rec n ω = i then (1 : ℝ) else 0) := by
  have heq : (fun ω ↦ if audited n ω ≠ Finset.univ ∧ rec n ω = i then (1 : ℝ) else 0) =
      ({ω | audited n ω ≠ Finset.univ} ∩ {ω | rec n ω = i}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; simp [Set.indicator_apply]
  rw [heq]
  exact stronglyMeasurable_const.indicator
    ((ℱ.mono n.le_succ _ (hAudit.measurableSet_audited_ne_univ n)).inter
      (hAudit.rec_measurable n i))

private lemma integrable_ind_rec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I}
    {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (i : I) :
    Integrable (fun ω ↦ if audited n ω ≠ Finset.univ ∧ rec n ω = i then (1 : ℝ) else 0) P :=
  Integrable.of_bound
    (((stronglyMeasurable_ind_rec hAudit n i).mono (ℱ.le (n + 1))).aestronglyMeasurable) 1
    (Eventually.of_forall fun ω ↦ by simp only [Real.norm_eq_abs]; split_ifs <;> norm_num)

/-- Monotone-truncation bound pulling an `ℱ n`-measurable nonnegative factor into the conditional
expectation under `P` without prior integrability assumptions on `X * h`. -/
private lemma lintegral_mul_le_of_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) [IsFiniteMeasure P] (n : ℕ)
    {X h : Ω → ℝ} (hX_int : Integrable X P) (hX_nn : ∀ ω, 0 ≤ X ω)
    (hh_m : StronglyMeasurable[ℱ n] h) (hh_nn : ∀ ω, 0 ≤ h ω) :
    ∫⁻ ω, ENNReal.ofReal (X ω * h ω) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (P[X | ℱ n] ω * h ω) ∂P := by
  let hk : ℕ → Ω → ℝ := fun k ↦ {ω | h ω ≤ (k : ℝ)}.indicator h
  have hk_m (k : ℕ) : StronglyMeasurable[ℱ n] (hk k) :=
    hh_m.indicator (measurableSet_le hh_m.measurable measurable_const)
  have hk_bdd (k : ℕ) (ω : Ω) : ‖hk k ω‖ ≤ (k : ℝ) := by
    by_cases hω : h ω ≤ (k : ℝ)
    · simp [hk, hω, Real.norm_eq_abs, abs_of_nonneg (hh_nn ω)]
    · simp [hk, hω]
  have hXhk_int (k : ℕ) : Integrable (fun ω ↦ X ω * hk k ω) P :=
    (hX_int.norm.const_mul (k : ℝ)).mono'
      (hX_int.aestronglyMeasurable.mul ((hk_m k).mono (ℱ.le n)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [norm_mul, mul_comm (k : ℝ)]
        exact mul_le_mul_of_nonneg_left (hk_bdd k ω) (norm_nonneg _))
  have hbound (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (X ω * hk k ω) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (P[X | ℱ n] ω * h ω) ∂P := by
    have hnn1 : 0 ≤ᵐ[P] fun ω ↦ X ω * hk k ω := Eventually.of_forall fun ω ↦
      mul_nonneg (hX_nn ω) (Set.indicator_nonneg (fun _ _ ↦ hh_nn _) _)
    have hcond_nn : 0 ≤ᵐ[P] P[X | ℱ n] := condExp_nonneg (Eventually.of_forall hX_nn)
    have hint_ce : Integrable (fun ω ↦ P[X | ℱ n] ω * hk k ω) P := by
      refine ((integrable_condExp (μ := P) (m := ℱ n) (f := X)).norm.const_mul (k : ℝ)).mono'
        ((integrable_condExp (μ := P) (m := ℱ n) (f := X)).aestronglyMeasurable.mul
          ((hk_m k).mono (ℱ.le n)).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [norm_mul, mul_comm (k : ℝ)]
      exact mul_le_mul_of_nonneg_left (hk_bdd k ω) (norm_nonneg _)
    have hnn2 : 0 ≤ᵐ[P] fun ω ↦ P[X | ℱ n] ω * hk k ω := by
      filter_upwards [hcond_nn] with ω hω
      exact mul_nonneg hω (Set.indicator_nonneg (fun _ _ ↦ hh_nn _) _)
    have heq_ce : ∫ ω, X ω * hk k ω ∂P = ∫ ω, P[X | ℱ n] ω * hk k ω ∂P := by
      rw [← integral_condExp (ℱ.le n) (f := fun ω ↦ X ω * hk k ω)]
      exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_right (hk_m k)
        (hXhk_int k) hX_int)
    rw [← ofReal_integral_eq_lintegral_ofReal (hXhk_int k) hnn1, heq_ce,
      ofReal_integral_eq_lintegral_ofReal hint_ce hnn2]
    refine lintegral_mono_ae ?_
    filter_upwards [hcond_nn] with ω hω
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hω)
    by_cases hle : h ω ≤ (k : ℝ)
    · simp [hk, hle]
    · simp [hk, hle, hh_nn ω]
  have hmeas_fun (k : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal (X ω * hk k ω)) P :=
    (hXhk_int k).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hmono : Monotone fun k ω ↦ ENNReal.ofReal (X ω * hk k ω) := by
    intro a b hab ω
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hX_nn ω))
    by_cases ha : h ω ≤ (a : ℝ)
    · have hb : h ω ≤ (b : ℝ) := ha.trans (Nat.cast_le.mpr hab)
      simp [hk, ha, hb]
    · have ha' : ω ∉ {ω | h ω ≤ (a : ℝ)} := ha
      simp only [hk, Set.indicator_of_notMem ha']
      exact Set.indicator_nonneg (fun _ _ ↦ hh_nn _) _
  have hsup : ∀ ω, ENNReal.ofReal (X ω * h ω) = ⨆ k : ℕ, ENNReal.ofReal (X ω * hk k ω) := by
    intro ω
    obtain ⟨k₀, hk₀⟩ := exists_nat_ge (h ω)
    refine le_antisymm ?_ (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (by by_cases ha : h ω ≤ (k : ℝ) <;> simp [hk, ha, hh_nn ω]) (hX_nn ω)))
    have heq : X ω * hk k₀ ω = X ω * h ω := by simp [hk, hk₀]
    exact heq ▸ le_iSup (fun k : ℕ ↦ ENNReal.ofReal (X ω * hk k ω)) k₀
  simp_rw [hsup]
  rw [lintegral_iSup' hmeas_fun (Eventually.of_forall fun ω k a hab ↦ hmono hab ω)]
  exact iSup_le hbound

private def indRec {Ω : Type*} (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I)
    (n : ℕ) (i : I) (ω : Ω) : ℝ :=
  if audited n ω ≠ Finset.univ ∧ rec n ω = i then 1 else 0

private noncomputable def predScoreEstGen (pop : LabeledPopulation I L G) (D : L → L → ℝ)
    (v : I → L) (A : Finset I) (muHat : G → ℝ) : ℝ :=
  ((∑ i ∈ A, D (pop.submitted i) (v i)) + ∑ g : G, (remSize pop A g : ℝ) * muHat g) /
    (Fintype.card I : ℝ)

private noncomputable def ipwTermCoeff (pop : LabeledPopulation I L G) (D : L → L → ℝ)
    (v : I → L) (A : Finset I) (muHat pi : G → ℝ) (i : I) : ℝ :=
  ((remSize pop A (pop.stratum i) : ℝ) / ((Fintype.card I : ℝ) * pi (pop.stratum i))) *
    (D (pop.submitted i) (v i) - muHat (pop.stratum i))

private lemma stronglyMeasurable_predScoreEstGen {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} (pop : LabeledPopulation I L G)
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ)
    {D : Ω → L → L → ℝ} (hD_m : ∀ r s, StronglyMeasurable[ℱ n] (fun ω ↦ D ω r s))
    (v : I → L) {muHat : Ω → G → ℝ} (hmu_m : ∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ muHat ω g)) :
    StronglyMeasurable[ℱ n] (fun ω ↦ predScoreEstGen pop (D ω) v (audited n ω) (muHat ω)) :=
  sm_div ((hAudit.stronglyMeasurable_sum_audited n (fun _ ↦ hD_m _ _)).fun_add
    (Finset.stronglyMeasurable_fun_sum _ fun g _ ↦
      (hAudit.stronglyMeasurable_remSize n g).fun_mul (hmu_m g))) stronglyMeasurable_const

private lemma integrable_predScoreEstGen {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (pop : LabeledPopulation I L G) {audited : ℕ → Ω → Finset I}
    {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ)
    {D : Ω → L → L → ℝ} (hD_m : ∀ r s, StronglyMeasurable[ℱ n] (fun ω ↦ D ω r s))
    {B : ℝ} (hB : ∀ᵐ ω ∂P, ∀ r s, |D ω r s| ≤ B) (v : I → L)
    {muHat : Ω → G → ℝ} (hmu_m : ∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ muHat ω g))
    {C : ℝ} (hC : ∀ᵐ ω ∂P, ∀ g, |muHat ω g| ≤ C) :
    Integrable (fun ω ↦ predScoreEstGen pop (D ω) v (audited n ω) (muHat ω)) P := by
  have hm := stronglyMeasurable_predScoreEstGen pop hAudit n hD_m v hmu_m
  refine Integrable.of_bound (hm.mono (ℱ.le n)).aestronglyMeasurable (max B 0 + max C 0) ?_
  filter_upwards [hB, hC] with ω hBω hCω
  exact abs_predScoreEst_gen_le pop (D ω) v (audited n ω) (muHat ω) hBω hCω

private lemma stronglyMeasurable_ipwTermCoeff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} (pop : LabeledPopulation I L G)
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ)
    {D : Ω → L → L → ℝ} (hD_m : ∀ r s, StronglyMeasurable[ℱ n] (fun ω ↦ D ω r s))
    (v : I → L) {muHat : Ω → G → ℝ} (hmu_m : ∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ muHat ω g))
    (i : I) :
    StronglyMeasurable[ℱ n]
      (fun ω ↦ ipwTermCoeff pop (D ω) v (audited n ω) (muHat ω) (pi n ω) i) :=
  (sm_div (hAudit.stronglyMeasurable_remSize n _)
    (stronglyMeasurable_const.fun_mul (hAudit.pi_measurable n _))).fun_mul
    ((hD_m _ _).fun_sub (hmu_m _))

private lemma integrable_indRec_mul_ipwTermCoeff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I}
    {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ)
    {D : Ω → L → L → ℝ} (hD_m : ∀ r s, StronglyMeasurable[ℱ n] (fun ω ↦ D ω r s))
    {B : ℝ} (hB : ∀ᵐ ω ∂P, ∀ r s, |D ω r s| ≤ B) (v : I → L)
    {muHat : Ω → G → ℝ} (hmu_m : ∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ muHat ω g))
    {C : ℝ} (hC : ∀ᵐ ω ∂P, ∀ g, |muHat ω g| ≤ C) (i : I) :
    Integrable (fun ω ↦
      indRec audited rec n i ω *
        ipwTermCoeff pop (D ω) v (audited n ω) (muHat ω) (pi n ω) i) P := by
  let X := indRec audited rec n i
  let coeff := fun ω ↦ ipwTermCoeff pop (D ω) v (audited n ω) (muHat ω) (pi n ω) i
  have hX_m : StronglyMeasurable[ℱ (n + 1)] X := stronglyMeasurable_ind_rec hAudit n i
  have hX_int : Integrable X P := integrable_ind_rec hAudit n i
  have hX_nn (ω : Ω) : 0 ≤ X ω := by dsimp only [X, indRec]; split_ifs <;> norm_num
  have hc_m : StronglyMeasurable[ℱ n] coeff :=
    stronglyMeasurable_ipwTermCoeff pop hAudit n hD_m v hmu_m i
  have hae_m : AEStronglyMeasurable (fun ω ↦ X ω * coeff ω) P :=
    (hX_m.mono (ℱ.le (n + 1))).aestronglyMeasurable.mul
      ((hc_m.mono (ℱ.le n)).aestronglyMeasurable)
  have hlin := lintegral_mul_le_of_condExp ℱ P n hX_int hX_nn hc_m.norm (fun ω ↦ norm_nonneg _)
  have hbound_ae : (fun ω ↦ ENNReal.ofReal (P[X | ℱ n] ω * ‖coeff ω‖)) ≤ᵐ[P]
      fun _ ↦ ENNReal.ofReal ((max B 0 + max C 0) / (Fintype.card I : ℝ)) := by
    filter_upwards [hAudit.condExp_indicator_rec_eq n i,
      hAudit.pi_pos_of_rem_pos n (pop.stratum i), hB, hC] with ω hce hpi hBω hCω
    have hX_eq : X = fun ω ↦ if audited n ω ≠ Finset.univ ∧ rec n ω = i then (1 : ℝ) else 0 :=
      rfl
    rw [hX_eq, hce]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hi : i ∈ audited n ω
    · simp only [hi, not_true_eq_false, ↓reduceIte, zero_mul]
      exact div_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) (Nat.cast_nonneg _)
    · have hrem_pos : 0 < remSize pop (audited n ω) (pop.stratum i) :=
        (remSize_pos_iff pop (audited n ω) (pop.stratum i)).mpr ⟨i, rfl, hi⟩
      have hpi_pos : 0 < pi n ω (pop.stratum i) := hpi hrem_pos
      have hrem_ne : (remSize pop (audited n ω) (pop.stratum i) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr hrem_pos.ne'
      have hN : (0 : ℝ) < Fintype.card I :=
        Nat.cast_pos.mpr (@Fintype.card_pos I _ pop.nonemptyRecords)
      have hrem_r_pos : (0 : ℝ) < remSize pop (audited n ω) (pop.stratum i) :=
        Nat.cast_pos.mpr hrem_pos
      simp only [hi, not_false_eq_true, ↓reduceIte, coeff, ipwTermCoeff, Real.norm_eq_abs, abs_mul,
        abs_div, abs_of_pos hrem_r_pos, abs_of_pos (mul_pos hN hpi_pos)]
      have hcancel : pi n ω (pop.stratum i) / (remSize pop (audited n ω) (pop.stratum i) : ℝ) *
          ((remSize pop (audited n ω) (pop.stratum i) : ℝ) /
            ((Fintype.card I : ℝ) * pi n ω (pop.stratum i))) =
          1 / (Fintype.card I : ℝ) := by
        field_simp [hrem_ne, hpi_pos.ne', hN.ne']
      rw [← mul_assoc, hcancel, one_div_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ hN.le
      exact (abs_sub _ _).trans (add_le_add ((hBω _ _).trans (le_max_left _ _))
        ((hCω _).trans (le_max_left _ _)))
  have hfin : (∫⁻ ω, ‖X ω * coeff ω‖ₑ ∂P) < ⊤ := by
    have heq_norm : (fun ω ↦ ‖X ω * coeff ω‖ₑ) =
        fun ω ↦ ENNReal.ofReal (X ω * ‖coeff ω‖) := by
      ext ω
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hX_nn ω), Real.norm_eq_abs]
    rw [heq_norm]
    refine hlin.trans_lt ((lintegral_mono_ae hbound_ae).trans_lt ?_)
    simp [measure_univ]
  exact ⟨hae_m, hfin⟩

private lemma generalIpwObsAt_eq_add_sum_indRec {Ω : Type*} (pop : LabeledPopulation I L G)
    (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I) (pi : ℕ → Ω → G → ℝ) (n : ℕ)
    (D : Ω → L → L → ℝ) (v : I → L) (muHat : Ω → G → ℝ) :
    (fun ω ↦ generalIpwObsAt pop (D ω) v (audited n ω) (muHat ω) (pi n ω) (rec n ω)) =
      fun ω ↦ predScoreEstGen pop (D ω) v (audited n ω) (muHat ω) +
        ∑ i : I, indRec audited rec n i ω *
          ipwTermCoeff pop (D ω) v (audited n ω) (muHat ω) (pi n ω) i := by
  ext ω
  rw [generalIpwObsAt_def]
  by_cases huniv : audited n ω = Finset.univ
  · simp [predScoreEstGen, indRec, huniv]
  · simp only [predScoreEstGen, indRec, ipwTermCoeff]
    congr 1
    rw [Finset.sum_eq_single (rec n ω)
      (fun i _ hi ↦ by simp [hi.symm]) (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    simp [huniv]

private lemma ae_condExp_indRec_and_pi_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I}
    {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ i : I,
      P[indRec audited rec n i | ℱ n] ω = (if i ∉ audited n ω then
        pi n ω (pop.stratum i) / (remSize pop (audited n ω) (pop.stratum i) : ℝ) else 0) ∧
      (0 < remSize pop (audited n ω) (pop.stratum i) → 0 < pi n ω (pop.stratum i)) := by
  rw [ae_all_iff]
  intro i
  filter_upwards [hAudit.condExp_indicator_rec_eq n i,
    hAudit.pi_pos_of_rem_pos n (pop.stratum i)] with ω h1 h2
  exact ⟨h1, h2⟩

/-- Integrability of `generalIpwObsAt` under `IsAdaptiveAudit` with predictable bounded `D` and
`muHat`, without any integrability assumption on `1 / π`. -/
theorem generalIpwObs_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I}
    {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ)
    {D : Ω → L → L → ℝ} (hD_m : ∀ r s, StronglyMeasurable[ℱ n] (fun ω ↦ D ω r s))
    (hD_bdd : ∃ B : ℝ, ∀ᵐ ω ∂P, ∀ r s, |D ω r s| ≤ B) (v : I → L)
    {muHat : Ω → G → ℝ} (hmu_m : ∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ muHat ω g))
    (hmu_bdd : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g, |muHat ω g| ≤ C) :
    Integrable
      (fun ω ↦ generalIpwObsAt pop (D ω) v (audited n ω) (muHat ω) (pi n ω) (rec n ω)) P := by
  obtain ⟨B, hB⟩ := hD_bdd
  obtain ⟨C, hC⟩ := hmu_bdd
  rw [generalIpwObsAt_eq_add_sum_indRec]
  exact (integrable_predScoreEstGen pop hAudit n hD_m hB v hmu_m hC).add
    (integrable_finsetSum _ fun i _ ↦
      integrable_indRec_mul_ipwTermCoeff hAudit n hD_m hB v hmu_m hC i)

/-- **General conditional expectation for predictable IPW observations (`lem:unbiased` &
`ent:lem:obs`)**: for any predictable bounded contribution matrix `D` and predictable bounded
stratum baselines `muHat`, `E[Y_t | ℱ_{t-1}] = linearScore pop D v` almost surely. -/
theorem generalIpwObs_condExp_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I}
    {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ)
    {D : Ω → L → L → ℝ} (hD_m : ∀ r s, StronglyMeasurable[ℱ n] (fun ω ↦ D ω r s))
    (hD_bdd : ∃ B : ℝ, ∀ᵐ ω ∂P, ∀ r s, |D ω r s| ≤ B) (v : I → L)
    {muHat : Ω → G → ℝ} (hmu_m : ∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ muHat ω g))
    (hmu_bdd : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g, |muHat ω g| ≤ C) :
    P[(fun ω ↦ generalIpwObsAt pop (D ω) v (audited n ω) (muHat ω) (pi n ω) (rec n ω)) | ℱ n] =ᵐ[P]
      fun ω ↦ linearScore pop (D ω) v := by
  obtain ⟨B, hB⟩ := hD_bdd
  obtain ⟨C, hC⟩ := hmu_bdd
  let θ_hat : Ω → ℝ := fun ω ↦ predScoreEstGen pop (D ω) v (audited n ω) (muHat ω)
  let X := indRec audited rec n
  let coeff (i : I) (ω : Ω) : ℝ :=
    ipwTermCoeff pop (D ω) v (audited n ω) (muHat ω) (pi n ω) i
  have hθ_m : StronglyMeasurable[ℱ n] θ_hat :=
    stronglyMeasurable_predScoreEstGen pop hAudit n hD_m v hmu_m
  have hθ_int : Integrable θ_hat P :=
    integrable_predScoreEstGen pop hAudit n hD_m hB v hmu_m hC
  have hX_int (i : I) : Integrable (X i) P := integrable_ind_rec hAudit n i
  have hc_m (i : I) : StronglyMeasurable[ℱ n] (coeff i) :=
    stronglyMeasurable_ipwTermCoeff pop hAudit n hD_m v hmu_m i
  have hterm_int (i : I) : Integrable (fun ω ↦ X i ω * coeff i ω) P :=
    integrable_indRec_mul_ipwTermCoeff hAudit n hD_m hB v hmu_m hC i
  have hsum_ce : P[(fun ω ↦ ∑ i : I, X i ω * coeff i ω) | ℱ n] =ᵐ[P]
      fun ω ↦ ∑ i : I, P[X i | ℱ n] ω * coeff i ω := by
    have h1 := condExp_finsetSum (fun i (_ : i ∈ (Finset.univ : Finset I)) ↦ hterm_int i) (ℱ n)
    have hae : ∀ᵐ ω ∂P, ∀ i : I,
        P[(fun ω ↦ X i ω * coeff i ω) | ℱ n] ω = P[X i | ℱ n] ω * coeff i ω :=
      ae_all_iff.mpr fun i ↦
        condExp_mul_of_stronglyMeasurable_right (hc_m i) (hterm_int i) (hX_int i)
    filter_upwards [h1, hae] with ω h1ω haeω
    have hfn : (fun ω ↦ ∑ i : I, X i ω * coeff i ω) =
        ∑ i : I, fun ω ↦ X i ω * coeff i ω :=
      funext fun ω ↦ (Finset.sum_apply ω Finset.univ (fun i ω ↦ X i ω * coeff i ω)).symm
    rw [hfn, h1ω, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ haeω i
  have hall_ce : P[(fun ω ↦ θ_hat ω + ∑ i : I, X i ω * coeff i ω) | ℱ n] =ᵐ[P]
      fun ω ↦ θ_hat ω + ∑ i : I, P[X i | ℱ n] ω * coeff i ω := by
    have h1 := condExp_add hθ_int
      (integrable_finsetSum (Finset.univ : Finset I) fun i _ ↦ hterm_int i) (ℱ n)
    have hθ_ce := condExp_of_stronglyMeasurable (ℱ.le n) hθ_m hθ_int
    filter_upwards [h1, hsum_ce] with ω hadd hsum
    rw [show (fun ω ↦ θ_hat ω + ∑ i : I, X i ω * coeff i ω) =
        θ_hat + (fun ω ↦ ∑ i : I, X i ω * coeff i ω) from rfl, hadd, Pi.add_apply, hθ_ce,
      hsum]
  rw [generalIpwObsAt_eq_add_sum_indRec]
  refine hall_ce.trans ?_
  filter_upwards [ae_condExp_indRec_and_pi_pos hAudit n] with ω hω
  have hN : (Fintype.card I : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (@Fintype.card_pos I _ pop.nonemptyRecords).ne'
  have hterm_eval : ∑ i : I, P[X i | ℱ n] ω * coeff i ω =
      (∑ i ∈ Finset.univ \ audited n ω,
        (D ω (pop.submitted i) (v i) - muHat ω (pop.stratum i))) / (Fintype.card I : ℝ) := by
    rw [Finset.sum_div]
    calc ∑ i : I, P[X i | ℱ n] ω * coeff i ω
        = ∑ i : I, if i ∈ Finset.univ \ audited n ω then
            (D ω (pop.submitted i) (v i) - muHat ω (pop.stratum i)) / (Fintype.card I : ℝ)
          else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          obtain ⟨hce, hpi⟩ := hω i
          rw [hce]
          by_cases hi : i ∈ audited n ω
          · simp [hi]
          · have hrem_pos : 0 < remSize pop (audited n ω) (pop.stratum i) :=
              (remSize_pos_iff pop (audited n ω) (pop.stratum i)).mpr ⟨i, rfl, hi⟩
            have hpi_pos : 0 < pi n ω (pop.stratum i) := hpi hrem_pos
            have hrem_ne : (remSize pop (audited n ω) (pop.stratum i) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr hrem_pos.ne'
            simp only [hi, not_false_eq_true, ↓reduceIte, Finset.mem_sdiff, Finset.mem_univ,
              true_and, coeff, ipwTermCoeff]
            field_simp [hrem_ne, hpi_pos.ne', hN]
      _ = ∑ i ∈ Finset.univ \ audited n ω,
            (D ω (pop.submitted i) (v i) - muHat ω (pop.stratum i)) / (Fintype.card I : ℝ) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hmu_group : ∑ i ∈ Finset.univ \ audited n ω, muHat ω (pop.stratum i) =
      ∑ g : G, (remSize pop (audited n ω) g : ℝ) * muHat ω g := by
    rw [← sum_remRecords_stratum pop (audited n ω)]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hconst : ∀ i ∈ remRecords pop (audited n ω) g,
        muHat ω (pop.stratum i) = muHat ω g := fun i hi ↦ by
      rw [((mem_remRecords_iff pop (audited n ω) g i).mp hi).1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← remSize_def]
  rw [hterm_eval, Finset.sum_sub_distrib, hmu_group]
  simp only [θ_hat, predScoreEstGen, linearScore_def]
  have hsplit : ∑ i ∈ audited n ω, D ω (pop.submitted i) (v i) +
      ∑ i ∈ Finset.univ \ audited n ω, D ω (pop.submitted i) (v i) =
      ∑ i : I, D ω (pop.submitted i) (v i) := by
    rw [add_comm]
    exact Finset.sum_sdiff (Finset.subset_univ _)
  field_simp [hN]
  linarith

/-- **Lemma `lem:unbiased` (Part 1: Unbiasedness)** (`sections/auditing_linear.tex`):
for any predictable distributions `q_{g,t}` bounded in `L¹` (in particular, `q_{g,t} ∈ Δ^{L-1}`),
the IPW observation `Z_t` is integrable and satisfies `E[Z_t | ℱ_{t-1}] = θ⋆` almost surely for
every labeling `v : I → L`. -/
theorem ipwObs_condExp_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I}
    {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ)
    (D : L → L → ℝ) (v : I → L) {q : Ω → G → L → ℝ}
    (hq_m : ∀ g s, StronglyMeasurable[ℱ n] (fun ω ↦ q ω g s))
    (hq_bdd : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q ω g s| ≤ C) :
    P[(fun ω ↦ ipwObsAt pop D v (audited n ω) (q ω) (pi n ω) (rec n ω)) | ℱ n] =ᵐ[P]
      fun _ ↦ linearScore pop D v := by
  obtain ⟨hD_bdd, hmu_bdd⟩ := predStratumMean_bdd pop D hq_bdd
  exact generalIpwObs_condExp_eq hAudit n (D := fun _ r s ↦ D r s)
    (fun _ _ ↦ stronglyMeasurable_const) hD_bdd v
    (stronglyMeasurable_predStratumMean pop D n hq_m) hmu_bdd

theorem ipwObs_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I}
    {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ)
    (D : L → L → ℝ) (v : I → L) {q : Ω → G → L → ℝ}
    (hq_m : ∀ g s, StronglyMeasurable[ℱ n] (fun ω ↦ q ω g s))
    (hq_bdd : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q ω g s| ≤ C) :
    Integrable (fun ω ↦ ipwObsAt pop D v (audited n ω) (q ω) (pi n ω) (rec n ω)) P := by
  obtain ⟨hD_bdd, hmu_bdd⟩ := predStratumMean_bdd pop D hq_bdd
  exact generalIpwObs_integrable hAudit n (D := fun _ r s ↦ D r s)
    (fun _ _ ↦ stronglyMeasurable_const) hD_bdd v
    (stronglyMeasurable_predStratumMean pop D n hq_m) hmu_bdd

/-- Whenever `1 / π_{g,t}` is uniformly bounded on `{0 < M_{g,t}}` (for instance under any positive
SRS exploration floor), the IPW observation `Z_t` belongs to `L²(P)`. -/
theorem ipwObs_memLp_two_of_inv_pi_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I}
    {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ)
    (D : L → L → ℝ) (v : I → L) {q : Ω → G → L → ℝ}
    (hq_m : ∀ g s, StronglyMeasurable[ℱ n] (fun ω ↦ q ω g s))
    (hq_bdd : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q ω g s| ≤ C)
    {M : ℝ} (hpi_bdd : ∀ᵐ ω ∂P, ∀ g, 0 < remSize pop (audited n ω) g →
      (remSize pop (audited n ω) g : ℝ) / pi n ω g ≤ M) :
    MemLp (fun ω ↦ ipwObsAt pop D v (audited n ω) (q ω) (pi n ω) (rec n ω)) 2 P := by
  have : Nonempty L := pop.nonemptyLabels
  obtain ⟨C, hC⟩ := hq_bdd
  obtain ⟨B, hB0, hB⟩ := matrix_abs_bound D
  have hmu_m : ∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ predStratumMean pop D (q ω) g) :=
    stronglyMeasurable_predStratumMean pop D n hq_m
  have hZ_m : StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ ipwObsAt pop D v (audited n ω) (q ω) (pi n ω) (rec n ω)) :=
    hAudit.stronglyMeasurable_generalIpwObs n (D := fun _ r s ↦ D r s)
      (fun _ _ ↦ stronglyMeasurable_const) v hmu_m
  let C₀ := (Fintype.card L : ℝ) * B * max C 0
  let R := (max B 0 + max C₀ 0) + (max M 0 / (Fintype.card I : ℝ)) * (B + C₀)
  refine MemLp.of_bound ((hZ_m.mono (ℱ.le (n + 1))).aestronglyMeasurable) R ?_
  have hpi_all := ae_all_iff.mpr (hAudit.pi_pos_of_rem_pos n)
  filter_upwards [hC, hpi_bdd, hpi_all] with ω hCω hMω hpi_pos
  have hN : (0 : ℝ) < Fintype.card I :=
    Nat.cast_pos.mpr (@Fintype.card_pos I _ pop.nonemptyRecords)
  have hmu_bd (g : G) : |predStratumMean pop D (q ω) g| ≤ C₀ :=
    abs_predStratumMean_le pop D hB0 hB (q ω) hCω g
  have hθ_bd : |predScoreEst pop D v (audited n ω) (q ω)| ≤ max B 0 + max C₀ 0 := by
    rw [predScoreEst_def]
    exact abs_predScoreEst_gen_le pop D v (audited n ω) (predStratumMean pop D (q ω)) hB hmu_bd
  have hcorr_bd : |((remSize pop (audited n ω) (pop.stratum (rec n ω)) : ℝ) /
        ((Fintype.card I : ℝ) * pi n ω (pop.stratum (rec n ω)))) *
      (D (pop.submitted (rec n ω)) (v (rec n ω)) -
        predStratumMean pop D (q ω) (pop.stratum (rec n ω)))| ≤
      (max M 0 / (Fintype.card I : ℝ)) * (B + C₀) := by
    rw [abs_mul]
    have hdiff : |D (pop.submitted (rec n ω)) (v (rec n ω)) -
        predStratumMean pop D (q ω) (pop.stratum (rec n ω))| ≤ B + C₀ :=
      (abs_sub _ _).trans (add_le_add (hB _ _) (hmu_bd _))
    have hwt : |(remSize pop (audited n ω) (pop.stratum (rec n ω)) : ℝ) /
        ((Fintype.card I : ℝ) * pi n ω (pop.stratum (rec n ω)))| ≤
        max M 0 / (Fintype.card I : ℝ) := by
      by_cases hrem : remSize pop (audited n ω) (pop.stratum (rec n ω)) = 0
      · simp only [hrem, Nat.cast_zero, zero_div, abs_zero]
        exact div_nonneg (le_max_right _ _) hN.le
      · have hrem_pos : 0 < remSize pop (audited n ω) (pop.stratum (rec n ω)) :=
          Nat.pos_of_ne_zero hrem
        have hpi := hpi_pos (pop.stratum (rec n ω)) hrem_pos
        rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_pos hN hpi).le),
          show (remSize pop (audited n ω) (pop.stratum (rec n ω)) : ℝ) /
            ((Fintype.card I : ℝ) * pi n ω (pop.stratum (rec n ω))) =
            ((remSize pop (audited n ω) (pop.stratum (rec n ω)) : ℝ) /
              pi n ω (pop.stratum (rec n ω))) / (Fintype.card I : ℝ) by ring]
        exact div_le_div_of_nonneg_right
          ((hMω _ hrem_pos).trans (le_max_left _ _)) hN.le
    exact mul_le_mul hwt hdiff (abs_nonneg _) (div_nonneg (le_max_right _ _) hN.le)
  rw [Real.norm_eq_abs, ipwObsAt_def]
  exact (abs_add_le _ _).trans (add_le_add hθ_bd hcorr_bd)

/-- **Lemma `lem:unbiased` (Part 2: Conditional variance `eq:varZ`)**
(`sections/auditing_linear.tex`):
when `Z_t ∈ L²(P)`,
`Var(Z_t | ℱ_{t-1}) =`
`N⁻² [ ∑_g (M_{g,t}² / π_{g,t})(σ²_{g,t} + b²_{g,t}) - (∑_g M_{g,t} b_{g,t})² ]`
almost surely. -/
theorem ipwObs_condVar_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I}
    {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ)
    (D : L → L → ℝ) (v : I → L) {q : Ω → G → L → ℝ}
    (hq_m : ∀ g s, StronglyMeasurable[ℱ n] (fun ω ↦ q ω g s))
    (hq_bdd : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q ω g s| ≤ C)
    (hZ2 : MemLp (fun ω ↦ ipwObsAt pop D v (audited n ω) (q ω) (pi n ω) (rec n ω)) 2 P) :
    Var[(fun ω ↦ ipwObsAt pop D v (audited n ω) (q ω) (pi n ω) (rec n ω)); P | ℱ n] =ᵐ[P]
      fun ω ↦
        (1 / (Fintype.card I : ℝ) ^ 2) *
          (∑ g : G,
            ((remSize pop (audited n ω) g : ℝ) ^ 2 / pi n ω g) *
              (remVar pop D v (audited n ω) g +
                predStratumError pop D v (audited n ω) (q ω) g ^ 2) -
            (∑ g : G,
              (remSize pop (audited n ω) g : ℝ) *
                predStratumError pop D v (audited n ω) (q ω) g) ^ 2) := by
  have : Nonempty L := pop.nonemptyLabels
  obtain ⟨C, hC⟩ := hq_bdd
  obtain ⟨B, hB0, hB⟩ := matrix_abs_bound D
  let C₀ := (Fintype.card L : ℝ) * B * max C 0
  let Z : Ω → ℝ := fun ω ↦ ipwObsAt pop D v (audited n ω) (q ω) (pi n ω) (rec n ω)
  let θ_hat : Ω → ℝ := fun ω ↦ predScoreEst pop D v (audited n ω) (q ω)
  let θstar : ℝ := linearScore pop D v
  have hmu_m : ∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ predStratumMean pop D (q ω) g) :=
    stronglyMeasurable_predStratumMean pop D n hq_m
  have hθ_m : StronglyMeasurable[ℱ n] θ_hat :=
    stronglyMeasurable_predScoreEstGen pop hAudit n (D := fun _ r s ↦ D r s)
      (fun _ _ ↦ stronglyMeasurable_const) v hmu_m
  have hθ_memLp : MemLp θ_hat 2 P := by
    refine MemLp.of_bound (hθ_m.mono (ℱ.le n)).aestronglyMeasurable (max B 0 + max C₀ 0) ?_
    filter_upwards [hC] with ω hCω
    have hmu_bd (g : G) : |predStratumMean pop D (q ω) g| ≤ C₀ :=
      abs_predStratumMean_le pop D hB0 hB (q ω) hCω g
    rw [Real.norm_eq_abs]
    exact abs_predScoreEst_gen_le pop D v (audited n ω) (predStratumMean pop D (q ω)) hB hmu_bd
  let corr : Ω → ℝ := fun ω ↦ Z ω - θ_hat ω
  have hcorr_memLp : MemLp corr 2 P := hZ2.sub hθ_memLp
  have hcorr_sq_int : Integrable (fun ω ↦ corr ω ^ 2) P := hcorr_memLp.integrable_sq
  have hceZ : P[Z | ℱ n] =ᵐ[P] fun _ ↦ θstar := ipwObs_condExp_eq hAudit n D v hq_m ⟨C, hC⟩
  have hvar_eq : Var[Z; P | ℱ n] =ᵐ[P] P[fun ω ↦ (Z ω - θ_hat ω) ^ 2 | ℱ n] -
      (fun ω ↦ (θstar - θ_hat ω) ^ 2) := by
    have hce_c : P[corr | ℱ n] =ᵐ[P] fun ω ↦ θstar - θ_hat ω := by
      have hθ_ce := condExp_of_stronglyMeasurable (ℱ.le n) hθ_m (hθ_memLp.integrable one_le_two)
      filter_upwards [condExp_sub (hZ2.integrable one_le_two)
        (hθ_memLp.integrable one_le_two) (ℱ n), hceZ] with ω h1 h2
      rw [show corr = Z - θ_hat from funext fun _ ↦ (Pi.sub_apply _ _ _).symm, h1,
        Pi.sub_apply, h2, hθ_ce]
    have hZ_var : Var[Z; P | ℱ n] =ᵐ[P] Var[corr; P | ℱ n] := by
      have h1 := condVar_ae_eq_condExp_sq_sub_sq_condExp (ℱ.le n) hZ2
      have h2 := condVar_ae_eq_condExp_sq_sub_sq_condExp (ℱ.le n) hcorr_memLp
      have hsq_exp : (Z ^ 2 : Ω → ℝ) =
          (fun ω ↦ corr ω ^ 2) + ((fun ω ↦ 2 * θ_hat ω * corr ω) + (fun ω ↦ θ_hat ω ^ 2)) := by
        ext ω
        simp only [Pi.pow_apply, Pi.add_apply, corr]
        ring
      have hint1 : Integrable (fun ω ↦ corr ω ^ 2) P := hcorr_sq_int
      have hint2 : Integrable (fun ω ↦ 2 * θ_hat ω * corr ω) P := by
        have hmul : Integrable (fun ω ↦ θ_hat ω * corr ω) P :=
          hθ_memLp.integrable_mul hcorr_memLp
        simpa [mul_assoc] using hmul.const_mul 2
      have hint3 : Integrable (fun ω ↦ θ_hat ω ^ 2) P := hθ_memLp.integrable_sq
      have hce_mul : P[(fun ω ↦ 2 * θ_hat ω * corr ω) | ℱ n] =ᵐ[P]
          fun ω ↦ 2 * θ_hat ω * (θstar - θ_hat ω) := by
        have heq1 : (fun ω ↦ 2 * θ_hat ω * corr ω) = fun ω ↦ (2 * θ_hat ω) * corr ω := rfl
        rw [heq1]
        refine (condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_const.fun_mul hθ_m)
          hint2 (hcorr_memLp.integrable one_le_two)).trans ?_
        filter_upwards [hce_c] with ω hω
        simp [hω]
      have hce_sq_eq := condExp_add hint1 (hint2.add hint3) (ℱ n)
      have hce_sq2 := condExp_add hint2 hint3 (ℱ n)
      have hce_θ2 := condExp_of_stronglyMeasurable (ℱ.le n) (hθ_m.fun_pow 2) hint3
      have hcorr2_eq : (corr ^ 2 : Ω → ℝ) = fun ω ↦ corr ω ^ 2 :=
        funext fun ω ↦ Pi.pow_apply corr 2 ω
      filter_upwards [h1, h2, hceZ, hce_c, hce_sq_eq, hce_sq2, hce_mul]
        with ω h1ω h2ω hZω hcω hadd1 hadd2 hmulω
      rw [h1ω, h2ω, Pi.sub_apply, Pi.sub_apply, Pi.pow_apply, Pi.pow_apply]
      have hlhs : P[Z ^ 2 | ℱ n] ω = P[corr ^ 2 | ℱ n] ω +
          (2 * θ_hat ω * (θstar - θ_hat ω) + θ_hat ω ^ 2) := by
        rw [hsq_exp, hadd1, Pi.add_apply, hadd2, Pi.add_apply, hmulω, hce_θ2, ← hcorr2_eq]
      rw [hlhs, hZω, hcω]
      ring
    filter_upwards [hZ_var, condVar_ae_eq_condExp_sq_sub_sq_condExp (ℱ.le n) hcorr_memLp,
      hce_c] with ω hv1 hv2 hcω
    rw [hv1, hv2, Pi.sub_apply, Pi.pow_apply, hcω]
    rfl
  let X := indRec audited rec n
  let coeff (i : I) (ω : Ω) : ℝ :=
    ipwTermCoeff pop D v (audited n ω) (predStratumMean pop D (q ω)) (pi n ω) i
  have hc_m (i : I) : StronglyMeasurable[ℱ n] (coeff i) :=
    stronglyMeasurable_ipwTermCoeff pop hAudit n (fun _ _ ↦ stronglyMeasurable_const) v hmu_m i
  have hX_int (i : I) : Integrable (X i) P := integrable_ind_rec hAudit n i
  have hcorr_sq_eq : (fun ω ↦ corr ω ^ 2) = fun ω ↦ ∑ i : I, X i ω * coeff i ω ^ 2 := by
    ext ω
    by_cases huniv : audited n ω = Finset.univ
    · simp [corr, Z, θ_hat, ipwObsAt_def, X, indRec, huniv]
    · have h1 : corr ω = coeff (rec n ω) ω := by
        simp [corr, Z, θ_hat, ipwObsAt_def, coeff, ipwTermCoeff]
      rw [h1, Finset.sum_eq_single (rec n ω)
        (fun i _ hi ↦ by simp [X, indRec, hi.symm]) (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
      simp [X, indRec, huniv]
  have hterm_sq_int (i : I) : Integrable (fun ω ↦ X i ω * coeff i ω ^ 2) P := by
    have hX_m : StronglyMeasurable[ℱ (n + 1)] (X i) := stronglyMeasurable_ind_rec hAudit n i
    refine hcorr_sq_int.mono'
      ((hX_m.mono (ℱ.le (n + 1))).aestronglyMeasurable.mul
        (((hc_m i).fun_pow 2).mono (ℱ.le n)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    have hterm_nn : 0 ≤ X i ω * coeff i ω ^ 2 := by
      dsimp only [X, indRec]; split_ifs <;> simp [sq_nonneg]
    rw [Real.norm_eq_abs, abs_of_nonneg hterm_nn, congr_fun hcorr_sq_eq ω]
    exact Finset.single_le_sum (f := fun j ↦ X j ω * coeff j ω ^ 2)
      (fun j _ ↦ by dsimp only [X, indRec]; split_ifs <;> simp [sq_nonneg]) (Finset.mem_univ i)
  have hce_sq : P[(fun ω ↦ corr ω ^ 2) | ℱ n] =ᵐ[P]
      fun ω ↦ ∑ i : I, P[X i | ℱ n] ω * coeff i ω ^ 2 := by
    rw [hcorr_sq_eq]
    have h1 := condExp_finsetSum (fun i (_ : i ∈ (Finset.univ : Finset I)) ↦ hterm_sq_int i) (ℱ n)
    have hae : ∀ᵐ ω ∂P, ∀ i : I,
        P[(fun ω ↦ X i ω * coeff i ω ^ 2) | ℱ n] ω = P[X i | ℱ n] ω * coeff i ω ^ 2 :=
      ae_all_iff.mpr fun i ↦
        condExp_mul_of_stronglyMeasurable_right ((hc_m i).fun_pow 2) (hterm_sq_int i) (hX_int i)
    filter_upwards [h1, hae] with ω h1ω haeω
    rw [show (fun ω ↦ ∑ i : I, X i ω * coeff i ω ^ 2) =
        ∑ i : I, fun ω ↦ X i ω * coeff i ω ^ 2 from
        funext fun ω ↦ (Finset.sum_apply ω Finset.univ (fun i ω ↦ X i ω * coeff i ω ^ 2)).symm,
      h1ω, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ haeω i
  filter_upwards [hvar_eq, hce_sq, ae_condExp_indRec_and_pi_pos hAudit n] with ω hv hsq hω
  rw [hv, Pi.sub_apply, show (fun ω ↦ (Z ω - θ_hat ω) ^ 2) = fun ω ↦ corr ω ^ 2 from rfl, hsq]
  have hN : (Fintype.card I : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (@Fintype.card_pos I _ pop.nonemptyRecords).ne'
  have hθ_diff : θstar - θ_hat ω =
      (∑ g : G, (remSize pop (audited n ω) g : ℝ) *
        predStratumError pop D v (audited n ω) (q ω) g) / (Fintype.card I : ℝ) := by
    have hsplit := linearScore_split pop D v (audited n ω)
    rw [eq_div_iff hN, mul_comm (θstar - θ_hat ω)]
    have h1 : (Fintype.card I : ℝ) * (θstar - θ_hat ω) =
        (Fintype.card I : ℝ) * θstar - (Fintype.card I : ℝ) * θ_hat ω := by ring
    rw [h1, hsplit]
    simp only [θ_hat, predScoreEst_def, mul_div_cancel₀ _ hN, predStratumError_def]
    have hdiff : (∑ i ∈ audited n ω, D (pop.submitted i) (v i) +
          ∑ g : G, (remSize pop (audited n ω) g : ℝ) * remMean pop D v (audited n ω) g) -
        (∑ i ∈ audited n ω, D (pop.submitted i) (v i) +
          ∑ g : G, (remSize pop (audited n ω) g : ℝ) * predStratumMean pop D (q ω) g) =
        ∑ g : G, (remSize pop (audited n ω) g : ℝ) *
          (remMean pop D v (audited n ω) g - predStratumMean pop D (q ω) g) := by
      simp [mul_sub, Finset.sum_sub_distrib]
    exact hdiff
  have h2nd : ∑ i : I, P[X i | ℱ n] ω * coeff i ω ^ 2 =
      (1 / (Fintype.card I : ℝ) ^ 2) * ∑ g : G,
        ((remSize pop (audited n ω) g : ℝ) ^ 2 / pi n ω g) *
          (remVar pop D v (audited n ω) g +
            predStratumError pop D v (audited n ω) (q ω) g ^ 2) := by
    have hsum_i : ∑ i : I, P[X i | ℱ n] ω * coeff i ω ^ 2 =
        ∑ i ∈ Finset.univ \ audited n ω,
          ((remSize pop (audited n ω) (pop.stratum i) : ℝ) /
            ((Fintype.card I : ℝ) ^ 2 * pi n ω (pop.stratum i))) *
            (D (pop.submitted i) (v i) - predStratumMean pop D (q ω) (pop.stratum i)) ^ 2 := by
      have hite : ∑ i : I, P[X i | ℱ n] ω * coeff i ω ^ 2 =
          ∑ i : I, if i ∈ Finset.univ \ audited n ω then
            ((remSize pop (audited n ω) (pop.stratum i) : ℝ) /
              ((Fintype.card I : ℝ) ^ 2 * pi n ω (pop.stratum i))) *
              (D (pop.submitted i) (v i) - predStratumMean pop D (q ω) (pop.stratum i)) ^ 2
          else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        obtain ⟨hce, hpi⟩ := hω i
        rw [hce]
        by_cases hi : i ∈ audited n ω
        · simp [hi]
        · have hrem_pos : 0 < remSize pop (audited n ω) (pop.stratum i) :=
            (remSize_pos_iff pop (audited n ω) (pop.stratum i)).mpr ⟨i, rfl, hi⟩
          have hpi_pos : 0 < pi n ω (pop.stratum i) := hpi hrem_pos
          have hrem_ne : (remSize pop (audited n ω) (pop.stratum i) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr hrem_pos.ne'
          simp only [hi, not_false_eq_true, ↓reduceIte, Finset.mem_sdiff, Finset.mem_univ,
            true_and, coeff, ipwTermCoeff]
          field_simp [hrem_ne, hpi_pos.ne', hN]
      rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsum_i, ← sum_remRecords_stratum pop (audited n ω), Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hfactor : ∑ i ∈ remRecords pop (audited n ω) g,
        ((remSize pop (audited n ω) (pop.stratum i) : ℝ) /
          ((Fintype.card I : ℝ) ^ 2 * pi n ω (pop.stratum i))) *
          (D (pop.submitted i) (v i) - predStratumMean pop D (q ω) (pop.stratum i)) ^ 2 =
        ((remSize pop (audited n ω) g : ℝ) / ((Fintype.card I : ℝ) ^ 2 * pi n ω g)) *
          ∑ i ∈ remRecords pop (audited n ω) g,
            (D (pop.submitted i) (v i) - predStratumMean pop D (q ω) g) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [((mem_remRecords_iff pop (audited n ω) g i).mp hi).1]
    rw [hfactor, sum_remRecords_sq_sub, ← predStratumError_def]
    by_cases h0 : remSize pop (audited n ω) g = 0
    · simp [h0]
    · have hrem_pos : 0 < remSize pop (audited n ω) g := Nat.pos_of_ne_zero h0
      obtain ⟨i, hi_eq, _⟩ := (remSize_pos_iff pop (audited n ω) g).mp hrem_pos
      have hpi_g : 0 < pi n ω g := hi_eq ▸ (hω i).2 (hi_eq.symm ▸ hrem_pos)
      have hrem_ne : (remSize pop (audited n ω) g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      field_simp [hN, hrem_ne, hpi_g.ne']
  rw [h2nd, hθ_diff, div_pow, mul_sub]
  congr 1
  ring

end StochasticAudit

end Papers.arxiv_2610_33262
