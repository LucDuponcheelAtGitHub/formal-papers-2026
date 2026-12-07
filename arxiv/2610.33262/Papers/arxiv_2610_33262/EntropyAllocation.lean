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

public import Papers.arxiv_2610_33262.ConvexProfile
public import Papers.arxiv_2610_33262.PriorityAllocation

/-!
# Entropy Priority-Aware Allocation and Algorithm 2 Step Preservation

This module formalizes the three-component priority-aware entropy allocation (`ent:eq:alloc`),
its floor control of the lower-end stake cap (`ent:app:alloc`), and step-level validity and
supermartingale preservation for Algorithm 2 (`alg:entropy`) from `arXiv:2610.33262v2`.

## Main declarations

- `Papers.arxiv_2610_33262.entropyPasAllocation`,
  `Papers.arxiv_2610_33262.entropyPasAllocation_nonneg`,
  `Papers.arxiv_2610_33262.sum_entropyPasAllocation_eq_one`,
  `Papers.arxiv_2610_33262.entropyPasAllocation_pos_of_rem_pos`,
  `Papers.arxiv_2610_33262.remSize_mul_one_add_div_entropyPasAllocation_le`,
  `Papers.arxiv_2610_33262.satisfiesLowerCap_of_entropyPasAllocation`
- `Papers.arxiv_2610_33262.entropyPasPolicy`,
  `Papers.arxiv_2610_33262.entropyPasPolicy_isAdaptiveAudit`,
  `Papers.arxiv_2610_33262.entropyStep_preservation`

## Source correspondence

- `appendices/algos_experiments.tex`,
  `appendices/confidence_sequences_appendices.tex`, `sections/entropy.tex`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2610_33262

/-! ### Private helpers -/

section Helpers

private lemma card_I_pos {I L G : Type*} [Fintype I] [Fintype L] [Fintype G]
    (pop : LabeledPopulation I L G) : (0 : ℝ) < Fintype.card I := by
  rw [← popSize_def pop]; exact Nat.cast_pos.mpr (popSize_pos pop)

private lemma sm_div_ent {Ω : Type*} {m : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : StronglyMeasurable[m] f) (hg : StronglyMeasurable[m] g) :
    StronglyMeasurable[m] (fun ω ↦ f ω / g ω) := by
  simpa only [div_eq_mul_inv] using hf.fun_mul hg.fun_inv₀

private lemma stronglyMeasurable_ite_ent {Ω : Type*} {m : MeasurableSpace Ω} {p : Ω → Prop}
    [DecidablePred p] (hp : MeasurableSet[m] {ω | p ω}) {f g : Ω → ℝ}
    (hf : StronglyMeasurable[m] f) (hg : StronglyMeasurable[m] g) :
    StronglyMeasurable[m] (fun ω ↦ if p ω then f ω else g ω) := by
  have heq : (fun ω ↦ if p ω then f ω else g ω) =
      fun ω ↦ {ω | p ω}.indicator f ω + {ω | p ω}ᶜ.indicator g ω := by
    ext ω; by_cases h : p ω <;> simp [h]
  exact heq ▸ (hf.indicator hp).fun_add (hg.indicator hp.compl)

private lemma sum_remSize_cast_pos_of_ne_univ {I L G : Type*} [Fintype I] [Fintype L]
    [Fintype G] [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G)
    {A : Finset I} (hA : A ≠ Finset.univ) : 0 < ∑ k : G, (remSize pop A k : ℝ) := by
  obtain ⟨g₀, hg₀⟩ := (exists_remSize_pos_iff pop A).mpr hA
  exact lt_of_lt_of_le (Nat.cast_pos.mpr hg₀)
    (Finset.single_le_sum (fun k _ ↦ Nat.cast_nonneg _) (Finset.mem_univ g₀))

private lemma sum_remSize_cast_le_card {I L G : Type*} [Fintype I] [Fintype L] [Fintype G]
    [DecidableEq I] [DecidableEq G] (pop : LabeledPopulation I L G) (A : Finset I) :
    ∑ k : G, (remSize pop A k : ℝ) ≤ (Fintype.card I : ℝ) := by
  rw [sum_remSize_cast]; exact sub_le_self _ (Nat.cast_nonneg _)

end Helpers

/-! ### Entropy PAS allocation (`ent:eq:alloc`, `ent:app:alloc`) -/

section EntropyAllocation

variable {I L G : Type*} [Fintype I] [Fintype L] [Fintype G] [DecidableEq I] [DecidableEq G]

/-- Three-component entropy PAS allocation (`ent:eq:alloc`, `alg:entropy`):
`0.4 prop + 0.3 floor_{M(1+μ̂)} + 0.3 pri_{M σ̂}`, falling back to proportional SRS when a
secondary normalizer vanishes and returning `0` when all records are audited. -/
noncomputable def entropyPasAllocation (pop : LabeledPopulation I L G) (A : Finset I)
    (muHat sigmaHat : G → ℝ) (g : G) : ℝ :=
  let totalRem : ℝ := ∑ k : G, (remSize pop A k : ℝ)
  let totalFloor : ℝ := ∑ k : G, (remSize pop A k : ℝ) * (1 + muHat k)
  let totalPri : ℝ := ∑ k : G, (remSize pop A k : ℝ) * sigmaHat k
  let propTerm : ℝ := (remSize pop A g : ℝ) / totalRem
  let floorTerm : ℝ :=
    if totalFloor = 0 then propTerm else ((remSize pop A g : ℝ) * (1 + muHat g)) / totalFloor
  let priTerm : ℝ :=
    if totalPri = 0 then propTerm else ((remSize pop A g : ℝ) * sigmaHat g) / totalPri
  if totalRem = 0 then 0
  else (4 / 10 : ℝ) * propTerm + (3 / 10 : ℝ) * floorTerm + (3 / 10 : ℝ) * priTerm

lemma entropyPasAllocation_def (pop : LabeledPopulation I L G) (A : Finset I)
    (muHat sigmaHat : G → ℝ) (g : G) :
    entropyPasAllocation pop A muHat sigmaHat g =
      let totalRem : ℝ := ∑ k : G, (remSize pop A k : ℝ)
      let totalFloor : ℝ := ∑ k : G, (remSize pop A k : ℝ) * (1 + muHat k)
      let totalPri : ℝ := ∑ k : G, (remSize pop A k : ℝ) * sigmaHat k
      let propTerm : ℝ := (remSize pop A g : ℝ) / totalRem
      let floorTerm : ℝ :=
        if totalFloor = 0 then propTerm else ((remSize pop A g : ℝ) * (1 + muHat g)) / totalFloor
      let priTerm : ℝ :=
        if totalPri = 0 then propTerm else ((remSize pop A g : ℝ) * sigmaHat g) / totalPri
      if totalRem = 0 then 0
      else (4 / 10 : ℝ) * propTerm + (3 / 10 : ℝ) * floorTerm + (3 / 10 : ℝ) * priTerm := by
  rfl

@[simp]
lemma entropyPasAllocation_univ (pop : LabeledPopulation I L G) (muHat sigmaHat : G → ℝ)
    (g : G) : entropyPasAllocation pop Finset.univ muHat sigmaHat g = 0 := by
  simp [entropyPasAllocation_def]

lemma entropyPasAllocation_eq_formula (pop : LabeledPopulation I L G) (A : Finset I)
    {muHat sigmaHat : G → ℝ} (hrem : ∑ k : G, (remSize pop A k : ℝ) ≠ 0)
    (hfl : ∑ k : G, (remSize pop A k : ℝ) * (1 + muHat k) ≠ 0)
    (hpri : ∑ k : G, (remSize pop A k : ℝ) * sigmaHat k ≠ 0) (g : G) :
    entropyPasAllocation pop A muHat sigmaHat g =
      (4 / 10 : ℝ) * ((remSize pop A g : ℝ) / ∑ k : G, (remSize pop A k : ℝ)) +
      (3 / 10 : ℝ) * (((remSize pop A g : ℝ) * (1 + muHat g)) /
        ∑ k : G, (remSize pop A k : ℝ) * (1 + muHat k)) +
      (3 / 10 : ℝ) * (((remSize pop A g : ℝ) * sigmaHat g) /
        ∑ k : G, (remSize pop A k : ℝ) * sigmaHat k) := by
  simp [entropyPasAllocation_def, hrem, hfl, hpri]

theorem entropyPasAllocation_nonneg (pop : LabeledPopulation I L G) (A : Finset I)
    {muHat sigmaHat : G → ℝ} (hmu : ∀ k, 0 ≤ 1 + muHat k) (hσ : ∀ k, 0 ≤ sigmaHat k)
    (g : G) : 0 ≤ entropyPasAllocation pop A muHat sigmaHat g := by
  rw [entropyPasAllocation_def]; dsimp only
  have h1 : 0 ≤ ∑ k : G, (remSize pop A k : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have h2 : 0 ≤ ∑ k : G, (remSize pop A k : ℝ) * (1 + muHat k) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hmu k)
  have h3 : 0 ≤ ∑ k : G, (remSize pop A k : ℝ) * sigmaHat k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hσ k)
  have hp : 0 ≤ (remSize pop A g : ℝ) / ∑ k : G, (remSize pop A k : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) h1
  have hfl : 0 ≤ ((remSize pop A g : ℝ) * (1 + muHat g)) /
      ∑ k : G, (remSize pop A k : ℝ) * (1 + muHat k) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hmu g)) h2
  have hpri : 0 ≤ ((remSize pop A g : ℝ) * sigmaHat g) /
      ∑ k : G, (remSize pop A k : ℝ) * sigmaHat k :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hσ g)) h3
  split_ifs
  · exact le_rfl
  · linarith
  · linarith
  · linarith
  · linarith

theorem sum_entropyPasAllocation_eq_one (pop : LabeledPopulation I L G) {A : Finset I}
    (hA : A ≠ Finset.univ) (muHat sigmaHat : G → ℝ) :
    ∑ g : G, entropyPasAllocation pop A muHat sigmaHat g = 1 := by
  have hrem_pos := sum_remSize_cast_pos_of_ne_univ pop hA
  simp only [entropyPasAllocation_def, hrem_pos.ne', ↓reduceIte, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have hprop : ∑ g : G, (remSize pop A g : ℝ) / ∑ k : G, (remSize pop A k : ℝ) = 1 := by
    rw [← Finset.sum_div, div_self hrem_pos.ne']
  have hfl : (∑ g : G, if (∑ k : G, (remSize pop A k : ℝ) * (1 + muHat k)) = 0
      then (remSize pop A g : ℝ) / ∑ k : G, (remSize pop A k : ℝ)
      else (remSize pop A g : ℝ) * (1 + muHat g) /
        ∑ k : G, (remSize pop A k : ℝ) * (1 + muHat k)) = 1 := by
    by_cases h0 : ∑ k : G, (remSize pop A k : ℝ) * (1 + muHat k) = 0
    · simp [h0, hprop]
    · simp only [h0, ↓reduceIte, ← Finset.sum_div, div_self h0]
  have hpri : (∑ g : G, if (∑ k : G, (remSize pop A k : ℝ) * sigmaHat k) = 0
      then (remSize pop A g : ℝ) / ∑ k : G, (remSize pop A k : ℝ)
      else (remSize pop A g : ℝ) * sigmaHat g /
        ∑ k : G, (remSize pop A k : ℝ) * sigmaHat k) = 1 := by
    by_cases h0 : ∑ k : G, (remSize pop A k : ℝ) * sigmaHat k = 0
    · simp [h0, hprop]
    · simp only [h0, ↓reduceIte, ← Finset.sum_div, div_self h0]
  rw [hprop, hfl, hpri]; norm_num

lemma prop_floor_le_entropyPasAllocation (pop : LabeledPopulation I L G) (A : Finset I)
    {muHat sigmaHat : G → ℝ} (hmu : ∀ k, 0 ≤ 1 + muHat k) (hσ : ∀ k, 0 ≤ sigmaHat k) (g : G) :
    (4 / 10 : ℝ) * ((remSize pop A g : ℝ) / ∑ k : G, (remSize pop A k : ℝ)) ≤
      entropyPasAllocation pop A muHat sigmaHat g := by
  rw [entropyPasAllocation_def]; dsimp only
  have h1 : 0 ≤ ∑ k : G, (remSize pop A k : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have h2 : 0 ≤ ∑ k : G, (remSize pop A k : ℝ) * (1 + muHat k) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hmu k)
  have h3 : 0 ≤ ∑ k : G, (remSize pop A k : ℝ) * sigmaHat k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hσ k)
  by_cases hrem0 : (∑ k : G, (remSize pop A k : ℝ)) = 0
  · simp [hrem0]
  · simp only [hrem0, ↓reduceIte]
    have ht2 : 0 ≤ if (∑ k : G, (remSize pop A k : ℝ) * (1 + muHat k)) = 0
        then (remSize pop A g : ℝ) / ∑ k : G, (remSize pop A k : ℝ)
        else (remSize pop A g : ℝ) * (1 + muHat g) /
          ∑ k : G, (remSize pop A k : ℝ) * (1 + muHat k) := by
      split_ifs
      · exact div_nonneg (Nat.cast_nonneg _) h1
      · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hmu g)) h2
    have ht3 : 0 ≤ if (∑ k : G, (remSize pop A k : ℝ) * sigmaHat k) = 0
        then (remSize pop A g : ℝ) / ∑ k : G, (remSize pop A k : ℝ)
        else (remSize pop A g : ℝ) * sigmaHat g /
          ∑ k : G, (remSize pop A k : ℝ) * sigmaHat k := by
      split_ifs
      · exact div_nonneg (Nat.cast_nonneg _) h1
      · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hσ g)) h3
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10) ht2,
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10) ht3]

theorem entropyPasAllocation_pos_of_rem_pos (pop : LabeledPopulation I L G) (A : Finset I)
    {muHat sigmaHat : G → ℝ} (hmu : ∀ k, 0 ≤ 1 + muHat k) (hσ : ∀ k, 0 ≤ sigmaHat k)
    {g : G} (hg : 0 < remSize pop A g) : 0 < entropyPasAllocation pop A muHat sigmaHat g := by
  have hA : A ≠ Finset.univ := (exists_remSize_pos_iff pop A).mp ⟨g, hg⟩
  have htot := sum_remSize_cast_pos_of_ne_univ pop hA
  exact lt_of_lt_of_le (mul_pos (by norm_num) (div_pos (Nat.cast_pos.mpr hg) htot))
    (prop_floor_le_entropyPasAllocation pop A hmu hσ g)

theorem remSize_div_entropyPasAllocation_le (pop : LabeledPopulation I L G) (A : Finset I)
    {muHat sigmaHat : G → ℝ} (hmu : ∀ k, 0 ≤ 1 + muHat k) (hσ : ∀ k, 0 ≤ sigmaHat k)
    {g : G} (hg : 0 < remSize pop A g) :
    (remSize pop A g : ℝ) / entropyPasAllocation pop A muHat sigmaHat g ≤
      (Fintype.card I : ℝ) / (4 / 10 : ℝ) := by
  have hA : A ≠ Finset.univ := (exists_remSize_pos_iff pop A).mp ⟨g, hg⟩
  have htot := sum_remSize_cast_pos_of_ne_univ pop hA
  have hmg : (0 : ℝ) < remSize pop A g := Nat.cast_pos.mpr hg
  have hfloor := prop_floor_le_entropyPasAllocation pop A hmu hσ g
  have hfl_pos : 0 < (4 / 10 : ℝ) * ((remSize pop A g : ℝ) / ∑ k : G, (remSize pop A k : ℝ)) :=
    mul_pos (by norm_num) (div_pos hmg htot)
  have h1 := div_le_div_of_nonneg_left hmg.le hfl_pos hfloor
  have h2 : (remSize pop A g : ℝ) /
      ((4 / 10 : ℝ) * ((remSize pop A g : ℝ) / ∑ k : G, (remSize pop A k : ℝ))) =
      (∑ k : G, (remSize pop A k : ℝ)) / (4 / 10 : ℝ) := by
    field_simp [hmg.ne', htot.ne']
  rw [h2] at h1
  exact h1.trans (div_le_div_of_nonneg_right (sum_remSize_cast_le_card pop A) (by norm_num))

/-- **Floor inequality from `ent:app:alloc`**:
`M_{g,t} (1 + μ̂_{g,t}) / π_{g,t} ≤ (∑_k M_{k,t} (1 + μ̂_{k,t})) / 0.3`, bounding the
stratum-dependent term of the lower stake cap (`ent:eq:lower-cap`). -/
theorem remSize_mul_one_add_div_entropyPasAllocation_le (pop : LabeledPopulation I L G)
    (A : Finset I) {muHat sigmaHat : G → ℝ} (hmu : ∀ k, 0 ≤ 1 + muHat k)
    (hσ : ∀ k, 0 ≤ sigmaHat k) {g : G} (hg : 0 < remSize pop A g) :
    ((remSize pop A g : ℝ) * (1 + muHat g)) / entropyPasAllocation pop A muHat sigmaHat g ≤
      (∑ k : G, (remSize pop A k : ℝ) * (1 + muHat k)) / (3 / 10 : ℝ) := by
  have hA : A ≠ Finset.univ := (exists_remSize_pos_iff pop A).mp ⟨g, hg⟩
  have htot := sum_remSize_cast_pos_of_ne_univ pop hA
  have hpi := entropyPasAllocation_pos_of_rem_pos pop A hmu hσ hg
  set totalFloor : ℝ := ∑ k : G, (remSize pop A k : ℝ) * (1 + muHat k)
  have hfl_nn : 0 ≤ totalFloor := Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hmu k)
  by_cases hfl0 : totalFloor = 0
  · have hterm0 : (remSize pop A g : ℝ) * (1 + muHat g) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (Nat.cast_nonneg _) (hmu k)).mp hfl0 g (Finset.mem_univ g)
    simp [hterm0, hfl0]
  · have hfl_pos : 0 < totalFloor := lt_of_le_of_ne hfl_nn (Ne.symm hfl0)
    have hfl_ne : (∑ k : G, (remSize pop A k : ℝ) * (1 + muHat k)) ≠ 0 := hfl0
    have hlb : (3 / 10 : ℝ) * (((remSize pop A g : ℝ) * (1 + muHat g)) / totalFloor) ≤
        entropyPasAllocation pop A muHat sigmaHat g := by
      rw [entropyPasAllocation_def]; dsimp only
      simp only [htot.ne', ↓reduceIte, hfl_ne]
      have h1t : 0 ≤ (4 / 10 : ℝ) * ((remSize pop A g : ℝ) / ∑ k : G, (remSize pop A k : ℝ)) :=
        mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) htot.le)
      have h3 : 0 ≤ ∑ k : G, (remSize pop A k : ℝ) * sigmaHat k :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hσ k)
      have h3t : 0 ≤ (3 / 10 : ℝ) * if (∑ k : G, (remSize pop A k : ℝ) * sigmaHat k) = 0
          then (remSize pop A g : ℝ) / ∑ k : G, (remSize pop A k : ℝ)
          else (remSize pop A g : ℝ) * sigmaHat g /
            ∑ k : G, (remSize pop A k : ℝ) * sigmaHat k := by
        refine mul_nonneg (by norm_num) ?_
        split_ifs
        · exact div_nonneg (Nat.cast_nonneg _) htot.le
        · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hσ g)) h3
      change _ ≤ (4 / 10 : ℝ) * ((remSize pop A g : ℝ) / ∑ k : G, (remSize pop A k : ℝ)) +
        (3 / 10 : ℝ) * ((remSize pop A g : ℝ) * (1 + muHat g) / totalFloor) +
        (3 / 10 : ℝ) * if (∑ k : G, (remSize pop A k : ℝ) * sigmaHat k) = 0
          then (remSize pop A g : ℝ) / ∑ k : G, (remSize pop A k : ℝ)
          else (remSize pop A g : ℝ) * sigmaHat g /
            ∑ k : G, (remSize pop A k : ℝ) * sigmaHat k
      linarith
    rw [div_le_div_iff₀ hpi (by norm_num)]
    calc ((remSize pop A g : ℝ) * (1 + muHat g)) * (3 / 10 : ℝ)
        = (3 / 10 : ℝ) * (((remSize pop A g : ℝ) * (1 + muHat g)) / totalFloor) * totalFloor := by
          field_simp [hfl_pos.ne']
      _ ≤ entropyPasAllocation pop A muHat sigmaHat g * totalFloor :=
          mul_le_mul_of_nonneg_right hlb hfl_nn
      _ = totalFloor * entropyPasAllocation pop A muHat sigmaHat g := mul_comm _ _

/-- Reduction of `SatisfiesLowerCap` (`ent:eq:lower-cap`) under `entropyPasAllocation`
(`ent:app:alloc`) to a single stratum-independent cap inequality. -/
theorem satisfiesLowerCap_of_entropyPasAllocation (pop : LabeledPopulation I L G) (A : Finset I)
    (n : ℕ) {muHat sigmaHat : G → ℝ} (hmu : ∀ k, 0 ≤ 1 + muHat k)
    (hσ : ∀ k, 0 ≤ sigmaHat k) {lamL hmax : ℝ} (hlam : 0 ≤ lamL)
    (huniv : A = Finset.univ →
      lamL * (1 + hmax + Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ))) ≤ 1)
    (hcap : lamL * ((n : ℝ) / (Fintype.card I : ℝ) +
      ((∑ k : G, (remSize pop A k : ℝ) * (1 + muHat k)) / ((3 / 10 : ℝ) * (Fintype.card I : ℝ))) -
      ((Fintype.card I : ℝ))⁻¹ * ∑ k : G, (remSize pop A k : ℝ) * muHat k +
      hmax + Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ))) ≤ 1) :
    SatisfiesLowerCap pop A n muHat (entropyPasAllocation pop A muHat sigmaHat) lamL hmax := by
  rw [satisfiesLowerCap_iff]
  refine ⟨hlam, huniv, fun g hg ↦ ?_⟩
  have hN := card_I_pos pop
  have hfl := remSize_mul_one_add_div_entropyPasAllocation_le pop A hmu hσ hg
  have hdiv : (remSize pop A g : ℝ) / ((Fintype.card I : ℝ) *
      entropyPasAllocation pop A muHat sigmaHat g) * (1 + muHat g) =
      (((remSize pop A g : ℝ) * (1 + muHat g)) /
        entropyPasAllocation pop A muHat sigmaHat g) / (Fintype.card I : ℝ) := by ring
  have hrh : (∑ k : G, (remSize pop A k : ℝ) * (1 + muHat k)) /
      ((3 / 10 : ℝ) * (Fintype.card I : ℝ)) =
      ((∑ k : G, (remSize pop A k : ℝ) * (1 + muHat k)) / (3 / 10 : ℝ)) /
        (Fintype.card I : ℝ) := by ring
  have hstep : (remSize pop A g : ℝ) / ((Fintype.card I : ℝ) *
      entropyPasAllocation pop A muHat sigmaHat g) * (1 + muHat g) ≤
      (∑ k : G, (remSize pop A k : ℝ) * (1 + muHat k)) /
        ((3 / 10 : ℝ) * (Fintype.card I : ℝ)) := by
    rw [hdiv, hrh]; exact div_le_div_of_nonneg_right hfl hN.le
  exact (mul_le_mul_of_nonneg_left (by linarith) hlam).trans hcap

end EntropyAllocation

/-! ### Entropy PAS policy and Algorithm 2 (`alg:entropy`) step preservation -/

section EntropyPolicy

variable {I L G Ω : Type*} [Fintype I] [Fintype L] [Fintype G] [DecidableEq I] [DecidableEq G]
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}

private lemma stronglyMeasurable_remSize_ent (ℱ : Filtration ℕ mΩ) (pop : LabeledPopulation I L G)
    (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I) (ha0 : ∀ ω, audited 0 ω = ∅)
    (has : ∀ n ω, audited (n + 1) ω = insert (rec n ω) (audited n ω))
    (hrec : ∀ n (i : I), MeasurableSet[ℱ (n + 1)] {ω | rec n ω = i}) (n : ℕ) (g : G) :
    StronglyMeasurable[ℱ n] (fun ω ↦ (remSize pop (audited n ω) g : ℝ)) := by
  have hmem : ∀ m (i : I), MeasurableSet[ℱ m] {ω | i ∈ audited m ω} := fun m i ↦ by
    induction m with
    | zero =>
      rw [show {ω | i ∈ audited 0 ω} = ∅ from by ext ω; simp [ha0]]
      exact @MeasurableSet.empty _ (ℱ 0)
    | succ m ih =>
      rw [show {ω | i ∈ audited (m + 1) ω} = {ω | rec m ω = i} ∪ {ω | i ∈ audited m ω} from by
        ext ω; simp [has, Finset.mem_insert, eq_comm]]
      exact (hrec m i).union (ℱ.mono m.le_succ _ ih)
  rw [show (fun ω ↦ (remSize pop (audited n ω) g : ℝ)) = fun ω ↦
      ∑ i ∈ Finset.univ.filter (fun i : I ↦ pop.stratum i = g),
        {ω | i ∈ audited n ω}ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω from by
    ext ω; simp only [remSize_def, remRecords_def, Finset.card_eq_sum_ones, Nat.cast_sum]
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hs : pop.stratum i = g <;> by_cases hm : i ∈ audited n ω <;> simp [hs, hm]]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    stronglyMeasurable_const.indicator (hmem n i).compl

theorem stronglyMeasurable_entropyPasAllocation_of_remSize (pop : LabeledPopulation I L G)
    (audited : ℕ → Ω → Finset I) (n : ℕ)
    (hrem_m : ∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ (remSize pop (audited n ω) g : ℝ)))
    {muHat sigmaHat : Ω → G → ℝ} (hmu_m : ∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ muHat ω g))
    (hσ_m : ∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ sigmaHat ω g)) (g : G) :
    StronglyMeasurable[ℱ n] (fun ω ↦ entropyPasAllocation pop (audited n ω) (muHat ω) (sigmaHat ω)
      g) := by
  let S₁ : Ω → ℝ := fun ω ↦ ∑ k : G, (remSize pop (audited n ω) k : ℝ)
  let S₂ : Ω → ℝ := fun ω ↦ ∑ k : G, (remSize pop (audited n ω) k : ℝ) * (1 + muHat ω k)
  let S₃ : Ω → ℝ := fun ω ↦ ∑ k : G, (remSize pop (audited n ω) k : ℝ) * sigmaHat ω k
  have hS₁ : StronglyMeasurable[ℱ n] S₁ := Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ hrem_m k
  have hS₂ : StronglyMeasurable[ℱ n] S₂ := Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
    (hrem_m k).fun_mul (stronglyMeasurable_const.fun_add (hmu_m k))
  have hS₃ : StronglyMeasurable[ℱ n] S₃ := Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
    (hrem_m k).fun_mul (hσ_m k)
  have hprop : StronglyMeasurable[ℱ n] (fun ω ↦ (remSize pop (audited n ω) g : ℝ) / S₁ ω) :=
    sm_div_ent (hrem_m g) hS₁
  have hfl : StronglyMeasurable[ℱ n] (fun ω ↦ if S₂ ω = 0 then
      (remSize pop (audited n ω) g : ℝ) / S₁ ω
      else (remSize pop (audited n ω) g : ℝ) * (1 + muHat ω g) / S₂ ω) :=
    stronglyMeasurable_ite_ent
      (@measurableSet_eq_fun _ _ (ℱ n) _ _ _ _ hS₂.measurable measurable_const)
      hprop (sm_div_ent ((hrem_m g).fun_mul (stronglyMeasurable_const.fun_add (hmu_m g))) hS₂)
  have hpri : StronglyMeasurable[ℱ n] (fun ω ↦ if S₃ ω = 0 then
      (remSize pop (audited n ω) g : ℝ) / S₁ ω
      else (remSize pop (audited n ω) g : ℝ) * sigmaHat ω g / S₃ ω) :=
    stronglyMeasurable_ite_ent
      (@measurableSet_eq_fun _ _ (ℱ n) _ _ _ _ hS₃.measurable measurable_const)
      hprop (sm_div_ent ((hrem_m g).fun_mul (hσ_m g)) hS₃)
  simp_rw [entropyPasAllocation_def]
  exact stronglyMeasurable_ite_ent
    (@measurableSet_eq_fun _ _ (ℱ n) _ _ _ _ hS₁.measurable measurable_const)
    stronglyMeasurable_const
    (((stronglyMeasurable_const.fun_mul hprop).fun_add
      (stronglyMeasurable_const.fun_mul hfl)).fun_add (stronglyMeasurable_const.fun_mul hpri))

theorem IsAdaptiveAudit.stronglyMeasurable_entropyPasAllocation {P : Measure Ω}
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
    {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ)
    {muHat sigmaHat : Ω → G → ℝ} (hmu_m : ∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ muHat ω g))
    (hσ_m : ∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ sigmaHat ω g)) (g : G) :
    StronglyMeasurable[ℱ n] (fun ω ↦ entropyPasAllocation pop (audited n ω) (muHat ω) (sigmaHat ω)
      g) :=
  stronglyMeasurable_entropyPasAllocation_of_remSize pop audited n
    (hAudit.stronglyMeasurable_remSize n) hmu_m hσ_m g

/-- Entropy PAS sampling policy (`alg:entropy`) computed from the smoothed plug-in reference
`r_t = smoothedRef η (plugInProp ...)` and cross-entropy weights `ψ_{t,s} = log (1 / r_{t,s})`. -/
noncomputable def entropyPasPolicy [DecidableEq L] (pop : LabeledPopulation I L G) (v : I → L)
    (η : ℝ) (q : ℕ → Ω → G → L → ℝ) (audited : ℕ → Ω → Finset I) : ℕ → Ω → G → ℝ :=
  fun n ω g ↦
    let D : L → L → ℝ := fun _ s ↦ refCrossCoeff η (plugInProp pop v (audited n ω) (q n ω)) s
    entropyPasAllocation pop (audited n ω) (predStratumMean pop D (q n ω))
      (predStratumStd pop D (q n ω)) g

lemma entropyPasPolicy_apply [DecidableEq L] (pop : LabeledPopulation I L G) (v : I → L)
    (η : ℝ) (q : ℕ → Ω → G → L → ℝ) (audited : ℕ → Ω → Finset I) (n : ℕ) (ω : Ω) (g : G) :
    entropyPasPolicy pop v η q audited n ω g =
      let D : L → L → ℝ := fun _ s ↦ refCrossCoeff η (plugInProp pop v (audited n ω) (q n ω)) s
      entropyPasAllocation pop (audited n ω) (predStratumMean pop D (q n ω))
        (predStratumStd pop D (q n ω)) g := by rfl

private lemma stronglyMeasurable_plugInProp_of_rec [DecidableEq L] (ℱ : Filtration ℕ mΩ)
    (pop : LabeledPopulation I L G) (v : I → L) (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I)
    (ha0 : ∀ ω, audited 0 ω = ∅)
    (has : ∀ n ω, audited (n + 1) ω = insert (rec n ω) (audited n ω))
    (hrec : ∀ n (i : I), MeasurableSet[ℱ (n + 1)] {ω | rec n ω = i}) (n : ℕ)
    {q : Ω → G → L → ℝ} (hq_m : ∀ g s, StronglyMeasurable[ℱ n] (fun ω ↦ q ω g s)) (s : L) :
    StronglyMeasurable[ℱ n] (fun ω ↦ plugInProp pop v (audited n ω) (q ω) s) := by
  have hmem : ∀ m (i : I), MeasurableSet[ℱ m] {ω | i ∈ audited m ω} := fun m i ↦ by
    induction m with
    | zero =>
      rw [show {ω | i ∈ audited 0 ω} = ∅ from by ext ω; simp [ha0]]
      exact @MeasurableSet.empty _ (ℱ 0)
    | succ m ih =>
      rw [show {ω | i ∈ audited (m + 1) ω} = {ω | rec m ω = i} ∪ {ω | i ∈ audited m ω} from by
        ext ω; simp [has, Finset.mem_insert, eq_comm]]
      exact (hrec m i).union (ℱ.mono m.le_succ _ ih)
  have haud : StronglyMeasurable[ℱ n] (fun ω ↦ (auditedVerifiedCount v (audited n ω) s : ℝ)) := by
    rw [show (fun ω ↦ (auditedVerifiedCount v (audited n ω) s : ℝ)) = fun ω ↦
        ∑ i ∈ Finset.univ.filter (fun i : I ↦ v i = s),
          {ω | i ∈ audited n ω}.indicator (fun _ ↦ (1 : ℝ)) ω from by
      ext ω
      simp only [auditedVerifiedCount_def, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero]
      rw [← Finset.univ_inter (audited n ω), ← Finset.sum_ite_mem Finset.univ (audited n ω),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hv : v i = s <;> by_cases hm : i ∈ audited n ω <;> simp [hv, hm]]
    exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      stronglyMeasurable_const.indicator (hmem n i)
  have hrem := stronglyMeasurable_remSize_ent ℱ pop audited rec ha0 has hrec n
  simp_rw [plugInProp_def]
  exact sm_div_ent (haud.fun_add (Finset.stronglyMeasurable_fun_sum _ fun g _ ↦
    (hrem g).fun_mul (hq_m g s))) stronglyMeasurable_const

/-- Predictability of `entropyPasPolicy` (`alg:entropy`) from record-draw regularity and
predictable `q`. -/
theorem stronglyMeasurable_entropyPasPolicy_of_rec [DecidableEq L] (pop : LabeledPopulation I L G)
    (v : I → L) (η : ℝ) (q : ℕ → Ω → G → L → ℝ) (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I)
    (ha0 : ∀ ω, audited 0 ω = ∅)
    (has : ∀ n ω, audited (n + 1) ω = insert (rec n ω) (audited n ω))
    (hrec : ∀ n (i : I), MeasurableSet[ℱ (n + 1)] {ω | rec n ω = i})
    (hq_m : ∀ n g s, StronglyMeasurable[ℱ n] (fun ω ↦ q n ω g s)) (n : ℕ) (g : G) :
    StronglyMeasurable[ℱ n] (entropyPasPolicy pop v η q audited n · g) := by
  have hp_m (s : L) : StronglyMeasurable[ℱ n]
      (fun ω ↦ plugInProp pop v (audited n ω) (q n ω) s) :=
    stronglyMeasurable_plugInProp_of_rec ℱ pop v audited rec ha0 has hrec n (hq_m n) s
  have hr_m (s : L) : StronglyMeasurable[ℱ n]
      (fun ω ↦ smoothedRef η (plugInProp pop v (audited n ω) (q n ω)) s) := by
    simp_rw [smoothedRef_def]
    exact (stronglyMeasurable_const.fun_mul (hp_m s)).fun_add stronglyMeasurable_const
  have hpsi_m (s : L) : StronglyMeasurable[ℱ n]
      (fun ω ↦ refCrossCoeff η (plugInProp pop v (audited n ω) (q n ω)) s) := by
    simp_rw [refCrossCoeff_def]
    exact (Real.measurable_log.comp (measurable_const.div (hr_m s).measurable)).stronglyMeasurable
  have hmu_m (k : G) : StronglyMeasurable[ℱ n] (fun ω ↦ predStratumMean pop
      (fun _ s ↦ refCrossCoeff η (plugInProp pop v (audited n ω) (q n ω)) s) (q n ω) k) := by
    simp_rw [predStratumMean_def]
    exact Finset.stronglyMeasurable_fun_sum _ fun s _ ↦ (hpsi_m s).fun_mul (hq_m n k s)
  have hσ_m (k : G) : StronglyMeasurable[ℱ n] (fun ω ↦ predStratumStd pop
      (fun _ s ↦ refCrossCoeff η (plugInProp pop v (audited n ω) (q n ω)) s) (q n ω) k) := by
    simp_rw [predStratumStd_def, predStratumVar_def]
    exact Real.continuous_sqrt.comp_stronglyMeasurable
      (Finset.stronglyMeasurable_fun_sum _ fun s _ ↦
        (hq_m n k s).fun_mul (((hpsi_m s).fun_sub (hmu_m k)).fun_pow 2))
  exact stronglyMeasurable_entropyPasAllocation_of_remSize pop audited n
    (stronglyMeasurable_remSize_ent ℱ pop audited rec ha0 has hrec n) hmu_m hσ_m g

/-- The entropy PAS audit policy (`alg:entropy`) defines a valid `IsAdaptiveAudit` under
`entropyPasPolicy` for any predictable simplex predictions `q` and reference smoothing
`η ∈ (0, 1]`. -/
theorem entropyPasPolicy_isAdaptiveAudit [DecidableEq L] {P : Measure Ω}
    (pop : LabeledPopulation I L G) (v : I → L) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (q : ℕ → Ω → G → L → ℝ) (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I)
    (ha0 : ∀ ω, audited 0 ω = ∅)
    (has : ∀ n ω, audited (n + 1) ω = insert (rec n ω) (audited n ω))
    (hrec_m : ∀ n (i : I), MeasurableSet[ℱ (n + 1)] {ω | rec n ω = i})
    (hrec_new : ∀ n, ∀ᵐ ω ∂P, audited n ω ≠ Finset.univ → rec n ω ∉ audited n ω)
    (hq_m : ∀ n g s, StronglyMeasurable[ℱ n] (fun ω ↦ q n ω g s))
    (hq_nn : ∀ n, ∀ᵐ ω ∂P, ∀ g s, 0 ≤ q n ω g s)
    (hq_sum : ∀ n, ∀ᵐ ω ∂P, ∀ g, ∑ s : L, q n ω g s = 1)
    (hce : ∀ n (i : I),
      P[(fun ω ↦ if audited n ω ≠ Finset.univ ∧ rec n ω = i then (1 : ℝ) else 0) | ℱ n] =ᵐ[P]
        fun ω ↦ if i ∉ audited n ω then
          entropyPasPolicy pop v η q audited n ω (pop.stratum i) /
            (remSize pop (audited n ω) (pop.stratum i) : ℝ)
        else 0) :
    IsAdaptiveAudit ℱ P pop audited rec (entropyPasPolicy pop v η q audited) := by
  have : Nonempty L := pop.nonemptyLabels
  have h1p : ∀ n, ∀ᵐ ω ∂P, ∀ k : G, 0 ≤ 1 + predStratumMean pop (fun _ s ↦
      refCrossCoeff η (plugInProp pop v (audited n ω) (q n ω)) s) (q n ω) k := fun n ↦ by
    filter_upwards [hq_nn n, hq_sum n] with ω hnn hsum k
    have hpsi : ∀ s, 0 ≤ refCrossCoeff η (plugInProp pop v (audited n ω) (q n ω)) s := fun s ↦
      (refCrossCoeff_mem_Icc hη0 hη1 (plugInProp_nonneg pop v (audited n ω) hnn)
        (sum_plugInProp pop v (audited n ω) hsum) s).1
    have hmu : 0 ≤ predStratumMean pop (fun _ s ↦
        refCrossCoeff η (plugInProp pop v (audited n ω) (q n ω)) s) (q n ω) k := by
      rw [predStratumMean_def]
      exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hpsi s) (hnn k s)
    linarith
  refine ⟨ha0, has, hrec_m,
    fun n g ↦ stronglyMeasurable_entropyPasPolicy_of_rec pop v η q audited rec ha0 has hrec_m
      hq_m n g,
    fun n g ↦ (h1p n).mono fun ω hω ↦ entropyPasAllocation_nonneg pop (audited n ω) hω
      (fun k ↦ predStratumStd_nonneg _ _ _ k) g,
    fun n ↦ Eventually.of_forall fun ω hne ↦ sum_entropyPasAllocation_eq_one pop hne _ _,
    fun n g ↦ (h1p n).mono fun ω hω hg ↦ entropyPasAllocation_pos_of_rem_pos pop (audited n ω) hω
      (fun k ↦ predStratumStd_nonneg _ _ _ k) hg,
    hrec_new, hce⟩

private lemma condExp_entropyStep_le {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ)
    {Eprev Z lam : Ω → ℝ} {h c : ℝ} (hE_m : StronglyMeasurable[ℱ n] Eprev)
    (hE_nn : ∀ᵐ ω ∂P, 0 ≤ Eprev ω) (hE2 : MemLp Eprev 2 P)
    (hZ2 : MemLp Z 2 P) (hZ_ce : ∃ m : Ω → ℝ, P[Z | ℱ n] =ᵐ[P] m ∧ ∀ᵐ ω ∂P, m ω ≤ h + c)
    (hlam_m : StronglyMeasurable[ℱ n] lam) (hlam_nn : ∀ᵐ ω ∂P, 0 ≤ lam ω)
    (hlam_bdd : ∃ B : ℝ, ∀ᵐ ω ∂P, |lam ω| ≤ B) :
    Integrable (fun ω ↦ Eprev ω * (1 + lam ω * (Z ω - h - c))) P ∧
      P[(fun ω ↦ Eprev ω * (1 + lam ω * (Z ω - h - c))) | ℱ n] ≤ᵐ[P] Eprev := by
  obtain ⟨m, hm_ce, hm_le⟩ := hZ_ce
  obtain ⟨B, hB⟩ := hlam_bdd
  have hdiff2 : MemLp (fun ω ↦ Z ω - h - c) 2 P := (hZ2.sub (memLp_const h)).sub (memLp_const c)
  have hprod_m : AEStronglyMeasurable (fun ω ↦ lam ω * (Z ω - h - c)) P :=
    (hlam_m.mono (ℱ.le n)).aestronglyMeasurable.mul hdiff2.aestronglyMeasurable
  have hprod2 : MemLp (fun ω ↦ lam ω * (Z ω - h - c)) 2 P := by
    refine (hdiff2.norm.const_mul (max B 0)).mono hprod_m ?_
    filter_upwards [hB] with ω hBω
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (le_max_right B 0), abs_abs]
    exact mul_le_mul_of_nonneg_right (hBω.trans (le_max_left B 0)) (abs_nonneg _)
  have hfac2 : MemLp (fun ω ↦ 1 + lam ω * (Z ω - h - c)) 2 P := (memLp_const 1).add hprod2
  have hmul_int : Integrable (fun ω ↦ Eprev ω * (1 + lam ω * (Z ω - h - c))) P :=
    hE2.integrable_mul hfac2
  have hdiff_int : Integrable (fun ω ↦ Z ω - h - c) P := hdiff2.integrable one_le_two
  have hprod_int : Integrable (fun ω ↦ lam ω * (Z ω - h - c)) P := hprod2.integrable one_le_two
  have hdiff_ce : P[(fun ω ↦ Z ω - h - c) | ℱ n] ≤ᵐ[P] fun _ ↦ 0 := by
    have hc1 := condExp_sub (hZ2.integrable one_le_two) (integrable_const h) (ℱ n)
    have hc2 := condExp_sub ((hZ2.integrable one_le_two).sub (integrable_const h))
      (integrable_const c) (ℱ n)
    have hconst_h := condExp_const (μ := P) (m := ℱ n) (ℱ.le n) h
    have hconst_c := condExp_const (μ := P) (m := ℱ n) (ℱ.le n) c
    filter_upwards [hc1, hc2, hm_ce, hm_le] with ω h1 h2 hmω hle
    change P[((Z - fun _ ↦ h) - fun _ ↦ c) | ℱ n] ω ≤ 0
    rw [h2, Pi.sub_apply, h1, Pi.sub_apply, hconst_h, hconst_c, hmω]
    linarith
  have hprod_ce : P[(fun ω ↦ lam ω * (Z ω - h - c)) | ℱ n] ≤ᵐ[P] fun _ ↦ 0 := by
    have hpull := condExp_mul_of_stronglyMeasurable_left hlam_m hprod_int hdiff_int
    filter_upwards [hpull, hlam_nn, hdiff_ce] with ω hp hlnn hdle
    change P[lam * (fun ω ↦ Z ω - h - c) | ℱ n] ω ≤ _
    rw [hp, Pi.mul_apply]
    exact mul_nonpos_of_nonneg_of_nonpos hlnn hdle
  have hfac_ce : P[(fun ω ↦ 1 + lam ω * (Z ω - h - c)) | ℱ n] ≤ᵐ[P] fun _ ↦ 1 := by
    have hadd := condExp_add (integrable_const (1 : ℝ)) hprod_int (ℱ n)
    have h1 := condExp_const (μ := P) (m := ℱ n) (ℱ.le n) (1 : ℝ)
    filter_upwards [hadd, hprod_ce] with ω haddω hpω
    change P[((fun _ ↦ (1 : ℝ)) + fun ω ↦ lam ω * (Z ω - h - c)) | ℱ n] ω ≤ 1
    rw [haddω, Pi.add_apply, h1]; linarith
  refine ⟨hmul_int, ?_⟩
  have hpull := condExp_mul_of_stronglyMeasurable_left hE_m hmul_int (hfac2.integrable one_le_two)
  filter_upwards [hpull, hE_nn, hfac_ce] with ω hp hEnn hfce
  change P[Eprev * (fun ω ↦ 1 + lam ω * (Z ω - h - c)) | ℱ n] ω ≤ _
  rw [hp, Pi.mul_apply]
  exact mul_le_of_le_one_right hEnn hfce

private lemma generalIpwObs_memLp_two_of_inv_pi_bdd {P : Measure Ω} [IsProbabilityMeasure P]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
    {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ)
    {D : Ω → L → L → ℝ} (hD_m : ∀ r s, StronglyMeasurable[ℱ n] (fun ω ↦ D ω r s))
    (hB_ex : ∃ B : ℝ, ∀ᵐ ω ∂P, ∀ r s, |D ω r s| ≤ B) (v : I → L)
    {muHat : Ω → G → ℝ} (hmu_m : ∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ muHat ω g))
    (hC_ex : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g, |muHat ω g| ≤ C)
    {M : ℝ} (hpi_bdd : ∀ᵐ ω ∂P, ∀ g, 0 < remSize pop (audited n ω) g →
      (remSize pop (audited n ω) g : ℝ) / pi n ω g ≤ M) :
    MemLp (fun ω ↦ generalIpwObsAt pop (D ω) v (audited n ω) (muHat ω) (pi n ω) (rec n ω)) 2 P := by
  obtain ⟨B, hB⟩ := hB_ex
  obtain ⟨C, hC⟩ := hC_ex
  have hZ_m := hAudit.stronglyMeasurable_generalIpwObs n hD_m v hmu_m
  let R := (max B 0 + max C 0) + (max M 0 / (Fintype.card I : ℝ)) * (max B 0 + max C 0)
  refine MemLp.of_bound ((hZ_m.mono (ℱ.le (n + 1))).aestronglyMeasurable) R ?_
  have hpi_all := ae_all_iff.mpr (hAudit.pi_pos_of_rem_pos n)
  filter_upwards [hB, hC, hpi_bdd, hpi_all] with ω hBω hCω hMω hpi_pos
  have hN := card_I_pos pop
  have htheta_bd : |((∑ i ∈ audited n ω, D ω (pop.submitted i) (v i)) +
      ∑ g : G, (remSize pop (audited n ω) g : ℝ) * muHat ω g) / (Fintype.card I : ℝ)| ≤
      max B 0 + max C 0 := by
    have ha : |∑ i ∈ audited n ω, D ω (pop.submitted i) (v i)| ≤
        ((audited n ω).card : ℝ) * max B 0 :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ (hBω _ _).trans (le_max_left B 0)).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul]))
    have hb : |∑ g : G, (remSize pop (audited n ω) g : ℝ) * muHat ω g| ≤
        ((Fintype.card I : ℝ) - ((audited n ω).card : ℝ)) * max C 0 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ g : G, |(remSize pop (audited n ω) g : ℝ) * muHat ω g|
          ≤ ∑ g : G, (remSize pop (audited n ω) g : ℝ) * max C 0 :=
            Finset.sum_le_sum fun g _ ↦ by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              exact mul_le_mul_of_nonneg_left ((hCω g).trans (le_max_left _ _)) (Nat.cast_nonneg _)
        _ = ((Fintype.card I : ℝ) - ((audited n ω).card : ℝ)) * max C 0 := by
            rw [← Finset.sum_mul, sum_remSize_cast]
    have hcard_le : ((audited n ω).card : ℝ) ≤ Fintype.card I := by
      exact_mod_cast (audited n ω).card_le_univ
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    exact (abs_add_le _ _).trans ((add_le_add ha hb).trans (by
      nlinarith [le_max_right B 0, le_max_right C 0,
        Nat.cast_nonneg (α := ℝ) (audited n ω).card]))
  have hcorr_bd : |((remSize pop (audited n ω) (pop.stratum (rec n ω)) : ℝ) /
      ((Fintype.card I : ℝ) * pi n ω (pop.stratum (rec n ω)))) *
      (D ω (pop.submitted (rec n ω)) (v (rec n ω)) - muHat ω (pop.stratum (rec n ω)))| ≤
      (max M 0 / (Fintype.card I : ℝ)) * (max B 0 + max C 0) := by
    rw [abs_mul]
    have hd : |D ω (pop.submitted (rec n ω)) (v (rec n ω)) - muHat ω (pop.stratum (rec n ω))| ≤
        max B 0 + max C 0 :=
      (abs_sub _ _).trans (add_le_add ((hBω _ _).trans (le_max_left _ _))
        ((hCω _).trans (le_max_left _ _)))
    have hw : |(remSize pop (audited n ω) (pop.stratum (rec n ω)) : ℝ) /
        ((Fintype.card I : ℝ) * pi n ω (pop.stratum (rec n ω)))| ≤
        max M 0 / (Fintype.card I : ℝ) := by
      by_cases hr0 : remSize pop (audited n ω) (pop.stratum (rec n ω)) = 0
      · simp only [hr0, Nat.cast_zero, zero_div, abs_zero]
        exact div_nonneg (le_max_right _ _) hN.le
      · have hr_pos : 0 < remSize pop (audited n ω) (pop.stratum (rec n ω)) :=
          Nat.pos_of_ne_zero hr0
        have hpi := hpi_pos (pop.stratum (rec n ω)) hr_pos
        rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_pos hN hpi).le),
          show (remSize pop (audited n ω) (pop.stratum (rec n ω)) : ℝ) /
            ((Fintype.card I : ℝ) * pi n ω (pop.stratum (rec n ω))) =
            ((remSize pop (audited n ω) (pop.stratum (rec n ω)) : ℝ) /
              pi n ω (pop.stratum (rec n ω))) / (Fintype.card I : ℝ) by ring]
        exact div_le_div_of_nonneg_right ((hMω _ hr_pos).trans (le_max_left _ _)) hN.le
    exact mul_le_mul hw hd (abs_nonneg _) (div_nonneg (le_max_right _ _) hN.le)
  rw [Real.norm_eq_abs, generalIpwObsAt_def]
  exact (abs_add_le _ _).trans (add_le_add htheta_bd hcorr_bd)

/-- **Entropy PAS (`alg:entropy`) step preservation theorem**: at audit step `n`, if `pi n`
follows `entropyPasAllocation` for the smoothed plug-in cross-entropy reference `r_t`
(`η ∈ (0, 1]`), then:
1. `r_t` is `ℱ n`-measurable, lies in `[η / |L|, 1]^L`, and sums to `1`, and `ψ_t` is
   `ℱ n`-measurable in `[0, log (|L| / η)]^L`;
2. `μ̂_{g,t}` and `σ̂_{g,t}` are `ℱ n`-measurable and nonnegative;
3. `Z^U_t` is `ℱ (n+1)`-measurable, `Z^U_t ∈ L²(P)`, and `E[Z^U_t | ℱ n] =ᵐ CE(p⋆, r_t) ≥ H⋆`;
4. for any candidate `p ∈ Δ^{L-1}`, `Z_t(p)` is `ℱ (n+1)`-measurable, `Z_t(p) ∈ L²(P)`, and
   `E[Z_t(p) | ℱ n] =ᵐ CE(p⋆, p̃)` (`≤ H⋆ + c` at `p = p⋆`);
5. for any `ℱ n`-measurable bounded capped stakes `lamU`, `lamL` and `L²(P)` prior e-values
   `EU`, `EL ≥ 0`, the multiplicative updates preserve integrability and supermartingale drift;
6. the 5% relative margin stopping rule satisfies `relMarginOfError (exp L) (exp U) ≤ 0.05 ↔
   U - L ≤ log (21 / 19)`. -/
theorem entropyStep_preservation [DecidableEq L] {P : Measure Ω} [IsProbabilityMeasure P]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
    {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ)
    (v : I → L) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {q : Ω → G → L → ℝ} (hq_m : ∀ g s, StronglyMeasurable[ℱ n] (fun ω ↦ q ω g s))
    (hq_nn : ∀ᵐ ω ∂P, ∀ g s, 0 ≤ q ω g s) (hq_sum : ∀ᵐ ω ∂P, ∀ g, ∑ s : L, q ω g s = 1)
    (hpi_eq : ∀ᵐ ω ∂P, ∀ g,
      let D : L → L → ℝ := fun _ s ↦ refCrossCoeff η (plugInProp pop v (audited n ω) (q ω)) s
      pi n ω g = entropyPasAllocation pop (audited n ω) (predStratumMean pop D (q ω))
        (predStratumStd pop D (q ω)) g)
    {lamU lamL EU EL : Ω → ℝ} (hlu_m : StronglyMeasurable[ℱ n] lamU)
    (hlu_nn : ∀ᵐ ω ∂P, 0 ≤ lamU ω) (hlu_bdd : ∃ B : ℝ, ∀ᵐ ω ∂P, |lamU ω| ≤ B)
    (hll_m : StronglyMeasurable[ℱ n] lamL) (hll_nn : ∀ᵐ ω ∂P, 0 ≤ lamL ω)
    (hll_bdd : ∃ B : ℝ, ∀ᵐ ω ∂P, |lamL ω| ≤ B)
    (hEu_m : StronglyMeasurable[ℱ n] EU) (hEu_nn : ∀ᵐ ω ∂P, 0 ≤ EU ω) (hEu2 : MemLp EU 2 P)
    (hEl_m : StronglyMeasurable[ℱ n] EL) (hEl_nn : ∀ᵐ ω ∂P, 0 ≤ EL ω) (hEl2 : MemLp EL 2 P) :
    let pstar : L → ℝ := correctedProp (fun r₀ s ↦ (confusionMatrix pop v r₀ s : ℝ))
    let Hstar : ℝ := shannonVec pstar
    let r : Ω → L → ℝ := fun ω ↦ smoothedRef η (plugInProp pop v (audited n ω) (q ω))
    let psi : Ω → L → ℝ := fun ω ↦ refCrossCoeff η (plugInProp pop v (audited n ω) (q ω))
    let muHat : Ω → G → ℝ := fun ω ↦ predStratumMean pop (fun _ s ↦ psi ω s) (q ω)
    let sigmaHat : Ω → G → ℝ := fun ω ↦ predStratumStd pop (fun _ s ↦ psi ω s) (q ω)
    let ZU : Ω → ℝ := fun ω ↦ upperEntropyObsAt pop v (audited n ω) (q ω) (r ω) (pi n ω)
      (rec n ω)
    let ZL : (L → ℝ) → Ω → ℝ := fun p ω ↦ lowerEntropyObsAt pop v (audited n ω) p (muHat ω)
      (pi n ω) (rec n ω)
    let c : ℝ := Real.log (1 + (Fintype.card L : ℝ) / (Fintype.card I : ℝ))
    (∀ s, StronglyMeasurable[ℱ n] (fun ω ↦ r ω s)) ∧
      (∀ᵐ ω ∂P, (∀ s, r ω s ∈ Set.Icc (η / (Fintype.card L : ℝ)) 1) ∧ ∑ s : L, r ω s = 1) ∧
      (∀ s, StronglyMeasurable[ℱ n] (fun ω ↦ psi ω s)) ∧
      (∀ᵐ ω ∂P, ∀ s, psi ω s ∈ Set.Icc (0 : ℝ) (Real.log ((Fintype.card L : ℝ) / η))) ∧
      (∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ muHat ω g)) ∧
      (∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ sigmaHat ω g)) ∧
      (∀ᵐ ω ∂P, ∀ g, 0 ≤ muHat ω g ∧ 0 ≤ sigmaHat ω g) ∧
      StronglyMeasurable[ℱ (n + 1)] ZU ∧
      MemLp ZU 2 P ∧
      P[ZU | ℱ n] =ᵐ[P] (fun ω ↦ crossEntropyVec pstar (r ω)) ∧
      (fun _ ↦ Hstar) ≤ᵐ[P] P[ZU | ℱ n] ∧
      (∀ p : L → ℝ, (∀ s, 0 ≤ p s) → (∑ s : L, p s = 1) →
        StronglyMeasurable[ℱ (n + 1)] (ZL p) ∧ MemLp (ZL p) 2 P ∧
        P[ZL p | ℱ n] =ᵐ[P] (fun _ ↦ crossEntropyVec pstar (smoothedCandProp (Fintype.card I : ℝ)
          p))) ∧
      P[ZL pstar | ℱ n] ≤ᵐ[P] (fun _ ↦ Hstar + c) ∧
      Integrable (fun ω ↦ EU ω * (1 - lamU ω * (ZU ω - Hstar))) P ∧
      P[(fun ω ↦ EU ω * (1 - lamU ω * (ZU ω - Hstar))) | ℱ n] ≤ᵐ[P] EU ∧
      Integrable (fun ω ↦ EL ω * (1 + lamL ω * (ZL pstar ω - Hstar - c))) P ∧
      P[(fun ω ↦ EL ω * (1 + lamL ω * (ZL pstar ω - Hstar - c))) | ℱ n] ≤ᵐ[P] EL ∧
      (∀ L0 U0 : ℝ, relMarginOfError (Real.exp L0) (Real.exp U0) ≤ (5 / 100 : ℝ) ↔
        U0 - L0 ≤ Real.log (21 / 19 : ℝ)) := by
  intro pstar Hstar r psi muHat sigmaHat ZU ZL c
  have : Nonempty L := pop.nonemptyLabels
  have hL_pos : (0 : ℝ) < Fintype.card L := Nat.cast_pos.mpr Fintype.card_pos
  have hr_m : ∀ s, StronglyMeasurable[ℱ n] (fun ω ↦ r ω s) :=
    stronglyMeasurable_smoothedRef hAudit n v η hq_m
  have hr_props : ∀ᵐ ω ∂P, (∀ s, r ω s ∈ Set.Icc (η / (Fintype.card L : ℝ)) 1) ∧
      ∑ s : L, r ω s = 1 := by
    filter_upwards [hq_nn, hq_sum] with ω hnn hsum
    exact ⟨fun s ↦ smoothedRef_bounds hη0.le hη1 (plugInProp_nonneg pop v (audited n ω) hnn)
      (sum_plugInProp pop v (audited n ω) hsum) s,
      sum_smoothedRef η (sum_plugInProp pop v (audited n ω) hsum)⟩
  have hpsi_m : ∀ s, StronglyMeasurable[ℱ n] (fun ω ↦ psi ω s) := fun s ↦ by
    dsimp only [psi]; simp_rw [refCrossCoeff_def]
    exact (Real.measurable_log.comp (measurable_const.div (hr_m s).measurable)).stronglyMeasurable
  have hpsi_icc : ∀ᵐ ω ∂P, ∀ s,
      psi ω s ∈ Set.Icc (0 : ℝ) (Real.log ((Fintype.card L : ℝ) / η)) := by
    filter_upwards [hq_nn, hq_sum] with ω hnn hsum s
    exact refCrossCoeff_mem_Icc hη0 hη1 (plugInProp_nonneg pop v (audited n ω) hnn)
      (sum_plugInProp pop v (audited n ω) hsum) s
  have hmu_m : ∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ muHat ω g) := fun g ↦ by
    dsimp only [muHat]; simp_rw [predStratumMean_def]
    exact Finset.stronglyMeasurable_fun_sum _ fun s _ ↦ (hpsi_m s).fun_mul (hq_m g s)
  have hσ_m : ∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ sigmaHat ω g) := fun g ↦ by
    dsimp only [sigmaHat]; simp_rw [predStratumStd_def, predStratumVar_def]
    exact Real.continuous_sqrt.comp_stronglyMeasurable
      (Finset.stronglyMeasurable_fun_sum _ fun s _ ↦
        (hq_m g s).fun_mul (((hpsi_m s).fun_sub (hmu_m g)).fun_pow 2))
  have hmu_σ_nn : ∀ᵐ ω ∂P, ∀ g, 0 ≤ muHat ω g ∧ 0 ≤ sigmaHat ω g := by
    filter_upwards [hq_nn, hpsi_icc] with ω hnn hpsi g
    refine ⟨?_, predStratumStd_nonneg _ _ _ g⟩
    dsimp only [muHat]; rw [predStratumMean_def]
    exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hpsi s).1 (hnn g s)
  have hq_bdd : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q ω g s| ≤ C := ⟨1, by
    filter_upwards [hq_nn, hq_sum] with ω hnn hsum g s
    have hle1 : q ω g s ≤ 1 := hsum g ▸ Finset.single_le_sum (fun x _ ↦ hnn g x) (Finset.mem_univ s)
    rw [abs_of_nonneg (hnn g s)]; exact hle1⟩
  let Bpsi := |Real.log ((Fintype.card L : ℝ) / η)|
  have hpsi_bdd : ∀ᵐ ω ∂P, ∀ s, |Real.log (1 / r ω s)| ≤ Bpsi := by
    filter_upwards [hpsi_icc] with ω hω s
    rw [show Real.log (1 / r ω s) = psi ω s from (refCrossCoeff_def _ _ _).symm,
      abs_of_nonneg (hω s).1]
    exact (hω s).2.trans (le_abs_self _)
  have hmu_bdd : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g, |muHat ω g| ≤ C := ⟨Bpsi, by
    filter_upwards [hq_nn, hq_sum, hpsi_icc] with ω hnn hsum hpsi g
    have hmu0 : 0 ≤ muHat ω g := by
      dsimp only [muHat]; rw [predStratumMean_def]
      exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hpsi s).1 (hnn g s)
    rw [abs_of_nonneg hmu0]; dsimp only [muHat]; rw [predStratumMean_def]
    calc ∑ s : L, psi ω s * q ω g s
        ≤ ∑ s : L, Bpsi * q ω g s := Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_right ((hpsi s).2.trans (le_abs_self _)) (hnn g s)
      _ = Bpsi := by rw [← Finset.mul_sum, hsum g, mul_one]⟩
  have hpi_bdd : ∀ᵐ ω ∂P, ∀ g, 0 < remSize pop (audited n ω) g →
      (remSize pop (audited n ω) g : ℝ) / pi n ω g ≤ (Fintype.card I : ℝ) / (4 / 10 : ℝ) := by
    filter_upwards [hpi_eq, hmu_σ_nn] with ω hpi hms g hg
    rw [hpi g]
    exact remSize_div_entropyPasAllocation_le pop (audited n ω) (fun k ↦ by linarith [(hms k).1])
      (fun k ↦ (hms k).2) hg
  have hZU_m : StronglyMeasurable[ℱ (n + 1)] ZU :=
    stronglyMeasurable_upperEntropyObs hAudit n v hq_m hr_m
  have hZU2 : MemLp ZU 2 P := by
    have hZU_eq : ZU = fun ω ↦ generalIpwObsAt pop (fun _ s ↦ Real.log (1 / r ω s)) v
        (audited n ω) (muHat ω) (pi n ω) (rec n ω) := funext fun ω ↦ by
      dsimp only [ZU]
      rw [upperEntropyObsAt_eq_generalIpwObsAt]
      congr 1; ext g; dsimp only [muHat]; rw [predStratumMean_def]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [mul_comm, show psi ω s = Real.log (1 / r ω s) from refCrossCoeff_def _ _ _]
    rw [hZU_eq]
    exact generalIpwObs_memLp_two_of_inv_pi_bdd hAudit n
      (fun _ _ ↦ (Real.measurable_log.comp
        (measurable_const.div (hr_m _).measurable)).stronglyMeasurable)
      ⟨Bpsi, hpsi_bdd.mono fun _ hω _ s ↦ hω s⟩ v hmu_m hmu_bdd hpi_bdd
  have hr_simplex : ∀ᵐ ω ∂P, (∀ s, 0 < r ω s) ∧ ∑ s : L, r ω s ≤ 1 := by
    filter_upwards [hr_props] with ω ⟨hbd, hsum⟩
    refine ⟨fun s ↦ lt_of_lt_of_le (div_pos hη0 hL_pos) (hbd s).1, hsum.le⟩
  have hZU_ce : P[ZU | ℱ n] =ᵐ[P] fun ω ↦ crossEntropyVec pstar (r ω) :=
    upperEntropyObs_condExp_eq hAudit n v hq_m hq_bdd hr_m ⟨Bpsi, hpsi_bdd⟩
  have hH_le_ZU : (fun _ ↦ Hstar) ≤ᵐ[P] P[ZU | ℱ n] :=
    shannonVec_le_upperEntropyObs_condExp hAudit n v hq_m hq_bdd hr_m ⟨Bpsi, hpsi_bdd⟩ hr_simplex
  have hZL_all : ∀ p : L → ℝ, (∀ s, 0 ≤ p s) → (∑ s : L, p s = 1) →
      StronglyMeasurable[ℱ (n + 1)] (ZL p) ∧ MemLp (ZL p) 2 P ∧
      P[ZL p | ℱ n] =ᵐ[P] (fun _ ↦ crossEntropyVec pstar
        (smoothedCandProp (Fintype.card I : ℝ) p)) := fun p hp0 hp1 ↦ by
    have hN := card_I_pos pop
    let Bp : ℝ := |Real.log (1 / (1 / ((Fintype.card I : ℝ) + (Fintype.card L : ℝ))))|
    have hD_bdd : ∀ᵐ (_ : Ω) ∂P, ∀ (_ : L) (s : L),
        |Real.log (1 / smoothedCandProp (Fintype.card I : ℝ) p s)| ≤ Bp := by
      refine Eventually.of_forall fun _ _ s ↦ ?_
      obtain ⟨hlo, hhi⟩ := smoothedCandProp_bounds hN hp0 hp1 s
      have hs_pos : 0 < smoothedCandProp (Fintype.card I : ℝ) p s :=
        lt_of_lt_of_le (by positivity) hlo
      have hlog_nn : 0 ≤ Real.log (1 / smoothedCandProp (Fintype.card I : ℝ) p s) :=
        Real.log_nonneg ((one_le_div hs_pos).mpr hhi)
      rw [abs_of_nonneg hlog_nn]
      have hle := Real.log_le_log (one_div_pos.mpr hs_pos)
        (one_div_le_one_div_of_le (by positivity) hlo)
      exact hle.trans (le_abs_self _)
    have hZL_eq : ZL p = fun ω ↦ generalIpwObsAt pop
        (fun _ s ↦ Real.log (1 / smoothedCandProp (Fintype.card I : ℝ) p s)) v
        (audited n ω) (muHat ω) (pi n ω) (rec n ω) := funext fun ω ↦
      lowerEntropyObsAt_eq_generalIpwObsAt pop v (audited n ω) p (muHat ω) (pi n ω) (rec n ω)
    refine ⟨stronglyMeasurable_lowerEntropyObs hAudit n v p hmu_m, ?_,
      lowerEntropyObs_condExp_eq hAudit n v p hmu_m hmu_bdd⟩
    rw [hZL_eq]
    exact generalIpwObs_memLp_two_of_inv_pi_bdd hAudit n
      (D := fun _ _ s ↦ Real.log (1 / smoothedCandProp (Fintype.card I : ℝ) p s))
      (fun _ _ ↦ stronglyMeasurable_const) ⟨Bp, hD_bdd⟩ v hmu_m hmu_bdd hpi_bdd
  have hZL_ce_le : P[ZL pstar | ℱ n] ≤ᵐ[P] fun _ ↦ Hstar + c :=
    lowerEntropyObs_condExp_true_le hAudit n v hmu_m hmu_bdd
  obtain ⟨hp0, hp1⟩ := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff
    (R := ℝ) (X := L)).mp (pstar_mem_stdSimplex pop v)
  have hZL2 : MemLp (ZL pstar) 2 P := (hZL_all pstar hp0 hp1).2.1
  have hneg_ZU2 : MemLp (fun ω ↦ -ZU ω) 2 P := hZU2.neg
  have hneg_ZU_ce : P[(fun ω ↦ -ZU ω) | ℱ n] =ᵐ[P] fun ω ↦ -crossEntropyVec pstar (r ω) := by
    have hc := condExp_neg (μ := P) ZU (ℱ n)
    filter_upwards [hc, hZU_ce] with ω h1 h2
    change P[-ZU | ℱ n] ω = _
    rw [h1, Pi.neg_apply, h2]
  have hneg_ZU_le : ∀ᵐ ω ∂P, -crossEntropyVec pstar (r ω) ≤ -Hstar + 0 := by
    filter_upwards [hH_le_ZU, hZU_ce] with ω h1 h2
    have := h1; rw [h2] at this; linarith
  obtain ⟨hEu_int0, hEu_ce0⟩ := condExp_entropyStep_le (ℱ := ℱ) n hEu_m hEu_nn hEu2 hneg_ZU2
    ⟨fun ω ↦ -crossEntropyVec pstar (r ω), hneg_ZU_ce, hneg_ZU_le⟩ hlu_m hlu_nn hlu_bdd
  have hEu_eq : (fun ω ↦ EU ω * (1 - lamU ω * (ZU ω - Hstar))) =
      fun ω ↦ EU ω * (1 + lamU ω * (-ZU ω - -Hstar - 0)) := by ext ω; ring
  obtain ⟨hEl_int, hEl_ce⟩ := condExp_entropyStep_le (ℱ := ℱ) n hEl_m hEl_nn hEl2 hZL2
    ⟨P[ZL pstar | ℱ n], EventuallyEq.rfl, hZL_ce_le⟩ hll_m hll_nn hll_bdd
  exact ⟨hr_m, hr_props, hpsi_m, hpsi_icc, hmu_m, hσ_m, hmu_σ_nn, hZU_m, hZU2, hZU_ce, hH_le_ZU,
    hZL_all, hZL_ce_le, hEu_eq ▸ hEu_int0, hEu_eq ▸ hEu_ce0, hEl_int, hEl_ce,
    fun L0 U0 ↦ relMarginOfError_exp_le_five_pct_iff L0 U0⟩

end EntropyPolicy

end Papers.arxiv_2610_33262
