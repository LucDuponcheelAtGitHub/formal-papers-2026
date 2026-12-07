module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Pham, Hoang Ta, "A Fast Hierarchical
   Splitting Approach for Non-Adaptive Learning of Random Hypergraphs", arXiv:2605.09970 (v2),
   https://arxiv.org/abs/2605.09970. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2605_09970.HierarchicalSplitting
public import Papers.arxiv_2605_09970.LevelHypergraph

/-!
# Finite Uniform Measures and Single-Round Fiber Probabilities

This module sets up the finite uniform probability spaces on single-round and multi-round
hierarchical splitting test designs and establishes the single-round collision and false-positive
bounds used in Appendix C (`\label{section:analysis_of_level_hypergraph}`) of Pham and Ta
(arXiv:2605.09970v2):

1. **Finite uniform indicator and multi-round product identities**:
   `roundUnifMeasure ℓ B` on `RoundDesign ℓ B`, `levelUnifMeasure ℓ R B` on `LevelDesign ℓ R B`,
   indicator random variables `unidentifiedTripleIndicator`, and exact `R`-fold product formulas
   `prob_notElimLevelSet` and `prob_notElimLevelSet_inter`.
2. **Single-round fiber probabilities and four-event false-positive decomposition**:
   exact collision bounds `prob_sameBucketSet_le`, `prob_sameBucketSet_eq`, and
   `prob_sameBucketSet_inter_le`, together with the four-event decomposition
   `𝒜^{(1,1)} ∪ 𝒜^{(1,2)} ∪ 𝒜^{(2,1)} ∪ 𝒜^0` bounding `ℙ[fpRoundSet L ℓ B H T]` in
   `prob_fpRoundSet_le`.

## Main declarations

- `Papers.«arxiv-2605.09970».roundUnifMeasure`, `Papers.«arxiv-2605.09970».levelUnifMeasure`:
  uniform probability measures on single-round and `R`-round level designs.
- `Papers.«arxiv-2605.09970».notElimRoundSet`, `Papers.«arxiv-2605.09970».notElimLevelSet`,
  `Papers.«arxiv-2605.09970».unidentifiedTripleIndicator`: survival events and indicator random
  variables `E_{uvw}`.
- `Papers.«arxiv-2605.09970».prob_notElimLevelSet`,
  `Papers.«arxiv-2605.09970».prob_notElimLevelSet_inter`: `R`-fold product identities across
  independent rounds.
- `Papers.«arxiv-2605.09970».prob_sameBucketSet_inter_le`,
  `Papers.«arxiv-2605.09970».prob_notElimRoundSet_eq_one_sub_add_fp`,
  `Papers.«arxiv-2605.09970».prob_fpRoundSet_le`: single-round collision and
  false-positive probability bounds.

## Source correspondence

- `appendix.tex`:
  - Section C.1 (`\label{section:analysis_of_level_hypergraph}`): single-round survival
    decomposition and four-event false-positive bound.
  - Section C.2: single-round joint collision bound `1 / B^3` for distinct triples.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory TauCeti

namespace Papers.arxiv_2605_09970

/-! ### 1. Finite uniform indicator and multi-round product identities -/

section UniformIndicators

/-- Uniform probability measure on single-round designs `RoundDesign ℓ B`. -/
noncomputable def roundUnifMeasure (ℓ B : ℕ) : Measure (RoundDesign ℓ B) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (RoundDesign ℓ B))

lemma roundUnifMeasure_def (ℓ B : ℕ) :
    roundUnifMeasure ℓ B = ProbabilityTheory.uniformOn (Set.univ : Set (RoundDesign ℓ B)) := rfl

/-- Uniform probability measure on `R`-round level designs `LevelDesign ℓ R B`. -/
noncomputable def levelUnifMeasure (ℓ R B : ℕ) : Measure (LevelDesign ℓ R B) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (LevelDesign ℓ R B))

lemma levelUnifMeasure_def (ℓ R B : ℕ) :
    levelUnifMeasure ℓ R B =
      ProbabilityTheory.uniformOn (Set.univ : Set (LevelDesign ℓ R B)) := rfl

lemma uniformOn_univ_real_finset {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (S : Finset Ω) :
    (ProbabilityTheory.uniformOn (Set.univ : Set Ω)).real (S : Set Ω) =
      (#S : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  rw [measureReal_def, ← Finset.coe_univ, ProbabilityTheory.uniformOn_apply_finset,
    Finset.univ_inter, Finset.card_univ, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- Real-valued `{0, 1}` indicator function of a finite set `S : Finset Ω`. -/
noncomputable def indFinset {Ω : Type*} (S : Finset Ω) (ω : Ω) : ℝ :=
  (S : Set Ω).indicator 1 ω

lemma memLp_indFinset {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (S : Finset Ω) :
    MemLp (indFinset S) 2 μ :=
  memLp_indicator_const 2 S.measurableSet.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top μ _))

lemma integrable_indFinset {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (S : Finset Ω) :
    Integrable (indFinset S) μ :=
  (memLp_indFinset μ S).integrable one_le_two

lemma integral_indFinset {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) (S : Finset Ω) :
    ∫ ω, indFinset S ω ∂μ = μ.real (S : Set Ω) :=
  integral_indicator_one S.measurableSet

lemma indFinset_mul {Ω : Type*} [DecidableEq Ω] (S T : Finset Ω) :
    indFinset S * indFinset T = indFinset (S ∩ T) := by
  funext ω
  dsimp only [Pi.mul_apply, indFinset]
  by_cases hS : ω ∈ S <;> by_cases hT : ω ∈ T <;> simp [hS, hT]

lemma covariance_indFinset {Ω : Type*} [DecidableEq Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (S T : Finset Ω) :
    cov[indFinset S, indFinset T; μ] =
      μ.real ((S ∩ T : Finset Ω) : Set Ω) - μ.real (S : Set Ω) * μ.real (T : Set Ω) := by
  rw [ProbabilityTheory.covariance_eq_sub (memLp_indFinset μ S) (memLp_indFinset μ T),
    indFinset_mul, integral_indFinset, integral_indFinset, integral_indFinset]

lemma variance_indFinset_le {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Finset Ω) :
    cov[indFinset S, indFinset S; μ] ≤ μ.real (S : Set Ω) := by
  classical
  rw [covariance_indFinset, Finset.inter_self]
  have hnn : 0 ≤ μ.real (S : Set Ω) * μ.real (S : Set Ω) := mul_self_nonneg _
  linarith

/-- Single-round designs `h : RoundDesign ℓ B` in which candidate triple `T` is not eliminated. -/
noncomputable def notElimRoundSet (L ℓ B : ℕ) (H : UniformHypergraph 3 (Fin (3 ^ L)))
    (T : Finset (Fin (3 ^ ℓ))) : Finset (RoundDesign ℓ B) := by
  classical
  exact Finset.univ.filter (fun h ↦ ¬ isEliminatedInRound L ℓ B H h T)

@[simp]
lemma mem_notElimRoundSet_iff {L ℓ B : ℕ} {H : UniformHypergraph 3 (Fin (3 ^ L))}
    {T : Finset (Fin (3 ^ ℓ))} {h : RoundDesign ℓ B} :
    h ∈ notElimRoundSet L ℓ B H T ↔ ¬ isEliminatedInRound L ℓ B H h T := by
  classical
  simp [notElimRoundSet]

/-- Level-`ℓ` designs `D : LevelDesign ℓ R B` in which candidate triple `T` is not eliminated. -/
noncomputable def notElimLevelSet (L ℓ R B : ℕ) (H : UniformHypergraph 3 (Fin (3 ^ L)))
    (T : Finset (Fin (3 ^ ℓ))) : Finset (LevelDesign ℓ R B) := by
  classical
  exact Finset.univ.filter (fun D ↦ ¬ isEliminatedAtLevel L ℓ R B H D T)

@[simp]
lemma mem_notElimLevelSet_iff {L ℓ R B : ℕ} {H : UniformHypergraph 3 (Fin (3 ^ L))}
    {T : Finset (Fin (3 ^ ℓ))} {D : LevelDesign ℓ R B} :
    D ∈ notElimLevelSet L ℓ R B H T ↔ ¬ isEliminatedAtLevel L ℓ R B H D T := by
  classical
  simp [notElimLevelSet]

/-- Indicator random variable `E_T` (`1` if `T` is not eliminated at level `ℓ`, `0` otherwise). -/
noncomputable def unidentifiedTripleIndicator (L ℓ R B : ℕ)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) (T : Finset (Fin (3 ^ ℓ))) :
    LevelDesign ℓ R B → ℝ :=
  indFinset (notElimLevelSet L ℓ R B H T)

lemma unidentifiedTripleIndicator_def (L ℓ R B : ℕ)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) (T : Finset (Fin (3 ^ ℓ))) :
    unidentifiedTripleIndicator L ℓ R B H T = indFinset (notElimLevelSet L ℓ R B H T) := rfl

lemma unidentifiedTripleIndicator_eq_ite (L ℓ R B : ℕ)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) (T : Finset (Fin (3 ^ ℓ)))
    (D : LevelDesign ℓ R B) [Decidable (isEliminatedAtLevel L ℓ R B H D T)] :
    unidentifiedTripleIndicator L ℓ R B H T D =
      if isEliminatedAtLevel L ℓ R B H D T then 0 else 1 := by
  dsimp only [unidentifiedTripleIndicator, indFinset]
  by_cases h : isEliminatedAtLevel L ℓ R B H D T <;> simp [h]

lemma notElimLevelSet_eq_piFinset (L ℓ R B : ℕ) (H : UniformHypergraph 3 (Fin (3 ^ L)))
    (T : Finset (Fin (3 ^ ℓ))) :
    notElimLevelSet L ℓ R B H T =
      Fintype.piFinset (fun _ : Fin R ↦ notElimRoundSet L ℓ B H T) := by
  ext D
  simp [isEliminatedAtLevel_def, Fintype.mem_piFinset]

lemma prob_notElimLevelSet (L ℓ R B : ℕ) (H : UniformHypergraph 3 (Fin (3 ^ L)))
    (T : Finset (Fin (3 ^ ℓ))) :
    (levelUnifMeasure ℓ R B).real (notElimLevelSet L ℓ R B H T : Set (LevelDesign ℓ R B)) =
      ((roundUnifMeasure ℓ B).real (notElimRoundSet L ℓ B H T : Set (RoundDesign ℓ B))) ^ R := by
  classical
  dsimp only [levelUnifMeasure, roundUnifMeasure]
  rw [uniformOn_univ_real_finset, uniformOn_univ_real_finset, notElimLevelSet_eq_piFinset,
    Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
    Nat.cast_pow, div_pow]

lemma prob_notElimLevelSet_inter (L ℓ R B : ℕ) (H : UniformHypergraph 3 (Fin (3 ^ L)))
    (T₁ T₂ : Finset (Fin (3 ^ ℓ))) :
    (levelUnifMeasure ℓ R B).real
        ((notElimLevelSet L ℓ R B H T₁ ∩ notElimLevelSet L ℓ R B H T₂ :
          Finset (LevelDesign ℓ R B)) : Set (LevelDesign ℓ R B)) =
      ((roundUnifMeasure ℓ B).real
        ((notElimRoundSet L ℓ B H T₁ ∩ notElimRoundSet L ℓ B H T₂ :
          Finset (RoundDesign ℓ B)) : Set (RoundDesign ℓ B))) ^ R := by
  classical
  dsimp only [levelUnifMeasure, roundUnifMeasure]
  have hinter : notElimLevelSet L ℓ R B H T₁ ∩ notElimLevelSet L ℓ R B H T₂ =
      Fintype.piFinset
        (fun _ : Fin R ↦ notElimRoundSet L ℓ B H T₁ ∩ notElimRoundSet L ℓ B H T₂) := by
    ext D
    simp [isEliminatedAtLevel_def, Fintype.mem_piFinset, forall_and]
  rw [uniformOn_univ_real_finset, uniformOn_univ_real_finset, hinter, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
    Nat.cast_pow, div_pow]

end UniformIndicators

/-! ### 2. Single-round fiber probabilities and four-event false-positive decomposition -/

section SingleRoundProb

/-- Single-round assignments `h : Fin N → Fin B` mapping all elements of `S` to a single test. -/
def sameBucketSet (N B : ℕ) (S : Finset (Fin N)) : Finset (Fin N → Fin B) :=
  Finset.univ.filter (fun h : Fin N → Fin B ↦ ∃ t : Fin B, ∀ x ∈ S, h x = t)

lemma card_sameBucketSet_of_nonempty {N B : ℕ} {S : Finset (Fin N)} (hS : S.Nonempty) :
    #(sameBucketSet N B S) = B * B ^ (N - #S) := by
  obtain ⟨x₀, hx₀⟩ := hS
  let F : Fin B → Finset (Fin N → Fin B) :=
    fun t ↦ Finset.univ.filter (fun h : Fin N → Fin B ↦ ∀ x ∈ S, h x = t)
  have hunion : sameBucketSet N B S = Finset.univ.biUnion F := by
    ext h
    simp only [sameBucketSet, F, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
  rw [hunion, Finset.card_biUnion]
  · calc ∑ t : Fin B, #(F t)
        = ∑ _t : Fin B, B ^ (N - #S) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          exact card_fiber_eq_on_finset N B S (fun _ ↦ t)
      _ = B * B ^ (N - #S) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro t₁ _ t₂ _ ht
    rw [Function.onFun, Finset.disjoint_left]
    intro h h1 h2
    have ht1 : h x₀ = t₁ := (Finset.mem_filter.mp h1).2 x₀ hx₀
    have ht2 : h x₀ = t₂ := (Finset.mem_filter.mp h2).2 x₀ hx₀
    exact ht (ht1.symm.trans ht2)

lemma prob_sameBucketSet_le {N B : ℕ} (hB : 1 ≤ B) {S : Finset (Fin N)} (hS : S.Nonempty) :
    (#(sameBucketSet N B S) : ℝ) / ((B ^ N : ℕ) : ℝ) ≤ 1 / (B : ℝ) ^ (#S - 1) := by
  rw [card_sameBucketSet_of_nonempty hS]
  have hSN : #S ≤ N := (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
  have hS1 : 1 ≤ #S := Finset.card_pos.mpr hS
  have hpow : B * B ^ (N - #S) * B ^ (#S - 1) = B ^ N := by
    calc B * B ^ (N - #S) * B ^ (#S - 1)
        = B ^ (1 + (N - #S) + (#S - 1)) := by rw [pow_add, pow_add, pow_one]
      _ = B ^ N := by congr 1; omega
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hpowN_pos : (0 : ℝ) < ((B ^ N : ℕ) : ℝ) := by positivity
  have hpowS_pos : (0 : ℝ) < (B : ℝ) ^ (#S - 1) := pow_pos hB_pos _
  rw [div_le_div_iff₀ hpowN_pos hpowS_pos, one_mul]
  exact_mod_cast hpow.le

lemma prob_sameBucketSet_eq {N B : ℕ} (hB : 1 ≤ B) {S : Finset (Fin N)}
    (hS3 : #S = 3) (hN3 : 3 ≤ N) :
    (#(sameBucketSet N B S) : ℝ) / ((B ^ N : ℕ) : ℝ) = 1 / (B : ℝ) ^ 2 := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  rw [card_sameBucketSet_of_nonempty hSne, hS3]
  have hpow : B ^ N = B ^ 2 * (B * B ^ (N - 3)) := by
    calc B ^ N = B ^ (3 + (N - 3)) := by rw [Nat.add_sub_of_le hN3]
      _ = B ^ 3 * B ^ (N - 3) := Nat.pow_add B 3 (N - 3)
      _ = B ^ 2 * (B * B ^ (N - 3)) := by ring
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hpow_pos : (0 : ℝ) < (B : ℝ) ^ (N - 3) := pow_pos hB_pos _
  have hpow_real : ((B ^ N : ℕ) : ℝ) = (B : ℝ) ^ 2 * ((B : ℝ) * (B : ℝ) ^ (N - 3)) := by
    exact_mod_cast hpow
  rw [hpow_real]
  push_cast
  field_simp [hB_pos.ne', hpow_pos.ne']

lemma prob_sameBucketSet_inter_le {N B : ℕ} (hB : 1 ≤ B)
    {T₁ T₂ : Finset (Fin N)} (hT₁ : #T₁ = 3) (hT₂ : #T₂ = 3) (hne : T₁ ≠ T₂) :
    (#(sameBucketSet N B T₁ ∩ sameBucketSet N B T₂) : ℝ) / ((B ^ N : ℕ) : ℝ) ≤
      1 / (B : ℝ) ^ 3 := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hpowN_pos : (0 : ℝ) < ((B ^ N : ℕ) : ℝ) := by positivity
  have hpow3_pos : (0 : ℝ) < (B : ℝ) ^ 3 := pow_pos hB_pos 3
  rw [div_le_div_iff₀ hpowN_pos hpow3_pos, one_mul]
  by_cases hdisj : Disjoint T₁ T₂
  · have hunion_card : #(T₁ ∪ T₂) = 6 := by
      rw [Finset.card_union_of_disjoint hdisj, hT₁, hT₂]
    have h6N : 6 ≤ N := by
      simpa [hunion_card] using (Finset.card_le_univ (T₁ ∪ T₂)).trans_eq (Fintype.card_fin N)
    obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < #T₁)
    obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp (by omega : 0 < #T₂)
    let F : Fin B × Fin B → Finset (Fin N → Fin B) := fun p ↦
      Finset.univ.filter (fun h : Fin N → Fin B ↦
        ∀ x ∈ T₁ ∪ T₂, h x = if x ∈ T₁ then p.1 else p.2)
    have hsub : sameBucketSet N B T₁ ∩ sameBucketSet N B T₂ ⊆ Finset.univ.biUnion F := by
      intro h hh
      obtain ⟨hh1, hh2⟩ := Finset.mem_inter.mp hh
      obtain ⟨t₁, ht₁⟩ := (Finset.mem_filter.mp hh1).2
      obtain ⟨t₂, ht₂⟩ := (Finset.mem_filter.mp hh2).2
      refine Finset.mem_biUnion.mpr ⟨(t₁, t₂), Finset.mem_univ _, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩
      rcases Finset.mem_union.mp hx with hxT₁ | hxT₂
      · simp [hxT₁, ht₁ x hxT₁]
      · have hxnot : x ∉ T₁ := Finset.disjoint_right.mp hdisj hxT₂
        simp [hxnot, ht₂ x hxT₂]
    have hcard_le : #(sameBucketSet N B T₁ ∩ sameBucketSet N B T₂) ≤ B ^ 2 * B ^ (N - 6) := by
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans_eq ?_)
      calc ∑ p : Fin B × Fin B, #(F p)
          = ∑ _p : Fin B × Fin B, B ^ (N - 6) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [card_fiber_eq_on_finset, hunion_card]
        _ = B ^ 2 * B ^ (N - 6) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              smul_eq_mul]
            ring
    have hpow : B ^ 2 * B ^ (N - 6) * B ^ 3 ≤ B ^ N := by
      calc B ^ 2 * B ^ (N - 6) * B ^ 3
          = B ^ (5 + (N - 6)) := by rw [← pow_add, ← pow_add]; congr 1; omega
        _ ≤ B ^ N := Nat.pow_le_pow_right hB (by omega)
    have hnat : #(sameBucketSet N B T₁ ∩ sameBucketSet N B T₂) * B ^ 3 ≤ B ^ N :=
      (Nat.mul_le_mul_right (B ^ 3) hcard_le).trans hpow
    exact_mod_cast hnat
  · obtain ⟨x₀, hx₀1, hx₀2⟩ := Finset.not_disjoint_iff.mp hdisj
    have h4 : 4 ≤ #(T₁ ∪ T₂) := by
      by_contra hlt
      have heq1 : T₁ = T₁ ∪ T₂ :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      have heq2 : T₂ = T₁ ∪ T₂ :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
      exact hne (heq1.trans heq2.symm)
    have hsub : sameBucketSet N B T₁ ∩ sameBucketSet N B T₂ ⊆ sameBucketSet N B (T₁ ∪ T₂) := by
      intro h hh
      obtain ⟨hh1, hh2⟩ := Finset.mem_inter.mp hh
      obtain ⟨t₁, ht₁⟩ := (Finset.mem_filter.mp hh1).2
      obtain ⟨t₂, ht₂⟩ := (Finset.mem_filter.mp hh2).2
      have ht_eq : t₁ = t₂ := (ht₁ x₀ hx₀1).symm.trans (ht₂ x₀ hx₀2)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t₁, fun x hx ↦ ?_⟩⟩
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact ht₁ x hx1
      · exact (ht₂ x hx2).trans ht_eq.symm
    have hcard_le : #(sameBucketSet N B T₁ ∩ sameBucketSet N B T₂) ≤ B * B ^ (N - #(T₁ ∪ T₂)) := by
      refine (Finset.card_le_card hsub).trans ?_
      rw [card_sameBucketSet_of_nonempty ⟨x₀, Finset.mem_union_left _ hx₀1⟩]
    have hleN : #(T₁ ∪ T₂) ≤ N :=
      (Finset.card_le_univ (T₁ ∪ T₂)).trans_eq (Fintype.card_fin N)
    have hpow : B * B ^ (N - #(T₁ ∪ T₂)) * B ^ 3 ≤ B ^ N := by
      calc B * B ^ (N - #(T₁ ∪ T₂)) * B ^ 3
          = B ^ 4 * B ^ (N - #(T₁ ∪ T₂)) := by ring
        _ = B ^ (4 + (N - #(T₁ ∪ T₂))) := (pow_add B 4 _).symm
        _ ≤ B ^ N := Nat.pow_le_pow_right hB (by omega)
    have hnat : #(sameBucketSet N B T₁ ∩ sameBucketSet N B T₂) * B ^ 3 ≤ B ^ N :=
      (Nat.mul_le_mul_right (B ^ 3) hcard_le).trans hpow
    exact_mod_cast hnat

/-- Single-round designs `h` in which candidate triple `T` is eliminated. -/
noncomputable def elimRoundSet (L ℓ B : ℕ) (H : UniformHypergraph 3 (Fin (3 ^ L)))
    (T : Finset (Fin (3 ^ ℓ))) : Finset (RoundDesign ℓ B) := by
  classical
  exact Finset.univ.filter (fun h ↦ isEliminatedInRound L ℓ B H h T)

@[simp]
lemma mem_elimRoundSet_iff {L ℓ B : ℕ} {H : UniformHypergraph 3 (Fin (3 ^ L))}
    {T : Finset (Fin (3 ^ ℓ))} {h : RoundDesign ℓ B} :
    h ∈ elimRoundSet L ℓ B H T ↔ isEliminatedInRound L ℓ B H h T := by
  classical
  simp [elimRoundSet]

lemma card_notElimRoundSet_add_card_elimRoundSet (L ℓ B : ℕ)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) (T : Finset (Fin (3 ^ ℓ))) :
    #(notElimRoundSet L ℓ B H T) + #(elimRoundSet L ℓ B H T) = B ^ (3 ^ ℓ) := by
  have hdisj : Disjoint (notElimRoundSet L ℓ B H T) (elimRoundSet L ℓ B H T) := by
    rw [Finset.disjoint_left]
    intro h h1 h2
    exact (mem_notElimRoundSet_iff.mp h1) (mem_elimRoundSet_iff.mp h2)
  have hunion : notElimRoundSet L ℓ B H T ∪ elimRoundSet L ℓ B H T = Finset.univ := by
    ext h
    simp only [Finset.mem_union, mem_notElimRoundSet_iff, mem_elimRoundSet_iff,
      Finset.mem_univ, iff_true]
    exact em' _
  simp [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Single-round false-positive designs `h` where all blocks of `T` share a test `t` yet `t`
returns a positive outcome (`true`). -/
noncomputable def fpRoundSet (L ℓ B : ℕ) (H : UniformHypergraph 3 (Fin (3 ^ L)))
    (T : Finset (Fin (3 ^ ℓ))) : Finset (RoundDesign ℓ B) :=
  sameBucketSet (3 ^ ℓ) B T \ elimRoundSet L ℓ B H T

lemma prob_notElimRoundSet_eq_one_sub_add_fp {L ℓ B : ℕ} (hℓL : ℓ ≤ L) (hB : 1 ≤ B)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) {T : Finset (Fin (3 ^ ℓ))}
    (hT3 : #T = 3) (h3pow : 3 ≤ 3 ^ ℓ) :
    (roundUnifMeasure ℓ B).real (notElimRoundSet L ℓ B H T : Set (RoundDesign ℓ B)) =
      1 - 1 / (B : ℝ) ^ 2 +
        (roundUnifMeasure ℓ B).real (fpRoundSet L ℓ B H T : Set (RoundDesign ℓ B)) := by
  classical
  have helim_sub : elimRoundSet L ℓ B H T ⊆ sameBucketSet (3 ^ ℓ) B T := by
    intro h hh
    obtain ⟨t, hsub, _⟩ := (Finset.mem_filter.mp hh).2
    rw [tripleBlocks_subset_roundTestSet_iff hℓL] at hsub
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, hsub⟩⟩
  have hcard_fp : #(fpRoundSet L ℓ B H T) + #(elimRoundSet L ℓ B H T) =
      #(sameBucketSet (3 ^ ℓ) B T) :=
    Finset.card_sdiff_add_card_eq_card helim_sub
  have hpart : #(elimRoundSet L ℓ B H T) + #(notElimRoundSet L ℓ B H T) =
      Fintype.card (RoundDesign ℓ B) := by
    rw [elimRoundSet, notElimRoundSet, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib]
    have hsum : ∑ h : RoundDesign ℓ B,
        ((if isEliminatedInRound L ℓ B H h T then 1 else 0) +
         (if ¬ isEliminatedInRound L ℓ B H h T then 1 else 0)) =
        ∑ _h : RoundDesign ℓ B, 1 := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      by_cases hh : isEliminatedInRound L ℓ B H h T <;> simp [hh]
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  have hcard_all : Fintype.card (RoundDesign ℓ B) = B ^ (3 ^ ℓ) := by simp
  dsimp only [roundUnifMeasure]
  rw [uniformOn_univ_real_finset, uniformOn_univ_real_finset, hcard_all]
  have hsb := prob_sameBucketSet_eq hB hT3 h3pow
  have hBpow_pos : (0 : ℝ) < ((B ^ (3 ^ ℓ) : ℕ) : ℝ) := by
    have : 0 < B ^ (3 ^ ℓ) := pow_pos (by omega) _
    exact_mod_cast this
  have hreal1 : (#(fpRoundSet L ℓ B H T) : ℝ) + (#(elimRoundSet L ℓ B H T) : ℝ) =
      (#(sameBucketSet (3 ^ ℓ) B T) : ℝ) := by exact_mod_cast hcard_fp
  have hreal2 : (#(elimRoundSet L ℓ B H T) : ℝ) + (#(notElimRoundSet L ℓ B H T) : ℝ) =
      ((B ^ (3 ^ ℓ) : ℕ) : ℝ) := by exact_mod_cast (hpart.trans hcard_all)
  have hnot_eq : (#(notElimRoundSet L ℓ B H T) : ℝ) =
      ((B ^ (3 ^ ℓ) : ℕ) : ℝ) - (#(sameBucketSet (3 ^ ℓ) B T) : ℝ) +
        (#(fpRoundSet L ℓ B H T) : ℝ) := by linarith
  rw [hnot_eq, add_div, sub_div, div_self hBpow_pos.ne', hsb]

private lemma not_isDefectiveBlock_of_mem_nonDefectiveTriple {L ℓ : ℕ}
    {H : UniformHypergraph 3 (Fin (3 ^ L))} {T : Finset (Fin (3 ^ ℓ))}
    (hnd : ¬ isDefectiveTripleSet L ℓ H T) {x : Fin (3 ^ ℓ)} (hx : x ∈ T) :
    ¬ IsDefectiveBlock H ℓ x := by
  rintro ⟨e, heH, hex⟩
  refine hnd ⟨e, heH, hex.trans ?_⟩
  exact Finset.subset_biUnion_of_mem (blockSet L ℓ) hx

private lemma not_isDefectivePair_of_mem_nonDefectiveTriple {L ℓ : ℕ}
    {H : UniformHypergraph 3 (Fin (3 ^ L))} {T : Finset (Fin (3 ^ ℓ))}
    (hnd : ¬ isDefectiveTripleSet L ℓ H T) {x y : Fin (3 ^ ℓ)} (hx : x ∈ T) (hy : y ∈ T) :
    ¬ IsDefectivePair H ℓ x y := by
  rintro ⟨e, heH, hexy⟩
  refine hnd ⟨e, heH, hexy.trans ?_⟩
  intro v hv
  rcases Finset.mem_union.mp hv with hvx | hvy
  · exact Finset.mem_biUnion.mpr ⟨x, hx, hvx⟩
  · exact Finset.mem_biUnion.mpr ⟨y, hy, hvy⟩

private lemma fpRoundSet_witness_mem {L ℓ B : ℕ} (hℓL : ℓ ≤ L)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) {T : Finset (Fin (3 ^ ℓ))}
    (hnd : ¬ isDefectiveTripleSet L ℓ H T) {h : RoundDesign ℓ B}
    (hh : h ∈ fpRoundSet L ℓ B H T) :
    ∃ (Z : Finset (Fin (3 ^ ℓ))) (t : Fin B),
      Disjoint T Z ∧ (∀ x ∈ T ∪ Z, h x = t) ∧
      ((#Z = 1 ∧ ∃ z, Z = {z} ∧ IsDefectiveBlock H ℓ z) ∨
       (#Z = 2 ∧ ∃ z₁ z₂, Z = {z₁, z₂} ∧ z₁ ≠ z₂ ∧ IsDefectivePair H ℓ z₁ z₂ ∧
         ¬ IsDefectiveBlock H ℓ z₁ ∧ ¬ IsDefectiveBlock H ℓ z₂) ∨
       (#Z = 3 ∧ ∃ e ∈ H.edges, Z = e.image (blockOf L ℓ)) ∨
       (#Z = 1 ∧ ∃ x ∈ T, ∃ z, Z = {z} ∧ IsDefectivePair H ℓ x z ∧
         ¬ IsDefectiveBlock H ℓ z) ∨
       (#Z = 2 ∧ ∃ x ∈ T, (∃ e ∈ H.edges, e ⊆ blockSet L ℓ x ∪ Z.biUnion (blockSet L ℓ)) ∧
         (∀ z ∈ Z, ¬ IsDefectivePair H ℓ x z) ∧
         (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → ¬ IsDefectivePair H ℓ z₁ z₂)) ∨
       (#Z = 1 ∧ ∃ P ∈ T.powersetCard 2, ∃ z, Z = {z} ∧
         (∃ e ∈ H.edges, e ⊆ P.biUnion (blockSet L ℓ) ∪ blockSet L ℓ z) ∧
         (∀ w ∈ P, ¬ IsDefectivePair H ℓ w z))) := by
  classical
  obtain ⟨hsb, hnelim⟩ := Finset.mem_sdiff.mp hh
  obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hsb).2
  have hpos : queryOutcome H (roundTestSet L ℓ B h t) = true := by
    by_cases hq : queryOutcome H (roundTestSet L ℓ B h t) = true
    · exact hq
    · have hfalse : queryOutcome H (roundTestSet L ℓ B h t) = false := by
        cases hval : queryOutcome H (roundTestSet L ℓ B h t) <;> simp_all
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨t, (tripleBlocks_subset_roundTestSet_iff hℓL).mpr ht, hfalse⟩⟩) hnelim
  obtain ⟨e, heH, hesub⟩ := (queryOutcome_eq_true_iff H _).mp hpos
  let Be : Finset (Fin (3 ^ ℓ)) := e.image (blockOf L ℓ)
  have hBe_ht : ∀ b ∈ Be, h b = t := by
    intro b hb
    obtain ⟨v, hve, rfl⟩ := Finset.mem_image.mp hb
    exact mem_roundTestSet_iff.mp (hesub hve)
  have he_Be : e ⊆ Be.biUnion (blockSet L ℓ) := by
    intro v hve
    exact Finset.mem_biUnion.mpr ⟨blockOf L ℓ v, Finset.mem_image_of_mem _ hve,
      mem_blockSet_self L ℓ v⟩
  have hBe_not_sub : ¬ Be ⊆ T := by
    intro hsubT
    refine hnd ⟨e, heH, he_Be.trans ?_⟩
    exact Finset.biUnion_subset.mpr fun b hb ↦
      Finset.subset_biUnion_of_mem (blockSet L ℓ) (hsubT hb)
  have he_ne : e.Nonempty := Finset.card_pos.mp (by rw [H.edge_card e heH]; decide)
  have hBe_pos : 0 < #Be := Finset.card_pos.mpr (he_ne.image _)
  have hBe_le : #Be ≤ 3 := Finset.card_image_le.trans_eq (H.edge_card e heH)
  let Z0 : Finset (Fin (3 ^ ℓ)) := Be \ T
  let I0 : Finset (Fin (3 ^ ℓ)) := Be ∩ T
  have hZI_union : I0 ∪ Z0 = Be := by
    ext x
    simp only [I0, Z0, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hZI_disj : Disjoint I0 Z0 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hZI_card : #I0 + #Z0 = #Be := by
    rw [← Finset.card_union_of_disjoint hZI_disj, hZI_union]
  have hZ0_pos : 1 ≤ #Z0 := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hBe_not_sub)
  have hT_Z0_disj : Disjoint T Z0 := Finset.disjoint_sdiff
  have hTZ0_ht : ∀ x ∈ T ∪ Z0, h x = t := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxT | hxZ
    · exact ht x hxT
    · exact hBe_ht x (Finset.mem_sdiff.mp hxZ).1
  by_cases hdef1 : ∃ z ∈ Z0, IsDefectiveBlock H ℓ z
  · obtain ⟨z, hzZ, hzdef⟩ := hdef1
    refine ⟨{z}, t, Finset.disjoint_singleton_right.mpr (Finset.mem_sdiff.mp hzZ).2,
      fun x hx ↦ hTZ0_ht x
        (Finset.union_subset_union_right (Finset.singleton_subset_iff.mpr hzZ) hx),
      Or.inl ⟨Finset.card_singleton z, z, rfl, hzdef⟩⟩
  push Not at hdef1
  have hZ0_cases : #Z0 = 1 ∨ #Z0 = 2 ∨ #Z0 = 3 := by omega
  rcases hZ0_cases with hZ1 | hZ2 | hZ3
  · obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hZ1
    have hzZ : z ∈ Z0 := hz_eq ▸ Finset.mem_singleton_self z
    have hz_nd : ¬ IsDefectiveBlock H ℓ z := hdef1 z hzZ
    have hI_cases : #I0 = 0 ∨ #I0 = 1 ∨ #I0 = 2 := by omega
    rcases hI_cases with hI0 | hI1 | hI2
    · have hBe_eq : Be = {z} := by
        rw [← hZI_union, Finset.card_eq_zero.mp hI0, Finset.empty_union, hz_eq]
      exact absurd ⟨e, heH, by simpa [hBe_eq] using he_Be⟩ hz_nd
    · obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hI1
      have hxI : x ∈ I0 := hx_eq ▸ Finset.mem_singleton_self x
      have hxT : x ∈ T := (Finset.mem_inter.mp hxI).2
      have hBe_eq : Be = {x, z} := by
        rw [← hZI_union, hx_eq, hz_eq, Finset.singleton_union]
      have hxz_def : IsDefectivePair H ℓ x z := ⟨e, heH, by simpa [hBe_eq] using he_Be⟩
      refine ⟨{z}, t, by simpa [hz_eq] using hT_Z0_disj,
        by simpa [hz_eq] using hTZ0_ht,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨Finset.card_singleton z, x, hxT, z, rfl, hxz_def, hz_nd⟩)))⟩
    · obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp hI2
      have hxT : x ∈ T := (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_self x {y})).2
      have hyT : y ∈ T :=
        (Finset.mem_inter.mp (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
      have hBe_eq : Be = {x, y, z} := by
        rw [← hZI_union, hxy_eq, hz_eq]
        ext w; simp
      have hxyz_def : IsDefectiveTriple H ℓ x y z := by
        refine ⟨e, heH, he_Be.trans ?_⟩
        intro v hv
        rw [hBe_eq] at hv
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with ⟨b, rfl | rfl | rfl, hvb⟩ <;> simp [hvb]
      by_cases hxz : IsDefectivePair H ℓ x z
      · refine ⟨{z}, t, by simpa [hz_eq] using hT_Z0_disj,
          by simpa [hz_eq] using hTZ0_ht,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨Finset.card_singleton z, x, hxT, z, rfl, hxz, hz_nd⟩)))⟩
      by_cases hyz : IsDefectivePair H ℓ y z
      · refine ⟨{z}, t, by simpa [hz_eq] using hT_Z0_disj,
          by simpa [hz_eq] using hTZ0_ht,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨Finset.card_singleton z, y, hyT, z, rfl, hyz, hz_nd⟩)))⟩
      let P : Finset (Fin (3 ^ ℓ)) := {x, y}
      have hP_mem : P ∈ T.powersetCard 2 := by
        refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hxy⟩
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hxT
        · rw [Finset.mem_singleton.mp hw']; exact hyT
      have he_P : ∃ e' ∈ H.edges, e' ⊆ P.biUnion (blockSet L ℓ) ∪ blockSet L ℓ z := by
        obtain ⟨e', he'H, he'sub⟩ := hxyz_def
        refine ⟨e', he'H, he'sub.trans ?_⟩
        intro v hv
        simp only [P, Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
        rcases Finset.mem_union.mp hv with hv1 | hvz
        · rcases Finset.mem_union.mp hv1 with hvx | hvy
          · exact Or.inl ⟨x, Or.inl rfl, hvx⟩
          · exact Or.inl ⟨y, Or.inr rfl, hvy⟩
        · exact Or.inr hvz
      have hnw : ∀ w ∈ P, ¬ IsDefectivePair H ℓ w z := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hxz
        · rw [Finset.mem_singleton.mp hw']; exact hyz
      refine ⟨{z}, t, by simpa [hz_eq] using hT_Z0_disj,
        by simpa [hz_eq] using hTZ0_ht,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨Finset.card_singleton z, P, hP_mem, z, rfl, he_P, hnw⟩))))⟩
  · obtain ⟨z₁, z₂, hz12, hz_eq⟩ := Finset.card_eq_two.mp hZ2
    have hz1Z : z₁ ∈ Z0 := hz_eq ▸ Finset.mem_insert_self z₁ {z₂}
    have hz2Z : z₂ ∈ Z0 := hz_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂)
    have hI_cases : #I0 = 0 ∨ #I0 = 1 := by omega
    rcases hI_cases with hI0 | hI1
    · have hBe_eq : Be = Z0 := by
        rw [← hZI_union, Finset.card_eq_zero.mp hI0, Finset.empty_union]
      have hz12_def : IsDefectivePair H ℓ z₁ z₂ := by
        refine ⟨e, heH, ?_⟩
        simpa [hBe_eq, hz_eq] using he_Be
      refine ⟨Z0, t, hT_Z0_disj, hTZ0_ht,
        Or.inr (Or.inl ⟨hZ2, z₁, z₂, hz_eq, hz12, hz12_def, hdef1 z₁ hz1Z, hdef1 z₂ hz2Z⟩)⟩
    · obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hI1
      have hxI : x ∈ I0 := hx_eq ▸ Finset.mem_singleton_self x
      have hxT : x ∈ T := (Finset.mem_inter.mp hxI).2
      have hBe_eq : Be = insert x Z0 := by rw [← hZI_union, hx_eq, Finset.singleton_union]
      by_cases hxz1 : IsDefectivePair H ℓ x z₁
      · refine ⟨{z₁}, t, Finset.disjoint_singleton_right.mpr (Finset.mem_sdiff.mp hz1Z).2,
          fun w hw ↦ hTZ0_ht w (Finset.union_subset_union_right
            (Finset.singleton_subset_iff.mpr hz1Z) hw),
          Or.inr (Or.inr (Or.inr (Or.inl ⟨Finset.card_singleton z₁, x, hxT, z₁, rfl,
            hxz1, hdef1 z₁ hz1Z⟩)))⟩
      by_cases hxz2 : IsDefectivePair H ℓ x z₂
      · refine ⟨{z₂}, t, Finset.disjoint_singleton_right.mpr (Finset.mem_sdiff.mp hz2Z).2,
          fun w hw ↦ hTZ0_ht w (Finset.union_subset_union_right
            (Finset.singleton_subset_iff.mpr hz2Z) hw),
          Or.inr (Or.inr (Or.inr (Or.inl ⟨Finset.card_singleton z₂, x, hxT, z₂, rfl,
            hxz2, hdef1 z₂ hz2Z⟩)))⟩
      by_cases hz12_pair : IsDefectivePair H ℓ z₁ z₂
      · refine ⟨Z0, t, hT_Z0_disj, hTZ0_ht,
          Or.inr (Or.inl ⟨hZ2, z₁, z₂, hz_eq, hz12, hz12_pair, hdef1 z₁ hz1Z, hdef1 z₂ hz2Z⟩)⟩
      refine ⟨Z0, t, hT_Z0_disj, hTZ0_ht,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hZ2, x, hxT,
          ⟨e, heH, by simpa [hBe_eq] using he_Be⟩, ?_, ?_⟩))))⟩
      · intro z hz
        rw [hz_eq] at hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hxz1
        · rw [Finset.mem_singleton.mp hz']; exact hxz2
      · intro w₁ hw₁ w₂ hw₂ hw12
        rw [hz_eq] at hw₁ hw₂
        rcases Finset.mem_insert.mp hw₁ with rfl | hw₁' <;>
          rcases Finset.mem_insert.mp hw₂ with rfl | hw₂'
        · exact absurd rfl hw12
        · rw [Finset.mem_singleton.mp hw₂']; exact hz12_pair
        · rw [Finset.mem_singleton.mp hw₁']; rwa [isDefectivePair_comm]
        · rw [Finset.mem_singleton.mp hw₁', Finset.mem_singleton.mp hw₂'] at hw12
          exact absurd rfl hw12
  · have hI0 : #I0 = 0 := by omega
    have hBe_eq : Be = Z0 := by
      rw [← hZI_union, Finset.card_eq_zero.mp hI0, Finset.empty_union]
    refine ⟨Z0, t, hT_Z0_disj, hTZ0_ht,
      Or.inr (Or.inr (Or.inl ⟨hZ3, e, heH, hBe_eq.symm⟩))⟩

lemma prob_fpRoundSet_le {L ℓ B : ℕ} (hB : 1 ≤ B)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) {T : Finset (Fin (3 ^ ℓ))}
    (hT3 : #T = 3) (hnd : ¬ isDefectiveTripleSet L ℓ H T) (hℓL : ℓ ≤ L) :
    (roundUnifMeasure ℓ B).real (fpRoundSet L ℓ B H T : Set (RoundDesign ℓ B)) ≤
      (nu1 H ℓ : ℝ) / (B : ℝ) ^ 3 + (nu2 H ℓ : ℝ) / (B : ℝ) ^ 4 +
        (#H.edges : ℝ) / (B : ℝ) ^ 5 + 3 * (deg11 H ℓ : ℝ) / (B : ℝ) ^ 3 +
        3 * (deg12 H ℓ : ℝ) / (B : ℝ) ^ 4 + 3 * (deg21 H ℓ : ℝ) / (B : ℝ) ^ 3 := by
  classical
  let Z_b1 : Finset (Finset (Fin (3 ^ ℓ))) :=
    (Finset.univ.filter (fun z : Fin (3 ^ ℓ) ↦ z ∉ T ∧ IsDefectiveBlock H ℓ z)).image
      (fun z ↦ ({z} : Finset (Fin (3 ^ ℓ))))
  let Z_b2 : Finset (Finset (Fin (3 ^ ℓ))) :=
    (Finset.univ.powersetCard 2).filter (fun Z ↦ Disjoint T Z ∧
      ∃ z₁ z₂, Z = {z₁, z₂} ∧ IsDefectivePair H ℓ z₁ z₂ ∧
        ¬ IsDefectiveBlock H ℓ z₁ ∧ ¬ IsDefectiveBlock H ℓ z₂)
  let Z_b3 : Finset (Finset (Fin (3 ^ ℓ))) :=
    (H.edges.image (fun e ↦ e.image (blockOf L ℓ))).filter (fun Z ↦ Disjoint T Z ∧ #Z = 3)
  let Z_a11 : Finset (Finset (Fin (3 ^ ℓ))) :=
    T.biUnion (fun x ↦
      ((Finset.univ.erase x).filter (fun z ↦
        z ∉ T ∧ IsDefectivePair H ℓ x z ∧ ¬ IsDefectiveBlock H ℓ z)).image
        (fun z ↦ ({z} : Finset (Fin (3 ^ ℓ)))))
  let Z_a12 : Finset (Finset (Fin (3 ^ ℓ))) :=
    T.biUnion (fun x ↦
      ((Finset.univ.erase x).powersetCard 2).filter (fun Z ↦ Disjoint T Z ∧
        (∃ e ∈ H.edges, e ⊆ blockSet L ℓ x ∪ Z.biUnion (blockSet L ℓ)) ∧
        (∀ z ∈ Z, ¬ IsDefectivePair H ℓ x z) ∧
        (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → ¬ IsDefectivePair H ℓ z₁ z₂)))
  let Z_a21 : Finset (Finset (Fin (3 ^ ℓ))) :=
    (T.powersetCard 2).biUnion (fun P ↦
      (Finset.univ.filter (fun z : Fin (3 ^ ℓ) ↦ z ∉ T ∧
        (∃ e ∈ H.edges, e ⊆ P.biUnion (blockSet L ℓ) ∪ blockSet L ℓ z) ∧
        (∀ w ∈ P, ¬ IsDefectivePair H ℓ w z))).image
        (fun z ↦ ({z} : Finset (Fin (3 ^ ℓ)))))
  have hcard_b1 : #Z_b1 ≤ nu1 H ℓ := by
    refine Finset.card_image_le.trans ?_
    rw [nu1_def]
    exact Finset.card_le_card fun z hz ↦
      (@Finset.mem_filter _ _ (Classical.decPred _) _).mpr
        ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.2⟩
  have hcard_b2 : #Z_b2 ≤ nu2 H ℓ := by
    rw [nu2_def]
    refine Finset.card_le_card fun Z hZ ↦ ?_
    obtain ⟨hZpow, _, z₁, z₂, rfl, hpair, hn1, hn2⟩ := Finset.mem_filter.mp hZ
    exact (@Finset.mem_filter _ _ (Classical.decPred _) _).mpr
      ⟨hZpow, z₁, z₂, rfl, hpair, hn1, hn2⟩
  have hcard_b3 : #Z_b3 ≤ #H.edges :=
    (Finset.card_filter_le _ _).trans Finset.card_image_le
  have hcard_a11 : #Z_a11 ≤ 3 * deg11 H ℓ := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ x ∈ T, #(((Finset.univ.erase x).filter (fun z ↦
            z ∉ T ∧ IsDefectivePair H ℓ x z ∧ ¬ IsDefectiveBlock H ℓ z)).image
            (fun z ↦ ({z} : Finset (Fin (3 ^ ℓ)))))
        ≤ ∑ _x ∈ T, deg11 H ℓ := by
          refine Finset.sum_le_sum fun x hxT ↦ Finset.card_image_le.trans ?_
          have hxnd : ¬ IsDefectiveBlock H ℓ x :=
            not_isDefectiveBlock_of_mem_nonDefectiveTriple hnd hxT
          refine (Finset.card_le_card fun z hz ↦ ?_).trans
            (deg11_le_iff.mp le_rfl x hxnd)
          obtain ⟨hzx, _, hpair, hznd⟩ := Finset.mem_filter.mp hz
          exact (@Finset.mem_filter _ _ (Classical.decPred _) _).mpr ⟨hzx, hpair, hznd⟩
      _ = 3 * deg11 H ℓ := by rw [Finset.sum_const, smul_eq_mul, hT3]
  have hcard_a12 : #Z_a12 ≤ 3 * deg12 H ℓ := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ x ∈ T, #(((Finset.univ.erase x).powersetCard 2).filter (fun Z ↦ Disjoint T Z ∧
            (∃ e ∈ H.edges, e ⊆ blockSet L ℓ x ∪ Z.biUnion (blockSet L ℓ)) ∧
            (∀ z ∈ Z, ¬ IsDefectivePair H ℓ x z) ∧
            (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → ¬ IsDefectivePair H ℓ z₁ z₂)))
        ≤ ∑ _x ∈ T, deg12 H ℓ := by
          refine Finset.sum_le_sum fun x hxT ↦ ?_
          have hxnd : ¬ IsDefectiveBlock H ℓ x :=
            not_isDefectiveBlock_of_mem_nonDefectiveTriple hnd hxT
          refine (Finset.card_le_card fun Z hZ ↦ ?_).trans
            (deg12_le_iff.mp le_rfl x hxnd)
          obtain ⟨hZpow, _, ⟨e, heH, hesub⟩, hnx, hnz⟩ := Finset.mem_filter.mp hZ
          have hZ2 : #Z = 2 := (Finset.mem_powersetCard.mp hZpow).2
          obtain ⟨z₁, z₂, hz12, rfl⟩ := Finset.card_eq_two.mp hZ2
          refine (@Finset.mem_filter _ _ (Classical.decPred _) _).mpr
            ⟨hZpow, z₁, z₂, rfl, ⟨e, heH, ?_⟩, ?_, ?_, ?_⟩
          · refine hesub.trans ?_
            intro v hv
            simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert,
              Finset.mem_singleton] at hv ⊢
            rcases hv with hvx | ⟨b, rfl | rfl, hvb⟩
            · exact Or.inl (Or.inl hvx)
            · exact Or.inl (Or.inr hvb)
            · exact Or.inr hvb
          · exact hnx z₁ (Finset.mem_insert_self z₁ {z₂})
          · exact hnx z₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂))
          · exact hnz z₁ (Finset.mem_insert_self z₁ {z₂})
              z₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂)) hz12
      _ = 3 * deg12 H ℓ := by rw [Finset.sum_const, smul_eq_mul, hT3]
  have hcard_a21 : #Z_a21 ≤ 3 * deg21 H ℓ := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ P ∈ T.powersetCard 2, #((Finset.univ.filter (fun z : Fin (3 ^ ℓ) ↦ z ∉ T ∧
            (∃ e ∈ H.edges, e ⊆ P.biUnion (blockSet L ℓ) ∪ blockSet L ℓ z) ∧
            (∀ w ∈ P, ¬ IsDefectivePair H ℓ w z))).image
            (fun z ↦ ({z} : Finset (Fin (3 ^ ℓ)))))
        ≤ ∑ _P ∈ T.powersetCard 2, deg21 H ℓ := by
          refine Finset.sum_le_sum fun P hP ↦ Finset.card_image_le.trans ?_
          obtain ⟨hPT, hP2⟩ := Finset.mem_powersetCard.mp hP
          obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP2
          have hxT : x ∈ T := hPT (Finset.mem_insert_self x {y})
          have hyT : y ∈ T := hPT (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
          have hxy_nd : ¬ IsDefectivePair H ℓ x y :=
            not_isDefectivePair_of_mem_nonDefectiveTriple hnd hxT hyT
          refine (Finset.card_le_card fun z hz ↦ ?_).trans
            (deg21_le_iff.mp le_rfl x y hxy hxy_nd)
          obtain ⟨_, hzT, ⟨e, heH, hesub⟩, hnw⟩ := Finset.mem_filter.mp hz
          have hzx : z ≠ x := fun h ↦ hzT (h ▸ hxT)
          have hzy : z ≠ y := fun h ↦ hzT (h ▸ hyT)
          refine (@Finset.mem_filter _ _ (Classical.decPred _) _).mpr
            ⟨Finset.mem_erase.mpr ⟨hzy,
              Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩⟩, ⟨e, heH, ?_⟩, ?_, ?_⟩
          · refine hesub.trans ?_
            intro v hv
            rcases Finset.mem_union.mp hv with hvP | hvz
            · obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp hvP
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvw)
              · rw [Finset.mem_singleton.mp hw'] at hvw
                exact Finset.mem_union_left _ (Finset.mem_union_right _ hvw)
            · exact Finset.mem_union_right _ hvz
          · exact hnw x (Finset.mem_insert_self x {y})
          · exact hnw y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      _ = 3 * deg21 H ℓ := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hT3]
          norm_num
  have hcover : fpRoundSet L ℓ B H T ⊆
      (Z_b1 ∪ Z_b2 ∪ Z_b3 ∪ Z_a11 ∪ Z_a12 ∪ Z_a21).biUnion
        (fun Z ↦ sameBucketSet (3 ^ ℓ) B (T ∪ Z)) := by
    intro h hh
    obtain ⟨Z, t, hdisj, ht, hcases⟩ := fpRoundSet_witness_mem hℓL H hnd hh
    have hmem_sb : h ∈ sameBucketSet (3 ^ ℓ) B (T ∪ Z) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, ht⟩⟩
    refine Finset.mem_biUnion.mpr ⟨Z, ?_, hmem_sb⟩
    rcases hcases with ⟨_, z, rfl, hzdef⟩ | ⟨_, z₁, z₂, rfl, hz12, hpair, hn1, hn2⟩ |
      ⟨hZ3, e, heH, rfl⟩ | ⟨_, x, hxT, z, rfl, hpair, hznd⟩ |
      ⟨hZ2, x, hxT, hesub, hnx, hnz⟩ | ⟨_, P, hP, z, rfl, hesub, hnw⟩
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))))
      exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.disjoint_singleton_right.mp hdisj, hzdef⟩, rfl⟩
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))))
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        Finset.card_pair hz12⟩, hdisj, z₁, z₂, rfl, hpair, hn1, hn2⟩
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ ?_)))
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ heH, hdisj, hZ3⟩
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
      have hzx : z ≠ x := fun h ↦ Finset.disjoint_singleton_right.mp hdisj (h ▸ hxT)
      exact Finset.mem_biUnion.mpr ⟨x, hxT, Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ _⟩,
          Finset.disjoint_singleton_right.mp hdisj, hpair, hznd⟩, rfl⟩⟩
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      have hZsub : Z ⊆ Finset.univ.erase x := fun w hw ↦
        Finset.mem_erase.mpr ⟨fun h ↦ Finset.disjoint_left.mp hdisj hxT (h ▸ hw), Finset.mem_univ _⟩
      exact Finset.mem_biUnion.mpr ⟨x, hxT, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hZsub, hZ2⟩, hdisj, hesub, hnx, hnz⟩⟩
    · refine Finset.mem_union_right _ ?_
      exact Finset.mem_biUnion.mpr ⟨P, hP, Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.disjoint_singleton_right.mp hdisj, hesub, hnw⟩, rfl⟩⟩
  have hsum_bound : ∀ (F : Finset (Finset (Fin (3 ^ ℓ)))) (k : ℕ),
      (∀ Z ∈ F, Disjoint T Z ∧ #Z = k) →
      (∑ Z ∈ F, (#(sameBucketSet (3 ^ ℓ) B (T ∪ Z)) : ℝ) / ((B ^ (3 ^ ℓ) : ℕ) : ℝ)) ≤
        (#F : ℝ) / (B : ℝ) ^ (2 + k) := by
    intro F k hFk
    calc ∑ Z ∈ F, (#(sameBucketSet (3 ^ ℓ) B (T ∪ Z)) : ℝ) / ((B ^ (3 ^ ℓ) : ℕ) : ℝ)
        ≤ ∑ _Z ∈ F, 1 / (B : ℝ) ^ (2 + k) := by
          refine Finset.sum_le_sum fun Z hZ ↦ ?_
          obtain ⟨hdisj, hZk⟩ := hFk Z hZ
          have hcard : #(T ∪ Z) - 1 = 2 + k := by
            rw [Finset.card_union_of_disjoint hdisj, hT3, hZk]
            omega
          have hne : (T ∪ Z).Nonempty := by
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #T)
            exact ⟨x, Finset.mem_union_left _ hx⟩
          simpa [hcard] using prob_sameBucketSet_le hB hne
      _ = (#F : ℝ) / (B : ℝ) ^ (2 + k) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hfp_le : (roundUnifMeasure ℓ B).real (fpRoundSet L ℓ B H T : Set (RoundDesign ℓ B)) ≤
      (∑ Z ∈ Z_b1, (#(sameBucketSet (3 ^ ℓ) B (T ∪ Z)) : ℝ) / ((B ^ (3 ^ ℓ) : ℕ) : ℝ)) +
      (∑ Z ∈ Z_b2, (#(sameBucketSet (3 ^ ℓ) B (T ∪ Z)) : ℝ) / ((B ^ (3 ^ ℓ) : ℕ) : ℝ)) +
      (∑ Z ∈ Z_b3, (#(sameBucketSet (3 ^ ℓ) B (T ∪ Z)) : ℝ) / ((B ^ (3 ^ ℓ) : ℕ) : ℝ)) +
      (∑ Z ∈ Z_a11, (#(sameBucketSet (3 ^ ℓ) B (T ∪ Z)) : ℝ) / ((B ^ (3 ^ ℓ) : ℕ) : ℝ)) +
      (∑ Z ∈ Z_a12, (#(sameBucketSet (3 ^ ℓ) B (T ∪ Z)) : ℝ) / ((B ^ (3 ^ ℓ) : ℕ) : ℝ)) +
      (∑ Z ∈ Z_a21, (#(sameBucketSet (3 ^ ℓ) B (T ∪ Z)) : ℝ) / ((B ^ (3 ^ ℓ) : ℕ) : ℝ)) := by
    dsimp only [roundUnifMeasure]
    rw [uniformOn_univ_real_finset]
    have hcard_all : Fintype.card (RoundDesign ℓ B) = B ^ (3 ^ ℓ) := by simp
    rw [hcard_all]
    have hBpow_pos : (0 : ℝ) < ((B ^ (3 ^ ℓ) : ℕ) : ℝ) := by
      have : 0 < B ^ (3 ^ ℓ) := pow_pos (by omega) _
      exact_mod_cast this
    have hc1 : (#(fpRoundSet L ℓ B H T) : ℝ) ≤
        ∑ Z ∈ Z_b1 ∪ Z_b2 ∪ Z_b3 ∪ Z_a11 ∪ Z_a12 ∪ Z_a21,
          (#(sameBucketSet (3 ^ ℓ) B (T ∪ Z)) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have hc2 : (∑ Z ∈ Z_b1 ∪ Z_b2 ∪ Z_b3 ∪ Z_a11 ∪ Z_a12 ∪ Z_a21,
          (#(sameBucketSet (3 ^ ℓ) B (T ∪ Z)) : ℝ)) ≤
        (∑ Z ∈ Z_b1, (#(sameBucketSet (3 ^ ℓ) B (T ∪ Z)) : ℝ)) +
        (∑ Z ∈ Z_b2, (#(sameBucketSet (3 ^ ℓ) B (T ∪ Z)) : ℝ)) +
        (∑ Z ∈ Z_b3, (#(sameBucketSet (3 ^ ℓ) B (T ∪ Z)) : ℝ)) +
        (∑ Z ∈ Z_a11, (#(sameBucketSet (3 ^ ℓ) B (T ∪ Z)) : ℝ)) +
        (∑ Z ∈ Z_a12, (#(sameBucketSet (3 ^ ℓ) B (T ∪ Z)) : ℝ)) +
        (∑ Z ∈ Z_a21, (#(sameBucketSet (3 ^ ℓ) B (T ∪ Z)) : ℝ)) := by
      have hstep : ∀ F₁ F₂ : Finset (Finset (Fin (3 ^ ℓ))),
          (∑ Z ∈ F₁ ∪ F₂, (#(sameBucketSet (3 ^ ℓ) B (T ∪ Z)) : ℝ)) ≤
            (∑ Z ∈ F₁, (#(sameBucketSet (3 ^ ℓ) B (T ∪ Z)) : ℝ)) +
            (∑ Z ∈ F₂, (#(sameBucketSet (3 ^ ℓ) B (T ∪ Z)) : ℝ)) := by
        intro F₁ F₂
        have := Finset.sum_union_inter (s₁ := F₁) (s₂ := F₂)
          (f := fun Z ↦ (#(sameBucketSet (3 ^ ℓ) B (T ∪ Z)) : ℝ))
        have hnn : 0 ≤ ∑ Z ∈ F₁ ∩ F₂, (#(sameBucketSet (3 ^ ℓ) B (T ∪ Z)) : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        linarith
      linarith [hstep (Z_b1 ∪ Z_b2 ∪ Z_b3 ∪ Z_a11 ∪ Z_a12) Z_a21,
        hstep (Z_b1 ∪ Z_b2 ∪ Z_b3 ∪ Z_a11) Z_a12,
        hstep (Z_b1 ∪ Z_b2 ∪ Z_b3) Z_a11,
        hstep (Z_b1 ∪ Z_b2) Z_b3,
        hstep Z_b1 Z_b2]
    have hdiv := div_le_div_of_nonneg_right (hc1.trans hc2) hBpow_pos.le
    simpa [add_div, Finset.sum_div] using hdiv
  have hb1_s := hsum_bound Z_b1 1 (by
    intro Z hZ
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hZ
    exact ⟨Finset.disjoint_singleton_right.mpr (Finset.mem_filter.mp hz).2.1,
      Finset.card_singleton z⟩)
  have hb2_s := hsum_bound Z_b2 2 (by
    intro Z hZ
    obtain ⟨hpow, hdisj, _⟩ := Finset.mem_filter.mp hZ
    exact ⟨hdisj, (Finset.mem_powersetCard.mp hpow).2⟩)
  have hb3_s := hsum_bound Z_b3 3 (by
    intro Z hZ
    exact (Finset.mem_filter.mp hZ).2)
  have ha11_s := hsum_bound Z_a11 1 (by
    intro Z hZ
    obtain ⟨x, _, hZ'⟩ := Finset.mem_biUnion.mp hZ
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hZ'
    exact ⟨Finset.disjoint_singleton_right.mpr (Finset.mem_filter.mp hz).2.1,
      Finset.card_singleton z⟩)
  have ha12_s := hsum_bound Z_a12 2 (by
    intro Z hZ
    obtain ⟨x, _, hZ'⟩ := Finset.mem_biUnion.mp hZ
    obtain ⟨hpow, hdisj, _⟩ := Finset.mem_filter.mp hZ'
    exact ⟨hdisj, (Finset.mem_powersetCard.mp hpow).2⟩)
  have ha21_s := hsum_bound Z_a21 1 (by
    intro Z hZ
    obtain ⟨P, _, hZ'⟩ := Finset.mem_biUnion.mp hZ
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hZ'
    exact ⟨Finset.disjoint_singleton_right.mpr (Finset.mem_filter.mp hz).2.1,
      Finset.card_singleton z⟩)
  have hBpow3 : (0 : ℝ) < (B : ℝ) ^ 3 := by positivity
  have hBpow4 : (0 : ℝ) < (B : ℝ) ^ 4 := by positivity
  have hBpow5 : (0 : ℝ) < (B : ℝ) ^ 5 := by positivity
  have h1 : (#Z_b1 : ℝ) / (B : ℝ) ^ 3 ≤ (nu1 H ℓ : ℝ) / (B : ℝ) ^ 3 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcard_b1) hBpow3.le
  have h2 : (#Z_b2 : ℝ) / (B : ℝ) ^ 4 ≤ (nu2 H ℓ : ℝ) / (B : ℝ) ^ 4 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcard_b2) hBpow4.le
  have h3 : (#Z_b3 : ℝ) / (B : ℝ) ^ 5 ≤ (#H.edges : ℝ) / (B : ℝ) ^ 5 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcard_b3) hBpow5.le
  have h4 : (#Z_a11 : ℝ) / (B : ℝ) ^ 3 ≤ 3 * (deg11 H ℓ : ℝ) / (B : ℝ) ^ 3 := by
    have : (#Z_a11 : ℝ) ≤ 3 * (deg11 H ℓ : ℝ) := by exact_mod_cast hcard_a11
    exact div_le_div_of_nonneg_right this hBpow3.le
  have h5 : (#Z_a12 : ℝ) / (B : ℝ) ^ 4 ≤ 3 * (deg12 H ℓ : ℝ) / (B : ℝ) ^ 4 := by
    have : (#Z_a12 : ℝ) ≤ 3 * (deg12 H ℓ : ℝ) := by exact_mod_cast hcard_a12
    exact div_le_div_of_nonneg_right this hBpow4.le
  have h6 : (#Z_a21 : ℝ) / (B : ℝ) ^ 3 ≤ 3 * (deg21 H ℓ : ℝ) / (B : ℝ) ^ 3 := by
    have : (#Z_a21 : ℝ) ≤ 3 * (deg21 H ℓ : ℝ) := by exact_mod_cast hcard_a21
    exact div_le_div_of_nonneg_right this hBpow3.le
  linarith

end SingleRoundProb

end Papers.arxiv_2605_09970
