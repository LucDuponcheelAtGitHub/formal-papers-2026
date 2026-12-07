module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Clow, "MAD Phase Transitions in
   the Oriented Chromatic Number", arXiv:2607.22915, https://arxiv.org/abs/2607.22915. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22915.Defs

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Existence of Small `(k, t)`-Comprehensive Oriented Graphs

This module formalizes the probabilistic existence construction from Section 3.2 of Alexander Clow,
*MAD Phase Transitions in the Oriented Chromatic Number* (`arXiv:2607.22915`):

- **Uniform random tournament model**: `randomTournament`, orienting each unordered pair of
  vertices in `Fin N` independently with probability `1 / 2` via a product Bernoulli measure.
- **Binomial signature counts**: for every ordered `k`-tuple `u : Fin k ↪ Fin N` and sign vector
  `a : SignVec k`, the signature indicator variables across `z ∉ range u` are mutually
  independent `Ber(1, 0, (1 / 2) ^ k)` random variables, so their sum has law
  `Bin(N - k, (1 / 2) ^ k)`.
- **Chernoff and union-bound existence (`Lemma: exists comprehensive`)**: `exists_comprehensive`,
  proving that for every `k ≥ 2` and `t ≥ 14 * k ^ 2`, there exists a `(k, t)`-comprehensive
  oriented graph on `N = 2 * t * 2 ^ k` vertices.

## Main declarations

- `exists_comprehensive`

## Source correspondence

- `paper.tex` (`arXiv:2607.22915`):
  - `Lemma: exists comprehensive` (`paper.tex:732-771`): `exists_comprehensive`.

## Formalization Notes

None.
-/

public section

open Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ProbabilityTheory unitInterval ENNReal NNReal

namespace Papers.arxiv_2607_22915

/-! ### 1. Random Orientations of Complete Graphs and Signature Indicators -/

section RandomTournament

/-- Unordered pairs of distinct vertices in `Fin N`, represented as ordered pairs `e.1 < e.2`. -/
private abbrev EdgeIdx (N : ℕ) := {e : Fin N × Fin N // e.1 < e.2}

/-- Canonical unordered edge index for two distinct vertices `x ≠ y` in `Fin N`. -/
private def edgeIdx {N : ℕ} (x y : Fin N) (hxy : x ≠ y) : EdgeIdx N :=
  if h : x < y then ⟨(x, y), h⟩ else ⟨(y, x), lt_of_le_of_ne (not_lt.mp h) hxy.symm⟩

private lemma edgeIdx_symm {N : ℕ} (x y : Fin N) (hxy : x ≠ y) :
    edgeIdx y x hxy.symm = edgeIdx x y hxy := by
  dsimp only [edgeIdx]
  by_cases hlt : x < y
  · have hgt : ¬ y < x := lt_asymm hlt
    simp [hlt, hgt]
  · have hgt : y < x := lt_of_le_of_ne (not_lt.mp hlt) hxy.symm
    simp [hlt, hgt]

private lemma edgeIdx_eq_iff {N : ℕ} {x₁ y₁ x₂ y₂ : Fin N} (h₁ : x₁ ≠ y₁) (h₂ : x₂ ≠ y₂) :
    edgeIdx x₁ y₁ h₁ = edgeIdx x₂ y₂ h₂ ↔ (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂) := by
  constructor
  · intro heq
    dsimp only [edgeIdx] at heq
    split_ifs at heq with hlt₁ hlt₂ hlt₂
    · simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq
      exact Or.inl heq
    · simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq
      exact Or.inr ⟨heq.1, heq.2⟩
    · simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq
      exact Or.inr ⟨heq.2, heq.1⟩
    · simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq
      exact Or.inl ⟨heq.2, heq.1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact (edgeIdx_symm x₁ y₁ h₁).symm

/-- Orientation of the complete graph on `Fin N` determined by edge-orientation bits
`ω : EdgeIdx N → ℕ`: an edge `x < y` is oriented `x → y` iff `ω ⟨(x, y), h⟩ = 1`. -/
private def randomTournament (N : ℕ) (ω : EdgeIdx N → ℕ) : Digraph (Fin N) where
  Adj x y :=
    if hlt : x < y then ω ⟨(x, y), hlt⟩ = 1
    else if hgt : y < x then ω ⟨(y, x), hgt⟩ ≠ 1
    else False

private lemma randomTournament_isOriented (N : ℕ) (ω : EdgeIdx N → ℕ) :
    (randomTournament N ω).IsOriented := by
  intro x y hxy hyx
  dsimp only [randomTournament] at hxy hyx
  split_ifs at hxy hyx with h1 h2
  · exact False.elim (lt_asymm h1 h2)
  · exact hyx hxy
  · exact hxy hyx

/-- Expected bit on `edgeIdx z u_i` required for `z` to match sign `ai` relative to `u_i`. -/
private def targetBit {N : ℕ} (z u_i : Fin N) (ai : Bool) : ℕ :=
  if z < u_i then (if ai then 1 else 0) else (if ai then 0 else 1)

private lemma targetBit_zero_or_one {N : ℕ} (z u_i : Fin N) (ai : Bool) :
    targetBit z u_i ai = 0 ∨ targetBit z u_i ai = 1 := by
  dsimp only [targetBit]
  split_ifs <;> simp

/-- A configuration `ω : EdgeIdx N → ℕ` is binary if every coordinate lies in `{0, 1}`. -/
private def IsBinary {N : ℕ} (ω : EdgeIdx N → ℕ) : Prop :=
  ∀ e : EdgeIdx N, ω e = 0 ∨ ω e = 1

private lemma hasSignature_randomTournament_iff {N k : ℕ} {ω : EdgeIdx N → ℕ}
    (hbin : IsBinary ω) (u : Fin k ↪ Fin N) {z : Fin N} (hz : z ∉ Set.range u)
    (a : SignVec k) :
    HasSignature (randomTournament N ω) u z a ↔
      ∀ i : Fin k, ω (edgeIdx z (u i) (fun h ↦ hz ⟨i, h.symm⟩)) = targetBit z (u i) (a i) := by
  refine ⟨fun hsig i ↦ ?_, fun hbit ↦ ⟨hz, fun i ↦ ?_⟩⟩
  · have hcond := hsig.2 i
    have hne : z ≠ u i := fun h ↦ hz ⟨i, h.symm⟩
    dsimp only [edgeIdx, targetBit, randomTournament] at hcond ⊢
    by_cases hlt : z < u i
    · have hnot : ¬ (u i < z) := lt_asymm hlt
      simp only [hlt, hnot, ↓reduceDIte] at hcond ⊢
      cases hai : a i <;> simp only [hai, Bool.cond_true, Bool.cond_false, ↓reduceIte] at hcond ⊢
      · rcases hbin ⟨(z, u i), hlt⟩ with h0 | h1
        · exact h0
        · exact False.elim (hcond h1)
      · exact hcond
    · have hgt : u i < z := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      simp only [hlt, hgt, ↓reduceDIte] at hcond ⊢
      cases hai : a i <;> simp only [hai, Bool.cond_true, Bool.cond_false, ↓reduceIte] at hcond ⊢
      · exact hcond
      · rcases hbin ⟨(u i, z), hgt⟩ with h0 | h1
        · exact h0
        · exact False.elim (hcond h1)
  · have h := hbit i
    have hne : z ≠ u i := fun h' ↦ hz ⟨i, h'.symm⟩
    dsimp only [edgeIdx, targetBit, randomTournament] at h ⊢
    by_cases hlt : z < u i
    · have hnot : ¬ (u i < z) := lt_asymm hlt
      simp only [hlt, hnot, ↓reduceDIte] at h ⊢
      cases hai : a i <;> simp only [hai, Bool.cond_true, Bool.cond_false, ↓reduceIte] at h ⊢
      · simp [h]
      · exact h
    · have hgt : u i < z := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      simp only [hlt, hgt, ↓reduceDIte] at h ⊢
      cases hai : a i <;> simp only [hai, Bool.cond_true, Bool.cond_false, ↓reduceIte] at h ⊢
      · exact h
      · simp [h]

/-- Indicator random variable in `{0, 1}` testing whether `z` matches signature `a` along `u`. -/
private def sigInd {N k : ℕ} (u : Fin k ↪ Fin N) (a : SignVec k)
    (z : {z : Fin N // z ∉ Set.range u}) (ω : EdgeIdx N → ℕ) : ℕ :=
  ∏ i : Fin k,
    if ω (edgeIdx z.1 (u i) (fun h ↦ z.2 ⟨i, h.symm⟩)) = targetBit z.1 (u i) (a i) then 1 else 0

private lemma sigInd_zero_or_one {N k : ℕ} (u : Fin k ↪ Fin N) (a : SignVec k)
    (z : {z : Fin N // z ∉ Set.range u}) (ω : EdgeIdx N → ℕ) :
    sigInd u a z ω = 0 ∨ sigInd u a z ω = 1 := by
  dsimp only [sigInd]
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    rcases ih with h0 | h1
    · split_ifs <;> simp [h0]
    · split_ifs <;> simp [h1]

private lemma sigInd_eq_one_iff {N k : ℕ} (u : Fin k ↪ Fin N) (a : SignVec k)
    (z : {z : Fin N // z ∉ Set.range u}) (ω : EdgeIdx N → ℕ) :
    sigInd u a z ω = 1 ↔
      ∀ i : Fin k, ω (edgeIdx z.1 (u i) (fun h ↦ z.2 ⟨i, h.symm⟩)) = targetBit z.1 (u i) (a i) := by
  dsimp only [sigInd]
  rw [Finset.prod_eq_one_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by simp [h i]⟩
  have hi := h i (Finset.mem_univ i)
  split_ifs at hi with heq
  exact heq

private lemma ncard_hasSignature_eq_sum_sigInd {N k : ℕ} {ω : EdgeIdx N → ℕ}
    (hbin : IsBinary ω) (u : Fin k ↪ Fin N) (a : SignVec k) :
    ({z : Fin N | HasSignature (randomTournament N ω) u z a} : Set (Fin N)).ncard =
      ∑ z : {z : Fin N // z ∉ Set.range u}, sigInd u a z ω := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter fun z ↦ HasSignature (randomTournament N ω) u z a
  have hS : (S : Set (Fin N)) = {z : Fin N | HasSignature (randomTournament N ω) u z a} := by
    ext z; simp [S]
  rw [← hS, Set.ncard_coe_finset]
  have hcard_eq : #S = #{z : {z : Fin N // z ∉ Set.range u} |
      HasSignature (randomTournament N ω) u z.1 a} := by
    refine Finset.card_bij (fun z hz ↦ ⟨z, (Finset.mem_filter.mp hz).2.1⟩)
      (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
      (fun z₁ _ z₂ _ h ↦ Subtype.mk.inj h)
      (fun z hz ↦ ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩,
        Subtype.ext rfl⟩)
  rw [hcard_eq, Finset.card_filter]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs with hsig
  · exact ((sigInd_eq_one_iff u a z ω).mpr
      ((hasSignature_randomTournament_iff hbin u z.2 a).mp hsig)).symm
  · rcases sigInd_zero_or_one u a z ω with h0 | h1
    · exact h0.symm
    · exact False.elim (hsig ((hasSignature_randomTournament_iff hbin u z.2 a).mpr
        ((sigInd_eq_one_iff u a z ω).mp h1)))

end RandomTournament

/-! ### 2. Product Bernoulli Measure and Binomial Law of Signature Counts -/

section ProductProbability

/-- Success probability `1 / 2` in `unitInterval`. -/
private noncomputable def pHalf : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- Success probability `(1 / 2) ^ k` in `unitInterval`. -/
private noncomputable def pPow (k : ℕ) : unitInterval :=
  ⟨(1 / 2 : ℝ) ^ k, by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩

/-- Product Bernoulli measure on edge orientations of `K_N`. -/
private noncomputable def tourMeasure (N : ℕ) : Measure (EdgeIdx N → ℕ) :=
  Measure.pi fun _ : EdgeIdx N ↦ Ber((1 : ℕ), 0, pHalf)

private noncomputable instance instIsProbabilityMeasureTourMeasure (N : ℕ) :
    IsProbabilityMeasure (tourMeasure N) :=
  Measure.pi.instIsProbabilityMeasure _

private lemma tourMeasure_isBinary_compl_zero (N : ℕ) :
    tourMeasure N {ω : EdgeIdx N → ℕ | ¬ IsBinary ω} = 0 := by
  have hsub : {ω : EdgeIdx N → ℕ | ¬ IsBinary ω} ⊆
      ⋃ e : EdgeIdx N, {ω : EdgeIdx N → ℕ | ω e ≠ 0 ∧ ω e ≠ 1} := by
    intro ω hω
    dsimp only [IsBinary, Set.mem_ofPred_eq] at hω
    push Not at hω
    rcases hω with ⟨e, he0, he1⟩
    exact Set.mem_iUnion.mpr ⟨e, he0, he1⟩
  refine measure_mono_null hsub (measure_iUnion_null fun e ↦ ?_)
  have hlaw := hasLaw_eval_pi_bernoulliMeasure (ι := EdgeIdx N) pHalf e
  have hpre : {ω : EdgeIdx N → ℕ | ω e ≠ 0 ∧ ω e ≠ 1} =
      (fun ω : EdgeIdx N → ℕ ↦ ω e) ⁻¹' {x : ℕ | x ≠ 0 ∧ x ≠ 1} := rfl
  have hmap : (tourMeasure N).map (fun ω ↦ ω e) = Ber((1 : ℕ), 0, pHalf) := hlaw.map_eq
  rw [hpre, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hmap]
  exact bernoulliMeasure_apply_of_notMem_of_notMem pHalf MeasurableSet.of_discrete
    (by simp) (by simp)

private lemma tourMeasure_eval_singleton_binary (N : ℕ) (e : EdgeIdx N) {b : ℕ}
    (hb : b = 0 ∨ b = 1) :
    tourMeasure N {ω : EdgeIdx N → ℕ | ω e = b} = ENNReal.ofReal (1 / 2) := by
  have hlaw := hasLaw_eval_pi_bernoulliMeasure (ι := EdgeIdx N) pHalf e
  have hpre : {ω : EdgeIdx N → ℕ | ω e = b} = (fun ω : EdgeIdx N → ℕ ↦ ω e) ⁻¹' {b} := by
    ext ω; simp
  have hmap : (tourMeasure N).map (fun ω ↦ ω e) = Ber((1 : ℕ), 0, pHalf) := hlaw.map_eq
  rw [hpre, ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton b), hmap]
  rcases hb with rfl | rfl
  · rw [bernoulliMeasure_apply_of_notMem_of_mem pHalf (measurableSet_singleton 0) (by simp) rfl,
      ← ENNReal.ofReal_coe_nnreal]
    congr 1
    simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, pHalf]
    norm_num
  · rw [bernoulliMeasure_apply_of_mem_of_notMem pHalf (measurableSet_singleton 1) rfl (by simp),
      ← ENNReal.ofReal_coe_nnreal]
    rfl

private lemma edgeIdx_star_injective {N k : ℕ} (u : Fin k ↪ Fin N)
    (z : {z : Fin N // z ∉ Set.range u}) :
    Function.Injective (fun i : Fin k ↦ edgeIdx z.1 (u i) (fun h ↦ z.2 ⟨i, h.symm⟩)) := by
  intro i j hij
  rcases (edgeIdx_eq_iff _ _).mp hij with ⟨_, hu⟩ | ⟨hzu, _⟩
  · exact u.injective hu
  · exact False.elim (z.2 ⟨j, hzu.symm⟩)

private lemma edgeIdx_star_disjoint {N k : ℕ} (u : Fin k ↪ Fin N)
    {z₁ z₂ : {z : Fin N // z ∉ Set.range u}} (hz : z₁ ≠ z₂) (i j : Fin k) :
    edgeIdx z₁.1 (u i) (fun h ↦ z₁.2 ⟨i, h.symm⟩) ≠
      edgeIdx z₂.1 (u j) (fun h ↦ z₂.2 ⟨j, h.symm⟩) := by
  intro hij
  rcases (edgeIdx_eq_iff _ _).mp hij with ⟨hz_eq, _⟩ | ⟨_, hui_z2⟩
  · exact hz (Subtype.ext hz_eq)
  · exact z₂.2 ⟨i, hui_z2⟩

private lemma hasLaw_sigInd {N k : ℕ} (u : Fin k ↪ Fin N) (a : SignVec k)
    (z : {z : Fin N // z ∉ Set.range u}) :
    HasLaw (sigInd u a z) Ber((1 : ℕ), 0, pPow k) (tourMeasure N) := by
  refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
  refine Measure.ext_iff_singleton.mpr fun m ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton m)]
  have h1 : tourMeasure N (sigInd u a z ⁻¹' {1}) = Ber((1 : ℕ), 0, pPow k) {1} := by
    have hset : sigInd u a z ⁻¹' {1} = ⋂ i : Fin k,
        (fun ω : EdgeIdx N → ℕ ↦ ω (edgeIdx z.1 (u i) (fun h ↦ z.2 ⟨i, h.symm⟩))) ⁻¹'
          {targetBit z.1 (u i) (a i)} := by
      ext ω
      simp [sigInd_eq_one_iff]
    have hindep : iIndepFun
        (fun (i : Fin k) (ω : EdgeIdx N → ℕ) ↦
          ω (edgeIdx z.1 (u i) (fun h ↦ z.2 ⟨i, h.symm⟩))) (tourMeasure N) :=
      (iIndepFun_eval_pi_bernoulliMeasure (EdgeIdx N) pHalf).precomp
        (edgeIdx_star_injective u z)
    rw [hset, hindep.meas_iInter
      (fun i ↦ ⟨{targetBit z.1 (u i) (a i)}, measurableSet_singleton (targetBit z.1 (u i) (a i)),
        rfl⟩)]
    have hprod : ∏ i : Fin k, tourMeasure N
        ((fun ω : EdgeIdx N → ℕ ↦ ω (edgeIdx z.1 (u i) (fun h ↦ z.2 ⟨i, h.symm⟩))) ⁻¹'
          {targetBit z.1 (u i) (a i)}) = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      have heq_set : ∀ i : Fin k,
          ((fun ω : EdgeIdx N → ℕ ↦ ω (edgeIdx z.1 (u i) (fun h ↦ z.2 ⟨i, h.symm⟩))) ⁻¹'
            {targetBit z.1 (u i) (a i)}) =
          {ω : EdgeIdx N → ℕ | ω (edgeIdx z.1 (u i) (fun h ↦ z.2 ⟨i, h.symm⟩)) =
            targetBit z.1 (u i) (a i)} := fun _ ↦ rfl
      simp_rw [heq_set, tourMeasure_eval_singleton_binary N _ (targetBit_zero_or_one _ _ _)]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (by norm_num)]
    rw [hprod, bernoulliMeasure_apply_of_mem_of_notMem (pPow k) (measurableSet_singleton 1)
      rfl (by simp), ← ENNReal.ofReal_coe_nnreal]
    rfl
  rcases eq_or_ne m 1 with rfl | hm1
  · exact h1
  · rcases eq_or_ne m 0 with rfl | hm0
    · have hcomp1 : sigInd u a z ⁻¹' {0} = (sigInd u a z ⁻¹' {1})ᶜ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff]
        rcases sigInd_zero_or_one u a z ω with h0 | h1'
        · simp [h0]
        · simp [h1']
      have hcomp2 : ({0} : Set ℕ) = ({1} : Set ℕ)ᶜ \ {n : ℕ | n ≠ 0 ∧ n ≠ 1} := by
        ext n; simp only [Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_compl_iff,
          Set.mem_ofPred_eq]; omega
      have hnull : Ber((1 : ℕ), 0, pPow k) {n : ℕ | n ≠ 0 ∧ n ≠ 1} = 0 :=
        bernoulliMeasure_apply_of_notMem_of_notMem (pPow k) MeasurableSet.of_discrete
          (by simp) (by simp)
      rw [hcomp1, prob_compl_eq_one_sub MeasurableSet.of_discrete, h1, hcomp2,
        measure_sdiff (fun _ h ↦ by simp [h.2]) MeasurableSet.of_discrete.nullMeasurableSet
          (measure_ne_top _ _), hnull, tsub_zero,
        prob_compl_eq_one_sub (measurableSet_singleton 1)]
    · have hemp : sigInd u a z ⁻¹' {m} = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        rcases sigInd_zero_or_one u a z ω with h0 | h1'
        · simp [h0, hm0.symm]
        · simp [h1', hm1.symm]
      rw [hemp, measure_empty,
        bernoulliMeasure_apply_of_notMem_of_notMem (pPow k) (measurableSet_singleton m)
          (by simpa using hm1.symm) (by simpa using hm0.symm)]

private lemma iIndepFun_sigInd {N k : ℕ} (u : Fin k ↪ Fin N) (a : SignVec k) :
    iIndepFun (sigInd u a) (tourMeasure N) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S s hs
  induction S using Finset.induction_on with
  | empty => simp
  | @insert z₀ S hz₀ ih =>
    let B₀ : Finset (EdgeIdx N) := Finset.univ.image
      fun i : Fin k ↦ edgeIdx z₀.1 (u i) (fun h ↦ z₀.2 ⟨i, h.symm⟩)
    let BS : Finset (EdgeIdx N) := S.biUnion fun z ↦ Finset.univ.image
      fun i : Fin k ↦ edgeIdx z.1 (u i) (fun h ↦ z.2 ⟨i, h.symm⟩)
    have hdisj : Disjoint B₀ BS := by
      rw [Finset.disjoint_left]
      intro e he₀ heS
      rcases Finset.mem_image.mp he₀ with ⟨i, _, rfl⟩
      rcases Finset.mem_biUnion.mp heS with ⟨z, hzS, hez⟩
      rcases Finset.mem_image.mp hez with ⟨j, _, heq⟩
      exact edgeIdx_star_disjoint u (fun h ↦ hz₀ (by subst h; exact hzS)) i j heq.symm
    have hindep_blocks : IndepFun
        (fun (ω : EdgeIdx N → ℕ) (e : B₀) ↦ ω e.1)
        (fun (ω : EdgeIdx N → ℕ) (e : BS) ↦ ω e.1) (tourMeasure N) :=
      (iIndepFun_eval_pi_bernoulliMeasure (EdgeIdx N) pHalf).indepFun_finset B₀ BS hdisj
        (fun _ ↦ measurable_pi_apply _)
    let φ₀ : (B₀ → ℕ) → ℕ := fun r ↦ ∏ i : Fin k,
      if r ⟨edgeIdx z₀.1 (u i) (fun h ↦ z₀.2 ⟨i, h.symm⟩),
        Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ = targetBit z₀.1 (u i) (a i) then 1 else 0
    let φS : (BS → ℕ) → (S → ℕ) := fun r z ↦ ∏ i : Fin k,
      if r ⟨edgeIdx z.1.1 (u i) (fun h ↦ z.1.2 ⟨i, h.symm⟩),
        Finset.mem_biUnion.mpr ⟨z.1, z.2, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩ =
          targetBit z.1.1 (u i) (a i) then 1 else 0
    have hindep_pair : IndepFun (sigInd u a z₀) (fun ω (z : S) ↦ sigInd u a z.1 ω)
        (tourMeasure N) :=
      hindep_blocks.comp (φ := φ₀) (ψ := φS) Measurable.of_discrete Measurable.of_discrete
    have hinter_eq : (⋂ z ∈ insert z₀ S, sigInd u a z ⁻¹' s z) =
        sigInd u a z₀ ⁻¹' s z₀ ∩
          (fun ω (z : S) ↦ sigInd u a z.1 ω) ⁻¹' ((Set.univ : Set S).pi fun z ↦ s z.1) := by
      ext ω
      simp
    have hS_eq : (fun ω (z : S) ↦ sigInd u a z.1 ω) ⁻¹' ((Set.univ : Set S).pi fun z ↦ s z.1) =
        ⋂ z ∈ S, sigInd u a z ⁻¹' s z := by
      ext ω
      simp
    rw [hinter_eq, hindep_pair.measure_inter_preimage_eq_mul (s z₀)
      ((Set.univ : Set S).pi fun z ↦ s z.1) MeasurableSet.of_discrete MeasurableSet.of_discrete,
      hS_eq, ih (fun z hz ↦ hs z (Finset.mem_insert_of_mem hz)), Finset.prod_insert hz₀]

private lemma card_compl_range_emb {N k : ℕ} (u : Fin k ↪ Fin N) :
    Fintype.card {z : Fin N // z ∉ Set.range u} = N - k := by
  classical
  have heq : Fintype.card {z : Fin N // z ∉ Set.range u} =
      #(Finset.univ \ Finset.univ.image u) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun z ↦ ?_)
    simp
  rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_image_of_injective _ u.injective, Finset.card_fin]

private lemma hasLaw_sum_sigInd {N k : ℕ} (u : Fin k ↪ Fin N) (a : SignVec k) :
    HasLaw (fun ω : EdgeIdx N → ℕ ↦ ∑ z : {z : Fin N // z ∉ Set.range u}, sigInd u a z ω)
      Bin(N - k, pPow k) (tourMeasure N) := by
  have h := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
    (iIndepFun_sigInd u a) (hasLaw_sigInd u a)
  rwa [card_compl_range_emb u] at h

end ProductProbability

/-! ### 3. Analytic Chernoff and Union-Bound Inequalities -/

section AnalyticBounds

private lemma two_pow_sub_one_ge_of_two_le {k : ℕ} (hk : 2 ≤ k) : k ≤ 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    have hprev : m = (m - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    rw [hsub]
    calc m + 1 ≤ 2 * m := by omega
      _ ≤ 2 * 2 ^ (m - 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ m := by conv_rhs => rw [hprev, pow_succ, Nat.mul_comm]

private lemma chernoff_exponent_bound {k t : ℕ} (hk : 2 ≤ k) (ht : 14 * k ^ 2 ≤ t) :
    let N := 2 * t * 2 ^ k
    let μ : ℝ := (pPow k : ℝ) * ((N - k : ℕ) : ℝ)
    let δ : ℝ := 1 - (t : ℝ) / μ
    0 ≤ δ ∧ (1 - δ) * μ = (t : ℝ) ∧ ((t : ℝ) - 1) / 4 ≤ μ * δ ^ 2 / 2 := by
  intro N μ δ
  have ht56 : 56 ≤ t := by nlinarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hk_lt_pow : k < 2 ^ k := Nat.lt_two_pow_self
  have hk_le_N : k ≤ N := by
    have h1 : 1 ≤ t := by omega
    have h2 : k ≤ 1 * 2 ^ k := by omega
    have h3 : 1 * 2 ^ k ≤ 2 * t * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
    exact h2.trans h3
  set ε : ℝ := (k : ℝ) * (1 / 2 : ℝ) ^ k
  have hε_pos : 0 < ε := by positivity
  have hε_le_half : ε ≤ 1 / 2 := by
    have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by exact_mod_cast two_pow_sub_one_ge_of_two_le hk
    have hpow_eq : (2 : ℝ) ^ (k - 1) * (1 / 2 : ℝ) ^ k = 1 / 2 := by
      have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      conv_lhs => rw [hk1, pow_succ']
      have hcancel : (2 : ℝ) ^ (k - 1) * (1 / 2 : ℝ) ^ (k - 1) = 1 := by
        rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ (k - 1) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k - 1))
          = ((2 : ℝ) ^ (k - 1) * (1 / 2 : ℝ) ^ (k - 1)) * (1 / 2 : ℝ) := by ring
        _ = 1 / 2 := by rw [hcancel, one_mul]
    calc ε = (k : ℝ) * (1 / 2 : ℝ) ^ k := rfl
      _ ≤ (2 : ℝ) ^ (k - 1) * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hk_le (by positivity)
      _ = 1 / 2 := hpow_eq
  have hμ_eq : μ = 2 * (t : ℝ) - ε := by
    dsimp only [μ, pPow, ε]
    rw [Nat.cast_sub hk_le_N]
    have hcancel : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    calc (1 / 2 : ℝ) ^ k * ((N : ℝ) - (k : ℝ))
        = (1 / 2 : ℝ) ^ k * (2 * (t : ℝ) * (2 : ℝ) ^ k - (k : ℝ)) := by
            dsimp only [N]; push_cast; rfl
      _ = 2 * (t : ℝ) * ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k) - (k : ℝ) * (1 / 2 : ℝ) ^ k := by ring
      _ = 2 * (t : ℝ) - (k : ℝ) * (1 / 2 : ℝ) ^ k := by rw [hcancel, mul_one]
  have hμ_pos : 0 < μ := by linarith [(show (56 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht56)]
  have hδ_nonneg : 0 ≤ δ := by
    dsimp only [δ]
    rw [sub_nonneg, div_le_one hμ_pos]
    linarith [(show (56 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht56)]
  have h1δ_mul : (1 - δ) * μ = (t : ℝ) := by
    dsimp only [δ]
    have hne : μ ≠ 0 := hμ_pos.ne'
    field_simp [hne]
    ring
  have hrate : ((t : ℝ) - 1) / 4 ≤ μ * δ ^ 2 / 2 := by
    have hδ_eq : δ = (μ - (t : ℝ)) / μ := by
      dsimp only [δ]; field_simp [hμ_pos.ne']
    rw [hδ_eq]
    have hlhs_eq : μ * ((μ - (t : ℝ)) / μ) ^ 2 / 2 = (μ - (t : ℝ)) ^ 2 / (2 * μ) := by
      field_simp [hμ_pos.ne']
    rw [hlhs_eq, div_le_div_iff₀ (by norm_num) (by positivity)]
    have ht_real : (56 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht56
    rw [hμ_eq]
    nlinarith [sq_nonneg ε]
  exact ⟨hδ_nonneg, h1δ_mul, hrate⟩

private lemma log_two_le_sixteen_div_twentythree : Real.log 2 ≤ 16 / 23 := by
  have hexp1 : (163 / 60 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (zero_le_one (α := ℝ)) 6
    norm_num [Finset.sum_range_succ] at hsum
    exact hsum
  have hpow : (2 : ℝ) ^ 23 ≤ (163 / 60 : ℝ) ^ 16 := by norm_num
  have hexp_le : Real.exp ((23 : ℕ) * Real.log 2) ≤ Real.exp 16 := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    calc (2 : ℝ) ^ 23 ≤ (163 / 60 : ℝ) ^ 16 := hpow
      _ ≤ (Real.exp 1) ^ 16 := pow_le_pow_left₀ (by norm_num) hexp1 16
      _ = Real.exp 16 := by rw [← Real.exp_nat_mul]; norm_num
  have hle := Real.exp_le_exp.mp hexp_le
  push_cast at hle
  linarith

private lemma fourteen_mul_sq_le_two_pow_add_four {k : ℕ} (hk : 3 ≤ k) :
    14 * k ^ 2 ≤ 2 ^ (k + 4) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hquad : 14 * (m + 1) ^ 2 ≤ 2 * (14 * m ^ 2) := by nlinarith
    calc 14 * (m + 1) ^ 2 ≤ 2 * (14 * m ^ 2) := hquad
      _ ≤ 2 * 2 ^ (m + 4) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1 + 4) := by
          have hexp : m + 1 + 4 = (m + 4) + 1 := by omega
          rw [hexp, pow_succ']; ring

private lemma union_bound_exponent_lt {k t : ℕ} (hk : 2 ≤ k) (ht : 14 * k ^ 2 ≤ t) :
    4 * (k : ℝ) * Real.log (t : ℝ) + 4 * (k : ℝ) * ((k : ℝ) + 2) * Real.log 2 + 1 < (t : ℝ) := by
  have hlog2 : Real.log 2 ≤ 16 / 23 := log_two_le_sixteen_div_twentythree
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have ht56 : (56 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 56 ≤ t by nlinarith)
    have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
    have hlogt : Real.log (t : ℝ) ≤ 6 * Real.log 2 + ((t : ℝ) / 64 - 1) := by
      have hsplit : (t : ℝ) = (2 : ℝ) ^ (6 : ℕ) * ((t : ℝ) / 64) := by ring
      conv_lhs => rw [hsplit]
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (t : ℝ) / 64 by positivity)]
    push_cast
    linarith
  · have hk3_nat : 3 ≤ k := hk3
    have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3_nat
    have ht_ge : 14 * (k : ℝ) ^ 2 ≤ (t : ℝ) := by exact_mod_cast ht
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have ht_pos : (0 : ℝ) < (t : ℝ) := by nlinarith
    have h14_pos : (0 : ℝ) < 14 * (k : ℝ) ^ 2 := by positivity
    have hlog14 : Real.log (14 * (k : ℝ) ^ 2) ≤ ((k : ℝ) + 4) * (16 / 23) := by
      have hle_nat : (14 * (k : ℝ) ^ 2) ≤ (2 : ℝ) ^ (k + 4) := by
        exact_mod_cast fourteen_mul_sq_le_two_pow_add_four hk3_nat
      have h1 := Real.log_le_log h14_pos hle_nat
      rw [Real.log_pow] at h1
      push_cast at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hlog2 (by linarith))
    have hlogt :
        Real.log (t : ℝ) ≤ Real.log (14 * (k : ℝ) ^ 2) + ((t : ℝ) / (14 * (k : ℝ) ^ 2) - 1) := by
      have hsplit : (t : ℝ) = (14 * (k : ℝ) ^ 2) * ((t : ℝ) / (14 * (k : ℝ) ^ 2)) := by
        field_simp [h14_pos.ne']
      conv_lhs => rw [hsplit]
      rw [Real.log_mul h14_pos.ne' (by positivity)]
      have hpos_ratio : (0 : ℝ) < (t : ℝ) / (14 * (k : ℝ) ^ 2) := by positivity
      linarith [Real.log_le_sub_one_of_pos hpos_ratio]
    have h4k_logt : 4 * (k : ℝ) * Real.log (t : ℝ) ≤
        4 * (k : ℝ) * (((k : ℝ) + 4) * (16 / 23)) + (2 / 21) * (t : ℝ) - 4 * (k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left (hlogt.trans (add_le_add_left hlog14 _))
        (by positivity : 0 ≤ 4 * (k : ℝ))
      have hterm : 4 * (k : ℝ) * ((t : ℝ) / (14 * (k : ℝ) ^ 2)) ≤ (2 / 21) * (t : ℝ) := by
        have heq : 4 * (k : ℝ) * ((t : ℝ) / (14 * (k : ℝ) ^ 2)) =
            (2 / (7 * (k : ℝ))) * (t : ℝ) := by
          field_simp [hk_pos.ne']; ring
        rw [heq]
        refine mul_le_mul_of_nonneg_right ?_ ht_pos.le
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have h4k_log2 : 4 * (k : ℝ) * ((k : ℝ) + 2) * Real.log 2 ≤
        4 * (k : ℝ) * ((k : ℝ) + 2) * (16 / 23) :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    nlinarith

private lemma union_bound_product_lt_one {k t : ℕ} (hk : 2 ≤ k) (ht : 14 * k ^ 2 ≤ t) :
    (t : ℝ) ^ k * (2 : ℝ) ^ (k * (k + 2)) * Real.exp (1 / 4) * Real.exp (-(t : ℝ) / 4) < 1 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have : 56 ≤ t := by nlinarith
    positivity
  have hlin := union_bound_exponent_lt hk ht
  have hexp_lt :
      Real.exp ((k : ℝ) * Real.log (t : ℝ) + ((k * (k + 2) : ℕ) : ℝ) * Real.log 2 + 1 / 4) <
        Real.exp ((t : ℝ) / 4) := by
    apply Real.exp_lt_exp.mpr
    push_cast
    linarith
  have hlhs_eq :
      Real.exp ((k : ℝ) * Real.log (t : ℝ) + ((k * (k + 2) : ℕ) : ℝ) * Real.log 2 + 1 / 4) =
        (t : ℝ) ^ k * (2 : ℝ) ^ (k * (k + 2)) * Real.exp (1 / 4) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log ht_pos,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hlhs_eq] at hexp_lt
  calc (t : ℝ) ^ k * (2 : ℝ) ^ (k * (k + 2)) * Real.exp (1 / 4) * Real.exp (-(t : ℝ) / 4)
      < Real.exp ((t : ℝ) / 4) * Real.exp (-(t : ℝ) / 4) :=
        mul_lt_mul_of_pos_right hexp_lt (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero

end AnalyticBounds

/-! ### 4. Main Existence Theorem (`Lemma: exists comprehensive`) -/

section MainTheorem

/-- Bad event for a pair `(u, a)`: fewer than `t` vertices realize signature `a` along `u`. -/
private def badEvent (N k t : ℕ) (u : Fin k ↪ Fin N) (a : SignVec k) :
    Set (EdgeIdx N → ℕ) :=
  {ω | ({z : Fin N | HasSignature (randomTournament N ω) u z a} : Set (Fin N)).ncard < t}

private lemma measureReal_badEvent_le {k t : ℕ} (hk : 2 ≤ k) (ht : 14 * k ^ 2 ≤ t)
    (u : Fin k ↪ Fin (2 * t * 2 ^ k)) (a : SignVec k) :
    (tourMeasure (2 * t * 2 ^ k)).real (badEvent (2 * t * 2 ^ k) k t u a) ≤
      Real.exp (1 / 4) * Real.exp (-(t : ℝ) / 4) := by
  let N := 2 * t * 2 ^ k
  set μ : ℝ := (pPow k : ℝ) * ((N - k : ℕ) : ℝ)
  set δ : ℝ := 1 - (t : ℝ) / μ
  obtain ⟨hδ_nonneg, h1δ_mul, hrate⟩ := chernoff_exponent_bound hk ht
  have hsub : badEvent N k t u a ⊆
      {ω : EdgeIdx N → ℕ | ¬ IsBinary ω} ∪
        {ω : EdgeIdx N → ℕ |
          ((∑ z : {z : Fin N // z ∉ Set.range u}, sigInd u a z ω : ℕ) : ℝ) ≤ (1 - δ) * μ} := by
    intro ω hω
    by_cases hbin : IsBinary ω
    · right
      dsimp only [badEvent, Set.mem_ofPred_eq] at hω ⊢
      rw [ncard_hasSignature_eq_sum_sigInd hbin u a] at hω
      rw [h1δ_mul]
      exact_mod_cast hω.le
    · exact Or.inl hbin
  have hnonbin : (tourMeasure N).real {ω : EdgeIdx N → ℕ | ¬ IsBinary ω} = 0 := by
    rw [measureReal_def, tourMeasure_isBinary_compl_zero N, ENNReal.toReal_zero]
  have hchernoff :=
    measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial (hasLaw_sum_sigInd u a) hδ_nonneg
  have hexp_le : Real.exp (-μ * δ ^ 2 / 2) ≤ Real.exp (1 / 4) * Real.exp (-(t : ℝ) / 4) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  change (tourMeasure N).real (badEvent N k t u a) ≤ _
  calc (tourMeasure N).real (badEvent N k t u a)
      ≤ (tourMeasure N).real ({ω : EdgeIdx N → ℕ | ¬ IsBinary ω} ∪
          {ω : EdgeIdx N → ℕ |
            ((∑ z : {z : Fin N // z ∉ Set.range u}, sigInd u a z ω : ℕ) : ℝ) ≤ (1 - δ) * μ}) :=
        measureReal_mono hsub
    _ ≤ (tourMeasure N).real {ω : EdgeIdx N → ℕ | ¬ IsBinary ω} +
          (tourMeasure N).real {ω : EdgeIdx N → ℕ |
            ((∑ z : {z : Fin N // z ∉ Set.range u}, sigInd u a z ω : ℕ) : ℝ) ≤ (1 - δ) * μ} :=
        measureReal_union_le _ _
    _ ≤ 0 + Real.exp (-μ * δ ^ 2 / 2) := add_le_add hnonbin.le hchernoff
    _ ≤ Real.exp (1 / 4) * Real.exp (-(t : ℝ) / 4) := by linarith

/-- **Lemma (`Lemma: exists comprehensive`, `paper.tex:732-771`)**: for every `k ≥ 2` and
`t ≥ 14 * k ^ 2`, there exists a `(k, t)`-comprehensive oriented graph on at most `2 * t * 2 ^ k`
vertices. -/
theorem exists_comprehensive {k t : ℕ} (hk : 2 ≤ k) (ht : 14 * k ^ 2 ≤ t) :
    ∃ (N : ℕ) (T : Digraph (Fin N)),
      N ≤ 2 * t * 2 ^ k ∧ T.IsOriented ∧ IsComprehensive T k t := by
  set N := 2 * t * 2 ^ k
  set totalBad : Set (EdgeIdx N → ℕ) :=
    ⋃ p : (Fin k ↪ Fin N) × SignVec k, badEvent N k t p.1 p.2
  have hcard_pairs :
      (Fintype.card ((Fin k ↪ Fin N) × SignVec k) : ℝ) ≤ (t : ℝ) ^ k * (2 : ℝ) ^ (k * (k + 2)) := by
    have hnat : Fintype.card ((Fin k ↪ Fin N) × SignVec k) ≤ t ^ k * 2 ^ (k * (k + 2)) := by
      rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      calc N.descFactorial k * 2 ^ k ≤ N ^ k * 2 ^ k :=
            Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow N k)
        _ = (2 * t * 2 ^ k) ^ k * 2 ^ k := rfl
        _ = t ^ k * (2 ^ (k + 1)) ^ k * 2 ^ k := by
            have hbase : 2 * t * 2 ^ k = t * 2 ^ (k + 1) := by rw [pow_succ']; ring
            rw [hbase, mul_pow]
        _ = t ^ k * 2 ^ (k * (k + 2)) := by
            rw [← pow_mul, mul_assoc, ← pow_add]
            congr 2
            ring
    exact_mod_cast hnat
  have hbad_lt_one : (tourMeasure N).real totalBad < 1 := by
    calc (tourMeasure N).real totalBad
        ≤ ∑ p : (Fin k ↪ Fin N) × SignVec k, (tourMeasure N).real (badEvent N k t p.1 p.2) :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _p : (Fin k ↪ Fin N) × SignVec k, Real.exp (1 / 4) * Real.exp (-(t : ℝ) / 4) :=
          Finset.sum_le_sum fun p _ ↦ measureReal_badEvent_le hk ht p.1 p.2
      _ = (Fintype.card ((Fin k ↪ Fin N) × SignVec k) : ℝ) *
            (Real.exp (1 / 4) * Real.exp (-(t : ℝ) / 4)) := by
          simp
      _ ≤ (t : ℝ) ^ k * (2 : ℝ) ^ (k * (k + 2)) *
            (Real.exp (1 / 4) * Real.exp (-(t : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right hcard_pairs (by positivity)
      _ = (t : ℝ) ^ k * (2 : ℝ) ^ (k * (k + 2)) * Real.exp (1 / 4) * Real.exp (-(t : ℝ) / 4) := by
          ring
      _ < 1 := union_bound_product_lt_one hk ht
  have hne_univ : totalBad ≠ Set.univ := by
    intro huniv
    rw [huniv, probReal_univ] at hbad_lt_one
    exact lt_irrefl 1 hbad_lt_one
  have hex : ∃ ω : EdgeIdx N → ℕ, ω ∉ totalBad := by
    by_contra hall
    push Not at hall
    exact hne_univ (Set.eq_univ_of_forall hall)
  obtain ⟨ω, hω⟩ := hex
  have hk_le_N : k ≤ N := by
    have h1 : 1 ≤ t := by nlinarith
    have h2 : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
    calc k ≤ 1 * 2 ^ k := by omega
      _ ≤ 2 * t * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
  refine ⟨N, randomTournament N ω, le_rfl, randomTournament_isOriented N ω,
    ⟨Fin.castLEEmb hk_le_N⟩, fun u a ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact hω (Set.mem_iUnion.mpr ⟨(u, a), hlt⟩)

/-- Real-parameter version of `exists_comprehensive` (`paper.tex:308-309, 775-780`): for `3 ≤ k`
and any real `r ≥ 14 * k ^ 2`, there exists a `(k, r)`-comprehensive oriented graph on
`N ≤ 2 * r * 2 ^ k` vertices. -/
theorem exists_real_comprehensive {k : ℕ} (hk : 3 ≤ k) {r : ℝ}
    (hr : 14 * (k : ℝ) ^ 2 ≤ r) :
    ∃ (N : ℕ) (T : Digraph (Fin N)),
      (N : ℝ) ≤ 2 * r * (2 : ℝ) ^ k ∧ T.IsOriented ∧ IsRealComprehensive T k r := by
  have hk2 : 2 ≤ k := by omega
  have hr_nonneg : 0 ≤ r := le_trans (by positivity) hr
  set t : ℕ := Nat.ceil r
  have ht : 14 * k ^ 2 ≤ t := by
    have hcast : ((14 * k ^ 2 : ℕ) : ℝ) ≤ (t : ℝ) := by
      push_cast
      exact hr.trans (Nat.le_ceil r)
    exact Nat.cast_le.mp hcast
  have ht126 : 126 ≤ t := by nlinarith
  have ht_real : (126 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht126
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  set N : ℕ := Nat.floor (2 * r * (2 : ℝ) ^ k)
  have hN_le : (N : ℝ) ≤ 2 * r * (2 : ℝ) ^ k := Nat.floor_le (by positivity)
  have hN_ge_nat : (2 * t - 2) * 2 ^ k ≤ N := by
    have ht_lt : (t : ℝ) - 1 < r := by
      linarith [Nat.ceil_lt_add_one (a := r) hr_nonneg]
    have hcast_le : (((2 * t - 2) * 2 ^ k : ℕ) : ℝ) ≤ 2 * r * (2 : ℝ) ^ k := by
      have hsub : ((2 * t - 2 : ℕ) : ℝ) = 2 * (t : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [Nat.cast_mul, hsub, Nat.cast_pow, Nat.cast_ofNat]
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      nlinarith
    exact Nat.le_floor hcast_le
  have hk_lt_pow : k < 2 ^ k := Nat.lt_two_pow_self
  have hk_le_N : k ≤ N := by
    calc k ≤ 1 * 2 ^ k := by omega
      _ ≤ (2 * t - 2) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
      _ ≤ N := hN_ge_nat
  have hN_sub_ge : (2 * t - 3) * 2 ^ k ≤ N - k := by
    have : 2 * t - 2 = (2 * t - 3) + 1 := by omega
    rw [this, Nat.add_mul, Nat.one_mul] at hN_ge_nat
    omega
  set μ : ℝ := (pPow k : ℝ) * ((N - k : ℕ) : ℝ)
  set δ : ℝ := 1 - (t : ℝ) / μ
  have hcancel : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hμ_ge : 2 * (t : ℝ) - 3 ≤ μ := by
    have hcast_sub : (((2 * t - 3) * 2 ^ k : ℕ) : ℝ) ≤ ((N - k : ℕ) : ℝ) := by
      exact_mod_cast hN_sub_ge
    have hsub3 : ((2 * t - 3 : ℕ) : ℝ) = 2 * (t : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [Nat.cast_mul, hsub3, Nat.cast_pow, Nat.cast_ofNat] at hcast_sub
    dsimp only [μ, pPow]
    calc 2 * (t : ℝ) - 3 = (2 * (t : ℝ) - 3) * ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k) := by
          rw [hcancel, mul_one]
      _ = (1 / 2 : ℝ) ^ k * ((2 * (t : ℝ) - 3) * (2 : ℝ) ^ k) := by ring
      _ ≤ (1 / 2 : ℝ) ^ k * ((N - k : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hcast_sub (by positivity)
  have hμ_pos : 0 < μ := by linarith
  have hδ_nonneg : 0 ≤ δ := by
    dsimp only [δ]
    rw [sub_nonneg, div_le_one hμ_pos]
    linarith
  have h1δ_mul : (1 - δ) * μ = (t : ℝ) := by
    dsimp only [δ]
    field_simp [hμ_pos.ne']
    ring
  have hrate : ((t : ℝ) - 5) / 4 ≤ μ * δ ^ 2 / 2 := by
    have hδ_eq : δ = (μ - (t : ℝ)) / μ := by
      dsimp only [δ]; field_simp [hμ_pos.ne']
    rw [hδ_eq]
    have hlhs_eq : μ * ((μ - (t : ℝ)) / μ) ^ 2 / 2 = (μ - (t : ℝ)) ^ 2 / (2 * μ) := by
      field_simp [hμ_pos.ne']
    rw [hlhs_eq, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hbad_single : ∀ (u : Fin k ↪ Fin N) (a : SignVec k),
      (tourMeasure N).real (badEvent N k t u a) ≤
        Real.exp (5 / 4) * Real.exp (-(t : ℝ) / 4) := by
    intro u a
    have hsub : badEvent N k t u a ⊆
        {ω : EdgeIdx N → ℕ | ¬ IsBinary ω} ∪
          {ω : EdgeIdx N → ℕ |
            ((∑ z : {z : Fin N // z ∉ Set.range u}, sigInd u a z ω : ℕ) : ℝ) ≤ (1 - δ) * μ} := by
      intro ω hω
      by_cases hbin : IsBinary ω
      · right
        dsimp only [badEvent, Set.mem_ofPred_eq] at hω ⊢
        rw [ncard_hasSignature_eq_sum_sigInd hbin u a] at hω
        rw [h1δ_mul]
        exact_mod_cast hω.le
      · exact Or.inl hbin
    have hnonbin : (tourMeasure N).real {ω : EdgeIdx N → ℕ | ¬ IsBinary ω} = 0 := by
      rw [measureReal_def, tourMeasure_isBinary_compl_zero N, ENNReal.toReal_zero]
    have hchernoff :=
      measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial (hasLaw_sum_sigInd u a) hδ_nonneg
    have hexp_le : Real.exp (-μ * δ ^ 2 / 2) ≤ Real.exp (5 / 4) * Real.exp (-(t : ℝ) / 4) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (tourMeasure N).real (badEvent N k t u a)
        ≤ (tourMeasure N).real ({ω : EdgeIdx N → ℕ | ¬ IsBinary ω} ∪
            {ω : EdgeIdx N → ℕ |
              ((∑ z : {z : Fin N // z ∉ Set.range u}, sigInd u a z ω : ℕ) : ℝ) ≤ (1 - δ) * μ}) :=
          measureReal_mono hsub
      _ ≤ (tourMeasure N).real {ω : EdgeIdx N → ℕ | ¬ IsBinary ω} +
            (tourMeasure N).real {ω : EdgeIdx N → ℕ |
              ((∑ z : {z : Fin N // z ∉ Set.range u}, sigInd u a z ω : ℕ) : ℝ) ≤ (1 - δ) * μ} :=
          measureReal_union_le _ _
      _ ≤ 0 + Real.exp (-μ * δ ^ 2 / 2) := add_le_add hnonbin.le hchernoff
      _ ≤ Real.exp (5 / 4) * Real.exp (-(t : ℝ) / 4) := by linarith
  have hexp_lt5 :
      4 * (k : ℝ) * Real.log (t : ℝ) + 4 * (k : ℝ) * ((k : ℝ) + 2) * Real.log 2 + 5 < (t : ℝ) := by
    have hlog2 : Real.log 2 ≤ 16 / 23 := log_two_le_sixteen_div_twentythree
    have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have ht_ge : 14 * (k : ℝ) ^ 2 ≤ (t : ℝ) := by exact_mod_cast ht
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have h14_pos : (0 : ℝ) < 14 * (k : ℝ) ^ 2 := by positivity
    have hlog14 : Real.log (14 * (k : ℝ) ^ 2) ≤ ((k : ℝ) + 4) * (16 / 23) := by
      have hle_nat : (14 * (k : ℝ) ^ 2) ≤ (2 : ℝ) ^ (k + 4) := by
        exact_mod_cast fourteen_mul_sq_le_two_pow_add_four hk
      have h1 := Real.log_le_log h14_pos hle_nat
      rw [Real.log_pow] at h1
      push_cast at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hlog2 (by linarith))
    have hlogt :
        Real.log (t : ℝ) ≤ Real.log (14 * (k : ℝ) ^ 2) + ((t : ℝ) / (14 * (k : ℝ) ^ 2) - 1) := by
      have hsplit : (t : ℝ) = (14 * (k : ℝ) ^ 2) * ((t : ℝ) / (14 * (k : ℝ) ^ 2)) := by
        field_simp [h14_pos.ne']
      conv_lhs => rw [hsplit]
      rw [Real.log_mul h14_pos.ne' (by positivity)]
      have hpos_ratio : (0 : ℝ) < (t : ℝ) / (14 * (k : ℝ) ^ 2) := by positivity
      linarith [Real.log_le_sub_one_of_pos hpos_ratio]
    have h4k_logt : 4 * (k : ℝ) * Real.log (t : ℝ) ≤
        4 * (k : ℝ) * (((k : ℝ) + 4) * (16 / 23)) + (2 / 21) * (t : ℝ) - 4 * (k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left (hlogt.trans (add_le_add_left hlog14 _))
        (by positivity : 0 ≤ 4 * (k : ℝ))
      have hterm : 4 * (k : ℝ) * ((t : ℝ) / (14 * (k : ℝ) ^ 2)) ≤ (2 / 21) * (t : ℝ) := by
        have heq : 4 * (k : ℝ) * ((t : ℝ) / (14 * (k : ℝ) ^ 2)) =
            (2 / (7 * (k : ℝ))) * (t : ℝ) := by
          field_simp [hk_pos.ne']; ring
        rw [heq]
        refine mul_le_mul_of_nonneg_right ?_ ht_pos.le
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have h4k_log2 : 4 * (k : ℝ) * ((k : ℝ) + 2) * Real.log 2 ≤
        4 * (k : ℝ) * ((k : ℝ) + 2) * (16 / 23) :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    nlinarith
  have hprod_lt5 :
      (t : ℝ) ^ k * (2 : ℝ) ^ (k * (k + 2)) * Real.exp (5 / 4) * Real.exp (-(t : ℝ) / 4) < 1 := by
    have hexp_lt :
        Real.exp ((k : ℝ) * Real.log (t : ℝ) + ((k * (k + 2) : ℕ) : ℝ) * Real.log 2 + 5 / 4) <
          Real.exp ((t : ℝ) / 4) := by
      apply Real.exp_lt_exp.mpr
      push_cast
      linarith
    have hlhs_eq :
        Real.exp ((k : ℝ) * Real.log (t : ℝ) + ((k * (k + 2) : ℕ) : ℝ) * Real.log 2 + 5 / 4) =
          (t : ℝ) ^ k * (2 : ℝ) ^ (k * (k + 2)) * Real.exp (5 / 4) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log ht_pos,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hlhs_eq] at hexp_lt
    calc (t : ℝ) ^ k * (2 : ℝ) ^ (k * (k + 2)) * Real.exp (5 / 4) * Real.exp (-(t : ℝ) / 4)
        < Real.exp ((t : ℝ) / 4) * Real.exp (-(t : ℝ) / 4) :=
          mul_lt_mul_of_pos_right hexp_lt (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  set totalBad : Set (EdgeIdx N → ℕ) :=
    ⋃ p : (Fin k ↪ Fin N) × SignVec k, badEvent N k t p.1 p.2
  have hcard_pairs :
      (Fintype.card ((Fin k ↪ Fin N) × SignVec k) : ℝ) ≤ (t : ℝ) ^ k * (2 : ℝ) ^ (k * (k + 2)) := by
    have hnat : Fintype.card ((Fin k ↪ Fin N) × SignVec k) ≤ t ^ k * 2 ^ (k * (k + 2)) := by
      rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      calc N.descFactorial k * 2 ^ k ≤ N ^ k * 2 ^ k :=
            Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow N k)
        _ ≤ (2 * t * 2 ^ k) ^ k * 2 ^ k := by
            have hN_le_2t : N ≤ 2 * t * 2 ^ k := by
              have hcast : (N : ℝ) ≤ ((2 * t * 2 ^ k : ℕ) : ℝ) := by
                push_cast
                have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
                have hr_le_t : r ≤ (t : ℝ) := Nat.le_ceil r
                nlinarith
              exact Nat.cast_le.mp hcast
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN_le_2t k)
        _ = t ^ k * (2 ^ (k + 1)) ^ k * 2 ^ k := by
            have hbase : 2 * t * 2 ^ k = t * 2 ^ (k + 1) := by rw [pow_succ']; ring
            rw [hbase, mul_pow]
        _ = t ^ k * 2 ^ (k * (k + 2)) := by
            rw [← pow_mul, mul_assoc, ← pow_add]
            congr 2
            ring
    exact_mod_cast hnat
  have hbad_lt_one : (tourMeasure N).real totalBad < 1 := by
    calc (tourMeasure N).real totalBad
        ≤ ∑ p : (Fin k ↪ Fin N) × SignVec k, (tourMeasure N).real (badEvent N k t p.1 p.2) :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _p : (Fin k ↪ Fin N) × SignVec k, Real.exp (5 / 4) * Real.exp (-(t : ℝ) / 4) :=
          Finset.sum_le_sum fun p _ ↦ hbad_single p.1 p.2
      _ = (Fintype.card ((Fin k ↪ Fin N) × SignVec k) : ℝ) *
            (Real.exp (5 / 4) * Real.exp (-(t : ℝ) / 4)) := by
          simp
      _ ≤ (t : ℝ) ^ k * (2 : ℝ) ^ (k * (k + 2)) *
            (Real.exp (5 / 4) * Real.exp (-(t : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right hcard_pairs (by positivity)
      _ = (t : ℝ) ^ k * (2 : ℝ) ^ (k * (k + 2)) * Real.exp (5 / 4) * Real.exp (-(t : ℝ) / 4) := by
          ring
      _ < 1 := hprod_lt5
  have hne_univ : totalBad ≠ Set.univ := by
    intro huniv
    rw [huniv, probReal_univ] at hbad_lt_one
    exact lt_irrefl 1 hbad_lt_one
  have hex : ∃ ω : EdgeIdx N → ℕ, ω ∉ totalBad := by
    by_contra hall
    push Not at hall
    exact hne_univ (Set.eq_univ_of_forall hall)
  obtain ⟨ω, hω⟩ := hex
  refine ⟨N, randomTournament N ω, hN_le, randomTournament_isOriented N ω,
    ⟨Fin.castLEEmb hk_le_N⟩, fun u a ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact hω (Set.mem_iUnion.mpr ⟨(u, a), hlt⟩)

end MainTheorem

end Papers.arxiv_2607_22915
