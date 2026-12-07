module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Ponniah, "The Capacity of the
   Relay Channel", arXiv:2609.15709 (v2), https://arxiv.org/abs/2609.15709. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Strong Conditional Typicality and Uniform Concentration on Discrete Channels

Symbol counts, sampled codeword positions, product conditional sequence measures, uniform Chebyshev
concentration of strong conditionally typical sets across arbitrary input codewords, and sharp
conditional typicality with vanishing deviation sequences.

## Main declarations

- `Papers.arxiv_2609_15709.symbolCount`,
  `Papers.arxiv_2609_15709.jointSymbolCount`,
  `Papers.arxiv_2609_15709.sampledPositions`,
  `Papers.arxiv_2609_15709.card_sampledPositions_eq`.
- `Papers.arxiv_2609_15709.condSeqPMF`, `Papers.arxiv_2609_15709.condSeqProb`,
  `Papers.arxiv_2609_15709.condSeqSetProb`,
  `Papers.arxiv_2609_15709.sampledCondSeqProb`,
  `Papers.arxiv_2609_15709.sampledCondSeqSetProb`,
  `Papers.arxiv_2609_15709.prod_sampledCondSeqProb_eq`.
- `Papers.arxiv_2609_15709.condTypicalSet`,
  `Papers.arxiv_2609_15709.sampledCondTypicalSet`,
  `Papers.arxiv_2609_15709.provisionalTypicalSet`,
  `Papers.arxiv_2609_15709.one_sub_sampledCondTypicalSet_prob_le`,
  `Papers.arxiv_2609_15709.tendsto_sampledCondTypicalSet_prob`,
  `Papers.arxiv_2609_15709.tendsto_sampledCondTypicalSet_sampledProb`,
  `Papers.arxiv_2609_15709.one_sub_condTypicalSet_prob_le`,
  `Papers.arxiv_2609_15709.tendsto_condTypicalSet_prob`.
- `Papers.arxiv_2609_15709.sharpEps`, `Papers.arxiv_2609_15709.sharpCondTypicalSet`,
  `Papers.arxiv_2609_15709.exists_vanishing_sharpCondTypicalSet_prob`.

## Source correspondence

Formalizes Section 2 (`\label{def:asampledcodeword}` through
`\label{corollary:measureofsharptypicalsets}`) of `arXiv:2609.15709v2`
(`typicalsequences.tex`).

## Formalization notes

None in the definitions and probability concentration statements in this module; see
`Papers/arxiv_2609_15709/SharpTypicality.lean` and `Papers/arxiv_2609_15709/README.md`
(`## Formalization Notes`) for the Section 2 volume-exponent slack sign and uncentered
marginal typicality statement notes.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_15709

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory Real Set

/-! ### Symbol counts, sampled positions, and conditional sequence measures -/

section CountsAndMeasures

variable {X Y : Type*}

/-- Number of occurrences `N(a | x)` of symbol `a` in a length-`n` sequence `x : Fin n → X`. -/
def symbolCount [DecidableEq X] {n : ℕ} (a : X) (x : Fin n → X) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i = a).card

/-- Definitional unfolding of `symbolCount`. -/
lemma symbolCount_def [DecidableEq X] {n : ℕ} (a : X) (x : Fin n → X) :
    symbolCount a x = (Finset.univ.filter fun i : Fin n ↦ x i = a).card := rfl

/-- Symbol count never exceeds sequence length `n`. -/
theorem symbolCount_le [DecidableEq X] {n : ℕ} (a : X) (x : Fin n → X) :
    symbolCount a x ≤ n := by
  rw [symbolCount_def]
  exact (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin n)

/-- Symbol count sum across a finite alphabet equals `n`. -/
theorem sum_symbolCount_eq [Fintype X] [DecidableEq X] {n : ℕ} (x : Fin n → X) :
    ∑ a : X, symbolCount a x = n := by
  simp_rw [symbolCount_def, Finset.card_filter, Finset.sum_comm (s := Finset.univ)
    (t := (Finset.univ : Finset (Fin n)))]
  simp

/-- Symbol count is invariant under coordinate permutations of `Fin n`. -/
@[simp, grind =]
theorem symbolCount_comp_perm [DecidableEq X] {n : ℕ} (a : X) (x : Fin n → X)
    (σ : Equiv.Perm (Fin n)) : symbolCount a (x ∘ σ) = symbolCount a x := by
  rw [symbolCount_def, symbolCount_def, Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp σ fun i : Fin n ↦ if x i = a then (1 : ℕ) else 0

/-- Number of joint occurrences `N((a, b) | (x, y))` of pair `(a, b)` across aligned
length-`n` sequences `x : Fin n → X` and `y : Fin n → Y`. -/
def jointSymbolCount [DecidableEq X] [DecidableEq Y] {n : ℕ} (a : X) (b : Y)
    (x : Fin n → X) (y : Fin n → Y) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i = a ∧ y i = b).card

/-- Definitional unfolding of `jointSymbolCount`. -/
lemma jointSymbolCount_def [DecidableEq X] [DecidableEq Y] {n : ℕ} (a : X) (b : Y)
    (x : Fin n → X) (y : Fin n → Y) :
    jointSymbolCount a b x y = (Finset.univ.filter fun i : Fin n ↦ x i = a ∧ y i = b).card := rfl

/-- Joint symbol count never exceeds the marginal symbol count `symbolCount a x`. -/
theorem jointSymbolCount_le_symbolCount [DecidableEq X] [DecidableEq Y] {n : ℕ} (a : X) (b : Y)
    (x : Fin n → X) (y : Fin n → Y) : jointSymbolCount a b x y ≤ symbolCount a x := by
  rw [jointSymbolCount_def, symbolCount_def]
  exact Finset.card_le_card fun i hi ↦ by simp_all

/-- Summing `jointSymbolCount a b x y` over `b : Y` recovers `symbolCount a x`. -/
theorem sum_jointSymbolCount_eq [DecidableEq X] [Fintype Y] [DecidableEq Y] {n : ℕ} (a : X)
    (x : Fin n → X) (y : Fin n → Y) :
    ∑ b : Y, jointSymbolCount a b x y = symbolCount a x := by
  simp_rw [jointSymbolCount_def, symbolCount_def, Finset.card_filter,
    Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin n)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxa : x i = a
  · simp [hxa]
  · simp [hxa]

/-- Joint symbol count is invariant under simultaneous coordinate permutations of `Fin n`. -/
@[simp, grind =]
theorem jointSymbolCount_comp_perm [DecidableEq X] [DecidableEq Y] {n : ℕ} (a : X) (b : Y)
    (x : Fin n → X) (y : Fin n → Y) (σ : Equiv.Perm (Fin n)) :
    jointSymbolCount a b (x ∘ σ) (y ∘ σ) = jointSymbolCount a b x y := by
  rw [jointSymbolCount_def, jointSymbolCount_def, Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp σ fun i : Fin n ↦ if x i = a ∧ y i = b then (1 : ℕ) else 0

/-- The `a`-sampled position set `x^{(n)}[a] = {i ∈ Fin n | x i = a}` of codeword `x`. -/
def sampledPositions [DecidableEq X] {n : ℕ} (a : X) (x : Fin n → X) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ x i = a

/-- Definitional unfolding of `sampledPositions`. -/
lemma sampledPositions_def [DecidableEq X] {n : ℕ} (a : X) (x : Fin n → X) :
    sampledPositions a x = Finset.univ.filter fun i : Fin n ↦ x i = a := rfl

/-- Membership characterization for `sampledPositions`. -/
@[simp, grind =]
theorem mem_sampledPositions_iff [DecidableEq X] {n : ℕ} {a : X} {x : Fin n → X} {i : Fin n} :
    i ∈ sampledPositions a x ↔ x i = a := by
  simp [sampledPositions_def]

/-- Cardinality of `sampledPositions a x` equals `symbolCount a x`. -/
@[simp, grind =]
theorem card_sampledPositions_eq [DecidableEq X] {n : ℕ} (a : X) (x : Fin n → X) :
    (sampledPositions a x).card = symbolCount a x := rfl

/-- Product conditional probability mass function `\mu^{(n)}_{Y | x}` over `Fin n → Y`
induced by discrete channel `W : DiscreteChannel X Y` and source sequence `x : Fin n → X`. -/
def condSeqPMF (W : DiscreteChannel X Y) {n : ℕ} (x : Fin n → X) : PMF (Fin n → Y) :=
  dmcExtend n W x

/-- Definitional unfolding of `condSeqPMF`. -/
lemma condSeqPMF_def (W : DiscreteChannel X Y) {n : ℕ} (x : Fin n → X) :
    condSeqPMF W x = dmcExtend n W x := rfl

/-- Pointwise evaluation of `condSeqPMF W x y` as the coordinate product `\prod_i W (x i) (y i)`. -/
@[simp, grind =]
theorem condSeqPMF_apply (W : DiscreteChannel X Y) {n : ℕ} (x : Fin n → X) (y : Fin n → Y) :
    condSeqPMF W x y = ∏ i : Fin n, W (x i) (y i) := by
  rw [condSeqPMF_def, dmcExtend_apply, PMF.pi_apply]

/-- Real-valued conditional sequence probability `\mu^{(n)}_{Y | x}(y)`. -/
def condSeqProb (W : DiscreteChannel X Y) {n : ℕ} (x : Fin n → X) (y : Fin n → Y) : ℝ :=
  (condSeqPMF W x y).toReal

/-- Definitional unfolding of `condSeqProb`. -/
lemma condSeqProb_def (W : DiscreteChannel X Y) {n : ℕ} (x : Fin n → X) (y : Fin n → Y) :
    condSeqProb W x y = (condSeqPMF W x y).toReal := rfl

/-- Nonnegativity of `condSeqProb`. -/
theorem condSeqProb_nonneg (W : DiscreteChannel X Y) {n : ℕ} (x : Fin n → X) (y : Fin n → Y) :
    0 ≤ condSeqProb W x y :=
  ENNReal.toReal_nonneg

/-- Product formula for `condSeqProb W x y`. -/
theorem condSeqProb_eq_prod (W : DiscreteChannel X Y) {n : ℕ} (x : Fin n → X) (y : Fin n → Y) :
    condSeqProb W x y = ∏ i : Fin n, (W (x i) (y i)).toReal := by
  rw [condSeqProb_def, condSeqPMF_apply, ENNReal.toReal_prod]

/-- Permutation invariance of `condSeqProb`. -/
@[simp, grind =]
theorem condSeqProb_comp_perm (W : DiscreteChannel X Y) {n : ℕ} (x : Fin n → X) (y : Fin n → Y)
    (σ : Equiv.Perm (Fin n)) :
    condSeqProb W (x ∘ σ) (y ∘ σ) = condSeqProb W x y := by
  rw [condSeqProb_eq_prod, condSeqProb_eq_prod]
  exact Equiv.prod_comp σ fun i : Fin n ↦ (W (x i) (y i)).toReal

/-- Conditional probability mass `\mu^{(n)}_{Y | x}(A)` of a finite set `A : Finset (Fin n → Y)`. -/
def condSeqSetProb (W : DiscreteChannel X Y) {n : ℕ} (x : Fin n → X)
    (A : Finset (Fin n → Y)) : ℝ :=
  ∑ y ∈ A, condSeqProb W x y

/-- Definitional unfolding of `condSeqSetProb`. -/
lemma condSeqSetProb_def (W : DiscreteChannel X Y) {n : ℕ} (x : Fin n → X)
    (A : Finset (Fin n → Y)) : condSeqSetProb W x A = ∑ y ∈ A, condSeqProb W x y := rfl

/-- Nonnegativity of `condSeqSetProb`. -/
theorem condSeqSetProb_nonneg (W : DiscreteChannel X Y) {n : ℕ} (x : Fin n → X)
    (A : Finset (Fin n → Y)) : 0 ≤ condSeqSetProb W x A :=
  Finset.sum_nonneg fun y _ ↦ condSeqProb_nonneg W x y

/-- Upper bound `condSeqSetProb W x A ≤ 1`. -/
theorem condSeqSetProb_le_one (W : DiscreteChannel X Y) {n : ℕ} (x : Fin n → X)
    (A : Finset (Fin n → Y)) : condSeqSetProb W x A ≤ 1 := by
  rw [condSeqSetProb_def]
  simp_rw [condSeqProb_def]
  rw [← ENNReal.toReal_sum fun y _ ↦ PMF.apply_ne_top _ _]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    ((sum_le_tsum A).trans_eq ((condSeqPMF W x).tsum_coe.trans ENNReal.ofReal_one.symm))

/-- Monotonicity of `condSeqSetProb` in the subset argument. -/
theorem condSeqSetProb_mono (W : DiscreteChannel X Y) {n : ℕ}
    (x : Fin n → X) {A B : Finset (Fin n → Y)} (hAB : A ⊆ B) :
    condSeqSetProb W x A ≤ condSeqSetProb W x B :=
  Finset.sum_le_sum_of_subset_of_nonneg hAB fun y _ _ ↦ condSeqProb_nonneg W x y

/-- Complement probability identity `condSeqSetProb W x A + condSeqSetProb W x (univ \ A) = 1`. -/
theorem condSeqSetProb_add_compl [Fintype Y] [DecidableEq Y] (W : DiscreteChannel X Y) {n : ℕ}
    (x : Fin n → X) (A : Finset (Fin n → Y)) :
    condSeqSetProb W x A + condSeqSetProb W x (Finset.univ \ A) = 1 := by
  rw [condSeqSetProb_def, condSeqSetProb_def, add_comm,
    Finset.sum_sdiff (Finset.subset_univ A)]
  simpa only [condSeqProb_def] using (condSeqPMF W x).sum_toReal_eq_one

/-- Intersection lower bound `condSeqSetProb W x A + condSeqSetProb W x B - 1 ≤
condSeqSetProb W x (A ∩ B)`. -/
theorem condSeqSetProb_add_sub_one_le_inter [DecidableEq Y] (W : DiscreteChannel X Y)
    {n : ℕ} (x : Fin n → X) (A B : Finset (Fin n → Y)) :
    condSeqSetProb W x A + condSeqSetProb W x B - 1 ≤ condSeqSetProb W x (A ∩ B) := by
  have hsum : condSeqSetProb W x (A ∪ B) + condSeqSetProb W x (A ∩ B) =
      condSeqSetProb W x A + condSeqSetProb W x B := by
    rw [condSeqSetProb_def, condSeqSetProb_def, condSeqSetProb_def, condSeqSetProb_def]
    exact Finset.sum_union_inter
  linarith [condSeqSetProb_le_one W x (A ∪ B)]

/-- Sampled conditional weight `\mu^{(n)}_{Y | x[a]}(y)` on `i ∈ sampledPositions a x`. -/
def sampledCondSeqProb [DecidableEq X] (W : DiscreteChannel X Y) {n : ℕ} (x : Fin n → X)
    (a : X) (y : Fin n → Y) : ℝ :=
  ∏ i ∈ sampledPositions a x, (W (x i) (y i)).toReal

/-- Definitional unfolding of `sampledCondSeqProb`. -/
lemma sampledCondSeqProb_def [DecidableEq X] (W : DiscreteChannel X Y) {n : ℕ} (x : Fin n → X)
    (a : X) (y : Fin n → Y) :
    sampledCondSeqProb W x a y = ∏ i ∈ sampledPositions a x, (W (x i) (y i)).toReal := rfl

/-- Nonnegativity of `sampledCondSeqProb`. -/
theorem sampledCondSeqProb_nonneg [DecidableEq X] (W : DiscreteChannel X Y) {n : ℕ} (x : Fin n → X)
    (a : X) (y : Fin n → Y) : 0 ≤ sampledCondSeqProb W x a y :=
  Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Product decomposition `\prod_{a ∈ X} \mu^{(n)}_{Y | x[a]}(y) = \mu^{(n)}_{Y | x}(y)`. -/
theorem prod_sampledCondSeqProb_eq [Fintype X] [DecidableEq X] (W : DiscreteChannel X Y) {n : ℕ}
    (x : Fin n → X) (y : Fin n → Y) :
    (∏ a : X, sampledCondSeqProb W x a y) = condSeqProb W x y := by
  have hpart : (Finset.univ : Finset (Fin n)) =
      Finset.univ.biUnion (fun a : X ↦ sampledPositions a x) := by
    ext i
    simp
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset X) (fun a ↦ sampledPositions a x) := by
    intro a₁ _ a₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    exact hne ((mem_sampledPositions_iff.mp hi₁).symm.trans (mem_sampledPositions_iff.mp hi₂))
  rw [condSeqProb_eq_prod, hpart, Finset.prod_biUnion hdisj]
  rfl

/-- Every coordinate factor `(W u v).toReal` is at most `1`. -/
lemma toReal_channel_le_one (W : DiscreteChannel X Y) (u : X) (v : Y) :
    (W u v).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ PMF.coe_le_one (W u) v)

/-- Pointwise dominance `condSeqProb W x y ≤ sampledCondSeqProb W x a y`. -/
theorem condSeqProb_le_sampledCondSeqProb [DecidableEq X] (W : DiscreteChannel X Y) {n : ℕ}
    (x : Fin n → X) (a : X) (y : Fin n → Y) :
    condSeqProb W x y ≤ sampledCondSeqProb W x a y := by
  rw [condSeqProb_eq_prod, sampledCondSeqProb_def,
    ← Finset.prod_sdiff (Finset.subset_univ (sampledPositions a x))]
  have hrest : (∏ i ∈ Finset.univ \ sampledPositions a x, (W (x i) (y i)).toReal) ≤ 1 :=
    (Finset.prod_induction (fun i ↦ (W (x i) (y i)).toReal) (fun p : ℝ ↦ 0 ≤ p ∧ p ≤ 1)
      (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩)
      ⟨zero_le_one, le_rfl⟩
      fun i _ ↦ ⟨ENNReal.toReal_nonneg, toReal_channel_le_one W (x i) (y i)⟩).2
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) hrest

/-- Sampled subset weight `\mu^{(n)}_{Y | x[a]}(A)`. -/
def sampledCondSeqSetProb [DecidableEq X] (W : DiscreteChannel X Y) {n : ℕ}
    (x : Fin n → X) (a : X) (A : Finset (Fin n → Y)) : ℝ :=
  ∑ y ∈ A, sampledCondSeqProb W x a y

/-- Definitional unfolding of `sampledCondSeqSetProb`. -/
lemma sampledCondSeqSetProb_def [DecidableEq X] (W : DiscreteChannel X Y) {n : ℕ}
    (x : Fin n → X) (a : X) (A : Finset (Fin n → Y)) :
    sampledCondSeqSetProb W x a A = ∑ y ∈ A, sampledCondSeqProb W x a y := rfl

/-- Subset dominance `condSeqSetProb W x A ≤ sampledCondSeqSetProb W x a A`. -/
theorem condSeqSetProb_le_sampledCondSeqSetProb [DecidableEq X]
    (W : DiscreteChannel X Y) {n : ℕ} (x : Fin n → X) (a : X) (A : Finset (Fin n → Y)) :
    condSeqSetProb W x A ≤ sampledCondSeqSetProb W x a A :=
  Finset.sum_le_sum fun y _ ↦ condSeqProb_le_sampledCondSeqProb W x a y

end CountsAndMeasures

/-! ### Conditional typical sets and uniform Chebyshev concentration -/

section ConditionalTypicality

variable {X Y : Type*}

private lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  calc ∑ x ∈ s.biUnion t, f x
      ≤ ∑ x ∈ s.biUnion t, ∑ i ∈ s, if x ∈ t i then f x else 0 := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        obtain ⟨i₀, hi₀_s, hi₀_t⟩ := Finset.mem_biUnion.mp hx
        have h1 : f x = if x ∈ t i₀ then f x else 0 := by
          simp [hi₀_t]
        refine h1.trans_le (Finset.single_le_sum (f := fun i ↦ if x ∈ t i then f x else 0)
          (fun i _ ↦ ?_) hi₀_s)
        by_cases hxti : x ∈ t i
        · simp [hxti, hf x]
        · simp [hxti]
    _ = ∑ i ∈ s, ∑ x ∈ s.biUnion t, if x ∈ t i then f x else 0 := Finset.sum_comm
    _ = ∑ i ∈ s, ∑ x ∈ t i, f x := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext x
        simp only [Finset.mem_filter, Finset.mem_biUnion, and_iff_right_iff_imp]
        exact fun hx ↦ ⟨i, hi, hx⟩

/-- Strong conditionally typical set `T^{(n)}_\varepsilon(Y | x)` consisting of sequences
`y : Fin n → Y` whose empirical joint frequency with `x` is within `\varepsilon` of
`W a b * (symbolCount a x / n)` for all `(a, b) ∈ X × Y`. -/
def condTypicalSet [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (ε : ℝ) (x : Fin n → X) :
    Finset (Fin n → Y) :=
  Finset.univ.filter fun y : Fin n → Y ↦ ∀ (a : X) (b : Y),
    |(jointSymbolCount a b x y : ℝ) / (n : ℝ) -
      (W a b).toReal * ((symbolCount a x : ℝ) / (n : ℝ))| < ε

/-- Definitional unfolding of `condTypicalSet`. -/
lemma condTypicalSet_def [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (ε : ℝ) (x : Fin n → X) :
    condTypicalSet W ε x = Finset.univ.filter fun y : Fin n → Y ↦ ∀ (a : X) (b : Y),
      |(jointSymbolCount a b x y : ℝ) / (n : ℝ) -
        (W a b).toReal * ((symbolCount a x : ℝ) / (n : ℝ))| < ε := rfl

/-- Membership characterization for `condTypicalSet`. -/
@[simp, grind =]
theorem mem_condTypicalSet_iff [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {W : DiscreteChannel X Y} {n : ℕ} {ε : ℝ} {x : Fin n → X} {y : Fin n → Y} :
    y ∈ condTypicalSet W ε x ↔ ∀ (a : X) (b : Y),
      |(jointSymbolCount a b x y : ℝ) / (n : ℝ) -
        (W a b).toReal * ((symbolCount a x : ℝ) / (n : ℝ))| < ε := by
  simp [condTypicalSet_def]

/-- Factored relative-frequency equivalence for `condTypicalSet` on positive symbol counts. -/
theorem mem_condTypicalSet_iff_relFreq [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {W : DiscreteChannel X Y} {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) {x : Fin n → X}
    {y : Fin n → Y} :
    y ∈ condTypicalSet W ε x ↔ ∀ (a : X) (b : Y), symbolCount a x ≠ 0 →
      ((symbolCount a x : ℝ) / (n : ℝ)) *
        |(jointSymbolCount a b x y : ℝ) / (symbolCount a x : ℝ) - (W a b).toReal| < ε := by
  rw [mem_condTypicalSet_iff]
  refine forall_congr' fun a ↦ forall_congr' fun b ↦ ?_
  by_cases ha : symbolCount a x = 0
  · have hj : jointSymbolCount a b x y = 0 :=
      Nat.eq_zero_of_le_zero ((jointSymbolCount_le_symbolCount a b x y).trans_eq ha)
    simp [ha, hj, hε]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have ha_pos : (0 : ℝ) < symbolCount a x := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
    have hfreq_pos : 0 < (symbolCount a x : ℝ) / (n : ℝ) := div_pos ha_pos hn_pos
    have hid : (jointSymbolCount a b x y : ℝ) / (n : ℝ) -
        (W a b).toReal * ((symbolCount a x : ℝ) / (n : ℝ)) =
        ((symbolCount a x : ℝ) / (n : ℝ)) *
          ((jointSymbolCount a b x y : ℝ) / (symbolCount a x : ℝ) - (W a b).toReal) := by
      field_simp
    rw [hid, abs_mul, abs_of_pos hfreq_pos]
    exact ⟨fun h _ ↦ h, fun h ↦ h ha⟩

/-- Permutation equivariance of `condTypicalSet` membership. -/
@[grind =]
theorem mem_condTypicalSet_perm [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {W : DiscreteChannel X Y} {n : ℕ} {ε : ℝ} {x : Fin n → X}
    {y : Fin n → Y} (σ : Equiv.Perm (Fin n)) :
    (y ∘ σ) ∈ condTypicalSet W ε (x ∘ σ) ↔ y ∈ condTypicalSet W ε x := by
  simp [mem_condTypicalSet_iff]

/-- Permutation invariance of `condSeqSetProb W x (condTypicalSet W ε x)`. -/
@[simp, grind =]
theorem condSeqSetProb_condTypicalSet_perm [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (ε : ℝ) (x : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    condSeqSetProb W (x ∘ σ) (condTypicalSet W ε (x ∘ σ)) =
      condSeqSetProb W x (condTypicalSet W ε x) := by
  let pEquiv : (Fin n → Y) ≃ (Fin n → Y) :=
    { toFun := fun y ↦ y ∘ σ
      invFun := fun y ↦ y ∘ σ.symm
      left_inv := fun y ↦ by ext i; simp
      right_inv := fun y ↦ by ext i; simp }
  rw [condSeqSetProb_def, condSeqSetProb_def, condTypicalSet_def, condTypicalSet_def,
    Finset.sum_filter, Finset.sum_filter, ← pEquiv.sum_comp]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  dsimp [pEquiv]
  simp only [jointSymbolCount_comp_perm, symbolCount_comp_perm, condSeqProb_comp_perm]

/-- Sampled strong conditionally typical set `T^{(n)}_\varepsilon(Y | x[a])` fixing `a : X`. -/
def sampledCondTypicalSet [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (ε : ℝ) (x : Fin n → X) (a : X) :
    Finset (Fin n → Y) :=
  Finset.univ.filter fun y : Fin n → Y ↦ ∀ b : Y,
    |(jointSymbolCount a b x y : ℝ) / (n : ℝ) -
      (W a b).toReal * ((symbolCount a x : ℝ) / (n : ℝ))| < ε

/-- Definitional unfolding of `sampledCondTypicalSet`. -/
lemma sampledCondTypicalSet_def [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (ε : ℝ) (x : Fin n → X) (a : X) :
    sampledCondTypicalSet W ε x a = Finset.univ.filter fun y : Fin n → Y ↦ ∀ b : Y,
      |(jointSymbolCount a b x y : ℝ) / (n : ℝ) -
        (W a b).toReal * ((symbolCount a x : ℝ) / (n : ℝ))| < ε := rfl

/-- Membership characterization for `sampledCondTypicalSet`. -/
@[simp, grind =]
theorem mem_sampledCondTypicalSet_iff [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {W : DiscreteChannel X Y} {n : ℕ} {ε : ℝ} {x : Fin n → X} {a : X} {y : Fin n → Y} :
    y ∈ sampledCondTypicalSet W ε x a ↔ ∀ b : Y,
      |(jointSymbolCount a b x y : ℝ) / (n : ℝ) -
        (W a b).toReal * ((symbolCount a x : ℝ) / (n : ℝ))| < ε := by
  simp [sampledCondTypicalSet_def]

/-- `y ∈ condTypicalSet W ε x` iff `y ∈ sampledCondTypicalSet W ε x a` for all `a : X`. -/
theorem mem_condTypicalSet_iff_forall_sampled [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] {W : DiscreteChannel X Y} {n : ℕ} {ε : ℝ} {x : Fin n → X} {y : Fin n → Y} :
    y ∈ condTypicalSet W ε x ↔ ∀ a : X, y ∈ sampledCondTypicalSet W ε x a := by
  simp only [mem_condTypicalSet_iff, mem_sampledCondTypicalSet_iff]

/-- Provisional tighter typical set `\tilde{T}^{(n)}_\varepsilon(Y | x[a])` dropping
`N(a|x) / n`. -/
def provisionalTypicalSet [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (ε : ℝ) (x : Fin n → X) (a : X) :
    Finset (Fin n → Y) :=
  Finset.univ.filter fun y : Fin n → Y ↦ 0 < symbolCount a x ∧ ∀ b : Y,
    |(jointSymbolCount a b x y : ℝ) / (symbolCount a x : ℝ) - (W a b).toReal| < ε

/-- Definitional unfolding of `provisionalTypicalSet`. -/
lemma provisionalTypicalSet_def [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (ε : ℝ) (x : Fin n → X) (a : X) :
    provisionalTypicalSet W ε x a = Finset.univ.filter fun y : Fin n → Y ↦
      0 < symbolCount a x ∧ ∀ b : Y,
        |(jointSymbolCount a b x y : ℝ) / (symbolCount a x : ℝ) - (W a b).toReal| < ε := rfl

/-- Inclusion `\tilde{T}^{(n)}_\varepsilon(Y | x[a]) ⊆ T^{(n)}_\varepsilon(Y | x[a])`
since `N(a | x) / n ≤ 1`. -/
theorem provisionalTypicalSet_subset_sampledCondTypicalSet [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n) (ε : ℝ) (x : Fin n → X)
    (a : X) : provisionalTypicalSet W ε x a ⊆ sampledCondTypicalSet W ε x a := by
  intro y hy
  rw [provisionalTypicalSet_def, Finset.mem_filter] at hy
  rcases hy with ⟨_, ha_pos, hyb⟩
  rw [mem_sampledCondTypicalSet_iff]
  intro b
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hna_pos : (0 : ℝ) < symbolCount a x := Nat.cast_pos.mpr ha_pos
  have hid : (jointSymbolCount a b x y : ℝ) / (n : ℝ) -
      (W a b).toReal * ((symbolCount a x : ℝ) / (n : ℝ)) =
      ((symbolCount a x : ℝ) / (n : ℝ)) *
        ((jointSymbolCount a b x y : ℝ) / (symbolCount a x : ℝ) - (W a b).toReal) := by
    field_simp
  rw [hid, abs_mul, abs_of_pos (div_pos hna_pos hn_pos)]
  have hle_one : (symbolCount a x : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]
    exact Nat.cast_le.mpr (symbolCount_le a x)
  exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hle_one) (hyb b)

private lemma pi_splitAt_toReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : ι → PMF Y) (i : ι) (z : Y) (rest : {k : ι // k ≠ i} → Y) :
    (PMF.pi ν ((Equiv.piSplitAt i (fun _ ↦ Y)).symm (z, rest))).toReal =
      (ν i z).toReal * (PMF.pi (fun k : {k : ι // k ≠ i} ↦ ν k.1) rest).toReal := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ Y)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (z, rest) i = z := by simp [eqv]
  rw [hi]
  congr 1
  rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (z, rest) k.1 = rest k := by simp [eqv, k.2]
  change (ν k.1 (eqv (z, rest) k.1)).toReal = (ν k.1 (rest k)).toReal
  rw [hk]

private lemma sum_pi_coord_mul [Fintype Y] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : ι → PMF Y) (i : ι) (g : Y → ℝ) :
    (∑ y : ι → Y, (PMF.pi ν y).toReal * g (y i)) = ∑ z : Y, (ν i z).toReal * g z := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ Y)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (z : Y) (rest : {k : ι // k ≠ i} → Y),
      (PMF.pi ν (eqv (z, rest))).toReal * g (eqv (z, rest) i) =
        ((ν i z).toReal * g z) *
          (PMF.pi (fun k : {k : ι // k ≠ i} ↦ ν k.1) rest).toReal := fun z rest ↦ by
    have hi : eqv (z, rest) i = z := by simp [eqv]
    rw [hi, pi_splitAt_toReal ν i z rest]
    ring
  simp_rw [hterm, ← Finset.mul_sum,
    (PMF.pi (fun k : {k : ι // k ≠ i} ↦ ν k.1)).sum_toReal_eq_one, mul_one]

private lemma sum_pi_two_coords_mul [Fintype Y] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : ι → PMF Y) {i j : ι} (hne : j ≠ i) (g₁ g₂ : Y → ℝ) :
    (∑ y : ι → Y, (PMF.pi ν y).toReal * (g₁ (y i) * g₂ (y j))) =
      (∑ z : Y, (ν i z).toReal * g₁ z) * (∑ w : Y, (ν j w).toReal * g₂ w) := by
  let eqv1 := (Equiv.piSplitAt i (fun _ ↦ Y)).symm
  let j₀ : {k : ι // k ≠ i} := ⟨j, hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (z : Y) (rest : {k : ι // k ≠ i} → Y),
      (PMF.pi ν (eqv1 (z, rest))).toReal * (g₁ (eqv1 (z, rest) i) * g₂ (eqv1 (z, rest) j)) =
        ((ν i z).toReal * g₁ z) *
          ((PMF.pi (fun k : {k : ι // k ≠ i} ↦ ν k.1) rest).toReal * g₂ (rest j₀)) :=
    fun z rest ↦ by
      have h1 : eqv1 (z, rest) i = z := by simp [eqv1]
      have h2 : eqv1 (z, rest) j = rest j₀ := by simp [eqv1, j₀, hne]
      rw [h1, h2, pi_splitAt_toReal ν i z rest]
      ring
  simp_rw [hs1, ← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  exact sum_pi_coord_mul (fun k : {k : ι // k ≠ i} ↦ ν k.1) j₀ g₂

private lemma sum_pi_subset_variance [Fintype Y] {n : ℕ} (ν : Fin n → PMF Y) (S : Finset (Fin n))
    (g : Fin n → Y → ℝ) (hmean : ∀ i ∈ S, ∑ z : Y, (ν i z).toReal * g i z = 0) :
    (∑ y : Fin n → Y, (PMF.pi ν y).toReal * (∑ i ∈ S, g i (y i)) ^ 2) =
      ∑ i ∈ S, ∑ z : Y, (ν i z).toReal * (g i z) ^ 2 := by
  classical
  have hexp : ∀ y : Fin n → Y,
      (PMF.pi ν y).toReal * (∑ i ∈ S, g i (y i)) ^ 2 =
        ∑ i ∈ S, ∑ j ∈ S, (PMF.pi ν y).toReal * (g i (y i) * g j (y j)) := fun y ↦ by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_comm]
  have hpair : ∀ j ∈ S,
      (∑ y : Fin n → Y, (PMF.pi ν y).toReal * (g i (y i) * g j (y j))) =
        if j = i then ∑ z : Y, (ν i z).toReal * (g i z) ^ 2 else 0 := fun j hj ↦ by
    split_ifs with hji
    · subst hji
      simp_rw [← sq]
      exact sum_pi_coord_mul ν j (fun z ↦ (g j z) ^ 2)
    · rw [sum_pi_two_coords_mul ν hji (g i) (g j), hmean i hi, hmean j hj, zero_mul]
  rw [Finset.sum_congr rfl hpair, Finset.sum_ite_eq' S i (fun _ ↦ _)]
  simp [hi]

private lemma centered_indicator_variance_le [Fintype Y] [DecidableEq Y] (p : PMF Y) (b : Y) :
    (∑ z : Y, (p z).toReal * ((if z = b then (1 : ℝ) else 0) - (p b).toReal) ^ 2) ≤ 1 / 4 := by
  have hexp : ∀ z : Y,
      (p z).toReal * ((if z = b then (1 : ℝ) else 0) - (p b).toReal) ^ 2 =
        (if z = b then (1 - 2 * (p b).toReal) * (p b).toReal else 0) +
          (p z).toReal * (p b).toReal ^ 2 := fun z ↦ by
    split_ifs with hzb
    · rw [hzb]
      ring
    · ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
  nlinarith [sq_nonneg ((p b).toReal - 1 / 2)]

private lemma bad_symbol_prob_le [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (x : Fin n → X) (a : X) (b : Y)
    {ε : ℝ} (hε : 0 < ε) (ha : 0 < symbolCount a x) :
    condSeqSetProb W x (Finset.univ.filter fun y : Fin n → Y ↦
      ε ≤ |(jointSymbolCount a b x y : ℝ) / (symbolCount a x : ℝ) - (W a b).toReal|) ≤
      1 / (4 * (symbolCount a x : ℝ) * ε ^ 2) := by
  let S := sampledPositions a x
  let B := Finset.univ.filter fun y : Fin n → Y ↦
    ε ≤ |(jointSymbolCount a b x y : ℝ) / (symbolCount a x : ℝ) - (W a b).toReal|
  let g : Fin n → Y → ℝ := fun _ z ↦ (if z = b then (1 : ℝ) else 0) - (W a b).toReal
  have ha_pos : (0 : ℝ) < symbolCount a x := Nat.cast_pos.mpr ha
  have hmean : ∀ i ∈ S, ∑ z : Y, (W (x i) z).toReal * g i z = 0 := fun i hi ↦ by
    have hxi : x i = a := mem_sampledPositions_iff.mp hi
    dsimp [g]
    rw [hxi]
    have hterm : ∀ z : Y,
        (W a z).toReal * ((if z = b then (1 : ℝ) else 0) - (W a b).toReal) =
          (if z = b then (W a b).toReal else 0) - (W a z).toReal * (W a b).toReal := fun z ↦ by
      split_ifs with hzb
      · rw [hzb]
        ring
      · ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, ← Finset.sum_mul, (W a).sum_toReal_eq_one, one_mul,
      sub_self]
  have hvar : (∑ y : Fin n → Y, (condSeqPMF W x y).toReal * (∑ i ∈ S, g i (y i)) ^ 2) ≤
      (symbolCount a x : ℝ) / 4 := by
    rw [condSeqPMF_def, dmcExtend_def, sum_pi_subset_variance (fun i ↦ W (x i)) S g hmean]
    calc ∑ i ∈ S, ∑ z : Y, (W (x i) z).toReal * (g i z) ^ 2
        ≤ ∑ _i ∈ S, (1 / 4 : ℝ) := Finset.sum_le_sum fun i hi ↦ by
          rw [mem_sampledPositions_iff.mp hi]
          exact centered_indicator_variance_le (W a) b
      _ = (symbolCount a x : ℝ) / 4 := by
          rw [Finset.sum_const, card_sampledPositions_eq, nsmul_eq_mul]
          ring
  have hsum_id : ∀ y : Fin n → Y,
      (∑ i ∈ S, g i (y i)) =
        (jointSymbolCount a b x y : ℝ) - (symbolCount a x : ℝ) * (W a b).toReal := fun y ↦ by
    have hjoint : (jointSymbolCount a b x y : ℝ) = ∑ i ∈ S, (if y i = b then (1 : ℝ) else 0) := by
      rw [jointSymbolCount_def, Finset.card_filter]
      simp_rw [S, sampledPositions_def, Finset.sum_filter]
      push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by
        by_cases hxa : x i = a <;> by_cases hyb : y i = b <;> simp [hxa, hyb]
    dsimp [g]
    rw [Finset.sum_sub_distrib, ← hjoint, Finset.sum_const, card_sampledPositions_eq, nsmul_eq_mul]
  have hmarkov : ((symbolCount a x : ℝ) ^ 2 * ε ^ 2) * condSeqSetProb W x B ≤
      ∑ y : Fin n → Y, (condSeqPMF W x y).toReal * (∑ i ∈ S, g i (y i)) ^ 2 := by
    rw [condSeqSetProb_def, Finset.mul_sum]
    refine (Finset.sum_le_sum fun y hy ↦ ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun y ↦
        mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    have hy' : ε ≤ |(jointSymbolCount a b x y : ℝ) / (symbolCount a x : ℝ) - (W a b).toReal| :=
      (Finset.mem_filter.mp hy).2
    have hdiff_eq : (∑ i ∈ S, g i (y i)) =
        (symbolCount a x : ℝ) *
          ((jointSymbolCount a b x y : ℝ) / (symbolCount a x : ℝ) - (W a b).toReal) := by
      rw [hsum_id]
      field_simp
    have hsq_ge : (symbolCount a x : ℝ) ^ 2 * ε ^ 2 ≤ (∑ i ∈ S, g i (y i)) ^ 2 := by
      rw [hdiff_eq, mul_pow]
      have habs : |ε| ≤
          |(jointSymbolCount a b x y : ℝ) / (symbolCount a x : ℝ) - (W a b).toReal| := by
        rw [abs_of_pos hε]
        exact hy'
      exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr habs) (sq_nonneg _)
    rw [condSeqProb_def, mul_comm]
    exact mul_le_mul_of_nonneg_left hsq_ge ENNReal.toReal_nonneg
  have hden_pos : 0 < (symbolCount a x : ℝ) ^ 2 * ε ^ 2 :=
    mul_pos (sq_pos_of_pos ha_pos) (sq_pos_of_pos hε)
  calc condSeqSetProb W x B
      ≤ ((symbolCount a x : ℝ) / 4) / ((symbolCount a x : ℝ) ^ 2 * ε ^ 2) :=
        (le_div_iff₀' hden_pos).mpr (hmarkov.trans hvar)
    _ = 1 / (4 * (symbolCount a x : ℝ) * ε ^ 2) := by
        field_simp

/-- Uniform finite-sample Chebyshev bound for `sampledCondTypicalSet`: whenever
`symbolCount a x ≥ Real.sqrt n`, `1 - condSeqSetProb W x (sampledCondTypicalSet W ε x a) ≤
|Y| / (4 * Real.sqrt n * ε^2)`. -/
theorem one_sub_sampledCondTypicalSet_prob_le [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (x : Fin n → X)
    (a : X) (hsqrt : Real.sqrt n ≤ (symbolCount a x : ℝ)) :
    1 - condSeqSetProb W x (sampledCondTypicalSet W ε x a) ≤
      (Fintype.card Y : ℝ) / (4 * Real.sqrt n * ε ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have ha_pos : 0 < symbolCount a x := Nat.cast_pos.mp (lt_of_lt_of_le hsqrt_pos hsqrt)
  let B : Y → Finset (Fin n → Y) := fun b ↦ Finset.univ.filter fun y : Fin n → Y ↦
    ε ≤ |(jointSymbolCount a b x y : ℝ) / (symbolCount a x : ℝ) - (W a b).toReal|
  have hcompl_sub : Finset.univ \ sampledCondTypicalSet W ε x a ⊆ Finset.univ.biUnion B := by
    intro y hy
    have hnot : y ∉ provisionalTypicalSet W ε x a := fun hp ↦
      (Finset.mem_sdiff.mp hy).2 (provisionalTypicalSet_subset_sampledCondTypicalSet W hn ε x a hp)
    rw [provisionalTypicalSet_def, Finset.mem_filter, not_and, not_and] at hnot
    push Not at hnot
    obtain ⟨b, hb⟩ := hnot (Finset.mem_univ y) ha_pos
    exact Finset.mem_biUnion.mpr
      ⟨b, Finset.mem_univ b, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hb⟩⟩
  have h1 : 1 - condSeqSetProb W x (sampledCondTypicalSet W ε x a) =
      condSeqSetProb W x (Finset.univ \ sampledCondTypicalSet W ε x a) := by
    linarith [condSeqSetProb_add_compl W x (sampledCondTypicalSet W ε x a)]
  rw [h1]
  refine (condSeqSetProb_mono W x hcompl_sub).trans ?_
  rw [condSeqSetProb_def]
  refine (sum_biUnion_le_sum Finset.univ B _ fun y ↦ condSeqProb_nonneg W x y).trans ?_
  calc ∑ b : Y, condSeqSetProb W x (B b)
      ≤ ∑ _b : Y, 1 / (4 * (symbolCount a x : ℝ) * ε ^ 2) :=
        Finset.sum_le_sum fun b _ ↦ bad_symbol_prob_le W x a b hε ha_pos
    _ ≤ ∑ _b : Y, 1 / (4 * Real.sqrt n * ε ^ 2) := Finset.sum_le_sum fun _ _ ↦ by
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) (sq_nonneg ε)
    _ = (Fintype.card Y : ℝ) / (4 * Real.sqrt n * ε ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]

/-- Uniform convergence of `condSeqSetProb W (x n) (sampledCondTypicalSet W ε (x n) a)` to `1`
when `|x_n[a]| ≥ \sqrt{n}`. -/
theorem tendsto_sampledCondTypicalSet_prob [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) (a : X) (x : ∀ n : ℕ, Fin n → X)
    (hsqrt : ∀ n : ℕ, 1 ≤ n → Real.sqrt n ≤ (symbolCount a (x n) : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, 1 ≤ n →
        1 - δ n < condSeqSetProb W (x n) (sampledCondTypicalSet W ε (x n) a) := by
  let δ : ℕ → ℝ := fun n ↦
    if n = 0 then 1 else ((Fintype.card Y : ℝ) + 1) / (4 * Real.sqrt n * ε ^ 2)
  refine ⟨δ, ?_, fun n hn ↦ ?_⟩
  · have hlim : Filter.Tendsto
        (fun n : ℕ ↦ ((Fintype.card Y : ℝ) + 1) / (4 * Real.sqrt n * ε ^ 2))
        Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt n) Filter.atTop Filter.atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have hden : Filter.Tendsto (fun n : ℕ ↦ 4 * Real.sqrt n * ε ^ 2)
          Filter.atTop Filter.atTop :=
        (hsq.const_mul_atTop (by norm_num)).atTop_mul_const (sq_pos_of_pos hε)
      exact tendsto_const_nhds.div_atTop hden
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [δ, Nat.ne_of_gt hn]
  · have hn0 : n ≠ 0 := Nat.ne_of_gt hn
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hstrict : (Fintype.card Y : ℝ) / (4 * Real.sqrt n * ε ^ 2) < δ n := by
      simp only [δ, hn0, ite_false]
      exact div_lt_div_of_pos_right (lt_add_one _) (by positivity)
    have hcheb := one_sub_sampledCondTypicalSet_prob_le W hn hε (x n) a (hsqrt n hn)
    linarith

/-- Uniform convergence of `sampledCondSeqSetProb W (x n) a (sampledCondTypicalSet W ε (x n) a)`
to `1` when `|x_n[a]| ≥ \sqrt{n}` (`\label{lemma:typicalsets}`, eq. (120)). -/
theorem tendsto_sampledCondTypicalSet_sampledProb [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) (a : X) (x : ∀ n : ℕ, Fin n → X)
    (hsqrt : ∀ n : ℕ, 1 ≤ n → Real.sqrt n ≤ (symbolCount a (x n) : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, 1 ≤ n →
        1 - δ n < sampledCondSeqSetProb W (x n) a (sampledCondTypicalSet W ε (x n) a) := by
  obtain ⟨δ, hlim, hbound⟩ := tendsto_sampledCondTypicalSet_prob W a x hsqrt hε
  exact ⟨δ, hlim, fun n hn ↦ (hbound n hn).trans_le
    (condSeqSetProb_le_sampledCondSeqSetProb W (x n) a (sampledCondTypicalSet W ε (x n) a))⟩

/-- Uniform finite-sample Chebyshev bound for `condTypicalSet`: for any codeword `x : Fin n → X`
with `1 / ε^2 < n`, `1 - condSeqSetProb W x (condTypicalSet W ε x) ≤
|X| * |Y| / (4 * Real.sqrt n * ε^2)`. -/
theorem one_sub_condTypicalSet_prob_le [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε) (hn_eps : 1 / ε ^ 2 < (n : ℝ)) (x : Fin n → X) :
    1 - condSeqSetProb W x (condTypicalSet W ε x) ≤
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (4 * Real.sqrt n * ε ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hinv_sqrt : 1 / Real.sqrt n < ε := by
    rw [div_lt_iff₀ hsqrt_pos, ← sq_lt_sq₀ (by positivity) (mul_nonneg hε.le hsqrt_pos.le),
      one_pow, mul_pow, Real.sq_sqrt hn_pos.le]
    have hmul := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hn_eps
    linarith
  let A : X → Finset (Fin n → Y) := fun a ↦ Finset.univ \ sampledCondTypicalSet W ε x a
  have hcompl_sub : Finset.univ \ condTypicalSet W ε x ⊆ Finset.univ.biUnion A := by
    intro y hy
    rw [Finset.mem_sdiff, mem_condTypicalSet_iff_forall_sampled] at hy
    push Not at hy
    obtain ⟨a, ha⟩ := hy.2
    exact Finset.mem_biUnion.mpr
      ⟨a, Finset.mem_univ a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, ha⟩⟩
  have ha_bound : ∀ a : X,
      condSeqSetProb W x (A a) ≤ (Fintype.card Y : ℝ) / (4 * Real.sqrt n * ε ^ 2) := fun a ↦ by
    by_cases hcase : Real.sqrt n ≤ (symbolCount a x : ℝ)
    · have h1 : condSeqSetProb W x (A a) =
          1 - condSeqSetProb W x (sampledCondTypicalSet W ε x a) := by
        linarith [condSeqSetProb_add_compl W x (sampledCondTypicalSet W ε x a)]
      rw [h1]
      exact one_sub_sampledCondTypicalSet_prob_le W hn hε x a hcase
    · push Not at hcase
      have hA_empty : A a = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [Finset.mem_sdiff, mem_sampledCondTypicalSet_iff] at hy
        apply hy.2
        intro b
        by_cases ha0 : symbolCount a x = 0
        · have hj0 : jointSymbolCount a b x y = 0 :=
            Nat.eq_zero_of_le_zero ((jointSymbolCount_le_symbolCount a b x y).trans_eq ha0)
          simp [ha0, hj0, hε]
        · have ha_pos : (0 : ℝ) < symbolCount a x := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha0)
          have hrel_le : |(jointSymbolCount a b x y : ℝ) / (symbolCount a x : ℝ) - (W a b).toReal| ≤
              1 := by
            have h1 : 0 ≤ (jointSymbolCount a b x y : ℝ) / (symbolCount a x : ℝ) := by positivity
            have h2 : (jointSymbolCount a b x y : ℝ) / (symbolCount a x : ℝ) ≤ 1 :=
              (div_le_one ha_pos).mpr (Nat.cast_le.mpr (jointSymbolCount_le_symbolCount a b x y))
            have h3 : 0 ≤ (W a b).toReal := ENNReal.toReal_nonneg
            have h4 : (W a b).toReal ≤ 1 := toReal_channel_le_one W a b
            rw [abs_le]
            constructor <;> linarith
          have hid : (jointSymbolCount a b x y : ℝ) / (n : ℝ) -
              (W a b).toReal * ((symbolCount a x : ℝ) / (n : ℝ)) =
              ((symbolCount a x : ℝ) / (n : ℝ)) *
                ((jointSymbolCount a b x y : ℝ) / (symbolCount a x : ℝ) - (W a b).toReal) := by
            field_simp
          rw [hid, abs_mul, abs_of_pos (div_pos ha_pos hn_pos)]
          calc ((symbolCount a x : ℝ) / (n : ℝ)) *
                |(jointSymbolCount a b x y : ℝ) / (symbolCount a x : ℝ) - (W a b).toReal|
              ≤ (symbolCount a x : ℝ) / (n : ℝ) := mul_le_of_le_one_right (by positivity) hrel_le
            _ < Real.sqrt n / (n : ℝ) := div_lt_div_of_pos_right hcase hn_pos
            _ = 1 / Real.sqrt n := by
                rw [div_eq_div_iff hn_pos.ne' hsqrt_pos.ne', one_mul, Real.mul_self_sqrt hn_pos.le]
            _ < ε := hinv_sqrt
      rw [hA_empty, condSeqSetProb_def, Finset.sum_empty]
      positivity
  have h1 : 1 - condSeqSetProb W x (condTypicalSet W ε x) =
      condSeqSetProb W x (Finset.univ \ condTypicalSet W ε x) := by
    linarith [condSeqSetProb_add_compl W x (condTypicalSet W ε x)]
  rw [h1]
  refine (condSeqSetProb_mono W x hcompl_sub).trans ?_
  rw [condSeqSetProb_def]
  refine (sum_biUnion_le_sum Finset.univ A _ fun y ↦ condSeqProb_nonneg W x y).trans ?_
  calc ∑ a : X, condSeqSetProb W x (A a)
      ≤ ∑ _a : X, (Fintype.card Y : ℝ) / (4 * Real.sqrt n * ε ^ 2) :=
        Finset.sum_le_sum fun a _ ↦ ha_bound a
    _ = ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (4 * Real.sqrt n * ε ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc']

/-- Uniform convergence of `condSeqSetProb W (x n) (condTypicalSet W ε (x n))` to `1` across
arbitrary codeword sequences `x`. Note that
`typicalsequences.tex:165` states `0 < ε_X < 1`, whereas this formalization proves the strictly
stronger `0 < ε` (which specializes directly to `0 < ε < 1`). -/
theorem tendsto_condTypicalSet_prob [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) (x : ∀ n : ℕ, Fin n → X) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ (N₀ : ℕ) (δ : ℕ → ℝ), Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, N₀ ≤ n → 1 - δ n < condSeqSetProb W (x n) (condTypicalSet W ε (x n)) := by
  let N₀ : ℕ := Nat.floor (1 / ε ^ 2) + 1
  let δ : ℕ → ℝ := fun n ↦
    if n = 0 then 1 else
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) + 1) / (4 * Real.sqrt n * ε ^ 2)
  refine ⟨N₀, δ, ?_, fun n hn ↦ ?_⟩
  · have hlim : Filter.Tendsto
        (fun n : ℕ ↦ ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) + 1) / (4 * Real.sqrt n * ε ^ 2))
        Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt n) Filter.atTop Filter.atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have hden : Filter.Tendsto (fun n : ℕ ↦ 4 * Real.sqrt n * ε ^ 2)
          Filter.atTop Filter.atTop :=
        (hsq.const_mul_atTop (by norm_num)).atTop_mul_const (sq_pos_of_pos hε0)
      exact tendsto_const_nhds.div_atTop hden
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    simp [δ, Nat.ne_of_gt hn1]
  · have hn_pos : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) hn
    have hn_eps : 1 / ε ^ 2 < (n : ℝ) :=
      (Nat.lt_floor_add_one (1 / ε ^ 2)).trans_le (by exact_mod_cast hn)
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
    have hstrict : ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (4 * Real.sqrt n * ε ^ 2) <
        δ n := by
      simp only [δ, Nat.ne_of_gt hn_pos, ite_false]
      exact div_lt_div_of_pos_right (lt_add_one _) (by positivity)
    have hcheb := one_sub_condTypicalSet_prob_le W hn_pos hε0 hn_eps (x n)
    linarith

end ConditionalTypicality

/-! ### Sharp conditional typicality -/

section SharpTypicality

variable {X Y : Type*}

/-- Standard sharp-typicality tolerance sequence `\varepsilon_n = (n + 1)^{-1/8}` satisfying
`\varepsilon_n → 0` while `\sqrt{n}\,\varepsilon_n^2 \ge \frac{1}{2} n^{1/4} \to \infty`. -/
def sharpEps (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))

/-- Definitional unfolding of `sharpEps`. -/
lemma sharpEps_def (n : ℕ) : sharpEps n = ((n + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) := rfl

/-- Positivity of `sharpEps n`. -/
theorem sharpEps_pos (n : ℕ) : 0 < sharpEps n :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) _

/-- `sharpEps n ≤ 1` for all `n`. -/
theorem sharpEps_le_one (n : ℕ) : sharpEps n ≤ 1 := by
  rw [sharpEps_def]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.succ_pos n) (by norm_num)

/-- `sharpEps n → 0` as `n → ∞`. -/
theorem tendsto_sharpEps_zero : Filter.Tendsto sharpEps Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp h1
  exact h2.congr fun n ↦ (sharpEps_def n).symm

private lemma tendsto_sqrt_mul_sharpEps_sq_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.sqrt n * (sharpEps n) ^ 2) Filter.atTop Filter.atTop := by
  have hge : ∀ n : ℕ, 1 ≤ n → (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤
      Real.sqrt n * (sharpEps n) ^ 2 := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      push_cast
      linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
    have hpow_le : ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≥ (2 * (n : ℝ)) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hn1_pos hn1_le (by norm_num)
    have hsharp_sq : (sharpEps n) ^ 2 = ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [sharpEps_def, ← Real.rpow_natCast, ← Real.rpow_mul hn1_pos.le]
      norm_num
    have hsqrt_rpow : Real.sqrt n = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow n
    have h2pow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    calc (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
        ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hn_pos.le _)
      _ = (2 * (n : ℝ)) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hn_pos.le, mul_assoc,
            ← Real.rpow_add hn_pos]
          norm_num
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hn_pos.le _)
      _ = Real.sqrt n * (sharpEps n) ^ 2 := by
          rw [hsharp_sq, hsqrt_rpow, mul_comm]
  have hpow_top : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ))
      Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  exact Filter.tendsto_atTop_mono' Filter.atTop
    ((eventually_ge_atTop 1).mono hge) hpow_top

private lemma eventually_inv_sharpEps_sq_lt :
    ∀ᶠ n : ℕ in Filter.atTop, 1 / (sharpEps n) ^ 2 < (n : ℝ) := by
  have hev := (tendsto_sqrt_mul_sharpEps_sq_atTop.eventually_gt_atTop 1)
  filter_upwards [hev, eventually_ge_atTop 1] with n hn_gt hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have h1 : 1 < (Real.sqrt n * (sharpEps n) ^ 2) ^ 2 := by nlinarith
  have h2 : (Real.sqrt n * (sharpEps n) ^ 2) ^ 2 = (n : ℝ) * ((sharpEps n) ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hn_pos.le]
  have hlt : 1 < (n : ℝ) * (sharpEps n) ^ 2 := by
    by_contra hle
    push Not at hle
    have hsq_le : ((sharpEps n) ^ 2) ^ 2 ≤ (sharpEps n) ^ 2 := by
      have hle1 : (sharpEps n) ^ 2 ≤ 1 := by
        nlinarith [sharpEps_pos n, sharpEps_le_one n]
      nlinarith [sq_nonneg (sharpEps n)]
    nlinarith
  exact (div_lt_iff₀ (sq_pos_of_pos (sharpEps_pos n))).mpr hlt

/-- Sharply strong-conditionally typical set `T^{(n)}_*(Y | x)`. -/
def sharpCondTypicalSet [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (x : Fin n → X) : Finset (Fin n → Y) :=
  condTypicalSet W (sharpEps n) x

/-- Definitional unfolding of `sharpCondTypicalSet`. -/
lemma sharpCondTypicalSet_def [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (x : Fin n → X) :
    sharpCondTypicalSet W x = condTypicalSet W (sharpEps n) x := rfl

/-- Membership characterization for `sharpCondTypicalSet`. -/
@[simp, grind =]
theorem mem_sharpCondTypicalSet_iff [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {W : DiscreteChannel X Y} {n : ℕ} {x : Fin n → X} {y : Fin n → Y} :
    y ∈ sharpCondTypicalSet W x ↔ y ∈ condTypicalSet W (sharpEps n) x := Iff.rfl

/-- Measure concentration of `sharpCondTypicalSet`:
for any codeword sequence `x`, there exist `N₀` and a vanishing sequence `δ_n → 0` such that
`1 - δ_n < condSeqSetProb W (x n) (sharpCondTypicalSet W (x n))` for all `n ≥ N₀`. -/
theorem exists_vanishing_sharpCondTypicalSet_prob [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (W : DiscreteChannel X Y) (x : ∀ n : ℕ, Fin n → X) :
    ∃ (N₀ : ℕ) (δ : ℕ → ℝ), Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, N₀ ≤ n → 1 - δ n < condSeqSetProb W (x n) (sharpCondTypicalSet W (x n)) := by
  have hev := eventually_inv_sharpEps_sq_lt.and (eventually_ge_atTop 1)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let δ : ℕ → ℝ := fun n ↦
    if n = 0 then 1 else
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) + 1) / (4 * Real.sqrt n * (sharpEps n) ^ 2)
  refine ⟨N₀, δ, ?_, fun n hn ↦ ?_⟩
  · have hlim : Filter.Tendsto
        (fun n : ℕ ↦ ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) + 1) /
          (4 * (Real.sqrt n * (sharpEps n) ^ 2)))
        Filter.atTop (nhds 0) := by
      have hden : Filter.Tendsto (fun n : ℕ ↦ 4 * (Real.sqrt n * (sharpEps n) ^ 2))
          Filter.atTop Filter.atTop :=
        tendsto_sqrt_mul_sharpEps_sq_atTop.const_mul_atTop (by norm_num)
      exact tendsto_const_nhds.div_atTop hden
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    simp only [δ, Nat.ne_of_gt hn1, ite_false]
    ring
  · obtain ⟨hn_eps, hn1⟩ := hN₀ n hn
    have hstrict : ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) /
        (4 * Real.sqrt n * (sharpEps n) ^ 2) < δ n := by
      simp only [δ, Nat.ne_of_gt hn1, ite_false]
      exact div_lt_div_of_pos_right (lt_add_one _)
        (by positivity [sharpEps_pos n, Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)])
    have hcheb := one_sub_condTypicalSet_prob_le W hn1 (sharpEps_pos n) hn_eps (x n)
    rw [sharpCondTypicalSet_def]
    linarith

end SharpTypicality

end Papers.arxiv_2609_15709

end
