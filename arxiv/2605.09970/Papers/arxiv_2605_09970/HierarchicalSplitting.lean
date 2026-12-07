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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2605_09970.LevelHypergraph

/-!
# Hierarchical Splitting Testing and Decoding Procedures

This module formalizes Section 3 (`\label{sec:binary_spliting}`) of Pham and Ta
(arXiv:2605.09970v2), covering the hyperedge-detecting query model, the randomized hierarchical
splitting test design (`Algorithm 1`), the deterministic coarse-to-fine decoder (`Algorithm 2`),
and Lemma 2 (`\label{lem:false_negative}`, deterministic absence of false negatives):

1. **Hyperedge-detecting queries (`Section 2`)**:
   `queryOutcome H Q : Bool` returning `true` iff `∃ e ∈ H.edges, e ⊆ Q`.
2. **Test parameters, randomized block-bucket designs & fiber counting (`Algorithm 1`)**:
   `numBuckets C₁ mBar`, `numRounds C₂ mBar`, `finalMacroRounds C' N`, `RoundDesign ℓ B`,
   `LevelDesign ℓ R B`, `FullDesign L R B M_fin`, `roundTestSet`, `totalTestCount`,
   `algorithm1Tests`, and the exact finite-fiber counting identity `card_fiber_eq_on_finset`.
3. **Deterministic coarse-to-fine decoding (`Algorithm 2`)**:
   `refineTriple` (producing `Nat.choose 9 3 = 84` child block triples), `pdSetAtStep`, `pdSet`,
   `finalSurvivingPD`, `decodeHypergraph`, and exact word-RAM operation count `decodingOps`.
4. **Lemma 2 (`lem:false_negative`, No False Negatives)**:
   `lemma_no_false_negatives_level` and `lemma_no_false_negatives` proving that every true
   hyperedge `e ∈ H.edges` is covered by a candidate block triple in `pdSet ... ℓ` at every level
   `ℓ ∈ [ℓ_min, L]` and returned in `(decodeHypergraph ... H D).edges` for every test design `D`.

## Main declarations

- `Papers.«arxiv-2605.09970».queryOutcome`: hyperedge-detecting group query outcome.
- `Papers.«arxiv-2605.09970».numBuckets`, `Papers.«arxiv-2605.09970».numRounds`,
  `Papers.«arxiv-2605.09970».finalMacroRounds`, `Papers.«arxiv-2605.09970».RoundDesign`,
  `Papers.«arxiv-2605.09970».LevelDesign`, `Papers.«arxiv-2605.09970».FullDesign`,
  `Papers.«arxiv-2605.09970».roundTestSet`, `Papers.«arxiv-2605.09970».totalTestCount`,
  `Papers.«arxiv-2605.09970».algorithm1Tests`, `Papers.«arxiv-2605.09970».card_fiber_eq_on_finset`:
  Algorithm 1 test design and exact fiber counting.
- `Papers.«arxiv-2605.09970».refineTriple`, `Papers.«arxiv-2605.09970».card_refineTriple`,
  `Papers.«arxiv-2605.09970».pdSetAtStep`, `Papers.«arxiv-2605.09970».pdSet`,
  `Papers.«arxiv-2605.09970».decodeHypergraph`, `Papers.«arxiv-2605.09970».decodingOps`:
  Algorithm 2 coarse-to-fine decoder and operation count.
- `Papers.«arxiv-2605.09970».lemma_no_false_negatives_level`,
  `Papers.«arxiv-2605.09970».lemma_no_false_negatives`: Lemma 2 (`\label{lem:false_negative}`).

## Source correspondence

- `main_v1.tex`:
  - Section 2 (`\label{sec:setup}`): `queryOutcome`.
  - Section 3.1 (`\label{sec:testing}`, Algorithm 1 `\label{alg:testing}`): `numBuckets`,
    `numRounds`, `finalMacroRounds`, `RoundDesign`, `LevelDesign`, `FullDesign`, `roundTestSet`,
    `totalTestCount`, `algorithm1Tests`.
  - Section 3.2 (`\label{sec:decoding}`, Algorithm 2 `\label{alg:decoding}`): `refineTriple`,
    `pdSetAtStep`, `pdSet`, `decodeHypergraph`.
  - Section 3.3, Lemma 2 (`\label{lem:false_negative}`): `lemma_no_false_negatives_level`,
    `lemma_no_false_negatives`.
-/

@[expose] public section

open Finset TauCeti

namespace Papers.arxiv_2605_09970

/-! ### 1. Hyperedge-detecting queries -/

section Queries

variable {L : ℕ}

/-- Outcome `Y = ⋁_{e ∈ E} (⋀_{v ∈ e} X_v)` of a hyperedge-detecting query `Q ⊆ Fin (3 ^ L)` on
a `3`-uniform hypergraph `H`. -/
def queryOutcome (H : UniformHypergraph 3 (Fin (3 ^ L))) (Q : Finset (Fin (3 ^ L))) : Bool := by
  classical
  exact decide (∃ e ∈ H.edges, e ⊆ Q)

lemma queryOutcome_eq_true_iff (H : UniformHypergraph 3 (Fin (3 ^ L)))
    (Q : Finset (Fin (3 ^ L))) :
    queryOutcome H Q = true ↔ ∃ e ∈ H.edges, e ⊆ Q := by
  classical
  simp [queryOutcome]

lemma queryOutcome_eq_false_iff (H : UniformHypergraph 3 (Fin (3 ^ L)))
    (Q : Finset (Fin (3 ^ L))) :
    queryOutcome H Q = false ↔ ∀ e ∈ H.edges, ¬ e ⊆ Q := by
  classical
  simp [queryOutcome]

lemma queryOutcome_mono {H : UniformHypergraph 3 (Fin (3 ^ L))}
    {Q₁ Q₂ : Finset (Fin (3 ^ L))} (hsub : Q₁ ⊆ Q₂) (h1 : queryOutcome H Q₁ = true) :
    queryOutcome H Q₂ = true := by
  rw [queryOutcome_eq_true_iff] at h1 ⊢
  obtain ⟨e, heH, heQ⟩ := h1
  exact ⟨e, heH, heQ.trans hsub⟩

end Queries

/-! ### 2. Algorithm 1 test parameters, randomized designs, and fiber counting -/

section TestDesign

/-- Number of tests (buckets) `⌈C₁ * mBar^(1/3)⌉₊` per iteration in Algorithm 1 (clamped below
at `1` so the bucket index type `Fin B` is always inhabited). -/
noncomputable def numBuckets (C₁ : ℕ) (mBar : ℝ) : ℕ :=
  max 1 (Nat.ceil ((C₁ : ℝ) * mBar ^ ((1 : ℝ) / 3)))

lemma numBuckets_pos (C₁ : ℕ) (mBar : ℝ) : 0 < numBuckets C₁ mBar :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)

lemma numBuckets_eq_ceil {C₁ : ℕ} (hC₁ : 1 ≤ C₁) {mBar : ℝ} (hm : 0 < mBar) :
    numBuckets C₁ mBar = Nat.ceil ((C₁ : ℝ) * mBar ^ ((1 : ℝ) / 3)) := by
  have hpos : 0 < (C₁ : ℝ) * mBar ^ ((1 : ℝ) / 3) :=
    mul_pos (by exact_mod_cast hC₁) (Real.rpow_pos_of_pos hm _)
  exact max_eq_right (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne')

lemma le_numBuckets {C₁ : ℕ} (hC₁ : 1 ≤ C₁) {mBar : ℝ} (hm : 0 < mBar) :
    (C₁ : ℝ) * mBar ^ ((1 : ℝ) / 3) ≤ (numBuckets C₁ mBar : ℝ) := by
  rw [numBuckets_eq_ceil hC₁ hm]
  exact Nat.le_ceil _

lemma numBuckets_lt_add_one {C₁ : ℕ} (hC₁ : 1 ≤ C₁) {mBar : ℝ} (hm : 0 < mBar) :
    (numBuckets C₁ mBar : ℝ) < (C₁ : ℝ) * mBar ^ ((1 : ℝ) / 3) + 1 := by
  rw [numBuckets_eq_ceil hC₁ hm]
  exact Nat.ceil_lt_add_one (by positivity)

/-- Number of iterations `⌈C₂ * mBar^(2/3)⌉₊` per level in Algorithm 1 (clamped below at `1`). -/
noncomputable def numRounds (C₂ : ℕ) (mBar : ℝ) : ℕ :=
  max 1 (Nat.ceil ((C₂ : ℝ) * mBar ^ ((2 : ℝ) / 3)))

lemma numRounds_pos (C₂ : ℕ) (mBar : ℝ) : 0 < numRounds C₂ mBar :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)

lemma numRounds_eq_ceil {C₂ : ℕ} (hC₂ : 1 ≤ C₂) {mBar : ℝ} (hm : 0 < mBar) :
    numRounds C₂ mBar = Nat.ceil ((C₂ : ℝ) * mBar ^ ((2 : ℝ) / 3)) := by
  have hpos : 0 < (C₂ : ℝ) * mBar ^ ((2 : ℝ) / 3) :=
    mul_pos (by exact_mod_cast hC₂) (Real.rpow_pos_of_pos hm _)
  exact max_eq_right (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne')

lemma le_numRounds {C₂ : ℕ} (hC₂ : 1 ≤ C₂) {mBar : ℝ} (hm : 0 < mBar) :
    (C₂ : ℝ) * mBar ^ ((2 : ℝ) / 3) ≤ (numRounds C₂ mBar : ℝ) := by
  rw [numRounds_eq_ceil hC₂ hm]
  exact Nat.le_ceil _

lemma numRounds_lt_add_one {C₂ : ℕ} (hC₂ : 1 ≤ C₂) {mBar : ℝ} (hm : 0 < mBar) :
    (numRounds C₂ mBar : ℝ) < (C₂ : ℝ) * mBar ^ ((2 : ℝ) / 3) + 1 := by
  rw [numRounds_eq_ceil hC₂ hm]
  exact Nat.ceil_lt_add_one (by positivity)

/-- Number of macro-rounds `⌈C' * log N⌉₊` at the final singleton level (clamped below at `1`). -/
noncomputable def finalMacroRounds (C' : ℝ) (N : ℕ) : ℕ :=
  max 1 (Nat.ceil (C' * Real.log (N : ℝ)))

lemma finalMacroRounds_pos (C' : ℝ) (N : ℕ) : 0 < finalMacroRounds C' N :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)

lemma le_finalMacroRounds (C' : ℝ) (N : ℕ) :
    C' * Real.log (N : ℝ) ≤ (finalMacroRounds C' N : ℝ) := by
  refine (Nat.le_ceil _).trans ?_
  exact_mod_cast le_max_right 1 (Nat.ceil (C' * Real.log (N : ℝ)))

lemma finalMacroRounds_le_add_one {C' : ℝ} (hC' : 0 ≤ C') {N : ℕ} (hN : 1 ≤ N) :
    (finalMacroRounds C' N : ℝ) ≤ C' * Real.log (N : ℝ) + 1 := by
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hprod : 0 ≤ C' * Real.log (N : ℝ) := mul_nonneg hC' hlog
  dsimp only [finalMacroRounds]
  by_cases h1 : 1 ≤ Nat.ceil (C' * Real.log (N : ℝ))
  · rw [max_eq_right h1]
    exact (Nat.ceil_lt_add_one hprod).le
  · have h0 : Nat.ceil (C' * Real.log (N : ℝ)) = 0 := by omega
    rw [h0, max_eq_left (by decide : 0 ≤ 1)]
    push_cast
    linarith

/-- A single-round random block-to-test assignment `h : Fin (3 ^ ℓ) → Fin B` at level `ℓ`. -/
abbrev RoundDesign (ℓ B : ℕ) := Fin (3 ^ ℓ) → Fin B

/-- A level-`ℓ` test design consisting of `R` independent single-round assignments. -/
abbrev LevelDesign (ℓ R B : ℕ) := Fin R → RoundDesign ℓ B

/-- Full hierarchical test design across intermediate levels `ℓ < L` and `M_fin` final-level
macro-rounds at level `L`. -/
abbrev FullDesign (L R B M_fin : ℕ) :=
  ((ℓ : Fin L) → LevelDesign ℓ.1 R B) × (Fin M_fin → LevelDesign L R B)

lemma nonemptyRoundDesign (ℓ : ℕ) {B : ℕ} (hB : 0 < B) : Nonempty (RoundDesign ℓ B) :=
  ⟨fun _ ↦ ⟨0, hB⟩⟩

lemma nonemptyLevelDesign (ℓ R : ℕ) {B : ℕ} (hB : 0 < B) : Nonempty (LevelDesign ℓ R B) :=
  ⟨fun _ _ ↦ ⟨0, hB⟩⟩

lemma nonemptyFullDesign (L R : ℕ) {B : ℕ} (hB : 0 < B) (M_fin : ℕ) :
    Nonempty (FullDesign L R B M_fin) :=
  ⟨⟨fun _ _ _ ↦ ⟨0, hB⟩, fun _ _ _ ↦ ⟨0, hB⟩⟩⟩

/-- Exact fiber cardinality for functions `g : Fin N → Fin B` matching a prescribed pattern `f` on
a subset `S ⊆ Fin N`: `#{g | ∀ x ∈ S, g x = f x} = B ^ (N - #S)`. -/
theorem card_fiber_eq_on_finset (N B : ℕ) (S : Finset (Fin N)) (f : Fin N → Fin B) :
    #(Finset.univ.filter (fun g : Fin N → Fin B ↦ ∀ x ∈ S, g x = f x)) = B ^ (N - #S) := by
  have hcard_sub : Fintype.card {x : Fin N // x ∉ S} = N - #S := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hcard_fun : Fintype.card ({x : Fin N // x ∉ S} → Fin B) = B ^ (N - #S) := by
    rw [Fintype.card_fun, Fintype.card_fin, hcard_sub]
  rw [← hcard_fun]
  refine Finset.card_bij (fun g _ y ↦ g y.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro g₁ hg₁ g₂ hg₂ h_eq
    have h1 := (Finset.mem_filter.mp hg₁).2
    have h2 := (Finset.mem_filter.mp hg₂).2
    funext x
    by_cases hx : x ∈ S
    · exact (h1 x hx).trans (h2 x hx).symm
    · exact congrFun h_eq ⟨x, hx⟩
  · intro r _
    refine ⟨fun x ↦ if hx : x ∈ S then f x else r ⟨x, hx⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩
      simp [hx]
    · funext y
      simp [y.2]

/-- The vertex query subset `⋃_{j : h j = t} ℋ_j^(ℓ)` formed by all level-`ℓ` blocks assigned to
test `t : Fin B` under `h : RoundDesign ℓ B`. -/
def roundTestSet (L ℓ B : ℕ) (h : RoundDesign ℓ B) (t : Fin B) : Finset (Fin (3 ^ L)) :=
  (Finset.univ.filter (fun j : Fin (3 ^ ℓ) ↦ h j = t)).biUnion (blockSet L ℓ)

@[simp, grind =]
lemma mem_roundTestSet_iff {L ℓ B : ℕ} {h : RoundDesign ℓ B} {t : Fin B} {v : Fin (3 ^ L)} :
    v ∈ roundTestSet L ℓ B h t ↔ h (blockOf L ℓ v) = t := by
  simp only [roundTestSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_blockSet_iff]
  exact ⟨fun ⟨j, hjt, hvj⟩ ↦ hvj ▸ hjt, fun ht ↦ ⟨blockOf L ℓ v, ht, rfl⟩⟩

/-- Total number of tests `(L - ℓ_min) * (R * B) + M_fin * (R * B)` conducted by Algorithm 1
from `ℓ_min` to `L`. -/
def totalTestCount (L ℓ_min R B M_fin : ℕ) : ℕ :=
  (L - ℓ_min) * (R * B) + M_fin * (R * B)

lemma totalTestCount_def (L ℓ_min R B M_fin : ℕ) :
    totalTestCount L ℓ_min R B M_fin = (L - ℓ_min) * (R * B) + M_fin * (R * B) := rfl

/-- Explicit indexed family of all tests conducted by Algorithm 1 across levels `ℓ ∈ [ℓ_min, L)`
and `M_fin` macro-rounds at level `L`. -/
def algorithm1Tests (L ℓ_min R B M_fin : ℕ) (D : FullDesign L R B M_fin) :
    (Fin (L - ℓ_min) × (Fin R × Fin B)) ⊕ (Fin M_fin × (Fin R × Fin B)) →
      Finset (Fin (3 ^ L))
  | Sum.inl ⟨k, r, t⟩ =>
      roundTestSet L (ℓ_min + k.1) B (D.1 ⟨ℓ_min + k.1, by omega⟩ r) t
  | Sum.inr ⟨m, r, t⟩ =>
      roundTestSet L L B (D.2 m r) t

lemma card_algorithm1Tests_index (L ℓ_min R B M_fin : ℕ) :
    Fintype.card ((Fin (L - ℓ_min) × (Fin R × Fin B)) ⊕ (Fin M_fin × (Fin R × Fin B))) =
      totalTestCount L ℓ_min R B M_fin := by
  simp [totalTestCount]

end TestDesign

/-! ### 3. Algorithm 2 deterministic coarse-to-fine decoder -/

section Decoder

/-- The vertex union `ℋ_i^(ℓ) ∪ ℋ_j^(ℓ) ∪ ℋ_k^(ℓ)` of a level-`ℓ` block triple `T`. -/
def tripleBlocks (L ℓ : ℕ) (T : Finset (Fin (3 ^ ℓ))) : Finset (Fin (3 ^ L)) :=
  T.biUnion (blockSet L ℓ)

@[simp]
lemma tripleBlocks_self (L : ℕ) (T : Finset (Fin (3 ^ L))) :
    tripleBlocks L L T = T := by
  ext v
  simp [tripleBlocks]

lemma tripleBlocks_subset_roundTestSet_iff {L ℓ B : ℕ} (hℓL : ℓ ≤ L)
    {T : Finset (Fin (3 ^ ℓ))} {h : RoundDesign ℓ B} {t : Fin B} :
    tripleBlocks L ℓ T ⊆ roundTestSet L ℓ B h t ↔ ∀ i ∈ T, h i = t := by
  refine ⟨fun hsub i hiT ↦ ?_, fun hall v hv ↦ ?_⟩
  · have hpos : 0 < #(blockSet L ℓ i) := by
      rw [card_blockSet hℓL i]
      exact pow_pos (by decide) _
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    have hvt : v ∈ roundTestSet L ℓ B h t :=
      hsub (Finset.mem_biUnion.mpr ⟨i, hiT, hv⟩)
    rw [mem_roundTestSet_iff, mem_blockSet_iff.mp hv] at hvt
    exact hvt
  · obtain ⟨i, hiT, hvi⟩ := Finset.mem_biUnion.mp hv
    rw [mem_roundTestSet_iff, mem_blockSet_iff.mp hvi]
    exact hall i hiT

/-- A level-`ℓ` block triple `T` is eliminated in single-round assignment `h` on hypergraph `H`
if some test `t : Fin B` contains `tripleBlocks L ℓ T` and returns a negative outcome (`false`). -/
def isEliminatedInRound (L ℓ B : ℕ) (H : UniformHypergraph 3 (Fin (3 ^ L)))
    (h : RoundDesign ℓ B) (T : Finset (Fin (3 ^ ℓ))) : Prop :=
  ∃ t : Fin B, tripleBlocks L ℓ T ⊆ roundTestSet L ℓ B h t ∧
    queryOutcome H (roundTestSet L ℓ B h t) = false

/-- A level-`ℓ` block triple `T` is eliminated at level `ℓ` under `D : LevelDesign ℓ R B` if it is
eliminated in at least one of the `R` rounds. -/
def isEliminatedAtLevel (L ℓ R B : ℕ) (H : UniformHypergraph 3 (Fin (3 ^ L)))
    (D : LevelDesign ℓ R B) (T : Finset (Fin (3 ^ ℓ))) : Prop :=
  ∃ r : Fin R, isEliminatedInRound L ℓ B H (D r) T

lemma isEliminatedAtLevel_def (L ℓ R B : ℕ) (H : UniformHypergraph 3 (Fin (3 ^ L)))
    (D : LevelDesign ℓ R B) (T : Finset (Fin (3 ^ ℓ))) :
    isEliminatedAtLevel L ℓ R B H D T ↔ ∃ r : Fin R, isEliminatedInRound L ℓ B H (D r) T :=
  Iff.rfl

/-- Initial candidate set `𝒫𝒟^{(ℓ_min)}` consisting of all `3`-element subsets of
`Fin (3 ^ ℓ_min)`. -/
def initPD (ℓ_min : ℕ) : Finset (Finset (Fin (3 ^ ℓ_min))) :=
  Finset.univ.powersetCard 3

lemma mem_initPD_card_three {ℓ_min : ℕ} {T : Finset (Fin (3 ^ ℓ_min))} (hT : T ∈ initPD ℓ_min) :
    #T = 3 :=
  (Finset.mem_powersetCard.mp hT).2

lemma card_initPD (ℓ_min : ℕ) : #(initPD ℓ_min) = (3 ^ ℓ_min).choose 3 := by
  simp [initPD]

/-- Child refinement `binom(𝒞_{ijk}, 3)` of a level-`ℓ` block triple `T` into `3`-element sets
of level-`(ℓ + 1)` child blocks (`Section 3.2`, `main_v1.tex:448-456`). -/
def refineTriple (ℓ : ℕ) (T : Finset (Fin (3 ^ ℓ))) : Finset (Finset (Fin (3 ^ (ℓ + 1)))) :=
  (T.biUnion (childBlocks ℓ)).powersetCard 3

lemma mem_refineTriple_card_three {ℓ : ℕ} {T : Finset (Fin (3 ^ ℓ))}
    {T' : Finset (Fin (3 ^ (ℓ + 1)))} (hT' : T' ∈ refineTriple ℓ T) :
    #T' = 3 :=
  (Finset.mem_powersetCard.mp hT').2

/-- Each `3`-element block triple at level `ℓ` refines into `Nat.choose 9 3 = 84` child triples
at level `ℓ + 1` (`main_v1.tex:455-456`). -/
theorem card_refineTriple (ℓ : ℕ) {T : Finset (Fin (3 ^ ℓ))} (hT : #T = 3) :
    #(refineTriple ℓ T) = 84 := by
  dsimp only [refineTriple]
  rw [Finset.card_powersetCard, Finset.card_biUnion]
  · simp only [Finset.sum_const, card_childBlocks, smul_eq_mul, hT]
    decide
  · intro i _ j _ hij
    exact disjoint_childBlocks ℓ hij

/-- Subset of candidate triples in `PD` that survive all `R` rounds at level `ℓ`. -/
noncomputable def survivingPD (L ℓ R B : ℕ) (H : UniformHypergraph 3 (Fin (3 ^ L)))
    (D : LevelDesign ℓ R B) (PD : Finset (Finset (Fin (3 ^ ℓ)))) :
    Finset (Finset (Fin (3 ^ ℓ))) := by
  classical
  exact PD.filter (fun T ↦ ¬ isEliminatedAtLevel L ℓ R B H D T)

@[simp]
lemma mem_survivingPD_iff {L ℓ R B : ℕ} {H : UniformHypergraph 3 (Fin (3 ^ L))}
    {D : LevelDesign ℓ R B} {PD : Finset (Finset (Fin (3 ^ ℓ)))}
    {T : Finset (Fin (3 ^ ℓ))} :
    T ∈ survivingPD L ℓ R B H D PD ↔ T ∈ PD ∧ ¬ isEliminatedAtLevel L ℓ R B H D T := by
  classical
  exact Finset.mem_filter

lemma survivingPD_subset (L ℓ R B : ℕ) (H : UniformHypergraph 3 (Fin (3 ^ L)))
    (D : LevelDesign ℓ R B) (PD : Finset (Finset (Fin (3 ^ ℓ)))) :
    survivingPD L ℓ R B H D PD ⊆ PD := by
  classical
  exact Finset.filter_subset _ _

lemma card_survivingPD_le (L ℓ R B : ℕ) (H : UniformHypergraph 3 (Fin (3 ^ L)))
    (D : LevelDesign ℓ R B) (PD : Finset (Finset (Fin (3 ^ ℓ)))) :
    #(survivingPD L ℓ R B H D PD) ≤ #PD :=
  Finset.card_le_card (survivingPD_subset L ℓ R B H D PD)

/-- Predicate stating that a level-`ℓ` block triple `T` contains at least one hyperedge of `H`. -/
def isDefectiveTripleSet (L ℓ : ℕ) (H : UniformHypergraph 3 (Fin (3 ^ L)))
    (T : Finset (Fin (3 ^ ℓ))) : Prop :=
  ∃ e ∈ H.edges, e ⊆ tripleBlocks L ℓ T

lemma isDefectiveTripleSet_iff_mem_levelHypergraph {L ℓ : ℕ}
    {H : UniformHypergraph 3 (Fin (3 ^ L))} {T : Finset (Fin (3 ^ ℓ))} (hT : #T = 3) :
    isDefectiveTripleSet L ℓ H T ↔ T ∈ (levelHypergraph H ℓ).edges := by
  rw [mem_levelHypergraph_edges_iff]
  exact (and_iff_right hT).symm

/-- Non-defective candidate triples in `PD` that survive all `R` rounds at level `ℓ`. -/
noncomputable def nonDefectiveSurvivingPD (L ℓ R B : ℕ)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) (D : LevelDesign ℓ R B)
    (PD : Finset (Finset (Fin (3 ^ ℓ)))) : Finset (Finset (Fin (3 ^ ℓ))) := by
  classical
  exact (survivingPD L ℓ R B H D PD).filter (fun T ↦ ¬ isDefectiveTripleSet L ℓ H T)

@[simp]
lemma mem_nonDefectiveSurvivingPD_iff {L ℓ R B : ℕ}
    {H : UniformHypergraph 3 (Fin (3 ^ L))} {D : LevelDesign ℓ R B}
    {PD : Finset (Finset (Fin (3 ^ ℓ)))} {T : Finset (Fin (3 ^ ℓ))} :
    T ∈ nonDefectiveSurvivingPD L ℓ R B H D PD ↔
      T ∈ PD ∧ ¬ isEliminatedAtLevel L ℓ R B H D T ∧ ¬ isDefectiveTripleSet L ℓ H T := by
  classical
  simp [nonDefectiveSurvivingPD, mem_survivingPD_iff, and_assoc]

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] [DecidablePred (fun x ↦ ¬ p x)] :
    #(s.filter p) + #(s.filter (fun x ↦ ¬ p x)) = #s := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have hsum : ∑ x ∈ s, ((if p x then 1 else 0) + (if ¬ p x then 1 else 0)) = ∑ _x ∈ s, 1 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : p x <;> simp [hx]
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_one]

/-- One-level refinement step from `𝒫𝒟^{(ℓ)}` to `𝒫𝒟^{(ℓ + 1)}` in Algorithm 2. -/
noncomputable def refineStep (L ℓ R B : ℕ) (H : UniformHypergraph 3 (Fin (3 ^ L)))
    (D : LevelDesign ℓ R B) (PD : Finset (Finset (Fin (3 ^ ℓ)))) :
    Finset (Finset (Fin (3 ^ (ℓ + 1)))) :=
  (survivingPD L ℓ R B H D PD).biUnion (refineTriple ℓ)

lemma mem_refineStep_card_three {L ℓ R B : ℕ} {H : UniformHypergraph 3 (Fin (3 ^ L))}
    {D : LevelDesign ℓ R B} {PD : Finset (Finset (Fin (3 ^ ℓ)))}
    {T' : Finset (Fin (3 ^ (ℓ + 1)))} (hT' : T' ∈ refineStep L ℓ R B H D PD) :
    #T' = 3 := by
  obtain ⟨T, _, hTT'⟩ := Finset.mem_biUnion.mp hT'
  exact mem_refineTriple_card_three hTT'

lemma card_refineStep_le (L ℓ R B : ℕ) (H : UniformHypergraph 3 (Fin (3 ^ L)))
    (D : LevelDesign ℓ R B) {PD : Finset (Finset (Fin (3 ^ ℓ)))}
    (hPD : ∀ T ∈ PD, #T = 3) :
    #(refineStep L ℓ R B H D PD) ≤ 84 * #(survivingPD L ℓ R B H D PD) := by
  dsimp only [refineStep]
  refine Finset.card_biUnion_le.trans_eq ?_
  calc ∑ T ∈ survivingPD L ℓ R B H D PD, #(refineTriple ℓ T)
      = ∑ _T ∈ survivingPD L ℓ R B H D PD, 84 := by
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        exact card_refineTriple ℓ (hPD T (survivingPD_subset L ℓ R B H D PD hT))
    _ = 84 * #(survivingPD L ℓ R B H D PD) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Decomposition of `#(refineStep L ℓ R B H D PD)` into at most `84 * |E_g|` children from
defective triples plus `84` children per surviving non-defective triple (`main_v1.tex:640-650`). -/
lemma card_refineStep_decomp_le (L ℓ R B : ℕ) (H : UniformHypergraph 3 (Fin (3 ^ L)))
    (D : LevelDesign ℓ R B) {PD : Finset (Finset (Fin (3 ^ ℓ)))}
    (hPD : ∀ T ∈ PD, #T = 3) :
    #(refineStep L ℓ R B H D PD) ≤
      84 * (#(levelHypergraph H ℓ).edges + #(nonDefectiveSurvivingPD L ℓ R B H D PD)) := by
  classical
  refine (card_refineStep_le L ℓ R B H D hPD).trans ?_
  refine Nat.mul_le_mul_left 84 ?_
  have hpart : #((survivingPD L ℓ R B H D PD).filter (fun T ↦ isDefectiveTripleSet L ℓ H T)) +
      #((survivingPD L ℓ R B H D PD).filter (fun T ↦ ¬ isDefectiveTripleSet L ℓ H T)) =
      #(survivingPD L ℓ R B H D PD) :=
    card_filter_add_card_filter_not (survivingPD L ℓ R B H D PD)
      (fun T ↦ isDefectiveTripleSet L ℓ H T)
  have hdef : #((survivingPD L ℓ R B H D PD).filter (fun T ↦ isDefectiveTripleSet L ℓ H T)) ≤
      #(levelHypergraph H ℓ).edges := by
    refine Finset.card_le_card fun T hT ↦ ?_
    obtain ⟨hTS, hTdef⟩ := Finset.mem_filter.mp hT
    exact (isDefectiveTripleSet_iff_mem_levelHypergraph
      (hPD T (survivingPD_subset L ℓ R B H D PD hTS))).mp hTdef
  have hnd : (survivingPD L ℓ R B H D PD).filter (fun T ↦ ¬ isDefectiveTripleSet L ℓ H T) =
      nonDefectiveSurvivingPD L ℓ R B H D PD := by
    ext T
    simp [nonDefectiveSurvivingPD]
  rw [hnd] at hpart
  omega

/-- Auxiliary index-cast embedding `Fin (3 ^ a) ↪ Fin (3 ^ b)` for `a = b`. -/
def finPowCastEmb {a b : ℕ} (h : a = b) : Fin (3 ^ a) ↪ Fin (3 ^ b) where
  toFun := Fin.cast (congrArg (3 ^ ·) h)
  inj' x y hxy := by
    ext
    simpa using congrArg Fin.val hxy

@[simp]
lemma finPowCastEmb_val {a b : ℕ} (h : a = b) (x : Fin (3 ^ a)) :
    (finPowCastEmb h x).1 = x.1 :=
  Fin.val_cast (congrArg (3 ^ ·) h) x

@[simp]
lemma finPowCastEmb_rfl (a : ℕ) : finPowCastEmb (rfl : a = a) = Function.Embedding.refl _ := by
  ext x
  rfl

/-- Auxiliary set-cast embedding `Finset (Fin (3 ^ a)) ↪ Finset (Fin (3 ^ b))` for `a = b`. -/
def finsetPowCastEmb {a b : ℕ} (h : a = b) :
    Finset (Fin (3 ^ a)) ↪ Finset (Fin (3 ^ b)) where
  toFun T := T.map (finPowCastEmb h)
  inj' _ _ hT := Finset.map_injective (finPowCastEmb h) hT

@[simp]
lemma finsetPowCastEmb_apply {a b : ℕ} (h : a = b) (T : Finset (Fin (3 ^ a))) :
    finsetPowCastEmb h T = T.map (finPowCastEmb h) := rfl

@[simp]
lemma finsetPowCastEmb_rfl (a : ℕ) :
    finsetPowCastEmb (rfl : a = a) = Function.Embedding.refl _ := by
  ext T x
  simp

/-- Candidate set `𝒫𝒟^{(ℓ_min + k)}` produced after `k` refinement steps of Algorithm 2. -/
noncomputable def pdSetAtStep (L ℓ_min R B M_fin : ℕ)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) (D : FullDesign L R B M_fin) :
    (k : ℕ) → Finset (Finset (Fin (3 ^ (ℓ_min + k))))
  | 0 => initPD ℓ_min
  | k + 1 =>
      if hk : ℓ_min + k < L then
        refineStep L (ℓ_min + k) R B H (D.1 ⟨ℓ_min + k, hk⟩)
          (pdSetAtStep L ℓ_min R B M_fin H D k)
      else ∅

lemma pdSetAtStep_zero (L ℓ_min R B M_fin : ℕ)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) (D : FullDesign L R B M_fin) :
    pdSetAtStep L ℓ_min R B M_fin H D 0 = initPD ℓ_min := rfl

lemma pdSetAtStep_succ (L ℓ_min R B M_fin : ℕ)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) (D : FullDesign L R B M_fin) (k : ℕ) :
    pdSetAtStep L ℓ_min R B M_fin H D (k + 1) =
      if hk : ℓ_min + k < L then
        refineStep L (ℓ_min + k) R B H (D.1 ⟨ℓ_min + k, hk⟩)
          (pdSetAtStep L ℓ_min R B M_fin H D k)
      else ∅ := rfl

lemma mem_pdSetAtStep_card_three (L ℓ_min R B M_fin : ℕ)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) (D : FullDesign L R B M_fin) :
    ∀ (k : ℕ) (T : Finset (Fin (3 ^ (ℓ_min + k)))),
      T ∈ pdSetAtStep L ℓ_min R B M_fin H D k → #T = 3
  | 0, T, hT => mem_initPD_card_three hT
  | k + 1, T, hT => by
      dsimp only [pdSetAtStep] at hT
      split_ifs at hT with hk
      · exact mem_refineStep_card_three hT
      · exact absurd hT (Finset.notMem_empty T)

/-- Candidate set `𝒫𝒟^{(ℓ)}` at level `ℓ` in Algorithm 2 (`∅` when `ℓ < ℓ_min`). -/
noncomputable def pdSet (L ℓ_min R B M_fin : ℕ)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) (D : FullDesign L R B M_fin) (ℓ : ℕ) :
    Finset (Finset (Fin (3 ^ ℓ))) :=
  if hℓ : ℓ_min ≤ ℓ then
    (pdSetAtStep L ℓ_min R B M_fin H D (ℓ - ℓ_min)).map
      (finsetPowCastEmb (Nat.add_sub_of_le hℓ))
  else ∅

lemma pdSet_def (L ℓ_min R B M_fin : ℕ)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) (D : FullDesign L R B M_fin) (ℓ : ℕ) :
    pdSet L ℓ_min R B M_fin H D ℓ =
      if hℓ : ℓ_min ≤ ℓ then
        (pdSetAtStep L ℓ_min R B M_fin H D (ℓ - ℓ_min)).map
          (finsetPowCastEmb (Nat.add_sub_of_le hℓ))
      else ∅ := rfl

lemma pdSet_eq_pdSetAtStep (L ℓ_min R B M_fin : ℕ)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) (D : FullDesign L R B M_fin) (k : ℕ) :
    pdSet L ℓ_min R B M_fin H D (ℓ_min + k) = pdSetAtStep L ℓ_min R B M_fin H D k := by
  have hle : ℓ_min ≤ ℓ_min + k := Nat.le_add_right ℓ_min k
  dsimp only [pdSet]
  split_ifs
  have hcast : ∀ (m : ℕ) (hm : ℓ_min + m = ℓ_min + k),
      (pdSetAtStep L ℓ_min R B M_fin H D m).map (finsetPowCastEmb hm) =
        pdSetAtStep L ℓ_min R B M_fin H D k := by
    intro m hm
    have hmk : m = k := Nat.add_left_cancel hm
    subst hmk
    simp
  exact hcast (ℓ_min + k - ℓ_min) (Nat.add_sub_of_le hle)

lemma mem_pdSet_card_three (L ℓ_min R B M_fin : ℕ)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) (D : FullDesign L R B M_fin) (ℓ : ℕ)
    (T : Finset (Fin (3 ^ ℓ))) (hT : T ∈ pdSet L ℓ_min R B M_fin H D ℓ) : #T = 3 := by
  dsimp only [pdSet] at hT
  split_ifs at hT with hℓ
  · obtain ⟨T₀, hT₀, rfl⟩ := Finset.mem_map.mp hT
    rw [finsetPowCastEmb_apply, Finset.card_map]
    exact mem_pdSetAtStep_card_three L ℓ_min R B M_fin H D (ℓ - ℓ_min) T₀ hT₀
  · exact absurd hT (Finset.notMem_empty T)

/-- Final surviving candidate triples `𝔼̂` at level `ℓ = L` after all `M_fin` macro-rounds
(`Algorithm 2`, Step 11). -/
noncomputable def finalSurvivingPD (L ℓ_min R B M_fin : ℕ)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) (D : FullDesign L R B M_fin) :
    Finset (Finset (Fin (3 ^ L))) := by
  classical
  exact (pdSet L ℓ_min R B M_fin H D L).filter
    (fun T ↦ ∀ m : Fin M_fin, ¬ isEliminatedAtLevel L L R B H (D.2 m) T)

@[simp]
lemma mem_finalSurvivingPD_iff {L ℓ_min R B M_fin : ℕ}
    {H : UniformHypergraph 3 (Fin (3 ^ L))} {D : FullDesign L R B M_fin}
    {T : Finset (Fin (3 ^ L))} :
    T ∈ finalSurvivingPD L ℓ_min R B M_fin H D ↔
      T ∈ pdSet L ℓ_min R B M_fin H D L ∧
        ∀ m : Fin M_fin, ¬ isEliminatedAtLevel L L R B H (D.2 m) T := by
  classical
  exact Finset.mem_filter

/-- Hypergraph estimate `Ĥ = (V, 𝔼̂)` returned by Algorithm 2 (`main_v1.tex:485-487`). -/
noncomputable def decodeHypergraph (L ℓ_min R B M_fin : ℕ)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) (D : FullDesign L R B M_fin) :
    UniformHypergraph 3 (Fin (3 ^ L)) where
  edges := finalSurvivingPD L ℓ_min R B M_fin H D
  edge_card T hT := by
    classical
    exact mem_pdSet_card_three L ℓ_min R B M_fin H D L T (Finset.mem_filter.mp hT).1

@[simp]
lemma decodeHypergraph_edges (L ℓ_min R B M_fin : ℕ)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) (D : FullDesign L R B M_fin) :
    (decodeHypergraph L ℓ_min R B M_fin H D).edges =
      finalSurvivingPD L ℓ_min R B M_fin H D := rfl

/-- Total number of single-round triple checks conducted by Algorithm 2 across levels
`ℓ ∈ [ℓ_min, L)` and `M_fin` final-level macro-rounds (`main_v1.tex:691-696`). -/
noncomputable def decodingOps (L ℓ_min R B M_fin : ℕ)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) (D : FullDesign L R B M_fin) : ℕ :=
  (∑ k ∈ Finset.range (L - ℓ_min), R * #(pdSetAtStep L ℓ_min R B M_fin H D k)) +
    M_fin * R * #(pdSet L ℓ_min R B M_fin H D L)

lemma decodingOps_le_of_pdSet_le {L ℓ_min R B M_fin : ℕ}
    {H : UniformHypergraph 3 (Fin (3 ^ L))} {D : FullDesign L R B M_fin}
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ ℓ : ℕ, ℓ_min ≤ ℓ → ℓ ≤ L → (#(pdSet L ℓ_min R B M_fin H D ℓ) : ℝ) ≤ K) :
    (decodingOps L ℓ_min R B M_fin H D : ℝ) ≤
      (((L - ℓ_min) + M_fin : ℕ) : ℝ) * (R : ℝ) * K := by
  dsimp only [decodingOps]
  push_cast
  have hsum : (∑ k ∈ Finset.range (L - ℓ_min),
      (R : ℝ) * (#(pdSetAtStep L ℓ_min R B M_fin H D k) : ℝ)) ≤
      ((L - ℓ_min : ℕ) : ℝ) * (R : ℝ) * K := by
    calc (∑ k ∈ Finset.range (L - ℓ_min),
          (R : ℝ) * (#(pdSetAtStep L ℓ_min R B M_fin H D k) : ℝ))
        ≤ ∑ _k ∈ Finset.range (L - ℓ_min), (R : ℝ) * K := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_lt : k < L - ℓ_min := Finset.mem_range.mp hk
          have h1 : ℓ_min ≤ ℓ_min + k := Nat.le_add_right ℓ_min k
          have h2 : ℓ_min + k ≤ L := by omega
          have hcard := hbound (ℓ_min + k) h1 h2
          rw [pdSet_eq_pdSetAtStep] at hcard
          exact mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg R)
      _ = ((L - ℓ_min : ℕ) : ℝ) * (R : ℝ) * K := by
          simp [mul_assoc]
  have hfin : (M_fin : ℝ) * (R : ℝ) * (#(pdSet L ℓ_min R B M_fin H D L) : ℝ) ≤
      (M_fin : ℝ) * (R : ℝ) * K := by
    by_cases hminL : ℓ_min ≤ L
    · exact mul_le_mul_of_nonneg_left (hbound L hminL le_rfl) (by positivity)
    · have hemp : pdSet L ℓ_min R B M_fin H D L = ∅ := by
        dsimp only [pdSet]
        split_ifs
        rfl
      rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]
      exact mul_nonneg (by positivity) hK
  calc (∑ k ∈ Finset.range (L - ℓ_min),
          (R : ℝ) * (#(pdSetAtStep L ℓ_min R B M_fin H D k) : ℝ)) +
        (M_fin : ℝ) * (R : ℝ) * (#(pdSet L ℓ_min R B M_fin H D L) : ℝ)
      ≤ ((L - ℓ_min : ℕ) : ℝ) * (R : ℝ) * K + (M_fin : ℝ) * (R : ℝ) * K :=
        add_le_add hsum hfin
    _ = (((L - ℓ_min : ℕ) : ℝ) + (M_fin : ℝ)) * (R : ℝ) * K := by ring

end Decoder

/-! ### 4. Lemma 2 (`lem:false_negative`): deterministic no false negatives -/

section NoFalseNegatives

lemma not_isEliminatedInRound_of_edge_subset {L ℓ B : ℕ}
    {H : UniformHypergraph 3 (Fin (3 ^ L))} {h : RoundDesign ℓ B}
    {T : Finset (Fin (3 ^ ℓ))} {e : Finset (Fin (3 ^ L))}
    (heH : e ∈ H.edges) (heT : e ⊆ tripleBlocks L ℓ T) :
    ¬ isEliminatedInRound L ℓ B H h T := by
  rintro ⟨t, hTsub, hneg⟩
  have hpos : queryOutcome H (roundTestSet L ℓ B h t) = true :=
    (queryOutcome_eq_true_iff H _).mpr ⟨e, heH, heT.trans hTsub⟩
  rw [hpos] at hneg
  exact Bool.noConfusion hneg

lemma not_isEliminatedAtLevel_of_edge_subset {L ℓ R B : ℕ}
    {H : UniformHypergraph 3 (Fin (3 ^ L))} {D : LevelDesign ℓ R B}
    {T : Finset (Fin (3 ^ ℓ))} {e : Finset (Fin (3 ^ L))}
    (heH : e ∈ H.edges) (heT : e ⊆ tripleBlocks L ℓ T) :
    ¬ isEliminatedAtLevel L ℓ R B H D T := by
  rintro ⟨r, hr⟩
  exact not_isEliminatedInRound_of_edge_subset heH heT hr

private lemma exists_pdSetAtStep_covering {L ℓ_min R B M_fin : ℕ}
    (hmin1 : 1 ≤ ℓ_min) (H : UniformHypergraph 3 (Fin (3 ^ L)))
    (D : FullDesign L R B M_fin) {e : Finset (Fin (3 ^ L))} (heH : e ∈ H.edges) :
    ∀ k : ℕ, ℓ_min + k ≤ L →
      ∃ T ∈ pdSetAtStep L ℓ_min R B M_fin H D k, e ⊆ tripleBlocks L (ℓ_min + k) T
  | 0, hkL => by
      let S₀ : Finset (Fin (3 ^ ℓ_min)) := e.image (blockOf L ℓ_min)
      have hS₀_le : #S₀ ≤ 3 :=
        Finset.card_image_le.trans_eq (H.edge_card e heH)
      have hcard_univ : 3 ≤ #(Finset.univ : Finset (Fin (3 ^ ℓ_min))) := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact (by decide : 3 ≤ 3 ^ 1).trans (Nat.pow_le_pow_right (by decide) hmin1)
      obtain ⟨T, hS₀T, _, hT3⟩ :=
        Finset.exists_subsuperset_card_eq (Finset.subset_univ S₀) hS₀_le hcard_univ
      refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT3⟩, ?_⟩
      intro v hv
      have hblk : blockOf L ℓ_min v ∈ T := hS₀T (Finset.mem_image_of_mem _ hv)
      exact Finset.mem_biUnion.mpr ⟨blockOf L ℓ_min v, hblk, mem_blockSet_self L ℓ_min v⟩
  | k + 1, hkL => by
      have hkL_prev : ℓ_min + k ≤ L := by omega
      have hk_lt : ℓ_min + k < L := by omega
      obtain ⟨T, hT_pd, heT⟩ := exists_pdSetAtStep_covering hmin1 H D heH k hkL_prev
      have hT_surv : T ∈ survivingPD L (ℓ_min + k) R B H (D.1 ⟨ℓ_min + k, hk_lt⟩)
          (pdSetAtStep L ℓ_min R B M_fin H D k) :=
        mem_survivingPD_iff.mpr ⟨hT_pd, not_isEliminatedAtLevel_of_edge_subset heH heT⟩
      let C : Finset (Fin (3 ^ (ℓ_min + k + 1))) := T.biUnion (childBlocks (ℓ_min + k))
      have hT3 : #T = 3 := mem_pdSetAtStep_card_three L ℓ_min R B M_fin H D k T hT_pd
      have hC_card : #C = 9 := by
        dsimp only [C]
        rw [Finset.card_biUnion]
        · simp [card_childBlocks, hT3]
        · intro i _ j _ hij
          exact disjoint_childBlocks (ℓ_min + k) hij
      let S₁ : Finset (Fin (3 ^ (ℓ_min + k + 1))) := e.image (blockOf L (ℓ_min + k + 1))
      have hS₁_sub : S₁ ⊆ C := by
        intro c hc
        obtain ⟨v, hve, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨i, hiT, hvi⟩ := Finset.mem_biUnion.mp (heT hve)
        refine Finset.mem_biUnion.mpr ⟨i, hiT, ?_⟩
        rw [mem_childBlocks_iff, blockOf_succ_div_three (by omega : ℓ_min + k + 1 ≤ L) v,
          mem_blockSet_iff.mp hvi]
      have hS₁_le : #S₁ ≤ 3 := Finset.card_image_le.trans_eq (H.edge_card e heH)
      obtain ⟨T', hS₁T', hT'C, hT'3⟩ :=
        Finset.exists_subsuperset_card_eq hS₁_sub hS₁_le (by omega : 3 ≤ #C)
      have hT'_ref : T' ∈ refineTriple (ℓ_min + k) T :=
        Finset.mem_powersetCard.mpr ⟨hT'C, hT'3⟩
      have hT'_step : T' ∈ pdSetAtStep L ℓ_min R B M_fin H D (k + 1) := by
        dsimp only [pdSetAtStep]
        split_ifs
        exact Finset.mem_biUnion.mpr ⟨T, hT_surv, hT'_ref⟩
      refine ⟨T', hT'_step, ?_⟩
      intro v hv
      have hblk : blockOf L (ℓ_min + (k + 1)) v ∈ T' :=
        hS₁T' (Finset.mem_image_of_mem _ hv)
      exact Finset.mem_biUnion.mpr
        ⟨blockOf L (ℓ_min + (k + 1)) v, hblk, mem_blockSet_self L (ℓ_min + (k + 1)) v⟩

/-- **Lemma 2 (`lem:false_negative`, Level-wise Candidate Preservation)**: for every hyperedge
`e ∈ H.edges`, every test design `D`, and every level `ℓ ∈ [ℓ_min, L]`, there exists a candidate
block triple `T ∈ pdSet L ℓ_min R B M_fin H D ℓ` covering `e` (`e ⊆ tripleBlocks L ℓ T`). -/
theorem lemma_no_false_negatives_level {L ℓ_min R B M_fin : ℕ}
    (hmin1 : 1 ≤ ℓ_min) {ℓ : ℕ} (hminℓ : ℓ_min ≤ ℓ) (hℓL : ℓ ≤ L)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) (D : FullDesign L R B M_fin)
    {e : Finset (Fin (3 ^ L))} (heH : e ∈ H.edges) :
    ∃ T ∈ pdSet L ℓ_min R B M_fin H D ℓ, e ⊆ tripleBlocks L ℓ T := by
  have hk_eq : ℓ_min + (ℓ - ℓ_min) = ℓ := Nat.add_sub_of_le hminℓ
  obtain ⟨T₀, hT₀, heT₀⟩ :=
    exists_pdSetAtStep_covering hmin1 H D heH (ℓ - ℓ_min) (hk_eq.le.trans hℓL)
  let T : Finset (Fin (3 ^ ℓ)) := finsetPowCastEmb hk_eq T₀
  have hT_pd : T ∈ pdSet L ℓ_min R B M_fin H D ℓ := by
    dsimp only [pdSet, T]
    split_ifs
    exact Finset.mem_map.mpr ⟨T₀, hT₀, rfl⟩
  refine ⟨T, hT_pd, fun v hv ↦ ?_⟩
  obtain ⟨i₀, hi₀, hvi₀⟩ := Finset.mem_biUnion.mp (heT₀ hv)
  refine Finset.mem_biUnion.mpr ⟨finPowCastEmb hk_eq i₀, Finset.mem_map_of_mem _ hi₀, ?_⟩
  rw [mem_blockSet_iff] at hvi₀ ⊢
  ext
  have hval : (blockOf L (ℓ_min + (ℓ - ℓ_min)) v).1 = i₀.1 := congrArg Fin.val hvi₀
  rw [blockOf_val_of_le (hk_eq.le.trans hℓL)] at hval
  rw [finPowCastEmb_val, blockOf_val_of_le hℓL]
  simpa [hk_eq] using hval

/-- **Lemma 2 (`lem:false_negative`, No False Negatives)**: for every hyperedge `e ∈ H.edges`
and every test design `D`, `e` is preserved at every level `ℓ ∈ [ℓ_min, L]` and returned in
`(decodeHypergraph L ℓ_min R B M_fin H D).edges`. -/
theorem lemma_no_false_negatives {L ℓ_min R B M_fin : ℕ}
    (hmin1 : 1 ≤ ℓ_min) (hminL : ℓ_min ≤ L)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) (D : FullDesign L R B M_fin) :
    H.edges ⊆ (decodeHypergraph L ℓ_min R B M_fin H D).edges := by
  intro e heH
  obtain ⟨T, hT_pd, heT⟩ := lemma_no_false_negatives_level hmin1 hminL le_rfl H D heH
  rw [tripleBlocks_self] at heT
  have hT_card : #T = 3 := mem_pdSet_card_three L ℓ_min R B M_fin H D L T hT_pd
  have hTe : T = e := (Finset.eq_of_subset_of_card_le heT (by rw [hT_card, H.edge_card e heH])).symm
  subst hTe
  classical
  refine Finset.mem_filter.mpr ⟨hT_pd, fun m ↦ ?_⟩
  exact not_isEliminatedAtLevel_of_edge_subset heH (by rw [tripleBlocks_self])

end NoFalseNegatives

end Papers.arxiv_2605_09970
