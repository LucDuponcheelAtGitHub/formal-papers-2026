module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Karami, Dmitry Trukhachev, "An
   Approach to Asynchronous Unsourced Random Access", arXiv:2609.00236 (v1),
   https://arxiv.org/abs/2609.00236. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2609_00236.Defs
public import TauCeti.Probability.Distributions.Uniform.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Packet Collision Combinatorics and Probability Analysis

This module formalizes Lemma 2, Appendix B, the expected
collision counts and interference power formulas Eqs. (16)–(19), and the numerical parameter
benchmarks in Tables I and II of Alireza Karami
and Dmitry Trukhachev, *"An Approach to Asynchronous Unsourced Random Access"*,
`arXiv:2609.00236v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_00236.subsetFixedTimeCollisions`,
  `Papers.arxiv_2609_00236.card_subsetFixedTimeCollisions`:
  Proof of Eq. (25): for `|S| = q` and any `t₀ ∈ Fin n_τ`, the number of configurations where `S`
  collides at `t₀` and `Sᶜ` has pairwise distinct arrival times in `Fin n_τ \ {t₀}` equals
  `(n_τ - 1).descFactorial (L_τ - q) = (L_τ - q)! * (n_τ - 1).choose (L_τ - q)`, independent of
  `t₀` (`card_subsetFixedTimeCollisions_eq_of_time`).
- `Papers.arxiv_2609_00236.subsetCollisions`,
  `Papers.arxiv_2609_00236.card_subsetCollisions`:
  Proof of Eqs. (26)–(27): summing over `t₀ ∈ Fin n_τ` for a fixed non-empty `q`-element subset
  `S` (`1 ≤ q`) yields `N'_{T,1} = (L_τ - q + 1)! * n_τ.choose (L_τ - q + 1)`.
- `Papers.arxiv_2609_00236.singleQCollisionConfigs`,
  `Papers.arxiv_2609_00236.card_singleQCollisionConfigs`,
  `Papers.arxiv_2609_00236.pairwiseDisjoint_singleQCollisionConfigs`:
  Proof of Eq. (28) for `2 ≤ q`, together with pairwise disjointness across distinct `q ≥ 2`.
- `Papers.arxiv_2609_00236.uniformSingleQCollisionProb_eq_uniformOn`,
  `Papers.arxiv_2609_00236.uniformSingleQCollisionProb_eq_collisionProbFormula`:
  Identification of `uniformSingleQCollisionProb` with `ProbabilityTheory.uniformOn` over
  `Fin L_τ → Fin n_τ` via `Finset.uniformOn_univ_real_finset`, and proof of Lemma 2 (Eq. (18) /
  Eq. (29)) for `2 ≤ q`.
- `Papers.arxiv_2609_00236.collisionProbFormula_q_eq_one_counterexample`,
  `Papers.arxiv_2609_00236.singleQCollisionConfigs_one`,
  `Papers.arxiv_2609_00236.uniformSingleQCollisionProb_q_eq_one_counterexample`,
  `Papers.arxiv_2609_00236.collisionFreeConfigs`,
  `Papers.arxiv_2609_00236.card_collisionFreeConfigs`:
  Exact `q = 1` analysis showing that Eq. (28) overcounts every collision-free configuration
  `L_τ` times when `q = 1`, yielding `collisionProbFormula 2 3 1 = 4 / 3 > 1` while
  `uniformSingleQCollisionProb 2 3 1 = 2 / 3`.
- `Papers.arxiv_2609_00236.expectedCollidedPackets`,
  `Papers.arxiv_2609_00236.expectedCollidedPackets_le`,
  `Papers.arxiv_2609_00236.twoPacketCollisionApprox`,
  `Papers.arxiv_2609_00236.collisionInterferencePower`,
  `Papers.arxiv_2609_00236.collisionAdjustedLoad`:
  Expected collided packets `N_{col,τ'}` (Eq. (17)) with `2 p_{col:2,τ'} ≤ N_{col,τ'} ≤ L_τ`,
  collision interference power `z_τ` (Eq. (16)), and collision-adjusted user load (Eq. (19)).
- `Papers.arxiv_2609_00236.tableI_first_entry_exact`,
  `Papers.arxiv_2609_00236.tableI_sample_entries_approx`,
  `Papers.arxiv_2609_00236.tableII_sample_entries_approx`:
  Segment rounding checks (`nearestIntDiv`) and exact/decimal checks for Tables I and II.

## Source correspondence

- Section III, Lemma 2 and Eqs. (16)–(19), Tables I–II.
- Appendix B, Eqs. (25)–(29) and Fig. 7 (`Figures/pCol_calc.pdf`).

## Formalization Notes

- In Lemma 2 (Eq. (18), line 560) and Appendix B (Eq. (29), line 719), the binomial coefficient is
  written `\binom{n}{L_\tau - q + 1}` with unsubscripted `n`, whereas Eqs. (27)–(28) write
  `\binom{n_\tau}{L_\tau - q + 1}`; `n` denotes `n_τ`.
- Line 556 writes `j = 1, 2, ..., α_{τ'}^{(1)} M` when introducing `p_{col:j,τ'}` before Lemma 2
  (lines 556–563, 715–720, while Eq. (17) starts the sum at `j = 2`). Multiplying `N'_{T,1}` by
  `L_τ.choose q` in Eq. (28) requires `q ≥ 2` so that the sole colliding fiber of size `q` is
  distinguished from the `L_τ - q` singleton fibers; for `q = 1`, every injective configuration is
  counted `L_τ` times (see `collisionProbFormula_q_eq_one_counterexample`,
  `uniformSingleQCollisionProb_q_eq_one_counterexample`, and `card_collisionFreeConfigs`).
-/

public section

namespace Papers.arxiv_2609_00236

open Finset

/-! ### 1. Fixed-Subset, Fixed-Time Collision Configurations (Appendix B, Eq. (25)) -/

/-- Predicate that an arrival-time assignment `f : Fin L_τ → Fin n_τ` has all packets in `S`
arriving at time instant `t₀`, all packets outside `S` arriving at times distinct from `t₀`, and
no two distinct packets outside `S` colliding with each other
(Appendix B, lines 705–708, Fig. 7). -/
def IsSubsetFixedTimeCollision {L_τ n_τ : ℕ} (S : Finset (Fin L_τ)) (t₀ : Fin n_τ)
    (f : Fin L_τ → Fin n_τ) : Prop :=
  (∀ l ∈ S, f l = t₀) ∧
    (∀ l ∉ S, f l ≠ t₀) ∧
    Set.InjOn f (S : Set (Fin L_τ))ᶜ

/-- Characterization of `IsSubsetFixedTimeCollision`. -/
lemma isSubsetFixedTimeCollision_iff {L_τ n_τ : ℕ} (S : Finset (Fin L_τ)) (t₀ : Fin n_τ)
    (f : Fin L_τ → Fin n_τ) :
    IsSubsetFixedTimeCollision S t₀ f ↔
      (∀ l ∈ S, f l = t₀) ∧ (∀ l ∉ S, f l ≠ t₀) ∧ Set.InjOn f (S : Set (Fin L_τ))ᶜ :=
  Iff.rfl

/-- Decidability of `IsSubsetFixedTimeCollision S t₀` over finite packet and time index types. -/
instance instDecidablePredIsSubsetFixedTimeCollision {L_τ n_τ : ℕ}
    (S : Finset (Fin L_τ)) (t₀ : Fin n_τ) :
    DecidablePred (IsSubsetFixedTimeCollision S t₀) := by
  intro f
  rw [isSubsetFixedTimeCollision_iff]
  unfold Set.InjOn
  exact inferInstance

/-- The finite set of arrival-time configurations `f : Fin L_τ → Fin n_τ` in which the packets in
`S` collide at `t₀` and the packets in `Sᶜ` choose pairwise distinct arrival times in
`Fin n_τ \ {t₀}`. -/
def subsetFixedTimeCollisions {L_τ n_τ : ℕ} (S : Finset (Fin L_τ)) (t₀ : Fin n_τ) :
    Finset (Fin L_τ → Fin n_τ) :=
  univ.filter (IsSubsetFixedTimeCollision S t₀)

/-- Defining formula for `subsetFixedTimeCollisions`. -/
lemma subsetFixedTimeCollisions_def {L_τ n_τ : ℕ} (S : Finset (Fin L_τ)) (t₀ : Fin n_τ) :
    subsetFixedTimeCollisions S t₀ = univ.filter (IsSubsetFixedTimeCollision S t₀) := by
  unfold subsetFixedTimeCollisions
  rfl

@[simp]
lemma mem_subsetFixedTimeCollisions {L_τ n_τ : ℕ} (S : Finset (Fin L_τ)) (t₀ : Fin n_τ)
    (f : Fin L_τ → Fin n_τ) :
    f ∈ subsetFixedTimeCollisions S t₀ ↔ IsSubsetFixedTimeCollision S t₀ f := by
  simp [subsetFixedTimeCollisions_def]

/-- Bijection between `subsetFixedTimeCollisions S t₀` and injective embeddings of `Sᶜ` into
`{t : Fin n_τ // t ≠ t₀}`. -/
private def subsetFixedTimeCollisionsEquivEmbedding {L_τ n_τ : ℕ}
    (S : Finset (Fin L_τ)) (t₀ : Fin n_τ) :
    {f : Fin L_τ → Fin n_τ // f ∈ subsetFixedTimeCollisions S t₀} ≃
      ({l : Fin L_τ // l ∉ S} ↪ {t : Fin n_τ // t ≠ t₀}) where
  toFun f :=
    { toFun := fun l ↦ ⟨f.1 l.1, ((mem_subsetFixedTimeCollisions S t₀ f.1).mp f.2).2.1 l.1 l.2⟩
      inj' := by
        intro l₁ l₂ hEq
        have hinj := ((mem_subsetFixedTimeCollisions S t₀ f.1).mp f.2).2.2
        exact Subtype.ext (hinj l₁.2 l₂.2 (Subtype.ext_iff.mp hEq)) }
  invFun e :=
    ⟨fun l ↦ if h : l ∈ S then t₀ else (e ⟨l, h⟩).1, by
      rw [mem_subsetFixedTimeCollisions, isSubsetFixedTimeCollision_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro l hl; simp [hl]
      · intro l hl
        rw [dite_eq_right (fun h ↦ (hl h).elim)]
        exact (e ⟨l, hl⟩).2
      · intro l₁ hl₁ l₂ hl₂ hEq
        dsimp only at hEq
        have hl₁' : l₁ ∉ S := hl₁
        have hl₂' : l₂ ∉ S := hl₂
        split_ifs at hEq
        exact congrArg Subtype.val (e.injective (Subtype.ext hEq))⟩
  left_inv f := by
    ext l
    dsimp only
    split_ifs with hl
    · exact congrArg Fin.val (((mem_subsetFixedTimeCollisions S t₀ f.1).mp f.2).1 l hl).symm
    · rfl
  right_inv e := by
    ext l
    have hl : l.1 ∉ S := l.2
    simp [hl]

/-- Appendix B, Eq. (25): For any subset `S ⊆ Fin L_τ` of size `q` and any time instant
`t₀ ∈ Fin n_τ`, the number of arrival-time configurations where `S` collides at `t₀` and `Sᶜ` has
no other collisions equals `(n_τ - 1).descFactorial (L_τ - q)`. -/
theorem card_subsetFixedTimeCollisions {L_τ n_τ q : ℕ}
    (S : Finset (Fin L_τ)) (hS : S.card = q) (t₀ : Fin n_τ) :
    (subsetFixedTimeCollisions S t₀).card = (n_τ - 1).descFactorial (L_τ - q) := by
  have hcard :
      (subsetFixedTimeCollisions S t₀).card =
        Fintype.card ({l : Fin L_τ // l ∉ S} ↪ {t : Fin n_τ // t ≠ t₀}) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (subsetFixedTimeCollisionsEquivEmbedding S t₀)
  rw [hcard, Fintype.card_embedding_eq]
  have hdom : Fintype.card {l : Fin L_τ // l ∉ S} = L_τ - q := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS]
  have hcod : Fintype.card {t : Fin n_τ // t ≠ t₀} = n_τ - 1 := by
    have hfilter : Fintype.card {t : Fin n_τ // t ≠ t₀} = (univ.erase t₀).card := by
      rw [Fintype.card_of_subtype (univ.erase t₀)]
      intro x; simp [and_comm]
    rw [hfilter, card_erase_of_mem (mem_univ t₀), card_univ, Fintype.card_fin]
  rw [hdom, hcod]

/-- Appendix B, line 708 (`N'_{n_τ} = ... = N'_2 = N'_1`): the count of fixed-time collision
configurations for a given packet subset `S` is independent of the time instant `t₀ ∈ Fin n_τ`. -/
theorem card_subsetFixedTimeCollisions_eq_of_time {L_τ n_τ : ℕ}
    (S : Finset (Fin L_τ)) (t₁ t₂ : Fin n_τ) :
    (subsetFixedTimeCollisions S t₁).card = (subsetFixedTimeCollisions S t₂).card := by
  rw [card_subsetFixedTimeCollisions S rfl t₁, card_subsetFixedTimeCollisions S rfl t₂]

/-- Binomial-factorial form of Appendix B, Eq. (25):
`N'_1 = (n_τ - 1).descFactorial (L_τ - q) = (L_τ - q)! * (n_τ - 1).choose (L_τ - q)`. -/
theorem card_subsetFixedTimeCollisions_eq_factorial_mul_choose {L_τ n_τ q : ℕ}
    (S : Finset (Fin L_τ)) (hS : S.card = q) (t₀ : Fin n_τ) :
    (subsetFixedTimeCollisions S t₀).card =
      (L_τ - q).factorial * (n_τ - 1).choose (L_τ - q) := by
  rw [card_subsetFixedTimeCollisions S hS t₀, Nat.descFactorial_eq_factorial_mul_choose]

/-- Specializing `S` to the first `q` lines `{l : Fin L_τ | l.1 < q}` recovers `N'_1` in
Appendix B, Eq. (25) and Fig. 7 (`Figures/pCol_calc.pdf`). -/
def firstQLines (L_τ q : ℕ) : Finset (Fin L_τ) :=
  univ.filter (fun l : Fin L_τ ↦ l.1 < q)

@[simp]
lemma mem_firstQLines {L_τ q : ℕ} (l : Fin L_τ) :
    l ∈ firstQLines L_τ q ↔ l.1 < q := by
  simp [firstQLines]

/-- When `q ≤ L_τ`, the first-`q`-lines subset `firstQLines L_τ q` has cardinality `q`. -/
theorem card_firstQLines {L_τ q : ℕ} (hq : q ≤ L_τ) :
    (firstQLines L_τ q).card = q := by
  have hbij : (firstQLines L_τ q).card = (range q).card := by
    refine card_bij (fun l _ ↦ l.1) ?_ ?_ ?_
    · intro l hl
      rw [mem_firstQLines] at hl
      exact mem_range.mpr hl
    · intro l₁ _ l₂ _ hEq; exact Fin.ext hEq
    · intro k hk
      rw [mem_range] at hk
      refine ⟨⟨k, lt_of_lt_of_le hk hq⟩, ?_, rfl⟩
      simp [hk]
  simpa using hbij

/-! ### 2. Summing Over Collision Times for a Fixed Subset (Appendix B, Eqs. (26)–(27)) -/

/-- All arrival-time configurations `f : Fin L_τ → Fin n_τ` in which the subset `S` collides at
some time instant `t₀ ∈ Fin n_τ` while the remaining packets `Sᶜ` have pairwise distinct arrival
times different from `t₀` (Appendix B, Eqs. (26)–(27)). -/
def subsetCollisions {L_τ : ℕ} (n_τ : ℕ) (S : Finset (Fin L_τ)) :
    Finset (Fin L_τ → Fin n_τ) :=
  univ.biUnion (fun t₀ : Fin n_τ ↦ subsetFixedTimeCollisions S t₀)

/-- Defining formula for `subsetCollisions`. -/
lemma subsetCollisions_def {L_τ : ℕ} (n_τ : ℕ) (S : Finset (Fin L_τ)) :
    subsetCollisions n_τ S =
      univ.biUnion (fun t₀ : Fin n_τ ↦ subsetFixedTimeCollisions S t₀) := by
  unfold subsetCollisions
  rfl

@[simp]
lemma mem_subsetCollisions {L_τ n_τ : ℕ} (S : Finset (Fin L_τ)) (f : Fin L_τ → Fin n_τ) :
    f ∈ subsetCollisions n_τ S ↔ ∃ t₀ : Fin n_τ, IsSubsetFixedTimeCollision S t₀ f := by
  simp [subsetCollisions_def]

/-- When `S` is nonempty (`1 ≤ q`), the colliding time `t₀` is uniquely determined by `f`. -/
private lemma pairwiseDisjoint_subsetFixedTimeCollisions {L_τ n_τ : ℕ}
    (S : Finset (Fin L_τ)) (hS : S.Nonempty) :
    ((univ : Finset (Fin n_τ)) : Set (Fin n_τ)).PairwiseDisjoint
      (subsetFixedTimeCollisions S) := by
  intro t₁ _ t₂ _ hne
  change Disjoint (subsetFixedTimeCollisions S t₁) (subsetFixedTimeCollisions S t₂)
  rw [Finset.disjoint_left]
  intro f hf₁ hf₂
  rw [mem_subsetFixedTimeCollisions, isSubsetFixedTimeCollision_iff] at hf₁ hf₂
  rcases hS with ⟨l₀, hl₀⟩
  exact hne ((hf₁.1 l₀ hl₀).symm.trans (hf₂.1 l₀ hl₀))

/-- Helper factorial-binomial identity `n * (n - 1).descFactorial k = (k + 1)! * n.choose (k + 1)`
for `1 ≤ n` (Appendix B, Eqs. (26)–(27)). -/
theorem mul_descFactorial_sub_one (n k : ℕ) (hn : 1 ≤ n) :
    n * (n - 1).descFactorial k = (k + 1).factorial * n.choose (k + 1) := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  rcases n with _ | n'
  · omega
  · simpa using (Nat.succ_descFactorial_succ n' k).symm

/-- Appendix B, Eqs. (26)–(27): For any fixed subset `S ⊆ Fin L_τ` of size `q` with
`1 ≤ q ≤ L_τ`, the total number of configurations in which `S` collides at some instant in
`Fin n_τ` equals `N'_{T,1} = (L_τ - q + 1)! * n_τ.choose (L_τ - q + 1)`. -/
theorem card_subsetCollisions {L_τ : ℕ} (n_τ : ℕ) {q : ℕ}
    (S : Finset (Fin L_τ)) (hS : S.card = q) (hq_pos : 1 ≤ q) :
    (subsetCollisions n_τ S).card =
      (L_τ - q + 1).factorial * n_τ.choose (L_τ - q + 1) := by
  have hS_ne : S.Nonempty := card_pos.mp (by omega)
  rw [subsetCollisions_def, card_biUnion (pairwiseDisjoint_subsetFixedTimeCollisions S hS_ne)]
  have hconst :
      ∑ t₀ : Fin n_τ, (subsetFixedTimeCollisions S t₀).card =
        n_τ * (n_τ - 1).descFactorial (L_τ - q) := by
    calc
      ∑ t₀ : Fin n_τ, (subsetFixedTimeCollisions S t₀).card
        = ∑ _t₀ : Fin n_τ, (n_τ - 1).descFactorial (L_τ - q) :=
          sum_congr rfl fun t₀ _ ↦ card_subsetFixedTimeCollisions S hS t₀
      _ = n_τ * (n_τ - 1).descFactorial (L_τ - q) := by simp
  rw [hconst]
  rcases Nat.eq_zero_or_pos n_τ with rfl | hn
  · simp
  · exact mul_descFactorial_sub_one n_τ (L_τ - q) hn

/-! ### 3. Summing Over All q-Element Packet Subsets and Disjointness (Appendix B, Eq. (28)) -/

/-- The finite set of all single-`q`-collision arrival configurations `f : Fin L_τ → Fin n_τ`:
some `q`-element subset `S ⊆ Fin L_τ` shares a common arrival time while all remaining `L_τ - q`
packets have pairwise distinct arrival times different from that colliding instant (Eq. (28)). -/
def singleQCollisionConfigs (L_τ n_τ q : ℕ) : Finset (Fin L_τ → Fin n_τ) :=
  ((univ : Finset (Fin L_τ)).powersetCard q).biUnion (subsetCollisions n_τ)

/-- Defining formula for `singleQCollisionConfigs`. -/
lemma singleQCollisionConfigs_def (L_τ n_τ q : ℕ) :
    singleQCollisionConfigs L_τ n_τ q =
      ((univ : Finset (Fin L_τ)).powersetCard q).biUnion (subsetCollisions n_τ) := by
  unfold singleQCollisionConfigs
  rfl

@[simp]
lemma mem_singleQCollisionConfigs {L_τ n_τ q : ℕ} (f : Fin L_τ → Fin n_τ) :
    f ∈ singleQCollisionConfigs L_τ n_τ q ↔
      ∃ S : Finset (Fin L_τ), S.card = q ∧ ∃ t₀ : Fin n_τ,
        IsSubsetFixedTimeCollision S t₀ f := by
  simp [singleQCollisionConfigs_def, mem_powersetCard]

/-- Uniqueness of the colliding subset when `2 ≤ q`: if `f` has a colliding subset `S₁` of size
`q ≥ 2` and also a colliding subset `S₂` (of any size), then `S₁ = S₂`. -/
private lemma eq_of_isSubsetFixedTimeCollision_of_two_le {L_τ n_τ q : ℕ}
    (hq : 2 ≤ q) {S₁ S₂ : Finset (Fin L_τ)} (hS₁ : S₁.card = q)
    {t₁ t₂ : Fin n_τ} {f : Fin L_τ → Fin n_τ}
    (hf₁ : IsSubsetFixedTimeCollision S₁ t₁ f)
    (hf₂ : IsSubsetFixedTimeCollision S₂ t₂ f) :
    S₁ = S₂ := by
  rw [isSubsetFixedTimeCollision_iff] at hf₁ hf₂
  have h1lt : 1 < S₁.card := by omega
  rcases one_lt_card.mp h1lt with ⟨a, ha, b, hb, hab⟩
  have hfa : f a = t₁ := hf₁.1 a ha
  have hfb : f b = t₁ := hf₁.1 b hb
  have hab_f : f a = f b := hfa.trans hfb.symm
  have ht : t₁ = t₂ := by
    by_cases ha₂ : a ∈ S₂
    · exact hfa.symm.trans (hf₂.1 a ha₂)
    · by_cases hb₂ : b ∈ S₂
      · exact hfb.symm.trans (hf₂.1 b hb₂)
      · exfalso; exact hab (hf₂.2.2 ha₂ hb₂ hab_f)
  subst ht
  ext l
  constructor
  · intro hl₁; by_contra hl₂; exact hf₂.2.1 l hl₂ (hf₁.1 l hl₁)
  · intro hl₂; by_contra hl₁; exact hf₁.2.1 l hl₁ (hf₂.1 l hl₂)

/-- For `2 ≤ q`, the sets `subsetCollisions n_τ S` for `q`-element subsets `S` are pairwise
disjoint. -/
private lemma pairwiseDisjoint_subsetCollisions {L_τ n_τ q : ℕ} (hq : 2 ≤ q) :
    (((univ : Finset (Fin L_τ)).powersetCard q : Finset (Finset (Fin L_τ))) :
      Set (Finset (Fin L_τ))).PairwiseDisjoint (subsetCollisions n_τ) := by
  intro S₁ hS₁ S₂ _ hne
  rw [mem_coe, mem_powersetCard] at hS₁
  change Disjoint (subsetCollisions n_τ S₁) (subsetCollisions n_τ S₂)
  rw [Finset.disjoint_left]
  intro f hf₁ hf₂
  rw [mem_subsetCollisions] at hf₁ hf₂
  rcases hf₁ with ⟨t₁, hf₁⟩
  rcases hf₂ with ⟨t₂, hf₂⟩
  exact hne (eq_of_isSubsetFixedTimeCollision_of_two_le hq hS₁.2 hf₁ hf₂)

/-- Appendix B, Eq. (28): For `2 ≤ q ≤ L_τ`, the total number of single-`q`-collision arrival
configurations of `L_τ` packets over `n_τ` discrete time instants equals
`N'_T = (L_τ - q + 1)! * n_τ.choose (L_τ - q + 1) * L_τ.choose q`. -/
theorem card_singleQCollisionConfigs {L_τ n_τ q : ℕ} (hq : 2 ≤ q) :
    (singleQCollisionConfigs L_τ n_τ q).card =
      (L_τ - q + 1).factorial * n_τ.choose (L_τ - q + 1) * L_τ.choose q := by
  rw [singleQCollisionConfigs_def, card_biUnion (pairwiseDisjoint_subsetCollisions hq)]
  have hconst :
      ∑ S ∈ (univ : Finset (Fin L_τ)).powersetCard q, (subsetCollisions n_τ S).card =
        ∑ _S ∈ (univ : Finset (Fin L_τ)).powersetCard q,
          ((L_τ - q + 1).factorial * n_τ.choose (L_τ - q + 1)) := by
    refine sum_congr rfl fun S hS ↦ ?_
    rw [mem_powersetCard] at hS
    exact card_subsetCollisions n_τ S hS.2 (by omega)
  rw [hconst, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- For `2 ≤ q`, each configuration `f` uniquely determines the cardinality `q` of its colliding
fiber, so the sets `singleQCollisionConfigs L_τ n_τ q` are pairwise disjoint over `{q | 2 ≤ q}`.
-/
theorem pairwiseDisjoint_singleQCollisionConfigs {L_τ n_τ : ℕ} :
    ({q : ℕ | 2 ≤ q} : Set ℕ).PairwiseDisjoint (singleQCollisionConfigs L_τ n_τ) := by
  intro q₁ hq₁ q₂ _ hne
  change Disjoint (singleQCollisionConfigs L_τ n_τ q₁) (singleQCollisionConfigs L_τ n_τ q₂)
  rw [Finset.disjoint_left]
  intro f hf₁ hf₂
  rw [mem_singleQCollisionConfigs] at hf₁ hf₂
  rcases hf₁ with ⟨S₁, hS₁, t₁, hf₁⟩
  rcases hf₂ with ⟨S₂, hS₂, t₂, hf₂⟩
  have hEq : S₁ = S₂ := eq_of_isSubsetFixedTimeCollision_of_two_le hq₁ hS₁ hf₁ hf₂
  exact hne (hS₁.symm.trans ((congrArg Finset.card hEq).trans hS₂))

/-! ### 4. Uniform Measure Identification, Lemma 2, and `q = 1` Overcount -/

/-- Uniform probability `p_{col:q,τ}` of a single `q`-packet collision among `L_τ` packets
choosing starting times uniformly and independently from `Fin n_τ`. -/
noncomputable def uniformSingleQCollisionProb (L_τ n_τ q : ℕ) : ℝ :=
  ((singleQCollisionConfigs L_τ n_τ q).card : ℝ) /
    ((Fintype.card (Fin L_τ → Fin n_τ) : ℕ) : ℝ)

/-- Defining formula for `uniformSingleQCollisionProb`. -/
lemma uniformSingleQCollisionProb_def (L_τ n_τ q : ℕ) :
    uniformSingleQCollisionProb L_τ n_τ q =
      ((singleQCollisionConfigs L_τ n_τ q).card : ℝ) /
        ((Fintype.card (Fin L_τ → Fin n_τ) : ℕ) : ℝ) := by
  unfold uniformSingleQCollisionProb
  rfl

/-- Closed-form collision probability expression in Lemma 2 (Section III, Eq. (18) and
Appendix B, Eq. (29)):
`((L_τ - q + 1)! * n_τ.choose (L_τ - q + 1) * L_τ.choose q) / n_τ ^ L_τ`. -/
noncomputable def collisionProbFormula (L_τ n_τ q : ℕ) : ℝ :=
  (((L_τ - q + 1).factorial * n_τ.choose (L_τ - q + 1) * L_τ.choose q : ℕ) : ℝ) /
    (n_τ : ℝ) ^ L_τ

lemma collisionProbFormula_def (L_τ n_τ q : ℕ) :
    collisionProbFormula L_τ n_τ q =
      (((L_τ - q + 1).factorial * n_τ.choose (L_τ - q + 1) * L_τ.choose q : ℕ) : ℝ) /
        (n_τ : ℝ) ^ L_τ := by
  unfold collisionProbFormula
  rfl

/-- When `0 < n_τ`, `ProbabilityTheory.uniformOn Set.univ` on arrival assignments
`Fin L_τ → Fin n_τ` is a probability measure. -/
theorem isProbabilityMeasure_uniformOn_arrivalTimes {L_τ n_τ : ℕ} (hn : 0 < n_τ) :
    MeasureTheory.IsProbabilityMeasure
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin L_τ → Fin n_τ))) := by
  have : Nonempty (Fin L_τ → Fin n_τ) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  exact TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ

/-- Identification of `uniformSingleQCollisionProb` with the `uniformOn` mass of
`singleQCollisionConfigs` on `Fin L_τ → Fin n_τ`. -/
theorem uniformSingleQCollisionProb_eq_uniformOn (L_τ n_τ q : ℕ) :
    uniformSingleQCollisionProb L_τ n_τ q =
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin L_τ → Fin n_τ))).real
        (singleQCollisionConfigs L_τ n_τ q) := by
  rw [uniformSingleQCollisionProb_def, Finset.uniformOn_univ_real_finset]

/-- **Lemma 2** (Section III, Eq. (18) and Appendix B, Eq. (29)):
For `2 ≤ q`, the uniform probability that `q` of the `L_τ` packets collide at a single instant
in the discrete interval of length `n_τ` equals
`p_{col:q,τ} = ((L_τ - q + 1)! * n_τ.choose (L_τ - q + 1) * L_τ.choose q) / n_τ ^ L_τ`. -/
theorem uniformSingleQCollisionProb_eq_collisionProbFormula
    {L_τ n_τ q : ℕ} (hq : 2 ≤ q) :
    uniformSingleQCollisionProb L_τ n_τ q = collisionProbFormula L_τ n_τ q := by
  rw [uniformSingleQCollisionProb_def, collisionProbFormula_def, card_singleQCollisionConfigs hq]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- Every single-`q`-collision probability lies in `[0, 1]` for `2 ≤ q` and `1 ≤ n_τ`. -/
theorem collisionProbFormula_mem_Icc {L_τ n_τ q : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n_τ) :
    0 ≤ collisionProbFormula L_τ n_τ q ∧ collisionProbFormula L_τ n_τ q ≤ 1 := by
  rw [← uniformSingleQCollisionProb_eq_collisionProbFormula hq, uniformSingleQCollisionProb_def]
  have hpos : (0 : ℝ) < ((Fintype.card (Fin L_τ → Fin n_τ) : ℕ) : ℝ) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hpos]
  exact_mod_cast (singleQCollisionConfigs L_τ n_τ q).card_le_univ

/-- Counterexample for `q = 1` (mentioned in `j = 1, 2, ...` on line 556, see
`README.md#formalization-notes`):
multiplying `N'_{T,1} = 2! * 3.choose 2 = 6` by `2.choose 1 = 2` counts each collision-free
configuration twice, yielding `collisionProbFormula 2 3 1 = 4 / 3 > 1`. -/
theorem collisionProbFormula_q_eq_one_counterexample :
    collisionProbFormula 2 3 1 = 4 / 3 ∧ (1 : ℝ) < collisionProbFormula 2 3 1 := by
  rw [collisionProbFormula_def]
  constructor <;> norm_num

/-- Collision-free arrival configurations (`q = 1`): assignments `f : Fin L_τ → Fin n_τ` in which
all `L_τ` packets start at pairwise distinct time instants. -/
def collisionFreeConfigs (L_τ n_τ : ℕ) : Finset (Fin L_τ → Fin n_τ) :=
  (univ : Finset (Fin L_τ → Fin n_τ)).filter Function.Injective

@[simp]
lemma mem_collisionFreeConfigs {L_τ n_τ : ℕ} (f : Fin L_τ → Fin n_τ) :
    f ∈ collisionFreeConfigs L_τ n_τ ↔ Function.Injective f := by
  simp [collisionFreeConfigs]

/-- Equivalence between collision-free configurations and embeddings `Fin L_τ ↪ Fin n_τ`. -/
private def collisionFreeConfigsEquivEmbedding (L_τ n_τ : ℕ) :
    {f : Fin L_τ → Fin n_τ // f ∈ collisionFreeConfigs L_τ n_τ} ≃ (Fin L_τ ↪ Fin n_τ) where
  toFun f := ⟨f.1, (mem_collisionFreeConfigs f.1).mp f.2⟩
  invFun e := ⟨e, (mem_collisionFreeConfigs e).mpr e.injective⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact number of collision-free arrival configurations: `L_τ! * n_τ.choose L_τ`. -/
theorem card_collisionFreeConfigs (L_τ n_τ : ℕ) :
    (collisionFreeConfigs L_τ n_τ).card = L_τ.factorial * n_τ.choose L_τ := by
  have hcard :
      (collisionFreeConfigs L_τ n_τ).card = Fintype.card (Fin L_τ ↪ Fin n_τ) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (collisionFreeConfigsEquivEmbedding L_τ n_τ)
  rw [hcard, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose]

/-- Exact `q = 1` overcount identity explaining why Eq. (28) / Eq. (29) requires `2 ≤ q`:
for `q = 1`, `collisionProbFormula L_τ n_τ 1` equals `L_τ` times the collision-free probability,
because each injective configuration has `L_τ` singleton fibers and is counted `L_τ.choose 1`
times. -/
theorem collisionFreeConfigs_overcount_eq_collisionProbFormula_one (L_τ n_τ : ℕ) :
    (L_τ : ℝ) *
        (((collisionFreeConfigs L_τ n_τ).card : ℝ) /
          (Fintype.card (Fin L_τ → Fin n_τ) : ℝ)) =
      collisionProbFormula L_τ n_τ 1 := by
  rw [card_collisionFreeConfigs, collisionProbFormula_def]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rcases L_τ with _ | L'
  · simp
  · simp only [Nat.add_sub_cancel, Nat.choose_one_right]
    push_cast
    ring

/-- For `1 ≤ L_τ`, the `q = 1` single-collision configurations coincide with
`collisionFreeConfigs L_τ n_τ`. -/
theorem singleQCollisionConfigs_one {L_τ : ℕ} (hL : 1 ≤ L_τ) (n_τ : ℕ) :
    singleQCollisionConfigs L_τ n_τ 1 = collisionFreeConfigs L_τ n_τ := by
  ext f
  rw [mem_singleQCollisionConfigs, mem_collisionFreeConfigs]
  constructor
  · rintro ⟨S, hS, t₀, h1, h2, h3⟩
    obtain ⟨l₀, rfl⟩ := Finset.card_eq_one.mp hS
    intro a b hab
    by_cases ha : a = l₀ <;> by_cases hb : b = l₀
    · rw [ha, hb]
    · exfalso; exact h2 b (by simpa using hb) (hab.symm.trans (ha ▸ h1 l₀ (by simp)))
    · exfalso; exact h2 a (by simpa using ha) (hab.trans (hb ▸ h1 l₀ (by simp)))
    · exact h3 (by simpa using ha) (by simpa using hb) hab
  · intro hinj
    let l₀ : Fin L_τ := ⟨0, hL⟩
    refine ⟨{l₀}, Finset.card_singleton l₀, f l₀, ?_, ?_, ?_⟩
    · intro l hl; rw [Finset.mem_singleton.mp hl]
    · intro l hl hEq
      exact hl (Finset.mem_singleton.mpr (hinj hEq))
    · intro a _ b _ hab; exact hinj hab

/-- Direct `q = 1` refutation of Lemma 2 Eq. (18) / Appendix B Eq. (29): at `L_τ = 2, n_τ = 3`,
the true uniform probability `uniformSingleQCollisionProb 2 3 1 = 2 / 3`, whereas
`collisionProbFormula 2 3 1 = 4 / 3`. -/
theorem uniformSingleQCollisionProb_q_eq_one_counterexample :
    uniformSingleQCollisionProb 2 3 1 = 2 / 3 ∧
      collisionProbFormula 2 3 1 = 4 / 3 ∧
      uniformSingleQCollisionProb 2 3 1 ≠ collisionProbFormula 2 3 1 := by
  have hprob : uniformSingleQCollisionProb 2 3 1 = 2 / 3 := by
    rw [uniformSingleQCollisionProb_def, singleQCollisionConfigs_one (by decide) 3,
      card_collisionFreeConfigs]
    simp only [Fintype.card_fun, Fintype.card_fin]
    norm_num [Nat.choose]
  refine ⟨hprob, collisionProbFormula_q_eq_one_counterexample.1, ?_⟩
  rw [hprob, collisionProbFormula_q_eq_one_counterexample.1]
  norm_num

/-! ### 5. Expected Collided Packets, Interference Power, and Load Adjustment (Eqs. (16)–(19)) -/

/-- Average number of collided packets `N_{col,τ'}` in segment `τ'` (Section III, Eq. (17)):
`N_{col,τ'} = 2 p_{col:2,τ'} + 3 p_{col:3,τ'} + ... + L_{τ'} p_{col:L_{τ'},τ'}`. -/
noncomputable def expectedCollidedPackets (L_τ n_τ : ℕ) : ℝ :=
  ∑ j ∈ Icc 2 L_τ, (j : ℝ) * collisionProbFormula L_τ n_τ j

lemma expectedCollidedPackets_def (L_τ n_τ : ℕ) :
    expectedCollidedPackets L_τ n_τ =
      ∑ j ∈ Icc 2 L_τ, (j : ℝ) * collisionProbFormula L_τ n_τ j := by
  unfold expectedCollidedPackets
  rfl

/-- `expectedCollidedPackets L_τ n_τ` is nonnegative. -/
theorem expectedCollidedPackets_nonneg (L_τ n_τ : ℕ) :
    0 ≤ expectedCollidedPackets L_τ n_τ := by
  rw [expectedCollidedPackets_def]
  refine sum_nonneg fun j _ ↦ ?_
  rw [collisionProbFormula_def]
  positivity

/-- The expected number of single-`q`-collided packets is bounded above by `L_τ` whenever
`0 < n_τ`. -/
theorem expectedCollidedPackets_le {L_τ n_τ : ℕ} (hn : 0 < n_τ) :
    expectedCollidedPackets L_τ n_τ ≤ L_τ := by
  rw [expectedCollidedPackets_def]
  have hterm :
      ∑ j ∈ Icc 2 L_τ, (j : ℝ) * collisionProbFormula L_τ n_τ j ≤
        ∑ j ∈ Icc 2 L_τ, (L_τ : ℝ) * collisionProbFormula L_τ n_τ j := by
    refine sum_le_sum fun j hj ↦ ?_
    have hj_le : (j : ℝ) ≤ (L_τ : ℝ) := Nat.cast_le.mpr (mem_Icc.mp hj).2
    have hprob_nonneg : 0 ≤ collisionProbFormula L_τ n_τ j := by
      rw [collisionProbFormula_def]
      positivity
    exact mul_le_mul_of_nonneg_right hj_le hprob_nonneg
  have hsum_prob :
      ∑ j ∈ Icc 2 L_τ, collisionProbFormula L_τ n_τ j ≤ 1 := by
    have hdisj :
        ((Icc 2 L_τ : Finset ℕ) : Set ℕ).PairwiseDisjoint (singleQCollisionConfigs L_τ n_τ) :=
      pairwiseDisjoint_singleQCollisionConfigs.subset fun _ hj ↦ (mem_Icc.mp hj).1
    have hprob :
        ∑ j ∈ Icc 2 L_τ, collisionProbFormula L_τ n_τ j =
          (ProbabilityTheory.uniformOn (Set.univ : Set (Fin L_τ → Fin n_τ))).real
            ((Icc 2 L_τ).biUnion (singleQCollisionConfigs L_τ n_τ)) := by
      calc
        ∑ j ∈ Icc 2 L_τ, collisionProbFormula L_τ n_τ j
          = ∑ j ∈ Icc 2 L_τ, uniformSingleQCollisionProb L_τ n_τ j :=
            sum_congr rfl fun j hj ↦
              (uniformSingleQCollisionProb_eq_collisionProbFormula (mem_Icc.mp hj).1).symm
        _ = ∑ j ∈ Icc 2 L_τ,
              ((singleQCollisionConfigs L_τ n_τ j).card : ℝ) /
                ((Fintype.card (Fin L_τ → Fin n_τ) : ℕ) : ℝ) := by
            simp only [uniformSingleQCollisionProb_def]
        _ = (((Icc 2 L_τ).biUnion (singleQCollisionConfigs L_τ n_τ)).card : ℝ) /
              ((Fintype.card (Fin L_τ → Fin n_τ) : ℕ) : ℝ) := by
            rw [← sum_div, ← Nat.cast_sum, card_biUnion hdisj]
        _ = (ProbabilityTheory.uniformOn (Set.univ : Set (Fin L_τ → Fin n_τ))).real
              ((Icc 2 L_τ).biUnion (singleQCollisionConfigs L_τ n_τ)) := by
            rw [Finset.uniformOn_univ_real_finset]
    have : MeasureTheory.IsProbabilityMeasure
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin L_τ → Fin n_τ))) :=
      isProbabilityMeasure_uniformOn_arrivalTimes hn
    rw [hprob]
    exact (MeasureTheory.measureReal_mono (Set.subset_univ _)).trans_eq
      MeasureTheory.probReal_univ
  calc
    ∑ j ∈ Icc 2 L_τ, (j : ℝ) * collisionProbFormula L_τ n_τ j
      ≤ ∑ j ∈ Icc 2 L_τ, (L_τ : ℝ) * collisionProbFormula L_τ n_τ j := hterm
    _ = (L_τ : ℝ) * ∑ j ∈ Icc 2 L_τ, collisionProbFormula L_τ n_τ j := by rw [← mul_sum]
    _ ≤ (L_τ : ℝ) * 1 := mul_le_mul_of_nonneg_left hsum_prob (Nat.cast_nonneg _)
    _ = L_τ := mul_one _

/-- Dominant two-packet collision approximation `N_{col,τ'}^{(2)} = 2 p_{col:2,τ'}` used in
Section III (line 569) and Tables I–II. -/
noncomputable def twoPacketCollisionApprox (L_τ n_τ : ℕ) : ℝ :=
  2 * collisionProbFormula L_τ n_τ 2

lemma twoPacketCollisionApprox_def (L_τ n_τ : ℕ) :
    twoPacketCollisionApprox L_τ n_τ = 2 * collisionProbFormula L_τ n_τ 2 := by
  unfold twoPacketCollisionApprox
  rfl

/-- Since higher-order collision terms (`j ≥ 3`) are nonnegative, `2 p_{col:2,τ'}` is a lower
bound on `expectedCollidedPackets L_τ n_τ` whenever `2 ≤ L_τ`, and equals it when `L_τ = 2`. -/
theorem twoPacketCollisionApprox_le_expectedCollidedPackets {L_τ n_τ : ℕ} (hL : 2 ≤ L_τ) :
    twoPacketCollisionApprox L_τ n_τ ≤ expectedCollidedPackets L_τ n_τ := by
  rw [expectedCollidedPackets_def, twoPacketCollisionApprox_def]
  have hmem : 2 ∈ Icc 2 L_τ := mem_Icc.mpr ⟨le_rfl, hL⟩
  have hnonneg : ∀ j ∈ Icc 2 L_τ, 0 ≤ (j : ℝ) * collisionProbFormula L_τ n_τ j := by
    intro j _
    rw [collisionProbFormula_def]
    positivity
  simpa using single_le_sum hnonneg hmem

/-- For `L_τ = 2` packets, `expectedCollidedPackets` coincides exactly with
`twoPacketCollisionApprox`. -/
@[simp]
theorem expectedCollidedPackets_two (n_τ : ℕ) :
    expectedCollidedPackets 2 n_τ = twoPacketCollisionApprox 2 n_τ := by
  rw [expectedCollidedPackets_def, twoPacketCollisionApprox_def]
  simp

/-- Collision-induced interference power `z_τ = (1 / M) ∑_{τ' = τ - 2W}^{τ} N_{col,τ'}`
(Section III, Eq. (16)). -/
noncomputable def collisionInterferencePower (M W : ℕ) (N_col : ℤ → ℝ) (τ : ℤ) : ℝ :=
  (1 / (M : ℝ)) * ∑ τ' ∈ Icc (τ - 2 * (W : ℤ)) τ, N_col τ'

lemma collisionInterferencePower_def (M W : ℕ) (N_col : ℤ → ℝ) (τ : ℤ) :
    collisionInterferencePower M W N_col τ =
      (1 / (M : ℝ)) * ∑ τ' ∈ Icc (τ - 2 * (W : ℤ)) τ, N_col τ' := by
  unfold collisionInterferencePower
  rfl

/-- Collision-adjusted active user load `α_{eff,τ} = α - N_{col,τ} / M`, excluding collided
packets from the decodable packet load (Section III, Eq. (19)). -/
noncomputable def collisionAdjustedLoad (M : ℕ) (α N_col_τ : ℝ) : ℝ :=
  α - N_col_τ / (M : ℝ)

lemma collisionAdjustedLoad_def (M : ℕ) (α N_col_τ : ℝ) :
    collisionAdjustedLoad M α N_col_τ = α - N_col_τ / (M : ℝ) := by
  unfold collisionAdjustedLoad
  rfl

/-- Load conservation identity (Section III, lines 605–609): the collision-adjusted load plus the
normalized collided load `N_{col,τ} / M` equals the total normalized load `α`. -/
@[simp]
theorem collisionAdjustedLoad_add_collided_load (M : ℕ) (α N_col_τ : ℝ) :
    collisionAdjustedLoad M α N_col_τ + N_col_τ / (M : ℝ) = α := by
  rw [collisionAdjustedLoad_def]
  ring

/-! ### 6. Nearest-Integer Segment Partition and Tables I–II Benchmarks (Section III) -/

/-- For `W = 5` (`2W + 1 = 11` segments per packet, Section III, line 569):
`n_τ = ⌊10000 / 11⌉ = 909` (Table I) and `n_τ = ⌊30000 / 11⌉ = 2727` (Table II). -/
theorem table_segment_lengths_W_eq_five :
    2 * 5 + 1 = 11 ∧ nearestIntDiv 10000 11 = 909 ∧ nearestIntDiv 30000 11 = 2727 := by
  decide

/-- Verification of the rounded per-segment user counts `L_τ = ⌊L / 11⌉` in Table I
(lines 577–579) and Table II (lines 594–596). -/
theorem table_segment_user_counts :
    nearestIntDiv 30 11 = 3 ∧ nearestIntDiv 50 11 = 5 ∧ nearestIntDiv 70 11 = 6 ∧
      nearestIntDiv 80 11 = 7 ∧ nearestIntDiv 90 11 = 8 ∧ nearestIntDiv 100 11 = 9 ∧
      nearestIntDiv 110 11 = 10 ∧ nearestIntDiv 125 11 = 11 ∧ nearestIntDiv 140 11 = 13 ∧
      nearestIntDiv 150 11 = 14 ∧ nearestIntDiv 165 11 = 15 ∧ nearestIntDiv 170 11 = 15 ∧
      nearestIntDiv 180 11 = 16 ∧ nearestIntDiv 200 11 = 18 ∧ nearestIntDiv 280 11 = 25 ∧
      nearestIntDiv 400 11 = 36 ∧ nearestIntDiv 420 11 = 38 ∧ nearestIntDiv 440 11 = 40 ∧
      nearestIntDiv 500 11 = 45 := by
  decide

/-- Falling-factorial reduction for `q = 2` collision probability (`2 ≤ L_τ`). -/
private lemma collisionProbFormula_two_eq (L_τ n_τ : ℕ) (hL : 2 ≤ L_τ) :
    collisionProbFormula L_τ n_τ 2 =
      ((n_τ.descFactorial (L_τ - 1) * L_τ.choose 2 : ℕ) : ℝ) / (n_τ : ℝ) ^ L_τ := by
  rw [collisionProbFormula_def]
  have hsub : L_τ - 2 + 1 = L_τ - 1 := by omega
  rw [hsub, ← Nat.descFactorial_eq_factorial_mul_choose]

/-- Exact symbolic evaluation of the first entry of Table I (`L = 30`, `L_τ = 3`, `n_τ = 909`):
`p_{col:2} = 2724 / 826281 ≈ 0.003297` and `N_{col,τ}^{(2)} = 5448 / 826281 ≈ 0.006593`. -/
theorem tableI_first_entry_exact :
    collisionProbFormula 3 909 2 = 2724 / 826281 ∧
      twoPacketCollisionApprox 3 909 = 5448 / 826281 := by
  have hp : collisionProbFormula 3 909 2 = 2724 / 826281 := by
    rw [collisionProbFormula_two_eq 3 909 (by decide)]
    have hchoose : (3 : ℕ).choose 2 = 3 := by decide
    rw [hchoose]
    norm_num [Nat.descFactorial_succ, Nat.descFactorial_zero]
  refine ⟨hp, ?_⟩
  rw [twoPacketCollisionApprox_def, hp]
  norm_num

/-- Sample verification of Table I (`B_p = 10000`, `n_τ = 909`) at
`L = 30` (`L_τ = 3`) and `L = 50` (`L_τ = 5`): exact rational expressions and decimal bounds. -/
theorem tableI_sample_entries_approx :
    |collisionProbFormula 3 909 2 - 0.003| < 5e-4 ∧
      |twoPacketCollisionApprox 3 909 - 0.006| < 1e-3 ∧
      collisionProbFormula 5 909 2 = 2487139120 / 227580096987 ∧
      |collisionProbFormula 5 909 2 - 0.0109| < 5e-5 ∧
      twoPacketCollisionApprox 5 909 = 4974278240 / 227580096987 ∧
      |twoPacketCollisionApprox 5 909 - 0.0218| < 1e-4 := by
  have hp30 : collisionProbFormula 3 909 2 = 2724 / 826281 := tableI_first_entry_exact.1
  have hn30 : twoPacketCollisionApprox 3 909 = 5448 / 826281 := tableI_first_entry_exact.2
  have hp50 : collisionProbFormula 5 909 2 = 2487139120 / 227580096987 := by
    rw [collisionProbFormula_two_eq 5 909 (by decide)]
    have hchoose : (5 : ℕ).choose 2 = 10 := by decide
    rw [hchoose]
    norm_num [Nat.descFactorial_succ, Nat.descFactorial_zero]
  have hn50 : twoPacketCollisionApprox 5 909 = 4974278240 / 227580096987 := by
    rw [twoPacketCollisionApprox_def, hp50]
    norm_num
  refine ⟨?_, ?_, hp50, ?_, hn50, ?_⟩
  · rw [hp30]; norm_num
  · rw [hn30]; norm_num
  · rw [hp50]; norm_num
  · rw [hn50]; norm_num

/-- Sample verification of Table II (`B_p = 30000`, `n_τ = 2727`) at
`L = 30` (`L_τ = 3`) and `L = 50` (`L_τ = 5`): exact rational expressions and decimal bounds. -/
theorem tableII_sample_entries_approx :
    collisionProbFormula 3 2727 2 = 2726 / 2478843 ∧
      |collisionProbFormula 3 2727 2 - 0.0011| < 5e-5 ∧
      twoPacketCollisionApprox 3 2727 = 5452 / 2478843 ∧
      |twoPacketCollisionApprox 3 2727 - 0.0022| < 5e-5 ∧
      collisionProbFormula 5 2727 2 = 67449418000 / 18433987855947 ∧
      |collisionProbFormula 5 2727 2 - 0.0037| < 5e-5 ∧
      twoPacketCollisionApprox 5 2727 = 134898836000 / 18433987855947 ∧
      |twoPacketCollisionApprox 5 2727 - 0.0073| < 5e-5 := by
  have hp30 : collisionProbFormula 3 2727 2 = 2726 / 2478843 := by
    rw [collisionProbFormula_two_eq 3 2727 (by decide)]
    have hchoose : (3 : ℕ).choose 2 = 3 := by decide
    rw [hchoose]
    norm_num [Nat.descFactorial_succ, Nat.descFactorial_zero]
  have hn30 : twoPacketCollisionApprox 3 2727 = 5452 / 2478843 := by
    rw [twoPacketCollisionApprox_def, hp30]
    norm_num
  have hp50 : collisionProbFormula 5 2727 2 = 67449418000 / 18433987855947 := by
    rw [collisionProbFormula_two_eq 5 2727 (by decide)]
    have hchoose : (5 : ℕ).choose 2 = 10 := by decide
    rw [hchoose]
    norm_num [Nat.descFactorial_succ, Nat.descFactorial_zero]
  have hn50 : twoPacketCollisionApprox 5 2727 = 134898836000 / 18433987855947 := by
    rw [twoPacketCollisionApprox_def, hp50]
    norm_num
  refine ⟨hp30, ?_, hn30, ?_, hp50, ?_, hn50, ?_⟩
  · rw [hp30]; norm_num
  · rw [hn30]; norm_num
  · rw [hp50]; norm_num
  · rw [hn50]; norm_num

end Papers.arxiv_2609_00236
