module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Borém Fabris, Nutan Limaye, Srikanth
   Srinivasan, and Amir Yehudayoff, "Multilinear Algebraic Branching Programs and the
   Min-Partition Rank Method", lipics-ccc-2026-22, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2026.22. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions: Balanced-Chain Set Systems, Walks, Fréchet Distance, and Min-Partition Rank

This module defines the combinatorial, probabilistic, and algebraic-rank notions studied in
*Multilinear Algebraic Branching Programs and the Min-Partition Rank Method*
(Fabris, Limaye, Srinivasan, Yehudayoff; LIPIcs CCC 2026, `doi:10.4230/LIPIcs.CCC.2026.22`):

## Main definitions

* **Partitions and balanced-chain set systems** (Definitions 2, 5, 11):
  `signVal`, `partSum`, `IsBalanced`, `balancedPartitions`, `IsMaximalChain`, `HasBalancedChain`,
  `HasBalancedChainReal`, `chainBalanceAt`, `chainBalance`, `IsBalancedChain`, `balancedProb`,
  `IsAvgBalancedChain`, `IsInterval`, `intervalSetSystem`, `permIntervalSetSystem`.
* **Walks, bridges, excursions, and discrete Fréchet distance** (Definitions 16, 20):
  `walk`, `IsBridge`, `IsExcursion`, `longestExcursion`, `walkProb`, `pairWalkProb`,
  `FrechetAlignment`, `alignmentCost`, `frechetDist`.
* **Multilinear polynomials and min-partition rank** (Section 1, Section 5.3):
  `IsMultilinear`, `subsetMonomial`, `coeffMatrix`, `IsFullRank`, `IsAlmostFullRank`.

## Main results

* `card_balancedPartitions_of_even`: `|balancedPartitions X| = C(|X|, |X|/2)`.
* `rank_coeffMatrix_mul_le`, `rank_coeffMatrix_mul_le_of_isBalanced`: Kronecker product rank
  bounds for products of variable-disjoint polynomials across a balanced partition.
-/

public section

namespace Papers.lipics_ccc_2026_22

open Finset

/-! ### 1. Partitions and Balanced-Chain Set Systems (Definitions 2, 5, 11) -/

section Partitions

/-- Map a Boolean partition label to `{-1, 1}`: `true ↦ 1`, `false ↦ -1`. -/
@[expose] def signVal (b : Bool) : ℤ :=
  if b then 1 else -1

@[simp] theorem signVal_true : signVal true = 1 := rfl
@[simp] theorem signVal_false : signVal false = -1 := rfl

theorem signVal_abs (b : Bool) : |signVal b| = 1 := by
  cases b <;> decide

theorem signVal_natAbs (b : Bool) : (signVal b).natAbs = 1 := by
  cases b <;> decide

/-- Discrepancy `f(S) = ∑ x ∈ S, signVal (f x)` of a partition `f : X → Bool` on `S ⊆ X`
(Definition 2). -/
@[expose] def partSum {X : Type*} (f : X → Bool) (S : Finset X) : ℤ :=
  ∑ x ∈ S, signVal (f x)

@[simp] theorem partSum_empty {X : Type*} (f : X → Bool) : partSum f ∅ = 0 := by
  simp [partSum]

theorem partSum_singleton {X : Type*} (f : X → Bool) (x : X) :
    partSum f {x} = signVal (f x) := by
  simp [partSum]

theorem partSum_eq_sum {X : Type*} (f : X → Bool) (S : Finset X) :
    partSum f S = ∑ x ∈ S, signVal (f x) := rfl

theorem partSum_map {X Y : Type*} (f : Y → Bool) (e : X ↪ Y) (S : Finset X) :
    partSum f (S.map e) = partSum (f ∘ e) S :=
  Finset.sum_map S e fun y => signVal (f y)

theorem partSum_pair {X : Type*} [DecidableEq X] (f : X → Bool) {x y : X} (h : x ≠ y) :
    partSum f {x, y} = signVal (f x) + signVal (f y) :=
  Finset.sum_pair h

theorem partSum_union {X : Type*} [DecidableEq X] {f : X → Bool} {S T : Finset X}
    (h : Disjoint S T) : partSum f (S ∪ T) = partSum f S + partSum f T :=
  Finset.sum_union h

theorem partSum_insert {X : Type*} [DecidableEq X] {f : X → Bool} {S : Finset X} {x : X}
    (hx : x ∉ S) : partSum f (insert x S) = signVal (f x) + partSum f S :=
  Finset.sum_insert hx

theorem partSum_eq_two_mul_filter_sub_card {X : Type*} (f : X → Bool) (S : Finset X) :
    partSum f S = 2 * ((S.filter fun x => f x = true).card : ℤ) - (S.card : ℤ) := by
  unfold partSum
  have hsplit :
      ∑ x ∈ S, signVal (f x) =
        ∑ x ∈ S.filter (fun x => f x = true), signVal (f x) +
        ∑ x ∈ S.filter (fun x => ¬ f x = true), signVal (f x) :=
    (Finset.sum_filter_add_sum_filter_not S (fun x => f x = true) _).symm
  rw [hsplit]
  have h1 : ∑ x ∈ S.filter (fun x => f x = true), signVal (f x) =
      ((S.filter (fun x => f x = true)).card : ℤ) := by
    rw [Finset.sum_congr rfl (fun x hx => by
      simp only [mem_filter] at hx; rw [hx.2, signVal_true])]
    simp
  have h2 : ∑ x ∈ S.filter (fun x => ¬ f x = true), signVal (f x) =
      -((S.filter (fun x => ¬ f x = true)).card : ℤ) := by
    rw [Finset.sum_congr rfl (fun x hx => by
      simp only [mem_filter] at hx
      have hf : f x = false := Bool.eq_false_iff.mpr hx.2
      rw [hf, signVal_false])]
    simp
  have hcard : (S.filter (fun x => f x = true)).card +
      (S.filter (fun x => ¬ f x = true)).card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (p := fun x => f x = true)
  rw [h1, h2]
  omega

theorem partSum_abs_le_card {X : Type*} (f : X → Bool) (S : Finset X) :
    (partSum f S).natAbs ≤ S.card := by
  have h := partSum_eq_two_mul_filter_sub_card f S
  have hle : (S.filter fun x => f x = true).card ≤ S.card := Finset.card_filter_le _ _
  omega

/-- A partition `f : X → Bool` is balanced if `f(X) = 0` (Definition 2). -/
@[expose] def IsBalanced {X : Type*} [Fintype X] (f : X → Bool) : Prop :=
  partSum f Finset.univ = 0

instance instDecidablePredIsBalanced {X : Type*} [Fintype X] :
    DecidablePred (IsBalanced (X := X)) :=
  fun _ => inferInstanceAs (Decidable (_ = 0))

theorem isBalanced_iff_partSum_univ {X : Type*} [Fintype X] (f : X → Bool) :
    IsBalanced f ↔ partSum f Finset.univ = 0 := Iff.rfl

theorem isBalanced_of_isEmpty {X : Type*} [Fintype X] [IsEmpty X] (f : X → Bool) :
    IsBalanced f := by
  rw [isBalanced_iff_partSum_univ, Finset.univ_eq_empty, partSum_empty]

theorem isBalanced_iff_card_filter {X : Type*} [Fintype X] (f : X → Bool) :
    IsBalanced f ↔ 2 * (Finset.univ.filter fun x => f x = true).card = Fintype.card X := by
  unfold IsBalanced
  rw [partSum_eq_two_mul_filter_sub_card, Finset.card_univ]
  omega

theorem isBalanced_iff_card_false {X : Type*} [Fintype X] (f : X → Bool) :
    IsBalanced f ↔ 2 * (Finset.univ.filter fun x => f x = false).card = Fintype.card X := by
  rw [isBalanced_iff_card_filter]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset X))
    (p := fun x => f x = true)
  have hne : (Finset.univ.filter fun x : X => ¬ f x = true) =
      (Finset.univ.filter fun x : X => f x = false) := by
    ext x; simp
  rw [hne, Finset.card_univ] at h
  omega

theorem partSum_compl_of_isBalanced {X : Type*} [Fintype X] [DecidableEq X]
    {f : X → Bool} (hf : IsBalanced f) (S : Finset X) :
    partSum f Sᶜ = -partSum f S := by
  have h := partSum_union (f := f) (S := S) (T := Sᶜ) disjoint_compl_right
  rw [Finset.union_compl, hf] at h
  omega

/-- The finite set of all balanced partitions of `X`. -/
@[expose] def balancedPartitions (X : Type*) [Fintype X] [DecidableEq X] : Finset (X → Bool) :=
  Finset.univ.filter IsBalanced

theorem mem_balancedPartitions {X : Type*} [Fintype X] [DecidableEq X] {f : X → Bool} :
    f ∈ balancedPartitions X ↔ IsBalanced f := by
  simp [balancedPartitions]

/-- The number of balanced partitions of an even-sized set `X` is `C(|X|, |X|/2)`. -/
theorem card_balancedPartitions_of_even {X : Type*} [Fintype X] [DecidableEq X]
    (heven : Even (Fintype.card X)) :
    (balancedPartitions X).card = (Fintype.card X).choose (Fintype.card X / 2) := by
  obtain ⟨m, hm⟩ := heven
  have hhalf : Fintype.card X / 2 = m := by omega
  rw [hhalf, ← Finset.card_univ, ← Finset.card_powersetCard m (Finset.univ : Finset X)]
  refine Finset.card_bij
    (fun f _ => Finset.univ.filter fun x => f x = true)
    (fun f hf => ?_)
    (fun f₁ _ f₂ _ h => ?_)
    (fun S hS => ?_)
  · rw [mem_balancedPartitions, isBalanced_iff_card_filter] at hf
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩
  · funext x
    have hx : x ∈ Finset.univ.filter (fun y => f₁ y = true) ↔
        x ∈ Finset.univ.filter (fun y => f₂ y = true) := by rw [h]
    simp only [mem_filter, mem_univ, true_and] at hx
    cases h1 : f₁ x <;> cases h2 : f₂ x <;> simp_all
  · refine ⟨fun x => decide (x ∈ S), ?_, ?_⟩
    · rw [mem_balancedPartitions, isBalanced_iff_card_filter]
      have hcard := (Finset.mem_powersetCard.mp hS).2
      have hfilt : (Finset.univ.filter fun x : X => decide (x ∈ S) = true) = S := by
        ext x; simp
      rw [hfilt, hcard]; omega
    · ext x; simp

theorem balancedPartitions_nonempty_of_even {X : Type*} [Fintype X] [DecidableEq X]
    (heven : Even (Fintype.card X)) :
    (balancedPartitions X).Nonempty := by
  rw [← Finset.card_pos, card_balancedPartitions_of_even heven]
  exact Nat.choose_pos (Nat.div_le_self _ _)

theorem isBalanced_comp_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : Y ≃ X) {f : X → Bool} :
    IsBalanced (f ∘ e) ↔ IsBalanced f := by
  unfold IsBalanced partSum
  rw [show (∑ y : Y, signVal ((f ∘ e) y)) = ∑ x : X, signVal (f x) from
    Fintype.sum_equiv e _ _ (fun _ => rfl)]

/-- A maximal chain `C₀ ⊂ C₁ ⊂ ⋯ ⊂ Cₙ` contained in a set system `𝒳 ⊆ 𝒫(X)` (Definition 2). -/
@[expose] def IsMaximalChain {X : Type*} [Fintype X] (𝒳 : Finset (Finset X))
    (C : Fin (Fintype.card X + 1) → Finset X) : Prop :=
  (∀ i, C i ∈ 𝒳) ∧
  (∀ i, (C i).card = i.val) ∧
  (∀ i j, i ≤ j → C i ⊆ C j)

theorem IsMaximalChain.zero_eq_empty {X : Type*} [Fintype X] {𝒳 : Finset (Finset X)}
    {C : Fin (Fintype.card X + 1) → Finset X} (hC : IsMaximalChain 𝒳 C) :
    C 0 = ∅ :=
  Finset.card_eq_zero.mp (hC.2.1 0)

theorem IsMaximalChain.last_eq_univ {X : Type*} [Fintype X] {𝒳 : Finset (Finset X)}
    {C : Fin (Fintype.card X + 1) → Finset X} (hC : IsMaximalChain 𝒳 C) :
    C (Fin.last (Fintype.card X)) = Finset.univ :=
  Finset.eq_univ_of_card _ (hC.2.1 (Fin.last (Fintype.card X)))

theorem IsMaximalChain.mono {X : Type*} [Fintype X] {𝒳 𝒴 : Finset (Finset X)} (hsub : 𝒳 ⊆ 𝒴)
    {C : Fin (Fintype.card X + 1) → Finset X} (hC : IsMaximalChain 𝒳 C) :
    IsMaximalChain 𝒴 C :=
  ⟨fun i => hsub (hC.1 i), hC.2.1, hC.2.2⟩

/-- `𝒳` contains a maximal chain with natural-number discrepancy at most `k` for `f`. -/
@[expose] def HasBalancedChain {X : Type*} [Fintype X] (𝒳 : Finset (Finset X))
    (f : X → Bool) (k : ℕ) : Prop :=
  ∃ C, IsMaximalChain 𝒳 C ∧ ∀ i, (partSum f (C i)).natAbs ≤ k

/-- `𝒳` contains a maximal chain with real discrepancy at most `k` for `f`. -/
@[expose] def HasBalancedChainReal {X : Type*} [Fintype X] (𝒳 : Finset (Finset X))
    (f : X → Bool) (k : ℝ) : Prop :=
  ∃ C, IsMaximalChain 𝒳 C ∧ ∀ i, |(partSum f (C i) : ℝ)| ≤ k

theorem hasBalancedChainReal_natCast_iff {X : Type*} [Fintype X] {𝒳 : Finset (Finset X)}
    {f : X → Bool} {k : ℕ} :
    HasBalancedChainReal 𝒳 f (k : ℝ) ↔ HasBalancedChain 𝒳 f k := by
  constructor <;> rintro ⟨C, hC, hb⟩ <;> refine ⟨C, hC, fun i => ?_⟩
  · have h := hb i
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at h
    exact_mod_cast h
  · rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hb i

theorem HasBalancedChain.mono_set {X : Type*} [Fintype X] {𝒳 𝒴 : Finset (Finset X)}
    (hsub : 𝒳 ⊆ 𝒴) {f : X → Bool} {k : ℕ} (h : HasBalancedChain 𝒳 f k) :
    HasBalancedChain 𝒴 f k :=
  let ⟨C, hC, hb⟩ := h; ⟨C, hC.mono hsub, hb⟩

theorem HasBalancedChain.mono_bound {X : Type*} [Fintype X] {𝒳 : Finset (Finset X)}
    {f : X → Bool} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : HasBalancedChain 𝒳 f k₁) :
    HasBalancedChain 𝒳 f k₂ :=
  let ⟨C, hC, hb⟩ := h; ⟨C, hC, fun i => (hb i).trans hk⟩

/-- The chain-balance `cbal_𝒳(f) ∈ ℕ∞` of `𝒳` with respect to `f` (Definition 2).
Takes value `⊤` if `𝒳` contains no maximal chains. -/
noncomputable def chainBalanceAt {X : Type*} [Fintype X] (𝒳 : Finset (Finset X))
    (f : X → Bool) : ℕ∞ :=
  ⨅ C : {C // IsMaximalChain 𝒳 C},
    ((Finset.univ.sup fun i => (partSum f (C.1 i)).natAbs : ℕ) : ℕ∞)

theorem chainBalanceAt_le_iff {X : Type*} [Fintype X] {𝒳 : Finset (Finset X)}
    {f : X → Bool} {k : ℕ} :
    chainBalanceAt 𝒳 f ≤ (k : ℕ∞) ↔ HasBalancedChain 𝒳 f k := by
  classical
  unfold chainBalanceAt HasBalancedChain
  constructor
  · intro h
    by_cases hne : Nonempty {C // IsMaximalChain 𝒳 C}
    · have _ : Finite {C // IsMaximalChain 𝒳 C} := inferInstance
      obtain ⟨⟨C, hC⟩, hmin⟩ :=
        exists_eq_ciInf_of_finite (f := fun C : {C // IsMaximalChain 𝒳 C} =>
          ((Finset.univ.sup fun i => (partSum f (C.1 i)).natAbs : ℕ) : ℕ∞))
      rw [← hmin, Nat.cast_le] at h
      exact ⟨C, hC, fun i => (Finset.le_sup (f := fun j => (partSum f (C j)).natAbs)
        (Finset.mem_univ i)).trans h⟩
    · rw [not_nonempty_iff] at hne
      rw [iInf_of_empty] at h
      exact absurd h (not_le_of_gt (WithTop.coe_lt_top k))
  · rintro ⟨C, hC, hb⟩
    refine iInf_le_of_le ⟨C, hC⟩ ?_
    rw [Nat.cast_le]
    exact Finset.sup_le fun i _ => hb i

/-- The worst-case chain-balance `cbal(𝒳) ∈ ℕ∞` of `𝒳` over all balanced partitions
(Definition 2). -/
noncomputable def chainBalance {X : Type*} [Fintype X] (𝒳 : Finset (Finset X)) : ℕ∞ :=
  ⨆ f : {f : X → Bool // IsBalanced f}, chainBalanceAt 𝒳 f.1

/-- `𝒳` is a `k`-balanced-chain set system if `cbal(𝒳) ≤ k` (Definition 2). -/
@[expose] def IsBalancedChain {X : Type*} [Fintype X] (k : ℕ)
    (𝒳 : Finset (Finset X)) : Prop :=
  chainBalance 𝒳 ≤ (k : ℕ∞)

theorem isBalancedChain_iff {X : Type*} [Fintype X] {k : ℕ} {𝒳 : Finset (Finset X)} :
    IsBalancedChain k 𝒳 ↔ ∀ f : X → Bool, IsBalanced f → HasBalancedChain 𝒳 f k := by
  unfold IsBalancedChain chainBalance
  rw [iSup_le_iff]
  constructor
  · intro h f hf
    exact chainBalanceAt_le_iff.mp (h ⟨f, hf⟩)
  · intro h ⟨f, hf⟩
    exact chainBalanceAt_le_iff.mpr (h f hf)

theorem le_chainBalance {X : Type*} [Fintype X] {𝒳 : Finset (Finset X)}
    {f : X → Bool} (hf : IsBalanced f) :
    chainBalanceAt 𝒳 f ≤ chainBalance 𝒳 :=
  le_iSup (fun g : {g : X → Bool // IsBalanced g} => chainBalanceAt 𝒳 g.1) ⟨f, hf⟩

/-- Probability of an event under a uniformly random balanced partition of `X`. -/
noncomputable def balancedProb (X : Type*) [Fintype X] [DecidableEq X]
    (P : (X → Bool) → Prop) : ℝ :=
  ((@Finset.filter _ P (Classical.decPred P) (balancedPartitions X)).card : ℝ) /
    ((balancedPartitions X).card : ℝ)

theorem balancedProb_eq_div {X : Type*} [Fintype X] [DecidableEq X]
    (P : (X → Bool) → Prop) [DecidablePred P] :
    balancedProb X P =
      (((balancedPartitions X).filter P).card : ℝ) / ((balancedPartitions X).card : ℝ) := by
  unfold balancedProb
  congr 3
  ext f
  simp

theorem balancedProb_nonneg {X : Type*} [Fintype X] [DecidableEq X] (P : (X → Bool) → Prop) :
    0 ≤ balancedProb X P := by
  unfold balancedProb; positivity

theorem balancedProb_le_one {X : Type*} [Fintype X] [DecidableEq X] (P : (X → Bool) → Prop) :
    balancedProb X P ≤ 1 := by
  classical
  rw [balancedProb_eq_div]
  rcases eq_or_ne ((balancedPartitions X).card : ℝ) 0 with h0 | hpos
  · rw [h0, div_zero]; norm_num
  · rw [div_le_one (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hpos))]
    exact_mod_cast Finset.card_filter_le _ _

theorem balancedProb_mono {X : Type*} [Fintype X] [DecidableEq X] {P Q : (X → Bool) → Prop}
    (h : ∀ f, IsBalanced f → P f → Q f) :
    balancedProb X P ≤ balancedProb X Q := by
  classical
  rw [balancedProb_eq_div, balancedProb_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun f hf => by
    simp only [mem_filter] at hf ⊢
    exact ⟨hf.1, h f (mem_balancedPartitions.mp hf.1) hf.2⟩

/-- `𝒳` is an `(ε, k)`-balanced-chain set system if a uniformly random balanced partition admits
a `k`-balanced maximal chain in `𝒳` with probability at least `ε` (Definition 5). -/
@[expose] def IsAvgBalancedChain {X : Type*} [Fintype X] [DecidableEq X] (ε k : ℝ)
    (𝒳 : Finset (Finset X)) : Prop :=
  ε ≤ balancedProb X (fun f => HasBalancedChainReal 𝒳 f k)

theorem isAvgBalancedChain_iff {X : Type*} [Fintype X] [DecidableEq X] {ε k : ℝ}
    {𝒳 : Finset (Finset X)} :
    IsAvgBalancedChain ε k 𝒳 ↔ ε ≤ balancedProb X (fun f => HasBalancedChainReal 𝒳 f k) := Iff.rfl

theorem IsBalancedChain.to_isAvgBalancedChain {X : Type*} [Fintype X] [DecidableEq X]
    {k : ℕ} {𝒳 : Finset (Finset X)} (heven : Even (Fintype.card X)) (h : IsBalancedChain k 𝒳) :
    IsAvgBalancedChain 1 (k : ℝ) 𝒳 := by
  classical
  rw [isAvgBalancedChain_iff, balancedProb_eq_div]
  have hne : (balancedPartitions X).Nonempty := balancedPartitions_nonempty_of_even heven
  have hpos : (0 : ℝ) < (balancedPartitions X).card := by exact_mod_cast hne.card_pos
  have hfilt : (balancedPartitions X).filter (fun f => HasBalancedChainReal 𝒳 f k) =
      balancedPartitions X := by
    rw [Finset.filter_eq_self]
    intro f hf
    rw [hasBalancedChainReal_natCast_iff]
    exact isBalancedChain_iff.mp h f (mem_balancedPartitions.mp hf)
  rw [hfilt, div_self hpos.ne']

/-- A subset of `Fin n` is an interval if it has the form `{x | a ≤ x.val ∧ x.val < b}`. -/
@[expose] def IsInterval {n : ℕ} (I : Finset (Fin n)) : Prop :=
  ∃ a b : ℕ, ∀ x : Fin n, x ∈ I ↔ a ≤ x.val ∧ x.val < b

theorem isInterval_empty (n : ℕ) : IsInterval (∅ : Finset (Fin n)) :=
  ⟨0, 0, fun x => by simp⟩

theorem isInterval_univ (n : ℕ) : IsInterval (Finset.univ : Finset (Fin n)) :=
  ⟨0, n, fun x => by simp [x.isLt]⟩

/-- The `m`-interval set system `ℐ_{n, m}` over `Fin n`: unions of at most `m` intervals
(Definition 11). -/
noncomputable def intervalSetSystem (n m : ℕ) : Finset (Finset (Fin n)) :=
  let _ := Classical.decPred fun S : Finset (Fin n) =>
    ∃ (l : ℕ) (I : Fin l → Finset (Fin n)), l ≤ m ∧ (∀ j, IsInterval (I j)) ∧
      S = Finset.univ.biUnion I
  Finset.univ.filter fun S : Finset (Fin n) =>
    ∃ (l : ℕ) (I : Fin l → Finset (Fin n)), l ≤ m ∧ (∀ j, IsInterval (I j)) ∧
      S = Finset.univ.biUnion I

theorem mem_intervalSetSystem {n m : ℕ} {S : Finset (Fin n)} :
    S ∈ intervalSetSystem n m ↔
      ∃ (l : ℕ) (I : Fin l → Finset (Fin n)), l ≤ m ∧ (∀ j, IsInterval (I j)) ∧
        S = Finset.univ.biUnion I := by
  classical
  simp [intervalSetSystem]

theorem mem_intervalSetSystem_one {n : ℕ} {S : Finset (Fin n)} :
    S ∈ intervalSetSystem n 1 ↔ IsInterval S := by
  rw [mem_intervalSetSystem]
  constructor
  · rintro ⟨l, I, hl, hI, rfl⟩
    match l with
    | 0 => simpa using isInterval_empty n
    | 1 =>
      have h : Finset.univ.biUnion I = I 0 := by ext x; simp
      rw [h]; exact hI 0
    | l + 2 => omega
  · intro hS
    exact ⟨1, fun _ => S, le_rfl, fun _ => hS, by ext x; simp⟩

/-- The `π`-interval set system `ℐ_{X, π}` of intervals along a bijection `π : Fin n ≃ X`
(Section 5.4). -/
noncomputable def permIntervalSetSystem {X : Type*} [DecidableEq X] {n : ℕ}
    (π : Fin n ≃ X) : Finset (Finset X) :=
  (intervalSetSystem n 1).image (fun S => S.map π.toEmbedding)

theorem mem_permIntervalSetSystem {X : Type*} [DecidableEq X] {n : ℕ}
    {π : Fin n ≃ X} {S : Finset X} :
    S ∈ permIntervalSetSystem π ↔
      ∃ I : Finset (Fin n), IsInterval I ∧ I.map π.toEmbedding = S := by
  simp [permIntervalSetSystem, mem_intervalSetSystem_one]

end Partitions

/-! ### 2. Walks, Bridges, Excursions, and Discrete Fréchet Distance (Definitions 16, 20) -/

section Walks

/-- The walk `W_f : {0, …, n} → ℤ` associated to `f : Fin n → Bool`, with `W_f(0) = 0` and
`W_f(i) = ∑_{j < i} signVal (f j)` (Definition 16). -/
@[expose] def walk {n : ℕ} (f : Fin n → Bool) (i : Fin (n + 1)) : ℤ :=
  ∑ j : Fin n, if j.val < i.val then signVal (f j) else 0

@[simp] theorem walk_zero {n : ℕ} (f : Fin n → Bool) : walk f 0 = 0 := by
  simp [walk]

theorem walk_eq_sum {n : ℕ} (f : Fin n → Bool) (i : Fin (n + 1)) :
    walk f i = ∑ j : Fin n, if j.val < i.val then signVal (f j) else 0 := rfl

theorem walk_last {n : ℕ} (f : Fin n → Bool) :
    walk f (Fin.last n) = partSum f Finset.univ := by
  unfold walk partSum
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [j.isLt]

theorem walk_succ {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    walk f i.succ = walk f i.castSucc + signVal (f i) := by
  unfold walk
  have h : ∀ j : Fin n,
      (if j.val < i.val + 1 then signVal (f j) else 0) =
      (if j.val < i.val then signVal (f j) else 0) +
      (if j = i then signVal (f j) else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji; simp
    · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      have hiff : j.val < i.val + 1 ↔ j.val < i.val := by omega
      simp [hji, hiff]
  simp only [Fin.val_succ, Fin.val_castSucc]
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib]
  simp

theorem walk_step_abs {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    |walk f i.succ - walk f i.castSucc| = 1 := by
  rw [walk_succ, add_sub_cancel_left]
  exact signVal_abs (f i)

/-- `W_f` is a bridge if `W_f(n) = 0` (Definition 16). -/
@[expose] def IsBridge {n : ℕ} (f : Fin n → Bool) : Prop :=
  walk f (Fin.last n) = 0

theorem isBridge_iff_walk_last {n : ℕ} (f : Fin n → Bool) :
    IsBridge f ↔ walk f (Fin.last n) = 0 := Iff.rfl

theorem isBridge_iff_isBalanced {n : ℕ} (f : Fin n → Bool) :
    IsBridge f ↔ IsBalanced f := by
  rw [IsBridge, walk_last, IsBalanced]

/-- `W_f` is an excursion if it is a bridge with no interior zeros (Definition 16). -/
@[expose] def IsExcursion {n : ℕ} (f : Fin n → Bool) : Prop :=
  IsBridge f ∧ ∀ i : Fin (n + 1), 0 < i.val → i.val < n → walk f i ≠ 0

/-- The length `λ(B)` of the longest excursion (maximum gap between consecutive zeros) in a
walk/bridge `B` (Definition 16). -/
@[expose] def longestExcursion {n : ℕ} (f : Fin n → Bool) : ℕ :=
  Finset.univ.sup fun p : Fin (n + 1) × Fin (n + 1) =>
    if p.1 < p.2 ∧ walk f p.1 = 0 ∧ walk f p.2 = 0 ∧
        ∀ k : Fin (n + 1), p.1 < k → k < p.2 → walk f k ≠ 0
    then p.2.val - p.1.val else 0

theorem longestExcursion_le_iff {n : ℕ} (f : Fin n → Bool) (m : ℕ) :
    longestExcursion f ≤ m ↔
      ∀ a b : Fin (n + 1), a < b → walk f a = 0 → walk f b = 0 →
        (∀ k : Fin (n + 1), a < k → k < b → walk f k ≠ 0) → b.val - a.val ≤ m := by
  unfold longestExcursion
  rw [Finset.sup_le_iff]
  constructor
  · intro h a b hab ha hb hno
    have h1 := h (a, b) (Finset.mem_univ _)
    split_ifs at h1 with hc
    · exact h1
    · exact absurd ⟨hab, ha, hb, hno⟩ hc
  · intro h p _
    split_ifs with hp
    · exact h p.1 p.2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    · exact Nat.zero_le m

theorem longestExcursion_le_len {n : ℕ} (f : Fin n → Bool) :
    longestExcursion f ≤ n := by
  rw [longestExcursion_le_iff]
  intro a b _ _ _ _
  have := b.isLt
  omega

/-- Probability of an event under a uniformly random walk of length `n`. -/
noncomputable def walkProb (n : ℕ) (P : (Fin n → Bool) → Prop) : ℝ :=
  ((@Finset.filter _ P (Classical.decPred P) Finset.univ).card : ℝ) / (2 : ℝ) ^ n

theorem walkProb_eq_div (n : ℕ) (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    walkProb n P = ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ n := by
  unfold walkProb
  congr 3
  ext f
  simp

/-- Probability of an event under two independent random walks of lengths `l` and `r`. -/
noncomputable def pairWalkProb (l r : ℕ) (P : (Fin l → Bool) → (Fin r → Bool) → Prop) : ℝ :=
  ((@Finset.filter _ (fun p : (Fin l → Bool) × (Fin r → Bool) => P p.1 p.2)
    (Classical.decPred _) Finset.univ).card : ℝ) / ((2 : ℝ) ^ l * (2 : ℝ) ^ r)

theorem pairWalkProb_eq_div (l r : ℕ) (P : (Fin l → Bool) → (Fin r → Bool) → Prop)
    [DecidablePred fun p : (Fin l → Bool) × (Fin r → Bool) => P p.1 p.2] :
    pairWalkProb l r P =
      ((Finset.univ.filter fun p : (Fin l → Bool) × (Fin r → Bool) => P p.1 p.2).card : ℝ) /
        ((2 : ℝ) ^ l * (2 : ℝ) ^ r) := by
  unfold pairWalkProb
  congr 3
  ext p
  simp

/-- A valid monotone alignment `(α, β)` of lengths `l` and `r` for the discrete Fréchet distance
(Definition 20). -/
@[ext]
structure FrechetAlignment (l r : ℕ) where
  /-- Time reparametrization of the first sequence. -/
  α : Fin (l + r + 1) → Fin (l + 1)
  /-- Time reparametrization of the second sequence. -/
  β : Fin (l + r + 1) → Fin (r + 1)
  /-- Both reparametrizations start at `0`. -/
  α_zero : α 0 = 0
  /-- Both reparametrizations start at `0`. -/
  β_zero : β 0 = 0
  /-- The first reparametrization ends at `l`. -/
  α_last : α (Fin.last (l + r)) = Fin.last l
  /-- The second reparametrization ends at `r`. -/
  β_last : β (Fin.last (l + r)) = Fin.last r
  /-- At each step, exactly one of `α` or `β` advances by `1`. -/
  step : ∀ t : Fin (l + r),
    (α t.castSucc).val ≤ (α t.succ).val ∧
    (β t.castSucc).val ≤ (β t.succ).val ∧
    (α t.succ).val ≤ (α t.castSucc).val + 1 ∧
    (β t.succ).val ≤ (β t.castSucc).val + 1 ∧
    ((α t.succ).val - (α t.castSucc).val) + ((β t.succ).val - (β t.castSucc).val) = 1

/-- Canonical alignment advancing `α` first, then `β`. -/
def FrechetAlignment.defaultAlign (l r : ℕ) : FrechetAlignment l r where
  α t := ⟨min t.val l, by omega⟩
  β t := ⟨t.val - min t.val l, by omega⟩
  α_zero := by ext; simp
  β_zero := by ext; simp
  α_last := by ext; simp
  β_last := by ext; simp
  step t := by
    have ht := t.isLt
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega

instance instNonemptyFrechetAlignment (l r : ℕ) : Nonempty (FrechetAlignment l r) :=
  ⟨FrechetAlignment.defaultAlign l r⟩

noncomputable instance instFintypeFrechetAlignment (l r : ℕ) : Fintype (FrechetAlignment l r) :=
  Fintype.ofInjective (fun π : FrechetAlignment l r => (π.α, π.β)) fun π₁ π₂ h => by
    ext x
    · exact congrArg (fun p => (p.1 x).val) h
    · exact congrArg (fun p => (p.2 x).val) h

theorem FrechetAlignment.α_mono {l r : ℕ} (π : FrechetAlignment l r) : Monotone π.α := by
  have haux : ∀ k : ℕ, ∀ i j : Fin (l + r + 1), j.val = k → i ≤ j → π.α i ≤ π.α j := by
    intro k
    induction k with
    | zero =>
      intro i j hj hij
      have : i = j := Fin.ext (by omega)
      rw [this]
    | succ k ih =>
      intro i j hj hij
      by_cases hle : i.val ≤ k
      · let j' : Fin (l + r) := ⟨k, by omega⟩
        have hstep := (π.step j').1
        have hj_eq : j = j'.succ := Fin.ext (by simp [j', hj])
        have hi_le : i ≤ j'.castSucc := hle
        exact le_trans (ih i j'.castSucc rfl hi_le) (by simpa [hj_eq] using hstep)
      · have : i = j := Fin.ext (by omega)
        rw [this]
  exact fun i j hij => haux j.val i j rfl hij

theorem FrechetAlignment.β_mono {l r : ℕ} (π : FrechetAlignment l r) : Monotone π.β := by
  have haux : ∀ k : ℕ, ∀ i j : Fin (l + r + 1), j.val = k → i ≤ j → π.β i ≤ π.β j := by
    intro k
    induction k with
    | zero =>
      intro i j hj hij
      have : i = j := Fin.ext (by omega)
      rw [this]
    | succ k ih =>
      intro i j hj hij
      by_cases hle : i.val ≤ k
      · let j' : Fin (l + r) := ⟨k, by omega⟩
        have hstep := (π.step j').2.1
        have hj_eq : j = j'.succ := Fin.ext (by simp [j', hj])
        have hi_le : i ≤ j'.castSucc := hle
        exact le_trans (ih i j'.castSucc rfl hi_le) (by simpa [hj_eq] using hstep)
      · have : i = j := Fin.ext (by omega)
        rw [this]
  exact fun i j hij => haux j.val i j rfl hij

/-- Swapping the two coordinates of a Fréchet alignment. -/
def FrechetAlignment.symm {l r : ℕ} (π : FrechetAlignment l r) : FrechetAlignment r l where
  α t := π.β ⟨t.val, by omega⟩
  β t := π.α ⟨t.val, by omega⟩
  α_zero := by simpa using π.β_zero
  β_zero := by simpa using π.α_zero
  α_last := by
    have : (⟨(Fin.last (r + l)).val, by omega⟩ : Fin (l + r + 1)) = Fin.last (l + r) := by
      ext; simp [add_comm]
    rw [this]; exact π.β_last
  β_last := by
    have : (⟨(Fin.last (r + l)).val, by omega⟩ : Fin (l + r + 1)) = Fin.last (l + r) := by
      ext; simp [add_comm]
    rw [this]; exact π.α_last
  step t := by
    let t' : Fin (l + r) := ⟨t.val, by omega⟩
    have hs := π.step t'
    have h1 : (⟨(t.castSucc).val, by omega⟩ : Fin (l + r + 1)) = t'.castSucc := by ext; rfl
    have h2 : (⟨(t.succ).val, by omega⟩ : Fin (l + r + 1)) = t'.succ := by ext; rfl
    rw [h1, h2]
    omega

/-- Cost `max_t |X(α(t)) - Y(β(t))|` of a Fréchet alignment `(α, β)` (Definition 20). -/
noncomputable def alignmentCost {l r : ℕ} (X : Fin (l + 1) → ℝ) (Y : Fin (r + 1) → ℝ)
    (π : FrechetAlignment l r) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun t => |X (π.α t) - Y (π.β t)|

/-- Discrete Fréchet distance `d_F(X, Y)` between two sequences (Definition 20). -/
noncomputable def frechetDist {l r : ℕ} (X : Fin (l + 1) → ℝ) (Y : Fin (r + 1) → ℝ) : ℝ :=
  (Finset.univ : Finset (FrechetAlignment l r)).inf' Finset.univ_nonempty (alignmentCost X Y)

theorem frechetDist_le_iff {l r : ℕ} {X : Fin (l + 1) → ℝ} {Y : Fin (r + 1) → ℝ} {k : ℝ} :
    frechetDist X Y ≤ k ↔
      ∃ π : FrechetAlignment l r, ∀ t : Fin (l + r + 1), |X (π.α t) - Y (π.β t)| ≤ k := by
  simp [frechetDist, alignmentCost]

theorem frechetDist_lt_iff {l r : ℕ} {X : Fin (l + 1) → ℝ} {Y : Fin (r + 1) → ℝ} {k : ℝ} :
    frechetDist X Y < k ↔
      ∃ π : FrechetAlignment l r, ∀ t : Fin (l + r + 1), |X (π.α t) - Y (π.β t)| < k := by
  simp [frechetDist, alignmentCost]

theorem frechetDist_symm {l r : ℕ} (X : Fin (l + 1) → ℝ) (Y : Fin (r + 1) → ℝ) :
    frechetDist X Y = frechetDist Y X := by
  refine le_antisymm ?_ ?_
  · rw [frechetDist_le_iff]
    obtain ⟨π, hπ⟩ := frechetDist_le_iff.mp (le_refl (frechetDist Y X))
    refine ⟨π.symm, fun t => ?_⟩
    rw [abs_sub_comm]
    exact hπ ⟨t.val, by omega⟩
  · rw [frechetDist_le_iff]
    obtain ⟨π, hπ⟩ := frechetDist_le_iff.mp (le_refl (frechetDist X Y))
    refine ⟨π.symm, fun t => ?_⟩
    rw [abs_sub_comm]
    exact hπ ⟨t.val, by omega⟩

end Walks

/-! ### 3. Multilinear Polynomials and Min-Partition Rank (Section 1, Section 5.3) -/

section MinPartitionRank

open MvPolynomial
open scoped Kronecker

/-- A multivariate polynomial is multilinear if every variable has individual degree at most `1`. -/
@[expose] def IsMultilinear {X F : Type*} [CommSemiring F] (P : MvPolynomial X F) : Prop :=
  ∀ x : X, P.degreeOf x ≤ 1

/-- The multilinear monomial `∏ x ∈ S, X x` as an exponent vector in `X →₀ ℕ`. -/
@[expose] noncomputable def subsetMonomial {X : Type*} (S : Finset X) : X →₀ ℕ :=
  ∑ x ∈ S, Finsupp.single x 1

@[simp] theorem subsetMonomial_empty {X : Type*} : subsetMonomial (∅ : Finset X) = 0 := by
  simp [subsetMonomial]

@[simp] theorem subsetMonomial_singleton {X : Type*} (x : X) :
    subsetMonomial ({x} : Finset X) = Finsupp.single x 1 := by
  simp [subsetMonomial]

theorem subsetMonomial_apply {X : Type*} [DecidableEq X] (S : Finset X) (x : X) :
    subsetMonomial S x = if x ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp [subsetMonomial]
  | @insert a s ha ih =>
    rw [subsetMonomial, Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply,
      ← subsetMonomial, ih]
    by_cases hax : a = x
    · subst hax; simp [ha]
    · simp [hax, Ne.symm hax]

theorem subsetMonomial_union {X : Type*} [DecidableEq X] {S T : Finset X} (h : Disjoint S T) :
    subsetMonomial (S ∪ T) = subsetMonomial S + subsetMonomial T := by
  unfold subsetMonomial
  exact Finset.sum_union h

theorem subsetMonomial_injective {X : Type*} :
    Function.Injective (subsetMonomial (X := X)) := by
  classical
  intro S T h
  ext x
  have hx := congrFun (congrArg DFunLike.coe h) x
  rw [subsetMonomial_apply, subsetMonomial_apply] at hx
  by_cases hS : x ∈ S <;> by_cases hT : x ∈ T <;> simp_all

/-- The partial-derivative / coefficient matrix `M_f(P)` for a partition `f : X → Bool`
(Section 1): rows are multilinear monomials in `Y = {x | f x = true}`, columns are multilinear
monomials in `Z = {x | f x = false}`, and the `(A, B)` entry is the coefficient of `m_A m_B`. -/
noncomputable def coeffMatrix {X F : Type*} [CommSemiring F]
    (f : X → Bool) (P : MvPolynomial X F) :
    Matrix (Finset {x : X // f x = true}) (Finset {x : X // f x = false}) F :=
  Matrix.of fun A B =>
    P.coeff (subsetMonomial (A.map (Function.Embedding.subtype _)) +
      subsetMonomial (B.map (Function.Embedding.subtype _)))

@[simp] theorem coeffMatrix_apply {X F : Type*} [CommSemiring F]
    (f : X → Bool) (P : MvPolynomial X F)
    (A : Finset {x : X // f x = true}) (B : Finset {x : X // f x = false}) :
    coeffMatrix f P A B =
      P.coeff (subsetMonomial (A.map (Function.Embedding.subtype _)) +
        subsetMonomial (B.map (Function.Embedding.subtype _))) := by
  unfold coeffMatrix
  rfl

@[simp] theorem coeffMatrix_zero {X F : Type*} [CommSemiring F] (f : X → Bool) :
    coeffMatrix f (0 : MvPolynomial X F) = 0 := by
  ext A B; simp

theorem coeffMatrix_add {X F : Type*} [CommSemiring F] (f : X → Bool)
    (P Q : MvPolynomial X F) :
    coeffMatrix f (P + Q) = coeffMatrix f P + coeffMatrix f Q := by
  ext A B; simp

theorem coeffMatrix_sum {ι X F : Type*} [CommSemiring F] (f : X → Bool)
    (s : Finset ι) (g : ι → MvPolynomial X F) :
    coeffMatrix f (∑ i ∈ s, g i) = ∑ i ∈ s, coeffMatrix f (g i) := by
  ext A B
  simp [Matrix.sum_apply]

theorem coeffMatrix_smul {X F : Type*} [CommSemiring F] (f : X → Bool) (c : F)
    (P : MvPolynomial X F) :
    coeffMatrix f (c • P) = c • coeffMatrix f P := by
  ext A B; simp

/-- Restricted coefficient matrix on a subset `S ⊆ X` of variables. -/
private noncomputable def coeffMatrixOn {X F : Type*} [CommSemiring F]
    (S : Finset X) (f : X → Bool) (P : MvPolynomial X F) :
    Matrix (Finset {x : X // x ∈ S ∧ f x = true}) (Finset {x : X // x ∈ S ∧ f x = false}) F :=
  Matrix.of fun A B =>
    P.coeff (subsetMonomial (A.map (Function.Embedding.subtype _)) +
      subsetMonomial (B.map (Function.Embedding.subtype _)))

private theorem coeff_eq_zero_of_not_mem_supported {X F : Type*} [CommSemiring F]
    {S : Set X} {P : MvPolynomial X F} (hP : P ∈ MvPolynomial.supported F S)
    {m : X →₀ ℕ} {x : X} (hx : x ∉ S) (hmx : m x ≠ 0) : P.coeff m = 0 := by
  classical
  by_contra hne
  exact hx (MvPolynomial.mem_supported.mp hP (Finset.mem_coe.mpr
    ((MvPolynomial.mem_vars_iff_mem_support x).mpr
      ⟨m, MvPolynomial.mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hmx⟩)))

private theorem coeff_mul_disjoint_supported {X F : Type*} [CommSemiring F]
    {S : Set X} {P Q : MvPolynomial X F}
    (hP : P ∈ MvPolynomial.supported F S)
    (hQ : Q ∈ MvPolynomial.supported F Sᶜ)
    {m₁ m₂ : X →₀ ℕ} (hm₁ : ∀ x, m₁ x ≠ 0 → x ∈ S) (hm₂ : ∀ x, m₂ x ≠ 0 → x ∉ S) :
    (P * Q).coeff (m₁ + m₂) = P.coeff m₁ * Q.coeff m₂ := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  have huniq : ∀ d ∈ P.support, ∀ e ∈ Q.support, d + e = m₁ + m₂ ↔ d = m₁ ∧ e = m₂ := by
    intro d hd e he
    constructor
    · intro heq
      have hdS : ∀ x, d x ≠ 0 → x ∈ S := fun x hdx => by
        by_contra hxS
        exact MvPolynomial.mem_support_iff.mp hd
          (coeff_eq_zero_of_not_mem_supported hP hxS hdx)
      have heS : ∀ x, e x ≠ 0 → x ∉ S := fun x hex hxS =>
        MvPolynomial.mem_support_iff.mp he
          (coeff_eq_zero_of_not_mem_supported hQ (fun h => h hxS) hex)
      have hd1 : d = m₁ := by
        ext x
        have hsum : d x + e x = m₁ x + m₂ x := by
          simpa only [Finsupp.add_apply] using congrArg (fun g : X →₀ ℕ => g x) heq
        by_cases hx : x ∈ S
        · have he0 : e x = 0 := by by_contra h; exact heS x h hx
          have hm20 : m₂ x = 0 := by by_contra h; exact hm₂ x h hx
          omega
        · have hd0 : d x = 0 := by by_contra h; exact hx (hdS x h)
          have hm10 : m₁ x = 0 := by by_contra h; exact hx (hm₁ x h)
          omega
      exact ⟨hd1, add_left_cancel (hd1 ▸ heq)⟩
    · rintro ⟨rfl, rfl⟩; rfl
  calc ∑ d ∈ P.support, ∑ e ∈ Q.support,
        (if d + e = m₁ + m₂ then P.coeff d * Q.coeff e else 0)
      = ∑ d ∈ P.support, ∑ e ∈ Q.support,
          (if d = m₁ ∧ e = m₂ then P.coeff d * Q.coeff e else 0) :=
        Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => by
          rw [if_congr (huniq d hd e he) rfl rfl]
    _ = ∑ d ∈ P.support, if d = m₁ then
          (∑ e ∈ Q.support, if e = m₂ then P.coeff d * Q.coeff e else 0) else 0 :=
        Finset.sum_congr rfl fun d _ => by
          by_cases hd : d = m₁ <;> simp [hd]
    _ = P.coeff m₁ * Q.coeff m₂ := by
        by_cases hm1 : m₁ ∈ P.support
        · rw [Finset.sum_ite_eq']; simp only [hm1, ↓reduceIte]
          by_cases hm2 : m₂ ∈ Q.support
          · rw [Finset.sum_ite_eq']; simp only [hm2, ↓reduceIte]
          · rw [Finset.sum_ite_eq']; simp only [hm2, ↓reduceIte]
            rw [MvPolynomial.notMem_support_iff.mp hm2, mul_zero]
        · rw [Finset.sum_ite_eq']; simp only [hm1, ↓reduceIte]
          rw [MvPolynomial.notMem_support_iff.mp hm1, zero_mul]

/-- **Kronecker product rank bound across a variable split**: if `P` is supported on `S` and `Q`
is supported on `Sᶜ`, then the rank of `M_f(P * Q)` is at most
`2 ^ (min(|Y ∩ S|, |Z ∩ S|) + min(|Y \ S|, |Z \ S|))`. -/
theorem rank_coeffMatrix_mul_le {X F : Type*} [Fintype X] [DecidableEq X] [Field F]
    (f : X → Bool) (S : Finset X) {P Q : MvPolynomial X F}
    (hP : P ∈ MvPolynomial.supported F (S : Set X))
    (hQ : Q ∈ MvPolynomial.supported F ((Sᶜ : Finset X) : Set X)) :
    (coeffMatrix f (P * Q)).rank ≤
      2 ^ (min (S.filter fun x => f x = true).card (S.filter fun x => f x = false).card +
           min (Sᶜ.filter fun x => f x = true).card (Sᶜ.filter fun x => f x = false).card) := by
  classical
  let eRow : Finset {x : X // f x = true} →
      Finset {x : X // x ∈ S ∧ f x = true} × Finset {x : X // x ∈ Sᶜ ∧ f x = true} :=
    fun A =>
      (Finset.univ.filter fun x => (⟨x.1, x.2.2⟩ : {x : X // f x = true}) ∈ A,
       Finset.univ.filter fun x => (⟨x.1, x.2.2⟩ : {x : X // f x = true}) ∈ A)
  let eCol : Finset {x : X // f x = false} →
      Finset {x : X // x ∈ S ∧ f x = false} × Finset {x : X // x ∈ Sᶜ ∧ f x = false} :=
    fun B =>
      (Finset.univ.filter fun x => (⟨x.1, x.2.2⟩ : {x : X // f x = false}) ∈ B,
       Finset.univ.filter fun x => (⟨x.1, x.2.2⟩ : {x : X // f x = false}) ∈ B)
  have hQ' : Q ∈ MvPolynomial.supported F (S : Set X)ᶜ := by
    simpa [Finset.coe_compl] using hQ
  have hsub : coeffMatrix f (P * Q) =
      (coeffMatrixOn S f P ⊗ₖ coeffMatrixOn Sᶜ f Q).submatrix eRow eCol := by
    ext A B
    simp only [coeffMatrix_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      coeffMatrixOn, Matrix.of_apply]
    set mA1 := subsetMonomial ((eRow A).1.map (Function.Embedding.subtype _))
    set mA2 := subsetMonomial ((eRow A).2.map (Function.Embedding.subtype _))
    set mB1 := subsetMonomial ((eCol B).1.map (Function.Embedding.subtype _))
    set mB2 := subsetMonomial ((eCol B).2.map (Function.Embedding.subtype _))
    have hsplit : subsetMonomial (A.map (Function.Embedding.subtype _)) +
        subsetMonomial (B.map (Function.Embedding.subtype _)) = (mA1 + mB1) + (mA2 + mB2) := by
      ext x
      simp only [Finsupp.add_apply, subsetMonomial_apply, Finset.mem_map,
        Function.Embedding.coe_subtype, eRow, eCol, mA1, mA2, mB1, mB2, Finset.mem_filter,
        Finset.mem_univ, true_and]
      by_cases hxS : x ∈ S <;> by_cases hfx : f x = true <;> simp [hxS, hfx]
    rw [hsplit]
    refine coeff_mul_disjoint_supported hP hQ' ?_ ?_
    · intro x hx
      simp only [Finsupp.add_apply, subsetMonomial_apply, mA1, mB1,
        Finset.mem_map, Function.Embedding.coe_subtype] at hx
      by_contra hxS
      have h1 : ¬ ∃ a ∈ (eRow A).1, a.1 = x := by rintro ⟨a, _, rfl⟩; exact hxS a.2.1
      have h2 : ¬ ∃ b ∈ (eCol B).1, b.1 = x := by rintro ⟨b, _, rfl⟩; exact hxS b.2.1
      simp [h1, h2] at hx
    · intro x hx hxS
      simp only [Finsupp.add_apply, subsetMonomial_apply, mA2, mB2,
        Finset.mem_map, Function.Embedding.coe_subtype] at hx
      have h1 : ¬ ∃ a ∈ (eRow A).2, a.1 = x := by
        rintro ⟨a, _, rfl⟩; exact (Finset.mem_compl.mp a.2.1) hxS
      have h2 : ¬ ∃ b ∈ (eCol B).2, b.1 = x := by
        rintro ⟨b, _, rfl⟩; exact (Finset.mem_compl.mp b.2.1) hxS
      simp [h1, h2] at hx
  have hcard : ∀ (T : Finset X) (b : Bool),
      Fintype.card (Finset {x : X // x ∈ T ∧ f x = b}) = 2 ^ (T.filter fun x => f x = b).card := by
    intro T b
    rw [Fintype.card_finset]
    congr 1
    rw [← Fintype.card_coe (T.filter fun x => f x = b)]
    exact Fintype.card_congr
      { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr x.2⟩
        invFun := fun x => ⟨x.1, Finset.mem_filter.mp x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hr1 : (coeffMatrixOn S f P).rank ≤
      2 ^ min (S.filter fun x => f x = true).card (S.filter fun x => f x = false).card := by
    rcases le_total (S.filter fun x => f x = true).card (S.filter fun x => f x = false).card
      with hle | hle
    · rw [min_eq_left hle, ← hcard S true]
      exact Matrix.rank_le_card_height _
    · rw [min_eq_right hle, ← hcard S false]
      exact Matrix.rank_le_card_width _
  have hr2 : (coeffMatrixOn Sᶜ f Q).rank ≤
      2 ^ min (Sᶜ.filter fun x => f x = true).card (Sᶜ.filter fun x => f x = false).card := by
    rcases le_total (Sᶜ.filter fun x => f x = true).card (Sᶜ.filter fun x => f x = false).card
      with hle | hle
    · rw [min_eq_left hle, ← hcard Sᶜ true]
      exact Matrix.rank_le_card_height _
    · rw [min_eq_right hle, ← hcard Sᶜ false]
      exact Matrix.rank_le_card_width _
  calc (coeffMatrix f (P * Q)).rank
      = ((coeffMatrixOn S f P ⊗ₖ coeffMatrixOn Sᶜ f Q).submatrix eRow eCol).rank := by rw [hsub]
    _ ≤ (coeffMatrixOn S f P ⊗ₖ coeffMatrixOn Sᶜ f Q).rank := Matrix.rank_submatrix_le _ _ _
    _ ≤ (coeffMatrixOn S f P).rank * (coeffMatrixOn Sᶜ f Q).rank := Matrix.rank_kronecker_le _ _
    _ ≤ 2 ^ min (S.filter fun x => f x = true).card (S.filter fun x => f x = false).card *
        2 ^ min (Sᶜ.filter fun x => f x = true).card (Sᶜ.filter fun x => f x = false).card :=
          Nat.mul_le_mul hr1 hr2
    _ = _ := (pow_add 2 _ _).symm

/-- For a balanced partition `f` of an even-sized `X`, the exponent in `rank_coeffMatrix_mul_le`
equals `|X| / 2 - |f(S)|`. -/
theorem rank_coeffMatrix_mul_le_of_isBalanced {X F : Type*} [Fintype X] [DecidableEq X] [Field F]
    {f : X → Bool} (hf : IsBalanced f) (S : Finset X) {P Q : MvPolynomial X F}
    (hP : P ∈ MvPolynomial.supported F (S : Set X))
    (hQ : Q ∈ MvPolynomial.supported F ((Sᶜ : Finset X) : Set X)) :
    (coeffMatrix f (P * Q)).rank ≤ 2 ^ (Fintype.card X / 2 - (partSum f S).natAbs) := by
  have hbase := rank_coeffMatrix_mul_le f S hP hQ
  refine hbase.trans_eq ?_
  congr 1
  set a := (S.filter fun x => f x = true).card
  set b := (S.filter fun x => f x = false).card
  set c := (Sᶜ.filter fun x => f x = true).card
  set d := (Sᶜ.filter fun x => f x = false).card
  have hab : a + b = S.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => f x = true)
    have hne : (S.filter fun x => ¬ f x = true) = (S.filter fun x => f x = false) := by
      ext x; simp
    rwa [hne] at h
  have hac : a + c = (Finset.univ.filter fun x : X => f x = true).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_compl_right)]
    congr 1; ext x; by_cases hx : x ∈ S <;> simp [hx]
  have hbd : b + d = (Finset.univ.filter fun x : X => f x = false).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_compl_right)]
    congr 1; ext x; by_cases hx : x ∈ S <;> simp [hx]
  have hbal1 := (isBalanced_iff_card_filter f).mp hf
  have hbal2 := (isBalanced_iff_card_false f).mp hf
  have hps := partSum_eq_two_mul_filter_sub_card f S
  omega

/-- A multilinear polynomial `P ∈ F[X]` is full-rank if `M_f(P)` has rank `2 ^ (|X| / 2)` for
every balanced partition `f` of `X` (Section 1). -/
@[expose] def IsFullRank {X F : Type*} [Fintype X] [Field F]
    (P : MvPolynomial X F) : Prop :=
  IsMultilinear P ∧
    ∀ f : X → Bool, IsBalanced f → (coeffMatrix f P).rank = 2 ^ (Fintype.card X / 2)

/-- A multilinear polynomial `P ∈ F[X]` is `(p, ε)`-almost full-rank if a uniformly random
balanced partition `f` satisfies `rank(M_f(P)) ≥ ε · 2 ^ (|X| / 2)` with probability at least `p`
(Section 5.3). -/
@[expose] def IsAlmostFullRank {X F : Type*} [Fintype X] [DecidableEq X] [Field F]
    (p ε : ℝ) (P : MvPolynomial X F) : Prop :=
  IsMultilinear P ∧
    p ≤ balancedProb X (fun f => ε * (2 : ℝ) ^ (Fintype.card X / 2) ≤ ((coeffMatrix f P).rank : ℝ))

theorem IsFullRank.to_isAlmostFullRank {X F : Type*} [Fintype X] [DecidableEq X] [Field F]
    {P : MvPolynomial X F} (heven : Even (Fintype.card X)) (hP : IsFullRank P) :
    IsAlmostFullRank 1 1 P := by
  classical
  refine ⟨hP.1, ?_⟩
  rw [balancedProb_eq_div]
  have hne : (balancedPartitions X).Nonempty := balancedPartitions_nonempty_of_even heven
  have hpos : (0 : ℝ) < (balancedPartitions X).card := by exact_mod_cast hne.card_pos
  have hfilt : (balancedPartitions X).filter
      (fun f => (1 : ℝ) * (2 : ℝ) ^ (Fintype.card X / 2) ≤ ((coeffMatrix f P).rank : ℝ)) =
      balancedPartitions X := by
    rw [Finset.filter_eq_self]
    intro f hf
    rw [one_mul, hP.2 f (mem_balancedPartitions.mp hf)]
    norm_cast
  rw [hfilt, div_self hpos.ne']

end MinPartitionRank

attribute [nolint defsWithUnderscore]
  signVal partSum IsBalanced instDecidablePredIsBalanced balancedPartitions IsMaximalChain
  HasBalancedChain HasBalancedChainReal chainBalanceAt chainBalance IsBalancedChain balancedProb
  IsAvgBalancedChain IsInterval intervalSetSystem permIntervalSetSystem walk IsBridge IsExcursion
  longestExcursion walkProb pairWalkProb FrechetAlignment.α FrechetAlignment.β
  FrechetAlignment.defaultAlign instFintypeFrechetAlignment FrechetAlignment.symm alignmentCost
  frechetDist IsMultilinear subsetMonomial coeffMatrix IsFullRank IsAlmostFullRank

end Papers.lipics_ccc_2026_22
