module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guillermo Alesandroni, Christopher Chin, and Noah Ripke, "Characterizing Steiner systems via
Betti numbers of monomial ideals", arXiv:2609.31783v1 (arXiv:2609.31783v1),
https://arxiv.org/abs/2609.31783v1. Original paper copyright (c) 2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.BlockDesign.TDesign
public import PaperLib.RingTheory.GradedResolution.TaylorResolution

/-!
# Foundational Definitions and Betti Characterizations for Steiner Systems

Foundational combinatorial and commutative-algebraic definitions and cover-free Betti number
characterizations for Guillermo Alesandroni, Christopher Chin, and Noah Ripke, *Characterizing
Steiner systems via Betti numbers of monomial ideals* (`arXiv:2609.31783`).

Given a finite block family `B : Finset (Finset (Fin n))` (and more generally
`B : Finset (Finset V)` where appropriate), we formalize:
1. Steiner systems `S(t, k, n)` (`Papers.arxiv_2609_31783.IsSteinerSystem`) via
   `Finset.IsTDesign t n k 1`, together with block-counting, divisibility, and
   pairwise-intersection properties.
2. Squarefree block ideals (`Papers.arxiv_2609_31783.blockIdeal`), total Betti numbers of
   polynomial quotients (`Papers.arxiv_2609_31783.bettiNumber`), their `ULift` bridge to graded
   total Betti numbers (`TauCeti.polyTotalBetti`), and the set-family cover-freeness equivalence.
3. The total Betti number characterizations of `r`-cover-free monomial ideals and `k`-uniform block
   ideals across all homological degrees `s ≤ r` and in the single top degree `r` when `r + 1 ≤ #B`.
4. Block containment multiplicities (`Papers.arxiv_2609_31783.blockCount`), private, public, and
   uncovered sets and points (`Papers.arxiv_2609_31783.IsPrivate`,
   `Papers.arxiv_2609_31783.IsPublic`, `Papers.arxiv_2609_31783.IsUncovered`,
   `Papers.arxiv_2609_31783.IsPrivatePoint`, `Papers.arxiv_2609_31783.IsPublicPoint`), and the
   unique containing block `Papers.arxiv_2609_31783.privateBlock` of a private set.
5. `s`-shadow designs (`Papers.arxiv_2609_31783.shadowDesign`), `s`-subset-indexed shadow blocks
   (`Papers.arxiv_2609_31783.shadowBlock`, `Papers.arxiv_2609_31783.shadowBlocks`), `s`-shadow
   ideals (`Papers.arxiv_2609_31783.shadowIdeal`), injectivity and cardinality identities,
   cover-freeness invariance, and the total Betti characterizations for `(t - 1)`-shadow ideals.

## Main declarations

* `Papers.arxiv_2609_31783.IsSteinerSystem`,
  `Papers.arxiv_2609_31783.IsSteinerSystem.card_mul_choose`,
  `Papers.arxiv_2609_31783.IsSteinerSystem.card_blocks`,
  `Papers.arxiv_2609_31783.IsSteinerSystem.card_dvd`,
  `Papers.arxiv_2609_31783.IsSteinerSystem.card_inter_lt`: Steiner systems `S(t, k, n)` and
  fundamental counting and intersection properties.
* `Papers.arxiv_2609_31783.blockIdeal`,
  `Papers.arxiv_2609_31783.isSquarefreeMonomialIdeal_blockIdeal`,
  `Papers.arxiv_2609_31783.isMonomialIdeal_blockIdeal`,
  `Papers.arxiv_2609_31783.isHomogeneous_blockIdeal`,
  `Papers.arxiv_2609_31783.card_minimalMonomialFinset_blockIdeal_of_isAntichain`,
  `Papers.arxiv_2609_31783.card_minimalMonomialFinset_blockIdeal`,
  `Papers.arxiv_2609_31783.isCoverFreeMonomialIdeal_blockIdeal_iff`,
  `Papers.arxiv_2609_31783.bettiNumber`,
  `Papers.arxiv_2609_31783.bettiNumber_eq_polyTotalBetti_ulift`: squarefree block ideals and total
  Betti numbers of polynomial quotients.
* `Papers.arxiv_2609_31783.lemma5_forall`, `Papers.arxiv_2609_31783.lemma5_of_le`,
  `Papers.arxiv_2609_31783.lemma5_blockIdeal_forall`,
  `Papers.arxiv_2609_31783.lemma5_blockIdeal_of_le`,
  `Papers.arxiv_2609_31783.bettiNumber_blockIdeal_one`: total Betti characterizations of
  `r`-cover-free monomial ideals and `k`-uniform block ideals.
* `Papers.arxiv_2609_31783.blockCount`, `Papers.arxiv_2609_31783.IsPrivate`,
  `Papers.arxiv_2609_31783.IsPublic`, `Papers.arxiv_2609_31783.IsUncovered`,
  `Papers.arxiv_2609_31783.IsPrivatePoint`, `Papers.arxiv_2609_31783.IsPublicPoint`,
  `Papers.arxiv_2609_31783.isPrivate_iff_existsUnique`,
  `Papers.arxiv_2609_31783.isPublic_iff_exists_two`,
  `Papers.arxiv_2609_31783.isUncovered_iff_forall_not_subset`,
  `Papers.arxiv_2609_31783.exists_mem_ne_of_isPublic`,
  `Papers.arxiv_2609_31783.privateBlock`, `Papers.arxiv_2609_31783.privateBlock_mem`,
  `Papers.arxiv_2609_31783.subset_privateBlock`, `Papers.arxiv_2609_31783.eq_privateBlock`:
  private, public, and uncovered sets and points and unique private-block selection.
* `Papers.arxiv_2609_31783.shadowDesign`, `Papers.arxiv_2609_31783.shadowBlock`,
  `Papers.arxiv_2609_31783.shadowBlocks`, `Papers.arxiv_2609_31783.shadowIdeal`,
  `Papers.arxiv_2609_31783.mem_shadowBlock_iff`, `Papers.arxiv_2609_31783.card_shadowBlock_eq`,
  `Papers.arxiv_2609_31783.shadowBlock_injective_of_le`,
  `Papers.arxiv_2609_31783.card_shadowBlocks_eq`,
  `Papers.arxiv_2609_31783.card_shadowBlocks_of_card_eq`,
  `Papers.arxiv_2609_31783.card_shadowDesign_eq`, `Papers.arxiv_2609_31783.shadowBlocks_card_eq`,
  `Papers.arxiv_2609_31783.shadowDesign_isCoverFree_iff_shadowBlocks`,
  `Papers.arxiv_2609_31783.isCoverFreeMonomialIdeal_shadowIdeal_iff`,
  `Papers.arxiv_2609_31783.lemma5_shadowIdeal_forall`,
  `Papers.arxiv_2609_31783.lemma5_shadowIdeal_of_le`: shadow designs, shadow ideals, and their
  cover-free Betti characterizations.

## Source correspondence

* `main.tex`:
  - Section 1, Steiner system definition and block count (lines 92–96):
    `Papers.arxiv_2609_31783.IsSteinerSystem`, `Papers.arxiv_2609_31783.isSteinerSystem_def`,
    `Papers.arxiv_2609_31783.isSteinerSystem_iff`,
    `Papers.arxiv_2609_31783.IsSteinerSystem.card_mul_choose`,
    `Papers.arxiv_2609_31783.IsSteinerSystem.card_blocks`,
    `Papers.arxiv_2609_31783.IsSteinerSystem.card_dvd`,
    `Papers.arxiv_2609_31783.IsSteinerSystem.card_inter_lt`.
  - Section 1, Betti numbers and `\label{Def 2}`, `\label{Def 3}`, `\label{Def 4}` (lines 135–169):
    `Papers.arxiv_2609_31783.blockIdeal`, `Papers.arxiv_2609_31783.blockIdeal_def`,
    `Papers.arxiv_2609_31783.isSquarefreeMonomialIdeal_blockIdeal`,
    `Papers.arxiv_2609_31783.isMonomialIdeal_blockIdeal`,
    `Papers.arxiv_2609_31783.isHomogeneous_blockIdeal`,
    `Papers.arxiv_2609_31783.card_minimalMonomialFinset_blockIdeal_of_isAntichain`,
    `Papers.arxiv_2609_31783.card_minimalMonomialFinset_blockIdeal`,
    `Papers.arxiv_2609_31783.isCoverFreeMonomialIdeal_blockIdeal_iff`,
    `Papers.arxiv_2609_31783.bettiNumber`, `Papers.arxiv_2609_31783.bettiNumber_def`,
    `Papers.arxiv_2609_31783.bettiNumber_eq_polyTotalBetti_ulift`,
    `Papers.arxiv_2609_31783.bettiNumber_le_choose`.
  - Section 2, `\label{Lemma 5}` (lines 175–184): `Papers.arxiv_2609_31783.lemma5_forall`,
    `Papers.arxiv_2609_31783.lemma5_of_le`, `Papers.arxiv_2609_31783.lemma5_blockIdeal_forall`,
    `Papers.arxiv_2609_31783.lemma5_blockIdeal_of_le`,
    `Papers.arxiv_2609_31783.bettiNumber_blockIdeal_one`.
  - Section 2, `\label{Def ???}` (lines 215–217): `Papers.arxiv_2609_31783.blockCount`,
    `Papers.arxiv_2609_31783.IsPrivate`, `Papers.arxiv_2609_31783.IsPublic`,
    `Papers.arxiv_2609_31783.IsUncovered`, `Papers.arxiv_2609_31783.IsPrivatePoint`,
    `Papers.arxiv_2609_31783.IsPublicPoint`, `Papers.arxiv_2609_31783.isPrivate_iff_existsUnique`,
    `Papers.arxiv_2609_31783.isPublic_iff_exists_two`,
    `Papers.arxiv_2609_31783.isUncovered_iff_forall_not_subset`,
    `Papers.arxiv_2609_31783.exists_mem_ne_of_isPublic`, `Papers.arxiv_2609_31783.privateBlock`,
    `Papers.arxiv_2609_31783.privateBlock_mem`, `Papers.arxiv_2609_31783.subset_privateBlock`,
    `Papers.arxiv_2609_31783.eq_privateBlock`.
  - Section 4, shadow designs and shadow ideals (lines 353–368):
    `Papers.arxiv_2609_31783.shadowDesign`, `Papers.arxiv_2609_31783.shadowBlock`,
    `Papers.arxiv_2609_31783.shadowBlocks`, `Papers.arxiv_2609_31783.shadowIdeal`,
    `Papers.arxiv_2609_31783.mem_shadowBlock_iff`, `Papers.arxiv_2609_31783.card_shadowBlock_eq`,
    `Papers.arxiv_2609_31783.powersetCard_injective_of_le`,
    `Papers.arxiv_2609_31783.shadowBlock_injective_of_le`,
    `Papers.arxiv_2609_31783.card_shadowBlocks_eq`,
    `Papers.arxiv_2609_31783.card_shadowBlocks_of_card_eq`,
    `Papers.arxiv_2609_31783.card_shadowDesign_eq`, `Papers.arxiv_2609_31783.shadowBlocks_card_eq`,
    `Papers.arxiv_2609_31783.shadowDesign_isCoverFree_iff_shadowBlocks`,
    `Papers.arxiv_2609_31783.card_minimalMonomialFinset_shadowIdeal`,
    `Papers.arxiv_2609_31783.isCoverFreeMonomialIdeal_shadowIdeal_iff`,
    `Papers.arxiv_2609_31783.lemma5_shadowIdeal_forall`,
    `Papers.arxiv_2609_31783.lemma5_shadowIdeal_of_le`,
    `Papers.arxiv_2609_31783.bettiNumber_shadowIdeal_one`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2609_31783

/-! ### 1. Steiner systems `S(t, k, n)` -/

section SteinerSystems

/-- A finite family `B` of subsets of `Fin n` is a *Steiner system* `S(t, k, n)` if every block in
`B` has cardinality `k` and every `t`-element subset of `Fin n` is contained in a unique block of
`B`, formulated as `B.IsTDesign t n k 1`. -/
def IsSteinerSystem {n : ℕ} (t k : ℕ) (B : Finset (Finset (Fin n))) : Prop :=
  B.IsTDesign t n k 1

/-- Definitional unfolding of `SteinerBetti.IsSteinerSystem` as `Finset.IsTDesign t n k 1`. -/
theorem isSteinerSystem_def {n : ℕ} (t k : ℕ) (B : Finset (Finset (Fin n))) :
    IsSteinerSystem t k B ↔ B.IsTDesign t n k 1 := Iff.rfl

/-- Explicit characterization of `SteinerBetti.IsSteinerSystem`: every block in `B` has cardinality
`k` and every `t`-element subset `T` of `Fin n` is contained in exactly one block of `B`. -/
@[simp, grind =]
theorem isSteinerSystem_iff {n t k : ℕ} {B : Finset (Finset (Fin n))} :
    IsSteinerSystem t k B ↔
      (∀ b ∈ B, #b = k) ∧ ∀ T : Finset (Fin n), #T = t → #(B.filter (T ⊆ ·)) = 1 := by
  rw [isSteinerSystem_def, Finset.isTDesign_iff, Fintype.card_fin]
  simp

/-- Projection from `SteinerBetti.IsSteinerSystem` to `Finset.IsTDesign t n k 1`. -/
theorem IsSteinerSystem.isTDesign {n t k : ℕ} {B : Finset (Finset (Fin n))}
    (hB : IsSteinerSystem t k B) : B.IsTDesign t n k 1 := hB

/-- Every block of a Steiner system `S(t, k, n)` has cardinality `k`. -/
theorem IsSteinerSystem.card_block {n t k : ℕ} {B : Finset (Finset (Fin n))}
    (hB : IsSteinerSystem t k B) {b : Finset (Fin n)} (hb : b ∈ B) : #b = k :=
  hB.isTDesign.card_block hb

/-- Every `t`-element subset of `Fin n` lies in exactly `1` block of a Steiner system `S(t, k, n)`.
-/
theorem IsSteinerSystem.card_filter_subset_eq {n t k : ℕ} {B : Finset (Finset (Fin n))}
    (hB : IsSteinerSystem t k B) {T : Finset (Fin n)} (hT : #T = t) :
    #(B.filter (T ⊆ ·)) = 1 :=
  hB.isTDesign.card_filter_subset_eq hT

/-- Double-counting identity for a Steiner system `S(t, k, n)`: `#B * k.choose t = n.choose t`. -/
theorem IsSteinerSystem.card_mul_choose {n t k : ℕ} {B : Finset (Finset (Fin n))}
    (hB : IsSteinerSystem t k B) :
    #B * k.choose t = n.choose t := by
  simpa only [one_mul] using hB.isTDesign.card_mul_choose_eq

/-- Block-cardinality formula for a Steiner system `S(t, k, n)` when `t ≤ k`:
`#B = n.choose t / k.choose t`. -/
theorem IsSteinerSystem.card_blocks {n t k : ℕ} {B : Finset (Finset (Fin n))}
    (hB : IsSteinerSystem t k B) (htk : t ≤ k) :
    #B = n.choose t / k.choose t := by
  simpa only [one_mul] using hB.isTDesign.card_blocks_eq htk

/-- Necessary divisibility `k.choose t ∣ n.choose t` for any Steiner system `S(t, k, n)`. -/
theorem IsSteinerSystem.card_dvd {n t k : ℕ} {B : Finset (Finset (Fin n))}
    (hB : IsSteinerSystem t k B) :
    k.choose t ∣ n.choose t :=
  ⟨#B, by rw [← hB.card_mul_choose, mul_comm]⟩

/-- Distinct blocks of a Steiner system `S(t, k, n)` share strictly fewer than `t` points. -/
theorem IsSteinerSystem.card_inter_lt {n t k : ℕ} {B : Finset (Finset (Fin n))}
    (hB : IsSteinerSystem t k B) {m₁ m₂ : Finset (Fin n)}
    (hm₁ : m₁ ∈ B) (hm₂ : m₂ ∈ B) (hne : m₁ ≠ m₂) :
    #(m₁ ∩ m₂) < t := by
  by_contra hge
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (Nat.not_lt.mp hge)
  have h1 : m₁ ∈ B.filter (T ⊆ ·) :=
    Finset.mem_filter.mpr ⟨hm₁, hTsub.trans Finset.inter_subset_left⟩
  have h2 : m₂ ∈ B.filter (T ⊆ ·) :=
    Finset.mem_filter.mpr ⟨hm₂, hTsub.trans Finset.inter_subset_right⟩
  have hlt : 1 < #(B.filter (T ⊆ ·)) := Finset.one_lt_card.mpr ⟨m₁, h1, m₂, h2, hne⟩
  exact hlt.ne' (hB.card_filter_subset_eq hTcard)

end SteinerSystems

/-! ### 2. Block ideals and total Betti numbers -/

section BlockIdeals

/-- The *block ideal* `M_B` of a finite family of subsets `B : Finset (Finset V)` over a
commutative semiring `K`, spanned by the squarefree monomials `∏_{v ∈ b} X_v` for `b ∈ B`. -/
noncomputable def blockIdeal (K : Type*) [CommSemiring K] {V : Type*}
    (B : Finset (Finset V)) : Ideal (MvPolynomial V K) :=
  Ideal.span (MvPolynomial.squarefreeMonomial K '' (B : Set (Finset V)))

/-- Definitional formula for `SteinerBetti.blockIdeal`. -/
theorem blockIdeal_def (K : Type*) [CommSemiring K] {V : Type*} (B : Finset (Finset V)) :
    blockIdeal K B =
      Ideal.span (MvPolynomial.squarefreeMonomial K '' (B : Set (Finset V))) := rfl

/-- Every block ideal `blockIdeal K B` is a squarefree monomial ideal. -/
@[simp]
theorem isSquarefreeMonomialIdeal_blockIdeal (K : Type*) [CommSemiring K] {V : Type*}
    (B : Finset (Finset V)) :
    MvPolynomial.IsSquarefreeMonomialIdeal (blockIdeal K B) := by
  rw [blockIdeal_def]
  exact MvPolynomial.isSquarefreeMonomialIdeal_span_image _

/-- Every block ideal `blockIdeal K B` is a monomial ideal. -/
@[simp]
theorem isMonomialIdeal_blockIdeal (K : Type*) [CommSemiring K] {V : Type*}
    (B : Finset (Finset V)) :
    MvPolynomial.IsMonomialIdeal (blockIdeal K B) :=
  (isSquarefreeMonomialIdeal_blockIdeal K B).isMonomialIdeal

section Homogeneous

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Over a commutative ring `K`, every block ideal `blockIdeal K B` is homogeneous with respect to
`TauCeti.mvPolynomialGrade V K`. -/
theorem isHomogeneous_blockIdeal (K : Type*) [CommRing K] {V : Type*}
    (B : Finset (Finset V)) :
    (blockIdeal K B).IsHomogeneous (TauCeti.mvPolynomialGrade V K) :=
  TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V K (isMonomialIdeal_blockIdeal K B)

end Homogeneous

/-- Over a nontrivial commutative semiring `K` and finite variable type `V`, the minimal monomial
basis of `blockIdeal K B` for a `⊆`-antichain `B` has cardinality `#B`. -/
theorem card_minimalMonomialFinset_blockIdeal_of_isAntichain
    {V K : Type*} [Finite V] [CommSemiring K] [Nontrivial K]
    {B : Finset (Finset V)} (hB : IsAntichain (· ⊆ ·) (B : Set (Finset V))) :
    #(MvPolynomial.minimalMonomialFinset (blockIdeal K B)) = #B := by
  rw [blockIdeal_def]
  exact MvPolynomial.card_minimalMonomialFinset_span_squarefreeMonomial_of_isAntichain B hB

/-- Over a nontrivial commutative semiring `K` and finite variable type `V`, the minimal monomial
basis of `blockIdeal K B` for a `k`-uniform family `B` has cardinality `#B`. -/
theorem card_minimalMonomialFinset_blockIdeal
    {V K : Type*} [Finite V] [CommSemiring K] [Nontrivial K] {k : ℕ}
    {B : Finset (Finset V)} (hk : ∀ b ∈ B, #b = k) :
    #(MvPolynomial.minimalMonomialFinset (blockIdeal K B)) = #B :=
  card_minimalMonomialFinset_blockIdeal_of_isAntichain fun b₁ hb₁ b₂ hb₂ hne hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [hk b₁ hb₁, hk b₂ hb₂]))

/-- Over a nontrivial commutative semiring `K` and finite variable type `V`, the block ideal of a
`k`-uniform family `B` is `r`-cover-free if and only if `B` is an `r`-cover-free set family. -/
theorem isCoverFreeMonomialIdeal_blockIdeal_iff
    {V K : Type*} [Finite V] [CommSemiring K] [Nontrivial K] {k r : ℕ}
    {B : Finset (Finset V)} (hk : ∀ b ∈ B, #b = k) :
    MvPolynomial.IsCoverFreeMonomialIdeal r (blockIdeal K B) ↔ B.IsCoverFree r := by
  rw [blockIdeal_def]
  exact MvPolynomial.isCoverFreeMonomialIdeal_span_squarefreeMonomial_iff_of_card_eq r k B hk

/-- Every `k`-uniform block family `B` with `1 ≤ k` is `1`-cover-free. -/
theorem isCoverFree_one_of_card_eq {V : Type*} {k : ℕ} {B : Finset (Finset V)}
    (hk1 : 1 ≤ k) (hk : ∀ b ∈ B, #b = k) :
    B.IsCoverFree 1 := by
  rw [Finset.isCoverFree_one_iff]
  refine ⟨fun b hb ↦ Finset.card_pos.mp (by have := hk b hb; omega),
    fun b₁ hb₁ b₂ hb₂ hne hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (by rw [hk b₁ hb₁, hk b₂ hb₂]))⟩

end BlockIdeals

section BettiNumbers

/-- The `i`-th total Betti number `b_i(S / I)` of the quotient `MvPolynomial V K ⧸ I` over a field
`K`, defined via `TauCeti.mvPolyTotalBetti`. -/
noncomputable def bettiNumber {V : Type*} (K : Type*) [Field K]
    (I : Ideal (MvPolynomial V K)) (i : ℕ) : ℕ :=
  TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) i

/-- Definitional formula for `SteinerBetti.bettiNumber`. -/
theorem bettiNumber_def {V : Type*} (K : Type*) [Field K]
    (I : Ideal (MvPolynomial V K)) (i : ℕ) :
    bettiNumber K I i = TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) i := rfl

/-- Universal binomial upper bound on total Betti numbers of a monomial ideal `I` over a finite
variable type `V`: `bettiNumber K I s ≤ (#(minimalMonomialFinset I)).choose s`. -/
theorem bettiNumber_le_choose {V K : Type*} [Finite V] [Field K]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) (s : ℕ) :
    bettiNumber K I s ≤ (#(MvPolynomial.minimalMonomialFinset I)).choose s := by
  rw [bettiNumber_def]
  exact MvPolynomial.mvPolyTotalBetti_quotient_le_choose hI s

section UliftBridge

universe u

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Universe-lift comparison identifying `bettiNumber K I i` (`V : Type 0`, `K : Type u`) with the
graded total Betti number `TauCeti.polyTotalBetti` of the `ULift`-reindexed homogeneous quotient. -/
theorem bettiNumber_eq_polyTotalBetti_ulift {V : Type 0} {K : Type u} [Field K] [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V K))
    (i : ℕ) :
    bettiNumber K I i =
      TauCeti.polyTotalBetti (TauCeti.quotientIdealObj (ULift.{u} V) K
        (Ideal.map (MvPolynomial.rename (Equiv.ulift.{u} (α := V)).symm).toRingHom I)
        (TauCeti.isHomogeneous_map_rename _ hI)) i := by
  rw [bettiNumber_def]
  exact TauCeti.mvPolyTotalBetti_quotient_eq_polyTotalBetti_ulift I hI i

end UliftBridge

end BettiNumbers

/-! ### 3. Total Betti characterizations of cover-free ideals and block families -/

section Lemma5

private theorem isCoverFree_iff_forall_bettiNumber_blockIdeal
    {V K : Type*} [Finite V] [Field K] {k : ℕ} {B : Finset (Finset V)}
    (hk : ∀ b ∈ B, #b = k) (r : ℕ) :
    B.IsCoverFree r ↔ ∀ s ≤ r, bettiNumber K (blockIdeal K B) s = (#B).choose s := by
  rw [← isCoverFreeMonomialIdeal_blockIdeal_iff (K := K) hk,
    MvPolynomial.isCoverFreeMonomialIdeal_iff_forall_mvPolyTotalBetti_eq
      (isMonomialIdeal_blockIdeal K B) r,
    card_minimalMonomialFinset_blockIdeal (K := K) hk]
  simp_rw [bettiNumber_def]

private theorem isCoverFree_iff_bettiNumber_blockIdeal_of_le
    {V K : Type*} [Finite V] [Field K] {k : ℕ} {B : Finset (Finset V)}
    (hk : ∀ b ∈ B, #b = k) {r : ℕ} (hr : r + 1 ≤ #B) :
    B.IsCoverFree r ↔ bettiNumber K (blockIdeal K B) r = (#B).choose r := by
  have hcard : #(MvPolynomial.minimalMonomialFinset (blockIdeal K B)) = #B :=
    card_minimalMonomialFinset_blockIdeal (K := K) hk
  rw [← isCoverFreeMonomialIdeal_blockIdeal_iff (K := K) hk,
    MvPolynomial.isCoverFreeMonomialIdeal_iff_mvPolyTotalBetti_eq_of_le
      (isMonomialIdeal_blockIdeal K B) (hcard.symm ▸ hr),
    hcard, bettiNumber_def]

/-- All-degrees total Betti characterization of `r`-cover-free monomial ideals in
`MvPolynomial (Fin n) K`: `I` is `r`-cover-free iff `b_s(S_n / I) = p.choose s` for all `s ≤ r`,
where `p = #(minimalMonomialFinset I)`. -/
theorem lemma5_forall {n : ℕ} {K : Type*} [Field K] {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (r : ℕ) :
    MvPolynomial.IsCoverFreeMonomialIdeal r I ↔
      ∀ s ≤ r, bettiNumber K I s = (#(MvPolynomial.minimalMonomialFinset I)).choose s := by
  simp_rw [bettiNumber_def]
  exact MvPolynomial.isCoverFreeMonomialIdeal_iff_forall_mvPolyTotalBetti_eq hI r

/-- Top-degree total Betti characterization of `r`-cover-free monomial ideals in
`MvPolynomial (Fin n) K` when `r + 1 ≤ #(minimalMonomialFinset I)`: `I` is `r`-cover-free iff
`b_r(S_n / I) = p.choose r`. -/
theorem lemma5_of_le {n : ℕ} {K : Type*} [Field K] {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : MvPolynomial.IsMonomialIdeal I) {r : ℕ}
    (hr : r + 1 ≤ #(MvPolynomial.minimalMonomialFinset I)) :
    MvPolynomial.IsCoverFreeMonomialIdeal r I ↔
      bettiNumber K I r = (#(MvPolynomial.minimalMonomialFinset I)).choose r := by
  rw [bettiNumber_def]
  exact MvPolynomial.isCoverFreeMonomialIdeal_iff_mvPolyTotalBetti_eq_of_le hI hr

/-- All-degrees total Betti characterization of `r`-cover-free `k`-uniform block families on
`Fin n`: `B` is `r`-cover-free iff `b_s(S_n / M_B) = (#B).choose s` for all `s ≤ r`. -/
theorem lemma5_blockIdeal_forall {n k : ℕ} {K : Type*} [Field K]
    {B : Finset (Finset (Fin n))} (hk : ∀ b ∈ B, #b = k) (r : ℕ) :
    B.IsCoverFree r ↔ ∀ s ≤ r, bettiNumber K (blockIdeal K B) s = (#B).choose s :=
  isCoverFree_iff_forall_bettiNumber_blockIdeal hk r

/-- Top-degree total Betti characterization of `r`-cover-free `k`-uniform block families on `Fin n`
when `r + 1 ≤ #B`: `B` is `r`-cover-free iff `b_r(S_n / M_B) = (#B).choose r`. -/
theorem lemma5_blockIdeal_of_le {n k : ℕ} {K : Type*} [Field K]
    {B : Finset (Finset (Fin n))} (hk : ∀ b ∈ B, #b = k) {r : ℕ} (hr : r + 1 ≤ #B) :
    B.IsCoverFree r ↔ bettiNumber K (blockIdeal K B) r = (#B).choose r :=
  isCoverFree_iff_bettiNumber_blockIdeal_of_le hk hr

/-- For any `k`-uniform block family `B` on `Fin n` with `1 ≤ k`, the first total Betti number
`bettiNumber K (blockIdeal K B) 1` equals `#B`. -/
theorem bettiNumber_blockIdeal_one {n k : ℕ} (K : Type*) [Field K]
    {B : Finset (Finset (Fin n))} (hk1 : 1 ≤ k) (hk : ∀ b ∈ B, #b = k) :
    bettiNumber K (blockIdeal K B) 1 = #B := by
  have h := (lemma5_blockIdeal_forall (K := K) hk 1).mp (isCoverFree_one_of_card_eq hk1 hk) 1 le_rfl
  simpa using h

end Lemma5

/-! ### 4. Private, public, and uncovered blocks and points -/

section PrivatePublicUncovered

variable {V : Type*}

/-- The number of blocks in `B` containing a subset `l : Finset V`, denoted `λ(l)` in the paper. -/
noncomputable def blockCount (B : Finset (Finset V)) (l : Finset V) : ℕ := by
  classical exact #(B.filter (l ⊆ ·))

/-- Definitional unfolding of `SteinerBetti.blockCount` without requiring `[DecidableEq V]`. -/
theorem blockCount_def (B : Finset (Finset V)) (l : Finset V) :
    blockCount B l = (by classical exact #(B.filter (l ⊆ ·))) := rfl

/-- Explicit filter-cardinality formula for `SteinerBetti.blockCount` under `[DecidableEq V]`. -/
@[simp, grind =]
theorem blockCount_eq [DecidableEq V] (B : Finset (Finset V)) (l : Finset V) :
    blockCount B l = #(B.filter (l ⊆ ·)) := by
  rw [blockCount_def]
  congr!

/-- A subset `l : Finset V` is *private* in `B` if it is contained in exactly one block of `B`. -/
def IsPrivate (B : Finset (Finset V)) (l : Finset V) : Prop :=
  blockCount B l = 1

/-- Definitional unfolding of `SteinerBetti.IsPrivate`. -/
theorem isPrivate_def (B : Finset (Finset V)) (l : Finset V) :
    IsPrivate B l ↔ blockCount B l = 1 := Iff.rfl

@[simp, grind =]
theorem isPrivate_iff {B : Finset (Finset V)} {l : Finset V} :
    IsPrivate B l ↔ blockCount B l = 1 := Iff.rfl

/-- A subset `l : Finset V` is *public* in `B` if it is contained in at least two blocks of `B`. -/
def IsPublic (B : Finset (Finset V)) (l : Finset V) : Prop :=
  2 ≤ blockCount B l

/-- Definitional unfolding of `SteinerBetti.IsPublic`. -/
theorem isPublic_def (B : Finset (Finset V)) (l : Finset V) :
    IsPublic B l ↔ 2 ≤ blockCount B l := Iff.rfl

@[simp, grind =]
theorem isPublic_iff {B : Finset (Finset V)} {l : Finset V} :
    IsPublic B l ↔ 2 ≤ blockCount B l := Iff.rfl

/-- A subset `l : Finset V` is *uncovered* in `B` if no block of `B` contains `l`. -/
def IsUncovered (B : Finset (Finset V)) (l : Finset V) : Prop :=
  blockCount B l = 0

/-- Definitional unfolding of `SteinerBetti.IsUncovered`. -/
theorem isUncovered_def (B : Finset (Finset V)) (l : Finset V) :
    IsUncovered B l ↔ blockCount B l = 0 := Iff.rfl

@[simp, grind =]
theorem isUncovered_iff {B : Finset (Finset V)} {l : Finset V} :
    IsUncovered B l ↔ blockCount B l = 0 := Iff.rfl

/-- A point `x : V` is a *private point* of `B` if `{x}` is private in `B`. -/
def IsPrivatePoint (B : Finset (Finset V)) (x : V) : Prop :=
  IsPrivate B {x}

/-- Definitional unfolding of `SteinerBetti.IsPrivatePoint` as `IsPrivate B {x}`. -/
theorem isPrivatePoint_def (B : Finset (Finset V)) (x : V) :
    IsPrivatePoint B x ↔ IsPrivate B {x} := Iff.rfl

@[simp, grind =]
theorem isPrivatePoint_iff {B : Finset (Finset V)} {x : V} :
    IsPrivatePoint B x ↔ blockCount B {x} = 1 := Iff.rfl

/-- A point `x : V` is a *public point* of `B` if `{x}` is public in `B`. -/
def IsPublicPoint (B : Finset (Finset V)) (x : V) : Prop :=
  IsPublic B {x}

/-- Definitional unfolding of `SteinerBetti.IsPublicPoint` as `IsPublic B {x}`. -/
theorem isPublicPoint_def (B : Finset (Finset V)) (x : V) :
    IsPublicPoint B x ↔ IsPublic B {x} := Iff.rfl

@[simp, grind =]
theorem isPublicPoint_iff {B : Finset (Finset V)} {x : V} :
    IsPublicPoint B x ↔ 2 ≤ blockCount B {x} := Iff.rfl

/-- `IsPrivate B l` holds if and only if there exists a unique block `m ∈ B` with `l ⊆ m`. -/
theorem isPrivate_iff_existsUnique {B : Finset (Finset V)} {l : Finset V} :
    IsPrivate B l ↔ ∃! m, m ∈ B ∧ l ⊆ m := by
  classical
  rw [isPrivate_def, blockCount_eq, Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    have ha_mem : a ∈ B.filter (l ⊆ ·) := ha ▸ Finset.mem_singleton_self a
    refine ⟨a, Finset.mem_filter.mp ha_mem, fun m hm ↦ ?_⟩
    exact Finset.mem_singleton.mp (ha ▸ Finset.mem_filter.mpr hm)
  · rintro ⟨a, ha, huniq⟩
    refine ⟨a, ?_⟩
    ext m
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨huniq m, fun h ↦ h ▸ ha⟩

/-- `IsPublic B l` holds if and only if two distinct blocks of `B` both contain `l`. -/
theorem isPublic_iff_exists_two {B : Finset (Finset V)} {l : Finset V} :
    IsPublic B l ↔ ∃ m₁ ∈ B, ∃ m₂ ∈ B, m₁ ≠ m₂ ∧ l ⊆ m₁ ∧ l ⊆ m₂ := by
  classical
  rw [isPublic_def, blockCount_eq,
    show (2 ≤ #(B.filter (l ⊆ ·))) ↔ 1 < #(B.filter (l ⊆ ·)) by omega, Finset.one_lt_card]
  constructor
  · rintro ⟨m₁, hm₁, m₂, hm₂, hne⟩
    obtain ⟨hm₁B, hl₁⟩ := Finset.mem_filter.mp hm₁
    obtain ⟨hm₂B, hl₂⟩ := Finset.mem_filter.mp hm₂
    exact ⟨m₁, hm₁B, m₂, hm₂B, hne, hl₁, hl₂⟩
  · rintro ⟨m₁, hm₁B, m₂, hm₂B, hne, hl₁, hl₂⟩
    exact ⟨m₁, Finset.mem_filter.mpr ⟨hm₁B, hl₁⟩, m₂, Finset.mem_filter.mpr ⟨hm₂B, hl₂⟩, hne⟩

/-- `IsUncovered B l` holds if and only if no block of `B` contains `l`. -/
theorem isUncovered_iff_forall_not_subset {B : Finset (Finset V)} {l : Finset V} :
    IsUncovered B l ↔ ∀ m ∈ B, ¬ l ⊆ m := by
  classical
  rw [isUncovered_def, blockCount_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- If `l` is public in `B`, then for any block `m` there exists `m' ∈ B` distinct from `m`
containing `l`. -/
theorem exists_mem_ne_of_isPublic {B : Finset (Finset V)} {l : Finset V}
    (hpub : IsPublic B l) (m : Finset V) :
    ∃ m' ∈ B, m' ≠ m ∧ l ⊆ m' := by
  obtain ⟨m₁, hm₁B, m₂, hm₂B, hne, hl₁, hl₂⟩ := isPublic_iff_exists_two.mp hpub
  by_cases hm₁ : m₁ = m
  · exact ⟨m₂, hm₂B, hm₁ ▸ hne.symm, hl₂⟩
  · exact ⟨m₁, hm₁B, hm₁, hl₁⟩

/-- Any subset `l ⊆ m` of a block `m ∈ B` that is not private in `B` is public in `B`. -/
theorem isPublic_of_mem_of_not_isPrivate {B : Finset (Finset V)} {m l : Finset V}
    (hm : m ∈ B) (hlm : l ⊆ m) (hnot : ¬ IsPrivate B l) :
    IsPublic B l := by
  classical
  rw [isPrivate_def, blockCount_eq] at hnot
  rw [isPublic_def, blockCount_eq]
  have hpos : 0 < #(B.filter (l ⊆ ·)) :=
    Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, hlm⟩⟩
  omega

/-- Any element `x ∈ m` of a block `m ∈ B` that is not a private point of `B` is a public point of
`B`. -/
theorem isPublicPoint_of_mem_of_not_isPrivatePoint {B : Finset (Finset V)} {m : Finset V}
    {x : V} (hm : m ∈ B) (hx : x ∈ m) (hnot : ¬ IsPrivatePoint B x) :
    IsPublicPoint B x :=
  isPublic_of_mem_of_not_isPrivate hm (Finset.singleton_subset_iff.mpr hx) hnot

/-- If `x` is a public point of `B`, then for any `m` there exists `m' ∈ B` with `m' ≠ m` and
`x ∈ m'`. -/
theorem exists_mem_ne_of_isPublicPoint {B : Finset (Finset V)} {x : V}
    (hpub : IsPublicPoint B x) (m : Finset V) :
    ∃ m' ∈ B, m' ≠ m ∧ x ∈ m' := by
  obtain ⟨m', hm'B, hne, hsub⟩ := exists_mem_ne_of_isPublic hpub m
  exact ⟨m', hm'B, hne, Finset.singleton_subset_iff.mp hsub⟩

/-- For a private subset `e` of `B` (`IsPrivate B e`), the unique block `m ∈ B` containing `e`. -/
noncomputable def privateBlock {B : Finset (Finset V)} {e : Finset V}
    (he : IsPrivate B e) : Finset V :=
  (isPrivate_iff_existsUnique.mp he).choose

/-- The selected block `privateBlock he` belongs to `B`. -/
theorem privateBlock_mem {B : Finset (Finset V)} {e : Finset V} (he : IsPrivate B e) :
    privateBlock he ∈ B :=
  (isPrivate_iff_existsUnique.mp he).choose_spec.1.1

/-- The private subset `e` is contained in `privateBlock he`. -/
theorem subset_privateBlock {B : Finset (Finset V)} {e : Finset V} (he : IsPrivate B e) :
    e ⊆ privateBlock he :=
  (isPrivate_iff_existsUnique.mp he).choose_spec.1.2

/-- Uniqueness of `privateBlock he`: any block `m ∈ B` containing `e` equals `privateBlock he`. -/
theorem eq_privateBlock {B : Finset (Finset V)} {e m : Finset V}
    (he : IsPrivate B e) (hm : m ∈ B) (hem : e ⊆ m) :
    m = privateBlock he :=
  (isPrivate_iff_existsUnique.mp he).choose_spec.2 m ⟨hm, hem⟩

end PrivatePublicUncovered

/-! ### 5. Shadow designs and shadow ideals -/

section ShadowDesigns

variable {V : Type*}

/-- The *`s`-shadow design* `B^{(s)} = {m.powersetCard s | m ∈ B}` of a block family `B`. -/
noncomputable def shadowDesign (s : ℕ) (B : Finset (Finset V)) :
    Finset (Finset (Finset V)) := by
  classical exact B.image (fun m ↦ m.powersetCard s)

/-- Definitional unfolding of `SteinerBetti.shadowDesign` without requiring `[DecidableEq V]`. -/
theorem shadowDesign_def (s : ℕ) (B : Finset (Finset V)) :
    shadowDesign s B = (by classical exact B.image (fun m ↦ m.powersetCard s)) := rfl

/-- Explicit `Finset.image` formula for `SteinerBetti.shadowDesign` under `[DecidableEq V]`. -/
@[simp, grind =]
theorem shadowDesign_eq [DecidableEq V] (s : ℕ) (B : Finset (Finset V)) :
    shadowDesign s B = B.image (fun m ↦ m.powersetCard s) := by
  rw [shadowDesign_def]
  congr!

/-- Membership criterion for `SteinerBetti.shadowDesign` without requiring `[DecidableEq V]`. -/
theorem mem_shadowDesign_iff {s : ℕ} {B : Finset (Finset V)} {X : Finset (Finset V)} :
    X ∈ shadowDesign s B ↔ ∃ m ∈ B, m.powersetCard s = X := by
  classical
  rw [shadowDesign_eq, Finset.mem_image]

/-- For every `m ∈ B`, `m.powersetCard s` belongs to `shadowDesign s B`. -/
theorem powersetCard_mem_shadowDesign (s : ℕ) {B : Finset (Finset V)} {m : Finset V}
    (hm : m ∈ B) :
    m.powersetCard s ∈ shadowDesign s B :=
  mem_shadowDesign_iff.mpr ⟨m, hm, rfl⟩

/-- The `s`-shadow of a single block `m : Finset V` viewed as a finite subset of the `s`-subset
carrier `{S : Finset V // #S = s}`. -/
def shadowBlock (s : ℕ) (m : Finset V) : Finset {S : Finset V // #S = s} :=
  (m.powersetCard s).attach.map
    ⟨fun T : {T : Finset V // T ∈ m.powersetCard s} ↦ ⟨T.1, (Finset.mem_powersetCard.mp T.2).2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : {S : Finset V // #S = s} ↦ x.1) h)⟩

/-- Definitional formula for `SteinerBetti.shadowBlock`. -/
theorem shadowBlock_def (s : ℕ) (m : Finset V) :
    shadowBlock s m =
      (m.powersetCard s).attach.map
        ⟨fun T : {T : Finset V // T ∈ m.powersetCard s} ↦
            ⟨T.1, (Finset.mem_powersetCard.mp T.2).2⟩,
          fun _ _ h ↦ Subtype.ext (congrArg (fun x : {S : Finset V // #S = s} ↦ x.1) h)⟩ := rfl

/-- An `s`-subset `S : {S : Finset V // #S = s}` belongs to `shadowBlock s m` iff `S.1 ⊆ m`. -/
@[simp, grind =]
theorem mem_shadowBlock_iff {s : ℕ} {m : Finset V} {S : {S : Finset V // #S = s}} :
    S ∈ shadowBlock s m ↔ S.1 ⊆ m := by
  rw [shadowBlock_def, Finset.mem_map]
  refine ⟨?_, fun hsub ↦ ⟨⟨S.1, Finset.mem_powersetCard.mpr ⟨hsub, S.2⟩⟩,
    Finset.mem_attach _ _, Subtype.ext rfl⟩⟩
  rintro ⟨⟨T, hT⟩, _, hST⟩
  have hEq : T = S.1 := congrArg Subtype.val hST
  exact hEq ▸ (Finset.mem_powersetCard.mp hT).1

/-- The cardinality of `shadowBlock s m` is `(#m).choose s`. -/
@[simp, grind =]
theorem card_shadowBlock_eq (s : ℕ) (m : Finset V) :
    #(shadowBlock s m) = (#m).choose s := by
  rw [shadowBlock_def, Finset.card_map, Finset.card_attach, Finset.card_powersetCard]

/-- Mapping `shadowBlock s m` along `Function.Embedding.subtype` recovers `m.powersetCard s`. -/
theorem map_subtype_shadowBlock (s : ℕ) (m : Finset V) :
    (shadowBlock s m).map (Function.Embedding.subtype _) = m.powersetCard s := by
  ext T
  rw [Finset.mem_map, Finset.mem_powersetCard]
  refine ⟨?_, fun ⟨hTm, hTcard⟩ ↦ ⟨⟨T, hTcard⟩, mem_shadowBlock_iff.mpr hTm, rfl⟩⟩
  rintro ⟨⟨S, hScard⟩, hSm, rfl⟩
  exact ⟨mem_shadowBlock_iff.mp hSm, hScard⟩

private theorem subset_of_powersetCard_subset {s : ℕ} {m₁ m₂ : Finset V}
    (hs : 1 ≤ s) (hm₁ : s ≤ #m₁) (hsub : m₁.powersetCard s ⊆ m₂.powersetCard s) :
    m₁ ⊆ m₂ := by
  classical
  intro x hx
  have hcard_erase : s - 1 ≤ #(m₁.erase x) := by
    rw [Finset.card_erase_of_mem hx]
    omega
  obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := Finset.exists_subset_card_eq hcard_erase
  have hx_not : x ∉ T₀ := fun hxT ↦ Finset.notMem_erase x m₁ (hT₀_sub hxT)
  have hmem₁ : insert x T₀ ∈ m₁.powersetCard s := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.insert_subset_iff.mpr ⟨hx, hT₀_sub.trans (Finset.erase_subset x m₁)⟩, ?_⟩
    rw [Finset.card_insert_of_notMem hx_not, hT₀_card]
    omega
  exact (Finset.mem_powersetCard.mp (hsub hmem₁)).1 (Finset.mem_insert_self x T₀)

/-- For `1 ≤ s`, `s`-element powersets uniquely determine finite sets of cardinality at least `s`:
if `s ≤ #m₁`, `s ≤ #m₂`, and `m₁.powersetCard s = m₂.powersetCard s`, then `m₁ = m₂`. -/
theorem powersetCard_injective_of_le {s : ℕ} {m₁ m₂ : Finset V}
    (hs : 1 ≤ s) (hm₁ : s ≤ #m₁) (hm₂ : s ≤ #m₂)
    (heq : m₁.powersetCard s = m₂.powersetCard s) :
    m₁ = m₂ :=
  Finset.Subset.antisymm
    (subset_of_powersetCard_subset hs hm₁ heq.subset)
    (subset_of_powersetCard_subset hs hm₂ heq.symm.subset)

/-- Injectivity of `shadowBlock s` on blocks of cardinality at least `s` when `1 ≤ s`. -/
theorem shadowBlock_injective_of_le {s : ℕ} {m₁ m₂ : Finset V}
    (hs : 1 ≤ s) (hm₁ : s ≤ #m₁) (hm₂ : s ≤ #m₂)
    (heq : shadowBlock s m₁ = shadowBlock s m₂) :
    m₁ = m₂ := by
  apply powersetCard_injective_of_le hs hm₁ hm₂
  rw [← map_subtype_shadowBlock, ← map_subtype_shadowBlock, heq]

/-- The family of `s`-shadow blocks `{shadowBlock s m | m ∈ B}` on the carrier
`{S : Finset V // #S = s}`. -/
noncomputable def shadowBlocks (s : ℕ) (B : Finset (Finset V)) :
    Finset (Finset {S : Finset V // #S = s}) := by
  classical exact B.image (shadowBlock s)

/-- Definitional unfolding of `SteinerBetti.shadowBlocks` without requiring `[DecidableEq V]`. -/
theorem shadowBlocks_def (s : ℕ) (B : Finset (Finset V)) :
    shadowBlocks s B = (by classical exact B.image (shadowBlock s)) := rfl

/-- Explicit `Finset.image` formula for `SteinerBetti.shadowBlocks` under `[DecidableEq V]`. -/
@[simp, grind =]
theorem shadowBlocks_eq [DecidableEq V] (s : ℕ) (B : Finset (Finset V)) :
    shadowBlocks s B = B.image (shadowBlock s) := by
  rw [shadowBlocks_def]
  congr!

/-- Mapping `shadowBlocks s B` along `Function.Embedding.subtype` recovers `shadowDesign s B`. -/
theorem map_subtype_shadowBlocks (s : ℕ) (B : Finset (Finset V)) :
    (shadowBlocks s B).map (Finset.mapEmbedding (Function.Embedding.subtype _)).toEmbedding =
      shadowDesign s B := by
  classical
  ext X
  simp only [shadowBlocks_eq, shadowDesign_eq, Finset.mem_map, Finset.mem_image,
    RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
  refine ⟨?_, fun ⟨m, hm, hmX⟩ ↦ ⟨shadowBlock s m, ⟨m, hm, rfl⟩,
    (map_subtype_shadowBlock s m).trans hmX⟩⟩
  rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
  exact ⟨m, hm, (map_subtype_shadowBlock s m).symm⟩

/-- When `1 ≤ s` and every block `m ∈ B` satisfies `s ≤ #m`, `#(shadowBlocks s B) = #B`. -/
theorem card_shadowBlocks_eq {s : ℕ} {B : Finset (Finset V)}
    (hs : 1 ≤ s) (hB : ∀ m ∈ B, s ≤ #m) :
    #(shadowBlocks s B) = #B := by
  classical
  rw [shadowBlocks_eq]
  exact Finset.card_image_of_injOn fun m₁ hm₁ m₂ hm₂ heq ↦
    shadowBlock_injective_of_le hs (hB m₁ hm₁) (hB m₂ hm₂) heq

/-- For a `k`-uniform family `B` with `1 ≤ s` and `s ≤ k`, `#(shadowBlocks s B) = #B`. -/
theorem card_shadowBlocks_of_card_eq {s k : ℕ} {B : Finset (Finset V)}
    (hs : 1 ≤ s) (hsk : s ≤ k) (hk : ∀ m ∈ B, #m = k) :
    #(shadowBlocks s B) = #B :=
  card_shadowBlocks_eq hs fun m hm ↦ (hk m hm) ▸ hsk

/-- When `1 ≤ s` and every block `m ∈ B` satisfies `s ≤ #m`, `#(shadowDesign s B) = #B`. -/
theorem card_shadowDesign_eq {s : ℕ} {B : Finset (Finset V)}
    (hs : 1 ≤ s) (hB : ∀ m ∈ B, s ≤ #m) :
    #(shadowDesign s B) = #B := by
  rw [← map_subtype_shadowBlocks, Finset.card_map]
  exact card_shadowBlocks_eq hs hB

/-- Every member of `shadowBlocks s B` for a `k`-uniform family `B` has cardinality `k.choose s`.
-/
theorem shadowBlocks_card_eq {s k : ℕ} {B : Finset (Finset V)} (hk : ∀ m ∈ B, #m = k) :
    ∀ β ∈ shadowBlocks s B, #β = k.choose s := by
  classical
  intro β hβ
  rw [shadowBlocks_eq, Finset.mem_image] at hβ
  obtain ⟨m, hm, rfl⟩ := hβ
  rw [card_shadowBlock_eq, hk m hm]

/-- `shadowDesign s B` is `r`-cover-free if and only if `shadowBlocks s B` is `r`-cover-free. -/
theorem shadowDesign_isCoverFree_iff_shadowBlocks {s r : ℕ} {B : Finset (Finset V)} :
    (shadowDesign s B).IsCoverFree r ↔ (shadowBlocks s B).IsCoverFree r := by
  rw [← map_subtype_shadowBlocks s B]
  exact Finset.isCoverFree_map_embedding_iff (Function.Embedding.subtype _)

end ShadowDesigns

section ShadowIdeals

/-- The *`s`-shadow ideal* `M_B^{(s)}` of a block family `B` over `K`, defined as the block ideal
of `shadowBlocks s B` in `MvPolynomial {S : Finset V // #S = s} K`. -/
noncomputable def shadowIdeal (K : Type*) [CommSemiring K] {V : Type*} (s : ℕ)
    (B : Finset (Finset V)) : Ideal (MvPolynomial {S : Finset V // #S = s} K) :=
  blockIdeal K (shadowBlocks s B)

/-- Definitional formula for `SteinerBetti.shadowIdeal`. -/
theorem shadowIdeal_def (K : Type*) [CommSemiring K] {V : Type*} (s : ℕ)
    (B : Finset (Finset V)) :
    shadowIdeal K s B = blockIdeal K (shadowBlocks s B) := rfl

/-- Every shadow ideal `shadowIdeal K s B` is a squarefree monomial ideal. -/
@[simp]
theorem isSquarefreeMonomialIdeal_shadowIdeal (K : Type*) [CommSemiring K] {V : Type*} (s : ℕ)
    (B : Finset (Finset V)) :
    MvPolynomial.IsSquarefreeMonomialIdeal (shadowIdeal K s B) :=
  isSquarefreeMonomialIdeal_blockIdeal K (shadowBlocks s B)

/-- Every shadow ideal `shadowIdeal K s B` is a monomial ideal. -/
@[simp]
theorem isMonomialIdeal_shadowIdeal (K : Type*) [CommSemiring K] {V : Type*} (s : ℕ)
    (B : Finset (Finset V)) :
    MvPolynomial.IsMonomialIdeal (shadowIdeal K s B) :=
  isMonomialIdeal_blockIdeal K (shadowBlocks s B)

section HomogeneousShadow

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Over a commutative ring `K`, every shadow ideal `shadowIdeal K s B` is homogeneous with respect
to `TauCeti.mvPolynomialGrade {S : Finset V // #S = s} K`. -/
theorem isHomogeneous_shadowIdeal (K : Type*) [CommRing K] {V : Type*} (s : ℕ)
    (B : Finset (Finset V)) :
    (shadowIdeal K s B).IsHomogeneous (TauCeti.mvPolynomialGrade {S : Finset V // #S = s} K) :=
  isHomogeneous_blockIdeal K (shadowBlocks s B)

end HomogeneousShadow

/-- Over `[Finite V]` and `[Nontrivial K]`, for a `k`-uniform family `B` with `1 ≤ s` and `s ≤ k`,
the minimal monomial basis of `shadowIdeal K s B` has cardinality `#B`. -/
theorem card_minimalMonomialFinset_shadowIdeal
    {V K : Type*} [Finite V] [CommSemiring K] [Nontrivial K] {s k : ℕ}
    {B : Finset (Finset V)} (hs : 1 ≤ s) (hsk : s ≤ k) (hk : ∀ m ∈ B, #m = k) :
    #(MvPolynomial.minimalMonomialFinset (shadowIdeal K s B)) = #B := by
  rw [shadowIdeal_def, card_minimalMonomialFinset_blockIdeal (shadowBlocks_card_eq hk),
    card_shadowBlocks_of_card_eq hs hsk hk]

/-- Over `[Finite V]` and `[Nontrivial K]`, for any `k`-uniform family `B`, `shadowIdeal K s B` is
`r`-cover-free as a monomial ideal if and only if `shadowDesign s B` is `r`-cover-free. -/
theorem isCoverFreeMonomialIdeal_shadowIdeal_iff
    {V K : Type*} [Finite V] [CommSemiring K] [Nontrivial K] {s k r : ℕ}
    {B : Finset (Finset V)} (hk : ∀ m ∈ B, #m = k) :
    MvPolynomial.IsCoverFreeMonomialIdeal r (shadowIdeal K s B) ↔
      (shadowDesign s B).IsCoverFree r := by
  rw [shadowIdeal_def, isCoverFreeMonomialIdeal_blockIdeal_iff (shadowBlocks_card_eq hk),
    shadowDesign_isCoverFree_iff_shadowBlocks]

end ShadowIdeals

section ShadowLemma5

/-- All-degrees total Betti characterization of `(t - 1)`-shadow ideals for `k`-uniform block
families `B` on `Fin n` (`2 ≤ t ≤ k`): `shadowDesign (t - 1) B` is `r`-cover-free iff
`bettiNumber K (shadowIdeal K (t - 1) B) i = (#B).choose i` for all `i ≤ r`. -/
theorem lemma5_shadowIdeal_forall {n t k : ℕ} {K : Type*} [Field K]
    {B : Finset (Finset (Fin n))} (ht : 2 ≤ t) (htk : t ≤ k) (hk : ∀ m ∈ B, #m = k) (r : ℕ) :
    (shadowDesign (t - 1) B).IsCoverFree r ↔
      ∀ i ≤ r, bettiNumber K (shadowIdeal K (t - 1) B) i = (#B).choose i := by
  rw [shadowDesign_isCoverFree_iff_shadowBlocks, shadowIdeal_def,
    isCoverFree_iff_forall_bettiNumber_blockIdeal (K := K) (shadowBlocks_card_eq hk) r,
    card_shadowBlocks_of_card_eq (by omega) (by omega) hk]

/-- Top-degree total Betti characterization of `(t - 1)`-shadow ideals for `k`-uniform block
families `B` on `Fin n` (`2 ≤ t ≤ k`, `r + 1 ≤ #B`): `shadowDesign (t - 1) B` is `r`-cover-free iff
`bettiNumber K (shadowIdeal K (t - 1) B) r = (#B).choose r`. -/
theorem lemma5_shadowIdeal_of_le {n t k : ℕ} {K : Type*} [Field K]
    {B : Finset (Finset (Fin n))} (ht : 2 ≤ t) (htk : t ≤ k) (hk : ∀ m ∈ B, #m = k)
    {r : ℕ} (hr : r + 1 ≤ #B) :
    (shadowDesign (t - 1) B).IsCoverFree r ↔
      bettiNumber K (shadowIdeal K (t - 1) B) r = (#B).choose r := by
  have hcard : #(shadowBlocks (t - 1) B) = #B :=
    card_shadowBlocks_of_card_eq (by omega) (by omega) hk
  rw [shadowDesign_isCoverFree_iff_shadowBlocks, shadowIdeal_def,
    isCoverFree_iff_bettiNumber_blockIdeal_of_le (K := K) (shadowBlocks_card_eq hk)
      (hcard.symm ▸ hr),
    hcard]

/-- For any `k`-uniform block family `B` on `Fin n` with `2 ≤ t ≤ k`, the first total Betti number
`bettiNumber K (shadowIdeal K (t - 1) B) 1` equals `#B`. -/
theorem bettiNumber_shadowIdeal_one {n t k : ℕ} (K : Type*) [Field K]
    {B : Finset (Finset (Fin n))} (ht : 2 ≤ t) (htk : t ≤ k) (hk : ∀ m ∈ B, #m = k) :
    bettiNumber K (shadowIdeal K (t - 1) B) 1 = #B := by
  have hpos : 1 ≤ k.choose (t - 1) := Nat.choose_pos (by omega)
  have hcf : (shadowDesign (t - 1) B).IsCoverFree 1 :=
    shadowDesign_isCoverFree_iff_shadowBlocks.mpr
      (isCoverFree_one_of_card_eq hpos (shadowBlocks_card_eq hk))
  have h := (lemma5_shadowIdeal_forall (K := K) ht htk hk 1).mp hcf 1 le_rfl
  simpa using h

end ShadowLemma5

end Papers.arxiv_2609_31783
