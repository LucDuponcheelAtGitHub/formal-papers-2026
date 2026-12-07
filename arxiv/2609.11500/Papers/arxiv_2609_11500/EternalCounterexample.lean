module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Adamczewski, William F. Klostermeyer,
   "A Counterexample to an Eternal Domination Conjecture", arXiv:2609.11500v1,
   https://arxiv.org/abs/2609.11500v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11500.Preliminaries
public import Papers.arxiv_2609_11500.SpectrumAndClique

/-!
# Eternal Domination and Disproof of the Gamma–Theta Conjecture

Formalizes the dominating-triple enumeration, the algebraic proof of eternal domination, and the
disproof of the $\gamma$–$\theta$ Conjecture from the Abstract and Section 3 (`lines 63–65,
160–163, 209–217`) of Tom Adamczewski and William F. Klostermeyer, *"A Counterexample to an Eternal
Domination Conjecture"* (`arXiv:2609.11500v1`), uniformly across all twelve coordinate punctures
`i : Fin 12` of the extended ternary Golay code under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Exact count of dominating sets of size `3` (`1,987,821`, Section 3, line 214)**:
   - A vertex subset `D` fails to dominate `G = bvsComplGraph i` if and only if `D` is contained in
     the open neighborhood `(bvsGraph i).neighborFinset x` of some vertex `x` in `H = bvsGraph i`
     (`Papers.arxiv_2609_11500.bvsComplGraph_not_isDominatingSet_iff`,
     `Papers.arxiv_2609_11500.bvsComplGraph_not_isDominatingSet_triple_iff`).
   - Because `H` is `SRG(243, 22, 1, 2)`, distinct open neighborhoods in `H` share at most `2`
     vertices, making the `243` families `((bvsGraph i).neighborFinset x).powersetCard 3` pairwise
     disjoint
     (`Papers.arxiv_2609_11500.bvsGraph_neighborFinset_powersetCard_three_pairwiseDisjoint`).
   - Subtracting `243 * Nat.choose 22 3 = 374,220` non-dominating triples from
     `Nat.choose 243 3 = 2,362,041` total triples gives `(bvsComplGraph i).dominationCount 3 =
     1,987,821` (`Papers.arxiv_2609_11500.dominationCount_three_bvsComplGraph`).
2. **Algebraic proof that every dominating triple defends every attack (`γ^∞(G) = 3`, lines
   213–217)**:
   - Using minimum-distance coset cancellation (`5 ≤ hammingMinDist`) in the `[11, 6, 5]_3`
     punctured ternary Golay code, any `4`-cycle `(r, w_b, a, w_c)` in `H` with `w_b ≠ w_c`,
     `a ≠ r`, and `¬ H.Adj r a` satisfies `a = r + (w_b - r) + (w_c - r)`
     (`Papers.arxiv_2609_11500.bvsGraph_eq_add_sub_add_sub_of_adj`).
   - Splitting on the number `|D ∩ N_H(r)| ∈ {0, 1, 2, 3}` of guards non-adjacent in `G` to an
     attacked vertex `r ∉ D` and combining `ℓ(H) = 1` with the `4`-cycle cancellation identity shows
     that `G.dominatingSetsOfCard 3` is closed under defending every attack
     (`Papers.arxiv_2609_11500.bvsComplGraph_all_dom3_defend`,
     `Papers.arxiv_2609_11500.isEternalDominatingFamily_dom3_bvsComplGraph`).
   - Consequently, every dominating triple of `G` is an eternal dominating set
     (`Papers.arxiv_2609_11500.isEternalDominatingSet_of_mem_dom3_bvsComplGraph`), and `G` has
     `γ(G) = α(G) = γ^∞(G) = 3` (`Papers.arxiv_2609_11500.eternalDominationNumber_bvsComplGraph`,
     `Papers.arxiv_2609_11500.indepNum_bvsComplGraph`).
3. **Disproof of the Gamma–Theta Conjecture (Abstract & Section 3, lines 63–65, 160–163, 209–217)**:
   - Combining `|V(G)| = 243`, `γ(G) = γ^∞(G) = 3`, and `6 ≤ θ(G)` gives the counterexample
     invariant package (`Papers.arxiv_2609_11500.bvsComplGraph_counterexample_invariants`,
     `Papers.arxiv_2609_11500.exists_graph_card_243_counterexample`) and refutes
     `Papers.arxiv_2609_11500.GammaThetaConjecture.{u}` in every universe `u`
     (`Papers.arxiv_2609_11500.not_gammaThetaConjecture_type`,
     `Papers.arxiv_2609_11500.not_gammaThetaConjecture`).

## Main declarations

- **Dominating-triple count**: `Papers.arxiv_2609_11500.bvsComplGraph_not_isDominatingSet_iff`,
  `Papers.arxiv_2609_11500.bvsComplGraph_not_isDominatingSet_triple_iff`,
  `Papers.arxiv_2609_11500.bvsGraph_neighborFinset_powersetCard_three_pairwiseDisjoint`,
  `Papers.arxiv_2609_11500.dominationCount_three_bvsComplGraph`.
- **Algebraic eternal domination**: `Papers.arxiv_2609_11500.bvsGraph_eq_add_sub_add_sub_of_adj`,
  `Papers.arxiv_2609_11500.bvsComplGraph_all_dom3_defend`,
  `Papers.arxiv_2609_11500.isEternalDominatingFamily_dom3_bvsComplGraph`,
  `Papers.arxiv_2609_11500.isEternalDominatingSet_of_mem_dom3_bvsComplGraph`,
  `Papers.arxiv_2609_11500.eternalDominationNumber_bvsComplGraph`,
  `Papers.arxiv_2609_11500.indepNum_bvsComplGraph`.
- **Counterexample & disproof**:
  `Papers.arxiv_2609_11500.bvsComplGraph_counterexample_invariants`,
  `Papers.arxiv_2609_11500.exists_graph_card_243_counterexample`,
  `Papers.arxiv_2609_11500.not_gammaThetaConjecture_type`,
  `Papers.arxiv_2609_11500.not_gammaThetaConjecture`.

## Source correspondence

Corresponds to `counterexample.tex` (`arXiv:2609.11500v1`):
- Abstract (`lines 63–65`): `Papers.arxiv_2609_11500.bvsComplGraph_counterexample_invariants`,
  `Papers.arxiv_2609_11500.exists_graph_card_243_counterexample`,
  `Papers.arxiv_2609_11500.not_gammaThetaConjecture`.
- Section 3 (`line 214`, count of `1,987,821` dominating triples):
  `Papers.arxiv_2609_11500.bvsComplGraph_not_isDominatingSet_iff`,
  `Papers.arxiv_2609_11500.bvsComplGraph_not_isDominatingSet_triple_iff`,
  `Papers.arxiv_2609_11500.bvsGraph_neighborFinset_powersetCard_three_pairwiseDisjoint`,
  `Papers.arxiv_2609_11500.dominationCount_three_bvsComplGraph`.
- Section 3 (`lines 209–217`, eternal domination proof and disproof of Conjecture 3.1):
  `Papers.arxiv_2609_11500.bvsGraph_eq_add_sub_add_sub_of_adj`,
  `Papers.arxiv_2609_11500.bvsComplGraph_all_dom3_defend`,
  `Papers.arxiv_2609_11500.isEternalDominatingFamily_dom3_bvsComplGraph`,
  `Papers.arxiv_2609_11500.isEternalDominatingSet_of_mem_dom3_bvsComplGraph`,
  `Papers.arxiv_2609_11500.eternalDominationNumber_bvsComplGraph`,
  `Papers.arxiv_2609_11500.not_gammaThetaConjecture_type`,
  `Papers.arxiv_2609_11500.not_gammaThetaConjecture`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_11500

open SimpleGraph TauCeti
open PaperLib.SimpleGraph (cliqueCoverNumber)

/-! ### 1. Exact Count of Dominating Triples (`1,987,821`) -/

section DominatingTriplesCount

/-- A vertex finset `D` fails to dominate `bvsComplGraph i` if and only if `D` is contained in the
open neighborhood `(bvsGraph i).neighborFinset x` of some vertex `x`. -/
theorem bvsComplGraph_not_isDominatingSet_iff (i : Fin 12) [DecidableRel (bvsGraph i).Adj]
    (D : Finset ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i)) :
    ¬ (bvsComplGraph i).IsDominatingSet (D : Set _) ↔
      ∃ x, D ⊆ (bvsGraph i).neighborFinset x := by
  rw [isDominatingSet_iff]
  push Not
  constructor
  · rintro ⟨x, hxD, hnone⟩
    refine ⟨x, fun d hdD ↦ ?_⟩
    rw [mem_neighborFinset]
    have hne : x ≠ d := fun h ↦ hxD (h ▸ hdD)
    have h := hnone d hdD
    rw [bvsComplGraph_adj_iff_not_adj, not_and, not_not] at h
    exact h hne
  · rintro ⟨x, hsub⟩
    have hxD : x ∉ (D : Set _) := fun hx ↦
      (bvsGraph i).ne_of_adj ((mem_neighborFinset (bvsGraph i) x x).mp (hsub hx)) rfl
    refine ⟨x, hxD, fun d hdD hadj ↦ ?_⟩
    rw [bvsComplGraph_adj_iff_not_adj] at hadj
    exact hadj.2 ((mem_neighborFinset (bvsGraph i) x d).mp (hsub hdD))

/-- A `3`-element vertex finset `D ∈ Finset.univ.powersetCard 3` fails to dominate
`bvsComplGraph i` if and only if `D` belongs to `((bvsGraph i).neighborFinset x).powersetCard 3`
for some vertex `x` (equivalently, `D ⊆ (bvsGraph i).neighborFinset x`). -/
theorem bvsComplGraph_not_isDominatingSet_triple_iff (i : Fin 12) [DecidableRel (bvsGraph i).Adj]
    {D : Finset ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i)}
    (hD : D ∈ Finset.univ.powersetCard 3) :
    ¬ (bvsComplGraph i).IsDominatingSet (D : Set _) ↔
      ∃ x, D ∈ ((bvsGraph i).neighborFinset x).powersetCard 3 := by
  have hcard : D.card = 3 := (Finset.mem_powersetCard.mp hD).2
  rw [bvsComplGraph_not_isDominatingSet_iff]
  exact exists_congr fun x ↦ ⟨fun hsub ↦ Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩,
    fun hmem ↦ (Finset.mem_powersetCard.mp hmem).1⟩

/-- Because `bvsGraph i` is `SRG(243, 22, 1, 2)`, any two distinct vertices share at most `2`
common neighbors, so the `3`-subset families `((bvsGraph i).neighborFinset x).powersetCard 3` are
pairwise disjoint across all `243` vertices `x`. -/
theorem bvsGraph_neighborFinset_powersetCard_three_pairwiseDisjoint (i : Fin 12)
    [DecidableRel (bvsGraph i).Adj] :
    (Set.univ : Set ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸
      punctureAt TernaryGolay.code i)).PairwiseDisjoint
      fun x ↦ ((bvsGraph i).neighborFinset x).powersetCard 3 := by
  classical
  intro x₁ _ x₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro D hD₁ hD₂
  obtain ⟨hsub₁, hcard⟩ := Finset.mem_powersetCard.mp hD₁
  obtain ⟨hsub₂, _⟩ := Finset.mem_powersetCard.mp hD₂
  have hsub_inter : D ⊆ (bvsGraph i).neighborFinset x₁ ∩ (bvsGraph i).neighborFinset x₂ :=
    Finset.subset_inter hsub₁ hsub₂
  have heq_common :
      (bvsGraph i).neighborFinset x₁ ∩ (bvsGraph i).neighborFinset x₂ =
        ((bvsGraph i).commonNeighbors x₁ x₂).toFinset := by
    ext w
    simp [mem_commonNeighbors]
  have hcard_inter :
      ((bvsGraph i).neighborFinset x₁ ∩ (bvsGraph i).neighborFinset x₂).card ≤ 2 := by
    rw [heq_common, Set.toFinset_card]
    have hsrg := bvsGraph_isSRGWith i
    by_cases hadj : (bvsGraph i).Adj x₁ x₂
    · rw [hsrg.of_adj x₁ x₂ hadj]; omega
    · rw [hsrg.of_not_adj hne hadj]
  have h3 : 3 ≤ ((bvsGraph i).neighborFinset x₁ ∩ (bvsGraph i).neighborFinset x₂).card := by
    simpa [hcard] using Finset.card_le_card hsub_inter
  omega

/-- Exact count of dominating sets of cardinality `3` in `bvsComplGraph i`:
`Nat.choose 243 3 - 243 * Nat.choose 22 3 = 2,362,041 - 374,220 = 1,987,821`. -/
theorem dominationCount_three_bvsComplGraph (i : Fin 12) :
    (bvsComplGraph i).dominationCount 3 = 1987821 := by
  classical
  let P₃ : Finset (Finset ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i)) :=
    Finset.univ.powersetCard 3
  have hsub : (bvsComplGraph i).dominatingSetsOfCard 3 ⊆ P₃ := fun D hD ↦
    Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ D, ((bvsComplGraph i).mem_dominatingSetsOfCard 3 D).mp hD |>.2⟩
  have hsdiff :
      P₃ \ (bvsComplGraph i).dominatingSetsOfCard 3 =
        Finset.univ.biUnion fun x ↦ ((bvsGraph i).neighborFinset x).powersetCard 3 := by
    ext D
    simp only [Finset.mem_sdiff, mem_dominatingSetsOfCard, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hDP, hnot⟩
      have hcard : D.card = 3 := (Finset.mem_powersetCard.mp hDP).2
      have hndom : ¬ (bvsComplGraph i).IsDominatingSet (D : Set _) := fun hdom ↦
        hnot ⟨hdom, hcard⟩
      exact (bvsComplGraph_not_isDominatingSet_triple_iff i hDP).mp hndom
    · rintro ⟨x, hx⟩
      have hcard : D.card = 3 := (Finset.mem_powersetCard.mp hx).2
      have hDP : D ∈ P₃ := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ D, hcard⟩
      have hndom : ¬ (bvsComplGraph i).IsDominatingSet (D : Set _) :=
        (bvsComplGraph_not_isDominatingSet_triple_iff i hDP).mpr ⟨x, hx⟩
      exact ⟨hDP, fun ⟨hdom, _⟩ ↦ hndom hdom⟩
  have hcard_P₃ : P₃.card = 2362041 := by
    rw [Finset.card_powersetCard, Finset.card_univ, bvsComplGraph_card i,
      Nat.choose_eq_descFactorial_div_factorial]
    norm_num [Nat.descFactorial_succ, Nat.factorial]
  have hcard_bad : (P₃ \ (bvsComplGraph i).dominatingSetsOfCard 3).card = 374220 := by
    rw [hsdiff, Finset.card_biUnion
      ((bvsGraph_neighborFinset_powersetCard_three_pairwiseDisjoint i).subset (Set.subset_univ _))]
    have hterm : ∀ x : ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i),
        (((bvsGraph i).neighborFinset x).powersetCard 3).card = 1540 := fun x ↦ by
      have hdeg : ((bvsGraph i).neighborFinset x).card = 22 := by
        rw [card_neighborFinset_eq_degree]
        exact (bvsGraph_isSRGWith i).regular x
      rw [Finset.card_powersetCard, hdeg, Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial_succ, Nat.factorial]
    simp only [hterm, Finset.sum_const, Finset.card_univ, bvsGraph_card i, smul_eq_mul]
  have hsum :
      (P₃ \ (bvsComplGraph i).dominatingSetsOfCard 3).card +
          ((bvsComplGraph i).dominatingSetsOfCard 3).card = P₃.card :=
    Finset.card_sdiff_add_card_eq_card hsub
  rw [dominationCount_def]
  omega

end DominatingTriplesCount

/-! ### 2. Algebraic Defense of Dominating Triples and Eternal Domination Number -/

section EternalDominationProof

private lemma hammingNorm_single_le_one {A ι : Type*} [Zero A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] (j : ι) (a : A) :
    hammingNorm (Pi.single (M := fun _ ↦ A) j a) ≤ 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [hammingNorm]
    refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ ?_
    rw [Finset.mem_filter] at hk₁ hk₂
    by_contra h12
    by_cases h1 : k₁ = j
    · subst h1; exact hk₂.2 (Pi.single_eq_of_ne (M := fun _ ↦ A) (Ne.symm h12) a)
    · exact hk₁.2 (Pi.single_eq_of_ne (M := fun _ ↦ A) h1 a)

private lemma index_ne_of_sub_eq_mk_add (i : Fin 12)
    {a r : (({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i}
    (har : a ≠ r) (hnadj : ¬ (bvsGraph i).Adj r a)
    {j₁ j₂ : ({i}ᶜ : Set (Fin 12))} {α₁ α₂ : ZMod 3}
    (hsub : a - r =
      Submodule.Quotient.mk (Pi.single (M := fun _ ↦ ZMod 3) j₁ α₁ + Pi.single j₂ α₂)) :
    j₁ ≠ j₂ := by
  intro heq
  subst heq
  rw [← Pi.single_add] at hsub
  by_cases hsum : α₁ + α₂ = 0
  · rw [hsum, Pi.single_zero, Submodule.Quotient.mk_zero] at hsub
    exact har (sub_eq_zero.mp hsub)
  · apply hnadj
    rw [bvsGraph_adj_iff_exists_single]
    refine ⟨j₁, -(α₁ + α₂), neg_ne_zero.mpr hsum, ?_⟩
    have hneg : r - a = -(a - r) := (neg_sub a r).symm
    rw [hneg, hsub, ← Submodule.Quotient.mk_neg, ← Pi.single_neg]

/-- **Algebraic `4`-cycle coset cancellation in `bvsGraph i`**: if `w_b ≠ w_c` are common neighbors
of `r` and `a` in `bvsGraph i` with `a ≠ r` and `¬ (bvsGraph i).Adj r a`, then minimum distance
`5` of `punctureAt TernaryGolay.code i` forces `a = r + (w_b - r) + (w_c - r)`. -/
theorem bvsGraph_eq_add_sub_add_sub_of_adj (i : Fin 12)
    {a r wb wc : (({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i}
    (hrb : (bvsGraph i).Adj r wb) (hrc : (bvsGraph i).Adj r wc) (hbc : wb ≠ wc)
    (hba : (bvsGraph i).Adj wb a) (hca : (bvsGraph i).Adj wc a)
    (har : a ≠ r) (hnadj : ¬ (bvsGraph i).Adj r a) :
    a = r + (wb - r) + (wc - r) := by
  obtain ⟨jb, αb, hαb, hwb⟩ := (bvsGraph_adj_iff_exists_single i wb r).mp hrb.symm
  obtain ⟨jc, αc, hαc, hwc⟩ := (bvsGraph_adj_iff_exists_single i wc r).mp hrc.symm
  obtain ⟨j₁, β₁, hβ₁, hawb⟩ := (bvsGraph_adj_iff_exists_single i a wb).mp hba.symm
  obtain ⟨j₂, β₂, hβ₂, hawc⟩ := (bvsGraph_adj_iff_exists_single i a wc).mp hca.symm
  have har_b : a - r =
      Submodule.Quotient.mk (Pi.single (M := fun _ ↦ ZMod 3) jb αb + Pi.single j₁ β₁) := by
    calc
      a - r = (wb - r) + (a - wb) := by abel
      _ = Submodule.Quotient.mk (Pi.single (M := fun _ ↦ ZMod 3) jb αb + Pi.single j₁ β₁) := by
        rw [hwb, hawb, Submodule.Quotient.mk_add]
  have har_c : a - r =
      Submodule.Quotient.mk (Pi.single (M := fun _ ↦ ZMod 3) jc αc + Pi.single j₂ β₂) := by
    calc
      a - r = (wc - r) + (a - wc) := by abel
      _ = Submodule.Quotient.mk (Pi.single (M := fun _ ↦ ZMod 3) jc αc + Pi.single j₂ β₂) := by
        rw [hwc, hawc, Submodule.Quotient.mk_add]
  have hjb_ne : jb ≠ j₁ := index_ne_of_sub_eq_mk_add i har hnadj har_b
  have hjc_ne : jc ≠ j₂ := index_ne_of_sub_eq_mk_add i har hnadj har_c
  let u : ({i}ᶜ : Set (Fin 12)) → ZMod 3 := Pi.single jb αb + Pi.single j₁ β₁
  let v : ({i}ᶜ : Set (Fin 12)) → ZMod 3 := Pi.single jc αc + Pi.single j₂ β₂
  have hmem : u - v ∈ punctureAt TernaryGolay.code i :=
    (Submodule.Quotient.eq (punctureAt TernaryGolay.code i)).mp (har_b.symm.trans har_c)
  have hnorm_lt :
      hammingNorm (u - v) <
        (punctureAt TernaryGolay.code i : Set (({i}ᶜ : Set (Fin 12)) → ZMod 3)).hammingMinDist := by
    have hu : hammingNorm u ≤ 2 :=
      (hammingNorm_add_le _ _).trans
        (Nat.add_le_add (hammingNorm_single_le_one jb αb) (hammingNorm_single_le_one j₁ β₁))
    have hv : hammingNorm v ≤ 2 :=
      (hammingNorm_add_le _ _).trans
        (Nat.add_le_add (hammingNorm_single_le_one jc αc) (hammingNorm_single_le_one j₂ β₂))
    have huv : hammingNorm (u - v) ≤ hammingNorm u + hammingNorm v := by
      simpa [sub_eq_add_neg, hammingNorm_neg] using hammingNorm_add_le u (-v)
    rw [TernaryGolay.hammingMinDist_punctureAt_code]
    omega
  have heq : u = v := LinearCode.eq_of_sub_mem_of_hammingNorm_lt_hammingMinDist hmem hnorm_lt
  have hjb_cases : jb = jc ∨ jb = j₂ := by
    by_contra hnot
    push Not at hnot
    have heval := congrFun heq jb
    simp only [u, v, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjb_ne,
      Pi.single_eq_of_ne hnot.1, Pi.single_eq_of_ne hnot.2, add_zero] at heval
    exact hαb heval
  have hj₁_cases : j₁ = jc ∨ j₁ = j₂ := by
    by_contra hnot
    push Not at hnot
    have heval := congrFun heq j₁
    simp only [u, v, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjb_ne.symm,
      Pi.single_eq_of_ne hnot.1, Pi.single_eq_of_ne hnot.2, zero_add, add_zero] at heval
    exact hβ₁ heval
  have hjb_ne_jc : jb ≠ jc := by
    intro h_eq
    subst h_eq
    have heval := congrFun heq jb
    simp only [u, v, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjb_ne,
      Pi.single_eq_of_ne hjc_ne, add_zero] at heval
    subst heval
    exact hbc (sub_left_inj.mp (hwb.trans hwc.symm))
  have hjb_j₂ : jb = j₂ := hjb_cases.resolve_left hjb_ne_jc
  have hj₁_jc : j₁ = jc := hj₁_cases.resolve_right (hjb_j₂ ▸ hjb_ne.symm)
  subst hj₁_jc
  have heval₁ := congrFun heq j₁
  simp only [u, v, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjb_ne.symm,
    Pi.single_eq_of_ne hjc_ne, zero_add, add_zero] at heval₁
  have hawb_eq : a - wb = wc - r := by
    rw [hawb, hwc, heval₁]
  calc
    a = r + (wb - r) + (a - wb) := by abel
    _ = r + (wb - r) + (wc - r) := by rw [hawb_eq]

private lemma eq_of_adj_common_bvsGraph (i : Fin 12)
    {u v w₁ w₂ : (({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i}
    (huv : (bvsGraph i).Adj u v)
    (hu1 : (bvsGraph i).Adj u w₁) (hv1 : (bvsGraph i).Adj v w₁)
    (hu2 : (bvsGraph i).Adj u w₂) (hv2 : (bvsGraph i).Adj v w₂) :
    w₁ = w₂ := by
  classical
  by_contra h12
  have hm1 : w₁ ∈ (bvsGraph i).commonNeighbors u v :=
    (mem_commonNeighbors (bvsGraph i)).mpr ⟨hu1, hv1⟩
  have hm2 : w₂ ∈ (bvsGraph i).commonNeighbors u v :=
    (mem_commonNeighbors (bvsGraph i)).mpr ⟨hu2, hv2⟩
  have hgt : 1 < Fintype.card ((bvsGraph i).commonNeighbors u v) :=
    Fintype.one_lt_card_iff.mpr ⟨⟨w₁, hm1⟩, ⟨w₂, hm2⟩, fun h ↦ h12 (congrArg Subtype.val h)⟩
  have heq : Fintype.card ((bvsGraph i).commonNeighbors u v) = 1 :=
    (bvsGraph_isSRGWith i).of_adj u v huv
  omega

private lemma exists_move_or_exists_witness_of_not_adj (i : Fin 12)
    [DecidableEq ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i)]
    {a b c r : (({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : r ∉ ({a, b, c} : Finset _)) (hnadj : ¬ (bvsGraph i).Adj a r) :
    (∃ D', (bvsComplGraph i).IsEternalDomMove ({a, b, c} : Finset _) r D' ∧
        D' ∈ (bvsComplGraph i).dominatingSetsOfCard 3) ∨
      ∃ w, (bvsGraph i).Adj r w ∧ (bvsGraph i).Adj b w ∧ (bvsGraph i).Adj c w := by
  classical
  have har : a ≠ r := fun h ↦ hr (by simp [h])
  have hadj_compl : (bvsComplGraph i).Adj a r :=
    (bvsComplGraph_adj_iff_not_adj i a r).mpr ⟨har, hnadj⟩
  have herase : (({a, b, c} : Finset _).erase a) = {b, c} :=
    Finset.erase_insert (by simp [hab, hac])
  have hmove : (bvsComplGraph i).IsEternalDomMove ({a, b, c} : Finset _) r ({r, b, c} : Finset _) :=
    (isEternalDomMove_iff_eq_insert_erase (bvsComplGraph i) _ r _).mpr
      ⟨hr, a, by simp, hadj_compl, by rw [herase]⟩
  have hcard : ({r, b, c} : Finset _).card = 3 := by
    have hcard_abc : ({a, b, c} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    exact hmove.card_eq.trans hcard_abc
  by_cases hdom' : (bvsComplGraph i).IsDominatingSet (({r, b, c} : Finset _) : Set _)
  · exact Or.inl ⟨{r, b, c}, hmove,
      ((bvsComplGraph i).mem_dominatingSetsOfCard 3 _).mpr ⟨hdom', hcard⟩⟩
  · obtain ⟨w, hw⟩ := (bvsComplGraph_not_isDominatingSet_iff i {r, b, c}).mp hdom'
    refine Or.inr ⟨w, ?_, ?_, ?_⟩
    · exact ((mem_neighborFinset (bvsGraph i) w r).mp (hw (by simp))).symm
    · exact ((mem_neighborFinset (bvsGraph i) w b).mp (hw (by simp))).symm
    · exact ((mem_neighborFinset (bvsGraph i) w c).mp (hw (by simp))).symm

private lemma not_adj_of_dominating_triple (i : Fin 12)
    [DecidableEq ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i)]
    {a b c w : (({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i}
    (hdom : (bvsComplGraph i).IsDominatingSet (({a, b, c} : Finset _) : Set _))
    (hbw : (bvsGraph i).Adj b w) (hcw : (bvsGraph i).Adj c w) :
    ¬ (bvsGraph i).Adj a w := by
  classical
  intro haw
  refine (bvsComplGraph_not_isDominatingSet_iff i {a, b, c}).mpr ⟨w, fun d hd ↦ ?_⟩ hdom
  rw [mem_neighborFinset]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · exact haw.symm
  · exact hbw.symm
  · exact hcw.symm

private lemma triple_perm_cab {α : Type*} [DecidableEq α] (a b c : α) :
    ({c, a, b} : Finset α) = {a, b, c} :=
  (Finset.insert_comm c a {b}).trans (congrArg (insert a) (Finset.pair_comm c b))

private lemma triple_perm_acb {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, c, b} : Finset α) = {a, b, c} :=
  congrArg (insert a) (Finset.pair_comm c b)

private lemma triple_perm_bca {α : Type*} [DecidableEq α] (a b c : α) :
    ({b, c, a} : Finset α) = {a, b, c} :=
  (triple_perm_cab b c a).symm

private lemma finset_card_three_cases {α : Type*} [DecidableEq α] {D : Finset α}
    (hcard : D.card = 3) (P : α → Prop) :
    (∀ d ∈ D, P d) ∨
      (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ D = {a, b, c} ∧ ¬ P a ∧ P b ∧ P c) ∨
      (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ D = {a, b, c} ∧ ¬ P a ∧ ¬ P b ∧ P c) ∨
      (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ D = {a, b, c} ∧ ¬ P a ∧ ¬ P b ∧ ¬ P c) := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
  by_cases hx : P x <;> by_cases hy : P y <;> by_cases hz : P z
  · refine Or.inl fun d hd ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> assumption
  · exact Or.inr (Or.inl ⟨z, x, y, hxz.symm, hyz.symm, hxy,
      (triple_perm_cab x y z).symm, hz, hx, hy⟩)
  · exact Or.inr (Or.inl ⟨y, x, z, hxy.symm, hyz, hxz,
      (Finset.insert_comm y x {z}).symm, hy, hx, hz⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨y, z, x, hyz, hxy.symm, hxz.symm,
      (triple_perm_bca x y z).symm, hy, hz, hx⟩))
  · exact Or.inr (Or.inl ⟨x, y, z, hxy, hxz, hyz, rfl, hx, hy, hz⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨x, z, y, hxz, hxy, hyz.symm,
      (triple_perm_acb x y z).symm, hx, hz, hy⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨x, y, z, hxy, hxz, hyz, rfl, hx, hy, hz⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨x, y, z, hxy, hxz, hyz, rfl, hx, hy, hz⟩))

/-- Every dominating set `D` of cardinality `3` in `bvsComplGraph i` can defend an attack on any
unoccupied vertex `r ∉ D` by a single-guard move to another dominating set of cardinality `3`. -/
theorem bvsComplGraph_all_dom3_defend (i : Fin 12) :
    ∀ D ∈ (bvsComplGraph i).dominatingSetsOfCard 3, ∀ r ∉ D,
      ∃ D', (bvsComplGraph i).IsEternalDomMove D r D' ∧
        D' ∈ (bvsComplGraph i).dominatingSetsOfCard 3 := by
  classical
  intro D hD r hrD
  obtain ⟨hdom, hcard⟩ := ((bvsComplGraph i).mem_dominatingSetsOfCard 3 D).mp hD
  rcases finset_card_three_cases hcard (fun d ↦ (bvsGraph i).Adj d r) with
    hall | ⟨a, b, c, hab, hac, hbc, rfl, hnadj_a, hbr, hcr⟩ |
    ⟨a, b, c, hab, hac, hbc, rfl, hnadj_a, hnadj_b, hcr⟩ |
    ⟨a, b, c, hab, hac, hbc, rfl, hnadj_a, hnadj_b, hnadj_c⟩
  · exfalso
    refine (bvsComplGraph_not_isDominatingSet_iff i D).mpr ⟨r, fun d hd ↦ ?_⟩ hdom
    rw [mem_neighborFinset]
    exact (hall d hd).symm
  · rcases exists_move_or_exists_witness_of_not_adj i hab hac hbc hrD hnadj_a with
      hwin | ⟨w, hrw, hbw, hcw⟩
    · exact hwin
    · exact absurd (eq_of_adj_common_bvsGraph i hrw hbr.symm hbw.symm hcr.symm hcw.symm) hbc
  · rcases exists_move_or_exists_witness_of_not_adj i hab hac hbc hrD hnadj_a with
      hwin | ⟨w₁, hrw₁, hbw₁, hcw₁⟩
    · exact hwin
    · have hswap : ({b, a, c} : Finset _) = {a, b, c} := Finset.insert_comm b a {c}
      rcases exists_move_or_exists_witness_of_not_adj i hab.symm hbc hac
        (hswap.symm ▸ hrD) hnadj_b with hwin | ⟨w₂, hrw₂, haw₂, hcw₂⟩
      · rwa [hswap] at hwin
      · have hw12 : w₁ = w₂ := eq_of_adj_common_bvsGraph i hcr.symm hrw₁ hcw₁ hrw₂ hcw₂
        subst hw12
        exact absurd haw₂ (not_adj_of_dominating_triple i hdom hbw₁ hcw₁)
  · have hswap_b : ({b, a, c} : Finset _) = {a, b, c} := Finset.insert_comm b a {c}
    have hswap_c : ({c, a, b} : Finset _) = {a, b, c} := triple_perm_cab a b c
    rcases exists_move_or_exists_witness_of_not_adj i hab hac hbc hrD hnadj_a with
      hwin | ⟨wa, hrwa, hbwa, hcwa⟩
    · exact hwin
    · rcases exists_move_or_exists_witness_of_not_adj i hab.symm hbc hac
        (hswap_b.symm ▸ hrD) hnadj_b with hwin | ⟨wb, hrwb, hawb, hcwb⟩
      · rwa [hswap_b] at hwin
      · rcases exists_move_or_exists_witness_of_not_adj i hac.symm hbc.symm hab
          (hswap_c.symm ▸ hrD) hnadj_c with hwin | ⟨wc, hrwc, hawc, hbwc⟩
        · rwa [hswap_c] at hwin
        · exfalso
          have hnawa : ¬ (bvsGraph i).Adj a wa :=
            not_adj_of_dominating_triple i hdom hbwa hcwa
          have hnbwb : ¬ (bvsGraph i).Adj b wb := by
            have hdom_b : (bvsComplGraph i).IsDominatingSet (({b, a, c} : Finset _) : Set _) := by
              rwa [hswap_b]
            exact not_adj_of_dominating_triple i hdom_b hawb hcwb
          have hw_ab : wa ≠ wb := fun h ↦ hnawa (h ▸ hawb)
          have hw_ac : wa ≠ wc := fun h ↦ hnawa (h ▸ hawc)
          have hw_bc : wb ≠ wc := fun h ↦ hnbwb (h ▸ hbwc)
          have har : a ≠ r := fun h ↦ hrD (by simp [h])
          have hbr : b ≠ r := fun h ↦ hrD (by simp [h])
          have hcr : c ≠ r := fun h ↦ hrD (by simp [h])
          have ha_eq := bvsGraph_eq_add_sub_add_sub_of_adj i hrwb hrwc hw_bc
            hawb.symm hawc.symm har (fun h ↦ hnadj_a h.symm)
          have hb_eq := bvsGraph_eq_add_sub_add_sub_of_adj i hrwa hrwc hw_ac
            hbwa.symm hbwc.symm hbr (fun h ↦ hnadj_b h.symm)
          have hc_eq := bvsGraph_eq_add_sub_add_sub_of_adj i hrwa hrwb hw_ab
            hcwa.symm hcwb.symm hcr (fun h ↦ hnadj_c h.symm)
          let x := r + (wa - r) + (wb - r) + (wc - r)
          have hxa : (bvsGraph i).Adj x a := by
            have hdiff : x - a = wa - r := by rw [ha_eq]; dsimp [x]; abel
            rw [bvsGraph_adj_iff, hdiff, ← bvsGraph_adj_iff]
            exact hrwa.symm
          have hxb : (bvsGraph i).Adj x b := by
            have hdiff : x - b = wb - r := by rw [hb_eq]; dsimp [x]; abel
            rw [bvsGraph_adj_iff, hdiff, ← bvsGraph_adj_iff]
            exact hrwb.symm
          have hxc : (bvsGraph i).Adj x c := by
            have hdiff : x - c = wc - r := by rw [hc_eq]; dsimp [x]; abel
            rw [bvsGraph_adj_iff, hdiff, ← bvsGraph_adj_iff]
            exact hrwc.symm
          exact not_adj_of_dominating_triple i hdom hxb.symm hxc.symm hxa.symm

/-- The collection `(bvsComplGraph i).dominatingSetsOfCard 3` of all `1,987,821` dominating triples
forms an eternal dominating family of cardinality `3` in `bvsComplGraph i`. -/
theorem isEternalDominatingFamily_dom3_bvsComplGraph (i : Fin 12) :
    (bvsComplGraph i).IsEternalDominatingFamily 3
      ((bvsComplGraph i).dominatingSetsOfCard 3 : Set _) := by
  obtain ⟨D₀, hdom₀, hcard₀⟩ := (bvsComplGraph i).exists_isDominatingSet_card_eq_dominationNumber
  rw [dominationNumber_bvsComplGraph i] at hcard₀
  have hmem₀ : D₀ ∈ (bvsComplGraph i).dominatingSetsOfCard 3 :=
    ((bvsComplGraph i).mem_dominatingSetsOfCard 3 D₀).mpr ⟨hdom₀, hcard₀⟩
  exact (isEternalDominatingFamily_iff (bvsComplGraph i) 3 _).mpr
    ⟨⟨D₀, hmem₀⟩, fun _ hD ↦ hD, bvsComplGraph_all_dom3_defend i⟩

/-- Every dominating set of cardinality `3` in `bvsComplGraph i` is an eternal dominating set. -/
theorem isEternalDominatingSet_of_mem_dom3_bvsComplGraph (i : Fin 12)
    {D : Finset ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i)}
    (hD : D ∈ (bvsComplGraph i).dominatingSetsOfCard 3) :
    (bvsComplGraph i).IsEternalDominatingSet D := by
  have hcard : D.card = 3 := ((bvsComplGraph i).mem_dominatingSetsOfCard 3 D).mp hD |>.2
  rw [isEternalDominatingSet_iff, hcard]
  exact ⟨((bvsComplGraph i).dominatingSetsOfCard 3 : Set _), hD,
    isEternalDominatingFamily_dom3_bvsComplGraph i⟩

/-- Exact eternal domination number of the complement of the Berlekamp–van Lint–Seidel graph:
`γ^∞(bvsComplGraph i) = 3`. -/
theorem eternalDominationNumber_bvsComplGraph (i : Fin 12) :
    (bvsComplGraph i).eternalDominationNumber = 3 := by
  have hle : (bvsComplGraph i).eternalDominationNumber ≤ 3 :=
    (bvsComplGraph i).eternalDominationNumber_le_of_isEternalDominatingFamily
      (isEternalDominatingFamily_dom3_bvsComplGraph i)
  have hbounds := factED_bound (bvsComplGraph i)
  rw [dominationNumber_bvsComplGraph i] at hbounds
  omega

/-- Exact independence number of the complement of the Berlekamp–van Lint–Seidel graph:
`α(bvsComplGraph i) = 3` (squeezed between `γ(G) = 3` and `γ^∞(G) = 3`). -/
theorem indepNum_bvsComplGraph (i : Fin 12) :
    (bvsComplGraph i).indepNum = 3 := by
  have hbounds := factED_bound (bvsComplGraph i)
  rw [dominationNumber_bvsComplGraph i, eternalDominationNumber_bvsComplGraph i] at hbounds
  omega

end EternalDominationProof

/-! ### 3. Disproof of the Gamma–Theta Conjecture -/

section MainCounterexample

/-- Complete counterexample invariant package for `G = bvsComplGraph i` (`i : Fin 12`):
`|V(G)| = 243`, `γ(G) = 3`, `γ^∞(G) = 3`, `γ(G) = γ^∞(G)`, `γ^∞(G) < θ(G)`, and `6 ≤ θ(G)`. -/
theorem bvsComplGraph_counterexample_invariants (i : Fin 12) :
    Fintype.card
        ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i) = 243 ∧
      (bvsComplGraph i).dominationNumber = 3 ∧
      (bvsComplGraph i).eternalDominationNumber = 3 ∧
      (bvsComplGraph i).dominationNumber = (bvsComplGraph i).eternalDominationNumber ∧
      (bvsComplGraph i).eternalDominationNumber <
        (cliqueCoverNumber (bvsComplGraph i)).toNat ∧
      6 ≤ (cliqueCoverNumber (bvsComplGraph i)).toNat := by
  have hcard := bvsComplGraph_card i
  have hdom := dominationNumber_bvsComplGraph i
  have hedom := eternalDominationNumber_bvsComplGraph i
  have hθ := six_le_cliqueCoverNumber_bvsComplGraph i
  exact ⟨hcard, hdom, hedom, hdom.trans hedom.symm, by omega, hθ⟩

/-- **Main Existential Counterexample Theorem (Abstract)**: in every universe `u`, there exists a
finite simple graph `G` on `243` vertices satisfying `γ(G) = γ^∞(G) < θ(G)`. -/
theorem exists_graph_card_243_counterexample.{u} :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = 243 ∧
        G.dominationNumber = G.eternalDominationNumber ∧
        G.eternalDominationNumber < (cliqueCoverNumber G).toNat := by
  let V₀ := (({(0 : Fin 12)}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code 0
  let G₀ := bvsComplGraph 0
  let G : SimpleGraph (ULift.{u} V₀) := G₀.comap ULift.down
  let e : G ≃g G₀ := ⟨Equiv.ulift, Iff.rfl⟩
  obtain ⟨hcard, _, _, heq, hlt, _⟩ := bvsComplGraph_counterexample_invariants 0
  refine ⟨ULift.{u} V₀, inferInstance, G, ?_, ?_, ?_⟩
  · rw [Fintype.card_ulift, hcard]
  · rw [e.dominationNumber_eq, e.eternalDominationNumber_eq]
    exact heq
  · rw [e.eternalDominationNumber_eq, PaperLib.SimpleGraph.Iso.cliqueCoverNumber_eq e]
    exact hlt

/-- **Disproof of the $\gamma$–$\theta$ Conjecture in `Type`**: `¬ GammaThetaConjecture.{0}`. -/
theorem not_gammaThetaConjecture_type : ¬ GammaThetaConjecture.{0} := by
  obtain ⟨_, hdom, hedom, heq, _, hθ⟩ := bvsComplGraph_counterexample_invariants 0
  exact not_gammaThetaConjecture_of_counterexample.{0} heq (by omega)

/-- **Disproof of the $\gamma$–$\theta$ Conjecture**: `¬ GammaThetaConjecture.{u}` in every
universe `u`. -/
theorem not_gammaThetaConjecture.{u} : ¬ GammaThetaConjecture.{u} := by
  obtain ⟨_, hdom, hedom, heq, _, hθ⟩ := bvsComplGraph_counterexample_invariants 0
  exact not_gammaThetaConjecture_of_counterexample.{u} heq (by omega)

end MainCounterexample

end Papers.arxiv_2609_11500
