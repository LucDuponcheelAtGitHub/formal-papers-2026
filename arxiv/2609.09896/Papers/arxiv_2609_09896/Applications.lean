module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vidya S, Prasanna Poojary, Bilal Ahmad
   Rather, Vadiraja Bhatta G R, "Metric Bases of Barycentric and Matching Subdivisions of
   Zero-Divisor Graphs", arXiv:2609.09896 (v1), https://arxiv.org/abs/2609.09896v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2609_09896.BarycentricBasis
public import Papers.arxiv_2609_09896.MatchingSubdivision

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Structural Implications and Network Localization Applications

Formalizes Section 4 (`section 4`) of *Metric Bases of Barycentric and Matching Subdivisions of
Zero-Divisor Graphs* (`arXiv:2609.09896v1`) on canonical
`SimpleGraph.zeroDivisorGraph (ZMod (p * q))`, `SimpleGraph.subdivideEdges`, and
`SimpleGraph.barycentricSubdivision` carriers under standard Lean axioms:

1. `card_edgeSet_zdg`: `|E(Γ(ℤ/(pq)ℤ))| = (p - 1)(q - 1)` for distinct primes `p < q`.
2. `fig_matching_z55`: structural comparison of `Γ(ℤ_55)` and its `3`-edge matching subdivision.
3. `tab_comparison`: full 6-row comparison across `Γ(ℤ/(pq)ℤ)`, matching subdivisions, and
   `BS(Γ(ℤ/(pq)ℤ))`.
4. `prop_efficiency` (with `prop_efficiency_witness_z55`): unit metric-dimension reduction per
   inserted matching subdivision vertex for `1 ≤ r ≤ p - 2`.
5. `cor_barycentric_efficiency` (with `cor_barycentric_efficiency_witness_z55`): subdivision cost
   ratio `(p - 1)(q - 1) / (p - 2)` in the `2 * p - 1 ≤ q` regime (`p` odd prime).
6. `ex_localization_cost`: concrete `Γ(ℤ_55)` localization comparison (`3` vs `40` inserted
   vertices).

## Main declarations

* `Papers.arxiv_2609_09896.card_edgeSet_zdg`.
* `Papers.arxiv_2609_09896.fig_matching_z55`, `tab_comparison`, `prop_efficiency`,
  `prop_efficiency_witness_z55`, `cor_barycentric_efficiency`,
  `cor_barycentric_efficiency_witness_z55`, `ex_localization_cost`.

## Source correspondence

* `zero_divisor_subdivision_metric_dimension_v3.tex`
  (`arXiv:2609.09896v1`, Section 4, L630–747):
  * `\label{fig:matching-z55}` (L634–685): `fig_matching_z55`.
  * `\label{tab:comparison}` (L687–708): `tab_comparison`.
  * `\label{prop-efficiency}` (L711–721): `prop_efficiency`, `prop_efficiency_witness_z55`.
  * `\label{cor-barycentric-efficiency}` (L724–733): `cor_barycentric_efficiency`,
    `cor_barycentric_efficiency_witness_z55`.
  * `\label{ex-localization-cost}` (L744–746): `ex_localization_cost`.

## Formalization Notes

None for Section 4.
-/

public section

namespace Papers.arxiv_2609_09896

open SimpleGraph

section SectionFourApplications

/-- For primes `p < q`, `Γ(ℤ/(pq)ℤ)` has `(p - 1) * (q - 1)` edges. -/
theorem card_edgeSet_zdg {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    Nat.card (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet = (p - 1) * (q - 1) := by
  rw [Nat.card_congr (zdgBipartiteIso hp hq hpq).mapEdgeSet,
    Nat.card_congr (bsBipartiteEdgeEquiv (p - 1) (q - 1)).symm,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma natCard_eq_ncard_of_finite {α : Type*} {S : Set α} (hS : S.Finite) :
    Nat.card S = S.ncard := by
  classical
  rw [← hS.coe_toFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma finite_edgeSet_zdg {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet.Finite := by
  have _ : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  exact Set.toFinite _

/-- Structural summary of `Γ(ℤ_55)` and its `3`-edge matching subdivision (`p = 5, q = 11`):
`dim(Γ(ℤ_55)) = 12`, `|E(Γ(ℤ_55))| = 40`, the canonical matching `M` of size `3` gives `17`
vertices and metric dimension `9`, the matched pairs `q_k p_k` (`k < 3`) are replaced by paths
through `m_k` with `N[m_k] = {q_k, m_k, p_k}`, and all other `q_i p_j` remain adjacent. -/
theorem fig_matching_z55 :
    let hp5 : Nat.Prime 5 := by decide
    let hq11 : Nat.Prime 11 := by decide
    let hpq511 : 5 < 11 := by decide
    let M := zdgMatchingSet hp5 hq11 hpq511 3
    (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).metricDim = 12 ∧
    Nat.card (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).edgeSet = 40 ∧
    (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).IsMatchingSet M ∧
    M.ncard = 3 ∧ Nat.card M = 3 ∧
    Nat.card (Ring.nonZeroZeroDivisors (ZMod (5 * 11)) ⊕ M) = 17 ∧
    ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).subdivideEdges M).metricDim = 9 ∧
    (∀ k : Fin 3,
      let i : Fin 4 := ⟨k.1, by omega⟩
      let j : Fin 10 := ⟨k.1, by omega⟩
      ∃ hmem : s(qVert hp5 hq11 hpq511 i, pVert hp5 hq11 hpq511 j) ∈ M,
        ¬ ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).subdivideEdges M).Adj
            (mQVert hp5 hq11 hpq511 M i) (mPVert hp5 hq11 hpq511 M j) ∧
        ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).subdivideEdges M).closedNeighborSet
            (mSubdivVert hp5 hq11 hpq511 i j hmem) =
          {mQVert hp5 hq11 hpq511 M i,
           mSubdivVert hp5 hq11 hpq511 i j hmem,
           mPVert hp5 hq11 hpq511 M j}) ∧
    (∀ (i : Fin 4) (j : Fin 10), (i.1 ≠ j.1 ∨ 3 ≤ i.1) →
      ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).subdivideEdges M).Adj
        (mQVert hp5 hq11 hpq511 M i) (mPVert hp5 hq11 hpq511 M j)) := by
  have hp5 : Nat.Prime 5 := by decide
  have hq11 : Nat.Prime 11 := by decide
  have hpq511 : 5 < 11 := by decide
  let M := zdgMatchingSet hp5 hq11 hpq511 3
  have hM : (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).IsMatchingSet M :=
    isMatchingSet_zdgMatchingSet hp5 hq11 hpq511 3
  have hM_ncard : M.ncard = 3 := ncard_zdgMatchingSet hp5 hq11 hpq511 (by decide)
  have hM_fin : M.Finite := (finite_edgeSet_zdg hp5 hq11).subset hM.1
  have hM_card : Nat.card M = 3 := (natCard_eq_ncard_of_finite hM_fin).trans hM_ncard
  have hV_card : Nat.card (Ring.nonZeroZeroDivisors (ZMod (5 * 11)) ⊕ M) = 17 := by
    classical
    have _ : NeZero (5 * 11) := ⟨by decide⟩
    have _ : Finite M := hM_fin
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, hM_card,
      Nat.card_congr (zdgBipartiteIso hp5 hq11 hpq511).toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have hmem_iff : ∀ (i : Fin 4) (j : Fin 10),
      s(qVert hp5 hq11 hpq511 i, pVert hp5 hq11 hpq511 j) ∈ M ↔ i.1 = j.1 ∧ i.1 < 3 := by
    intro i j
    rw [← mem_sym2Map_zdgBipartiteIso_inl_inr hp5 hq11 hpq511 M i j,
      sym2Map_zdgBipartiteIso_zdgMatchingSet, Finset.mem_coe, mem_matchingSet]
    constructor
    · rintro ⟨i', j', hij, hr, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · cases Sum.inl.inj h1; cases Sum.inr.inj h2; exact ⟨hij, hr⟩
      · exact False.elim (Sum.inl_ne_inr h1)
    · rintro ⟨hij, hr⟩; exact ⟨i, j, hij, hr, rfl⟩
  refine ⟨by rw [metricDim_zdg hp5 hq11 hpq511], card_edgeSet_zdg hp5 hq11 hpq511, hM, hM_ncard,
    hM_card, hV_card, theorem_3_3 hp5 hq11 hpq511 hM hM_ncard, fun k ↦ ?_, fun i j hij ↦ ?_⟩
  · let i : Fin 4 := ⟨k.1, by omega⟩
    let j : Fin 10 := ⟨k.1, by omega⟩
    have hmem : s(qVert hp5 hq11 hpq511 i, pVert hp5 hq11 hpq511 j) ∈ M :=
      (hmem_iff i j).mpr ⟨rfl, k.2⟩
    refine ⟨hmem, ?_, ?_⟩
    · simp only [mQVert_def, mPVert_def, subdivideEdges_adj_inl_inl, not_and, not_not]
      intro _; exact hmem
    · ext x
      simp only [mem_closedNeighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases x with v | ⟨e, he⟩
      · simp only [mQVert_def, mPVert_def, mSubdivVert_def, Sum.inl.injEq, reduceCtorEq, false_or]
        rw [((SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).subdivideEdges M).adj_comm,
          subdivideEdges_adj_inl_inr_of_subset hM.1, Sym2.mem_iff]
      · constructor
        · rintro (h | h)
          · exact Or.inr (Or.inl h)
          · rw [mSubdivVert_def] at h
            exact False.elim (not_subdivideEdges_adj_inr_inr _ _ _ _ h)
        · rintro (h | h | h)
          · rw [mQVert_def] at h; exact False.elim (Sum.inr_ne_inl h)
          · exact Or.inl h
          · rw [mPVert_def] at h; exact False.elim (Sum.inr_ne_inl h)
  · simp only [mQVert_def, mPVert_def, subdivideEdges_adj_inl_inl]
    refine ⟨qVert_adj_pVert hp5 hq11 hpq511 i j, ?_⟩
    rw [hmem_iff]; omega

/-- Summary comparison across `Γ(ℤ/(pq)ℤ)`, matching subdivisions, and `BS(Γ(ℤ/(pq)ℤ))` for
primes `p < q`: vertex counts inserted (`0`, `r`, `p - 2`, `(p - 1)(q - 1)`) and exact metric
dimensions across all six table entries. -/
theorem tab_comparison {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (Nat.card (∅ : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) = 0 ∧
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).metricDim = p + q - 4) ∧
    (∀ r ≤ p - 2, ∀ M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q)))),
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).IsMatchingSet M → M.ncard = r →
      Nat.card M = r ∧
        ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).metricDim =
          p + q - r - 4) ∧
    (∀ M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q)))),
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).IsMatchingSet M → M.ncard = p - 2 →
      Nat.card M = p - 2 ∧
        ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).metricDim = q - 2) ∧
    (Nat.card (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet = (p - 1) * (q - 1) ∧
      (2 * p - 1 ≤ q →
        (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.metricDim = q - 2) ∧
      (q = 2 * p - 3 →
        (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.metricDim = q - 1) ∧
      (p + 1 < q → q < 2 * p - 3 →
        q - 2 <
          (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.metricDim)) := by
  have hfin := finite_edgeSet_zdg hp hq
  refine ⟨⟨by simp, metricDim_zdg hp hq hpq⟩,
    fun r hr M hM hcard ↦ ⟨(natCard_eq_ncard_of_finite (hfin.subset hM.1)).trans hcard,
      thm_general_matching hp hq hpq hr hM hcard⟩,
    fun M hM hcard ↦ ⟨(natCard_eq_ncard_of_finite (hfin.subset hM.1)).trans hcard,
      theorem_3_3 hp hq hpq hM hcard⟩,
    ⟨card_edgeSet_zdg hp hq hpq, ET hp hq hpq⟩⟩

/-- Every inserted edge in a matching subdivision of size `1 ≤ r ≤ p - 2` on `Γ(ℤ/(pq)ℤ)` reduces
the metric dimension by `1`: the total reduction is `r`, and the reduction per inserted vertex is
`1`. -/
theorem prop_efficiency {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hr1 : 1 ≤ r) (hr2 : r ≤ p - 2)
    {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    (hM : (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).IsMatchingSet M)
    (hcard : M.ncard = r) :
    ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).metricDim + r =
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).metricDim ∧
    (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).metricDim -
      ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).metricDim = r ∧
    0 < Nat.card M ∧
    (((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).metricDim : ℚ) -
        (((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).metricDim : ℚ)) /
      (Nat.card M : ℚ) = 1 := by
  have hM_card : Nat.card M = r :=
    (natCard_eq_ncard_of_finite ((finite_edgeSet_zdg hp hq).subset hM.1)).trans hcard
  have hdimG := metricDim_zdg hp hq hpq
  have hdimM := thm_general_matching hp hq hpq hr2 hM hcard
  have hadd :
      ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).metricDim + r =
        (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).metricDim := by
    rw [hdimM, hdimG]; omega
  have hsub :
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).metricDim -
        ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).metricDim = r := by
    omega
  have hpos : 0 < Nat.card M := hM_card ▸ hr1
  have hrQ : (Nat.card M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hcast :
      ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).metricDim : ℚ) -
          (((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).metricDim : ℚ) =
        (Nat.card M : ℚ) := by
    have hnat :
        ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).metricDim + Nat.card M =
          (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).metricDim := by
      rw [hM_card, hadd]
    have hq := congrArg (Nat.cast (R := ℚ)) hnat
    push_cast at hq
    linarith
  refine ⟨hadd, hsub, hpos, ?_⟩
  rw [hcast, div_self hrQ]

/-- Joint non-vacuity check for `prop_efficiency` on `Γ(ℤ_55)` at `r = 1, 2, 3`. -/
theorem prop_efficiency_witness_z55 :
    let hp5 : Nat.Prime 5 := by decide
    let hq11 : Nat.Prime 11 := by decide
    let hpq511 : 5 < 11 := by decide
    ∀ r ∈ ({1, 2, 3} : Finset ℕ),
      let M := zdgMatchingSet hp5 hq11 hpq511 r
      ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).subdivideEdges M).metricDim + r =
        (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).metricDim ∧
      (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).metricDim -
        ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).subdivideEdges M).metricDim = r ∧
      0 < Nat.card M ∧
      (((SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).metricDim : ℚ) -
          (((SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).subdivideEdges M).metricDim : ℚ)) /
        (Nat.card M : ℚ) = 1 := by
  intro hp5 hq11 hpq511 r hr
  have hr1 : 1 ≤ r := by fin_cases hr <;> decide
  have hr2 : r ≤ 5 - 2 := by fin_cases hr <;> decide
  exact prop_efficiency hp5 hq11 hpq511 hr1 hr2 (isMatchingSet_zdgMatchingSet hp5 hq11 hpq511 r)
    (ncard_zdgMatchingSet hp5 hq11 hpq511 (by omega))

/-- For odd primes `p < q` with `2 * p - 1 ≤ q`, the barycentric subdivision `BS(Γ(ℤ/(pq)ℤ))`
and any matching subdivision of size `p - 2` both have metric dimension `q - 2`, while the
matching subdivision inserts strictly fewer vertices in the ratio `(p - 1)(q - 1) / (p - 2)`. -/
theorem cor_barycentric_efficiency {p q : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hq : q.Prime)
    (hpq : p < q) (h2pq : 2 * p - 1 ≤ q)
    {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    (hM : (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).IsMatchingSet M)
    (hcard : M.ncard = p - 2) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.metricDim = q - 2 ∧
    ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).metricDim = q - 2 ∧
    0 < Nat.card M ∧
    Nat.card M < Nat.card (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet ∧
    (Nat.card (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet : ℚ) / (Nat.card M : ℚ) =
      (((p : ℚ) - 1) * ((q : ℚ) - 1)) / ((p : ℚ) - 2) := by
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨k, rfl⟩; have := hp.two_le; omega
  have hq5 : 5 ≤ q := by omega
  have hM_card : Nat.card M = p - 2 :=
    (natCard_eq_ncard_of_finite ((finite_edgeSet_zdg hp hq).subset hM.1)).trans hcard
  have hE_card := card_edgeSet_zdg hp hq hpq
  have hpos : 0 < Nat.card M := by omega
  have hlt : Nat.card M < Nat.card (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet := by
    rw [hM_card, hE_card]
    calc p - 2 < p - 1 := by omega
      _ = (p - 1) * 1 := (mul_one _).symm
      _ ≤ (p - 1) * (q - 1) := Nat.mul_le_mul_left _ (by omega)
  have hcastE :
      (Nat.card (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet : ℚ) =
        ((p : ℚ) - 1) * ((q : ℚ) - 1) := by
    rw [hE_card, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
  have hcastM : (Nat.card M : ℚ) = (p : ℚ) - 2 := by
    rw [hM_card, Nat.cast_sub (by omega)]
    norm_num
  refine ⟨(ET hp hq hpq).1 h2pq, theorem_3_3 hp hq hpq hM hcard, hpos, hlt, ?_⟩
  rw [hcastE, hcastM]

/-- Joint non-vacuity check for `cor_barycentric_efficiency` on `Γ(ℤ_55)` (`p = 5, q = 11`). -/
theorem cor_barycentric_efficiency_witness_z55 :
    let hp5 : Nat.Prime 5 := by decide
    let hq11 : Nat.Prime 11 := by decide
    let hpq511 : 5 < 11 := by decide
    let M := zdgMatchingSet hp5 hq11 hpq511 3
    (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).barycentricSubdivision.metricDim = 9 ∧
    ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).subdivideEdges M).metricDim = 9 ∧
    0 < Nat.card M ∧
    Nat.card M < Nat.card (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).edgeSet ∧
    (Nat.card (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).edgeSet : ℚ) / (Nat.card M : ℚ) =
      (40 : ℚ) / 3 := by
  have hp5 : Nat.Prime 5 := by decide
  have hq11 : Nat.Prime 11 := by decide
  have hpq511 : 5 < 11 := by decide
  have h := cor_barycentric_efficiency hp5 (by decide) hq11 hpq511 (by decide)
    (isMatchingSet_zdgMatchingSet hp5 hq11 hpq511 3)
    (ncard_zdgMatchingSet hp5 hq11 hpq511 (by decide))
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  rw [h.2.2.2.2]
  norm_num

/-- Network-localization comparison on `Γ(ℤ_55)` (`p = 5, q = 11`): `dim(Γ(ℤ_55)) = 12`, a
`3`-edge matching subdivision reduces the metric dimension by `3` to `9`, and `BS(Γ(ℤ_55))`
achieves the same metric dimension `9` using `40` inserted vertices instead of `3`. -/
theorem ex_localization_cost :
    let hp5 : Nat.Prime 5 := by decide
    let hq11 : Nat.Prime 11 := by decide
    let hpq511 : 5 < 11 := by decide
    let M := zdgMatchingSet hp5 hq11 hpq511 3
    (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).metricDim = 12 ∧
    ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).subdivideEdges M).metricDim = 9 ∧
    (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).barycentricSubdivision.metricDim = 9 ∧
    Nat.card M = 3 ∧
    (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).metricDim -
      ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).subdivideEdges M).metricDim = 3 ∧
    Nat.card (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).edgeSet = 40 ∧
    Nat.card M < Nat.card (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).edgeSet ∧
    (Nat.card (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).edgeSet : ℚ) / (Nat.card M : ℚ) =
      (40 : ℚ) / 3 := by
  have hp5 : Nat.Prime 5 := by decide
  have hq11 : Nat.Prime 11 := by decide
  have hpq511 : 5 < 11 := by decide
  have hcor := cor_barycentric_efficiency_witness_z55
  have hdimG : (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).metricDim = 12 :=
    metricDim_zdg hp5 hq11 hpq511
  have hM3 : Nat.card (zdgMatchingSet hp5 hq11 hpq511 3) = 3 :=
    (natCard_eq_ncard_of_finite ((finite_edgeSet_zdg hp5 hq11).subset
      (isMatchingSet_zdgMatchingSet hp5 hq11 hpq511 3).1)).trans
      (ncard_zdgMatchingSet hp5 hq11 hpq511 (by decide))
  refine ⟨hdimG, hcor.2.1, hcor.1, hM3, ?_, card_edgeSet_zdg hp5 hq11 hpq511,
    hcor.2.2.2.1, hcor.2.2.2.2⟩
  rw [hdimG, hcor.2.1]

end SectionFourApplications

end Papers.arxiv_2609_09896
