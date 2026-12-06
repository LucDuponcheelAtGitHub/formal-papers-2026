module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anushko Chattopadhyay, Ambuj, Rakesh Das,
   Smritikana Patra, Chitrak Roychowdhury, Manik Banik, Amit Mukherjee, "Conclusive
   Identification Via Noisy Classical Channel: Superactivation and Quantum Advantage",
   arXiv:2604.00089 (v1), https://arxiv.org/abs/2604.00089v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.Ramsey.FriendshipGraph
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2604_00089.Defs

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Unbounded Superactivation of Conclusive Identification

Formalization of arbitrarily large superactivation of conclusive identification over SNFC channels
whose support graphs are cycles $\mathtt{C}_n$, wheels $\mathtt{W}_n$, friendship graphs
$\mathtt{F}_n$, star graphs $\mathtt{St}_n$, and bipartite Turán graphs $\mathtt{T}_{n,2}$
(`arXiv:2604.00089v1`), proved under standard Lean axioms.

## Main declarations

- **Cycle graphs ($\mathtt{C}_n$)**: `not_isIsolated_cycleGraph`, `chromaticNumber_cycleGraph`,
  `chromaticNumber_toNat_cycleGraph`, `theo2_cycleGraph`, `theo2_superactivationGap_tendsto`,
  `theo2_superactivationGap_unbounded`, `cycleGraph_seven_mod3_not_proper`.
- **Single-shot zero-error capacity of $\mathtt{C}_n$**: `confusabilityGraph_cycleGraph_adj_iff`,
  `ediam_cycleGraph_le_two_of_le_five`, `indepNum_confusabilityGraph_cycleGraph`,
  `prop2_singleShotZeroErrorCap_cycleGraph`, `prop2_singleShotZeroErrorCap_cycleGraph_pos`.
- **Wheel graphs ($\mathtt{W}_n$)**: `ediam_wheelGraph_le_two`, `diam_wheelGraph`,
  `colorable_wheelGraph_succ_iff`, `chromaticNumber_wheelGraph`,
  `chromaticNumber_toNat_wheelGraph`, `theo3_wheelGraph`,
  `theo3_wheelGraph_superactivationGap_parity`, `theo3_superactivationGap_tendsto`,
  `theo3_superactivationGap_unbounded`, `appendixA2_wheelGraph_parity_counterexample`.
- **Friendship, Star, and Turán graphs ($\mathtt{F}_n, \mathtt{St}_n, \mathtt{T}_{n,2}$)**:
  diameter, non-isolation, chromatic number, independence number, SNFC summaries
  (`appendixA2_friendshipGraph`, `appendixA2_starGraph`, `appendixA2_turanGraph`), unboundedness
  and divergence theorems, and Table 4 discrepancy counterexamples
  (`table3_friendshipGraph_indepNum_counterexample`,
  `table3_starGraph_indepNum_counterexample`, `table3_turanGraph_indepNum_counterexample`).

## Source correspondence

In `arXiv.tex` (`arXiv:2604.00089v1`):
- Section 3.4, Theorem 2 (`arXiv.tex:581–622`): `theo2_cycleGraph`,
  `theo2_superactivationGap_tendsto`, `theo2_superactivationGap_unbounded`.
- Section 3.4, Proposition 2 (`arXiv.tex:626–655`): `indepNum_confusabilityGraph_cycleGraph`,
  `prop2_singleShotZeroErrorCap_cycleGraph`, `prop2_singleShotZeroErrorCap_cycleGraph_pos`.
- Section 3.4, Fig. 5 & Theorem 3 (`arXiv.tex:676–737`): `diam_wheelGraph`,
  `chromaticNumber_wheelGraph`, `theo3_wheelGraph`, `theo3_superactivationGap_tendsto`,
  `theo3_superactivationGap_unbounded`.
- Appendix A2 & Table 4 (`arXiv.tex:1678–1724`, fourth compiled table):
  `appendixA2_friendshipGraph`, `appendixA2_starGraph`, `appendixA2_turanGraph`, and the
  verified discrepancy counterexamples.

## Formalization notes

- Proof of Theorem 2 Case 2 (`arXiv.tex:612`) and Theorem 3 Case 2 (`arXiv.tex:722`) claim
  $x \mapsto x \bmod 3$ is a proper $3$-coloring of every odd cycle $\mathtt{C}_n$; this fails
  when $n \equiv 1 \pmod 3$, e.g. $n = 7$ (`cycleGraph_seven_mod3_not_proper`), while the theorem
  statements remain valid.
- Appendix A2 text (`arXiv.tex:1680`) swaps the parity cases for $\mathtt{W}_n$, claiming
  $\Delta(N_n) = n - 2$ for odd $n$ and $n - 3$ for even $n$, opposite to Theorem 3(iv)
  (refuted at $n = 4$ by `appendixA2_wheelGraph_parity_counterexample`).
- Appendix A2 Table 4 (`arXiv.tex:1716`) copies the chromatic-number row $(3, 3, 2, 2, 2, 2)$ into
  the independence-number row $\alpha$; the actual values are $\alpha(\mathtt{F}_n) = n$,
  $\alpha(\mathtt{St}_n) = n$, and $\alpha(\mathtt{T}_{n,2}) = \lceil n/2 \rceil$ (refuted by
  `table3_*_indepNum_counterexample`).
-/

public section

namespace Papers.arxiv_2604_00089

open InformationTheory
open scoped SimpleGraph

/-! ### Private Auxiliary Lemmas -/

private lemma chromaticNumber_eq_nat_of_colorable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : G.Colorable (k + 1)) (hnot : ¬ G.Colorable k) :
    G.chromaticNumber = (k + 1 : ℕ) := by
  apply le_antisymm hk.chromaticNumber_le
  by_contra hlt
  push Not at hlt
  have hle : G.chromaticNumber ≤ k :=
    (ENat.lt_add_one_iff (ENat.natCast_ne_top k)).mp (by simpa using hlt)
  have hne : G.chromaticNumber ≠ ⊤ := (lt_of_le_of_lt hle (ENat.natCast_lt_top k)).ne
  have htoNat : G.chromaticNumber.toNat ≤ k := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]; exact hle
  exact hnot ((G.colorable_of_chromaticNumber_ne_top hne).mono htoNat)

private lemma not_colorable_one_of_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) : ¬ G.Colorable 1 :=
  fun ⟨C⟩ ↦ C.valid h (Subsingleton.elim (C u) (C v))

private lemma ediam_le_two_of_universal {V : Type*} {G : SimpleGraph V} (u : V)
    (hu : ∀ v : V, u ≠ v → G.Adj u v) : G.ediam ≤ 2 := by
  have hecc : G.eccent u ≤ 1 := (SimpleGraph.eccent_le_one_iff u).mpr hu
  calc
    G.ediam ≤ 2 * G.eccent u := SimpleGraph.ediam_le_two_mul_eccent u
    _ ≤ 2 * 1 := by gcongr
    _ = 2 := mul_one 2

private lemma diam_eq_ite_of_ediam_le_two {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hed : G.ediam ≤ 2) {P : Prop} [Decidable P] (htop : G = ⊤ ↔ P) :
    G.diam = if P then 1 else 2 := by
  have hne_top : G.ediam ≠ ⊤ := (lt_of_le_of_lt hed (ENat.natCast_lt_top 2)).ne
  have hle2 : G.diam ≤ 2 := by
    exact_mod_cast ((G.natCast_diam_eq_ediam_iff.mpr hne_top).symm ▸ hed : (G.diam : ℕ∞) ≤ 2)
  have hne0 : G.diam ≠ 0 := SimpleGraph.diam_ne_zero_of_ediam_ne_top hne_top
  have h1 : G.diam = 1 ↔ P := SimpleGraph.diam_eq_one.trans htop
  split_ifs with hP
  · exact h1.mpr hP
  · have hne1 : G.diam ≠ 1 := fun h ↦ hP (h1.mp h)
    omega

private lemma snfc_diam_le_two_summary {X : Type*} [Fintype X] [Nonempty X]
    {N : DiscreteChannel X X} (hN : IsSNFC N) {β m : ℕ}
    (hed : (supportGraph N).ediam ≤ 2) (hiso : ∀ x : X, ¬ (supportGraph N).IsIsolated x)
    (hchi : (supportGraph N).chromaticNumber.toNat = β) (hcard : Fintype.card X = m) :
    confusabilityGraph N = ⊤ ∧ singleShotZeroErrorCap N = 0 ∧ ciUnassisted N = 0 ∧
      ciClassicalAssisted ⟨N, hN⟩ β = m ∧ (∀ k < β, ciClassicalAssisted ⟨N, hN⟩ k < m) ∧
      superactivationGap ⟨N, hN⟩ = m - β := by
  have htop := (prop3_confusabilityGraph_eq_top_iff_ediam_le_two hN).mpr hed
  have hth1 := theo1_ciClassicalAssisted_chromaticNumber hN
  rw [hchi, hcard] at hth1
  exact ⟨htop, (singleShotZeroErrorCap_eq_zero_iff_confusabilityGraph_eq_top N).mpr htop,
    (ciUnassisted_eq_zero_iff_no_isolated hN).mpr hiso, hth1.1, hth1.2,
    by rw [superactivationGap_eq_card_sub_chromaticNumber hN, hchi, hcard]⟩

private lemma exists_ge_of_tendsto_atTop {f : ℕ → ℕ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) (n₀ : ℕ) :
    ∀ M : ℕ, ∃ n ≥ n₀, M ≤ f n := fun M ↦ by
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hf M
  exact ⟨max N n₀, le_max_right _ _, hN _ (le_max_left _ _)⟩

/-! ### 1. Cycle Graphs and Arbitrary-Gap Superactivation -/

section CycleGraph

/-- Every vertex of the cycle graph on $n \ge 3$ vertices is non-isolated. -/
theorem not_isIsolated_cycleGraph {n : ℕ} (hn : 3 ≤ n) (x : Fin n) :
    ¬ (SimpleGraph.cycleGraph n).IsIsolated x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact fun hiso ↦ hiso (x + 1) (SimpleGraph.cycleGraph_adj.mpr (Or.inr (by abel)))

/-- The chromatic number of the cycle graph on $n \ge 3$ vertices is $2$ when $n$ is even and
$3$ when $n$ is odd. -/
theorem chromaticNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).chromaticNumber = if Even n then 2 else 3 := by
  split_ifs with he
  · exact SimpleGraph.chromaticNumber_cycleGraph_of_even n (by omega) he
  · exact SimpleGraph.chromaticNumber_cycleGraph_of_odd n (by omega) (Nat.not_even_iff_odd.mp he)

/-- Natural-number chromatic number of the cycle graph on $n \ge 3$ vertices. -/
theorem chromaticNumber_toNat_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).chromaticNumber.toNat = if Even n then 2 else 3 := by
  rw [chromaticNumber_cycleGraph hn]; split_ifs <;> rfl

/-- Conclusive identification and superactivation gap for an SNFC channel whose support graph is
the cycle graph on $n \ge 3$ vertices. -/
theorem theo2_cycleGraph {n : ℕ} (hn : 3 ≤ n) {N : DiscreteChannel (Fin n) (Fin n)}
    (hN : IsSNFC N) (hS : supportGraph N = SimpleGraph.cycleGraph n) :
    ciUnassisted N = 0 ∧
      ciClassicalAssisted ⟨N, hN⟩ (if Even n then 2 else 3) = n ∧
      (∀ k < (if Even n then 2 else 3), ciClassicalAssisted ⟨N, hN⟩ k < n) ∧
      superactivationGap ⟨N, hN⟩ = n - (if Even n then 2 else 3) := by
  have hchi : (supportGraph N).chromaticNumber.toNat = if Even n then 2 else 3 := by
    rw [hS, chromaticNumber_toNat_cycleGraph hn]
  have hth1 := theo1_ciClassicalAssisted_chromaticNumber hN
  rw [hchi, Fintype.card_fin] at hth1
  exact ⟨(ciUnassisted_eq_zero_iff_no_isolated hN).mpr (hS ▸ not_isIsolated_cycleGraph hn),
    hth1.1, hth1.2,
    by rw [superactivationGap_eq_card_sub_chromaticNumber hN, hchi, Fintype.card_fin]⟩

/-- The superactivation gap of cycle-graph SNFC channels diverges to $+\infty$ as $n \to \infty$. -/
theorem theo2_superactivationGap_tendsto :
    Filter.Tendsto (fun n ↦
        superactivationGap ⟨snfcOfGraph (SimpleGraph.cycleGraph n), isSNFC_snfcOfGraph _⟩)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  refine fun M ↦ ⟨M + 3, fun n hn ↦ ?_⟩
  have h := (theo2_cycleGraph (n := n) (by omega)
    (isSNFC_snfcOfGraph _) (supportGraph_snfcOfGraph _)).2.2.2
  rw [h]; split_ifs <;> omega

/-- The superactivation gap along cycle-graph SNFC channels exceeds every natural threshold. -/
theorem theo2_superactivationGap_unbounded :
    ∀ M : ℕ, ∃ n ≥ 3,
      M ≤ superactivationGap ⟨snfcOfGraph (SimpleGraph.cycleGraph n), isSNFC_snfcOfGraph _⟩ :=
  exists_ge_of_tendsto_atTop theo2_superactivationGap_tendsto 3

/-- Explicit counterexample showing that the residue map $i \mapsto i \bmod 3$ is not a proper
$3$-coloring of the $7$-cycle, as the adjacent vertices $6$ and $0$ receive the same color. -/
theorem cycleGraph_seven_mod3_not_proper :
    let f : Fin 7 → Fin 3 := fun i ↦ ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩
    (SimpleGraph.cycleGraph 7).Adj 6 0 ∧ f 6 = f 0 :=
  ⟨SimpleGraph.cycleGraph_adj.mpr (Or.inr (by decide)), by decide⟩

end CycleGraph

/-! ### 2. Single-Shot Zero-Error Capacity of Cycle-Graph SNFC Channels -/

section CycleZeroErrorCapacity

private lemma fin_val_one (m : ℕ) : (1 : Fin (m + 3)).val = 1 :=
  Nat.mod_eq_of_lt (a := 1) (by omega)

private lemma fin_val_two (m : ℕ) : (2 : Fin (m + 3)).val = 2 :=
  Nat.mod_eq_of_lt (a := 2) (by omega)

private lemma fin_one_add_one (m : ℕ) : (1 : Fin (m + 3)) + 1 = 2 :=
  Fin.ext (by rw [Fin.val_add, fin_val_one, fin_val_two]; exact Nat.mod_eq_of_lt (by omega))

private lemma fin_two_sub_one (m : ℕ) : (2 : Fin (m + 3)) - 1 = 1 :=
  (eq_sub_of_add_eq (fin_one_add_one m).symm).symm

private lemma fin_one_ne_zero (m : ℕ) : (1 : Fin (m + 3)) ≠ 0 := fun h ↦ by
  have hv := congrArg Fin.val h; rw [fin_val_one] at hv; simp at hv

private lemma fin_two_ne_zero (m : ℕ) : (2 : Fin (m + 3)) ≠ 0 := fun h ↦ by
  have hv := congrArg Fin.val h; rw [fin_val_two] at hv; simp at hv

/-- For an SNFC channel with cycle support graph $\mathtt{C}_{m+3}$, two vertices are adjacent in
the confusability graph iff they are distinct and differ by $\pm 1$ or $\pm 2$ modulo $m + 3$. -/
theorem confusabilityGraph_cycleGraph_adj_iff {m : ℕ}
    {N : DiscreteChannel (Fin (m + 3)) (Fin (m + 3))} (hN : IsSNFC N)
    (hS : supportGraph N = SimpleGraph.cycleGraph (m + 3)) (u v : Fin (m + 3)) :
    (confusabilityGraph N).Adj u v ↔
      u ≠ v ∧ (u - v = 1 ∨ v - u = 1 ∨ u - v = 2 ∨ v - u = 2) := by
  constructor
  · intro hadj
    have hne : u ≠ v := hadj.ne
    refine ⟨hne, ?_⟩
    rw [prop1_confusabilityGraph_adj_iff_common_closed_neighbor hN hne, hS] at hadj
    obtain ⟨y, hu, hv⟩ := hadj
    rcases hu with rfl | huy <;> rcases hv with rfl | hvy
    · exact absurd rfl hne
    · rcases SimpleGraph.cycleGraph_adj.mp hvy with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · rcases SimpleGraph.cycleGraph_adj.mp huy with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases SimpleGraph.cycleGraph_adj.mp huy with h1 | h1 <;>
        rcases SimpleGraph.cycleGraph_adj.mp hvy with h2 | h2
      · exact absurd (sub_left_inj.mp (h1.trans h2.symm)) hne
      · exact Or.inr (Or.inr (Or.inl (by
          calc u - v = (u - y) + (y - v) := by abel
            _ = 1 + 1 := by rw [h1, h2]
            _ = 2 := fin_one_add_one m)))
      · exact Or.inr (Or.inr (Or.inr (by
          calc v - u = (v - y) + (y - u) := by abel
            _ = 1 + 1 := by rw [h2, h1]
            _ = 2 := fin_one_add_one m)))
      · exact absurd (sub_right_inj.mp (h1.trans h2.symm)) hne
  · rintro ⟨hne, h⟩
    rw [prop1_confusabilityGraph_adj_iff_common_closed_neighbor hN hne, hS]
    rcases h with h | h | h | h
    · exact ⟨v, Or.inr (SimpleGraph.cycleGraph_adj.mpr (Or.inl h)), Or.inl rfl⟩
    · exact ⟨v, Or.inr (SimpleGraph.cycleGraph_adj.mpr (Or.inr h)), Or.inl rfl⟩
    · exact ⟨v + 1, Or.inr (SimpleGraph.cycleGraph_adj.mpr (Or.inl
        (by calc u - (v + 1) = (u - v) - 1 := by abel
          _ = 2 - 1 := by rw [h]
          _ = 1 := fin_two_sub_one m))),
        Or.inr (SimpleGraph.cycleGraph_adj.mpr (Or.inr (by abel)))⟩
    · exact ⟨u + 1, Or.inr (SimpleGraph.cycleGraph_adj.mpr (Or.inr (by abel))),
        Or.inr (SimpleGraph.cycleGraph_adj.mpr (Or.inl
          (by calc v - (u + 1) = (v - u) - 1 := by abel
            _ = 2 - 1 := by rw [h]
            _ = 1 := fin_two_sub_one m)))⟩

/-- Every cycle graph on $3 \le n \le 5$ vertices has extended diameter at most $2$. -/
theorem ediam_cycleGraph_le_two_of_le_five {n : ℕ} (hn3 : 3 ≤ n) (hn5 : n ≤ 5) :
    (SimpleGraph.cycleGraph n).ediam ≤ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn3
  have htop : confusabilityGraph (snfcOfGraph (SimpleGraph.cycleGraph (m + 3))) = ⊤ := by
    ext u v
    rw [confusabilityGraph_cycleGraph_adj_iff (isSNFC_snfcOfGraph _) (supportGraph_snfcOfGraph _)]
    simp only [SimpleGraph.top_adj, and_iff_left_iff_imp]
    intro hne
    have hval0 : (u - v).val ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (Fin.ext h0))
    have hmod : ((v - u).val + (u - v).val) % (m + 3) = 0 := by
      rw [← Fin.val_add, show (v - u) + (u - v) = 0 by abel]; rfl
    have hlt1 := (u - v).isLt; have hlt2 := (v - u).isLt
    have hcases : (u - v).val = 1 ∨ (v - u).val = 1 ∨ (u - v).val = 2 ∨ (v - u).val = 2 := by
      have hm : m ≤ 2 := by omega
      interval_cases m <;> omega
    rcases hcases with h | h | h | h
    · exact Or.inl (Fin.ext (h.trans (fin_val_one m).symm))
    · exact Or.inr (Or.inl (Fin.ext (h.trans (fin_val_one m).symm)))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext (h.trans (fin_val_two m).symm))))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext (h.trans (fin_val_two m).symm))))
  have hed := (prop3_confusabilityGraph_eq_top_iff_ediam_le_two
    (isSNFC_snfcOfGraph (SimpleGraph.cycleGraph (m + 3)))).mp htop
  rwa [supportGraph_snfcOfGraph] at hed

private lemma indepNum_confusabilityGraph_cycleGraph_eq_div {n : ℕ} (hn : 3 ≤ n)
    {N : DiscreteChannel (Fin n) (Fin n)} (hN : IsSNFC N)
    (hS : supportGraph N = SimpleGraph.cycleGraph n) :
    (confusabilityGraph N).indepNum = n / 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  apply le_antisymm
  · obtain ⟨S, hSind, hScard⟩ := (confusabilityGraph N).exists_isNIndepSet_indepNum
    rw [← hScard]
    let S₁ : Finset (Fin (m + 3)) := S.image (· + 1)
    let S₂ : Finset (Fin (m + 3)) := S.image (· + 2)
    have hcard₁ : S₁.card = S.card := Finset.card_image_of_injective S fun _ _ ↦ add_right_cancel
    have hcard₂ : S₂.card = S.card := Finset.card_image_of_injective S fun _ _ ↦ add_right_cancel
    have hdisj01 : Disjoint S S₁ := Finset.disjoint_left.mpr fun z hzS hz1 ↦ by
      rcases Finset.mem_image.mp hz1 with ⟨y, hyS, rfl⟩
      have hsub : (y + 1) - y = 1 := by abel
      have hne : y + 1 ≠ y :=
        fun h ↦ fin_one_ne_zero m (by rw [h, sub_self] at hsub; exact hsub.symm)
      exact hSind hzS hyS hne
        ((confusabilityGraph_cycleGraph_adj_iff hN hS _ _).mpr ⟨hne, Or.inl hsub⟩)
    have hdisj02 : Disjoint S S₂ := Finset.disjoint_left.mpr fun z hzS hz2 ↦ by
      rcases Finset.mem_image.mp hz2 with ⟨y, hyS, rfl⟩
      have hsub : (y + 2) - y = 2 := by abel
      have hne : y + 2 ≠ y :=
        fun h ↦ fin_two_ne_zero m (by rw [h, sub_self] at hsub; exact hsub.symm)
      exact hSind hzS hyS hne
        ((confusabilityGraph_cycleGraph_adj_iff hN hS _ _).mpr ⟨hne, Or.inr (Or.inr (Or.inl hsub))⟩)
    have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
      rcases Finset.mem_image.mp hz1 with ⟨x, hxS, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨y, hyS, hxy⟩
      have hsub : x - y = 1 := by
        calc x - y = (x + 1) - (y + 1) := by abel
          _ = (y + 2) - (y + 1) := by rw [← hxy]
          _ = 2 - 1 := by abel
          _ = 1 := fin_two_sub_one m
      have hne : x ≠ y := fun h ↦ fin_one_ne_zero m (by rw [h, sub_self] at hsub; exact hsub.symm)
      exact hSind hxS hyS hne
        ((confusabilityGraph_cycleGraph_adj_iff hN hS _ _).mpr ⟨hne, Or.inl hsub⟩)
    have hunion : (S ∪ S₁ ∪ S₂).card = 3 * S.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩),
        Finset.card_union_of_disjoint hdisj01, hcard₁, hcard₂]; ring
    have hle : (S ∪ S₁ ∪ S₂).card ≤ m + 3 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin (m + 3))
    omega
  · let f : Fin ((m + 3) / 3) → Fin (m + 3) := fun k ↦ ⟨3 * k.val, by omega⟩
    have hf_inj : Function.Injective f := fun a b hab ↦
      Fin.ext (by have hv := congrArg Fin.val hab; dsimp [f] at hv; omega)
    let T : Finset (Fin (m + 3)) := Finset.univ.image f
    have hTcard : T.card = (m + 3) / 3 := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    have hTind : (confusabilityGraph N).IsIndepSet (T : Set (Fin (m + 3))) := by
      intro x hx y hy hne hadj
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, _, rfl⟩
      have hab : a.val ≠ b.val := fun h ↦ hne (congrArg f (Fin.ext h))
      have hsub_ne : ∀ {p q : Fin ((m + 3) / 3)}, p.val ≠ q.val →
          f p - f q ≠ 1 ∧ f p - f q ≠ 2 := fun {p q} hpq ↦ by
        have hval : (f p - f q).val = ((m + 3) - 3 * q.val + 3 * p.val) % (m + 3) := by
          simp [f, Fin.val_sub]
        have hp3 : 3 * p.val + 3 ≤ m + 3 := by omega
        have hq3 : 3 * q.val + 3 ≤ m + 3 := by omega
        have hmod : (f p - f q).val =
            if q.val ≤ p.val then 3 * p.val - 3 * q.val else (m + 3) - 3 * q.val + 3 * p.val := by
          rw [hval]
          split_ifs with hle
          · rw [show (m + 3) - 3 * q.val + 3 * p.val = (m + 3) + (3 * p.val - 3 * q.val) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          · exact Nat.mod_eq_of_lt (by omega)
        refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
        · have hv := congrArg Fin.val h1; rw [hmod, fin_val_one] at hv; split_ifs at hv <;> omega
        · have hv := congrArg Fin.val h2; rw [hmod, fin_val_two] at hv; split_ifs at hv <;> omega
      rcases ((confusabilityGraph_cycleGraph_adj_iff hN hS (f a) (f b)).mp hadj).2 with
        h | h | h | h
      · exact (hsub_ne hab).1 h
      · exact (hsub_ne (Ne.symm hab)).1 h
      · exact (hsub_ne hab).2 h
      · exact (hsub_ne (Ne.symm hab)).2 h
    simpa [hTcard] using hTind.card_le_indepNum

/-- Exact independence number of the confusability graph of an SNFC channel with cycle support
graph $\mathtt{C}_n$ ($n \ge 3$): $1$ for $n \le 5$ and $\lfloor n/3 \rfloor$ for $n \ge 6$. -/
theorem indepNum_confusabilityGraph_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    {N : DiscreteChannel (Fin n) (Fin n)} (hN : IsSNFC N)
    (hS : supportGraph N = SimpleGraph.cycleGraph n) :
    (confusabilityGraph N).indepNum = if n ≤ 5 then 1 else n / 3 := by
  rw [indepNum_confusabilityGraph_cycleGraph_eq_div hn hN hS]; split_ifs <;> omega

/-- Exact single-shot zero-error capacity of an SNFC channel with cycle support graph
$\mathtt{C}_n$ ($n \ge 3$): $0$ for $n \le 5$ and $\log_2 \lfloor n/3 \rfloor$ for $n \ge 6$. -/
theorem prop2_singleShotZeroErrorCap_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    {N : DiscreteChannel (Fin n) (Fin n)} (hN : IsSNFC N)
    (hS : supportGraph N = SimpleGraph.cycleGraph n) :
    singleShotZeroErrorCap N =
      if n ≤ 5 then 0 else Real.logb 2 ((n / 3 : ℕ) : ℝ) := by
  rw [singleShotZeroErrorCap_def, indepNum_confusabilityGraph_cycleGraph hn hN hS]
  split_ifs
  · simp
  · rfl

/-- For $n \ge 6$, any SNFC channel with cycle support graph $\mathtt{C}_n$ has strictly positive
single-shot zero-error capacity. -/
theorem prop2_singleShotZeroErrorCap_cycleGraph_pos {n : ℕ} (hn : 6 ≤ n)
    {N : DiscreteChannel (Fin n) (Fin n)} (hN : IsSNFC N)
    (hS : supportGraph N = SimpleGraph.cycleGraph n) :
    0 < singleShotZeroErrorCap N := by
  rw [prop2_singleShotZeroErrorCap_cycleGraph (by omega) hN hS, ite_eq_right_iff.mpr (by omega)]
  exact Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n / 3))

end CycleZeroErrorCapacity

/-! ### 3. Wheel Graphs: Unbounded Superactivation with Zero Zero-Error Capacity -/

section WheelGraph

/-- Every wheel graph $\mathtt{W}_n$ has extended diameter at most $2$ (via the universal hub). -/
theorem ediam_wheelGraph_le_two (n : ℕ) : (SimpleGraph.wheelGraph n).ediam ≤ 2 :=
  ediam_le_two_of_universal none fun v hne ↦ by
    cases v with
    | none => exact absurd rfl hne
    | some i => exact SimpleGraph.wheelGraph_adj_none_some n i

/-- For $n \ge 3$, the diameter of the wheel graph $\mathtt{W}_n$ is $1$ for $n = 3$ and $2$ for
$n > 3$. -/
theorem diam_wheelGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.wheelGraph n).diam = if n = 3 then 1 else 2 := by
  have : Nontrivial (Option (Fin n)) := ⟨⟨none, some ⟨0, by omega⟩, by simp⟩⟩
  refine diam_eq_ite_of_ediam_le_two (ediam_wheelGraph_le_two n) ?_
  rw [SimpleGraph.wheelGraph_eq_top_iff]; omega

/-- Adding the universal hub to $\mathtt{C}_n$ shifts colorability by exactly one color:
$\mathtt{W}_n$ is $(k + 1)$-colorable iff $\mathtt{C}_n$ is $k$-colorable. -/
theorem colorable_wheelGraph_succ_iff (n k : ℕ) :
    (SimpleGraph.wheelGraph n).Colorable (k + 1) ↔ (SimpleGraph.cycleGraph n).Colorable k := by
  constructor
  · rintro ⟨C⟩
    have hcard : Fintype.card {c : Fin (k + 1) // c ≠ C none} = k := by
      have h1 := Fintype.card_subtype_compl (fun c : Fin (k + 1) ↦ c = C none)
      rw [Fintype.card_fin, Fintype.card_subtype_eq] at h1; simp [h1]
    let e : {c : Fin (k + 1) // c ≠ C none} ≃ Fin k := Fintype.equivFinOfCardEq hcard
    refine ⟨SimpleGraph.Coloring.mk
      (fun i ↦ e ⟨C (some i), fun h ↦ C.valid (SimpleGraph.wheelGraph_adj_some_none n i) h⟩)
      fun {i j} hadj hcol ↦ C.valid ((SimpleGraph.wheelGraph_adj_some_some n i j).mpr hadj)
        (congrArg Subtype.val (e.injective hcol))⟩
  · rintro ⟨C⟩
    refine ⟨SimpleGraph.Coloring.mk
      (fun x ↦ match x with | none => Fin.last k | some i => (C i).castSucc)
      fun {x y} hadj hcol ↦ ?_⟩
    rcases x with _ | i <;> rcases y with _ | j
    · exact SimpleGraph.wheelGraph_adj_none_none n hadj
    · exact (Fin.castSucc_lt_last (C j)).ne' hcol
    · exact (Fin.castSucc_lt_last (C i)).ne hcol
    · exact C.valid ((SimpleGraph.wheelGraph_adj_some_some n i j).mp hadj)
        (Fin.castSucc_injective k hcol)

/-- The chromatic number of the wheel graph $\mathtt{W}_n$ ($n \ge 3$) is $3$ for even $n$ and
$4$ for odd $n$. -/
theorem chromaticNumber_wheelGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.wheelGraph n).chromaticNumber = if Even n then 3 else 4 := by
  have hcycle := chromaticNumber_cycleGraph hn
  split_ifs with he
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd he h] at hcycle
    exact chromaticNumber_eq_nat_of_colorable
      ((colorable_wheelGraph_succ_iff n 2).mpr (SimpleGraph.IsBipartite.cycleGraph_of_even he))
      (fun h2 ↦ by
        have hle := ((colorable_wheelGraph_succ_iff n 1).mp h2).chromaticNumber_le
        rw [hcycle] at hle; norm_num at hle)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he] at hcycle
    have hcol3 : (SimpleGraph.cycleGraph n).Colorable 3 := by
      have h := (SimpleGraph.cycleGraph n).colorable_chromaticNumber_of_fintype
      rwa [hcycle] at h
    exact chromaticNumber_eq_nat_of_colorable
      ((colorable_wheelGraph_succ_iff n 3).mpr hcol3)
      (fun h3 ↦ by
        have hle := ((colorable_wheelGraph_succ_iff n 2).mp h3).chromaticNumber_le
        rw [hcycle] at hle; norm_num at hle)

/-- Natural-number chromatic number of the wheel graph $\mathtt{W}_n$ ($n \ge 3$). -/
theorem chromaticNumber_toNat_wheelGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.wheelGraph n).chromaticNumber.toNat = if Even n then 3 else 4 := by
  rw [chromaticNumber_wheelGraph hn]; split_ifs <;> rfl

/-- Zero single-shot zero-error capacity, zero unassisted conclusive identification, optimal
classical assistance, and exact superactivation gap for an SNFC channel with wheel support graph
$\mathtt{W}_n$ ($n \ge 3$). -/
theorem theo3_wheelGraph {n : ℕ} (hn : 3 ≤ n)
    {N : DiscreteChannel (Option (Fin n)) (Option (Fin n))} (hN : IsSNFC N)
    (hS : supportGraph N = SimpleGraph.wheelGraph n) :
    confusabilityGraph N = ⊤ ∧
      singleShotZeroErrorCap N = 0 ∧
      ciUnassisted N = 0 ∧
      ciClassicalAssisted ⟨N, hN⟩ (if Even n then 3 else 4) = n + 1 ∧
      (∀ k < (if Even n then 3 else 4), ciClassicalAssisted ⟨N, hN⟩ k < n + 1) ∧
      superactivationGap ⟨N, hN⟩ = n + 1 - (if Even n then 3 else 4) :=
  snfc_diam_le_two_summary hN (hS ▸ ediam_wheelGraph_le_two n)
    (hS ▸ SimpleGraph.not_isIsolated_wheelGraph (by omega))
    (hS ▸ chromaticNumber_toNat_wheelGraph hn) (by rw [Fintype.card_option, Fintype.card_fin])

/-- Explicit parity form of the superactivation gap for wheel-graph SNFC channels: $n - 2$ when
$n$ is even and $n - 3$ when $n$ is odd. -/
theorem theo3_wheelGraph_superactivationGap_parity {n : ℕ} (hn : 3 ≤ n)
    {N : DiscreteChannel (Option (Fin n)) (Option (Fin n))} (hN : IsSNFC N)
    (hS : supportGraph N = SimpleGraph.wheelGraph n) :
    superactivationGap ⟨N, hN⟩ = if Even n then n - 2 else n - 3 := by
  rw [(theo3_wheelGraph hn hN hS).2.2.2.2.2]; split_ifs <;> omega

/-- The superactivation gap of wheel-graph SNFC channels diverges to $+\infty$ as $n \to \infty$. -/
theorem theo3_superactivationGap_tendsto :
    Filter.Tendsto (fun n ↦
        superactivationGap ⟨snfcOfGraph (SimpleGraph.wheelGraph n), isSNFC_snfcOfGraph _⟩)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  refine fun M ↦ ⟨M + 3, fun n hn ↦ ?_⟩
  have h := theo3_wheelGraph_superactivationGap_parity (n := n) (by omega)
    (isSNFC_snfcOfGraph _) (supportGraph_snfcOfGraph _)
  rw [h]; split_ifs <;> omega

/-- The superactivation gap along wheel-graph SNFC channels exceeds every natural threshold. -/
theorem theo3_superactivationGap_unbounded :
    ∀ M : ℕ, ∃ n ≥ 3,
      M ≤ superactivationGap ⟨snfcOfGraph (SimpleGraph.wheelGraph n), isSNFC_snfcOfGraph _⟩ :=
  exists_ge_of_tendsto_atTop theo3_superactivationGap_tendsto 3

/-- Counterexample at $n = 4$ (even) showing that the superactivation gap of $\mathtt{W}_4$ is
$2 = 4 - 2$ rather than $4 - 3 = 1$. -/
theorem appendixA2_wheelGraph_parity_counterexample :
    superactivationGap ⟨snfcOfGraph (SimpleGraph.wheelGraph 4), isSNFC_snfcOfGraph _⟩ = 2 ∧
      superactivationGap ⟨snfcOfGraph (SimpleGraph.wheelGraph 4), isSNFC_snfcOfGraph _⟩ ≠
        4 - 3 := by
  have h := theo3_wheelGraph_superactivationGap_parity (n := 4) (by omega)
    (isSNFC_snfcOfGraph _) (supportGraph_snfcOfGraph _)
  have he : Even (4 : ℕ) := ⟨2, rfl⟩
  rw [ite_eq_left_iff.mpr fun hne ↦ absurd he hne] at h
  exact ⟨h, by omega⟩

end WheelGraph

/-! ### 4. Friendship, Star, and Bipartite Turán Graph Families -/

section FriendshipGraph

/-- Every friendship graph $\mathtt{F}_n$ has extended diameter at most $2$. -/
theorem ediam_friendshipGraph_le_two (n : ℕ) : (SimpleGraph.friendshipGraph n).ediam ≤ 2 :=
  ediam_le_two_of_universal (Sum.inl 0) fun v hne ↦ by
    cases v with
    | inl u => exact absurd (congrArg Sum.inl (Subsingleton.elim 0 u)) hne
    | inr w => exact SimpleGraph.friendshipGraph_adj_inl_inr 0 w

/-- For $n \ge 1$, the diameter of the friendship graph $\mathtt{F}_n$ is $1$ when $n = 1$ and
$2$ when $n \ge 2$. -/
theorem diam_friendshipGraph {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.friendshipGraph n).diam = if n = 1 then 1 else 2 := by
  have : Nontrivial (Fin 1 ⊕ Σ _ : Fin n, Fin 2) :=
    ⟨⟨Sum.inl 0, Sum.inr ⟨⟨0, hn⟩, 0⟩, by simp⟩⟩
  refine diam_eq_ite_of_ediam_le_two (ediam_friendshipGraph_le_two n) ⟨fun htop ↦ ?_, ?_⟩
  · by_contra hne1
    have hxy : (Sum.inr ⟨⟨0, by omega⟩, 0⟩ : Fin 1 ⊕ Σ _ : Fin n, Fin 2) ≠
        Sum.inr ⟨⟨1, by omega⟩, 0⟩ := fun h ↦ by
      have hv := congrArg (fun p : Σ _ : Fin n, Fin 2 ↦ p.1.val) (Sum.inr.inj h); simp at hv
    have hadj : (SimpleGraph.friendshipGraph n).Adj
        (Sum.inr ⟨⟨0, by omega⟩, 0⟩) (Sum.inr ⟨⟨1, by omega⟩, 0⟩) := by rw [htop]; exact hxy
    have h01 := congrArg Fin.val (SimpleGraph.friendshipGraph_adj_inr.mp hadj).2
    simp at h01
  · rintro rfl; ext x y
    simp only [SimpleGraph.top_adj]
    refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
    rcases x with u | u <;> rcases y with v | v
    · exact absurd (congrArg Sum.inl (Subsingleton.elim u v)) hne
    · exact SimpleGraph.friendshipGraph_adj_inl_inr u v
    · exact SimpleGraph.friendshipGraph_adj_inr_inl u v
    · exact SimpleGraph.friendshipGraph_adj_inr.mpr
        ⟨fun h ↦ hne (congrArg Sum.inr h), Subsingleton.elim u.1 v.1⟩

/-- Every vertex of the friendship graph $\mathtt{F}_n$ ($n \ge 1$) is non-isolated. -/
theorem not_isIsolated_friendshipGraph {n : ℕ} (hn : 1 ≤ n)
    (x : Fin 1 ⊕ Σ _ : Fin n, Fin 2) : ¬ (SimpleGraph.friendshipGraph n).IsIsolated x := fun h ↦ by
  cases x with
  | inl u => exact h (Sum.inr ⟨⟨0, hn⟩, 0⟩) (SimpleGraph.friendshipGraph_adj_inl_inr u _)
  | inr v => exact h (Sum.inl 0) (SimpleGraph.friendshipGraph_adj_inr_inl v 0)

/-- The chromatic number of the friendship graph $\mathtt{F}_n$ ($n \ge 1$) is $3$. -/
theorem chromaticNumber_friendshipGraph {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.friendshipGraph n).chromaticNumber = 3 := by
  have hcol3 : (SimpleGraph.friendshipGraph n).Colorable 3 := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun x ↦ match x with | Sum.inl _ => (2 : Fin 3) | Sum.inr p => p.2.castSucc)
      fun {x y} hadj hcol ↦ ?_⟩
    rcases x with u | p <;> rcases y with v | q
    · exact (SimpleGraph.friendshipGraph_adj_inl.mp hadj).elim
    · have hlt := q.2.isLt; have hv := congrArg Fin.val hcol; simp at hv; omega
    · have hlt := p.2.isLt; have hv := congrArg Fin.val hcol; simp at hv; omega
    · rw [SimpleGraph.friendshipGraph_adj_inr] at hadj
      exact hadj.1 (Sigma.ext hadj.2 (by simpa [hadj.2] using Fin.castSucc_injective 2 hcol))
  have hnot2 : ¬ (SimpleGraph.friendshipGraph n).Colorable 2 := by
    rintro ⟨C⟩
    let i0 : Fin n := ⟨0, hn⟩
    have h01 := Fin.ext.mt (C.valid (SimpleGraph.friendshipGraph_adj_inl_inr 0 ⟨i0, 0⟩))
    have h02 := Fin.ext.mt (C.valid (SimpleGraph.friendshipGraph_adj_inl_inr 0 ⟨i0, 1⟩))
    have h12 := Fin.ext.mt (C.valid (SimpleGraph.friendshipGraph_adj_inr
      (u := ⟨i0, 0⟩) (v := ⟨i0, 1⟩) |>.mpr ⟨by simp, rfl⟩))
    have _ := (C (Sum.inl 0)).isLt
    have _ := (C (Sum.inr ⟨i0, 0⟩)).isLt
    have _ := (C (Sum.inr ⟨i0, 1⟩)).isLt
    omega
  exact chromaticNumber_eq_nat_of_colorable hcol3 hnot2

/-- The independence number of the friendship graph $\mathtt{F}_n$ ($n \ge 1$) is $n$. -/
theorem indepNum_friendshipGraph {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.friendshipGraph n).indepNum = n := by
  apply le_antisymm
  · obtain ⟨S, hSind, hScard⟩ := (SimpleGraph.friendshipGraph n).exists_isNIndepSet_indepNum
    rw [← hScard]
    by_cases hhub : Sum.inl (0 : Fin 1) ∈ S
    · have hsub : S ⊆ {Sum.inl 0} := fun x hx ↦ Finset.mem_singleton.mpr (by
        cases x with
        | inl u => exact congrArg Sum.inl (Subsingleton.elim u 0)
        | inr v =>
          exact absurd (SimpleGraph.friendshipGraph_adj_inl_inr 0 v) (hSind hhub hx (by simp)))
      exact (Finset.card_le_card hsub).trans (by simp [hn])
    · let f : (Fin 1 ⊕ Σ _ : Fin n, Fin 2) → Fin n := fun x ↦
        match x with | Sum.inl _ => ⟨0, hn⟩ | Sum.inr p => p.1
      have hinj : Set.InjOn f (S : Set (Fin 1 ⊕ Σ _ : Fin n, Fin 2)) := by
        intro x hx y hy hxy
        rcases x with u | p <;> rcases y with v | q
        · exact absurd (by rwa [Subsingleton.elim u 0] at hx) hhub
        · exact absurd (by rwa [Subsingleton.elim u 0] at hx) hhub
        · exact absurd (by rwa [Subsingleton.elim v 0] at hy) hhub
        · exact by_contra fun hne ↦ hSind hx hy hne (SimpleGraph.friendshipGraph_adj_inr.mpr
            ⟨fun h ↦ hne (congrArg Sum.inr h), hxy⟩)
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  · let g : Fin n → Fin 1 ⊕ Σ _ : Fin n, Fin 2 := fun i ↦ Sum.inr ⟨i, 0⟩
    have hg_inj : Function.Injective g := fun a b h ↦
      congrArg (fun p : Σ _ : Fin n, Fin 2 ↦ p.1) (Sum.inr.inj h)
    let T : Finset (Fin 1 ⊕ Σ _ : Fin n, Fin 2) := Finset.univ.image g
    have hTcard : T.card = n := by
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
    have hTind : (SimpleGraph.friendshipGraph n).IsIndepSet (T : Set _) := by
      intro x hx y hy hne hadj
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, _, rfl⟩
      exact hne (congrArg g (SimpleGraph.friendshipGraph_adj_inr.mp hadj).2)
    simpa [hTcard] using hTind.card_le_indepNum

/-- Complete characterization of zero-error capacity, conclusive identification, and
superactivation gap for an SNFC channel with friendship support graph $\mathtt{F}_n$ ($n \ge 1$). -/
theorem appendixA2_friendshipGraph {n : ℕ} (hn : 1 ≤ n)
    {N : DiscreteChannel (Fin 1 ⊕ Σ _ : Fin n, Fin 2) (Fin 1 ⊕ Σ _ : Fin n, Fin 2)}
    (hN : IsSNFC N) (hS : supportGraph N = SimpleGraph.friendshipGraph n) :
    confusabilityGraph N = ⊤ ∧
      singleShotZeroErrorCap N = 0 ∧
      ciUnassisted N = 0 ∧
      ciClassicalAssisted ⟨N, hN⟩ 3 = 2 * n + 1 ∧
      (∀ k < 3, ciClassicalAssisted ⟨N, hN⟩ k < 2 * n + 1) ∧
      superactivationGap ⟨N, hN⟩ = 2 * n - 2 := by
  have : Nonempty (Fin 1 ⊕ Σ _ : Fin n, Fin 2) := ⟨Sum.inl 0⟩
  have hsum := snfc_diam_le_two_summary (β := 3) hN (hS ▸ ediam_friendshipGraph_le_two n)
    (hS ▸ not_isIsolated_friendshipGraph hn)
    (by rw [hS, chromaticNumber_friendshipGraph hn]; rfl) (SimpleGraph.card_friendshipGraph_verts n)
  exact ⟨hsum.1, hsum.2.1, hsum.2.2.1, hsum.2.2.2.1, hsum.2.2.2.2.1, by omega⟩

/-- The superactivation gap of friendship-graph SNFC channels diverges to $+\infty$ as
$n \to \infty$. -/
theorem appendixA2_friendshipGraph_superactivationGap_tendsto :
    Filter.Tendsto (fun n ↦
        superactivationGap ⟨snfcOfGraph (SimpleGraph.friendshipGraph n), isSNFC_snfcOfGraph _⟩)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  refine fun M ↦ ⟨M + 2, fun n hn ↦ ?_⟩
  have h := (appendixA2_friendshipGraph (n := n) (by omega)
    (isSNFC_snfcOfGraph _) (supportGraph_snfcOfGraph _)).2.2.2.2.2
  omega

/-- The superactivation gap along friendship-graph SNFC channels exceeds every natural
threshold. -/
theorem appendixA2_friendshipGraph_superactivationGap_unbounded :
    ∀ M : ℕ, ∃ n ≥ 1, M ≤
      superactivationGap ⟨snfcOfGraph (SimpleGraph.friendshipGraph n), isSNFC_snfcOfGraph _⟩ :=
  exists_ge_of_tendsto_atTop appendixA2_friendshipGraph_superactivationGap_tendsto 1

/-- Counterexample showing that $\alpha(\mathtt{F}_4) = 4 \neq 3$. -/
theorem table3_friendshipGraph_indepNum_counterexample :
    (SimpleGraph.friendshipGraph 4).indepNum = 4 ∧
      (SimpleGraph.friendshipGraph 4).indepNum ≠ 3 := by
  have h := indepNum_friendshipGraph (n := 4) (by omega)
  exact ⟨h, by omega⟩

end FriendshipGraph

section StarGraph

/-- Every star graph has extended diameter at most $2$. -/
theorem ediam_starGraph_le_two {V : Type*} (r : V) : (SimpleGraph.starGraph r).ediam ≤ 2 :=
  ediam_le_two_of_universal r fun _ hne ↦ SimpleGraph.starGraph_center_adj hne

/-- For $n \ge 1$, the diameter of the star graph $\mathtt{St}_n$ on $n + 1$ vertices is $1$ when
$n = 1$ and $2$ when $n \ge 2$. -/
theorem diam_starGraph {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.starGraph (0 : Fin (n + 1))).diam = if n = 1 then 1 else 2 := by
  have : Nontrivial (Fin (n + 1)) :=
    ⟨⟨0, ⟨1, by omega⟩, fun h ↦ by have hv := congrArg Fin.val h; simp at hv⟩⟩
  refine diam_eq_ite_of_ediam_le_two (ediam_starGraph_le_two (0 : Fin (n + 1))) ⟨fun htop ↦ ?_, ?_⟩
  · by_contra hne1
    have hxy : (⟨1, by omega⟩ : Fin (n + 1)) ≠ ⟨2, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv
    have hadj : (SimpleGraph.starGraph (0 : Fin (n + 1))).Adj ⟨1, by omega⟩ ⟨2, by omega⟩ := by
      rw [htop]; exact hxy
    rcases (SimpleGraph.starGraph_adj.mp hadj).2 with h1 | h2
    · have hv := congrArg Fin.val h1; simp at hv
    · have hv := congrArg Fin.val h2; simp at hv
  · rintro rfl; ext x y
    simp only [SimpleGraph.top_adj, SimpleGraph.starGraph_adj, and_iff_left_iff_imp]
    intro hne; fin_cases x <;> fin_cases y <;> simp_all

/-- Every vertex of the star graph $\mathtt{St}_n$ ($n \ge 1$) is non-isolated. -/
theorem not_isIsolated_starGraph {n : ℕ} (hn : 1 ≤ n) (x : Fin (n + 1)) :
    ¬ (SimpleGraph.starGraph (0 : Fin (n + 1))).IsIsolated x := fun hiso ↦ by
  by_cases hx : x = 0
  · subst hx
    exact hiso ⟨1, by omega⟩ (SimpleGraph.starGraph_center_adj
      (fun h ↦ by have hv := congrArg Fin.val h; simp at hv))
  · exact hiso 0 (SimpleGraph.starGraph_center_adj' (Ne.symm hx))

/-- The chromatic number of the star graph $\mathtt{St}_n$ ($n \ge 1$) is $2$. -/
theorem chromaticNumber_starGraph {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.starGraph (0 : Fin (n + 1))).chromaticNumber = 2 := by
  have hcol2 : (SimpleGraph.starGraph (0 : Fin (n + 1))).Colorable 2 := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun x : Fin (n + 1) ↦ if x = 0 then (0 : Fin 2) else 1) fun {x y} hadj hcol ↦ ?_⟩
    rw [SimpleGraph.starGraph_adj] at hadj
    rcases hadj.2 with rfl | rfl
    · simp [hadj.1.symm] at hcol
    · simp [hadj.1] at hcol
  exact chromaticNumber_eq_nat_of_colorable hcol2 (not_colorable_one_of_adj
    (SimpleGraph.starGraph_center_adj
      (fun h ↦ by have hv := congrArg Fin.val h; simp at hv : (0 : Fin (n + 1)) ≠ ⟨1, by omega⟩)))

/-- The independence number of the star graph $\mathtt{St}_n$ ($n \ge 1$) is $n$. -/
theorem indepNum_starGraph {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.starGraph (0 : Fin (n + 1))).indepNum = n := by
  let T : Finset (Fin (n + 1)) := Finset.univ.erase (0 : Fin (n + 1))
  have hTcard : T.card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  apply le_antisymm
  · obtain ⟨S, hSind, hScard⟩ :=
      (SimpleGraph.starGraph (0 : Fin (n + 1))).exists_isNIndepSet_indepNum
    rw [← hScard]
    by_cases h0 : (0 : Fin (n + 1)) ∈ S
    · have hsub : S ⊆ {0} := fun x hx ↦ Finset.mem_singleton.mpr (by_contra fun hne ↦
        hSind h0 hx (Ne.symm hne) (SimpleGraph.starGraph_center_adj (Ne.symm hne)))
      exact (Finset.card_le_card hsub).trans (by simp [hn])
    · have hsub : S ⊆ T := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun h ↦ h0 (h ▸ hx), Finset.mem_univ x⟩
      exact (Finset.card_le_card hsub).trans_eq hTcard
  · have hTind : (SimpleGraph.starGraph (0 : Fin (n + 1))).IsIndepSet (T : Set (Fin (n + 1))) := by
      intro x hx y hy _ hadj
      rcases (SimpleGraph.starGraph_adj.mp hadj).2 with h | h
      · exact (Finset.mem_erase.mp (Finset.mem_coe.mp hx)).1 h
      · exact (Finset.mem_erase.mp (Finset.mem_coe.mp hy)).1 h
    simpa [hTcard] using hTind.card_le_indepNum

/-- Complete characterization of zero-error capacity, conclusive identification, and
superactivation gap for an SNFC channel with star support graph $\mathtt{St}_n$ ($n \ge 1$). -/
theorem appendixA2_starGraph {n : ℕ} (hn : 1 ≤ n)
    {N : DiscreteChannel (Fin (n + 1)) (Fin (n + 1))} (hN : IsSNFC N)
    (hS : supportGraph N = SimpleGraph.starGraph (0 : Fin (n + 1))) :
    confusabilityGraph N = ⊤ ∧
      singleShotZeroErrorCap N = 0 ∧
      ciUnassisted N = 0 ∧
      ciClassicalAssisted ⟨N, hN⟩ 2 = n + 1 ∧
      (∀ k < 2, ciClassicalAssisted ⟨N, hN⟩ k < n + 1) ∧
      superactivationGap ⟨N, hN⟩ = n - 1 := by
  have hsum := snfc_diam_le_two_summary (β := 2) hN
    (hS ▸ ediam_starGraph_le_two (0 : Fin (n + 1))) (hS ▸ not_isIsolated_starGraph hn)
    (by rw [hS, chromaticNumber_starGraph hn]; rfl) (Fintype.card_fin (n + 1))
  exact ⟨hsum.1, hsum.2.1, hsum.2.2.1, hsum.2.2.2.1, hsum.2.2.2.2.1, by omega⟩

/-- The superactivation gap of star-graph SNFC channels diverges to $+\infty$ as $n \to \infty$. -/
theorem appendixA2_starGraph_superactivationGap_tendsto :
    Filter.Tendsto
      (fun n ↦ superactivationGap
        ⟨snfcOfGraph (SimpleGraph.starGraph (0 : Fin (n + 1))), isSNFC_snfcOfGraph _⟩)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  refine fun M ↦ ⟨M + 1, fun n hn ↦ ?_⟩
  have h := (appendixA2_starGraph (n := n) (by omega)
    (isSNFC_snfcOfGraph _) (supportGraph_snfcOfGraph _)).2.2.2.2.2
  omega

/-- The superactivation gap along star-graph SNFC channels exceeds every natural threshold. -/
theorem appendixA2_starGraph_superactivationGap_unbounded :
    ∀ M : ℕ, ∃ n ≥ 1, M ≤ superactivationGap
      ⟨snfcOfGraph (SimpleGraph.starGraph (0 : Fin (n + 1))), isSNFC_snfcOfGraph _⟩ :=
  exists_ge_of_tendsto_atTop appendixA2_starGraph_superactivationGap_tendsto 1

/-- Counterexample showing that $\alpha(\mathtt{St}_3) = 3 \neq 2$. -/
theorem table3_starGraph_indepNum_counterexample :
    (SimpleGraph.starGraph (0 : Fin 4)).indepNum = 3 ∧
      (SimpleGraph.starGraph (0 : Fin 4)).indepNum ≠ 2 := by
  have h := indepNum_starGraph (n := 3) (by omega)
  exact ⟨h, by omega⟩

end StarGraph

section TuranGraph

/-- Every bipartite Turán graph $\mathtt{T}_{n,2}$ ($n \ge 2$) has extended diameter at most
$2$. -/
theorem ediam_turanGraph_two_le_two {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.turanGraph n 2).ediam ≤ 2 := by
  rw [SimpleGraph.ediam_le_iff]
  intro u v
  by_cases hpar : u.val % 2 = v.val % 2
  · let w : Fin n := if u.val % 2 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have huw : (SimpleGraph.turanGraph n 2).Adj u w := by
      rw [SimpleGraph.turanGraph_adj]; dsimp [w]; split_ifs with hu <;> simp [hu]
    have hwv : (SimpleGraph.turanGraph n 2).Adj w v := by
      rw [SimpleGraph.turanGraph_adj]; dsimp [w]
      split_ifs with hu
      · simp [← hpar, hu]
      · simp [← hpar]; omega
    calc
      (SimpleGraph.turanGraph n 2).edist u v
          ≤ (SimpleGraph.turanGraph n 2).edist u w + (SimpleGraph.turanGraph n 2).edist w v :=
        (SimpleGraph.turanGraph n 2).edist_triangle
      _ ≤ 1 + 1 := add_le_add (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl huw))
          (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl hwv))
      _ = 2 := by norm_num
  · exact (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr
      (Or.inl (SimpleGraph.turanGraph_adj.mpr hpar))).trans (by norm_num)

/-- For $n \ge 2$, the diameter of the bipartite Turán graph $\mathtt{T}_{n,2}$ is $1$ when
$n = 2$ and $2$ when $n \ge 3$. -/
theorem diam_turanGraph_two {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.turanGraph n 2).diam = if n = 2 then 1 else 2 := by
  have : Nontrivial (Fin n) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by have hv := congrArg Fin.val h; simp at hv⟩⟩
  refine diam_eq_ite_of_ediam_le_two (ediam_turanGraph_two_le_two hn) ?_
  rw [SimpleGraph.turanGraph_eq_top]; omega

/-- Every vertex of the bipartite Turán graph $\mathtt{T}_{n,2}$ ($n \ge 2$) is non-isolated. -/
theorem not_isIsolated_turanGraph_two {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    ¬ (SimpleGraph.turanGraph n 2).IsIsolated x := fun hiso ↦ by
  by_cases hx : x.val % 2 = 0
  · exact hiso ⟨1, by omega⟩ (SimpleGraph.turanGraph_adj.mpr (by simp [hx]))
  · exact hiso ⟨0, by omega⟩ (SimpleGraph.turanGraph_adj.mpr (by simp [hx]))

/-- The chromatic number of the bipartite Turán graph $\mathtt{T}_{n,2}$ ($n \ge 2$) is $2$. -/
theorem chromaticNumber_turanGraph_two {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.turanGraph n 2).chromaticNumber = 2 :=
  chromaticNumber_eq_nat_of_colorable (SimpleGraph.Colorable.turanGraph n 2)
    (not_colorable_one_of_adj (u := ⟨0, by omega⟩) (v := ⟨1, by omega⟩)
      (SimpleGraph.turanGraph_adj.mpr (by simp)))

/-- The independence number of the bipartite Turán graph $\mathtt{T}_{n,2}$ is
$\lceil n/2 \rceil = (n + 1) / 2$. -/
theorem indepNum_turanGraph_two (n : ℕ) :
    (SimpleGraph.turanGraph n 2).indepNum = (n + 1) / 2 := by
  let fe : Fin ((n + 1) / 2) → Fin n := fun k ↦ ⟨2 * k.val, by omega⟩
  let fo : Fin (n / 2) → Fin n := fun k ↦ ⟨2 * k.val + 1, by omega⟩
  let E : Finset (Fin n) := Finset.univ.image fe
  let O : Finset (Fin n) := Finset.univ.image fo
  have hEcard : E.card = (n + 1) / 2 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦
      Fin.ext (by have hv := congrArg Fin.val h; dsimp [fe] at hv; omega)),
      Finset.card_univ, Fintype.card_fin]
  have hOcard : O.card = n / 2 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦
      Fin.ext (by have hv := congrArg Fin.val h; dsimp [fo] at hv; omega)),
      Finset.card_univ, Fintype.card_fin]
  apply le_antisymm
  · obtain ⟨S, hSind, hScard⟩ := (SimpleGraph.turanGraph n 2).exists_isNIndepSet_indepNum
    rw [← hScard]
    rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · have hsame : ∀ x ∈ S, x.val % 2 = x₀.val % 2 := fun x hx ↦ by_contra fun hne ↦ by
        have hadj := SimpleGraph.turanGraph_adj.mpr hne
        exact hSind hx hx₀ hadj.ne hadj
      by_cases h0 : x₀.val % 2 = 0
      · have hsub : S ⊆ E := fun x hx ↦ by
          have hxm := (hsame x hx).trans h0
          exact Finset.mem_image.mpr ⟨⟨x.val / 2, by omega⟩, Finset.mem_univ _,
            Fin.ext (by dsimp [fe]; omega)⟩
        exact (Finset.card_le_card hsub).trans_eq hEcard
      · have hsub : S ⊆ O := fun x hx ↦ by
          have hxm := hsame x hx
          exact Finset.mem_image.mpr ⟨⟨x.val / 2, by omega⟩, Finset.mem_univ _,
            Fin.ext (by dsimp [fo]; omega)⟩
        exact (Finset.card_le_card hsub).trans (by rw [hOcard]; omega)
  · have hEind : (SimpleGraph.turanGraph n 2).IsIndepSet (E : Set (Fin n)) := by
      intro x hx y hy _ hadj
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, _, rfl⟩
      rw [SimpleGraph.turanGraph_adj] at hadj; dsimp [fe] at hadj; omega
    simpa [hEcard] using hEind.card_le_indepNum

/-- Complete characterization of zero-error capacity, conclusive identification, and
superactivation gap for an SNFC channel with bipartite Turán support graph $\mathtt{T}_{n,2}$
($n \ge 2$). -/
theorem appendixA2_turanGraph {n : ℕ} (hn : 2 ≤ n)
    {N : DiscreteChannel (Fin n) (Fin n)} (hN : IsSNFC N)
    (hS : supportGraph N = SimpleGraph.turanGraph n 2) :
    confusabilityGraph N = ⊤ ∧
      singleShotZeroErrorCap N = 0 ∧
      ciUnassisted N = 0 ∧
      ciClassicalAssisted ⟨N, hN⟩ 2 = n ∧
      (∀ k < 2, ciClassicalAssisted ⟨N, hN⟩ k < n) ∧
      superactivationGap ⟨N, hN⟩ = n - 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact snfc_diam_le_two_summary hN (hS ▸ ediam_turanGraph_two_le_two hn)
    (hS ▸ not_isIsolated_turanGraph_two hn)
    (by rw [hS, chromaticNumber_turanGraph_two hn]; rfl) (Fintype.card_fin n)

/-- The superactivation gap of bipartite Turán-graph SNFC channels diverges to $+\infty$ as
$n \to \infty$. -/
theorem appendixA2_turanGraph_superactivationGap_tendsto :
    Filter.Tendsto (fun n ↦
        superactivationGap ⟨snfcOfGraph (SimpleGraph.turanGraph n 2), isSNFC_snfcOfGraph _⟩)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  refine fun M ↦ ⟨M + 2, fun n hn ↦ ?_⟩
  have h := (appendixA2_turanGraph (n := n) (by omega)
    (isSNFC_snfcOfGraph _) (supportGraph_snfcOfGraph _)).2.2.2.2.2
  omega

/-- The superactivation gap along bipartite Turán-graph SNFC channels exceeds every natural
threshold. -/
theorem appendixA2_turanGraph_superactivationGap_unbounded :
    ∀ M : ℕ, ∃ n ≥ 2,
      M ≤ superactivationGap ⟨snfcOfGraph (SimpleGraph.turanGraph n 2), isSNFC_snfcOfGraph _⟩ :=
  exists_ge_of_tendsto_atTop appendixA2_turanGraph_superactivationGap_tendsto 2

/-- Counterexample showing that $\alpha(\mathtt{T}_{5,2}) = 3 \neq 2$. -/
theorem table3_turanGraph_indepNum_counterexample :
    (SimpleGraph.turanGraph 5 2).indepNum = 3 ∧
      (SimpleGraph.turanGraph 5 2).indepNum ≠ 2 := by
  have h := indepNum_turanGraph_two 5
  exact ⟨h, by omega⟩

end TuranGraph

end Papers.arxiv_2604_00089
