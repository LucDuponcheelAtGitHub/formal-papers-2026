module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yaping Mao, "The Erdős-Faudree Problems and the Isolate-Free Core", arXiv:2604.16012v1
(2026-04-20; submitted 2026-04-17), https://arxiv.org/abs/2604.16012. Original paper copyright
(c) 2026 Yaping Mao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Ramsey.PartitionUniversal
public import Papers.arxiv_2604_16012.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Core-Growth Form of Erdős–Faudree Problem 2 and Bounded-Degree Convergence

This module formalizes Section 4 (together with the quantitative core-growth part of the summary
theorem) of Yaping Mao, *The Erdős–Faudree Problems and the Isolate-Free Core*
(`arXiv:2604.16012`):

1. **Self-Ramsey reduction**: $\hat{r}(\nu(G) K_2, G) \le \hat{r}(G, G)$ and
   $\hat{r}_{\infty}(G) \le \hat{r}(G, G) / (\nu(G) |E(G)|)$ for every finite nonempty simple
   graph $G$.
2. **Kohayakawa–Rödl–Schacht–Szemerédi size Ramsey corollary**: for every integer $\Delta \ge 2$,
   there exists $C_\Delta > 0$ such that every finite graph $H$ with $\Delta(H) \le \Delta$
   satisfies $\hat{r}(H, H) \le C_\Delta |V(H)|^{2 - 1/\Delta} (\log |V(H)|)^{1/\Delta}$.
3. **Core-growth theorem**: for fixed real $c > 1$, every family $(G_N)$ of nonempty finite
   graphs with $\Delta(G_N) < c$ satisfies the quantitative bound
   $\hat{r}_{\infty}(G_N) \le K_c (\log M_N / M_N)^{1 / (\lceil c \rceil - 1)}$ where
   $M_N = |V(G_N.\mathrm{induce}\; G_N.\mathrm{support})|$, and consequently
   $\hat{r}_{\infty}(G_N) \to 0$ whenever $M_N \to \infty$ (with exact exponent $1 / (c - 1)$
   when $c \ge 2$ is an integer, and proved under standard Lean axioms for $1 < c \le 2$ via
   the $m K_2$ classification).
4. **Connected bounded-degree families**: every connected family $(G_N)_{N \ge N_0}$
   with $|V(G_N)| = N$ and $\Delta(G_N) < c$ satisfies $M_N = N$ ($N \ge \max(N_0, 2)$) and
   $\hat{r}_{\infty}(G_N) \to 0$ with rate $O_c((\log N / N)^{1 / (\lceil c \rceil - 1)})$
   (and $1 / (c - 1)$ for integer $c \ge 2$).
5. **Counterexample to the literal real-parameter exponent**: for $c = 3/2 \in (1, 2)$, the
   matching family $\lfloor N / 2 \rfloor K_2 \cup (N \bmod 2) K_1$ satisfies all standing
   hypotheses with $M_N = 2 \lfloor N / 2 \rfloor \to \infty$ and
   $\hat{r}_{\infty}(G_N) = 1 / \lfloor N / 2 \rfloor$, which exceeds every constant multiple of
   $(\log M_N / M_N)^{1 / (c - 1)} = (\log M_N / M_N)^2$ for large $N$.

## Main declarations

* `Papers.arxiv_2604_16012.sizeRamseyNumber₂_cliqueUnion_two_matchingNumber_le`,
  `Papers.arxiv_2604_16012.matchingSizeRamseyRatio_le_div_matchingNumber`: self-Ramsey reduction
  in terms of `SimpleGraph.matchingNumber`.
* `Papers.arxiv_2604_16012.krss_sizeRamsey_bound`: bounded-degree diagonal size Ramsey bound from
  Kohayakawa–Rödl–Schacht–Szemerédi (2011, Theorem 1).
* `Papers.arxiv_2604_16012.matchingSizeRamseyRatio_cliqueUnion_two`: exact evaluation
  `matchingSizeRamseyRatio (cliqueUnion (fun _ : Fin m ↦ 2)) = 1 / m` for `m ≥ 1`.
* `Papers.arxiv_2604_16012.matchingSizeRamseyRatio_le_of_maxDegree_lt`,
  `Papers.arxiv_2604_16012.thm_core_growth_nat`, `Papers.arxiv_2604_16012.thm_core_growth`:
  quantitative core-growth bounds (with repaired exponent `1 / ((Nat.ceil c : ℝ) - 1)` for
  general `c > 1` and exact exponent `1 / ((c : ℝ) - 1)` for integer `c ≥ 2`) and convergence
  `matchingSizeRamseyRatio → 0` as `Nat.card G_N.support → ∞`.
* `Papers.arxiv_2604_16012.cor_connected_two`, `Papers.arxiv_2604_16012.cor_connected_two_nat`:
  convergence and quantitative rate for connected bounded-degree families.
* `Papers.arxiv_2604_16012.coreGrowthCounterexample`,
  `Papers.arxiv_2604_16012.coreGrowthCounterexample_def`,
  `Papers.arxiv_2604_16012.coreGrowthCounterexampleIso`,
  `Papers.arxiv_2604_16012.errata_core_growth_counterexample_three_halves`: matching family
  counterexample for $c = 3/2$ with literal exponent $1 / (c - 1) = 2$.

## Source correspondence

Corresponds to `Erdos_faudree_minimal_problem.tex`, Section 4
(and part (c) of the summary theorem):
* Proposition 4.1: `Papers.arxiv_2604_16012.sizeRamseyNumber₂_cliqueUnion_two_matchingNumber_le`,
  `Papers.arxiv_2604_16012.matchingSizeRamseyRatio_le_div_matchingNumber`.
* Proposition 4.2: `Papers.arxiv_2604_16012.krss_sizeRamsey_bound`.
* Theorem 4.3, Theorem 1.3(c), Corollary 4.5(iii):
  `Papers.arxiv_2604_16012.matchingSizeRamseyRatio_le_of_maxDegree_lt`,
  `Papers.arxiv_2604_16012.thm_core_growth_nat`, `Papers.arxiv_2604_16012.thm_core_growth`.
* Corollary 4.4: `Papers.arxiv_2604_16012.cor_connected_two`,
  `Papers.arxiv_2604_16012.cor_connected_two_nat`.
-/

@[expose] public section

open Filter Set SimpleGraph
open scoped Topology

namespace Papers.arxiv_2604_16012

/-! ### 1. Self-Ramsey Reduction and KRSS Corollary -/

section SelfRamseyAndKRSS

/-- Self-Ramsey matching reduction: for every finite simple graph `G`,
`sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin G.matchingNumber ↦ 2)) G ≤ sizeRamseyNumber₂ G G`. -/
theorem sizeRamseyNumber₂_cliqueUnion_two_matchingNumber_le {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin G.matchingNumber ↦ 2)) G ≤
      sizeRamseyNumber₂ G G :=
  sizeRamseyNumber₂_mono (cliqueUnion_two_isContained_matchingNumber G) IsContained.rfl

/-- Self-Ramsey upper bound for the matching size Ramsey ratio: for every finite nonempty simple
graph `G`, `matchingSizeRamseyRatio G ≤ sizeRamseyNumber₂ G G / (G.matchingNumber * |E(G)|)`. -/
theorem matchingSizeRamseyRatio_le_div_matchingNumber {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.edgeSet.Nonempty) :
    matchingSizeRamseyRatio G ≤
      (sizeRamseyNumber₂ G G : ℝ) / ((G.matchingNumber : ℝ) * (G.edgeSet.ncard : ℝ)) := by
  have hne : G ≠ ⊥ := edgeSet_nonempty.mp hG
  have hpos : 1 ≤ G.matchingNumber := matchingNumber_pos_iff.mpr hne
  calc
    matchingSizeRamseyRatio G
        ≤ (sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin G.matchingNumber ↦ 2)) G : ℝ) /
            ((G.matchingNumber : ℝ) * (G.edgeSet.ncard : ℝ)) :=
          matchingSizeRamseyRatio_le_div hG hpos
    _ ≤ (sizeRamseyNumber₂ G G : ℝ) / ((G.matchingNumber : ℝ) * (G.edgeSet.ncard : ℝ)) :=
          div_le_div_of_nonneg_right
            (Nat.cast_le.mpr (sizeRamseyNumber₂_cliqueUnion_two_matchingNumber_le G))
            (by positivity)

/-- Bounded-degree diagonal size Ramsey bound, deduced from the
Kohayakawa–Rödl–Schacht–Szemerédi (2011, Theorem 1) partition-universality theorem: for every
integer `Δ ≥ 2`, there exists `C > 0` such that every finite graph `H` with `H.maxDegree ≤ Δ`
satisfies
`H.sizeRamseyNumber₂ H ≤ C * (Fintype.card V) ^ (2 - 1 / Δ) * (Real.log |V|) ^ (1 / Δ)`. -/
theorem krss_sizeRamsey_bound (Δ : ℕ) (hΔ : 2 ≤ Δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
        H.maxDegree ≤ Δ →
        (H.sizeRamseyNumber₂ H : ℝ) ≤
          C * (Fintype.card V : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) *
            (Real.log (Fintype.card V : ℝ)) ^ (1 / (Δ : ℝ)) :=
  sizeRamseyNumber₂_le_of_maxDegree_le Δ hΔ

end SelfRamseyAndKRSS

/-! ### 2. Matching Ratio of $m K_2$ and Core-Growth Theorem -/

section CoreGrowthTheorem

private lemma edgeSet_cliqueUnion_two_nonempty {m : ℕ} (hm : 1 ≤ m) :
    (cliqueUnion (fun _ : Fin m ↦ 2)).edgeSet.Nonempty := by
  refine ⟨s(⟨⟨0, hm⟩, 0⟩, ⟨⟨0, hm⟩, 1⟩), ?_⟩
  exact cliqueUnion_adj_mk_self (ns := fun _ : Fin m ↦ 2).mpr (by decide)

private lemma ncard_edgeSet_cliqueUnion_two' (m : ℕ) :
    (cliqueUnion (fun _ : Fin m ↦ 2)).edgeSet.ncard = m := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_cliqueUnion]
  simp

/-- Exact matching size Ramsey ratio of the `m`-edge matching `m K₂`: for every `m ≥ 1`,
`matchingSizeRamseyRatio (cliqueUnion (fun _ : Fin m ↦ 2)) = 1 / m`. -/
theorem matchingSizeRamseyRatio_cliqueUnion_two {m : ℕ} (hm : 1 ≤ m) :
    matchingSizeRamseyRatio (cliqueUnion (fun _ : Fin m ↦ 2)) = 1 / (m : ℝ) := by
  set M := cliqueUnion (fun _ : Fin m ↦ 2)
  have hM_ne : M.edgeSet.Nonempty := edgeSet_cliqueUnion_two_nonempty hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hev :
      (fun t : ℕ ↦ (sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) M : ℝ) /
        ((t : ℝ) * (M.edgeSet.ncard : ℝ))) =ᶠ[Filter.atTop]
      (fun t : ℕ ↦ 1 / (m : ℝ) + ((m : ℝ) - 1) / (m : ℝ) * (t : ℝ)⁻¹) := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    rw [sizeRamseyNumber₂_cliqueUnion_two_cliqueUnion_two ht hm, ncard_edgeSet_cliqueUnion_two']
    have htm : 1 ≤ t + m := by omega
    rw [Nat.cast_sub htm, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hlim_inv : Filter.Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim_rhs :
      Filter.Tendsto (fun t : ℕ ↦ 1 / (m : ℝ) + ((m : ℝ) - 1) / (m : ℝ) * (t : ℝ)⁻¹)
        Filter.atTop (𝓝 (1 / (m : ℝ))) := by
    have h :
        Filter.Tendsto (fun t : ℕ ↦ 1 / (m : ℝ) + ((m : ℝ) - 1) / (m : ℝ) * (t : ℝ)⁻¹)
          Filter.atTop (𝓝 (1 / (m : ℝ) + ((m : ℝ) - 1) / (m : ℝ) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hlim_inv)
    simpa only [mul_zero, add_zero] using h
  exact tendsto_nhds_unique (tendsto_matchingSizeRamseyRatio hM_ne) (hlim_rhs.congr' hev.symm)

private lemma maxDegree_le_ceil_sub_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {c : ℝ} (hmax : (G.maxDegree : ℝ) < c) :
    G.maxDegree ≤ Nat.ceil c - 1 := by
  have hlt_ceil : G.maxDegree < Nat.ceil c := by
    by_contra! hle
    have h1 : c ≤ (Nat.ceil c : ℝ) := Nat.le_ceil c
    have h2 : (Nat.ceil c : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hle
    linarith
  omega

private lemma two_le_card_support_of_nonempty {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.edgeSet.Nonempty) : 2 ≤ Nat.card G.support := by
  classical
  cases nonempty_fintype V
  rcases hG with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := he
  have h1 : 1 < Fintype.card G.support :=
    Fintype.one_lt_card_iff.mpr
      ⟨⟨u, huv.mem_support_left⟩, ⟨v, huv.mem_support_right⟩,
        fun h ↦ huv.ne (congrArg Subtype.val h)⟩
  rw [Nat.card_eq_fintype_card]
  omega

private lemma matchingSizeRamseyRatio_le_of_maxDegree_le_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.edgeSet.Nonempty)
    (hdeg : G.maxDegree ≤ 1) :
    matchingSizeRamseyRatio G ≤
      (2 / Real.log 2) * (Real.log (Nat.card G.support : ℝ) / (Nat.card G.support : ℝ)) ^
        (1 : ℝ) := by
  classical
  let H := G.induce G.support
  have hH_supp : H.support = Set.univ := support_induce_support_eq_univ G
  have hH_max : H.maxDegree ≤ 1 := by
    simpa [H, maxDegree_induce_support_eq G] using hdeg
  have hH_deg : ∀ v : G.support, (H.neighborSet v).ncard ≤ 1 := fun v ↦ by
    rw [ncard_neighborSet]
    exact (H.degree_le_maxDegree v).trans hH_max
  obtain ⟨iso⟩ := exists_iso_cliqueUnion_two_of_forall_degree_le_one_of_support_univ hH_supp hH_deg
  have h2m : 2 * H.matchingNumber = Nat.card G.support :=
    two_mul_matchingNumber_eq_card_of_forall_degree_le_one_of_support_univ hH_supp hH_deg
  have hm_pos : 1 ≤ H.matchingNumber := by
    rw [matchingNumber_induce_support]
    exact matchingNumber_pos_iff.mpr (edgeSet_nonempty.mp hG)
  have hM_ge_two : 2 ≤ Nat.card G.support := by omega
  have hM_pos : (0 : ℝ) < (Nat.card G.support : ℝ) := by
    exact_mod_cast (by omega : 0 < Nat.card G.support)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_le : Real.log 2 ≤ Real.log (Nat.card G.support : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hM_ge_two)
  have hratio : matchingSizeRamseyRatio G = 2 / (Nat.card G.support : ℝ) := by
    rw [matchingSizeRamseyRatio_induce_support hG, matchingSizeRamseyRatio_congr iso,
      matchingSizeRamseyRatio_cliqueUnion_two hm_pos]
    have h2m_real : (2 : ℝ) * (H.matchingNumber : ℝ) = (Nat.card G.support : ℝ) := by
      exact_mod_cast h2m
    have hm_ne : (H.matchingNumber : ℝ) ≠ 0 := by positivity
    field_simp [hm_ne]
    rw [← h2m_real]
    ring
  rw [hratio, Real.rpow_one]
  calc
    2 / (Nat.card G.support : ℝ)
        = (2 / Real.log 2) * (Real.log 2 / (Nat.card G.support : ℝ)) := by
          field_simp [hlog2_pos.ne']
    _ ≤ (2 / Real.log 2) * (Real.log (Nat.card G.support : ℝ) / (Nat.card G.support : ℝ)) := by
          gcongr

private lemma matchingSizeRamseyRatio_le_of_maxDegree_le_ge_two {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.edgeSet.Nonempty → G.maxDegree ≤ Δ →
        matchingSizeRamseyRatio G ≤
          K * (Real.log (Nat.card G.support : ℝ) / (Nat.card G.support : ℝ)) ^
            (1 / (Δ : ℝ)) := by
  obtain ⟨C, hC, hKRSS⟩ := krss_sizeRamsey_bound Δ hΔ
  refine ⟨4 * ((Δ : ℝ) + 1) * C, by positivity, fun {V} _ G _ hG hGmax ↦ ?_⟩
  classical
  let H := G.induce G.support
  have hH_ncard_eq : H.edgeSet.ncard = G.edgeSet.ncard := ncard_edgeSet_induce_support G
  have hH_ne : H.edgeSet.Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite H.edgeSet), hH_ncard_eq]
    exact (Set.ncard_pos (Set.toFinite G.edgeSet)).mpr hG
  have hH_max : H.maxDegree ≤ Δ := by
    simpa [H, maxDegree_induce_support_eq G] using hGmax
  have hM_ge_two : 2 ≤ Nat.card G.support := two_le_card_support_of_nonempty hG
  have hM_eq : Nat.card G.support = Fintype.card G.support := Nat.card_eq_fintype_card
  set M : ℕ := Fintype.card G.support
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast (by omega : 0 < M)
  have hlog_nn : 0 ≤ Real.log (M : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hME : M ≤ 2 * H.edgeSet.ncard := by
    rw [← hM_eq, hH_ncard_eq]
    exact card_support_le_two_mul_ncard_edgeSet G
  have hEν : H.edgeSet.ncard ≤ (Δ + 1) * H.matchingNumber := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    exact card_edgeFinset_le_add_one_mul_matchingNumber_of_forall_degree_le H
      fun v ↦ (H.degree_le_maxDegree v).trans hH_max
  have hν_pos : (0 : ℝ) < (H.matchingNumber : ℝ) := by
    exact_mod_cast matchingNumber_pos_iff.mpr (edgeSet_nonempty.mp hH_ne)
  have hE_pos : (0 : ℝ) < (H.edgeSet.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite H.edgeSet)).mpr hH_ne
  have hden_pos : (0 : ℝ) < (H.matchingNumber : ℝ) * (H.edgeSet.ncard : ℝ) :=
    mul_pos hν_pos hE_pos
  have hM2_le :
      (M : ℝ) ^ 2 ≤ 4 * ((Δ : ℝ) + 1) * ((H.matchingNumber : ℝ) * (H.edgeSet.ncard : ℝ)) := by
    have h1 : (M : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) := by exact_mod_cast hME
    have h2 : (H.edgeSet.ncard : ℝ) ≤ ((Δ : ℝ) + 1) * (H.matchingNumber : ℝ) := by
      exact_mod_cast hEν
    nlinarith
  have hratio_le :
      matchingSizeRamseyRatio G ≤
        (H.sizeRamseyNumber₂ H : ℝ) / ((H.matchingNumber : ℝ) * (H.edgeSet.ncard : ℝ)) := by
    rw [matchingSizeRamseyRatio_induce_support hG]
    exact matchingSizeRamseyRatio_le_div_matchingNumber hH_ne
  have hkrss_H :
      (H.sizeRamseyNumber₂ H : ℝ) ≤
        C * (M : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (Real.log (M : ℝ)) ^ (1 / (Δ : ℝ)) :=
    hKRSS H hH_max
  have hstep1 :
      matchingSizeRamseyRatio G ≤
        (4 * ((Δ : ℝ) + 1) * C) *
          ((M : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) / (M : ℝ) ^ 2 *
            (Real.log (M : ℝ)) ^ (1 / (Δ : ℝ))) := by
    have hdiv1 :
        (H.sizeRamseyNumber₂ H : ℝ) / ((H.matchingNumber : ℝ) * (H.edgeSet.ncard : ℝ)) ≤
          (C * (M : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (Real.log (M : ℝ)) ^ (1 / (Δ : ℝ))) /
            ((H.matchingNumber : ℝ) * (H.edgeSet.ncard : ℝ)) :=
      div_le_div_of_nonneg_right hkrss_H hden_pos.le
    have hdiv2 :
        (C * (M : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (Real.log (M : ℝ)) ^ (1 / (Δ : ℝ))) /
            ((H.matchingNumber : ℝ) * (H.edgeSet.ncard : ℝ)) ≤
          (4 * ((Δ : ℝ) + 1) *
            (C * (M : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (Real.log (M : ℝ)) ^ (1 / (Δ : ℝ)))) /
              (M : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hden_pos (sq_pos_of_pos hM_pos)]
      nlinarith
    have hring :
        (4 * ((Δ : ℝ) + 1) *
            (C * (M : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (Real.log (M : ℝ)) ^ (1 / (Δ : ℝ)))) /
              (M : ℝ) ^ 2 =
          (4 * ((Δ : ℝ) + 1) * C) *
            ((M : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) / (M : ℝ) ^ 2 *
              (Real.log (M : ℝ)) ^ (1 / (Δ : ℝ))) := by
      ring
    exact (hratio_le.trans (hdiv1.trans hdiv2)).trans_eq hring
  have hrpow_eq :
      (M : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) / (M : ℝ) ^ 2 * (Real.log (M : ℝ)) ^ (1 / (Δ : ℝ)) =
        (Real.log (M : ℝ) / (M : ℝ)) ^ (1 / (Δ : ℝ)) := by
    rw [← Real.rpow_two (M : ℝ), ← Real.rpow_sub hM_pos]
    have hexp : (2 : ℝ) - 1 / (Δ : ℝ) - 2 = -(1 / (Δ : ℝ)) := by ring
    rw [hexp, Real.rpow_neg hM_pos.le, ← Real.inv_rpow hM_pos.le, mul_comm,
      ← Real.mul_rpow hlog_nn (inv_nonneg.mpr hM_pos.le), ← div_eq_mul_inv]
  rwa [hM_eq, ← hrpow_eq]

/-- **Quantitative core-growth bound for all real degree bounds `c > 1`.** For every `c > 1`,
there exists a constant `K > 0` such that every finite nonempty simple graph `G` with
`(G.maxDegree : ℝ) < c` satisfies
`matchingSizeRamseyRatio G ≤ K * (Real.log M / M) ^ (1 / ((Nat.ceil c : ℝ) - 1))` where
`M = Nat.card G.support`. For `1 < c ≤ 2` (`Nat.ceil c = 2`) this is proved in Lean with standard
axioms; for `2 < c` it combines the self-Ramsey reduction, Vizing's edge bound, and
`Papers.arxiv_2604_16012.krss_sizeRamsey_bound`. -/
theorem matchingSizeRamseyRatio_le_of_maxDegree_lt :
    ∀ {c : ℝ}, 1 < c →
      ∃ K : ℝ, 0 < K ∧
        ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          G.edgeSet.Nonempty → (G.maxDegree : ℝ) < c →
          matchingSizeRamseyRatio G ≤
            K * (Real.log (Nat.card G.support : ℝ) / (Nat.card G.support : ℝ)) ^
              (1 / ((Nat.ceil c : ℝ) - 1)) := by
  intro c hc
  have hceil_ge : 2 ≤ Nat.ceil c := Nat.lt_ceil.mpr (by exact_mod_cast hc)
  set Δ : ℕ := Nat.ceil c - 1
  have hΔ_ge1 : 1 ≤ Δ := by omega
  have hΔ_real : (Δ : ℝ) = (Nat.ceil c : ℝ) - 1 := by
    have h1 : 1 ≤ Nat.ceil c := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [← hΔ_real]
  rcases eq_or_lt_of_le hΔ_ge1 with hΔ1 | hΔ2
  · refine ⟨2 / Real.log 2, div_pos two_pos (Real.log_pos one_lt_two),
        fun {V} _ G _ hG hmax ↦ ?_⟩
    have hGmax : G.maxDegree ≤ 1 := hΔ1 ▸ maxDegree_le_ceil_sub_one G hmax
    have hexp : 1 / (Δ : ℝ) = 1 := by rw [← hΔ1]; norm_num
    rw [hexp]
    exact matchingSizeRamseyRatio_le_of_maxDegree_le_one G hG hGmax
  · obtain ⟨K, hK, hbound⟩ := matchingSizeRamseyRatio_le_of_maxDegree_le_ge_two hΔ2
    exact ⟨K, hK, fun {V} _ G _ hG hmax ↦
      hbound G hG (maxDegree_le_ceil_sub_one G hmax)⟩

private lemma tendsto_log_div_rpow_zero {p : ℝ} (hp : 0 < p) {M : ℕ → ℝ}
    (hM : Filter.Tendsto M Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun N ↦ (Real.log (M N) / M N) ^ p) Filter.atTop (𝓝 0) :=
  ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hM).rpow_const_nhds_zero hp

private lemma tendsto_matchingSizeRamseyRatio_zero_of_bound {V : ℕ → Type*} [∀ N, Finite (V N)]
    (G : ∀ N, SimpleGraph (V N)) {N₀ : ℕ} (hG : ∀ N, N₀ ≤ N → (G N).edgeSet.Nonempty)
    {K p : ℝ} (hp : 0 < p)
    (hbound : ∀ N, N₀ ≤ N →
      matchingSizeRamseyRatio (G N) ≤
        K * (Real.log (Nat.card (G N).support : ℝ) / (Nat.card (G N).support : ℝ)) ^ p)
    (hM : Filter.Tendsto (fun N ↦ (Nat.card (G N).support : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun N ↦ matchingSizeRamseyRatio (G N)) Filter.atTop (𝓝 0) := by
  have hupper :
      Filter.Tendsto
        (fun N ↦ K * (Real.log (Nat.card (G N).support : ℝ) / (Nat.card (G N).support : ℝ)) ^ p)
        Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_log_div_rpow_zero hp hM)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop N₀] with N hN
    exact (matchingSizeRamseyRatio_mem_Icc (hG N hN)).1
  · filter_upwards [eventually_ge_atTop N₀] with N hN
    exact hbound N hN

/-- **Core-growth form of Erdős–Faudree Problem 2 (repaired real degree bound `c > 1`).** For
fixed real `c > 1` and any family `(G N)` of finite nonempty graphs on `V N` with
`G_N.maxDegree < c` for `N ≥ N₀`:
1. there exists `K > 0` such that
   `(G N).matchingSizeRamseyRatio ≤ K * (log M_N / M_N) ^ (1 / (⌈c⌉ - 1))` for all `N ≥ N₀`,
   where `M_N = Nat.card (G N).support`;
2. if `M_N → ∞`, then `(G N).matchingSizeRamseyRatio → 0`. -/
theorem thm_core_growth {c : ℝ} (hc : 1 < c) {N₀ : ℕ} {V : ℕ → Type*} [∀ N, Fintype (V N)]
    (G : ∀ N, SimpleGraph (V N)) [∀ N, DecidableRel (G N).Adj]
    (hG : ∀ N, N₀ ≤ N → (G N).edgeSet.Nonempty)
    (hdeg : ∀ N, N₀ ≤ N → ((G N).maxDegree : ℝ) < c) :
    (∃ K : ℝ, 0 < K ∧
      ∀ N, N₀ ≤ N →
        matchingSizeRamseyRatio (G N) ≤
          K * (Real.log (Nat.card (G N).support : ℝ) / (Nat.card (G N).support : ℝ)) ^
            (1 / ((Nat.ceil c : ℝ) - 1))) ∧
    (Filter.Tendsto (fun N ↦ (Nat.card (G N).support : ℝ)) Filter.atTop Filter.atTop →
      Filter.Tendsto (fun N ↦ matchingSizeRamseyRatio (G N)) Filter.atTop (𝓝 0)) := by
  obtain ⟨K, hK, hbound⟩ := matchingSizeRamseyRatio_le_of_maxDegree_lt hc
  have hquant : ∀ N, N₀ ≤ N →
      matchingSizeRamseyRatio (G N) ≤
        K * (Real.log (Nat.card (G N).support : ℝ) / (Nat.card (G N).support : ℝ)) ^
          (1 / ((Nat.ceil c : ℝ) - 1)) :=
    fun N hN ↦ hbound (G N) (hG N hN) (hdeg N hN)
  have hceil_ge : 2 ≤ Nat.ceil c := Nat.lt_ceil.mpr (by exact_mod_cast hc)
  have hp : (0 : ℝ) < 1 / ((Nat.ceil c : ℝ) - 1) := by
    have hsub : (0 : ℝ) < (Nat.ceil c : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Nat.ceil c : ℝ) := by exact_mod_cast hceil_ge
      linarith
    exact one_div_pos.mpr hsub
  exact ⟨⟨K, hK, hquant⟩, fun hM ↦
    tendsto_matchingSizeRamseyRatio_zero_of_bound G hG hp hquant hM⟩

/-- **Core-growth form of Erdős–Faudree Problem 2 (integer degree bound `c ≥ 2`).** When the
degree bound `c : ℕ` (`2 ≤ c`) is an integer, `Nat.ceil (c : ℝ) = c`, so the quantitative
estimate holds with the exact exponent `1 / ((c : ℝ) - 1)`. -/
theorem thm_core_growth_nat {c : ℕ} (hc : 2 ≤ c) {N₀ : ℕ} {V : ℕ → Type*} [∀ N, Fintype (V N)]
    (G : ∀ N, SimpleGraph (V N)) [∀ N, DecidableRel (G N).Adj]
    (hG : ∀ N, N₀ ≤ N → (G N).edgeSet.Nonempty)
    (hdeg : ∀ N, N₀ ≤ N → ((G N).maxDegree : ℝ) < (c : ℝ)) :
    (∃ K : ℝ, 0 < K ∧
      ∀ N, N₀ ≤ N →
        matchingSizeRamseyRatio (G N) ≤
          K * (Real.log (Nat.card (G N).support : ℝ) / (Nat.card (G N).support : ℝ)) ^
            (1 / ((c : ℝ) - 1))) ∧
    (Filter.Tendsto (fun N ↦ (Nat.card (G N).support : ℝ)) Filter.atTop Filter.atTop →
      Filter.Tendsto (fun N ↦ matchingSizeRamseyRatio (G N)) Filter.atTop (𝓝 0)) := by
  have hc_real : (1 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 1 < c)
  simpa only [Nat.ceil_natCast] using thm_core_growth hc_real G hG hdeg

end CoreGrowthTheorem

/-! ### 3. Connected Bounded-Degree Families -/

section ConnectedBoundedDegree

private lemma connected_support_properties {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    G.support = Set.univ ∧ G.edgeSet.Nonempty ∧ Nat.card G.support = Fintype.card V := by
  have hsupp : G.support = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun u ↦ ?_
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v, huv⟩ := exists_ne u
    obtain ⟨w, huw⟩ := (hconn.preconnected u v).nonempty_neighborSet_left huv.symm
    exact G.mem_support.mpr ⟨w, huw⟩
  have hne : G.edgeSet.Nonempty := by
    have hpos : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨u⟩ := hpos
    obtain ⟨w, huw⟩ := G.mem_support.mp (hsupp ▸ Set.mem_univ u)
    exact ⟨s(u, w), huw⟩
  have hsupp_card : Nat.card G.support = Fintype.card V := by
    rw [hsupp, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card]
  exact ⟨hsupp, hne, hsupp_card⟩

/-- **Connected bounded-degree convergence (real degree bound `c > 1`).** Every family `(G N)` of
connected graphs on `V N` (`|V N| = N` for `N ≥ N₀`) with `((G N).maxDegree : ℝ) < c` for
`N ≥ N₀` satisfies `(G N).matchingSizeRamseyRatio → 0` as `N → ∞`, with the quantitative rate
`K * (Real.log N / N) ^ (1 / ((Nat.ceil c : ℝ) - 1))` for `N ≥ max N₀ 2`. -/
theorem cor_connected_two {c : ℝ} (hc : 1 < c) {N₀ : ℕ} {V : ℕ → Type*}
    [∀ N, Fintype (V N)] (G : ∀ N, SimpleGraph (V N)) [∀ N, DecidableRel (G N).Adj]
    (hcard : ∀ N, N₀ ≤ N → Fintype.card (V N) = N)
    (hconn : ∀ N, N₀ ≤ N → (G N).Connected)
    (hdeg : ∀ N, N₀ ≤ N → ((G N).maxDegree : ℝ) < c) :
    Filter.Tendsto (fun N ↦ matchingSizeRamseyRatio (G N)) Filter.atTop (𝓝 0) ∧
      ∃ K : ℝ, 0 < K ∧
        ∀ N, max N₀ 2 ≤ N →
          matchingSizeRamseyRatio (G N) ≤
            K * (Real.log (N : ℝ) / (N : ℝ)) ^ (1 / ((Nat.ceil c : ℝ) - 1)) := by
  let N₁ : ℕ := max N₀ 2
  have hG_ne : ∀ N, N₁ ≤ N → (G N).edgeSet.Nonempty := fun N hN ↦
    (connected_support_properties (hconn N ((le_max_left N₀ 2).trans hN))
      (by rw [hcard N ((le_max_left N₀ 2).trans hN)]; exact (le_max_right N₀ 2).trans hN)).2.1
  have hsupp_card : ∀ N, N₁ ≤ N → Nat.card (G N).support = N := fun N hN ↦ by
    rw [(connected_support_properties (hconn N ((le_max_left N₀ 2).trans hN))
      (by rw [hcard N ((le_max_left N₀ 2).trans hN)]
          exact (le_max_right N₀ 2).trans hN)).2.2,
      hcard N ((le_max_left N₀ 2).trans hN)]
  obtain ⟨⟨K, hK, hquant⟩, hlim⟩ :=
    thm_core_growth hc G hG_ne fun N hN ↦ hdeg N ((le_max_left N₀ 2).trans hN)
  have hM : Filter.Tendsto (fun N ↦ (Nat.card (G N).support : ℝ)) Filter.atTop Filter.atTop := by
    refine tendsto_natCast_atTop_atTop.congr' ((eventually_ge_atTop N₁).mono fun N hN ↦ ?_)
    dsimp only
    rw [hsupp_card N hN]
  refine ⟨hlim hM, K, hK, fun N hN ↦ ?_⟩
  simpa only [hsupp_card N hN] using hquant N hN

/-- **Connected bounded-degree convergence (integer degree bound `c ≥ 2`).** Specialization of
`SimpleGraph.cor_connected_two` to integer `c ≥ 2`, giving the exact exponent
`1 / ((c : ℝ) - 1)`. -/
theorem cor_connected_two_nat {c : ℕ} (hc : 2 ≤ c) {N₀ : ℕ} {V : ℕ → Type*}
    [∀ N, Fintype (V N)] (G : ∀ N, SimpleGraph (V N)) [∀ N, DecidableRel (G N).Adj]
    (hcard : ∀ N, N₀ ≤ N → Fintype.card (V N) = N)
    (hconn : ∀ N, N₀ ≤ N → (G N).Connected)
    (hdeg : ∀ N, N₀ ≤ N → ((G N).maxDegree : ℝ) < (c : ℝ)) :
    Filter.Tendsto (fun N ↦ matchingSizeRamseyRatio (G N)) Filter.atTop (𝓝 0) ∧
      ∃ K : ℝ, 0 < K ∧
        ∀ N, max N₀ 2 ≤ N →
          matchingSizeRamseyRatio (G N) ≤
            K * (Real.log (N : ℝ) / (N : ℝ)) ^ (1 / ((c : ℝ) - 1)) := by
  have hc_real : (1 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 1 < c)
  simpa only [Nat.ceil_natCast] using cor_connected_two hc_real G hcard hconn hdeg

end ConnectedBoundedDegree

/-! ### 4. Counterexample for Non-Integer Degree Bound $c = 3/2$ -/

section Counterexample

/-- The `N`-vertex graph $\lfloor N / 2 \rfloor K_2 \cup (N \bmod 2) K_1$ realized on `Fin N`. -/
noncomputable def coreGrowthCounterexample (N : ℕ) : SimpleGraph (Fin N) :=
  (cliqueUnion (fun _ : Fin (N / 2) ↦ 2) ⊕g (⊥ : SimpleGraph (Fin (N % 2)))).overFin
    (by
      simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
        Finset.card_univ, smul_eq_mul]
      omega)

/-- Definitional unfolding of `SimpleGraph.coreGrowthCounterexample`. -/
lemma coreGrowthCounterexample_def (N : ℕ) :
    coreGrowthCounterexample N =
      (cliqueUnion (fun _ : Fin (N / 2) ↦ 2) ⊕g (⊥ : SimpleGraph (Fin (N % 2)))).overFin
        (by
          simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
            Finset.card_univ, smul_eq_mul]
          omega) := rfl

/-- Canonical graph isomorphism between
`cliqueUnion (fun _ : Fin (N / 2) ↦ 2) ⊕g (⊥ : SimpleGraph (Fin (N % 2)))` and
`SimpleGraph.coreGrowthCounterexample N`. -/
noncomputable def coreGrowthCounterexampleIso (N : ℕ) :
    (cliqueUnion (fun _ : Fin (N / 2) ↦ 2) ⊕g (⊥ : SimpleGraph (Fin (N % 2)))) ≃g
      coreGrowthCounterexample N :=
  (cliqueUnion (fun _ : Fin (N / 2) ↦ 2) ⊕g (⊥ : SimpleGraph (Fin (N % 2)))).overFinIso
    (by
      simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
        Finset.card_univ, smul_eq_mul]
      omega)

private lemma coreGrowthCounterexample_edgeSet_nonempty {N : ℕ} (hN : 2 ≤ N) :
    (coreGrowthCounterexample N).edgeSet.Nonempty := by
  have hm : 1 ≤ N / 2 := by omega
  obtain ⟨e, he⟩ := edgeSet_cliqueUnion_two_nonempty hm
  induction e using Sym2.ind with | _ u v =>
  have huv : (cliqueUnion (fun _ : Fin (N / 2) ↦ 2) ⊕g
      (⊥ : SimpleGraph (Fin (N % 2)))).Adj (.inl u) (.inl v) :=
    sum_adj_inl.mpr he
  let iso := coreGrowthCounterexampleIso N
  exact ⟨s(iso (.inl u), iso (.inl v)), iso.map_rel_iff.mpr huv⟩

private lemma coreGrowthCounterexample_maxDegree_le_one (N : ℕ)
    [DecidableRel (coreGrowthCounterexample N).Adj] :
    (coreGrowthCounterexample N).maxDegree ≤ 1 := by
  classical
  let H := cliqueUnion (fun _ : Fin (N / 2) ↦ 2) ⊕g (⊥ : SimpleGraph (Fin (N % 2)))
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  rw [← (coreGrowthCounterexampleIso N).maxDegree_eq]
  refine H.maxDegree_le_of_forall_degree_le 1 fun x ↦ ?_
  rcases x with u | v
  · rw [degree_sum_inl, degree_cliqueUnion]
  · rw [degree_sum_inr, bot_degree]
    exact Nat.zero_le 1

private lemma coreGrowthCounterexample_card_support (N : ℕ) :
    Nat.card (coreGrowthCounterexample N).support = 2 * (N / 2) := by
  classical
  let _ : DecidableRel (coreGrowthCounterexample N).Adj := Classical.decRel _
  let H₀ := cliqueUnion (fun _ : Fin (N / 2) ↦ 2)
  let H₁ := (⊥ : SimpleGraph (Fin (N % 2)))
  let H := (coreGrowthCounterexample N).induce (coreGrowthCounterexample N).support
  have hH_supp : H.support = Set.univ :=
    support_induce_support_eq_univ (coreGrowthCounterexample N)
  have hH_max : H.maxDegree ≤ 1 := by
    rw [maxDegree_induce_support_eq]
    exact coreGrowthCounterexample_maxDegree_le_one N
  have hH_deg : ∀ v : (coreGrowthCounterexample N).support,
      (H.neighborSet v).ncard ≤ 1 := fun v ↦ by
    rw [ncard_neighborSet]
    exact (H.degree_le_maxDegree v).trans hH_max
  have h2m := two_mul_matchingNumber_eq_card_of_forall_degree_le_one_of_support_univ hH_supp hH_deg
  have hsum_ncard : (H₀ ⊕g H₁).edgeSet.ncard = N / 2 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_sum,
      card_edgeFinset_cliqueUnion]
    simp [H₁]
  have hm_eq : H.matchingNumber = N / 2 := by
    rw [matchingNumber_induce_support, ← (coreGrowthCounterexampleIso N).matchingNumber_eq]
    refine le_antisymm ?_ ?_
    · rw [matchingNumber_le_iff]
      intro j hj
      rcases hj with ⟨c⟩
      have hcard : (cliqueUnion (fun _ : Fin j ↦ 2)).edgeSet.ncard ≤ (H₀ ⊕g H₁).edgeSet.ncard := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        exact Nat.card_le_card_of_injective c.mapEdgeSet c.mapEdgeSet.injective
      rwa [ncard_edgeSet_cliqueUnion_two', hsum_ncard] at hcard
    · have hle := matchingNumber_isContained (Embedding.sumInl (G := H₀) (H := H₁)).isContained
      simpa only [H₀, matchingNumber_cliqueUnion_two] using hle
  omega

private lemma coreGrowthCounterexample_matchingSizeRamseyRatio {N : ℕ} (hN : 2 ≤ N) :
    matchingSizeRamseyRatio (coreGrowthCounterexample N) = 1 / ((N / 2 : ℕ) : ℝ) := by
  have hm : 1 ≤ N / 2 := by omega
  rw [← matchingSizeRamseyRatio_congr (coreGrowthCounterexampleIso N),
    matchingSizeRamseyRatio_sum_bot (edgeSet_cliqueUnion_two_nonempty hm) (N % 2),
    matchingSizeRamseyRatio_cliqueUnion_two hm]

/-- **Verified counterexample to the literal `1 / (c - 1)` exponent for non-integer `c = 3 / 2`.**
The matching family `Papers.arxiv_2604_16012.coreGrowthCounterexample N`
($\lfloor N / 2 \rfloor K_2 \cup (N \bmod 2) K_1$) satisfies `edgeSet.Nonempty`,
`Fintype.card (Fin N) = N`, `maxDegree < 3 / 2`, and `Nat.card support → ∞` for `N ≥ 2`, with
`matchingSizeRamseyRatio (coreGrowthCounterexample N) = 1 / (N / 2)`. For every constant `K > 0`,
arbitrarily large `N ≥ 2` violate the literal upper bound
`K * (Real.log M_N / M_N) ^ (1 / (3 / 2 - 1))`. -/
theorem errata_core_growth_counterexample_three_halves :
    let c : ℝ := 3 / 2
    1 < c ∧
      (∀ N, 2 ≤ N →
        let _ : DecidableRel (coreGrowthCounterexample N).Adj := Classical.decRel _
        (coreGrowthCounterexample N).edgeSet.Nonempty ∧
          Fintype.card (Fin N) = N ∧
          ((coreGrowthCounterexample N).maxDegree : ℝ) < c) ∧
      Filter.Tendsto (fun N ↦ (Nat.card (coreGrowthCounterexample N).support : ℝ))
        Filter.atTop Filter.atTop ∧
      (∀ N, 2 ≤ N →
        matchingSizeRamseyRatio (coreGrowthCounterexample N) = 1 / ((N / 2 : ℕ) : ℝ)) ∧
      (∀ K : ℝ, 0 < K → ∃ N : ℕ, 2 ≤ N ∧
        K * (Real.log (Nat.card (coreGrowthCounterexample N).support : ℝ) /
            (Nat.card (coreGrowthCounterexample N).support : ℝ)) ^
          (1 / (c - 1)) < matchingSizeRamseyRatio (coreGrowthCounterexample N)) := by
  let M : ℕ → ℝ := fun N ↦ (Nat.card (coreGrowthCounterexample N).support : ℝ)
  have hM_eq : ∀ N, M N = 2 * ((N / 2 : ℕ) : ℝ) := fun N ↦ by
    dsimp only [M]
    rw [coreGrowthCounterexample_card_support]
    push_cast
    ring
  have hM_tendsto : Filter.Tendsto M Filter.atTop Filter.atTop := by
    have hshift : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) - 1) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono' Filter.atTop ?_ hshift
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hnat : N - 1 ≤ Nat.card (coreGrowthCounterexample N).support := by
      rw [coreGrowthCounterexample_card_support]
      omega
    have hreal : ((N - 1 : ℕ) : ℝ) ≤ (Nat.card (coreGrowthCounterexample N).support : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub hN, Nat.cast_one] at hreal
    exact hreal
  refine ⟨by norm_num, fun N hN ↦ ?_, hM_tendsto,
      fun N hN ↦ coreGrowthCounterexample_matchingSizeRamseyRatio hN, fun K hK ↦ ?_⟩
  · let _ : DecidableRel (coreGrowthCounterexample N).Adj := Classical.decRel _
    refine ⟨coreGrowthCounterexample_edgeSet_nonempty hN, Fintype.card_fin N, ?_⟩
    have hdeg1 : ((coreGrowthCounterexample N).maxDegree : ℝ) ≤ 1 := by
      exact_mod_cast coreGrowthCounterexample_maxDegree_le_one N
    linarith
  · have hlog2 : Filter.Tendsto (fun x : ℝ ↦ Real.log x ^ (2 : ℝ) / x ^ (1 : ℝ))
        Filter.atTop (𝓝 0) :=
      (isLittleO_log_rpow_rpow_atTop (2 : ℝ) zero_lt_one).tendsto_div_nhds_zero
    have hlim : Filter.Tendsto (fun N ↦ K * (Real.log (M N) ^ (2 : ℝ) / M N ^ (1 : ℝ)))
        Filter.atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using tendsto_const_nhds.mul (hlog2.comp hM_tendsto)
    have hev : ∀ᶠ N in Filter.atTop, 2 ≤ N ∧ K * (Real.log (M N) ^ (2 : ℝ) / M N ^ (1 : ℝ)) < 2 :=
      (eventually_ge_atTop 2).and (hlim.eventually (gt_mem_nhds (by norm_num)))
    obtain ⟨N, hN, hlt⟩ := hev.exists
    refine ⟨N, hN, ?_⟩
    have hm_pos : (0 : ℝ) < ((N / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / 2)
    have hM_pos : 0 < M N := by rw [hM_eq N]; positivity
    have hexp : (1 : ℝ) / ((3 / 2 : ℝ) - 1) = 2 := by norm_num
    have hLHS :
        K * (Real.log (M N) / M N) ^ ((1 : ℝ) / ((3 / 2 : ℝ) - 1)) =
          (K * (Real.log (M N) ^ (2 : ℝ) / M N ^ (1 : ℝ))) / M N := by
      rw [hexp, Real.rpow_two, Real.rpow_two, Real.rpow_one, div_pow]
      field_simp [hM_pos.ne']
    have hRHS : matchingSizeRamseyRatio (coreGrowthCounterexample N) = 2 / M N := by
      rw [coreGrowthCounterexample_matchingSizeRamseyRatio hN, hM_eq N]
      field_simp [hm_pos.ne']
    change K * (Real.log (M N) / M N) ^ ((1 : ℝ) / ((3 / 2 : ℝ) - 1)) <
      matchingSizeRamseyRatio (coreGrowthCounterexample N)
    rw [hLHS, hRHS]
    exact div_lt_div_of_pos_right hlt hM_pos

end Counterexample

end Papers.arxiv_2604_16012

