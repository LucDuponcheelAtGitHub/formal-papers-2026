module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, "A tight
   1/3-approximation algorithm and fully polynomial-time approximation schemes for the Colored
   Knapsack Problem", arXiv:2609.17713 (v1), https://arxiv.org/abs/2609.17713v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17713.Defs
public import Papers.arxiv_2609_17713.Structure
public import Papers.arxiv_2609_17713.LPRounding
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear-Time $1/3$-Approximation Algorithm, Tightness, and Bounds

Formalizes Section 3 (Part B) of Ciccarelli and Furini (`arXiv:2609.17713v1`),
`manuscript.tex:431-651`:

- Algorithm 3.1 (`manuscript.tex:431-449`, $\textsc{LP-Round}$): `ColoredKnapsack.lpRound`.
- Theorem 3.1 (`manuscript.tex:451-566`):
  `ColoredKnapsack.lpRound_isFeasible`, `ColoredKnapsack.lpRound_profit_ge_third_lpObj`,
  `ColoredKnapsack.lpRound_profit_ge_third_opt`, `ColoredKnapsack.lpRoundPostOps`,
  `ColoredKnapsack.lpRound_postOps_le`, `ColoredKnapsack.lpRoundPostOps_costIsBigO`.
- Eq. (3.6) (`manuscript.tex:646-649`): `ColoredKnapsack.lpLowerBound`,
  `ColoredKnapsack.lpUpperBound`, `ColoredKnapsack.pMax_le_lpLowerBound`,
  `ColoredKnapsack.lpLowerBound_le_opt`, `ColoredKnapsack.opt_le_lpUpperBound`.
- Corollary 3.2 (`manuscript.tex:568-631`), Eq. (3.5) (`manuscript.tex:606-611`):
  `tightnessInstance`, `tightnessLPStar`, `tightnessLPStar_isOptimal_basic`,
  `tightness_lpRound_profit`, `tightness_opt_eq`, `tightness_ratio_tendsto`,
  `worstCasePerformanceRatio`, `lpRound_worstCasePerformanceRatio_eq_third`.
- Running example LP trace (`manuscript.tex:633-641`): `runningExampleLPStar`,
  `runningExampleLPStar_isOptimal_basic`, `runningExample_lpRound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17713

/-- Input bundle for the post-LP rounding step of Algorithm 3.1. -/
structure LPRoundInput where
  /-- Number of items $n$. -/
  n : ℕ
  /-- Number of colors $m$. -/
  m : ℕ
  /-- Colored knapsack instance. -/
  inst : ColoredKnapsack n m
  /-- LP solution vector $x \in \mathbb{R}^n$. -/
  x : Fin n → ℝ

open Finset

namespace ColoredKnapsack

variable {n m : ℕ} (I : ColoredKnapsack n m)

/-! ### Algorithm 3.1: The $\textsc{LP-Round}$ Algorithm -/

private lemma roundSet_nonempty_of_not_isColorFeasible {S₀ : Finset (Fin n)}
    (hcf : ¬ I.IsColorFeasible S₀) : S₀.Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  rw [isColorFeasible_iff] at hcf; simp [hempty] at hcf

private lemma dominantClass_nonempty_of_not_isColorFeasible {S₀ : Finset (Fin n)}
    (hcf : ¬ I.IsColorFeasible S₀) {c : Fin m} (hdom : I.IsDominantColor S₀ c) :
    (S₀ ∩ I.colorClass c).Nonempty := by
  rw [← Finset.card_pos, ← colorCount_def]
  rw [isDominantColor_iff] at hdom; rw [isColorFeasible_iff] at hcf; omega

/-- Rounded-down and repaired candidate set $S_{\mathrm{rep}}$ in Algorithm 3.1: starting from
$S_0 = \{i \in \mathcal{I} : x_i = 1\}$, if $S_0$ violates color feasibility then a minimum-profit
item $j \in S_0 \cap \mathcal{I}_c$ of a dominant color $c$ of $S_0$ is removed. -/
@[expose] noncomputable def lpRoundRep (x : Fin n → ℝ) : Finset (Fin n) := by
  classical
  let S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = 1
  exact
    if hcf : I.IsColorFeasible S₀ then S₀
    else
      have hS₀_ne : S₀.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty; rw [isColorFeasible_iff] at hcf
        simp [hempty] at hcf
      let c : Fin m := Classical.choose (I.exists_isDominantColor hS₀_ne)
      have hc_dom : I.IsDominantColor S₀ c :=
        Classical.choose_spec (I.exists_isDominantColor hS₀_ne)
      have hcol_ne : (S₀ ∩ I.colorClass c).Nonempty := by
        rw [← Finset.card_pos, ← colorCount_def]
        rw [isDominantColor_iff] at hc_dom; rw [isColorFeasible_iff] at hcf; omega
      let j : Fin n :=
        Classical.choose (Finset.exists_min_image (S₀ ∩ I.colorClass c) I.profit hcol_ne)
      S₀.erase j

theorem lpRoundRep_subset (x : Fin n → ℝ) :
    I.lpRoundRep x ⊆ Finset.univ.filter fun i ↦ x i = 1 := by
  classical
  dsimp [lpRoundRep]; split_ifs <;> [exact Finset.Subset.rfl; exact Finset.erase_subset _ _]

theorem lpRoundRep_eq_of_isColorFeasible {x : Fin n → ℝ}
    (hcf : I.IsColorFeasible (Finset.univ.filter fun i ↦ x i = 1)) :
    I.lpRoundRep x = Finset.univ.filter fun i ↦ x i = 1 := by
  classical
  dsimp [lpRoundRep]; split_ifs; rfl

theorem exists_erase_of_not_isColorFeasible {x : Fin n → ℝ}
    (hncf : ¬ I.IsColorFeasible (Finset.univ.filter fun i ↦ x i = 1)) :
    ∃ (c : Fin m) (j : Fin n),
      I.IsDominantColor (Finset.univ.filter fun i ↦ x i = 1) c ∧
      j ∈ (Finset.univ.filter fun i ↦ x i = 1) ∩ I.colorClass c ∧
      (∀ j' ∈ (Finset.univ.filter fun i ↦ x i = 1) ∩ I.colorClass c, I.profit j ≤ I.profit j') ∧
      I.lpRoundRep x = (Finset.univ.filter fun i ↦ x i = 1).erase j := by
  classical
  dsimp [lpRoundRep]; split_ifs
  set S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = 1
  have hS₀_ne := roundSet_nonempty_of_not_isColorFeasible I hncf
  set c : Fin m := Classical.choose (I.exists_isDominantColor hS₀_ne)
  have hc_dom : I.IsDominantColor S₀ c := Classical.choose_spec (I.exists_isDominantColor hS₀_ne)
  have hcol_ne := dominantClass_nonempty_of_not_isColorFeasible I hncf hc_dom
  have hmin := Classical.choose_spec
    (Finset.exists_min_image (S₀ ∩ I.colorClass c) I.profit hcol_ne)
  exact ⟨c, _, hc_dom, hmin.1, hmin.2, rfl⟩

/-- Algorithm 3.1 ($\textsc{LP-Round}$): rounds down an LP vector $x$ to
$S_0 = \{i \in \mathcal{I} : x_i = 1\}$, removes a minimum-profit item of a dominant color if
$S_0$ violates color feasibility, and returns the more profitable of the resulting set and a
maximum-profit singleton $\{r\}$ (when $n > 0$). -/
@[expose] noncomputable def lpRound (x : Fin n → ℝ) : Finset (Fin n) := by
  classical
  let S_rep : Finset (Fin n) := I.lpRoundRep x
  exact
    if hn : 0 < n then
      have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      let r : Fin n := Classical.choose (Finset.exists_max_image Finset.univ I.profit huniv_ne)
      if I.totalProfit S_rep < I.totalProfit {r} then {r} else S_rep
    else S_rep

theorem lpRound_eq_lpRoundRep_of_zero {x : Fin n → ℝ} (hn : n = 0) :
    I.lpRound x = I.lpRoundRep x := by
  classical
  dsimp [lpRound]; split_ifs <;> [omega; omega; rfl]

theorem lpRound_profit_ge_lpRoundRep (x : Fin n → ℝ) :
    I.totalProfit (I.lpRoundRep x) ≤ I.totalProfit (I.lpRound x) := by
  classical
  dsimp [lpRound]; split_ifs with hn hlt <;> [exact le_of_lt hlt; exact le_rfl; exact le_rfl]

theorem pMax_le_lpRound_profit [NeZero n] (x : Fin n → ℝ) :
    I.pMax ≤ I.totalProfit (I.lpRound x) := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let r : Fin n := Classical.choose (Finset.exists_max_image Finset.univ I.profit huniv_ne)
  have hr_max := (Classical.choose_spec (Finset.exists_max_image Finset.univ I.profit huniv_ne)).2
  obtain ⟨i₀, hi₀⟩ := I.exists_profit_eq_pMax
  have hp_le_r : I.pMax ≤ I.totalProfit {r} := by
    rw [← hi₀, totalProfit_singleton]; exact hr_max i₀ (Finset.mem_univ i₀)
  dsimp [lpRound]; split_ifs <;> [exact hp_le_r; exact le_trans hp_le_r (not_lt.mp ‹_›)]

theorem lpRound_eq_lpRoundRep_or_singleton (x : Fin n → ℝ) :
    I.lpRound x = I.lpRoundRep x ∨ ∃ r : Fin n, I.lpRound x = {r} := by
  classical
  dsimp [lpRound]; split_ifs <;> [exact Or.inr ⟨_, rfl⟩; exact Or.inl rfl; exact Or.inl rfl]

/-! ### Theorem 3.1: Feasibility, $1/3$-Guarantee, and $O(n)$ Operations -/

private lemma roundSet_and_frac_partition {x : Fin n → ℝ} (hx : I.IsLPFeasible x) (i : Fin n) :
    (x i = 1) ∨ (0 < x i ∧ x i < 1) ∨ (x i = 0) := by
  obtain ⟨h0, h1⟩ := hx.1 i
  rcases lt_or_eq_of_le h0 with hpos | heq
  · rcases lt_or_eq_of_le h1 with hlt | heq1
    · exact Or.inr (Or.inl ⟨hpos, hlt⟩)
    · exact Or.inl heq1
  · exact Or.inr (Or.inr heq.symm)

private lemma sum_univ_eq_roundSet_add_frac {x : Fin n → ℝ} (hx : I.IsLPFeasible x)
    (f : Fin n → ℝ) :
    ∑ i : Fin n, f i * x i =
      (∑ i ∈ Finset.univ.filter fun i ↦ x i = 1, f i) +
        ∑ i ∈ Finset.univ.filter fun i ↦ 0 < x i ∧ x i < 1, f i * x i := by
  let S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = 1
  let F : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < x i ∧ x i < 1
  have h1 : ∑ i : Fin n, f i * x i = ∑ i ∈ S₀ ∪ F, f i * x i := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro i _ hiNot
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S₀, F] at hiNot
    rcases roundSet_and_frac_partition I hx i with h1 | hf | h0
    · exact False.elim (hiNot (Or.inl h1))
    · exact False.elim (hiNot (Or.inr hf))
    · simp [h0]
  have hdisj : Disjoint S₀ F := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₀, F] at hi1 hi2
    linarith [hi1, hi2.2]
  rw [h1, Finset.sum_union hdisj]
  congr 1; exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, mul_one]

private lemma sum_eq_roundSet_add_frac {x : Fin n → ℝ} (hx : I.IsLPFeasible x)
    (A : Finset (Fin n)) :
    ∑ i ∈ A, x i =
      (((Finset.univ.filter fun i ↦ x i = 1) ∩ A).card : ℝ) +
        ∑ i ∈ (Finset.univ.filter fun i ↦ 0 < x i ∧ x i < 1) ∩ A, x i := by
  have h := sum_univ_eq_roundSet_add_frac I hx (fun i ↦ if i ∈ A then (1 : ℝ) else 0)
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] at h; rw [h]; simp

private lemma lpColorSlack_decomp {x : Fin n → ℝ} (hx : I.IsLPFeasible x) (c : Fin m) :
    I.lpColorSlack x c =
      (I.colorCount (Finset.univ.filter fun i ↦ x i = 1) c : ℝ) -
        (((Finset.univ.filter fun i ↦ x i = 1) \ I.colorClass c).card : ℝ) +
        (∑ i ∈ (Finset.univ.filter fun i ↦ 0 < x i ∧ x i < 1) ∩ I.colorClass c, x i) -
        (∑ i ∈ (Finset.univ.filter fun i ↦ 0 < x i ∧ x i < 1) \ I.colorClass c, x i) := by
  rw [lpColorSlack_def, sum_eq_roundSet_add_frac I hx (I.colorClass c),
    sum_eq_roundSet_add_frac I hx (Finset.univ \ I.colorClass c)]
  have h2 : (Finset.univ.filter fun i ↦ x i = 1) ∩ (Finset.univ \ I.colorClass c) =
      (Finset.univ.filter fun i ↦ x i = 1) \ I.colorClass c := by ext i; simp
  have h3 : (Finset.univ.filter fun i ↦ 0 < x i ∧ x i < 1) ∩ (Finset.univ \ I.colorClass c) =
      (Finset.univ.filter fun i ↦ 0 < x i ∧ x i < 1) \ I.colorClass c := by ext i; simp
  rw [colorCount_def, h2, h3]; ring

private lemma frac_sdiff_sum_lt_two {x : Fin n → ℝ} (hx : I.IsBasicLPFeasible x) (c : Fin m) :
    ∑ i ∈ (Finset.univ.filter fun i ↦ 0 < x i ∧ x i < 1) \ I.colorClass c, x i < 2 := by
  set F : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < x i ∧ x i < 1
  rcases eq_empty_or_nonempty (F \ I.colorClass c) with hemp | hne
  · rw [hemp, Finset.sum_empty]; norm_num
  · have hlt := Finset.sum_lt_sum_of_nonempty hne fun i hi ↦
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2.2
    have hcard : ((F \ I.colorClass c).card : ℝ) ≤ 2 := by
      exact_mod_cast le_trans (Finset.card_le_card Finset.sdiff_subset) hx.fractional_card_le_two
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hlt; linarith

theorem roundSet_tight_of_not_isColorFeasible {x : Fin n → ℝ} (hx : I.IsBasicLPFeasible x)
    {c : Fin m} (hncf : ¬ I.IsColorFeasible (Finset.univ.filter fun i ↦ x i = 1))
    (hdom : I.IsDominantColor (Finset.univ.filter fun i ↦ x i = 1) c) :
    I.colorCount (Finset.univ.filter fun i ↦ x i = 1) c =
      ((Finset.univ.filter fun i ↦ x i = 1) \ I.colorClass c).card + 2 := by
  set S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = 1
  have hslack := hx.1.2.2 c; rw [lpColorSlack_decomp I hx.1 c] at hslack
  have hnonneg : 0 ≤ ∑ i ∈ (Finset.univ.filter fun i ↦ 0 < x i ∧ x i < 1) ∩ I.colorClass c, x i :=
    Finset.sum_nonneg fun i _ ↦ (hx.1.1 i).1
  have hlt := frac_sdiff_sum_lt_two I hx c
  have hreal : (I.colorCount S₀ c : ℝ) < ((S₀ \ I.colorClass c).card : ℝ) + 3 := by
    change (I.colorCount S₀ c : ℝ) - ((S₀ \ I.colorClass c).card : ℝ) + _ - _ ≤ 1 at hslack
    linarith
  have hnat : I.colorCount S₀ c < (S₀ \ I.colorClass c).card + 3 := by exact_mod_cast hreal
  have hsplit := I.card_sdiff_colorClass S₀ c
  rw [isColorFeasible_iff] at hncf; rw [isDominantColor_iff] at hdom; omega

private lemma lpRoundRep_isColorFeasible {x : Fin n → ℝ} (hx : I.IsBasicLPFeasible x) :
    I.IsColorFeasible (I.lpRoundRep x) := by
  set S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = 1
  by_cases hcf : I.IsColorFeasible S₀
  · rw [lpRoundRep_eq_of_isColorFeasible I hcf]; exact hcf
  · obtain ⟨c, j, hc_dom, hj_mem, _, hrep_eq⟩ := exists_erase_of_not_isColorFeasible I hcf
    change I.lpRoundRep x = S₀.erase j at hrep_eq; rw [hrep_eq]
    have hjS₀ : j ∈ S₀ := (Finset.mem_inter.mp hj_mem).1
    have hjc : I.color j = c := I.mem_colorClass_iff.mp (Finset.mem_inter.mp hj_mem).2
    have htight_c := roundSet_tight_of_not_isColorFeasible I hx hcf hc_dom
    change I.colorCount S₀ c = (S₀ \ I.colorClass c).card + 2 at htight_c
    have hsplit := I.card_sdiff_colorClass S₀ c
    have hcard_rep : (S₀.erase j).card + 1 = S₀.card := Finset.card_erase_add_one hjS₀
    have hdrop_c : I.colorCount (S₀.erase j) c + 1 = I.colorCount S₀ c := by
      simpa [hjc] using I.colorCount_erase_of_eq hjS₀
    rw [isColorFeasible_iff, two_mul_maxColorCount_le_iff]; intro h
    by_cases hhc : h = c
    · subst h; omega
    · have hkeep : I.colorCount (S₀.erase j) h = I.colorCount S₀ h :=
        I.colorCount_erase_of_ne (by rw [hjc]; exact Ne.symm hhc)
      have hsub : S₀ ∩ I.colorClass h ⊆ S₀ \ I.colorClass c := by
        intro i hi; simp only [Finset.mem_inter, Finset.mem_sdiff, mem_colorClass_iff] at hi ⊢
        exact ⟨hi.1, fun hic ↦ hhc (hi.2.symm.trans hic)⟩
      have hle_h : I.colorCount S₀ h ≤ (S₀ \ I.colorClass c).card := by
        rw [colorCount_def]; exact Finset.card_le_card hsub
      omega

/-- Theorem 3.1 (feasibility): when $w_i \le b$ for all $i \in \mathcal{I}$ and $x$ is a basic
LP-feasible solution to $\mathrm{LP_{Col}}$, $\textsc{LP-Round}(x)$ is a feasible
$\mathrm{ColKP}$ solution. -/
theorem lpRound_isFeasible (hw : ∀ i : Fin n, I.weight i ≤ I.capacity)
    {x : Fin n → ℝ} (hx : I.IsBasicLPFeasible x) :
    I.IsFeasible (I.lpRound x) := by
  rcases I.lpRound_eq_lpRoundRep_or_singleton x with hrep | ⟨r, hsing⟩
  · rw [hrep]; refine ⟨?_, lpRoundRep_isColorFeasible I hx⟩
    set S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = 1
    have hw_mono := I.totalWeight_mono (lpRoundRep_subset I x)
    have hw_lp : (I.totalWeight S₀ : ℝ) ≤ (I.capacity : ℝ) := by
      calc (I.totalWeight S₀ : ℝ)
          = ∑ i ∈ S₀, (I.weight i : ℝ) * x i := by
            rw [totalWeight_def, Int.cast_sum]
            exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, mul_one]
        _ ≤ ∑ i : Fin n, (I.weight i : ℝ) * x i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S₀) fun i _ _ ↦
              mul_nonneg (by exact_mod_cast le_of_lt (I.weight_pos i)) (hx.1.1 i).1
        _ = I.lpWeight x := (I.lpWeight_def x).symm
        _ ≤ (I.capacity : ℝ) := hx.1.2.1
    exact le_trans hw_mono (Int.cast_le.mp hw_lp)
  · rw [hsing]; exact I.isFeasible_singleton (hw r)

private lemma repair_frac_structure {x : Fin n → ℝ} (hx : I.IsBasicLPFeasible x) {c : Fin m}
    (htight_c : I.colorCount (Finset.univ.filter fun i ↦ x i = 1) c =
      ((Finset.univ.filter fun i ↦ x i = 1) \ I.colorClass c).card + 2) :
    ∃ a b : Fin n, a ≠ b ∧
      (Finset.univ.filter fun i ↦ 0 < x i ∧ x i < 1) = {a, b} ∧
      a ∉ I.colorClass c ∧ b ∉ I.colorClass c ∧ x a + x b = 1 := by
  set S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = 1
  set F : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < x i ∧ x i < 1
  have hF_le : F.card ≤ 2 := hx.fractional_card_le_two
  have hslack_c := hx.1.2.2 c; rw [lpColorSlack_decomp I hx.1 c] at hslack_c
  have htight_real : (I.colorCount S₀ c : ℝ) - ((S₀ \ I.colorClass c).card : ℝ) = 2 := by
    have : (I.colorCount S₀ c : ℝ) = ((S₀ \ I.colorClass c).card : ℝ) + 2 := by
      exact_mod_cast htight_c
    linarith
  have hnonneg_in : 0 ≤ ∑ i ∈ F ∩ I.colorClass c, x i := Finset.sum_nonneg fun i _ ↦ (hx.1.1 i).1
  have hsum_out_ge : 1 ≤ ∑ i ∈ F \ I.colorClass c, x i := by
    change _ + (∑ i ∈ F ∩ I.colorClass c, x i) - (∑ i ∈ F \ I.colorClass c, x i) ≤ 1 at hslack_c
    linarith
  have hcard_out_ge : 2 ≤ (F \ I.colorClass c).card := by
    by_contra hlt1
    have hle1 : ((F \ I.colorClass c).card : ℝ) ≤ 1 := by exact_mod_cast (by omega : _ ≤ 1)
    rcases eq_empty_or_nonempty (F \ I.colorClass c) with hemp | hne
    · rw [hemp, Finset.sum_empty] at hsum_out_ge; linarith
    · have hlt := Finset.sum_lt_sum_of_nonempty hne fun i hi ↦
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2.2
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hlt; linarith
  have hcard_sdiff_le := Finset.card_le_card (Finset.sdiff_subset (s := F) (t := I.colorClass c))
  have hF_eq_two : F.card = 2 := by omega
  have hF_sdiff_eq : F \ I.colorClass c = F :=
    Finset.eq_of_subset_of_card_le Finset.sdiff_subset (by omega)
  obtain ⟨a, b, hab, hFab⟩ := Finset.card_eq_two.mp hF_eq_two
  have haF : a ∈ F := by rw [hFab]; simp
  have hbF : b ∈ F := by rw [hFab]; simp
  have ha_not : a ∉ I.colorClass c := by
    rw [← hF_sdiff_eq] at haF; exact (Finset.mem_sdiff.mp haF).2
  have hb_not : b ∉ I.colorClass c := by
    rw [← hF_sdiff_eq] at hbF; exact (Finset.mem_sdiff.mp hbF).2
  have hsplit := I.card_sdiff_colorClass S₀ c
  have hslack_other : ∀ h : Fin m, h ≠ c → I.lpColorSlack x h ≠ 1 := by
    intro h hhc
    have hsub_h : S₀ ∩ I.colorClass h ⊆ S₀ \ I.colorClass c := by
      intro i hi; simp only [Finset.mem_inter, Finset.mem_sdiff, mem_colorClass_iff] at hi ⊢
      exact ⟨hi.1, fun hic ↦ hhc (hi.2.symm.trans hic)⟩
    have hle_h : I.colorCount S₀ h ≤ (S₀ \ I.colorClass c).card := by
      rw [colorCount_def]; exact Finset.card_le_card hsub_h
    have hsplit_h := I.card_sdiff_colorClass S₀ h
    have hdiff_h : (I.colorCount S₀ h : ℝ) - ((S₀ \ I.colorClass h).card : ℝ) ≤ -2 := by
      have : (I.colorCount S₀ h : ℝ) + 2 ≤ ((S₀ \ I.colorClass h).card : ℝ) := by
        exact_mod_cast (by omega : I.colorCount S₀ h + 2 ≤ (S₀ \ I.colorClass h).card)
      linarith
    have hfrac_in_lt : ∑ i ∈ F ∩ I.colorClass h, x i < 2 := by
      calc ∑ i ∈ F ∩ I.colorClass h, x i ≤ ∑ i ∈ F, x i :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun i _ _ ↦ (hx.1.1 i).1
        _ = x a + x b := by rw [hFab, Finset.sum_pair hab]
        _ < 2 := by linarith [(Finset.mem_filter.mp haF).2.2, (Finset.mem_filter.mp hbF).2.2]
    have hfrac_out_nonneg : 0 ≤ ∑ i ∈ F \ I.colorClass h, x i :=
      Finset.sum_nonneg fun i _ ↦ (hx.1.1 i).1
    rw [lpColorSlack_decomp I hx.1 h]
    change (I.colorCount S₀ h : ℝ) - ((S₀ \ I.colorClass h).card : ℝ) +
      (∑ i ∈ F ∩ I.colorClass h, x i) - (∑ i ∈ F \ I.colorClass h, x i) ≠ 1
    linarith
  have hcol_c_tight : I.lpColorSlack x c = 1 := by
    by_contra hnot_tight
    let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ (I.weight b : ℝ) * v a - (I.weight a : ℝ) * v b
        map_add' := fun u v ↦ by simp; ring
        map_smul' := fun r v ↦ by simp; ring }
    have hφ_zero : ∀ v ∈ I.activeNormalSet x, φ v = 0 := by
      intro v hv
      rcases hv with ⟨i, hi01, rfl⟩ | ⟨_, rfl⟩ | ⟨h, hh_eq, rfl⟩
      · have hia : i ≠ a := by
          rintro rfl; rcases hi01 with h0 | h1 <;>
            linarith [(Finset.mem_filter.mp haF).2.1, (Finset.mem_filter.mp haF).2.2]
        have hib : i ≠ b := by
          rintro rfl; rcases hi01 with h0 | h1 <;>
            linarith [(Finset.mem_filter.mp hbF).2.1, (Finset.mem_filter.mp hbF).2.2]
        simp [φ, Ne.symm hia, Ne.symm hib]
      · simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]; ring
      · have hhc : h = c := by by_contra hne; exact hslack_other h hne hh_eq
        subst h; exact False.elim (hnot_tight hh_eq)
    have hφ_ea : φ (Pi.single a (1 : ℝ)) = 0 :=
      Submodule.span_induction (p := fun v _ ↦ φ v = 0)
        (fun v hv ↦ hφ_zero v hv) (map_zero φ)
        (fun u v _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
        (fun r v _ hv ↦ by rw [map_smul, hv, smul_zero]) (by rw [hx.2]; trivial)
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same,
      Pi.single_eq_of_ne (Ne.symm hab), mul_one, mul_zero, sub_zero] at hφ_ea
    have hwb_pos : (0 : ℝ) < (I.weight b : ℝ) := Int.cast_pos.mpr (I.weight_pos b)
    linarith
  have hxab_eq : x a + x b = 1 := by
    rw [lpColorSlack_decomp I hx.1 c] at hcol_c_tight
    have hFin : F ∩ I.colorClass c = ∅ := by
      ext i; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hiF hic; rw [← hF_sdiff_eq] at hiF; exact (Finset.mem_sdiff.mp hiF).2 hic
    change (I.colorCount S₀ c : ℝ) - ((S₀ \ I.colorClass c).card : ℝ) +
      (∑ i ∈ F ∩ I.colorClass c, x i) - (∑ i ∈ F \ I.colorClass c, x i) = 1 at hcol_c_tight
    rw [htight_real, hFin, Finset.sum_empty, hF_sdiff_eq, hFab, Finset.sum_pair hab] at hcol_c_tight
    linarith
  exact ⟨a, b, hab, hFab, ha_not, hb_not, hxab_eq⟩

private lemma lpRoundRep_profit_ge_lpObj_sub_two_pMax [NeZero n] (hp : 0 < I.pMax)
    {x : Fin n → ℝ} (hx : I.IsBasicLPFeasible x) :
    I.lpObj x - 2 * (I.pMax : ℝ) ≤ (I.totalProfit (I.lpRoundRep x) : ℝ) := by
  set S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = 1
  set F : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < x i ∧ x i < 1
  have hp_nonneg : (0 : ℝ) ≤ (I.pMax : ℝ) := by exact_mod_cast le_of_lt hp
  have hobj_decomp : I.lpObj x = (I.totalProfit S₀ : ℝ) + ∑ i ∈ F, (I.profit i : ℝ) * x i := by
    rw [lpObj_def, sum_univ_eq_roundSet_add_frac I hx.1, totalProfit_def, Int.cast_sum]
  by_cases hcf : I.IsColorFeasible S₀
  · rw [lpRoundRep_eq_of_isColorFeasible I hcf, hobj_decomp]
    have hfrac_le : ∑ i ∈ F, (I.profit i : ℝ) * x i ≤ 2 * (I.pMax : ℝ) := by
      calc ∑ i ∈ F, (I.profit i : ℝ) * x i ≤ ∑ _i ∈ F, (I.pMax : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ by
              have hpi : (I.profit i : ℝ) ≤ (I.pMax : ℝ) := Int.cast_le.mpr (I.profit_le_pMax i)
              have hxi0 := (hx.1.1 i).1; have hxi1 := (hx.1.1 i).2; nlinarith
        _ = (F.card : ℝ) * (I.pMax : ℝ) := by simp
        _ ≤ 2 * (I.pMax : ℝ) := by
            have hF2 : (F.card : ℝ) ≤ 2 := by exact_mod_cast hx.fractional_card_le_two
            nlinarith
    linarith
  · obtain ⟨c, j, hc_dom, hj_mem, _, hrep_eq⟩ := exists_erase_of_not_isColorFeasible I hcf
    have hjS₀ : j ∈ S₀ := (Finset.mem_inter.mp hj_mem).1
    have htight_c := roundSet_tight_of_not_isColorFeasible I hx hcf hc_dom
    obtain ⟨a, b, hab, hFab, _, _, hxab⟩ := repair_frac_structure I hx htight_c
    change F = {a, b} at hFab
    rw [hrep_eq, I.totalProfit_erase hjS₀, Int.cast_sub, hobj_decomp, hFab, Finset.sum_pair hab]
    have hpa : (I.profit a : ℝ) ≤ (I.pMax : ℝ) := Int.cast_le.mpr (I.profit_le_pMax a)
    have hpb : (I.profit b : ℝ) ≤ (I.pMax : ℝ) := Int.cast_le.mpr (I.profit_le_pMax b)
    have hpj : (I.profit j : ℝ) ≤ (I.pMax : ℝ) := Int.cast_le.mpr (I.profit_le_pMax j)
    have hxa0 := (hx.1.1 a).1; have hxb0 := (hx.1.1 b).1
    nlinarith

/-- Theorem 3.1 ($1/3$-approximation relative to $z_{\mathrm{LP}}$): for any
optimal basic LP solution $x$, $p(\textsc{LP-Round}(x)) \ge \frac{1}{3} z_{\mathrm{LP}}$. -/
theorem lpRound_profit_ge_third_lpObj {x : Fin n → ℝ}
    (hopt : I.IsOptimalLPSolution x) (hbasic : I.IsBasicLPFeasible x) :
    (1 / 3 : ℝ) * I.lpObj x ≤ (I.totalProfit (I.lpRound x) : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0; have hempty : I.lpRoundRep x = ∅ := Finset.eq_empty_of_isEmpty _
    simp [lpObj_def, I.lpRound_eq_lpRoundRep_of_zero rfl, hempty]
  · have : NeZero n := ⟨hn0⟩
    by_cases hp : 0 < I.pMax
    · have h1 := le_trans (lpRoundRep_profit_ge_lpObj_sub_two_pMax I hp hbasic)
        (Int.cast_le.mpr (I.lpRound_profit_ge_lpRoundRep x))
      have h2 : (I.pMax : ℝ) ≤ (I.totalProfit (I.lpRound x) : ℝ) :=
        Int.cast_le.mpr (I.pMax_le_lpRound_profit x)
      linarith
    · push Not at hp
      have hobj_nonpos : I.lpObj x ≤ 0 := by
        rw [lpObj_def]
        refine Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg ?_ (hbasic.1.1 i).1
        exact le_trans (Int.cast_le.mpr (I.profit_le_pMax i)) (Int.cast_nonpos.mpr hp)
      have hobj_zero : I.lpObj x = 0 :=
        le_antisymm hobj_nonpos (by simpa [lpObj_def] using hopt.2 0 I.zero_isLPFeasible)
      have hS₀_zero : ∀ i ∈ Finset.univ.filter fun i : Fin n ↦ x i = 1, I.profit i = 0 := by
        intro i hi
        have hterm := (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦
          mul_nonpos_of_nonpos_of_nonneg
            (le_trans (Int.cast_le.mpr (I.profit_le_pMax j)) (Int.cast_nonpos.mpr hp))
            (hbasic.1.1 j).1).mp (by rw [← lpObj_def]; exact hobj_zero) i (Finset.mem_univ i)
        rw [(Finset.mem_filter.mp hi).2, mul_one, Int.cast_eq_zero] at hterm; exact hterm
      have hrep_zero : I.totalProfit (I.lpRoundRep x) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ hS₀_zero i (lpRoundRep_subset I x hi)
      have hge : (0 : ℝ) ≤ (I.totalProfit (I.lpRound x) : ℝ) := by
        have h := I.lpRound_profit_ge_lpRoundRep x; rw [hrep_zero] at h; exact_mod_cast h
      linarith

/-- Theorem 3.1 ($1/3$-approximation relative to $\mathrm{OPT}$): for any
optimal basic LP solution $x$, $p(\textsc{LP-Round}(x)) \ge \frac{1}{3} \mathrm{OPT}$. -/
theorem lpRound_profit_ge_third_opt {x : Fin n → ℝ}
    (hopt : I.IsOptimalLPSolution x) (hbasic : I.IsBasicLPFeasible x) :
    (1 / 3 : ℝ) * (I.opt : ℝ) ≤ (I.totalProfit (I.lpRound x) : ℝ) := by
  have hopt_le : (I.opt : ℝ) ≤ I.lpObj x := by
    rw [hopt.lpObj_eq_lpRelaxationOpt]; exact I.opt_le_lpRelaxationOpt
  have hthird := I.lpRound_profit_ge_third_lpObj hopt hbasic; linarith

/-- Post-LP elementary operation count of Algorithm 3.1: scanning the $n$ items to find $r$ and
$S_0$, tallying color counts over $S_0$, scanning $S_0$ to find and remove a minimum-profit
dominant-color item when $S_0$ is color-infeasible, and evaluating $p(S_{\mathrm{rep}})$ against
$p_r$. -/
@[expose] noncomputable def lpRoundPostOps (x : Fin n → ℝ) : ℕ := by
  classical
  let S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = 1
  exact 2 * n + S₀.card + (if I.IsColorFeasible S₀ then 0 else S₀.card + 1) +
    ((I.lpRoundRep x).card + 1)

theorem lpRoundPostOps_def (x : Fin n → ℝ) :
    I.lpRoundPostOps x = by
      classical
      let S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = 1
      exact 2 * n + S₀.card + (if I.IsColorFeasible S₀ then 0 else S₀.card + 1) +
        ((I.lpRoundRep x).card + 1) := rfl

/-- Theorem 3.1 ($O(n)$ post-LP complexity): the post-LP rounding and repair steps execute at most
$5n + 4$ elementary operations. -/
theorem lpRound_postOps_le (x : Fin n → ℝ) : I.lpRoundPostOps x ≤ 5 * n + 4 := by
  classical
  dsimp [lpRoundPostOps]
  set S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = 1
  have hS₀_le : S₀.card ≤ n := by simpa using Finset.card_le_univ S₀
  have hrep_le : (I.lpRoundRep x).card ≤ n :=
    le_trans (Finset.card_le_card (lpRoundRep_subset I x)) hS₀_le
  split_ifs <;> omega

/-- Theorem 3.1 ($O(n)$ post-LP complexity): the post-LP rounding and repair operation count is
`Cslib.CostIsBigO` in $n$ along `Filter.atTop`. -/
theorem lpRoundPostOps_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
      (fun inp : LPRoundInput ↦ inp.n)
      (fun inp ↦ inp.inst.lpRoundPostOps inp.x) :=
  Cslib.CostIsBigO.of_le_add_mul 4 5 fun inp ↦
    (inp.inst.lpRound_postOps_le inp.x).trans_eq (Nat.add_comm _ _)

/-! ### Lower and Upper Bounds on $\mathrm{OPT}$ -/

/-- Lower bound $\mathrm{LB} = p(\hat{S})$ returned by $\textsc{LP-Round}$ on an optimal basic
solution to $\mathrm{LP_{Col}}$. -/
@[expose] noncomputable def lpLowerBound : ℤ :=
  I.totalProfit (I.lpRound (Classical.choose I.exists_optimal_basic_lp))

theorem lpLowerBound_def :
    I.lpLowerBound =
      I.totalProfit (I.lpRound (Classical.choose I.exists_optimal_basic_lp)) := rfl

/-- Upper bound $\mathrm{UB} = 3 \cdot \mathrm{LB}$. -/
@[expose] noncomputable def lpUpperBound : ℤ := 3 * I.lpLowerBound

theorem lpUpperBound_eq : I.lpUpperBound = 3 * I.lpLowerBound := by
  unfold lpUpperBound; rfl

/-- First inequality of: $p_{\max} \le \mathrm{LB}$. -/
theorem pMax_le_lpLowerBound [NeZero n] : I.pMax ≤ I.lpLowerBound := I.pMax_le_lpRound_profit _

/-- Second inequality of: $\mathrm{LB} \le \mathrm{OPT}$. -/
theorem lpLowerBound_le_opt (hw : ∀ i : Fin n, I.weight i ≤ I.capacity) :
    I.lpLowerBound ≤ I.opt :=
  I.totalProfit_le_opt
    (I.lpRound_isFeasible hw (Classical.choose_spec I.exists_optimal_basic_lp).2)

/-- Third inequality of: $\mathrm{OPT} \le \mathrm{UB}$. -/
theorem opt_le_lpUpperBound : I.opt ≤ I.lpUpperBound := by
  have hspec := Classical.choose_spec I.exists_optimal_basic_lp
  have hthird := I.lpRound_profit_ge_third_opt hspec.1 hspec.2
  have hreal : (I.opt : ℝ) ≤ (I.lpUpperBound : ℝ) := by
    rw [lpUpperBound_eq, Int.cast_mul, Int.cast_ofNat]
    change (I.opt : ℝ) ≤
      3 * (I.totalProfit (I.lpRound (Classical.choose I.exists_optimal_basic_lp)) : ℝ)
    linarith
  exact Int.cast_le.mp hreal

/-! ### Corollary 3.2: Tightness of the $1/3$ Worst-Case Performance Ratio -/

/-- The 4-item, 2-color tightness family of Corollary 3.2 for integer
$\ell \ge 2$: $b = 3\ell$, $w = (1, \ell, \ell - 1, 2\ell)$, $p = (\ell, \ell, \ell - 1, \ell)$,
and $\kappa = (0, 0, 0, 1)$. -/
@[expose] def tightnessInstance (ℓ : ℕ) (hℓ : 2 ≤ ℓ) : ColoredKnapsack 4 2 where
  capacity := 3 * (ℓ : ℤ)
  weight := ![1, (ℓ : ℤ), (ℓ : ℤ) - 1, 2 * (ℓ : ℤ)]
  profit := ![(ℓ : ℤ), (ℓ : ℤ), (ℓ : ℤ) - 1, (ℓ : ℤ)]
  color := ![0, 0, 0, 1]
  capacity_pos := by omega
  weight_pos := by intro i; fin_cases i <;> simp <;> omega

lemma tightnessInstance_weight_le_capacity (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (i : Fin 4) :
    (tightnessInstance ℓ hℓ).weight i ≤ (tightnessInstance ℓ hℓ).capacity := by
  fin_cases i <;> simp [tightnessInstance] <;> omega

/-- Optimal basic LP solution $x^\ast = (1, t, 0, t)$ with $t = 1 - \frac{1}{3\ell}$ for
`tightnessInstance ℓ hℓ`. -/
@[expose] noncomputable def tightnessLPStar (ℓ : ℕ) : Fin 4 → ℝ :=
  ![1, 1 - 1 / (3 * (ℓ : ℝ)), 0, 1 - 1 / (3 * (ℓ : ℝ))]

private lemma tightnessInstance_lpWeight (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (y : Fin 4 → ℝ) :
    (tightnessInstance ℓ hℓ).lpWeight y =
      y 0 + (ℓ : ℝ) * y 1 + ((ℓ : ℝ) - 1) * y 2 + 2 * (ℓ : ℝ) * y 3 := by
  simp [lpWeight_def, Fin.sum_univ_four, tightnessInstance]

private lemma tightnessInstance_lpObj (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (y : Fin 4 → ℝ) :
    (tightnessInstance ℓ hℓ).lpObj y =
      (ℓ : ℝ) * y 0 + (ℓ : ℝ) * y 1 + ((ℓ : ℝ) - 1) * y 2 + (ℓ : ℝ) * y 3 := by
  simp [lpObj_def, Fin.sum_univ_four, tightnessInstance]

private lemma tightnessInstance_lpColorSlack_zero (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (y : Fin 4 → ℝ) :
    (tightnessInstance ℓ hℓ).lpColorSlack y 0 = y 0 + y 1 + y 2 - y 3 := by
  rw [lpColorSlack_eq_sum_ite, Fin.sum_univ_four]; simp [tightnessInstance]; ring

private lemma tightness_param_mul (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    3 * (ℓ : ℝ) * (1 - 1 / (3 * (ℓ : ℝ))) = 3 * (ℓ : ℝ) - 1 := by
  have hl2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hl : (ℓ : ℝ) ≠ 0 := by linarith
  field_simp

private lemma tightnessInstance_bounds (ℓ : ℕ) (hℓ : 2 ≤ ℓ) {y : Fin 4 → ℝ}
    (hy : (tightnessInstance ℓ hℓ).IsLPFeasible y) :
    (tightnessInstance ℓ hℓ).lpObj y =
        (tightnessInstance ℓ hℓ).lpWeight y + ((ℓ : ℝ) - 1) * y 0 - (ℓ : ℝ) * y 3 ∧
      (tightnessInstance ℓ hℓ).lpObj y =
        (ℓ : ℝ) * (tightnessInstance ℓ hℓ).lpColorSlack y 0 - y 2 + 2 * (ℓ : ℝ) * y 3 ∧
      (tightnessInstance ℓ hℓ).lpObj y ≤ 4 * (ℓ : ℝ) - 1 - (ℓ : ℝ) * y 3 ∧
      (tightnessInstance ℓ hℓ).lpObj y ≤ (ℓ : ℝ) + 2 * (ℓ : ℝ) * y 3 := by
  have hl2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have h1 : (tightnessInstance ℓ hℓ).lpObj y =
      (tightnessInstance ℓ hℓ).lpWeight y + ((ℓ : ℝ) - 1) * y 0 - (ℓ : ℝ) * y 3 := by
    rw [tightnessInstance_lpObj, tightnessInstance_lpWeight]; ring
  have h2 : (tightnessInstance ℓ hℓ).lpObj y =
      (ℓ : ℝ) * (tightnessInstance ℓ hℓ).lpColorSlack y 0 - y 2 + 2 * (ℓ : ℝ) * y 3 := by
    rw [tightnessInstance_lpObj, tightnessInstance_lpColorSlack_zero]; ring
  have hw : (tightnessInstance ℓ hℓ).lpWeight y ≤ 3 * (ℓ : ℝ) := by
    simpa [tightnessInstance] using hy.2.1
  have hc := hy.2.2 0; have hy0 := (hy.1 0).2; have hy2 := (hy.1 2).1
  exact ⟨h1, h2, by nlinarith, by nlinarith⟩

/-- `tightnessLPStar ℓ` is an optimal and basic feasible solution to $\mathrm{LP_{Col}}$ on
`tightnessInstance ℓ hℓ`. -/
theorem tightnessLPStar_isOptimal_basic (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    (tightnessInstance ℓ hℓ).IsOptimalLPSolution (tightnessLPStar ℓ) ∧
      (tightnessInstance ℓ hℓ).IsBasicLPFeasible (tightnessLPStar ℓ) := by
  set t : ℝ := 1 - 1 / (3 * (ℓ : ℝ))
  have hl2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have ht : 3 * (ℓ : ℝ) * t = 3 * (ℓ : ℝ) - 1 := tightness_param_mul ℓ hℓ
  have ht_pos : 0 < t := by nlinarith
  have ht_lt : t < 1 := by nlinarith
  have hx0 : tightnessLPStar ℓ 0 = 1 := rfl; have hx1 : tightnessLPStar ℓ 1 = t := rfl
  have hx2 : tightnessLPStar ℓ 2 = 0 := rfl; have hx3 : tightnessLPStar ℓ 3 = t := rfl
  have hw_eq : (tightnessInstance ℓ hℓ).lpWeight (tightnessLPStar ℓ) = 3 * (ℓ : ℝ) := by
    rw [tightnessInstance_lpWeight, hx0, hx1, hx2, hx3]; linarith
  have hc0_eq : (tightnessInstance ℓ hℓ).lpColorSlack (tightnessLPStar ℓ) 0 = 1 := by
    rw [tightnessInstance_lpColorSlack_zero, hx0, hx1, hx2, hx3]; ring
  have hc1_eq : (tightnessInstance ℓ hℓ).lpColorSlack (tightnessLPStar ℓ) 1 = -1 := by
    rw [lpColorSlack_eq_sum_ite, Fin.sum_univ_four, hx0, hx1, hx2, hx3]
    simp [tightnessInstance]
  have hobj_x : (tightnessInstance ℓ hℓ).lpObj (tightnessLPStar ℓ) = 3 * (ℓ : ℝ) - 2 / 3 := by
    rw [tightnessInstance_lpObj, hx0, hx1, hx2, hx3]; linarith
  have hfeas : (tightnessInstance ℓ hℓ).IsLPFeasible (tightnessLPStar ℓ) := by
    refine ⟨fun i ↦ ?_, by rw [hw_eq]; simp [tightnessInstance], fun c ↦ ?_⟩
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hx0, hx1, hx2, hx3] <;>
        constructor <;> linarith
    · fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, hc0_eq, hc1_eq] <;> norm_num
  have hopt : (tightnessInstance ℓ hℓ).IsOptimalLPSolution (tightnessLPStar ℓ) := by
    refine ⟨hfeas, fun y hy ↦ ?_⟩
    obtain ⟨_, _, hcap, hcol⟩ := tightnessInstance_bounds ℓ hℓ hy
    rw [hobj_x]; by_cases hy3 : y 3 ≤ t <;> [nlinarith; (push Not at hy3; nlinarith)]
  have hbasic : (tightnessInstance ℓ hℓ).IsBasicLPFeasible (tightnessLPStar ℓ) := by
    refine ⟨hfeas, ?_⟩
    let S := Submodule.span ℝ ((tightnessInstance ℓ hℓ).activeNormalSet (tightnessLPStar ℓ))
    let v0 : Fin 4 → ℝ := Pi.single 0 1; let v2 : Fin 4 → ℝ := Pi.single 2 1
    let vcap : Fin 4 → ℝ := fun i ↦ ((tightnessInstance ℓ hℓ).weight i : ℝ)
    let vcol : Fin 4 → ℝ := fun i ↦ if (tightnessInstance ℓ hℓ).color i = 0 then (1 : ℝ) else -1
    have hv0 : v0 ∈ S := Submodule.subset_span (Or.inl ⟨0, Or.inr rfl, rfl⟩)
    have hv2 : v2 ∈ S := Submodule.subset_span (Or.inl ⟨2, Or.inl rfl, rfl⟩)
    have hvcap : vcap ∈ S :=
      Submodule.subset_span (Or.inr (Or.inl ⟨by simpa [tightnessInstance] using hw_eq, rfl⟩))
    have hvcol : vcol ∈ S := Submodule.subset_span (Or.inr (Or.inr ⟨0, hc0_eq, rfl⟩))
    let w1 : Fin 4 → ℝ := vcap - v0 - ((ℓ : ℝ) - 1) • v2
    let w2 : Fin 4 → ℝ := vcol - v0 - v2
    have hw1 : w1 ∈ S :=
      Submodule.sub_mem S (Submodule.sub_mem S hvcap hv0) (Submodule.smul_mem S _ hv2)
    have hw2 : w2 ∈ S := Submodule.sub_mem S (Submodule.sub_mem S hvcol hv0) hv2
    have he1 : Pi.single (1 : Fin 4) (1 : ℝ) =
        (1 / (3 * (ℓ : ℝ))) • w1 + ((2 * (ℓ : ℝ)) / (3 * (ℓ : ℝ))) • w2 := by
      ext i; fin_cases i <;> simp [w1, w2, v0, v2, vcap, vcol, tightnessInstance] <;>
        field_simp <;> norm_num
    have he3 : Pi.single (3 : Fin 4) (1 : ℝ) =
        (1 / (3 * (ℓ : ℝ))) • w1 - ((ℓ : ℝ) / (3 * (ℓ : ℝ))) • w2 := by
      ext i; fin_cases i <;> simp [w1, w2, v0, v2, vcap, vcol, tightnessInstance] <;>
        field_simp <;> norm_num
    have hv1 : Pi.single (1 : Fin 4) (1 : ℝ) ∈ S := by
      rw [he1]; exact Submodule.add_mem S (Submodule.smul_mem S _ hw1) (Submodule.smul_mem S _ hw2)
    have hv3 : Pi.single (3 : Fin 4) (1 : ℝ) ∈ S := by
      rw [he3]; exact Submodule.sub_mem S (Submodule.smul_mem S _ hw1) (Submodule.smul_mem S _ hw2)
    rw [eq_top_iff]; intro u _
    rw [show u = ∑ i : Fin 4, u i • Pi.single i (1 : ℝ) by ext j; simp [Pi.single_apply]]
    refine Submodule.sum_mem S fun i _ ↦ Submodule.smul_mem S _ ?_
    fin_cases i <;> assumption
  exact ⟨hopt, hbasic⟩

private lemma tightnessLPStar_unique_optimal (ℓ : ℕ) (hℓ : 2 ≤ ℓ) {y : Fin 4 → ℝ}
    (hy : (tightnessInstance ℓ hℓ).IsOptimalLPSolution y) :
    y = tightnessLPStar ℓ := by
  set t : ℝ := 1 - 1 / (3 * (ℓ : ℝ))
  have hl2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hl_ne : (ℓ : ℝ) ≠ 0 := by linarith
  have ht : 3 * (ℓ : ℝ) * t = 3 * (ℓ : ℝ) - 1 := tightness_param_mul ℓ hℓ
  have hobj_eq : (tightnessInstance ℓ hℓ).lpObj y = 3 * (ℓ : ℝ) - 2 / 3 := by
    have hopt_x := (tightnessLPStar_isOptimal_basic ℓ hℓ).1
    rw [hy.lpObj_eq_lpRelaxationOpt, ← hopt_x.lpObj_eq_lpRelaxationOpt, tightnessInstance_lpObj]
    have hx0 : tightnessLPStar ℓ 0 = 1 := rfl; have hx1 : tightnessLPStar ℓ 1 = t := rfl
    have hx2 : tightnessLPStar ℓ 2 = 0 := rfl; have hx3 : tightnessLPStar ℓ 3 = t := rfl
    rw [hx0, hx1, hx2, hx3]; linarith
  obtain ⟨hcap_id, hcol_id, _, _⟩ := tightnessInstance_bounds ℓ hℓ hy.1
  have hw : (tightnessInstance ℓ hℓ).lpWeight y ≤ 3 * (ℓ : ℝ) := by
    simpa [tightnessInstance] using hy.1.2.1
  have hc := hy.1.2.2 0; have hy0 := (hy.1.1 0).2; have hy2 := (hy.1.1 2).1
  have hy3_eq : y 3 = t := mul_left_cancel₀ hl_ne (by nlinarith)
  have hy0_eq : y 0 = 1 := mul_left_cancel₀ (by linarith : (ℓ : ℝ) - 1 ≠ 0) (by nlinarith)
  have hy2_eq : y 2 = 0 := by nlinarith
  have hcol_eq : (tightnessInstance ℓ hℓ).lpColorSlack y 0 = 1 :=
    mul_left_cancel₀ hl_ne (by nlinarith)
  rw [tightnessInstance_lpColorSlack_zero] at hcol_eq
  have hy1_eq : y 1 = t := by linarith
  dsimp [t] at hy1_eq hy3_eq
  ext i; fin_cases i <;> simp [tightnessLPStar, hy0_eq, hy1_eq, hy2_eq, hy3_eq]

/-- On `tightnessInstance ℓ hℓ`, $\textsc{LP-Round}(x^\ast)$ returns a solution of profit $\ell$. -/
theorem tightness_lpRound_profit (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    (tightnessInstance ℓ hℓ).totalProfit
      ((tightnessInstance ℓ hℓ).lpRound (tightnessLPStar ℓ)) = (ℓ : ℤ) := by
  have hS₀ : (Finset.univ.filter fun i : Fin 4 ↦ tightnessLPStar ℓ i = 1) = {0} := by
    ext i; fin_cases i <;> simp [tightnessLPStar] <;> omega
  have hcf : (tightnessInstance ℓ hℓ).IsColorFeasible
      (Finset.univ.filter fun i : Fin 4 ↦ tightnessLPStar ℓ i = 1) := by
    rw [hS₀, isColorFeasible_iff, two_mul_maxColorCount_le_iff]; intro c
    have hle := (tightnessInstance ℓ hℓ).colorCount_le_card ({0} : Finset (Fin 4)) c
    simp at hle ⊢; omega
  have hrep : (tightnessInstance ℓ hℓ).lpRoundRep (tightnessLPStar ℓ) = {0} := by
    rw [lpRoundRep_eq_of_isColorFeasible _ hcf, hS₀]
  have hpMax : (tightnessInstance ℓ hℓ).pMax = (ℓ : ℤ) := by
    apply le_antisymm
    · apply Finset.sup'_le; intro i _; fin_cases i <;> simp [tightnessInstance]
    · exact (tightnessInstance ℓ hℓ).profit_le_pMax 0
  rcases (tightnessInstance ℓ hℓ).lpRound_eq_lpRoundRep_or_singleton (tightnessLPStar ℓ) with
    h1' | ⟨r, h2⟩
  · rw [h1', hrep, totalProfit_singleton]; rfl
  · have hge1 := (tightnessInstance ℓ hℓ).pMax_le_lpRound_profit (tightnessLPStar ℓ)
    have hle1 : (tightnessInstance ℓ hℓ).totalProfit
        ((tightnessInstance ℓ hℓ).lpRound (tightnessLPStar ℓ)) ≤
        (tightnessInstance ℓ hℓ).pMax := by
      rw [h2, totalProfit_singleton]; exact (tightnessInstance ℓ hℓ).profit_le_pMax r
    omega

/-- On `tightnessInstance ℓ hℓ`, the optimal solution $\{0, 2, 3\}$ achieves
$\mathrm{OPT} = 3\ell - 1$. -/
theorem tightness_opt_eq (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    (tightnessInstance ℓ hℓ).opt = 3 * (ℓ : ℤ) - 1 := by
  apply le_antisymm
  · obtain ⟨S, hS_feas, hS_opt⟩ := (tightnessInstance ℓ hℓ).exists_isOptimal
    rw [← hS_opt]; have hw_bound := hS_feas.1; have hcol_bound := hS_feas.2
    rw [isColorFeasible_iff, two_mul_maxColorCount_le_iff] at hcol_bound
    have hcol0 := hcol_bound 0
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      · have hS : S = (if (0 : Fin 4) ∈ S then {0} else ∅) ∪ (if (1 : Fin 4) ∈ S then {1} else ∅) ∪
            (if (2 : Fin 4) ∈ S then {2} else ∅) ∪ (if (3 : Fin 4) ∈ S then {3} else ∅) := by
          ext i; fin_cases i <;> simp_all
        simp only [h0, h1, h2, h3, ↓reduceIte, Finset.union_empty, Finset.empty_union,
          Finset.singleton_union] at hS
        rw [hS] at hw_bound hcol0 ⊢
        simp [colorCount_eq_card_filter, totalWeight_def, totalProfit_def, tightnessInstance]
          at hw_bound hcol0 ⊢; omega
  · have hfeas : (tightnessInstance ℓ hℓ).IsFeasible {0, 2, 3} := by
      refine ⟨by simp [totalWeight_def, tightnessInstance]; omega, ?_⟩
      have hc0 : ({0, 2, 3} : Finset (Fin 4)).filter
          (fun i ↦ (![0, 0, 0, 1] : Fin 4 → Fin 2) i = 0) = {0, 2} := by decide
      have hc1 : ({0, 2, 3} : Finset (Fin 4)).filter
          (fun i ↦ (![0, 0, 0, 1] : Fin 4 → Fin 2) i = 1) = {3} := by decide
      rw [isColorFeasible_iff, two_mul_maxColorCount_le_iff]; intro c
      fin_cases c <;> simp [colorCount_eq_card_filter, tightnessInstance, hc0, hc1]
    calc 3 * (ℓ : ℤ) - 1 = (tightnessInstance ℓ hℓ).totalProfit {0, 2, 3} := by
          simp [totalProfit_def, tightnessInstance]; ring
      _ ≤ (tightnessInstance ℓ hℓ).opt := (tightnessInstance ℓ hℓ).totalProfit_le_opt hfeas

/-- Asymptotic tightness limit $\lim_{\ell \to \infty} \frac{\ell}{3\ell - 1} = \frac{1}{3}$
of Corollary 3.2. -/
theorem tightness_ratio_tendsto :
    Filter.Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) / (3 * (ℓ : ℝ) - 1)) Filter.atTop (nhds (1 / 3)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (9 * ε) + 1)
  refine ⟨max N 1, fun ℓ hℓ ↦ ?_⟩
  have hℓ1r : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast le_trans (le_max_right N 1) hℓ
  have hℓNr : (N : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hℓ
  have hdiff : (ℓ : ℝ) / (3 * (ℓ : ℝ) - 1) - 1 / 3 = 1 / (3 * (3 * (ℓ : ℝ) - 1)) := by
    rw [div_sub_div _ _ (by linarith) (by norm_num : (3 : ℝ) ≠ 0)]; ring
  rw [Real.dist_eq, hdiff, abs_of_pos (div_pos zero_lt_one (by linarith)),
    div_lt_iff₀ (by linarith)]
  have h1 : 1 < ((ℓ : ℝ) - 1) * (9 * ε) := (div_lt_iff₀ (by positivity)).mp (by linarith)
  nlinarith

/-- Absolute worst-case performance ratio $R_{\mathcal{A}} = \inf_{I} \{ \mathcal{A}(I) /
\mathrm{OPT}(I) \}$ over all $\mathrm{ColKP}$ instances $I$ with
$w_i \le b$ and $\mathrm{OPT}(I) > 0$. -/
@[expose] noncomputable def worstCasePerformanceRatio
    (alg : ∀ {n m : ℕ}, ColoredKnapsack n m → Finset (Fin n)) : ℝ :=
  sInf {r : ℝ | ∃ (n m : ℕ) (I : ColoredKnapsack n m),
    (∀ i : Fin n, I.weight i ≤ I.capacity) ∧ 0 < I.opt ∧
    r = (I.totalProfit (alg I) : ℝ) / (I.opt : ℝ)}

theorem worstCasePerformanceRatio_def
    (alg : ∀ {n m : ℕ}, ColoredKnapsack n m → Finset (Fin n)) :
    worstCasePerformanceRatio alg =
      sInf {r : ℝ | ∃ (n m : ℕ) (I : ColoredKnapsack n m),
        (∀ i : Fin n, I.weight i ≤ I.capacity) ∧ 0 < I.opt ∧
        r = (I.totalProfit (alg I) : ℝ) / (I.opt : ℝ)} := rfl

/-- The $\textsc{LP-Round}$ algorithm instantiated with an optimal basic solution to
$\mathrm{LP_{Col}}$. -/
@[expose] noncomputable def lpRoundAlg {n m : ℕ} (I : ColoredKnapsack n m) : Finset (Fin n) :=
  I.lpRound (Classical.choose I.exists_optimal_basic_lp)

theorem lpRoundAlg_def {n m : ℕ} (I : ColoredKnapsack n m) :
    lpRoundAlg I = I.lpRound (Classical.choose I.exists_optimal_basic_lp) := rfl

/-- Corollary 3.2: the absolute worst-case performance ratio of
$\textsc{LP-Round}$ is exactly $1/3$. -/
theorem lpRound_worstCasePerformanceRatio_eq_third :
    worstCasePerformanceRatio lpRoundAlg = 1 / 3 := by
  let S_ratios : Set ℝ := {r : ℝ | ∃ (n m : ℕ) (I : ColoredKnapsack n m),
    (∀ i : Fin n, I.weight i ≤ I.capacity) ∧ 0 < I.opt ∧
    r = (I.totalProfit (lpRoundAlg I) : ℝ) / (I.opt : ℝ)}
  have hmem_seq : ∀ ℓ : ℕ, 2 ≤ ℓ → (ℓ : ℝ) / (3 * (ℓ : ℝ) - 1) ∈ S_ratios := by
    intro ℓ hℓ
    refine ⟨4, 2, tightnessInstance ℓ hℓ, tightnessInstance_weight_le_capacity ℓ hℓ,
      by rw [tightness_opt_eq ℓ hℓ]; omega, ?_⟩
    have hspec := Classical.choose_spec (tightnessInstance ℓ hℓ).exists_optimal_basic_lp
    have huniq := tightnessLPStar_unique_optimal ℓ hℓ hspec.1
    have hprof := tightness_lpRound_profit ℓ hℓ; have hopt := tightness_opt_eq ℓ hℓ
    simp only [lpRoundAlg, huniq, hprof, hopt, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_one]
  have hS_ne : S_ratios.Nonempty := ⟨_, hmem_seq 2 (le_rfl)⟩
  have hS_lb : ∀ r ∈ S_ratios, (1 / 3 : ℝ) ≤ r := by
    rintro r ⟨n, m, I, _, hopt_pos, rfl⟩
    have hspec := Classical.choose_spec I.exists_optimal_basic_lp
    rw [le_div_iff₀ (Int.cast_pos.mpr hopt_pos)]
    simpa [lpRoundAlg] using I.lpRound_profit_ge_third_opt hspec.1 hspec.2
  apply le_antisymm
  · exact ge_of_tendsto tightness_ratio_tendsto
      (Filter.eventually_atTop.mpr ⟨2, fun ℓ hℓ ↦ csInf_le ⟨1 / 3, hS_lb⟩ (hmem_seq ℓ hℓ)⟩)
  · exact le_csInf hS_ne hS_lb

/-! ### Running Example LP Trace (`manuscript.tex`, lines 633–641) -/

/-- Optimal basic LP solution $x^\ast = (0, 1, 1, \frac{2}{3}, \frac{1}{3})$ for the 5-item,
2-color running example. -/
@[expose] noncomputable def runningExampleLPStar : Fin 5 → ℝ := ![0, 1, 1, 2 / 3, 1 / 3]

private lemma runningExample_capacity : runningExample.capacity = 9 := by decide
private lemma runningExample_weight (i : Fin 5) :
    runningExample.weight i = ![3, 1, 5, 1, 7] i := by fin_cases i <;> decide
private lemma runningExample_profit (i : Fin 5) :
    runningExample.profit i = ![4, 4, 11, 1, 12] i := by fin_cases i <;> decide
private lemma runningExample_color (i : Fin 5) :
    runningExample.color i = ![0, 0, 0, 1, 1] i := by fin_cases i <;> decide

private lemma runningExample_lpWeight (y : Fin 5 → ℝ) :
    runningExample.lpWeight y = 3 * y 0 + y 1 + 5 * y 2 + y 3 + 7 * y 4 := by
  simp [lpWeight_def, Fin.sum_univ_five, runningExample_weight]

private lemma runningExample_lpObj (y : Fin 5 → ℝ) :
    runningExample.lpObj y = 4 * y 0 + 4 * y 1 + 11 * y 2 + y 3 + 12 * y 4 := by
  simp [lpObj_def, Fin.sum_univ_five, runningExample_profit]

private lemma runningExample_lpColorSlack_zero (y : Fin 5 → ℝ) :
    runningExample.lpColorSlack y 0 = y 0 + y 1 + y 2 - y 3 - y 4 := by
  rw [lpColorSlack_eq_sum_ite, Fin.sum_univ_five]; simp [runningExample_color]; ring

private lemma runningExample_lpColorSlack_one (y : Fin 5 → ℝ) :
    runningExample.lpColorSlack y 1 = y 3 + y 4 - y 0 - y 1 - y 2 := by
  rw [lpColorSlack_eq_sum_ite, Fin.sum_univ_five]; simp [runningExample_color]; ring

/-- `runningExampleLPStar` is an optimal and basic feasible solution to $\mathrm{LP_{Col}}$ on
`runningExample`. -/
theorem runningExampleLPStar_isOptimal_basic :
    runningExample.IsOptimalLPSolution runningExampleLPStar ∧
      runningExample.IsBasicLPFeasible runningExampleLPStar := by
  have hfeas : runningExample.IsLPFeasible runningExampleLPStar := by
    refine ⟨fun i ↦ ?_, ?_, fun c ↦ ?_⟩
    · fin_cases i <;> simp [runningExampleLPStar] <;> norm_num
    · rw [runningExample_lpWeight, runningExample_capacity]; simp [runningExampleLPStar]; norm_num
    · fin_cases c
      · change runningExample.lpColorSlack runningExampleLPStar 0 ≤ 1
        rw [runningExample_lpColorSlack_zero]; simp [runningExampleLPStar]; norm_num
      · change runningExample.lpColorSlack runningExampleLPStar 1 ≤ 1
        rw [runningExample_lpColorSlack_one]; simp [runningExampleLPStar]; norm_num
  have hopt : runningExample.IsOptimalLPSolution runningExampleLPStar := by
    refine ⟨hfeas, fun y hy ↦ ?_⟩
    rw [runningExample_lpObj, runningExample_lpObj]
    have hw_y := hy.2.1; rw [runningExample_lpWeight, runningExample_capacity] at hw_y
    have hc0_y := hy.2.2 0; rw [runningExample_lpColorSlack_zero] at hc0_y
    have hy0 := (hy.1 0).1; have hy1 := (hy.1 1).2; have hy2 := (hy.1 2).2
    simp only [runningExampleLPStar, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at *
    norm_num at *; linarith
  have hbasic : runningExample.IsBasicLPFeasible runningExampleLPStar := by
    refine ⟨hfeas, ?_⟩
    let S := Submodule.span ℝ (runningExample.activeNormalSet runningExampleLPStar)
    let v0 : Fin 5 → ℝ := Pi.single 0 1; let v1 : Fin 5 → ℝ := Pi.single 1 1
    let v2 : Fin 5 → ℝ := Pi.single 2 1
    let vcap : Fin 5 → ℝ := fun i ↦ (runningExample.weight i : ℝ)
    let vcol : Fin 5 → ℝ := fun i ↦ if runningExample.color i = 0 then (1 : ℝ) else -1
    have hv0 : v0 ∈ S := Submodule.subset_span (Or.inl ⟨0, Or.inl rfl, rfl⟩)
    have hv1 : v1 ∈ S := Submodule.subset_span (Or.inl ⟨1, Or.inr rfl, rfl⟩)
    have hv2 : v2 ∈ S := Submodule.subset_span (Or.inl ⟨2, Or.inr rfl, rfl⟩)
    have hvcap : vcap ∈ S := by
      refine Submodule.subset_span (Or.inr (Or.inl ⟨?_, rfl⟩))
      rw [runningExample_lpWeight, runningExample_capacity]; simp [runningExampleLPStar]; norm_num
    have hvcol : vcol ∈ S := by
      refine Submodule.subset_span (Or.inr (Or.inr ⟨0, ?_, rfl⟩))
      rw [runningExample_lpColorSlack_zero]; simp [runningExampleLPStar]; norm_num
    let wcap : Fin 5 → ℝ := vcap - (3 : ℝ) • v0 - v1 - (5 : ℝ) • v2
    let wcol : Fin 5 → ℝ := vcol - v0 - v1 - v2
    have hwcap : wcap ∈ S := Submodule.sub_mem S (Submodule.sub_mem S
      (Submodule.sub_mem S hvcap (Submodule.smul_mem S _ hv0)) hv1) (Submodule.smul_mem S _ hv2)
    have hwcol : wcol ∈ S :=
      Submodule.sub_mem S (Submodule.sub_mem S (Submodule.sub_mem S hvcol hv0) hv1) hv2
    have he4 : Pi.single (4 : Fin 5) (1 : ℝ) = (1 / 6 : ℝ) • (wcap + wcol) := by
      ext i; fin_cases i <;>
        simp [wcap, wcol, v0, v1, v2, vcap, vcol, runningExample_weight, runningExample_color];
        norm_num
    have he3 : Pi.single (3 : Fin 5) (1 : ℝ) = -wcol - Pi.single (4 : Fin 5) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [wcol, v0, v1, v2, vcol, runningExample_color]
    have hv4 : Pi.single (4 : Fin 5) (1 : ℝ) ∈ S := by
      rw [he4]; exact Submodule.smul_mem S _ (Submodule.add_mem S hwcap hwcol)
    have hv3 : Pi.single (3 : Fin 5) (1 : ℝ) ∈ S := by
      rw [he3]; exact Submodule.sub_mem S (Submodule.neg_mem S hwcol) hv4
    rw [eq_top_iff]; intro u _
    rw [show u = ∑ i : Fin 5, u i • Pi.single i (1 : ℝ) by ext j; simp [Pi.single_apply]]
    refine Submodule.sum_mem S fun i _ ↦ Submodule.smul_mem S _ ?_
    fin_cases i <;> assumption
  exact ⟨hopt, hbasic⟩

/-- Running example LP trace (`manuscript.tex`, lines 633–641): $z_{\mathrm{LP}} = 59/3$,
rounding and repairing $\{1, 2\}$ yields $\{2\}$ of profit $11$, comparing with the best singleton
$\{4\}$ of profit $p_{\max} = 12$ returns $\{4\}$, and $\mathrm{LB} = 12$. -/
theorem runningExample_lpRound :
    runningExample.lpObj runningExampleLPStar = 59 / 3 ∧
      runningExample.lpRelaxationOpt = 59 / 3 ∧
      runningExample.lpRound runningExampleLPStar = {4} ∧
      runningExample.lpLowerBound = 12 := by
  have hobj : runningExample.lpObj runningExampleLPStar = 59 / 3 := by
    rw [runningExample_lpObj]; simp [runningExampleLPStar]; norm_num
  have hrel : runningExample.lpRelaxationOpt = 59 / 3 := by
    rw [← runningExampleLPStar_isOptimal_basic.1.lpObj_eq_lpRelaxationOpt, hobj]
  have hS₀ : (Finset.univ.filter fun i : Fin 5 ↦ runningExampleLPStar i = 1) = {1, 2} := by
    ext i; fin_cases i <;> simp [runningExampleLPStar]; norm_num
  have hncf : ¬ runningExample.IsColorFeasible
      (Finset.univ.filter fun i : Fin 5 ↦ runningExampleLPStar i = 1) := by rw [hS₀]; decide
  have hrep : runningExample.lpRoundRep runningExampleLPStar = {2} := by
    obtain ⟨c, j, hc_dom, hj_mem, hj_min, hrep_eq⟩ :=
      exists_erase_of_not_isColorFeasible runningExample hncf
    rw [hS₀] at hc_dom hj_mem hj_min hrep_eq
    have hc0 : c = 0 := by
      fin_cases c
      · rfl
      · rw [isDominantColor_iff] at hc_dom
        have h1 : runningExample.colorCount {1, 2} ((fun i : Fin 2 ↦ i) ⟨1, by decide⟩) = 0 := by
          decide
        have h2 : runningExample.maxColorCount {1, 2} = 2 := by decide
        rw [h1, h2] at hc_dom; exact absurd hc_dom (by decide)
    subst hc0
    have hj_eq : j = 1 := by
      have hle := hj_min 1 (by decide)
      fin_cases j
      · exact absurd hj_mem (by decide)
      · rfl
      · exfalso; rw [runningExample_profit, runningExample_profit] at hle; revert hle; decide
      · exact absurd hj_mem (by decide)
      · exact absurd hj_mem (by decide)
    subst hj_eq; rw [hrep_eq]; decide
  have hround : runningExample.lpRound runningExampleLPStar = {4} := by
    rcases runningExample.lpRound_eq_lpRoundRep_or_singleton runningExampleLPStar with h1 | ⟨r, h2⟩
    · exfalso
      have hp := runningExample.pMax_le_lpRound_profit runningExampleLPStar
      rw [h1, hrep] at hp
      have hp1 : runningExample.totalProfit {2} = 11 := by decide
      have hp2 : runningExample.pMax = 12 := by decide
      omega
    · have hp := runningExample.pMax_le_lpRound_profit runningExampleLPStar
      have hpmax : runningExample.pMax = 12 := by decide
      rw [h2, totalProfit_singleton, hpmax, runningExample_profit] at hp
      fin_cases r <;> simp at hp; exact h2
  have huniq : ∀ y : Fin 5 → ℝ, runningExample.IsOptimalLPSolution y →
      y = runningExampleLPStar := by
    intro y hy
    have hobj_y : runningExample.lpObj y = 59 / 3 := by rw [hy.lpObj_eq_lpRelaxationOpt, hrel]
    rw [runningExample_lpObj] at hobj_y
    have hw_y := hy.1.2.1; rw [runningExample_lpWeight, runningExample_capacity] at hw_y
    have hc0_y := hy.1.2.2 0; rw [runningExample_lpColorSlack_zero] at hc0_y
    have hy0 := (hy.1.1 0).1; have hy1 := (hy.1.1 1).2; have hy2 := (hy.1.1 2).2
    norm_num at hw_y
    have h0 : y 0 = 0 := by linarith
    have h1 : y 1 = 1 := by linarith
    have h2 : y 2 = 1 := by linarith
    have h3 : y 3 = 2 / 3 := by linarith
    have h4 : y 4 = 1 / 3 := by linarith
    ext i; fin_cases i <;> simp [runningExampleLPStar, h0, h1, h2, h3, h4]
  have hlb : runningExample.lpLowerBound = 12 := by
    have hspec := Classical.choose_spec runningExample.exists_optimal_basic_lp
    rw [lpLowerBound, huniq _ hspec.1, hround]; decide
  exact ⟨hobj, hrel, hround, hlb⟩

end ColoredKnapsack

end Papers.arxiv_2609_17713
