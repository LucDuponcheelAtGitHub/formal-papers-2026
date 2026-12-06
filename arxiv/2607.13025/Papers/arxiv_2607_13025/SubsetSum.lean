module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken-ichi Kawarabayashi, Hirotaka Yoneda,
   Masataka Yoneda, "The Balanced Four-Color Theorem", arXiv:2607.13025 (v1),
   https://arxiv.org/abs/2607.13025. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Set.Card

/-!
# Subset-Sum, Excess Parameter, and Bipartite Cut Lemmas for Balanced Colorings

This module formalizes the threshold and excess-parameter arithmetic, the real prefix-sum
subset-sum theorem, the algebraic component-penalty reductions, the logarithmic loop-bound
contraction inequality, and the total edge bound via bipartite cuts from Sections 4.1–4.3 of
Ken-ichi Kawarabayashi, Hirotaka Yoneda, and Masataka Yoneda,
*The Balanced Four-Color Theorem* (`arXiv:2607.13025v1`).

## Main declarations

* `Papers.arxiv_2607_13025.balancedThreshold`: the target color-class size threshold
  $\left\lceil \frac{n + \alpha + 2}{k - 2} \right\rceil$.
* `Papers.arxiv_2607_13025.excessDelta`: the excess parameter
  $\delta := |V_1| - \left(\frac{n + \alpha + 1}{k - 2} + 1\right)$.
* `Papers.arxiv_2607_13025.maxAlgLoops`: the outer-loop budget
  $k \cdot \lceil \log_{4/3}(n k) \rceil$.
* `Papers.arxiv_2607_13025.one_le_balancedThreshold` and
  `Papers.arxiv_2607_13025.two_le_of_balancedThreshold_lt`: threshold lower bounds ensuring
  $|V_1| \ge 2$ whenever $|V_1|$ exceeds `balancedThreshold`.
* `Papers.arxiv_2607_13025.inv_sub_two_le_excessDelta_of_balancedThreshold_lt`,
  `Papers.arxiv_2607_13025.inv_k_le_excessDelta_of_balancedThreshold_lt`, and
  `Papers.arxiv_2607_13025.excessDelta_lt_card`: lower and upper bounds
  $\frac{1}{k} \le \frac{1}{k - 2} \le \delta < n$ on the excess parameter.
* `Papers.arxiv_2607_13025.penalty_bound_le_neg_k_of_balancedThreshold_lt` and
  `Papers.arxiv_2607_13025.penalty_avg_eq_and_le`: the penalty upper bound $\le -k$ and
  the average penalty identity and inequality across the $k - 1$ color pairs.
* `Papers.arxiv_2607_13025.exists_finset_sum_mem_Icc_fin` and
  `Papers.arxiv_2607_13025.exists_finset_sum_mem_Icc`: the real subset-sum lemma finding
  a subset $S$ with $\frac{s - t}{2} \le \sum_{i \in S} d_i \le \frac{s + t}{2}$.
* `Papers.arxiv_2607_13025.lt_and_sub_le_of_sum_max_le`,
  `Papers.arxiv_2607_13025.exists_finset_sum_sub_mem_Icc_of_sum_max_le`, and
  `Papers.arxiv_2607_13025.exists_finset_sum_sub_mem_Icc_excessDelta`: the algebraic cores
  of the component difference bounds and Kempe-batch subset-sum selection.
* `Papers.arxiv_2607_13025.pow_three_fourths_mul_lt_inv_k`: the logarithmic contraction
  bound $(3/4)^{\lceil \log_{4/3}(n k) \rceil} \delta_0 < 1/k$.
* `Papers.arxiv_2607_13025.cutSubgraph`,
  `Papers.arxiv_2607_13025.cutSubgraph_le`,
  `Papers.arxiv_2607_13025.colorable_two_cutSubgraph`, and
  `Papers.arxiv_2607_13025.ncard_edgeSet_le_four_mul_card_add_two_mul`: the bipartite cut
  subgraph $G[S, V \setminus S]$ and the total edge bound $|E(G)| \le 4n + 2\alpha$.

## Source correspondence

* Section 4.1 (`\label{lem:bipartite-max-refine}`, line 251; `\label{lem:penalty1}`, line 309):
  `one_le_balancedThreshold`, `two_le_of_balancedThreshold_lt`,
  `penalty_bound_le_neg_k_of_balancedThreshold_lt`.
* Section 4.2 (`\label{sec:proof-2}`, lines 317–377; `\label{lem:penalty2}`,
  `\label{lem:max-cond}`, `\label{lem:subsetsum1}`, `\label{lem:subsetsum2}`,
  `\label{lem:subsetsum3}`): `balancedThreshold`, `excessDelta`,
  `inv_sub_two_le_excessDelta_of_balancedThreshold_lt`, `penalty_avg_eq_and_le`,
  `lt_and_sub_le_of_sum_max_le`, `exists_finset_sum_mem_Icc_fin`,
  `exists_finset_sum_mem_Icc`, `exists_finset_sum_sub_mem_Icc_of_sum_max_le`,
  `exists_finset_sum_sub_mem_Icc_excessDelta`.
* Section 4.3 (`\label{sec:proof-3}`, lines 398–422; `\label{lem:num-loops}`,
  `\label{lem:max-edges}`): `maxAlgLoops`, `inv_k_le_excessDelta_of_balancedThreshold_lt`,
  `excessDelta_lt_card`, `pow_three_fourths_mul_lt_inv_k`, `cutSubgraph`,
  `ncard_edgeSet_le_four_mul_card_add_two_mul`.
-/

public section

namespace Papers.arxiv_2607_13025

/-! ### Balanced threshold, excess parameter, and loop bound arithmetic -/

/-- The balanced color-class cardinality threshold
$\left\lceil \frac{n + \alpha + 2}{k - 2} \right\rceil$ for an $n$-vertex $k$-colored graph with
bipartite edge-density parameter $\alpha$. -/
noncomputable def balancedThreshold (n k : ℕ) (α : ℤ) : ℕ :=
  ⌈((n : ℝ) + (α : ℝ) + 2) / ((k : ℝ) - 2)⌉₊

/-- Definitional expansion of `balancedThreshold`. -/
theorem balancedThreshold_def (n k : ℕ) (α : ℤ) :
    balancedThreshold n k α = ⌈((n : ℝ) + (α : ℝ) + 2) / ((k : ℝ) - 2)⌉₊ := by
  unfold balancedThreshold
  rfl

/-- The excess parameter $\delta := |V_1| - \left(\frac{n + \alpha + 1}{k - 2} + 1\right)$
measuring how much a color class of size `v1Card` exceeds the balanced threshold. -/
noncomputable def excessDelta (n k : ℕ) (α : ℤ) (v1Card : ℕ) : ℝ :=
  (v1Card : ℝ) - (((n : ℝ) + (α : ℝ) + 1) / ((k : ℝ) - 2) + 1)

/-- Definitional expansion of `excessDelta`. -/
theorem excessDelta_def (n k : ℕ) (α : ℤ) (v1Card : ℕ) :
    excessDelta n k α v1Card = (v1Card : ℝ) - (((n : ℝ) + (α : ℝ) + 1) / ((k : ℝ) - 2) + 1) := by
  unfold excessDelta
  rfl

/-- The outer-loop iteration bound $k \cdot \lceil \log_{4/3}(n k) \rceil$ for the Kempe-chain
rebalancing algorithm. -/
noncomputable def maxAlgLoops (n k : ℕ) : ℕ :=
  k * ⌈Real.log ((n : ℝ) * (k : ℝ)) / Real.log (4 / 3)⌉₊

/-- Definitional expansion of `maxAlgLoops`. -/
theorem maxAlgLoops_def (n k : ℕ) :
    maxAlgLoops n k = k * ⌈Real.log ((n : ℝ) * (k : ℝ)) / Real.log (4 / 3)⌉₊ := by
  unfold maxAlgLoops
  rfl

/-- For $n \ge 3$, $k \ge 3$, and $\alpha \ge -4$, the balanced color-class threshold
$\left\lceil \frac{n + \alpha + 2}{k - 2} \right\rceil$ is at least $1$. -/
theorem one_le_balancedThreshold {n k : ℕ} {α : ℤ}
    (hn : 3 ≤ n) (hk : 3 ≤ k) (hα : -4 ≤ α) :
    1 ≤ balancedThreshold n k α := by
  rw [balancedThreshold_def, Nat.one_le_ceil_iff]
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hα' : (-4 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  exact div_pos (by linarith) (by linarith)

/-- If a color class of size `v1Card` strictly exceeds `balancedThreshold n k α` under
$n \ge 3$, $k \ge 3$, and $\alpha \ge -4$, then `2 ≤ v1Card`. -/
theorem two_le_of_balancedThreshold_lt {n k v1Card : ℕ} {α : ℤ}
    (hn : 3 ≤ n) (hk : 3 ≤ k) (hα : -4 ≤ α) (hgt : balancedThreshold n k α < v1Card) :
    2 ≤ v1Card := by
  have h1 : 1 ≤ balancedThreshold n k α := one_le_balancedThreshold hn hk hα
  omega

/-- If `balancedThreshold n k α < v1Card` with $n \ge 3$, $k \ge 3$, and $\alpha \ge -4$, then
the excess parameter satisfies $\frac{1}{k - 2} \le \delta$. -/
theorem inv_sub_two_le_excessDelta_of_balancedThreshold_lt {n k v1Card : ℕ} {α : ℤ}
    (hn : 3 ≤ n) (hk : 3 ≤ k) (hα : -4 ≤ α) (hgt : balancedThreshold n k α < v1Card) :
    1 / ((k : ℝ) - 2) ≤ excessDelta n k α v1Card := by
  have hv1 : 1 ≤ v1Card := le_trans (by decide) (two_le_of_balancedThreshold_lt hn hk hα hgt)
  have hle : balancedThreshold n k α ≤ v1Card - 1 := Nat.le_sub_one_of_lt hgt
  have hceil : ((n : ℝ) + (α : ℝ) + 2) / ((k : ℝ) - 2) ≤ ((v1Card - 1 : ℕ) : ℝ) :=
    Nat.ceil_le.mp hle
  rw [Nat.cast_sub hv1, Nat.cast_one] at hceil
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2 : (k : ℝ) - 2 ≠ 0 := by linarith
  have hsplit :
      ((n : ℝ) + (α : ℝ) + 2) / ((k : ℝ) - 2) =
        ((n : ℝ) + (α : ℝ) + 1) / ((k : ℝ) - 2) + 1 / ((k : ℝ) - 2) := by
    ring
  rw [excessDelta_def]
  linarith

/-- If `balancedThreshold n k α < v1Card` with $n \ge 3$, $k \ge 3$, and $\alpha \ge -4$, then
the excess parameter satisfies $\frac{1}{k} \le \delta$. -/
theorem inv_k_le_excessDelta_of_balancedThreshold_lt {n k v1Card : ℕ} {α : ℤ}
    (hn : 3 ≤ n) (hk : 3 ≤ k) (hα : -4 ≤ α) (hgt : balancedThreshold n k α < v1Card) :
    1 / (k : ℝ) ≤ excessDelta n k α v1Card := by
  have hdelta : 1 / ((k : ℝ) - 2) ≤ excessDelta n k α v1Card :=
    inv_sub_two_le_excessDelta_of_balancedThreshold_lt hn hk hα hgt
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hinv : 1 / (k : ℝ) ≤ 1 / ((k : ℝ) - 2) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  exact le_trans hinv hdelta

/-- For any color class of size `v1Card ≤ n` with $n \ge 3$, $k \ge 3$, and $\alpha \ge -4$, the
excess parameter satisfies $\delta < n$. -/
theorem excessDelta_lt_card {n k v1Card : ℕ} {α : ℤ}
    (hn : 3 ≤ n) (hk : 3 ≤ k) (hα : -4 ≤ α) (hle : v1Card ≤ n) :
    excessDelta n k α v1Card < (n : ℝ) := by
  rw [excessDelta_def]
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hα' : (-4 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  have hle' : (v1Card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
  have hdiv : 0 ≤ ((n : ℝ) + (α : ℝ) + 1) / ((k : ℝ) - 2) :=
    div_nonneg (by linarith) (by linarith)
  linarith

/-- If `balancedThreshold n k α < v1Card` with $n \ge 3$, $k \ge 3$, and $\alpha \ge -4$, then
the total component penalty upper bound satisfies $-(k - 2)|V_1| + (n + \alpha) \le -k$. -/
theorem penalty_bound_le_neg_k_of_balancedThreshold_lt {n k v1Card : ℕ} {α : ℤ}
    (hn : 3 ≤ n) (hk : 3 ≤ k) (hα : -4 ≤ α) (hgt : balancedThreshold n k α < v1Card) :
    -((k : ℤ) - 2) * (v1Card : ℤ) + ((n : ℤ) + α) ≤ -(k : ℤ) := by
  have hdelta : 1 / ((k : ℝ) - 2) ≤ excessDelta n k α v1Card :=
    inv_sub_two_le_excessDelta_of_balancedThreshold_lt hn hk hα hgt
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2_pos : 0 < (k : ℝ) - 2 := by linarith
  have hk2_ne : (k : ℝ) - 2 ≠ 0 := ne_of_gt hk2_pos
  have hmul : 1 ≤ ((k : ℝ) - 2) * excessDelta n k α v1Card := by
    have h1 := mul_le_mul_of_nonneg_left hdelta (le_of_lt hk2_pos)
    rwa [mul_one_div_cancel hk2_ne] at h1
  have hid :
      ((k : ℝ) - 2) * excessDelta n k α v1Card =
        ((k : ℝ) - 2) * (v1Card : ℝ) - ((n : ℝ) + (α : ℝ) + 1) - ((k : ℝ) - 2) := by
    rw [excessDelta_def]
    field_simp [hk2_ne]
    ring
  have hreal : -((k : ℝ) - 2) * (v1Card : ℝ) + ((n : ℝ) + (α : ℝ)) ≤ -(k : ℝ) := by
    linarith
  exact_mod_cast hreal

/-- If `balancedThreshold n k α < v1Card` with $n \ge 3$, $k \ge 3$, and $\alpha \ge -4$, then
the average penalty bound across the $k - 1$ color pairs satisfies
$\frac{-(k - 2)|V_1| + (n + \alpha)}{k - 1} = -\left(\frac{k - 2}{k - 1}\delta + 1\right) \le
-\left(\frac{1}{2}\delta + 1\right)$. -/
theorem penalty_avg_eq_and_le {n k v1Card : ℕ} {α : ℤ}
    (hn : 3 ≤ n) (hk : 3 ≤ k) (hα : -4 ≤ α) (hgt : balancedThreshold n k α < v1Card) :
    (-((k : ℝ) - 2) * (v1Card : ℝ) + ((n : ℝ) + (α : ℝ))) / ((k : ℝ) - 1) =
        -(((k : ℝ) - 2) / ((k : ℝ) - 1) * excessDelta n k α v1Card + 1) ∧
      -(((k : ℝ) - 2) / ((k : ℝ) - 1) * excessDelta n k α v1Card + 1) ≤
        -(1 / 2 * excessDelta n k α v1Card + 1) := by
  have hdelta : 1 / ((k : ℝ) - 2) ≤ excessDelta n k α v1Card :=
    inv_sub_two_le_excessDelta_of_balancedThreshold_lt hn hk hα hgt
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2_pos : 0 < (k : ℝ) - 2 := by linarith
  have hk1_pos : 0 < (k : ℝ) - 1 := by linarith
  have hk2_ne : (k : ℝ) - 2 ≠ 0 := ne_of_gt hk2_pos
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := ne_of_gt hk1_pos
  refine ⟨?_, ?_⟩
  · rw [excessDelta_def]
    field_simp [hk2_ne, hk1_ne]
    ring
  · have hdelta_nonneg : 0 ≤ excessDelta n k α v1Card :=
      le_trans (le_of_lt (one_div_pos.mpr hk2_pos)) hdelta
    have hcoeff : (1 / 2 : ℝ) ≤ ((k : ℝ) - 2) / ((k : ℝ) - 1) := by
      rw [div_le_div_iff₀ (by norm_num) hk1_pos]
      linarith
    have hmul :
        1 / 2 * excessDelta n k α v1Card ≤
          ((k : ℝ) - 2) / ((k : ℝ) - 1) * excessDelta n k α v1Card :=
      mul_le_mul_of_nonneg_right hcoeff hdelta_nonneg
    linarith

/-! ### Real subset-sum theorem and component penalty reductions -/

/-- For any finite index type `ι`, if $0 \le t < s$, $\sum_{i \in \iota} d_i = s$, and
$d_i \le t$ for all $i$, then there exists a subset $S \subseteq \iota$ such that
$\frac{s - t}{2} \le \sum_{i \in S} d_i \le \frac{s + t}{2}$. -/
theorem exists_finset_sum_mem_Icc {ι : Type*} [Fintype ι] (d : ι → ℝ) {s t : ℝ}
    (ht : 0 ≤ t) (hts : t < s) (hsum : ∑ i : ι, d i = s) (hle : ∀ i : ι, d i ≤ t) :
    ∃ S : Finset ι, (s - t) / 2 ≤ ∑ i ∈ S, d i ∧ ∑ i ∈ S, d i ≤ (s + t) / 2 := by
  classical
  have hsuff :
      ∀ A : Finset ι,
        (s - t) / 2 ≤ ∑ i ∈ A, d i →
          (∀ i ∈ A, d i ≤ t) →
            ∃ S : Finset ι, (s - t) / 2 ≤ ∑ i ∈ S, d i ∧ ∑ i ∈ S, d i ≤ (s + t) / 2 := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro hA _
      rw [Finset.sum_empty] at hA
      linarith
    | insert a A ha ih =>
      intro hA hleA
      by_cases hA' : (s - t) / 2 ≤ ∑ i ∈ A, d i
      · exact ih hA' (fun i hi ↦ hleA i (Finset.mem_insert_of_mem hi))
      · refine ⟨insert a A, hA, ?_⟩
        rw [Finset.sum_insert ha]
        have hda : d a ≤ t := hleA a (Finset.mem_insert_self a A)
        linarith
  apply hsuff Finset.univ
  · linarith
  · intro i _
    exact hle i

/-- Given $m$ real numbers $d : \mathrm{Fin}\, m \to \mathbb{R}$ with $0 \le t < s$,
$\sum_{i=0}^{m-1} d_i = s$, and $d_i \le t$ for all $i$, there exists a subset
$S \subseteq \mathrm{Fin}\, m$ such that
$\frac{s - t}{2} \le \sum_{i \in S} d_i \le \frac{s + t}{2}$. -/
theorem exists_finset_sum_mem_Icc_fin {m : ℕ} (d : Fin m → ℝ) {s t : ℝ}
    (ht : 0 ≤ t) (hts : t < s) (hsum : ∑ i : Fin m, d i = s) (hle : ∀ i : Fin m, d i ≤ t) :
    ∃ S : Finset (Fin m), (s - t) / 2 ≤ ∑ i ∈ S, d i ∧ ∑ i ∈ S, d i ≤ (s + t) / 2 :=
  exists_finset_sum_mem_Icc d ht hts hsum hle

/-- If $\sum_{j} \max(b_j - a_j, -1) \le -x$ with $x > 0$, then $\sum_j b_j < \sum_j a_j$ and
every component difference satisfies
$a_j - b_j \le \left(\sum_k a_k - \sum_k b_k\right) - (x - 1)$. -/
theorem lt_and_sub_le_of_sum_max_le {ι : Type*} [Fintype ι] (a b : ι → ℕ) {x : ℝ}
    (hx : 0 < x) (hsum : (∑ j : ι, max ((b j : ℝ) - (a j : ℝ)) (-1)) ≤ -x) :
    (∑ j : ι, b j) < (∑ j : ι, a j) ∧
      ∀ j : ι, (a j : ℝ) - (b j : ℝ) ≤
        ((∑ k : ι, (a k : ℝ)) - (∑ k : ι, (b k : ℝ))) - (x - 1) := by
  have hle_max :
      (∑ j : ι, (b j : ℝ)) - (∑ j : ι, (a j : ℝ)) ≤
        ∑ j : ι, max ((b j : ℝ) - (a j : ℝ)) (-1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun j _ ↦ le_max_left _ _)
  have hlt_real : (∑ j : ι, (b j : ℝ)) < (∑ j : ι, (a j : ℝ)) := by
    linarith
  have hlt_nat : (∑ j : ι, b j) < (∑ j : ι, a j) := by
    exact_mod_cast hlt_real
  refine ⟨hlt_nat, fun j ↦ ?_⟩
  let f : ι → ℝ := fun k ↦ max ((b k : ℝ) - (a k : ℝ)) (-1) - ((b k : ℝ) - (a k : ℝ))
  have hf_nonneg : ∀ k ∈ (Finset.univ : Finset ι), 0 ≤ f k := by
    intro k _
    exact sub_nonneg.mpr (le_max_left _ _)
  have hsingle : f j ≤ ∑ k : ι, f k :=
    Finset.single_le_sum hf_nonneg (Finset.mem_univ j)
  have hf_sum :
      (∑ k : ι, f k) =
        (∑ k : ι, max ((b k : ℝ) - (a k : ℝ)) (-1)) -
          ((∑ k : ι, (b k : ℝ)) - (∑ k : ι, (a k : ℝ))) := by
    simp only [f, Finset.sum_sub_distrib]
  have hneg_one : -1 ≤ max ((b j : ℝ) - (a j : ℝ)) (-1) := le_max_right _ _
  have hfj_def : f j = max ((b j : ℝ) - (a j : ℝ)) (-1) - ((b j : ℝ) - (a j : ℝ)) := rfl
  linarith

/-- If $\sum_{j} \max(b_j - a_j, -1) \le -x$ with $x > 1$, then there exists a subset of
components $S$ whose net color-class change $\sum_{j \in S} (a_j - b_j)$ lies in the interval
$\left[\frac{x - 1}{2}, \left(\sum_k a_k - \sum_k b_k\right) - \frac{x - 1}{2}\right]$. -/
theorem exists_finset_sum_sub_mem_Icc_of_sum_max_le {ι : Type*} [Fintype ι] (a b : ι → ℕ)
    {x : ℝ} (hx : 1 < x) (hsum : (∑ j : ι, max ((b j : ℝ) - (a j : ℝ)) (-1)) ≤ -x) :
    ∃ S : Finset ι,
      (x - 1) / 2 ≤ (∑ j ∈ S, ((a j : ℝ) - (b j : ℝ))) ∧
        (∑ j ∈ S, ((a j : ℝ) - (b j : ℝ))) ≤
          ((∑ k : ι, (a k : ℝ)) - (∑ k : ι, (b k : ℝ))) - (x - 1) / 2 := by
  have hx0 : 0 < x := by linarith
  obtain ⟨hab, hbound⟩ := lt_and_sub_le_of_sum_max_le a b hx0 hsum
  have hab_real : (∑ k : ι, (b k : ℝ)) < (∑ k : ι, (a k : ℝ)) := by
    exact_mod_cast hab
  let s : ℝ := (∑ k : ι, (a k : ℝ)) - (∑ k : ι, (b k : ℝ))
  let t : ℝ := s - (x - 1)
  have hd_sum : (∑ j : ι, ((a j : ℝ) - (b j : ℝ))) = s := by
    simp only [s, Finset.sum_sub_distrib]
  have hts : t < s := by
    dsimp only [t]
    linarith
  have ht : 0 ≤ t := by
    by_contra! ht_neg
    have hsum_nonpos : (∑ j : ι, ((a j : ℝ) - (b j : ℝ))) ≤ 0 :=
      Finset.sum_nonpos (fun j _ ↦ le_trans (hbound j) (le_of_lt ht_neg))
    linarith
  obtain ⟨S, hS_low, hS_high⟩ :=
    exists_finset_sum_mem_Icc (fun j ↦ (a j : ℝ) - (b j : ℝ)) ht hts hd_sum hbound
  refine ⟨S, ?_, ?_⟩
  · dsimp only [s, t] at hS_low
    linarith
  · dsimp only [s, t] at hS_high
    linarith

/-- If `balancedThreshold n k α < v1Card` (with $n \ge 3$, $k \ge 3$, $\alpha \ge -4$) and a
color $i$ satisfies $\sum_j \max(b_j - a_j, -1) \le -\left(\frac{1}{2}\delta + 1\right)$, then
there exists a subset of components $S$ such that
$\frac{1}{4}\delta \le \sum_{j \in S} (a_j - b_j) \le
\left(\sum_k a_k - \sum_k b_k\right) - \frac{1}{4}\delta$. -/
theorem exists_finset_sum_sub_mem_Icc_excessDelta {ι : Type*} [Fintype ι] (a b : ι → ℕ)
    {n k v1Card : ℕ} {α : ℤ} (hn : 3 ≤ n) (hk : 3 ≤ k) (hα : -4 ≤ α)
    (hgt : balancedThreshold n k α < v1Card)
    (hsum : (∑ j : ι, max ((b j : ℝ) - (a j : ℝ)) (-1)) ≤
      -(1 / 2 * excessDelta n k α v1Card + 1)) :
    ∃ S : Finset ι,
      1 / 4 * excessDelta n k α v1Card ≤ (∑ j ∈ S, ((a j : ℝ) - (b j : ℝ))) ∧
        (∑ j ∈ S, ((a j : ℝ) - (b j : ℝ))) ≤
          ((∑ k : ι, (a k : ℝ)) - (∑ k : ι, (b k : ℝ))) -
            1 / 4 * excessDelta n k α v1Card := by
  have hdelta : 1 / ((k : ℝ) - 2) ≤ excessDelta n k α v1Card :=
    inv_sub_two_le_excessDelta_of_balancedThreshold_lt hn hk hα hgt
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdelta_pos : 0 < excessDelta n k α v1Card :=
    lt_of_lt_of_le (one_div_pos.mpr (by linarith)) hdelta
  have hx : 1 < 1 / 2 * excessDelta n k α v1Card + 1 := by linarith
  obtain ⟨S, hS_low, hS_high⟩ :=
    exists_finset_sum_sub_mem_Icc_of_sum_max_le a b hx hsum
  exact ⟨S, by linarith, by linarith⟩

/-! ### Logarithmic contraction bound for the outer loop count -/

/-- If $\delta_0 < n$ with $n \ge 3$ and $k \ge 3$, then after
$\lceil \log_{4/3}(n k) \rceil$ contractions by a factor of $3/4$, the value
$(3/4)^{\lceil \log_{4/3}(n k) \rceil} \delta_0$ is strictly less than $1/k$. -/
theorem pow_three_fourths_mul_lt_inv_k {n k : ℕ} {δ₀ : ℝ}
    (hn : 3 ≤ n) (hk : 3 ≤ k) (hδ : δ₀ < (n : ℝ)) :
    (3 / 4 : ℝ) ^ ⌈Real.log ((n : ℝ) * (k : ℝ)) / Real.log (4 / 3)⌉₊ * δ₀ < 1 / (k : ℝ) := by
  set N : ℕ := ⌈Real.log ((n : ℝ) * (k : ℝ)) / Real.log (4 / 3)⌉₊
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hnk_pos : 0 < (n : ℝ) * (k : ℝ) := mul_pos hn_pos hk_pos
  have hlog43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hceil : Real.log ((n : ℝ) * (k : ℝ)) / Real.log (4 / 3) ≤ (N : ℝ) :=
    Nat.le_ceil _
  have hlog_le : Real.log ((n : ℝ) * (k : ℝ)) ≤ Real.log ((4 / 3 : ℝ) ^ N) := by
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog43).mp hceil
  have hpow43_pos : 0 < (4 / 3 : ℝ) ^ N := by positivity
  have hnk_le : (n : ℝ) * (k : ℝ) ≤ (4 / 3 : ℝ) ^ N := by
    rw [← Real.exp_log hnk_pos, ← Real.exp_log hpow43_pos]
    exact Real.exp_le_exp.mpr hlog_le
  have hpow34_pos : 0 < (3 / 4 : ℝ) ^ N := by positivity
  have hprod_one : (3 / 4 : ℝ) ^ N * (4 / 3 : ℝ) ^ N = 1 := by
    rw [← mul_pow]
    norm_num
  have hmul_le_one : (3 / 4 : ℝ) ^ N * (n : ℝ) * (k : ℝ) ≤ 1 := by
    calc
      (3 / 4 : ℝ) ^ N * (n : ℝ) * (k : ℝ) = (3 / 4 : ℝ) ^ N * ((n : ℝ) * (k : ℝ)) := by ring
      _ ≤ (3 / 4 : ℝ) ^ N * (4 / 3 : ℝ) ^ N :=
        mul_le_mul_of_nonneg_left hnk_le (le_of_lt hpow34_pos)
      _ = 1 := hprod_one
  have hle_inv_k : (3 / 4 : ℝ) ^ N * (n : ℝ) ≤ 1 / (k : ℝ) :=
    (le_div_iff₀ hk_pos).mpr hmul_le_one
  have hlt_n : (3 / 4 : ℝ) ^ N * δ₀ < (3 / 4 : ℝ) ^ N * (n : ℝ) :=
    mul_lt_mul_of_pos_left hδ hpow34_pos
  exact lt_of_lt_of_le hlt_n hle_inv_k

/-! ### Bipartite cut subgraphs and the total edge bound -/

/-- The bipartite cut subgraph of `G` across a vertex subset `S : Set V`, retaining the edges of
`G` with one endpoint in `S` and the other in `Sᶜ`. -/
def cutSubgraph {V : Type*} (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (u ∈ S ↔ v ∉ S)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Definitional expansion of `cutSubgraph`. -/
theorem cutSubgraph_def {V : Type*} (G : SimpleGraph V) (S : Set V) :
    cutSubgraph G S =
      { Adj := fun u v ↦ G.Adj u v ∧ (u ∈ S ↔ v ∉ S)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
        loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ } := by
  unfold cutSubgraph
  rfl

@[simp, grind =]
theorem cutSubgraph_adj {V : Type*} (G : SimpleGraph V) (S : Set V) (u v : V) :
    (cutSubgraph G S).Adj u v ↔ G.Adj u v ∧ (u ∈ S ↔ v ∉ S) := by
  unfold cutSubgraph
  rfl

/-- The bipartite cut subgraph `cutSubgraph G S` is a subgraph of `G`. -/
theorem cutSubgraph_le {V : Type*} (G : SimpleGraph V) (S : Set V) :
    cutSubgraph G S ≤ G :=
  fun _ _ h ↦ h.1

/-- The cut subgraph `cutSubgraph G S` is $2$-colorable (bipartite with parts `S` and `Sᶜ`). -/
theorem colorable_two_cutSubgraph {V : Type*} (G : SimpleGraph V) (S : Set V) :
    (cutSubgraph G S).Colorable 2 := by
  classical
  refine ⟨SimpleGraph.Coloring.mk (fun v ↦ if v ∈ S then (0 : Fin 2) else 1) ?_⟩
  intro u v hadj
  rcases hadj with ⟨_, hsep⟩
  by_cases hu : u ∈ S
  · have hv : v ∉ S := hsep.mp hu
    simp [hu, hv]
  · have hv : v ∈ S := by_contra fun hv ↦ hu (hsep.mpr hv)
    simp [hu, hv]

private lemma ncard_edgeSet_induce_univ {V : Type*} (H : SimpleGraph V) :
    (H.induce (Set.univ : Set V)).edgeSet.ncard = H.edgeSet.ncard := by
  let f : Sym2 (Set.univ : Set V) → Sym2 V := Sym2.map Subtype.val
  have hinj : Function.Injective f := Sym2.map.injective Subtype.val_injective
  have hf : f '' (H.induce (Set.univ : Set V)).edgeSet = H.edgeSet := by
    ext e
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ x y =>
        simpa [f] using he'
    · intro he
      induction e using Sym2.ind with
      | _ u v =>
        refine ⟨s(⟨u, trivial⟩, ⟨v, trivial⟩), he, ?_⟩
        simp [f]
  rw [← hf, Set.ncard_image_of_injective _ hinj]

private def toggleVertex {V : Type*} [DecidableEq V] (u : V) (S : Finset V) : Finset V :=
  if u ∈ S then S.erase u else insert u S

private lemma mem_toggleVertex {V : Type*} [DecidableEq V] (u x : V) (S : Finset V) :
    x ∈ toggleVertex u S ↔ (if x = u then u ∉ S else x ∈ S) := by
  dsimp only [toggleVertex]
  by_cases hu : u ∈ S <;> by_cases hx : x = u <;> simp [hu, hx]

private lemma toggleVertex_involutive {V : Type*} [DecidableEq V] (u : V) (S : Finset V) :
    toggleVertex u (toggleVertex u S) = S := by
  ext x
  simp only [mem_toggleVertex]
  split_ifs with hx
  · subst hx
    tauto
  · rfl

private lemma two_mul_card_filter_sep {V : Type*} [Fintype V] [DecidableEq V] {u v : V}
    (huv : u ≠ v) :
    2 * (Finset.univ.filter (fun S : Finset V ↦ u ∈ S ↔ v ∉ S)).card =
      Fintype.card (Finset V) := by
  have hbij :
      (Finset.univ.filter (fun S : Finset V ↦ ¬ (u ∈ S ↔ v ∉ S))).card =
        (Finset.univ.filter (fun S : Finset V ↦ u ∈ S ↔ v ∉ S)).card := by
    refine Finset.card_bij (fun S _ ↦ toggleVertex u S) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      have hu : u ∈ toggleVertex u S ↔ u ∉ S := by simp [mem_toggleVertex]
      have hv : v ∈ toggleVertex u S ↔ v ∈ S := by simp [mem_toggleVertex, Ne.symm huv]
      tauto
    · intro S₁ _ S₂ _ hEq
      have h := congrArg (toggleVertex u) hEq
      rwa [toggleVertex_involutive, toggleVertex_involutive] at h
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      refine ⟨toggleVertex u S, ?_, toggleVertex_involutive u S⟩
      have hu : u ∈ toggleVertex u S ↔ u ∉ S := by simp [mem_toggleVertex]
      have hv : v ∈ toggleVertex u S ↔ v ∈ S := by simp [mem_toggleVertex, Ne.symm huv]
      tauto
  have htot :
      (Finset.univ.filter (fun S : Finset V ↦ u ∈ S ↔ v ∉ S)).card +
          (Finset.univ.filter (fun S : Finset V ↦ ¬ (u ∈ S ↔ v ∉ S))).card =
        Fintype.card (Finset V) := by
    simpa [Finset.card_univ] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset V)))
        (p := fun S : Finset V ↦ u ∈ S ↔ v ∉ S))
  omega

/-- If `G` has $n \ge 3$ vertices and every bipartite subgraph $H$ on a vertex subset $S$ with
$|S| \ge 3$ satisfies $|E(H)| \le 2|S| + \alpha$, then $|E(G)| \le 4n + 2\alpha$. -/
theorem ncard_edgeSet_le_four_mul_card_add_two_mul {V : Type*} [Finite V]
    (G : SimpleGraph V) {α : ℤ} (hV : 3 ≤ Nat.card V)
    (hbip : ∀ (S : Set V) (H : SimpleGraph S),
      H ≤ G.induce S → H.Colorable 2 → 3 ≤ S.ncard →
        (H.edgeSet.ncard : ℤ) ≤ 2 * (S.ncard : ℤ) + α) :
    (G.edgeSet.ncard : ℤ) ≤ 4 * (Nat.card V : ℤ) + 2 * α := by
  classical
  cases nonempty_fintype V
  have hcut_bound :
      ∀ S : Finset V,
        ((cutSubgraph G (S : Set V)).edgeSet.ncard : ℤ) ≤ 2 * (Nat.card V : ℤ) + α := by
    intro S
    let H : SimpleGraph (Set.univ : Set V) :=
      (cutSubgraph G (S : Set V)).induce (Set.univ : Set V)
    have hH_le : H ≤ G.induce (Set.univ : Set V) := fun _ _ h ↦ h.1
    have ⟨c⟩ := colorable_two_cutSubgraph G (S : Set V)
    have hH_col : H.Colorable 2 :=
      ⟨SimpleGraph.Coloring.mk (fun x ↦ c x.1) (fun hadj ↦ c.valid hadj)⟩
    have huniv_ncard : (Set.univ : Set V).ncard = Nat.card V := Set.ncard_univ V
    have hH_bound := hbip Set.univ H hH_le hH_col (huniv_ncard.symm ▸ hV)
    rwa [huniv_ncard, ncard_edgeSet_induce_univ] at hH_bound
  let E : Finset (Sym2 V) := G.edgeSet.toFinset
  have hE_card : G.edgeSet.ncard = E.card := Set.ncard_eq_toFinset_card' G.edgeSet
  have hcut_card :
      ∀ S : Finset V,
        (cutSubgraph G (S : Set V)).edgeSet.ncard =
          (E.filter (fun e ↦ e ∈ (cutSubgraph G (S : Set V)).edgeSet)).card := by
    intro S
    rw [Set.ncard_eq_toFinset_card' (cutSubgraph G (S : Set V)).edgeSet]
    congr 1
    ext e
    simp only [Set.mem_toFinset, Finset.mem_filter, E]
    exact ⟨fun h ↦ ⟨SimpleGraph.edgeSet_mono (cutSubgraph_le G (S : Set V)) h, h⟩, fun h ↦ h.2⟩
  have hedge_count :
      ∀ e ∈ E,
        2 * (Finset.univ.filter (fun S : Finset V ↦
          e ∈ (cutSubgraph G (S : Set V)).edgeSet)).card = Fintype.card (Finset V) := by
    intro e he
    have heG : e ∈ G.edgeSet := Set.mem_toFinset.mp he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := heG
      simp only [SimpleGraph.mem_edgeSet, cutSubgraph_adj, Finset.mem_coe, hadj, true_and]
      exact two_mul_card_filter_sep hadj.ne
  have hdouble :
      2 * (∑ S : Finset V, (cutSubgraph G (S : Set V)).edgeSet.ncard) =
        G.edgeSet.ncard * Fintype.card (Finset V) := by
    simp_rw [hcut_card, Finset.card_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    calc
      ∑ e ∈ E, 2 * ∑ S : Finset V,
          (if e ∈ (cutSubgraph G (S : Set V)).edgeSet then 1 else 0)
        = ∑ e ∈ E, 2 * (Finset.univ.filter (fun S : Finset V ↦
            e ∈ (cutSubgraph G (S : Set V)).edgeSet)).card := by
          refine Finset.sum_congr rfl (fun e _ ↦ ?_)
          rw [Finset.card_filter]
      _ = ∑ _e ∈ E, Fintype.card (Finset V) :=
          Finset.sum_congr rfl (fun e he ↦ hedge_count e he)
      _ = G.edgeSet.ncard * Fintype.card (Finset V) := by
          rw [Finset.sum_const, smul_eq_mul, hE_card]
  have hsum_le :
      (∑ S : Finset V, ((cutSubgraph G (S : Set V)).edgeSet.ncard : ℤ)) ≤
        (Fintype.card (Finset V) : ℤ) * (2 * (Nat.card V : ℤ) + α) := by
    calc
      (∑ S : Finset V, ((cutSubgraph G (S : Set V)).edgeSet.ncard : ℤ))
        ≤ ∑ _S : Finset V, (2 * (Nat.card V : ℤ) + α) :=
          Finset.sum_le_sum (fun S _ ↦ hcut_bound S)
      _ = (Fintype.card (Finset V) : ℤ) * (2 * (Nat.card V : ℤ) + α) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hdouble_int :
      (G.edgeSet.ncard : ℤ) * (Fintype.card (Finset V) : ℤ) =
        2 * (∑ S : Finset V, ((cutSubgraph G (S : Set V)).edgeSet.ncard : ℤ)) := by
    exact_mod_cast hdouble.symm
  have hcard_pos : (0 : ℤ) < (Fintype.card (Finset V) : ℤ) := by
    exact_mod_cast (Fintype.card_pos (α := Finset V))
  nlinarith

end Papers.arxiv_2607_13025

end
