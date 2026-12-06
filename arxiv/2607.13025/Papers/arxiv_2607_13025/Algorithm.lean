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

public import Papers.arxiv_2607_13025.BatchKempe

/-!
# Rebalancing Algorithm, Complexity Bounds, and Main Technical Theorem

This module formalizes the iterative Kempe-chain rebalancing algorithm (Algorithm 1,
`\label{alg:main}`), the outer-loop iteration bound and per-loop linear work bound
(Section 4.3, Lemmas 14 and 16), and the main technical theorem (Theorem 1, `\label{thm:main}`)
of Ken-ichi Kawarabayashi, Hirotaka Yoneda, and Masataka Yoneda,
*The Balanced Four-Color Theorem* (`arXiv:2607.13025v1`).

## Main declarations

* `Papers.arxiv_2607_13025.IsBalancedColoring`, `Papers.arxiv_2607_13025.maxColorClassCard`,
  `Papers.arxiv_2607_13025.mostFrequentColor`, `Papers.arxiv_2607_13025.algStep`,
  `Papers.arxiv_2607_13025.algIter`:
  Algorithm 1 (`\label{alg:main}`).
* `Papers.arxiv_2607_13025.isBalancedColoring_algIter_maxAlgLoops`,
  `Papers.arxiv_2607_13025.exists_le_maxAlgLoops_isBalancedColoring`,
  `Papers.arxiv_2607_13025.maxAlgLoops_le_of_le_card`, and
  `Papers.arxiv_2607_13025.exists_isBalancedColoring_of_card_lt`:
  Lemma 14 (`\label{lem:num-loops}`), termination within $k \cdot \lceil \log_{4/3}(n k) \rceil$
  iterations, the $O(k \log n)$ bound for $k \le n$, and the trivial $k > n$ injective coloring.
* `Papers.arxiv_2607_13025.ncard_supp_eq_one_iff_compEdgeCard_eq_zero`,
  `Papers.arxiv_2607_13025.sum_nonIsolated_supp_le_two_mul_edgeCard`,
  `Papers.arxiv_2607_13025.sum_penalty_eq_sum_nonIsolated_add_isolated`,
  `Papers.arxiv_2607_13025.sum_isolated_diff_eq_sub_nonIsolated`,
  `Papers.arxiv_2607_13025.loopWork_le_linear`, and
  `Papers.arxiv_2607_13025.loopWork_le_linear_of_balancedThreshold_lt`:
  Lemma 16 (`\label{lem:loop-time}`), non-isolated DFS decomposition, $O(1)$ unvisited-vertex
  isolated-component counting, and $O(n)$ per-loop work bounds.
* `Papers.arxiv_2607_13025.main_technical_theorem` and
  `Papers.arxiv_2607_13025.exists_nontrivial_main_technical_theorem_witness`:
  Theorem 1 (`\label{thm:main}`) and its non-vacuity witness on $K_3$.
-/

@[expose] public section

namespace Papers.arxiv_2607_13025

open SimpleGraph

/-! ### Algorithm 1 (`\label{alg:main}`) and Outer-Loop Contraction Bound (Lemma 14) -/

/-- A $k$-coloring $\varphi$ of $G$ is *$\alpha$-balanced* if every color class has size at most
$\left\lceil \frac{n + \alpha + 2}{k - 2} \right\rceil$. -/
def IsBalancedColoring {V : Type*} {k : ℕ} {G : SimpleGraph V}
    (φ : G.Coloring (Fin k)) (α : ℤ) : Prop :=
  ∀ c : Fin k, (colorClass φ c).ncard ≤ balancedThreshold (Nat.card V) k α

/-- Definitional expansion of `IsBalancedColoring`. -/
theorem isBalancedColoring_def {V : Type*} {k : ℕ} {G : SimpleGraph V}
    (φ : G.Coloring (Fin k)) (α : ℤ) :
    IsBalancedColoring φ α =
      (∀ c : Fin k, (colorClass φ c).ncard ≤ balancedThreshold (Nat.card V) k α) := rfl

@[simp, grind =]
theorem isBalancedColoring_iff {V : Type*} {k : ℕ} {G : SimpleGraph V}
    {φ : G.Coloring (Fin k)} {α : ℤ} :
    IsBalancedColoring φ α ↔
      ∀ c : Fin k, (colorClass φ c).ncard ≤ balancedThreshold (Nat.card V) k α := Iff.rfl

/-- The maximum color-class cardinality $\max_{c \in \mathrm{Fin}\, k} |V_c|$ of a $k$-coloring
$\varphi$ (`0` if $k = 0$). -/
noncomputable def maxColorClassCard {V : Type*} {k : ℕ} {G : SimpleGraph V}
    (φ : G.Coloring (Fin k)) : ℕ :=
  (Finset.univ.image (fun c : Fin k ↦ (colorClass φ c).ncard)).max.unbotD 0

/-- Every color class of $\varphi$ has size at most `maxColorClassCard φ`. -/
theorem ncard_colorClass_le_maxColorClassCard {V : Type*} {k : ℕ} {G : SimpleGraph V}
    (φ : G.Coloring (Fin k)) (c : Fin k) :
    (colorClass φ c).ncard ≤ maxColorClassCard φ := by
  have hmem : (colorClass φ c).ncard ∈
      Finset.univ.image (fun i : Fin k ↦ (colorClass φ i).ncard) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ c)
  obtain ⟨m, hm⟩ := Finset.max_of_mem hmem
  have hle : (colorClass φ c).ncard ≤ m :=
    WithBot.coe_le_coe.mp (hm ▸ Finset.le_max hmem)
  rw [maxColorClassCard, hm, WithBot.unbotD_coe]
  exact hle

/-- For $k \ge 1$, there exists a color $c_0 : \mathrm{Fin}\, k$ attaining `maxColorClassCard φ`. -/
theorem exists_colorClass_eq_maxColorClassCard {V : Type*} {k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph V} (φ : G.Coloring (Fin k)) :
    ∃ c₀ : Fin k, (colorClass φ c₀).ncard = maxColorClassCard φ := by
  have _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hne : (Finset.univ.image (fun i : Fin k ↦ (colorClass φ i).ncard)).Nonempty :=
    Finset.Nonempty.image Finset.univ_nonempty _
  obtain ⟨m, hm⟩ := Finset.max_of_nonempty hne
  have hm_mem : m ∈ Finset.univ.image (fun i : Fin k ↦ (colorClass φ i).ncard) :=
    Finset.mem_of_max hm
  rcases Finset.mem_image.mp hm_mem with ⟨c₀, _, hc₀⟩
  refine ⟨c₀, ?_⟩
  rw [maxColorClassCard, hm, WithBot.unbotD_coe, hc₀]

/-- For $k \ge 1$, a chosen most frequently used color $c_0 \in \mathrm{Fin}\, k$ satisfying
$|V_{c_0}| = \max_c |V_c|$ (corresponding to line 2 of Algorithm 1). -/
noncomputable def mostFrequentColor {V : Type*} {k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph V} (φ : G.Coloring (Fin k)) : Fin k :=
  (exists_colorClass_eq_maxColorClassCard hk φ).choose

@[simp, grind =]
theorem ncard_colorClass_mostFrequentColor {V : Type*} {k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph V} (φ : G.Coloring (Fin k)) :
    (colorClass φ (mostFrequentColor hk φ)).ncard = maxColorClassCard φ :=
  (exists_colorClass_eq_maxColorClassCard hk φ).choose_spec

/-- For $k \ge 1$, $\varphi$ is $\alpha$-balanced if and only if
`maxColorClassCard φ ≤ balancedThreshold (Nat.card V) k α`. -/
theorem isBalancedColoring_iff_maxColorClassCard_le {V : Type*} {k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph V} (φ : G.Coloring (Fin k)) (α : ℤ) :
    IsBalancedColoring φ α ↔ maxColorClassCard φ ≤ balancedThreshold (Nat.card V) k α := by
  refine ⟨fun h ↦ ?_, fun h c ↦ le_trans (ncard_colorClass_le_maxColorClassCard φ c) h⟩
  rw [← ncard_colorClass_mostFrequentColor hk φ]
  exact h (mostFrequentColor hk φ)

/-- `maxColorClassCard φ` never exceeds `Nat.card V`. -/
theorem maxColorClassCard_le_card {V : Type*} [Finite V] {k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph V} (φ : G.Coloring (Fin k)) :
    maxColorClassCard φ ≤ Nat.card V := by
  rw [← ncard_colorClass_mostFrequentColor hk φ, ← Set.ncard_univ V]
  exact Set.ncard_le_ncard (Set.subset_univ _)

/-- One iteration of **Algorithm 1** (`\label{alg:main}`): if some color class exceeds
$\left\lceil \frac{n + \alpha + 2}{k - 2} \right\rceil$, select the most frequent color $c_0$,
choose $i \ne c_0$ and a subset $S$ of components of $H_i$ satisfying Lemma 13, and apply the batch
Kempe change `kempeBatchChange φ c₀ i S`; otherwise return $\varphi$ unchanged. -/
noncomputable def algStep {V : Type*} [Finite V] {k : ℕ} {G : SimpleGraph V}
    (α : ℤ) (φ : G.Coloring (Fin k)) : G.Coloring (Fin k) := by
  classical
  exact
    if h : 3 ≤ k ∧ 3 ≤ Nat.card V ∧ -4 ≤ α ∧
        balancedThreshold (Nat.card V) k α < maxColorClassCard φ ∧
        (∀ (U : Set V) (H' : SimpleGraph U),
          H' ≤ G.induce U → H'.Colorable 2 → 3 ≤ U.ncard →
            (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) + α) then
      let hk1 : 1 ≤ k := Nat.one_le_of_lt h.1
      let c₀ : Fin k := mostFrequentColor hk1 φ
      let hex := exists_color_and_comp_finset_sum_diff_mem_Icc h.1 φ c₀ h.2.1 h.2.2.1
        (by rw [ncard_colorClass_mostFrequentColor hk1 φ]; exact h.2.2.2.1) h.2.2.2.2
      let i : Fin k := hex.choose
      let S : Finset (bicolorSubgraph φ c₀ i).ConnectedComponent := hex.choose_spec.2.choose
      kempeBatchChange φ c₀ i S
    else
      φ

/-- Iterating `algStep` for `t` steps (`Algorithm 1` executed for `t` while-loop iterations). -/
noncomputable def algIter {V : Type*} [Finite V] {k : ℕ} {G : SimpleGraph V}
    (α : ℤ) (t : ℕ) (φ : G.Coloring (Fin k)) : G.Coloring (Fin k) :=
  (algStep α)^[t] φ

@[simp, grind =]
theorem algIter_zero {V : Type*} [Finite V] {k : ℕ} {G : SimpleGraph V}
    (α : ℤ) (φ : G.Coloring (Fin k)) :
    algIter α 0 φ = φ := rfl

@[simp, grind =]
theorem algIter_succ {V : Type*} [Finite V] {k : ℕ} {G : SimpleGraph V}
    (α : ℤ) (t : ℕ) (φ : G.Coloring (Fin k)) :
    algIter α (t + 1) φ = algStep α (algIter α t φ) :=
  Function.iterate_succ_apply' (algStep α) t φ

/-- If $\varphi$ is already $\alpha$-balanced, `algStep α φ = φ`. -/
theorem algStep_of_isBalancedColoring {V : Type*} [Finite V] {k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph V} {α : ℤ} {φ : G.Coloring (Fin k)} (hbal : IsBalancedColoring φ α) :
    algStep α φ = φ := by
  have hle : maxColorClassCard φ ≤ balancedThreshold (Nat.card V) k α :=
    (isBalancedColoring_iff_maxColorClassCard_le hk φ α).mp hbal
  unfold algStep
  split_ifs with h
  · exact (not_lt_of_ge hle h.2.2.2.1).elim
  · rfl

/-- Once $\varphi$ is $\alpha$-balanced, all subsequent iterates `algIter α t φ` equal $\varphi$. -/
theorem algIter_of_isBalancedColoring {V : Type*} [Finite V] {k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph V} {α : ℤ} {φ : G.Coloring (Fin k)} (hbal : IsBalancedColoring φ α)
    (t : ℕ) : algIter α t φ = φ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [algIter_succ, ih, algStep_of_isBalancedColoring hk hbal]

/-- Key single-step progress lemma for **Algorithm 1**: when $\varphi$ is not yet $\alpha$-balanced,
one step `φ' = algStep α φ` replaces the most frequent color $c_0$ (of size `maxColorClassCard φ`)
and some partner color $i \ne c_0$ with color classes of size at most
$\mathrm{maxColorClassCard}(\varphi) - \frac{1}{4}\delta$, while leaving all other color classes
$j \notin \{c_0, i\}$ unchanged. -/
theorem algStep_progress {V : Type*} [Finite V] {k : ℕ} (hk : 3 ≤ k)
    {G : SimpleGraph V} {α : ℤ} (hV : 3 ≤ Nat.card V) (hα : -4 ≤ α)
    (hbip : ∀ (U : Set V) (H' : SimpleGraph U),
      H' ≤ G.induce U → H'.Colorable 2 → 3 ≤ U.ncard →
        (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) + α)
    (φ : G.Coloring (Fin k))
    (hgt : balancedThreshold (Nat.card V) k α < maxColorClassCard φ) :
    ∃ i : Fin k, i ≠ mostFrequentColor (Nat.one_le_of_lt hk) φ ∧
      ((colorClass (algStep α φ) (mostFrequentColor (Nat.one_le_of_lt hk) φ)).ncard : ℝ) ≤
        (maxColorClassCard φ : ℝ) -
          1 / 4 * excessDelta (Nat.card V) k α (maxColorClassCard φ) ∧
      ((colorClass (algStep α φ) i).ncard : ℝ) ≤
        (maxColorClassCard φ : ℝ) -
          1 / 4 * excessDelta (Nat.card V) k α (maxColorClassCard φ) ∧
      ∀ j : Fin k, j ≠ mostFrequentColor (Nat.one_le_of_lt hk) φ → j ≠ i →
        (colorClass (algStep α φ) j).ncard = (colorClass φ j).ncard := by
  classical
  have hcond : 3 ≤ k ∧ 3 ≤ Nat.card V ∧ -4 ≤ α ∧
      balancedThreshold (Nat.card V) k α < maxColorClassCard φ ∧
      (∀ (U : Set V) (H' : SimpleGraph U),
        H' ≤ G.induce U → H'.Colorable 2 → 3 ≤ U.ncard →
          (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) + α) :=
    ⟨hk, hV, hα, hgt, hbip⟩
  have hk1 : 1 ≤ k := Nat.one_le_of_lt hk
  let c₀ : Fin k := mostFrequentColor hk1 φ
  have hc₀_card : (colorClass φ c₀).ncard = maxColorClassCard φ :=
    ncard_colorClass_mostFrequentColor hk1 φ
  let hex := exists_color_and_comp_finset_sum_diff_mem_Icc hk φ c₀ hV hα
    (by rw [ncard_colorClass_mostFrequentColor hk1 φ]; exact hgt) hbip
  let i : Fin k := hex.choose
  have hi_mem : i ∈ Finset.univ.erase c₀ := hex.choose_spec.1
  have hi_ne : i ≠ c₀ := (Finset.mem_erase.mp hi_mem).1
  let S : Finset (bicolorSubgraph φ c₀ i).ConnectedComponent := hex.choose_spec.2.choose
  have hS_spec := hex.choose_spec.2.choose_spec
  have hstep : algStep α φ = kempeBatchChange φ c₀ i S := by
    unfold algStep
    split_ifs
    rfl
  refine ⟨i, hi_ne, ?_, ?_, fun j hjc0 hji ↦ ?_⟩
  · rw [hstep, ← hc₀_card]
    exact hS_spec.2.2.1
  · rw [hstep, ← hc₀_card]
    exact hS_spec.2.2.2
  · rw [hstep, colorClass_kempeBatchChange_other φ c₀ i S hjc0 hji]

attribute [local irreducible] maxColorClassCard mostFrequentColor algStep

/-- In every iteration of **Algorithm 1**, `maxColorClassCard` is non-increasing (first sentence of
proof of Lemma 14, line 403). -/
theorem maxColorClassCard_algStep_le {V : Type*} [Finite V] {k : ℕ} (hk : 3 ≤ k)
    {G : SimpleGraph V} {α : ℤ} (hV : 3 ≤ Nat.card V) (hα : -4 ≤ α)
    (hbip : ∀ (U : Set V) (H' : SimpleGraph U),
      H' ≤ G.induce U → H'.Colorable 2 → 3 ≤ U.ncard →
        (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) + α)
    (φ : G.Coloring (Fin k)) :
    maxColorClassCard (algStep α φ) ≤ maxColorClassCard φ := by
  have hk1 : 1 ≤ k := Nat.one_le_of_lt hk
  by_cases hgt : balancedThreshold (Nat.card V) k α < maxColorClassCard φ
  · obtain ⟨i, _, hc0_le, hi_le, hother⟩ := algStep_progress hk hV hα hbip φ hgt
    let c₀ := mostFrequentColor hk1 φ
    have hdelta_pos : 0 < excessDelta (Nat.card V) k α (maxColorClassCard φ) := by
      have h1 := inv_k_le_excessDelta_of_balancedThreshold_lt hV hk hα hgt
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      exact lt_of_lt_of_le (one_div_pos.mpr hk_pos) h1
    rw [← ncard_colorClass_mostFrequentColor hk1 (algStep α φ)]
    set c := mostFrequentColor hk1 (algStep α φ)
    by_cases hc_c0 : c = c₀
    · rw [hc_c0]
      have : ((colorClass (algStep α φ) c₀).ncard : ℝ) ≤ (maxColorClassCard φ : ℝ) := by linarith
      exact_mod_cast this
    · by_cases hc_i : c = i
      · rw [hc_i]
        have : ((colorClass (algStep α φ) i).ncard : ℝ) ≤ (maxColorClassCard φ : ℝ) := by linarith
        exact_mod_cast this
      · rw [hother c hc_c0 hc_i]
        exact ncard_colorClass_le_maxColorClassCard φ c
  · have hbal : IsBalancedColoring φ α :=
      (isBalancedColoring_iff_maxColorClassCard_le hk1 φ α).mpr (not_lt.mp hgt)
    rw [algStep_of_isBalancedColoring hk1 hbal]

/-- Monotonicity of `maxColorClassCard` across `t` iterations of `algStep`. -/
theorem maxColorClassCard_algIter_le {V : Type*} [Finite V] {k : ℕ} (hk : 3 ≤ k)
    {G : SimpleGraph V} {α : ℤ} (hV : 3 ≤ Nat.card V) (hα : -4 ≤ α)
    (hbip : ∀ (U : Set V) (H' : SimpleGraph U),
      H' ≤ G.induce U → H'.Colorable 2 → 3 ≤ U.ncard →
        (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) + α)
    (φ : G.Coloring (Fin k)) {s t : ℕ} (hst : s ≤ t) :
    maxColorClassCard (algIter α t φ) ≤ maxColorClassCard (algIter α s φ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst; clear hst
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, algIter_succ]
    exact le_trans (maxColorClassCard_algStep_le hk hV hα hbip _) ih

/-- The excess parameter $\delta$ is non-increasing under `algStep` (Lemma 14, line 403). -/
theorem excessDelta_algStep_le {V : Type*} [Finite V] {k : ℕ} (hk : 3 ≤ k)
    {G : SimpleGraph V} {α : ℤ} (hV : 3 ≤ Nat.card V) (hα : -4 ≤ α)
    (hbip : ∀ (U : Set V) (H' : SimpleGraph U),
      H' ≤ G.induce U → H'.Colorable 2 → 3 ≤ U.ncard →
        (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) + α)
    (φ : G.Coloring (Fin k)) :
    excessDelta (Nat.card V) k α (maxColorClassCard (algStep α φ)) ≤
      excessDelta (Nat.card V) k α (maxColorClassCard φ) := by
  have hle : (maxColorClassCard (algStep α φ) : ℝ) ≤ (maxColorClassCard φ : ℝ) := by
    exact_mod_cast maxColorClassCard_algStep_le hk hV hα hbip φ
  rw [excessDelta_def, excessDelta_def]; linarith

/-- Monotonicity of `excessDelta` across `t` iterations of `algStep`. -/
theorem excessDelta_algIter_le {V : Type*} [Finite V] {k : ℕ} (hk : 3 ≤ k)
    {G : SimpleGraph V} {α : ℤ} (hV : 3 ≤ Nat.card V) (hα : -4 ≤ α)
    (hbip : ∀ (U : Set V) (H' : SimpleGraph U),
      H' ≤ G.induce U → H'.Colorable 2 → 3 ≤ U.ncard →
        (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) + α)
    (φ : G.Coloring (Fin k)) {s t : ℕ} (hst : s ≤ t) :
    excessDelta (Nat.card V) k α (maxColorClassCard (algIter α t φ)) ≤
      excessDelta (Nat.card V) k α (maxColorClassCard (algIter α s φ)) := by
  have hle : (maxColorClassCard (algIter α t φ) : ℝ) ≤ (maxColorClassCard (algIter α s φ) : ℝ) := by
    exact_mod_cast maxColorClassCard_algIter_le hk hV hα hbip φ hst
  rw [excessDelta_def, excessDelta_def]; linarith

/-- After `k` iterations of `algStep`, if the coloring is still not $\alpha$-balanced, its excess
parameter $\delta$ has contracted by a factor of at most $3/4$:
$\delta(\mathrm{algIter}\,\alpha\,k\,\varphi_0) \le \frac{3}{4}\delta(\varphi_0)$
(second paragraph of proof of Lemma 14, lines 405–410). -/
theorem excessDelta_algIter_k_le_three_fourths {V : Type*} [Finite V] {k : ℕ} (hk : 3 ≤ k)
    {G : SimpleGraph V} {α : ℤ} (hV : 3 ≤ Nat.card V) (hα : -4 ≤ α)
    (hbip : ∀ (U : Set V) (H' : SimpleGraph U),
      H' ≤ G.induce U → H'.Colorable 2 → 3 ≤ U.ncard →
        (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) + α)
    (φ₀ : G.Coloring (Fin k))
    (hgt_k : balancedThreshold (Nat.card V) k α < maxColorClassCard (algIter α k φ₀)) :
    excessDelta (Nat.card V) k α (maxColorClassCard (algIter α k φ₀)) ≤
      3 / 4 * excessDelta (Nat.card V) k α (maxColorClassCard φ₀) := by
  classical
  let n := Nat.card V
  let δ₀ : ℝ := excessDelta n k α (maxColorClassCard φ₀)
  by_contra! hδ_gt
  let B : ℝ := 3 / 4 * δ₀ + (((n : ℝ) + (α : ℝ) + 1) / ((k : ℝ) - 2) + 1)
  let heavy (ψ : G.Coloring (Fin k)) : Finset (Fin k) :=
    Finset.univ.filter (fun c : Fin k ↦ B < ((colorClass ψ c).ncard : ℝ))
  have hk1 : 1 ≤ k := Nat.one_le_of_lt hk
  have hstep_dec : ∀ s ≤ k,
      (heavy (algIter α s φ₀)).card + s ≤ (heavy φ₀).card := by
    intro s
    induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hs_le
      have hs_lt : s < k := by omega
      have ih_s := ih (le_of_lt hs_lt)
      set ψ := algIter α s φ₀
      have hgt_s : balancedThreshold n k α < maxColorClassCard ψ :=
        lt_of_lt_of_le hgt_k (maxColorClassCard_algIter_le hk hV hα hbip φ₀ (le_of_lt hs_lt))
      have hδ_s_gt : 3 / 4 * δ₀ < excessDelta n k α (maxColorClassCard ψ) :=
        lt_of_lt_of_le hδ_gt (excessDelta_algIter_le hk hV hα hbip φ₀ (le_of_lt hs_lt))
      have hδ_s_le : excessDelta n k α (maxColorClassCard ψ) ≤ δ₀ :=
        excessDelta_algIter_le hk hV hα hbip φ₀ (Nat.zero_le s)
      obtain ⟨i, hi_ne, hc0_le, hi_le, hother⟩ := algStep_progress hk hV hα hbip ψ hgt_s
      let c₀ := mostFrequentColor hk1 ψ
      have hc0_heavy : c₀ ∈ heavy ψ := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [ncard_colorClass_mostFrequentColor hk1 ψ]
        have hdef := excessDelta_def n k α (maxColorClassCard ψ)
        dsimp only [B]
        linarith
      have hbound_B :
          (maxColorClassCard ψ : ℝ) - 1 / 4 * excessDelta n k α (maxColorClassCard ψ) ≤ B := by
        have hdef := excessDelta_def n k α (maxColorClassCard ψ)
        dsimp only [B]
        linarith
      have hsub_erase : heavy (algStep α ψ) ⊆ (heavy ψ).erase c₀ := by
        intro c hc
        have hc_gt : B < ((colorClass (algStep α ψ) c).ncard : ℝ) :=
          (Finset.mem_filter.mp hc).2
        have hc_ne_c0 : c ≠ c₀ := by
          rintro rfl
          linarith
        have hc_ne_i : c ≠ i := by
          rintro rfl
          linarith
        rw [Finset.mem_erase]
        refine ⟨hc_ne_c0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rwa [← hother c hc_ne_c0 hc_ne_i]
      have hcard_lt : (heavy (algStep α ψ)).card < (heavy ψ).card := by
        have h1 := Finset.card_le_card hsub_erase
        have h2 := Finset.card_erase_lt_of_mem hc0_heavy
        omega
      have hsucc : algIter α (s + 1) φ₀ = algStep α ψ := algIter_succ α s φ₀
      rw [hsucc]
      omega
  have hk_le := hstep_dec k (le_refl k)
  have hheavy_le_k : (heavy φ₀).card ≤ k :=
    le_trans (Finset.card_le_univ _) (by simp)
  have hheavy_k_zero : (heavy (algIter α k φ₀)).card = 0 := by omega
  have hc0_k_mem : mostFrequentColor hk1 (algIter α k φ₀) ∈ heavy (algIter α k φ₀) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [ncard_colorClass_mostFrequentColor hk1 (algIter α k φ₀)]
    have hdef := excessDelta_def n k α (maxColorClassCard (algIter α k φ₀))
    dsimp only [B]
    linarith
  have hpos : 0 < (heavy (algIter α k φ₀)).card :=
    Finset.card_pos.mpr ⟨_, hc0_k_mem⟩
  omega

/-- After `m * k` iterations of `algStep`, if the coloring is still not $\alpha$-balanced, its
excess parameter satisfies
$\delta(\mathrm{algIter}\,\alpha\,(m k)\,\varphi_0) \le (3/4)^m \delta(\varphi_0)$. -/
theorem excessDelta_algIter_mul_k_le {V : Type*} [Finite V] {k : ℕ} (hk : 3 ≤ k)
    {G : SimpleGraph V} {α : ℤ} (hV : 3 ≤ Nat.card V) (hα : -4 ≤ α)
    (hbip : ∀ (U : Set V) (H' : SimpleGraph U),
      H' ≤ G.induce U → H'.Colorable 2 → 3 ≤ U.ncard →
        (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) + α)
    (φ₀ : G.Coloring (Fin k)) (m : ℕ)
    (hgt : balancedThreshold (Nat.card V) k α < maxColorClassCard (algIter α (m * k) φ₀)) :
    excessDelta (Nat.card V) k α (maxColorClassCard (algIter α (m * k) φ₀)) ≤
      (3 / 4 : ℝ) ^ m * excessDelta (Nat.card V) k α (maxColorClassCard φ₀) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep_iter : algIter α ((m + 1) * k) φ₀ = algIter α k (algIter α (m * k) φ₀) := by
      rw [Nat.add_mul, Nat.one_mul, algIter, algIter, algIter,
        ← Function.iterate_add_apply (algStep α) k (m * k) φ₀, Nat.add_comm]
    have hgt_m : balancedThreshold (Nat.card V) k α < maxColorClassCard (algIter α (m * k) φ₀) :=
      lt_of_lt_of_le hgt (maxColorClassCard_algIter_le hk hV hα hbip φ₀
        (Nat.mul_le_mul_right k (Nat.le_succ m)))
    have h1 : excessDelta (Nat.card V) k α (maxColorClassCard (algIter α ((m + 1) * k) φ₀)) ≤
        3 / 4 * excessDelta (Nat.card V) k α (maxColorClassCard (algIter α (m * k) φ₀)) := by
      rw [hstep_iter]
      exact excessDelta_algIter_k_le_three_fourths hk hV hα hbip (algIter α (m * k) φ₀)
        (hstep_iter ▸ hgt)
    have h2 := ih hgt_m
    calc excessDelta (Nat.card V) k α (maxColorClassCard (algIter α ((m + 1) * k) φ₀))
        ≤ 3 / 4 * excessDelta (Nat.card V) k α (maxColorClassCard (algIter α (m * k) φ₀)) := h1
      _ ≤ 3 / 4 * ((3 / 4 : ℝ) ^ m * excessDelta (Nat.card V) k α (maxColorClassCard φ₀)) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = (3 / 4 : ℝ) ^ (m + 1) * excessDelta (Nat.card V) k α (maxColorClassCard φ₀) := by
          rw [pow_succ']; ring

/-- **Lemma 14** (`\label{lem:num-loops}`): in **Algorithm 1**, at most
`maxAlgLoops (Nat.card V) k = k * ⌈log_{4/3}(n k)⌉₊` loops occur before the coloring is
$\alpha$-balanced. -/
theorem isBalancedColoring_algIter_maxAlgLoops {V : Type*} [Finite V] {k : ℕ} (hk : 3 ≤ k)
    {G : SimpleGraph V} {α : ℤ} (hV : 3 ≤ Nat.card V) (hα : -4 ≤ α)
    (hbip : ∀ (U : Set V) (H' : SimpleGraph U),
      H' ≤ G.induce U → H'.Colorable 2 → 3 ≤ U.ncard →
        (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) + α)
    (φ₀ : G.Coloring (Fin k)) :
    IsBalancedColoring (algIter α (maxAlgLoops (Nat.card V) k) φ₀) α := by
  have hk1 : 1 ≤ k := Nat.one_le_of_lt hk
  rw [isBalancedColoring_iff_maxColorClassCard_le hk1]
  by_contra! hgt
  let n := Nat.card V
  let m := ⌈Real.log ((n : ℝ) * (k : ℝ)) / Real.log (4 / 3)⌉₊
  have hm_eq : maxAlgLoops n k = m * k := by rw [maxAlgLoops_def, mul_comm]
  have hgt' : balancedThreshold n k α < maxColorClassCard (algIter α (m * k) φ₀) := hm_eq ▸ hgt
  have hlow := inv_k_le_excessDelta_of_balancedThreshold_lt hV hk hα hgt'
  have hcontr := excessDelta_algIter_mul_k_le hk hV hα hbip φ₀ m hgt'
  have hhigh : (3 / 4 : ℝ) ^ m * excessDelta n k α (maxColorClassCard φ₀) < 1 / (k : ℝ) :=
    pow_three_fourths_mul_lt_inv_k hV hk
      (excessDelta_lt_card hV hk hα (maxColorClassCard_le_card hk1 φ₀))
  linarith

/-- Existence form of **Lemma 14** (`\label{lem:num-loops}`): there exists an iteration count
$t \le k \cdot \lceil \log_{4/3}(n k) \rceil$ at which **Algorithm 1** terminates with an
$\alpha$-balanced $k$-coloring. -/
theorem exists_le_maxAlgLoops_isBalancedColoring {V : Type*} [Finite V] {k : ℕ} (hk : 3 ≤ k)
    {G : SimpleGraph V} {α : ℤ} (hV : 3 ≤ Nat.card V) (hα : -4 ≤ α)
    (hbip : ∀ (U : Set V) (H' : SimpleGraph U),
      H' ≤ G.induce U → H'.Colorable 2 → 3 ≤ U.ncard →
        (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) + α)
    (φ₀ : G.Coloring (Fin k)) :
    ∃ t ≤ maxAlgLoops (Nat.card V) k, IsBalancedColoring (algIter α t φ₀) α :=
  ⟨maxAlgLoops (Nat.card V) k, le_refl _,
    isBalancedColoring_algIter_maxAlgLoops hk hV hα hbip φ₀⟩

/-! ### Section 4.3: Per-Loop Work Analysis (Lemma 16) and Main Technical Theorem (Theorem 1) -/

/-- A connected component `K` of $H_i$ is a singleton (isolated vertex) if and only if
`compEdgeCard K = 0` (Lemma 16, line 429). -/
theorem ncard_supp_eq_one_iff_compEdgeCard_eq_zero {V C : Type*} [Finite V]
    {G : SimpleGraph V} {φ : G.Coloring C} {c₀ i : C}
    (K : (bicolorSubgraph φ c₀ i).ConnectedComponent) :
    K.supp.ncard = 1 ↔ compEdgeCard K = 0 := by
  classical
  cases nonempty_fintype V
  let _ : Fintype (bicolorSet φ c₀ i) := Fintype.ofFinite _
  constructor
  · intro h1
    have hcard : Nat.card ↥K = 1 := by rwa [← K.ncard_supp]
    have hsub : Subsingleton ↥K := Finite.card_le_one_iff_subsingleton.mp (by omega)
    have hempty : K.toSimpleGraph.edgeSet = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      induction e using Sym2.ind with
      | _ u v =>
        intro hadj
        exact K.toSimpleGraph.ne_of_adj hadj (Subsingleton.elim u v)
    rw [compEdgeCard_def, hempty, Set.ncard_empty]
  · intro h0
    have hle := connected_card_le_ncard_edgeSet_add_one K.connected_toSimpleGraph
    rw [← K.ncard_supp, ← compEdgeCard_def, h0] at hle
    rcases K.nonempty_supp with ⟨x, hx⟩
    have _ : Nonempty ↥K := ⟨⟨x, hx⟩⟩
    have hpos : 0 < K.supp.ncard := by rw [K.ncard_supp]; exact Nat.card_pos
    omega

/-- In any non-isolated connected component `K` of $H_i$ (`1 ≤ compEdgeCard K`), the number of
vertices `K.supp.ncard` is at most `2 * compEdgeCard K` (Lemma 16, line 429). -/
theorem ncard_supp_le_two_mul_compEdgeCard_of_pos {V C : Type*} [Finite V]
    {G : SimpleGraph V} {φ : G.Coloring C} {c₀ i : C}
    (K : (bicolorSubgraph φ c₀ i).ConnectedComponent) (hpos : 1 ≤ compEdgeCard K) :
    K.supp.ncard ≤ 2 * compEdgeCard K := by
  classical
  cases nonempty_fintype V
  let _ : Fintype (bicolorSet φ c₀ i) := Fintype.ofFinite _
  have hne1 : K.supp.ncard ≠ 1 := fun h1 ↦ by
    have h0 := (ncard_supp_eq_one_iff_compEdgeCard_eq_zero K).mp h1; omega
  rcases K.nonempty_supp with ⟨x, hx⟩
  have _ : Nonempty ↥K := ⟨⟨x, hx⟩⟩
  have hpos_supp : 0 < K.supp.ncard := by rw [K.ncard_supp]; exact Nat.card_pos
  have hge2 : 2 ≤ K.supp.ncard := by omega
  have hdeg_pos : ∀ u : ↥K, 1 ≤ K.toSimpleGraph.degree u := by
    intro u
    have hcard_K : 2 ≤ Nat.card ↥K := by rwa [← K.ncard_supp]
    have _ : Nontrivial ↥K := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v, huv⟩ := exists_ne u
    obtain ⟨p⟩ := K.connected_toSimpleGraph.preconnected u v
    cases p with
    | nil => exact (huv rfl).elim
    | @cons _ w _ hadj _ =>
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset K.toSimpleGraph u w).mpr hadj⟩
  have hsum_deg : ∑ u : ↥K, K.toSimpleGraph.degree u = 2 * compEdgeCard K := by
    rw [K.toSimpleGraph.sum_degrees_eq_twice_card_edges, compEdgeCard_def,
      ← K.toSimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hle_sum : K.supp.ncard ≤ ∑ u : ↥K, K.toSimpleGraph.degree u := by
    rw [K.ncard_supp, Nat.card_eq_fintype_card, ← Finset.card_univ]
    calc (Finset.univ : Finset ↥K).card = ∑ _u : ↥K, 1 := by simp
      _ ≤ ∑ u : ↥K, K.toSimpleGraph.degree u := Finset.sum_le_sum fun u _ ↦ hdeg_pos u
  omega

/-- **Lemma 16** non-isolated vertex bound (`\label{lem:loop-time}`, line 429): in $H_i$, the total
number of vertices belonging to non-isolated connected components (`1 ≤ compEdgeCard K`) is at most
$2 |E(H_i)|$. -/
theorem sum_nonIsolated_supp_le_two_mul_edgeCard {V C : Type*} [Finite V]
    {G : SimpleGraph V} (φ : G.Coloring C) (c₀ i : C)
    [Fintype (bicolorSubgraph φ c₀ i).ConnectedComponent]
    [DecidablePred (fun K : (bicolorSubgraph φ c₀ i).ConnectedComponent ↦ 1 ≤ compEdgeCard K)] :
    (∑ K ∈ Finset.univ.filter
      (fun K : (bicolorSubgraph φ c₀ i).ConnectedComponent ↦ 1 ≤ compEdgeCard K),
        K.supp.ncard) ≤
      2 * (bicolorSubgraph φ c₀ i).edgeSet.ncard := by
  calc _ ≤ ∑ K ∈ Finset.univ.filter
          (fun K : (bicolorSubgraph φ c₀ i).ConnectedComponent ↦ 1 ≤ compEdgeCard K),
            2 * compEdgeCard K :=
          Finset.sum_le_sum fun K hK ↦
            ncard_supp_le_two_mul_compEdgeCard_of_pos K (Finset.mem_filter.mp hK).2
    _ ≤ ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent, 2 * compEdgeCard K :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = 2 * (bicolorSubgraph φ c₀ i).edgeSet.ncard := by
          rw [← Finset.mul_sum]; congr 1; simp_rw [compEdgeCard_def]
          exact (bicolorSubgraph φ c₀ i).sum_connectedComponent_ncard_edgeSet

/-- **Lemma 16** isolated-component penalty formula (`\label{lem:loop-time}`, line 429):
for an isolated component `K` (`compEdgeCard K = 0`) of $H_i$ ($i \ne c_0$),
$\max(b_{i,K} - a_{i,K}, -1)$ equals $b_{i,K} - a_{i,K} \in \{-1, 1\}$. -/
theorem max_sub_eq_sub_of_compEdgeCard_eq_zero {V C : Type*} [Finite V]
    {G : SimpleGraph V} {φ : G.Coloring C} {c₀ i : C} (hi : i ≠ c₀)
    (K : (bicolorSubgraph φ c₀ i).ConnectedComponent) (h0 : compEdgeCard K = 0) :
    max ((compColorOtherCard K : ℤ) - (compColorOneCard K : ℤ)) (-1) =
      (compColorOtherCard K : ℤ) - (compColorOneCard K : ℤ) := by
  have h1 : K.supp.ncard = 1 := (ncard_supp_eq_one_iff_compEdgeCard_eq_zero K).mpr h0
  rw [ncard_supp_eq_compColorOneCard_add_compColorOtherCard hi K] at h1
  omega

/-- **Lemma 16** DFS penalty-sum decomposition (`\label{lem:loop-time}`, line 429):
the penalty sum $\sum_{j=1}^{q_i} \max(b_{i,j} - a_{i,j}, -1)$ decomposes into the sum over
non-isolated components (`1 ≤ compEdgeCard K`) plus the difference of isolated vertex counts in
$V_i$ and $V_{c_0}$. -/
theorem sum_penalty_eq_sum_nonIsolated_add_isolated {V C : Type*} [Finite V]
    {G : SimpleGraph V} (φ : G.Coloring C) {c₀ i : C} (hi : i ≠ c₀)
    [Fintype (bicolorSubgraph φ c₀ i).ConnectedComponent]
    [DecidablePred (fun K : (bicolorSubgraph φ c₀ i).ConnectedComponent ↦ 1 ≤ compEdgeCard K)] :
    (∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
      max ((compColorOtherCard K : ℤ) - (compColorOneCard K : ℤ)) (-1)) =
      (∑ K ∈ Finset.univ.filter
        (fun K : (bicolorSubgraph φ c₀ i).ConnectedComponent ↦ 1 ≤ compEdgeCard K),
          max ((compColorOtherCard K : ℤ) - (compColorOneCard K : ℤ)) (-1)) +
        (∑ K ∈ Finset.univ.filter
          (fun K : (bicolorSubgraph φ c₀ i).ConnectedComponent ↦ ¬ 1 ≤ compEdgeCard K),
            ((compColorOtherCard K : ℤ) - (compColorOneCard K : ℤ))) := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun K : (bicolorSubgraph φ c₀ i).ConnectedComponent ↦ 1 ≤ compEdgeCard K)]
  congr 1
  refine Finset.sum_congr rfl fun K hK ↦
    max_sub_eq_sub_of_compEdgeCard_eq_zero hi K (by have := (Finset.mem_filter.mp hK).2; omega)

/-- **Lemma 16** isolated-vertex $O(1)$ counting formula (`\label{lem:loop-time}`, line 429):
the isolated-component difference sum equals the difference of unvisited vertex counts in
$V_i$ and $V_{c_0}$, i.e., $(|V_i| - \sum_{\text{non-iso}} b_{i,K}) -
(|V_{c_0}| - \sum_{\text{non-iso}} a_{i,K})$. -/
theorem sum_isolated_diff_eq_sub_nonIsolated {V C : Type*} [Finite V]
    {G : SimpleGraph V} (φ : G.Coloring C) (c₀ i : C)
    [Fintype (bicolorSubgraph φ c₀ i).ConnectedComponent]
    [DecidablePred (fun K : (bicolorSubgraph φ c₀ i).ConnectedComponent ↦ 1 ≤ compEdgeCard K)] :
    (∑ K ∈ Finset.univ.filter
      (fun K : (bicolorSubgraph φ c₀ i).ConnectedComponent ↦ ¬ 1 ≤ compEdgeCard K),
        ((compColorOtherCard K : ℤ) - (compColorOneCard K : ℤ))) =
      (((colorClass φ i).ncard : ℤ) - ∑ K ∈ Finset.univ.filter
        (fun K : (bicolorSubgraph φ c₀ i).ConnectedComponent ↦ 1 ≤ compEdgeCard K),
          (compColorOtherCard K : ℤ)) -
      (((colorClass φ c₀).ncard : ℤ) - ∑ K ∈ Finset.univ.filter
        (fun K : (bicolorSubgraph φ c₀ i).ConnectedComponent ↦ 1 ≤ compEdgeCard K),
          (compColorOneCard K : ℤ)) := by
  have hc1 : (∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent, (compColorOneCard K : ℤ)) =
      ((colorClass φ c₀).ncard : ℤ) := by rw [← Nat.cast_sum, sum_compColorOneCard]
  have hc2 : (∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent, (compColorOtherCard K : ℤ)) =
      ((colorClass φ i).ncard : ℤ) := by rw [← Nat.cast_sum, sum_compColorOtherCard]
  have h1 := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun K : (bicolorSubgraph φ c₀ i).ConnectedComponent ↦ 1 ≤ compEdgeCard K)
    (f := fun K ↦ (compColorOneCard K : ℤ))).trans hc1
  have h2 := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun K : (bicolorSubgraph φ c₀ i).ConnectedComponent ↦ 1 ≤ compEdgeCard K)
    (f := fun K ↦ (compColorOtherCard K : ℤ))).trans hc2
  rw [Finset.sum_sub_distrib]; linarith

/-- **Lemma 16** linear per-loop work bound (`\label{lem:loop-time}`, lines 425–432):
in each loop of **Algorithm 1**, the total number of non-isolated component vertices visited across
all $i \ne c_0$ is at most $2 |E(H)| \le 4n + 2\alpha$, and together with $|V(G)| = n$ and
$|E(G)| \le 4n + 2\alpha$ (Lemma 15), the combined vertex and edge work is bounded by
$9n + 4\alpha$. -/
theorem loopWork_le_linear {V : Type*} [Finite V] {k : ℕ}
    {G : SimpleGraph V} (φ : G.Coloring (Fin k)) (c₀ : Fin k) {α : ℤ}
    [∀ i : Fin k, Fintype (bicolorSubgraph φ c₀ i).ConnectedComponent]
    [∀ i : Fin k,
      DecidablePred (fun K : (bicolorSubgraph φ c₀ i).ConnectedComponent ↦ 1 ≤ compEdgeCard K)]
    (hV : 3 ≤ Nat.card V) (hα : -4 ≤ α) (hv1 : 2 ≤ (colorClass φ c₀).ncard)
    (hbip : ∀ (U : Set V) (H' : SimpleGraph U),
      H' ≤ G.induce U → H'.Colorable 2 → 3 ≤ U.ncard →
        (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) + α) :
    ((∑ i ∈ Finset.univ.erase c₀, ∑ K ∈ Finset.univ.filter
        (fun K : (bicolorSubgraph φ c₀ i).ConnectedComponent ↦ 1 ≤ compEdgeCard K),
          K.supp.ncard : ℕ) : ℤ) ≤ 4 * (Nat.card V : ℤ) + 2 * α ∧
      (Nat.card V : ℤ) + (G.edgeSet.ncard : ℤ) +
        ((∑ i ∈ Finset.univ.erase c₀, ∑ K ∈ Finset.univ.filter
            (fun K : (bicolorSubgraph φ c₀ i).ConnectedComponent ↦ 1 ≤ compEdgeCard K),
              K.supp.ncard : ℕ) : ℤ) ≤ 9 * (Nat.card V : ℤ) + 4 * α := by
  have h1 : (∑ i ∈ Finset.univ.erase c₀, ∑ K ∈ Finset.univ.filter
        (fun K : (bicolorSubgraph φ c₀ i).ConnectedComponent ↦ 1 ≤ compEdgeCard K),
          K.supp.ncard) ≤ 2 * (bicolorUnionGraph φ c₀).edgeSet.ncard := by
    calc _ ≤ ∑ i ∈ Finset.univ.erase c₀, 2 * (bicolorSubgraph φ c₀ i).edgeSet.ncard :=
            Finset.sum_le_sum fun i _ ↦ sum_nonIsolated_supp_le_two_mul_edgeCard φ c₀ i
      _ = 2 * (bicolorUnionGraph φ c₀).edgeSet.ncard := by
            rw [← Finset.mul_sum, sum_ncard_edgeSet_bicolorSubgraph φ c₀]
  have h4 := ncard_edgeSet_bicolorUnionGraph_le_sub_sum_vertexPenalty φ c₀ hα hv1 hbip
  have hG_le := ncard_edgeSet_le_four_mul_card_add_two_mul G hV hbip
  omega

/-- **Lemma 16** linear per-loop work bound under the while-loop guard
`balancedThreshold (Nat.card V) k α < (colorClass φ c₀).ncard`, using `hk : 3 ≤ k` via
`two_le_of_balancedThreshold_lt` to discharge `2 ≤ (colorClass φ c₀).ncard`. -/
theorem loopWork_le_linear_of_balancedThreshold_lt {V : Type*} [Finite V] {k : ℕ} (hk : 3 ≤ k)
    {G : SimpleGraph V} (φ : G.Coloring (Fin k)) (c₀ : Fin k) {α : ℤ}
    [∀ i : Fin k, Fintype (bicolorSubgraph φ c₀ i).ConnectedComponent]
    [∀ i : Fin k,
      DecidablePred (fun K : (bicolorSubgraph φ c₀ i).ConnectedComponent ↦ 1 ≤ compEdgeCard K)]
    (hV : 3 ≤ Nat.card V) (hα : -4 ≤ α)
    (hgt : balancedThreshold (Nat.card V) k α < (colorClass φ c₀).ncard)
    (hbip : ∀ (U : Set V) (H' : SimpleGraph U),
      H' ≤ G.induce U → H'.Colorable 2 → 3 ≤ U.ncard →
        (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) + α) :
    ((∑ i ∈ Finset.univ.erase c₀, ∑ K ∈ Finset.univ.filter
        (fun K : (bicolorSubgraph φ c₀ i).ConnectedComponent ↦ 1 ≤ compEdgeCard K),
          K.supp.ncard : ℕ) : ℤ) ≤ 4 * (Nat.card V : ℤ) + 2 * α ∧
      (Nat.card V : ℤ) + (G.edgeSet.ncard : ℤ) +
        ((∑ i ∈ Finset.univ.erase c₀, ∑ K ∈ Finset.univ.filter
            (fun K : (bicolorSubgraph φ c₀ i).ConnectedComponent ↦ 1 ≤ compEdgeCard K),
              K.supp.ncard : ℕ) : ℤ) ≤ 9 * (Nat.card V : ℤ) + 4 * α :=
  loopWork_le_linear φ c₀ hV hα (two_le_of_balancedThreshold_lt hV hk hα hgt) hbip

/-- For $3 \le k \le n$, `maxAlgLoops n k ≤ k * ⌈2 * log n / log (4 / 3)⌉₊`, justifying the
$O(k \log n)$ loop bound in the proof of **Theorem 1** (`\label{thm:main}`, line 435). -/
theorem maxAlgLoops_le_of_le_card {n k : ℕ} (hn : 3 ≤ n) (hk : 3 ≤ k) (hkn : k ≤ n) :
    maxAlgLoops n k ≤ k * ⌈2 * Real.log (n : ℝ) / Real.log (4 / 3)⌉₊ := by
  rw [maxAlgLoops_def]
  refine Nat.mul_le_mul_left k (Nat.ceil_mono ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (by decide) hn)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (by decide) hk)
  have hkn' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hlog_le : Real.log ((n : ℝ) * (k : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
    calc Real.log ((n : ℝ) * (k : ℝ))
        ≤ Real.log ((n : ℝ) * (n : ℝ)) :=
          Real.log_le_log (mul_pos hn_pos hk_pos) (mul_le_mul_of_nonneg_left hkn' hn_pos.le)
      _ = Real.log (n : ℝ) + Real.log (n : ℝ) := Real.log_mul hn_pos.ne' hn_pos.ne'
      _ = 2 * Real.log (n : ℝ) := by ring
  exact div_le_div_of_nonneg_right hlog_le (Real.log_pos (by norm_num)).le

/-- Trivial $k > n$ case in the proof of **Theorem 1** (`\label{thm:main}`, line 435): when
`Nat.card V < k`, assigning distinct colors gives an injective $\alpha$-balanced $k$-coloring
with every color class of size at most $1$. -/
theorem exists_isBalancedColoring_of_card_lt {V : Type*} [Finite V] {k : ℕ}
    (G : SimpleGraph V) {α : ℤ} (hV : 3 ≤ Nat.card V) (hk : Nat.card V < k) (hα : -4 ≤ α) :
    ∃ φ : G.Coloring (Fin k),
      Function.Injective φ ∧ (∀ c : Fin k, (colorClass φ c).ncard ≤ 1) ∧
        IsBalancedColoring φ α := by
  classical
  cases nonempty_fintype V
  let e := Finite.equivFin V
  let f : V → Fin k := fun v ↦ ⟨(e v).1, lt_trans (e v).2 hk⟩
  have hf_inj : Function.Injective f :=
    fun _ _ h ↦ e.injective (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
  let φ : G.Coloring (Fin k) :=
    Coloring.mk f (fun hadj hEq ↦ G.ne_of_adj hadj (hf_inj hEq))
  have hle1 : ∀ c : Fin k, (colorClass φ c).ncard ≤ 1 := fun c ↦ by
    rw [Set.ncard_eq_toFinset_card']
    refine Finset.card_le_one.mpr fun u hu v hv ↦ hf_inj ?_
    exact (mem_colorClass_iff.mp (Set.mem_toFinset.mp hu)).trans
      (mem_colorClass_iff.mp (Set.mem_toFinset.mp hv)).symm
  exact ⟨φ, hf_inj, hle1, fun c ↦ le_trans (hle1 c) (one_le_balancedThreshold hV (by omega) hα)⟩

/-- **Theorem 1** (`\label{thm:main}`, main technical theorem):
Let $\alpha \ge -4$ and $k \ge 3$. Let $G$ be a simple graph on $n \ge 3$ vertices such that for
every bipartite subgraph $H'$ on a vertex subset $U$ with $|U| \ge 3$,
$|E(H')| \le 2 |U| + \alpha$ holds. Given a $k$-coloring
$\varphi_0 : G.\mathrm{Coloring}\, (\mathrm{Fin}\, k)$, **Algorithm 1** (`algIter`) terminates in
at most `maxAlgLoops n k = k * ⌈log_{4/3}(n k)⌉₊` loops (each with linear $O(n)$ vertex/edge work)
and produces a $k$-coloring $\varphi$ of $G$ in which every color is used on at most
$\left\lceil \frac{n + \alpha + 2}{k - 2} \right\rceil$ vertices. -/
theorem main_technical_theorem {V : Type*} [Finite V] {k : ℕ} (hk : 3 ≤ k)
    (G : SimpleGraph V) {α : ℤ} (hV : 3 ≤ Nat.card V) (hα : -4 ≤ α)
    (hbip : ∀ (U : Set V) (H' : SimpleGraph U),
      H' ≤ G.induce U → H'.Colorable 2 → 3 ≤ U.ncard →
        (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) + α)
    (φ₀ : G.Coloring (Fin k)) :
    IsBalancedColoring (algIter α (maxAlgLoops (Nat.card V) k) φ₀) α ∧
      (∀ c : Fin k,
        (colorClass (algIter α (maxAlgLoops (Nat.card V) k) φ₀) c).ncard ≤
          ⌈((Nat.card V : ℝ) + (α : ℝ) + 2) / ((k : ℝ) - 2)⌉₊) ∧
      (G.edgeSet.ncard : ℤ) ≤ 4 * (Nat.card V : ℤ) + 2 * α := by
  have hbal := isBalancedColoring_algIter_maxAlgLoops hk hV hα hbip φ₀
  refine ⟨hbal, fun c ↦ ?_, ncard_edgeSet_le_four_mul_card_add_two_mul G hV hbip⟩
  rw [← balancedThreshold_def]
  exact hbal c

/-- Non-vacuity witness for **Theorem 1** (`main_technical_theorem`) and `IsBalancedColoring`:
the complete graph $K_3$ on `Fin 3` ($3$ edges) satisfies all hypotheses of `main_technical_theorem`
with $k = 4$ and $\alpha = -4$ under standard Lean axioms. -/
theorem exists_nontrivial_main_technical_theorem_witness :
    ∃ (G : SimpleGraph (Fin 3)) (φ₀ : G.Coloring (Fin 4)),
      G.edgeSet.ncard = 3 ∧
      (∀ (U : Set (Fin 3)) (H' : SimpleGraph U),
        H' ≤ G.induce U → H'.Colorable 2 → 3 ≤ U.ncard →
          (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) + (-4)) ∧
      IsBalancedColoring (algIter (-4) (maxAlgLoops (Nat.card (Fin 3)) 4) φ₀) (-4) := by
  classical
  let G : SimpleGraph (Fin 3) := ⊤
  let φ₀ : G.Coloring (Fin 4) := Coloring.mk (fun v : Fin 3 ↦ ⟨v.1, by omega⟩)
    (fun hadj hEq ↦ hadj (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) hEq)))
  have hV : 3 ≤ Nat.card (Fin 3) := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  have hbip : ∀ (U : Set (Fin 3)) (H' : SimpleGraph U),
      H' ≤ G.induce U → H'.Colorable 2 → 3 ≤ U.ncard →
        (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) + (-4) := by
    intro U H' _ ⟨c⟩ hU
    let _ : Fintype U := Fintype.ofFinite U
    have hU_le : U.ncard ≤ 3 := (Set.ncard_le_ncard (Set.subset_univ U)).trans
      (le_of_eq (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]))
    have hcard : Fintype.card U = 3 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; omega
    obtain ⟨u, _, v, _, huv, hc_eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (f := fun x : U ↦ c x) (s := Finset.univ) (t := (Finset.univ : Finset (Fin 2)))
      (by rw [Finset.card_univ, Finset.card_univ, Fintype.card_fin, hcard]; decide)
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
    have hsub : H'.edgeFinset ⊆ (⊤ : SimpleGraph U).edgeFinset.erase s(u, v) := by
      intro e he
      refine Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, mem_edgeFinset.mpr ?_⟩
      · have hadj : H'.Adj u v := by simpa [hEq] using mem_edgeFinset.mp he
        exact c.valid hadj hc_eq
      · induction e using Sym2.ind with
        | _ a b =>
          have hadj : H'.Adj a b := by simpa using mem_edgeFinset.mp he
          simpa using H'.ne_of_adj hadj
    have hmem : s(u, v) ∈ (⊤ : SimpleGraph U).edgeFinset := by
      simpa [mem_edgeFinset] using huv
    have htop : (⊤ : SimpleGraph U).edgeFinset.card = 3 := by
      rw [card_edgeFinset_top_eq_card_choose_two, hcard]; decide
    have hedge : H'.edgeSet.ncard ≤ 2 := by
      rw [← H'.coe_edgeFinset, Set.ncard_coe_finset]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmem, htop] at hle; omega
    omega
  have hE : G.edgeSet.ncard = 3 := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]; dsimp only [G]
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide
  exact ⟨G, φ₀, hE, hbip,
    (main_technical_theorem (by decide : 3 ≤ 4) G hV (le_refl (-4)) hbip φ₀).1⟩

end Papers.arxiv_2607_13025

end
