module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Trung Kim Nguyen, Tuyen Van Kieu, Khanh
   Van To, "SAT Encodings for Bandwidth Coloring: A Systematic Design Study", arXiv:2602.08423,
   https://arxiv.org/abs/2602.08423. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.ExactlyOne
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2602_08423.Defs
public import Papers.arxiv_2602_08423.OrderEncodings
import Mathlib.Data.List.Range

/-!
# Block SAT Encodings (`X` and `Xa`) for the Bandwidth Coloring Problem

This module formalizes Section 4.5 (`main.tex:441-585`) of Nguyen, Kieu, and To, *SAT Encodings
for Bandwidth Coloring: A Systematic Design Study* (`arXiv:2602.08423`), including the staircase
block structure (`fig:block-structure`), fixed-width and vary-width block strategies, range-sum
decompositions (Cases 1–3, Eqs. (16)–(19)), sliding-window distance constraints (Eq. (15)), and
both subtraction encodings (`X` without auxiliary variables and `Xa` with reused auxiliary
variables).

## Main definitions

* `Papers.arxiv_2602_08423.fixedWidth`, `varyWidth`: fixed-width (`w`) and vary-width
  (`w_u = max_{e ∋ u} d(e)`) block-width strategies.
* `Papers.arxiv_2602_08423.numBlocks`, `blockStart`, `blockEnd`, `blockOf`: block partition of
  `[1, k]` into contiguous blocks of width at most `w`.
* `Papers.arxiv_2602_08423.VarBlockX`, `VarBlockXa`: Boolean variable types for `X` and `Xa`.
* `Papers.arxiv_2602_08423.staircaseClauses`: staircase backward/bidirectional/forward range
  chains paired with block-level `Cslib.Logic.PL.CNF.exactlyOne`.
* `Papers.arxiv_2602_08423.rangeDecomp`: decomposition of a subinterval `[a, b] ⊆ [1, k]` into
  single block variables and nested subtractions (Cases 1–3).
* `Papers.arxiv_2602_08423.encodeX`, `encodeXa`: full CNF encodings `X` and `Xa`.

## Main results

* `eq_block_dist_iff`, `eq_block_dist_clamped_iff`, `eq_block_dist_unclamped_counterexample`:
  exact equivalence of Eq. (15) for `d ≤ k`, clamped equivalence for all `d ≥ 1`, and a
  counterexample for unclamped `d > k`.
* `xaSubClauses_eval_iff`, `xaSubClauses_unconstrained_counterexample`: exact logical
  characterization of the four `Xa` subtraction clauses (`main.tex:578-581`).
* `encodeX_satisfiable_iff`, `encodeXa_satisfiable_iff`: soundness and completeness of both block
  encodings for arbitrary finite graphs, positive edge weights, and valid width strategies.
-/

public section

namespace Papers.arxiv_2602_08423

open Cslib.Logic.PL

/-! ### Block Partition and Width Strategies (`main.tex:449-455`) -/

/-- Fixed-width block strategy: every vertex uses the same block width `w` (default `w = 8`). -/
@[expose] def fixedWidth {V : Type*} (w : ℕ) : V → ℕ :=
  fun _ ↦ w

/-- `fixedWidth w` is at least `1` whenever `1 ≤ w`. -/
theorem one_le_fixedWidth {V : Type*} {w : ℕ} (hw : 1 ≤ w) (u : V) :
    1 ≤ fixedWidth w u :=
  hw

/-- Vary-width block strategy (`main.tex:453`): vertex `u` uses width
`max 1 (max_{e ∈ incidence(u)} d(e))`, guarding isolated vertices with width `1`. -/
def varyWidth {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → ℕ) (u : V) : ℕ :=
  max 1 ((G.incidenceFinset u).sup d)

/-- `varyWidth` is always at least `1`. -/
theorem one_le_varyWidth {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : Sym2 V → ℕ) (u : V) :
    1 ≤ varyWidth G d u :=
  le_max_left _ _

/-- Every incident edge weight is bounded by `varyWidth G d u`. -/
theorem weight_le_varyWidth {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : Sym2 V → ℕ} {u v : V} (huv : G.Adj u v) :
    d s(u, v) ≤ varyWidth G d u := by
  have hmem : s(u, v) ∈ G.incidenceFinset u := by
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨(G.mem_edgeSet).2 huv, Sym2.mem_mk_left u v⟩
  exact (Finset.le_sup (f := d) hmem).trans (le_max_right _ _)

/-- Number of blocks `⌈k / w⌉` needed to cover `[1, k]` with blocks of width `w ≥ 1`. -/
@[expose] def numBlocks (k w : ℕ) : ℕ :=
  (k + w - 1) / w

/-- 1-indexed start position `s(B_r)` of 0-indexed block `r`. -/
@[expose] def blockStart (w r : ℕ) : ℕ :=
  r * w + 1

/-- 1-indexed end position `e(B_r)` of 0-indexed block `r` inside `[1, k]`. -/
@[expose] def blockEnd (k w r : ℕ) : ℕ :=
  min ((r + 1) * w) k

/-- 0-indexed block containing 1-indexed color `i`. -/
@[expose] def blockOf (w i : ℕ) : ℕ :=
  (i - 1) / w

private lemma numBlocks_pos {k w : ℕ} (hk : 1 ≤ k) (hw : 1 ≤ w) : 1 ≤ numBlocks k w := by
  unfold numBlocks
  exact Nat.div_pos (by omega) hw

private lemma blockStart_le_blockEnd {k w r : ℕ} (hw : 1 ≤ w) (hr : r < numBlocks k w) :
    blockStart w r ≤ blockEnd k w r := by
  unfold blockStart blockEnd numBlocks at *
  have h1 : r * w + 1 ≤ (r + 1) * w := by rw [Nat.add_mul, one_mul]; omega
  have h2 : r * w < k := by
    have hlt : r + 1 ≤ (k + w - 1) / w := hr
    have hmul : (r + 1) * w ≤ k + w - 1 := by
      calc (r + 1) * w ≤ ((k + w - 1) / w) * w := Nat.mul_le_mul_right w hlt
        _ ≤ k + w - 1 := Nat.div_mul_le_self _ _
    rw [Nat.add_mul, one_mul] at hmul
    omega
  omega

private lemma blockEnd_le_k (k w r : ℕ) : blockEnd k w r ≤ k :=
  Nat.min_le_right _ _

private lemma one_le_blockStart (w r : ℕ) : 1 ≤ blockStart w r := by
  unfold blockStart; omega

private lemma blockOf_lt_numBlocks {k w i : ℕ} (hw : 1 ≤ w) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    blockOf w i < numBlocks k w := by
  unfold blockOf numBlocks
  have h1 : i - 1 + w ≤ k + w - 1 := by omega
  have hdiv : (i - 1) / w + 1 = (i - 1 + w) / w := by
    rw [Nat.add_div_right (i - 1) hw]
  have hle : (i - 1 + w) / w ≤ (k + w - 1) / w := Nat.div_le_div_right h1
  omega

private lemma blockStart_blockOf_le {w i : ℕ} (hi1 : 1 ≤ i) :
    blockStart w (blockOf w i) ≤ i := by
  unfold blockStart blockOf
  have := Nat.div_mul_le_self (i - 1) w
  omega

private lemma le_blockEnd_blockOf {k w i : ℕ} (hw : 1 ≤ w) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    i ≤ blockEnd k w (blockOf w i) := by
  unfold blockEnd blockOf
  have hlt : i - 1 < ((i - 1) / w + 1) * w := by
    have hmod := Nat.div_add_mod (i - 1) w
    have hrem := Nat.mod_lt (i - 1) hw
    rw [Nat.add_mul, one_mul, Nat.mul_comm]
    omega
  omega

private lemma blockOf_eq_of_mem_block {k w r i : ℕ} (hw : 1 ≤ w)
    (h1 : blockStart w r ≤ i) (h2 : i ≤ blockEnd k w r) :
    blockOf w i = r := by
  unfold blockStart blockEnd blockOf at *
  have hlt : i - 1 < (r + 1) * w := by
    have : i ≤ (r + 1) * w := h2.trans (Nat.min_le_left _ _)
    omega
  have hge : r * w ≤ i - 1 := by omega
  have hlo : r ≤ (i - 1) / w := by
    rw [Nat.le_div_iff_mul_le hw]
    exact hge
  have hhi : (i - 1) / w < r + 1 := by
    rw [Nat.div_lt_iff_lt_mul hw]
    exact hlt
  omega

private lemma blockEnd_eq_mul_of_lt {k w r : ℕ} (hw : 1 ≤ w) (hr : r + 1 < numBlocks k w) :
    blockEnd k w r = (r + 1) * w := by
  unfold blockEnd numBlocks at *
  have h1 : r + 2 ≤ (k + w - 1) / w := hr
  have hmul : (r + 2) * w ≤ k + w - 1 :=
    (Nat.mul_le_mul_right w h1).trans (Nat.div_mul_le_self _ _)
  have h2 : (r + 2) * w = (r + 1) * w + w := by
    rw [show r + 2 = (r + 1) + 1 by omega, Nat.add_mul, one_mul]
  omega

private lemma blockEnd_succ_eq_blockStart {k w r : ℕ} (hw : 1 ≤ w)
    (hr : r + 1 < numBlocks k w) :
    blockEnd k w r + 1 = blockStart w (r + 1) := by
  rw [blockEnd_eq_mul_of_lt hw hr, blockStart]

private lemma blockEnd_last {k w : ℕ} (hk : 1 ≤ k) (hw : 1 ≤ w) :
    blockEnd k w (numBlocks k w - 1) = k := by
  unfold blockEnd numBlocks
  have hpos : 1 ≤ (k + w - 1) / w := Nat.div_pos (by omega) hw
  have hsub : (k + w - 1) / w - 1 + 1 = (k + w - 1) / w := by omega
  rw [hsub]
  have hmod := Nat.div_add_mod (k + w - 1) w
  have hrem := Nat.mod_lt (k + w - 1) hw
  rw [Nat.mul_comm] at hmod
  omega

/-! ### Sliding-Window Distance Constraint Equivalence (Eq. (15), `main.tex:517-524`) -/

/-- Exact Eq. (15) (`eq:block-dist`, `main.tex:520-523`) for `1 ≤ d ≤ k`: `|a - b| ≥ d` holds iff no
window `[c, c + d - 1]` with `c ∈ [1, k - d + 1]` contains both `a` and `b`. -/
theorem eq_block_dist_iff {k d a b : ℕ} (ha1 : 1 ≤ a) (hak : a ≤ k)
    (hb1 : 1 ≤ b) (hbk : b ≤ k) (hd1 : 1 ≤ d) (hdk : d ≤ k) :
    d ≤ Nat.dist a b ↔
      ∀ c : ℕ, 1 ≤ c → c ≤ k - d + 1 →
        ¬(c ≤ a ∧ a ≤ c + d - 1 ∧ c ≤ b ∧ b ≤ c + d - 1) := by
  constructor
  · intro hdist c _ _ ⟨hca, hac, hcb, hbc⟩
    rw [Nat.dist] at hdist
    omega
  · intro hwin
    by_contra hlt
    push Not at hlt
    rw [Nat.dist] at hlt
    let m := min a b
    let c := min m (k - d + 1)
    have hc1 : 1 ≤ c := by omega
    have hck : c ≤ k - d + 1 := Nat.min_le_right _ _
    exact hwin c hc1 hck ⟨by omega, by omega, by omega, by omega⟩

/-- Clamped Eq. (15) valid for ALL `d ≥ 1` and `k ≥ 1` (including `d > k`, where the single window
`[1, k]` forbids all pairs `(a, b)` in `[1, k]`). -/
theorem eq_block_dist_clamped_iff {k d a b : ℕ} (ha1 : 1 ≤ a) (hak : a ≤ k)
    (hb1 : 1 ≤ b) (hbk : b ≤ k) (hd1 : 1 ≤ d) :
    d ≤ Nat.dist a b ↔
      ∀ c : ℕ, 1 ≤ c → c ≤ max 1 (k - d + 1) →
        ¬(c ≤ a ∧ a ≤ min k (c + d - 1) ∧ c ≤ b ∧ b ≤ min k (c + d - 1)) := by
  by_cases hdk : d ≤ k
  · rw [eq_block_dist_iff ha1 hak hb1 hbk hd1 hdk]
    have hmax : max 1 (k - d + 1) = k - d + 1 := by omega
    rw [hmax]
    refine forall₃_congr fun c hc1 hck ↦ ?_
    have hmin : min k (c + d - 1) = c + d - 1 := by omega
    rw [hmin]
  · constructor
    · intro hdist
      rw [Nat.dist] at hdist
      omega
    · intro hwin
      exfalso
      have hc : 1 ≤ max 1 (k - d + 1) := le_max_left _ _
      have hmin : min k (1 + d - 1) = k := by omega
      exact hwin 1 le_rfl hc ⟨ha1, by omega, hb1, by omega⟩

/-- Counterexample showing that the literal unclamped offset range `c ∈ [1, k - d + 1]` in Eq. (15)
(`main.tex:523`) becomes empty when `d > k`: for `k = 1, d = 2, a = b = 1`, the unclamped
constraint holds vacuously even though `|a - b| = 0 < 2`. -/
theorem eq_block_dist_unclamped_counterexample :
    ∃ k d a b : ℕ, 1 ≤ k ∧ 1 ≤ d ∧ 1 ≤ a ∧ a ≤ k ∧ 1 ≤ b ∧ b ≤ k ∧
      (∀ c : ℤ, 1 ≤ c → c ≤ (k : ℤ) - d + 1 →
        ¬(c ≤ a ∧ (a : ℤ) ≤ c + d - 1 ∧ c ≤ b ∧ (b : ℤ) ≤ c + d - 1)) ∧
      ¬(d ≤ Nat.dist a b) := by
  refine ⟨1, 2, 1, 1, le_rfl, by omega, le_rfl, le_rfl, le_rfl, le_rfl, ?_, by decide⟩
  intro c hc1 hck
  omega

/-! ### Variable Types and Staircase Chains (`fig:block-structure`, `main.tex:456-514`) -/

/-- Propositional variables for the direct block encoding `X`: assignment variables `x_{u, j}`
and staircase range variables `R_{u, a, b}`. -/
inductive VarBlockX (V : Type*) : Type _
  | x (u : V) (j : ℕ)
  | range (u : V) (a b : ℕ)
  deriving DecidableEq

/-- Propositional variables for the auxiliary-variable block encoding `Xa`: extends `VarBlockX`
with reused subtraction variables `S_{u, a, b, a', b'}` representing `R_{u, a, b} - R_{u, a', b'}`.
-/
inductive VarBlockXa (V : Type*) : Type _
  | base (v : VarBlockX V)
  | sub (u : V) (a b a' b' : ℕ)
  deriving DecidableEq

/-- Clauses asserting `lhs ↔ rhs`. -/
@[expose] def iffClauses {Var : Type*} (lhs rhs : Var) : CNF Var :=
  [[(lhs, false), (rhs, true)], [(rhs, false), (lhs, true)]]

private lemma eval_iffClauses {Var : Type*} (σ : Var → Bool) (lhs rhs : Var) :
    (iffClauses lhs rhs).eval σ = true ↔ σ lhs = σ rhs := by
  simp only [iffClauses, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true,
    Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left]
  cases σ lhs <;> cases σ rhs <;> simp

/-- Clauses asserting `r ↔ (a ∨ b)` AND `¬(a ∧ b)` (disjoint-OR step of a staircase chain). -/
@[expose] def disjointOrClauses {Var : Type*} (r a b : Var) : CNF Var :=
  [ [(a, false), (r, true)],
    [(b, false), (r, true)],
    [(r, false), (a, true), (b, true)],
    [(a, false), (b, false)] ]

private lemma eval_disjointOrClauses {Var : Type*} (σ : Var → Bool) (r a b : Var) :
    (disjointOrClauses r a b).eval σ = true ↔
      (σ r = (σ a || σ b)) ∧ ¬(σ a = true ∧ σ b = true) := by
  simp only [disjointOrClauses, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true,
    Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left]
  cases σ r <;> cases σ a <;> cases σ b <;> simp

/-- Backward staircase chain on interval `[s, e]` (`s ≤ e`): links `R_{u, j, e}` for `j ∈ [s, e]`
to `x_{u, j}, …, x_{u, e}` with at-most-one semantics (`fig:block-structure`, top-left). -/
def backwardChain {V : Type*} (u : V) (s e : ℕ) : CNF (VarBlockX V) :=
  iffClauses (.range u e e) (.x u e) ++
  (List.range' s (e - s)).flatMap fun (j : ℕ) ↦
    disjointOrClauses (.range u j e) (.x u j) (.range u (j + 1) e)

/-- Forward staircase chain on interval `[s, e]` (`s ≤ e`): links `R_{u, s, j}` for `j ∈ [s, e]`
to `x_{u, s}, …, x_{u, j}` with at-most-one semantics (`fig:block-structure`, bottom-right). -/
def forwardChain {V : Type*} (u : V) (s e : ℕ) : CNF (VarBlockX V) :=
  iffClauses (.range u s s) (.x u s) ++
  (List.range' (s + 1) (e - s)).flatMap fun (j : ℕ) ↦
    disjointOrClauses (.range u s j) (.range u s (j - 1)) (.x u j)

private lemma eval_backwardChain_sound {V : Type*} {σ : VarBlockX V → Bool} {u : V} {s e : ℕ}
    (hse : s ≤ e) (h : (backwardChain u s e).eval σ = true) :
    (∀ j, s ≤ j → j ≤ e →
      (σ (.range u j e) = true ↔ ∃ i, j ≤ i ∧ i ≤ e ∧ σ (.x u i) = true)) ∧
    (∀ i₁ i₂, s ≤ i₁ → i₁ ≤ e → s ≤ i₂ → i₂ ≤ e →
      σ (.x u i₁) = true → σ (.x u i₂) = true → i₁ = i₂) := by
  simp only [backwardChain, CNF.eval_append, Bool.and_eq_true, eval_iffClauses,
    CNF.eval_flatMap_eq_true_iff, eval_disjointOrClauses, List.mem_range'_1] at h
  obtain ⟨hbase, hstep⟩ := h
  have hrange : ∀ n : ℕ, n ≤ e - s →
      (σ (.range u (e - n) e) = true ↔ ∃ i, e - n ≤ i ∧ i ≤ e ∧ σ (.x u i) = true) ∧
      (∀ i₁ i₂, e - n ≤ i₁ → i₁ ≤ e → e - n ≤ i₂ → i₂ ≤ e →
        σ (.x u i₁) = true → σ (.x u i₂) = true → i₁ = i₂) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      refine ⟨?_, fun i₁ i₂ h1 h2 h3 h4 _ _ ↦ by omega⟩
      rw [hbase]
      constructor
      · intro hx; exact ⟨e, le_rfl, le_rfl, hx⟩
      · rintro ⟨i, h1, h2, hi⟩
        have : i = e := by omega
        rwa [← this]
    | succ m ih =>
      intro hm
      have hj1 : s ≤ e - (m + 1) := by clear ih hstep hbase; omega
      have hj2 : e - (m + 1) < s + (e - s) := by clear ih hstep hbase; omega
      have hsucc : e - (m + 1) + 1 = e - m := by clear ih hstep hbase; omega
      obtain ⟨ihR, ihU⟩ := ih (by clear ih hstep hbase; omega)
      obtain ⟨hor, hdisj⟩ := hstep (e - (m + 1)) ⟨hj1, hj2⟩
      rw [hsucc] at hor hdisj
      refine ⟨?_, ?_⟩
      · rw [hor, Bool.or_eq_true, ihR]
        constructor
        · rintro (hx | ⟨i, h1, h2, hi⟩)
          · exact ⟨e - (m + 1), le_rfl, by omega, hx⟩
          · exact ⟨i, by omega, h2, hi⟩
        · rintro ⟨i, h1, h2, hi⟩
          by_cases hEq : i = e - (m + 1)
          · exact Or.inl (hEq ▸ hi)
          · exact Or.inr ⟨i, by omega, h2, hi⟩
      · intro i₁ i₂ h1a h1b h2a h2b hx1 hx2
        by_cases he1 : i₁ = e - (m + 1)
        · by_cases he2 : i₂ = e - (m + 1)
          · omega
          · exfalso
            have hR : σ (.range u (e - m) e) = true := ihR.2 ⟨i₂, by omega, h2b, hx2⟩
            exact hdisj ⟨he1 ▸ hx1, hR⟩
        · by_cases he2 : i₂ = e - (m + 1)
          · exfalso
            have hR : σ (.range u (e - m) e) = true := ihR.2 ⟨i₁, by omega, h1b, hx1⟩
            exact hdisj ⟨he2 ▸ hx2, hR⟩
          · exact ihU i₁ i₂ (by omega) h1b (by omega) h2b hx1 hx2
  refine ⟨fun j hjs hje ↦ ?_, ?_⟩
  · have := (hrange (e - j) (by omega)).1
    have hsub : e - (e - j) = j := by omega
    rwa [hsub] at this
  · have := (hrange (e - s) le_rfl).2
    have hsub : e - (e - s) = s := by omega
    rwa [hsub] at this

private lemma eval_forwardChain_sound {V : Type*} {σ : VarBlockX V → Bool} {u : V} {s e : ℕ}
    (hse : s ≤ e) (h : (forwardChain u s e).eval σ = true) :
    (∀ j, s ≤ j → j ≤ e →
      (σ (.range u s j) = true ↔ ∃ i, s ≤ i ∧ i ≤ j ∧ σ (.x u i) = true)) ∧
    (∀ i₁ i₂, s ≤ i₁ → i₁ ≤ e → s ≤ i₂ → i₂ ≤ e →
      σ (.x u i₁) = true → σ (.x u i₂) = true → i₁ = i₂) := by
  simp only [forwardChain, CNF.eval_append, Bool.and_eq_true, eval_iffClauses,
    CNF.eval_flatMap_eq_true_iff, eval_disjointOrClauses, List.mem_range'_1] at h
  obtain ⟨hbase, hstep⟩ := h
  have hrange : ∀ n : ℕ, n ≤ e - s →
      (σ (.range u s (s + n)) = true ↔ ∃ i, s ≤ i ∧ i ≤ s + n ∧ σ (.x u i) = true) ∧
      (∀ i₁ i₂, s ≤ i₁ → i₁ ≤ s + n → s ≤ i₂ → i₂ ≤ s + n →
        σ (.x u i₁) = true → σ (.x u i₂) = true → i₁ = i₂) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [Nat.add_zero]
      refine ⟨?_, fun i₁ i₂ h1 h2 h3 h4 _ _ ↦ by omega⟩
      rw [hbase]
      constructor
      · intro hx; exact ⟨s, le_rfl, le_rfl, hx⟩
      · rintro ⟨i, h1, h2, hi⟩
        have : i = s := by omega
        rwa [← this]
    | succ m ih =>
      intro hm
      obtain ⟨ihR, ihU⟩ := ih (by omega)
      have hj1 : s + 1 ≤ s + (m + 1) := by omega
      have hj2 : s + (m + 1) < s + 1 + (e - s) := by omega
      have hpred : s + (m + 1) - 1 = s + m := by omega
      obtain ⟨hor, hdisj⟩ := hstep (s + (m + 1)) ⟨hj1, hj2⟩
      rw [hpred] at hor hdisj
      refine ⟨?_, ?_⟩
      · rw [hor, Bool.or_eq_true, ihR]
        constructor
        · rintro (⟨i, h1, h2, hi⟩ | hx)
          · exact ⟨i, h1, by omega, hi⟩
          · exact ⟨s + (m + 1), by omega, le_rfl, hx⟩
        · rintro ⟨i, h1, h2, hi⟩
          by_cases hEq : i = s + (m + 1)
          · exact Or.inr (hEq ▸ hi)
          · exact Or.inl ⟨i, h1, by omega, hi⟩
      · intro i₁ i₂ h1a h1b h2a h2b hx1 hx2
        by_cases he1 : i₁ = s + (m + 1)
        · by_cases he2 : i₂ = s + (m + 1)
          · omega
          · exfalso
            have hR : σ (.range u s (s + m)) = true := ihR.2 ⟨i₂, h2a, by omega, hx2⟩
            exact hdisj ⟨hR, he1 ▸ hx1⟩
        · by_cases he2 : i₂ = s + (m + 1)
          · exfalso
            have hR : σ (.range u s (s + m)) = true := ihR.2 ⟨i₁, h1a, by omega, hx1⟩
            exact hdisj ⟨hR, he2 ▸ hx2⟩
          · exact ihU i₁ i₂ h1a (by omega) h2a (by omega) hx1 hx2
  refine ⟨fun j hjs hje ↦ ?_, ?_⟩
  · have := (hrange (j - s) (by omega)).1
    have hadd : s + (j - s) = j := by omega
    rwa [hadd] at this
  · have := (hrange (e - s) le_rfl).2
    have hadd : s + (e - s) = e := by omega
    rwa [hadd] at this

/-- Complete staircase block constraints for vertex `u` with span `k` and block width `w`
(`fig:block-structure`, `main.tex:456-514`):
- If `k = 0`: emits the empty clause `[]` (no color in `[1, 0]`).
- If `k ≥ 1` and `m = numBlocks k w`:
  - First block (`r = 0`) uses a backward chain;
  - Middle blocks (`0 < r < m - 1`) use both backward and forward chains;
  - Last block (`r = m - 1 > 0`) uses a forward chain;
  - `CNF.exactlyOne` enforces that exactly one full block variable `R_{u, s(B_r), e(B_r)}` holds. -/
def staircaseClauses {V : Type*} [DecidableEq V] (k w : ℕ) (u : V) : CNF (VarBlockX V) :=
  if k = 0 then [[]]
  else
    let m := numBlocks k w
    let chains := (List.range m).flatMap fun r ↦
      let s := blockStart w r
      let e := blockEnd k w r
      (if r < m - 1 ∨ m = 1 then backwardChain u s e else []) ++
      (if 0 < r then forwardChain u s e else [])
    let blockEO := CNF.exactlyOne
      ((List.range m).map fun r ↦ VarBlockX.range u (blockStart w r) (blockEnd k w r))
    chains ++ blockEO

/-- Soundness of `staircaseClauses`: any satisfying assignment assigns vertex `u` a unique color
`c ∈ [1, k]` and makes every backward/forward range variable equal the indicator `c ∈ [a, b]`. -/
theorem eval_staircaseClauses_sound {V : Type*} [DecidableEq V] {k w : ℕ} (hw : 1 ≤ w) {u : V}
    {σ : VarBlockX V → Bool} (h : (staircaseClauses k w u).eval σ = true) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ k ∧
      (∀ j, 1 ≤ j → j ≤ k → (σ (.x u j) = true ↔ j = c)) ∧
      (∀ r, r < numBlocks k w → (r < numBlocks k w - 1 ∨ numBlocks k w = 1) →
        ∀ j, blockStart w r ≤ j → j ≤ blockEnd k w r →
          (σ (.range u j (blockEnd k w r)) = true ↔ j ≤ c ∧ c ≤ blockEnd k w r)) ∧
      (∀ r, 0 < r → r < numBlocks k w →
        ∀ j, blockStart w r ≤ j → j ≤ blockEnd k w r →
          (σ (.range u (blockStart w r) j) = true ↔ blockStart w r ≤ c ∧ c ≤ j)) := by
  by_cases hk : k = 0
  · subst hk
    simp [staircaseClauses] at h
  · have hk1 : 1 ≤ k := by omega
    have hm1 : 1 ≤ numBlocks k w := numBlocks_pos hk1 hw
    simp only [staircaseClauses, hk, ↓reduceIte, CNF.eval_append, Bool.and_eq_true,
      CNF.eval_flatMap_eq_true_iff, List.mem_range] at h
    obtain ⟨hchains, heo⟩ := h
    have hbw : ∀ r, r < numBlocks k w → (r < numBlocks k w - 1 ∨ numBlocks k w = 1) →
        (backwardChain u (blockStart w r) (blockEnd k w r)).eval σ = true := by
      intro r hr hcond
      have := (hchains r hr).1
      simpa [hcond] using this
    have hfw : ∀ r, 0 < r → r < numBlocks k w →
        (forwardChain u (blockStart w r) (blockEnd k w r)).eval σ = true := by
      intro r hr0 hr
      have := (hchains r hr).2
      simpa [hr0] using this
    have hfull : ∀ r, r < numBlocks k w →
        (σ (.range u (blockStart w r) (blockEnd k w r)) = true ↔
          ∃ i, blockStart w r ≤ i ∧ i ≤ blockEnd k w r ∧ σ (.x u i) = true) ∧
        (∀ i₁ i₂, blockStart w r ≤ i₁ → i₁ ≤ blockEnd k w r →
          blockStart w r ≤ i₂ → i₂ ≤ blockEnd k w r →
          σ (.x u i₁) = true → σ (.x u i₂) = true → i₁ = i₂) := by
      intro r hr
      have hse := blockStart_le_blockEnd hw hr
      by_cases h0 : 0 < r
      · obtain ⟨hF, hU⟩ := eval_forwardChain_sound hse (hfw r h0 hr)
        exact ⟨hF (blockEnd k w r) hse le_rfl, hU⟩
      · have hr0 : r = 0 := by omega
        have hcond : r < numBlocks k w - 1 ∨ numBlocks k w = 1 := by omega
        obtain ⟨hB, hU⟩ := eval_backwardChain_sound hse (hbw r hr hcond)
        exact ⟨hB (blockStart w r) le_rfl hse, hU⟩
    have heo' := (CNF.eval_exactlyOne σ _).1 heo
    obtain ⟨⟨v0, hv0mem, hv0⟩, huniq⟩ := heo'
    rw [List.mem_map] at hv0mem
    obtain ⟨r0, hr0mem, rfl⟩ := hv0mem
    rw [List.mem_range] at hr0mem
    obtain ⟨c, hc1, hc2, hxc⟩ := (hfull r0 hr0mem).1.1 hv0
    have hcpos : 1 ≤ c := (one_le_blockStart w r0).trans hc1
    have hcle : c ≤ k := hc2.trans (blockEnd_le_k k w r0)
    have hx_iff : ∀ j, 1 ≤ j → j ≤ k → (σ (.x u j) = true ↔ j = c) := by
      intro j hj1 hjk
      constructor
      · intro hxj
        let rj := blockOf w j
        have hrj : rj < numBlocks k w := blockOf_lt_numBlocks hw hj1 hjk
        have hRrj : σ (.range u (blockStart w rj) (blockEnd k w rj)) = true :=
          (hfull rj hrj).1.2 ⟨j, blockStart_blockOf_le hj1, le_blockEnd_blockOf hw hj1 hjk, hxj⟩
        have hEqVar := huniq _ (List.mem_map_of_mem (List.mem_range.2 hrj))
          _ (List.mem_map_of_mem (List.mem_range.2 hr0mem)) hRrj hv0
        have hEqStart : blockStart w rj = blockStart w r0 := by
          injection hEqVar
        have hEqR : rj = r0 := by
          unfold blockStart at hEqStart
          exact Nat.eq_of_mul_eq_mul_right hw (by omega)
        exact (hfull r0 hr0mem).2 j c
          (hEqR ▸ blockStart_blockOf_le hj1) (hEqR ▸ le_blockEnd_blockOf hw hj1 hjk)
          hc1 hc2 hxj hxc
      · rintro rfl
        exact hxc
    refine ⟨c, hcpos, hcle, hx_iff, ?_, ?_⟩
    · intro r hr hcond j hjs hje
      have hse := blockStart_le_blockEnd hw hr
      rw [(eval_backwardChain_sound hse (hbw r hr hcond)).1 j hjs hje]
      constructor
      · rintro ⟨i, hi1, hi2, hxi⟩
        have h1 : 1 ≤ i := (one_le_blockStart w r).trans (hjs.trans hi1)
        have h2 : i ≤ k := hi2.trans (blockEnd_le_k k w r)
        have heq := (hx_iff i h1 h2).1 hxi
        omega
      · rintro ⟨h1, h2⟩
        exact ⟨c, h1, h2, hxc⟩
    · intro r hr0 hr j hjs hje
      have hse := blockStart_le_blockEnd hw hr
      rw [(eval_forwardChain_sound hse (hfw r hr0 hr)).1 j hjs hje]
      constructor
      · rintro ⟨i, hi1, hi2, hxi⟩
        have h1 : 1 ≤ i := (one_le_blockStart w r).trans hi1
        have h2 : i ≤ k := (hi2.trans hje).trans (blockEnd_le_k k w r)
        have heq := (hx_iff i h1 h2).1 hxi
        omega
      · rintro ⟨h1, h2⟩
        exact ⟨c, h1, h2, hxc⟩

/-- Canonical `VarBlockX` assignment induced by a coloring `c : V → ℕ`. -/
@[expose] def canonicalAssignX {V : Type*} (c : V → ℕ) : VarBlockX V → Bool
  | .x u j => decide (c u = j)
  | .range u a b => decide (a ≤ c u ∧ c u ≤ b)

/-- Evaluating `canonicalAssignX` on a color variable `x_{u, j}` checks `c u = j`. -/
theorem canonicalAssignX_x {V : Type*} (c : V → ℕ) (u : V) (j : ℕ) :
    canonicalAssignX c (.x u j) = decide (c u = j) :=
  rfl

/-- Completeness of `staircaseClauses`: the canonical assignment from any color `c u ∈ [1, k]`
satisfies `staircaseClauses k w u`. -/
theorem eval_staircaseClauses_complete {V : Type*} [DecidableEq V] {k w : ℕ} (hw : 1 ≤ w)
    {c : V → ℕ} {u : V} (hc1 : 1 ≤ c u) (hck : c u ≤ k) :
    (staircaseClauses k w u).eval (canonicalAssignX c) = true := by
  have hk0 : k ≠ 0 := by omega
  have hm1 : 1 ≤ numBlocks k w := numBlocks_pos (by omega) hw
  simp only [staircaseClauses, hk0, ↓reduceIte, CNF.eval_append, Bool.and_eq_true,
    CNF.eval_flatMap_eq_true_iff, List.mem_range]
  refine ⟨fun r hr ↦ ⟨?_, ?_⟩, ?_⟩
  · split_ifs
    · simp only [backwardChain, CNF.eval_append, Bool.and_eq_true, eval_iffClauses,
        CNF.eval_flatMap_eq_true_iff, eval_disjointOrClauses, List.mem_range'_1,
        canonicalAssignX]
      refine ⟨?_, fun j ⟨hj1, hj2⟩ ↦ ⟨?_, ?_⟩⟩
      · by_cases hEq : c u = blockEnd k w r
        · simp [hEq]
        · simp [hEq]; omega
      · by_cases h1 : c u = j
        · have h3 : j ≤ c u ∧ c u ≤ blockEnd k w r := ⟨by omega, by omega⟩
          simp only [decide_eq_true h1, decide_eq_true h3, Bool.true_or]
        · by_cases h2 : j + 1 ≤ c u ∧ c u ≤ blockEnd k w r
          · have h3 : j ≤ c u ∧ c u ≤ blockEnd k w r := ⟨by omega, h2.2⟩
            simp only [decide_eq_true h2, decide_eq_true h3, Bool.or_true]
          · have h3 : ¬(j ≤ c u ∧ c u ≤ blockEnd k w r) := by omega
            simp only [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3, Bool.or_false]
      · simp only [decide_eq_true_eq]
        omega
    · simp
  · split_ifs
    · simp only [forwardChain, CNF.eval_append, Bool.and_eq_true, eval_iffClauses,
        CNF.eval_flatMap_eq_true_iff, eval_disjointOrClauses, List.mem_range'_1,
        canonicalAssignX]
      refine ⟨?_, fun j ⟨hj1, hj2⟩ ↦ ⟨?_, ?_⟩⟩
      · by_cases hEq : c u = blockStart w r
        · simp [hEq]
        · simp [hEq]; omega
      · by_cases h1 : blockStart w r ≤ c u ∧ c u ≤ j - 1
        · have h3 : blockStart w r ≤ c u ∧ c u ≤ j := ⟨h1.1, by omega⟩
          simp only [decide_eq_true h1, decide_eq_true h3, Bool.true_or]
        · by_cases h2 : c u = j
          · have h3 : blockStart w r ≤ c u ∧ c u ≤ j := ⟨by omega, by omega⟩
            simp only [decide_eq_true h2, decide_eq_true h3, Bool.or_true]
          · have h3 : ¬(blockStart w r ≤ c u ∧ c u ≤ j) := by omega
            simp only [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3, Bool.or_false]
      · simp only [decide_eq_true_eq]
        omega
    · simp
  · let r0 := blockOf w (c u)
    have hr0 : r0 < numBlocks k w := blockOf_lt_numBlocks hw hc1 hck
    refine CNF.eval_exactlyOne_of_iff
      (x := VarBlockX.range u (blockStart w r0) (blockEnd k w r0))
      (List.mem_map_of_mem (List.mem_range.2 hr0)) ?_
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨r, hr, rfl⟩ := hy
    rw [List.mem_range] at hr
    simp only [canonicalAssignX, decide_eq_true_eq, VarBlockX.range.injEq, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      have hEqR : r = r0 := (blockOf_eq_of_mem_block hw h1 h2).symm
      rw [hEqR]
      exact ⟨rfl, rfl⟩
    · rintro ⟨hstart, _⟩
      have hEqR : r = r0 := by
        unfold blockStart at hstart
        exact Nat.eq_of_mul_eq_mul_right hw (by omega)
      rw [hEqR]
      exact ⟨blockStart_blockOf_le hc1, le_blockEnd_blockOf hw hc1 hck⟩

/-! ### Range-Sum Decomposition (Cases 1–3, Eqs. (16)–(19), `main.tex:525-556`) -/

/-- A term in the block decomposition of a range sum `∑_{i=a}^b x_{u, i}`: either a single
staircase range variable `R_{u, a, b}` or a nested subtraction `R_{u, a, b} - R_{u, a', b'}`. -/
inductive RangeTerm : Type
  | single (a b : ℕ)
  | sub (a b a' b' : ℕ)
  deriving DecidableEq

/-- Evaluate a `RangeTerm` for vertex `u` under a `VarBlockX` assignment `σ`. -/
@[expose] def evalRangeTerm {V : Type*} (σ : VarBlockX V → Bool) (u : V) : RangeTerm → Bool
  | .single a b => σ (.range u a b)
  | .sub a b a' b' => σ (.range u a b) && !σ (.range u a' b')

/-- Decompose any nonempty subinterval `[a, b] ⊆ [1, k]` into staircase `RangeTerm`s for block
width `w ≥ 1` (unifying Cases 1, 2, and 3 of Section 4.5.3, `main.tex:525-556`). -/
def rangeDecomp (k w a b : ℕ) : List RangeTerm :=
  let m := numBlocks k w
  let r₁ := blockOf w a
  let r₂ := blockOf w b
  if r₁ = r₂ then
    let s := blockStart w r₁
    let e := blockEnd k w r₁
    if r₁ < m - 1 ∨ m = 1 then
      if b = e then [.single a e] else [.sub a e (b + 1) e]
    else
      if a = s then [.single s b] else [.sub s b s (a - 1)]
  else
    [.single a (blockEnd k w r₁)] ++
    ((List.range' (r₁ + 1) (r₂ - r₁ - 1)).map fun r ↦
      .single (blockStart w r) (blockEnd k w r)) ++
    [.single (blockStart w r₂) b]

/-- Every `RangeTerm` emitted by `rangeDecomp` is semantically faithful on any staircase-valid
assignment: the disjunction of terms holds iff `c ∈ [a, b]`, and every subtraction term satisfies
the nesting monotonicity law `R₂ → R₁`. -/
theorem rangeDecomp_correct {V : Type*} {k w a b c : ℕ}
    (hw : 1 ≤ w) (ha1 : 1 ≤ a) (hab : a ≤ b) (hbk : b ≤ k)
    {u : V} {σ : VarBlockX V → Bool}
    (hc1 : 1 ≤ c) (hck : c ≤ k)
    (hbw : ∀ r, r < numBlocks k w → (r < numBlocks k w - 1 ∨ numBlocks k w = 1) →
      ∀ j, blockStart w r ≤ j → j ≤ blockEnd k w r →
        (σ (.range u j (blockEnd k w r)) = true ↔ j ≤ c ∧ c ≤ blockEnd k w r))
    (hfw : ∀ r, 0 < r → r < numBlocks k w →
      ∀ j, blockStart w r ≤ j → j ≤ blockEnd k w r →
        (σ (.range u (blockStart w r) j) = true ↔ blockStart w r ≤ c ∧ c ≤ j)) :
    ((∃ t ∈ rangeDecomp k w a b, evalRangeTerm σ u t = true) ↔ a ≤ c ∧ c ≤ b) ∧
    (∀ a₁ b₁ a₂ b₂, RangeTerm.sub a₁ b₁ a₂ b₂ ∈ rangeDecomp k w a b →
      σ (.range u a₂ b₂) = true → σ (.range u a₁ b₁) = true) := by
  have hk1 : 1 ≤ k := ha1.trans (hab.trans hbk)
  have hm1 : 1 ≤ numBlocks k w := numBlocks_pos hk1 hw
  unfold rangeDecomp
  dsimp only
  set r₁ := blockOf w a
  set r₂ := blockOf w b
  have hr₁ : r₁ < numBlocks k w := blockOf_lt_numBlocks hw ha1 (hab.trans hbk)
  have hr₂ : r₂ < numBlocks k w := blockOf_lt_numBlocks hw (ha1.trans hab) hbk
  have hrle : r₁ ≤ r₂ := Nat.div_le_div_right (by omega)
  have ha_lo : blockStart w r₁ ≤ a := blockStart_blockOf_le ha1
  have ha_hi : a ≤ blockEnd k w r₁ := le_blockEnd_blockOf hw ha1 (hab.trans hbk)
  have hb_lo : blockStart w r₂ ≤ b := blockStart_blockOf_le (ha1.trans hab)
  have hb_hi : b ≤ blockEnd k w r₂ := le_blockEnd_blockOf hw (ha1.trans hab) hbk
  split_ifs with heq hcond hbe has
  · -- Same block, backward-chained, b = e
    have h1 := hbw r₁ hr₁ hcond a ha_lo ha_hi
    simp only [List.mem_singleton, exists_eq_left, evalRangeTerm, h1, hbe, reduceCtorEq,
      false_implies, implies_true, and_true]
  · -- Same block, backward-chained, b < e
    have hb_hi1 : b ≤ blockEnd k w r₁ := heq ▸ hb_hi
    have h1 := hbw r₁ hr₁ hcond a ha_lo ha_hi
    have h2 := hbw r₁ hr₁ hcond (b + 1) (by omega) (by omega)
    simp only [List.mem_singleton, exists_eq_left, evalRangeTerm, Bool.and_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, h1, h2, RangeTerm.sub.injEq]
    refine ⟨by omega, ?_⟩
    rintro a₁ b₁ a₂ b₂ ⟨rfl, rfl, rfl, rfl⟩ hsub
    rw [h2] at hsub
    rw [h1]
    omega
  · -- Same block, forward-chained, a = s
    have hr₁pos : 0 < r₁ := by omega
    have hb_lo1 : blockStart w r₁ ≤ b := heq ▸ hb_lo
    have hb_hi1 : b ≤ blockEnd k w r₁ := heq ▸ hb_hi
    have h1 := hfw r₁ hr₁pos hr₁ b hb_lo1 hb_hi1
    simp only [List.mem_singleton, exists_eq_left, evalRangeTerm, h1, reduceCtorEq,
      false_implies, implies_true, and_true]
    rw [has]
  · -- Same block, forward-chained, s < a
    have hr₁pos : 0 < r₁ := by omega
    have hb_lo1 : blockStart w r₁ ≤ b := heq ▸ hb_lo
    have hb_hi1 : b ≤ blockEnd k w r₁ := heq ▸ hb_hi
    have h1 := hfw r₁ hr₁pos hr₁ b hb_lo1 hb_hi1
    have h2 := hfw r₁ hr₁pos hr₁ (a - 1) (by omega) (by omega)
    simp only [List.mem_singleton, exists_eq_left, evalRangeTerm, Bool.and_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, h1, h2, RangeTerm.sub.injEq]
    refine ⟨by omega, ?_⟩
    rintro a₁ b₁ a₂ b₂ ⟨rfl, rfl, rfl, rfl⟩ hsub
    rw [h2] at hsub
    rw [h1]
    omega
  · -- Spans multiple blocks (r₁ < r₂)
    have hrlt : r₁ < r₂ := by omega
    have hr₁cond : r₁ < numBlocks k w - 1 ∨ numBlocks k w = 1 := Or.inl (by omega)
    have hr₂pos : 0 < r₂ := by omega
    have hfirst := hbw r₁ hr₁ hr₁cond a ha_lo ha_hi
    have hlast := hfw r₂ hr₂pos hr₂ b hb_lo hb_hi
    have hmid : ∀ r, r₁ + 1 ≤ r → r < r₂ →
        (σ (.range u (blockStart w r) (blockEnd k w r)) = true ↔
          blockStart w r ≤ c ∧ c ≤ blockEnd k w r) := by
      intro r hr1 hr2
      exact hfw r (by omega) (by omega) (blockEnd k w r)
        (blockStart_le_blockEnd hw (by omega)) le_rfl
    constructor
    · simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range'_1]
      constructor
      · rintro ⟨t, ht, hevt⟩
        rcases ht with (rfl | ⟨r, ⟨hr1, hr2⟩, rfl⟩) | rfl
        · simp only [evalRangeTerm, hfirst] at hevt
          have hEndLe : blockEnd k w r₁ ≤ b := by
            have := blockEnd_succ_eq_blockStart hw (by omega : r₁ + 1 < numBlocks k w)
            have hmono : blockStart w (r₁ + 1) ≤ blockStart w r₂ := by
              unfold blockStart
              have := Nat.mul_le_mul_right w (show r₁ + 1 ≤ r₂ by omega)
              omega
            omega
          omega
        · simp only [evalRangeTerm] at hevt
          have hmidr := (hmid r hr1 (by omega)).1 hevt
          have h1 : a ≤ blockStart w r := by
            have := blockEnd_succ_eq_blockStart hw (by omega : r₁ + 1 < numBlocks k w)
            have hmono : blockStart w (r₁ + 1) ≤ blockStart w r := by
              unfold blockStart
              have := Nat.mul_le_mul_right w hr1
              omega
            omega
          have h2 : blockEnd k w r ≤ b := by
            have := blockEnd_succ_eq_blockStart hw (by omega : r + 1 < numBlocks k w)
            have hmono : blockStart w (r + 1) ≤ blockStart w r₂ := by
              unfold blockStart
              have := Nat.mul_le_mul_right w (show r + 1 ≤ r₂ by omega)
              omega
            omega
          omega
        · simp only [evalRangeTerm, hlast] at hevt
          have hStartGe : a ≤ blockStart w r₂ := by
            have := blockEnd_succ_eq_blockStart hw (by omega : r₁ + 1 < numBlocks k w)
            have hmono : blockStart w (r₁ + 1) ≤ blockStart w r₂ := by
              unfold blockStart
              have := Nat.mul_le_mul_right w (show r₁ + 1 ≤ r₂ by omega)
              omega
            omega
          omega
      · rintro ⟨hac, hcb⟩
        let rc := blockOf w c
        have hrc_lo : r₁ ≤ rc := Nat.div_le_div_right (by omega)
        have hrc_hi : rc ≤ r₂ := Nat.div_le_div_right (by omega)
        have hc_lo : blockStart w rc ≤ c := blockStart_blockOf_le hc1
        have hc_hi : c ≤ blockEnd k w rc := le_blockEnd_blockOf hw hc1 hck
        by_cases hEq1 : rc = r₁
        · refine ⟨.single a (blockEnd k w r₁), Or.inl (Or.inl rfl), ?_⟩
          simp only [evalRangeTerm, hfirst]
          exact ⟨hac, hEq1 ▸ hc_hi⟩
        · by_cases hEq2 : rc = r₂
          · refine ⟨.single (blockStart w r₂) b, Or.inr rfl, ?_⟩
            simp only [evalRangeTerm, hlast]
            exact ⟨hEq2 ▸ hc_lo, hcb⟩
          · refine ⟨.single (blockStart w rc) (blockEnd k w rc),
              Or.inl (Or.inr ⟨rc, ⟨by omega, by omega⟩, rfl⟩), ?_⟩
            simp only [evalRangeTerm]
            exact (hmid rc (by omega) (by omega)).2 ⟨hc_lo, hc_hi⟩
    · intro a₁ b₁ a₂ b₂ hmem
      simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range'_1,
        reduceCtorEq] at hmem
      rcases hmem with (h | ⟨_, _, h⟩) | h <;> exact absurd h (by simp)

/-! ### Direct Block Encoding `X` (`main.tex:562-573`) -/

/-- Pairwise distance clause in encoding `X` (`main.tex:565, 570-573`) enforcing `t₁ + t₂ ≤ 1`
without auxiliary variables. -/
@[expose] def pairClauseX {V : Type*} (u v : V) : RangeTerm → RangeTerm → Clause (VarBlockX V)
  | .single a b, .single c d =>
      [(.range u a b, false), (.range v c d, false)]
  | .sub a b a' b', .single c d =>
      [(.range u a b, false), (.range u a' b', true), (.range v c d, false)]
  | .single a b, .sub c d c' d' =>
      [(.range u a b, false), (.range v c d, false), (.range v c' d', true)]
  | .sub a b a' b', .sub c d c' d' =>
      [(.range u a b, false), (.range u a' b', true),
       (.range v c d, false), (.range v c' d', true)]

/-- Semantics of `pairClauseX`: holds iff not both range terms evaluate to `true`. -/
theorem eval_pairClauseX_iff {V : Type*} (σ : VarBlockX V → Bool) (u v : V)
    (t₁ t₂ : RangeTerm) :
    (pairClauseX u v t₁ t₂).eval σ = true ↔
      ¬(evalRangeTerm σ u t₁ = true ∧ evalRangeTerm σ v t₂ = true) := by
  cases t₁ with
  | single a b =>
    cases t₂ with
    | single c d =>
      simp only [pairClauseX, evalRangeTerm, Clause.eval_eq_true_iff, List.mem_cons,
        List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      cases σ (.range u a b) <;> cases σ (.range v c d) <;> simp
    | sub c d c' d' =>
      simp only [pairClauseX, evalRangeTerm, Clause.eval_eq_true_iff, List.mem_cons,
        List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Bool.and_eq_true,
        Bool.not_eq_true']
      cases σ (.range u a b) <;> cases σ (.range v c d) <;> cases σ (.range v c' d') <;> simp
  | sub a b a' b' =>
    cases t₂ with
    | single c d =>
      simp only [pairClauseX, evalRangeTerm, Clause.eval_eq_true_iff, List.mem_cons,
        List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Bool.and_eq_true,
        Bool.not_eq_true']
      cases σ (.range u a b) <;> cases σ (.range u a' b') <;> cases σ (.range v c d) <;> simp
    | sub c d c' d' =>
      simp only [pairClauseX, evalRangeTerm, Clause.eval_eq_true_iff, List.mem_cons,
        List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Bool.and_eq_true,
        Bool.not_eq_true']
      cases σ (.range u a b) <;> cases σ (.range u a' b') <;>
        cases σ (.range v c d) <;> cases σ (.range v c' d') <;> simp

/-- The direct block SAT encoding `X` (without auxiliary subtraction variables, Section 4.5,
`main.tex:441-573`), supporting arbitrary positive block-width strategies `w : V → ℕ`. -/
noncomputable def encodeX {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : Sym2 V → ℕ) (w : V → ℕ) (k : ℕ) : CNF (VarBlockX V) :=
  let stairs := (vertexList V).flatMap fun u ↦ staircaseClauses k (w u) u
  let dist :=
    if k = 0 then []
    else (adjPairs G).flatMap fun p ↦
      let duv := d s(p.1, p.2)
      (List.range' 1 (max 1 (k - duv + 1))).flatMap fun (c : ℕ) ↦
        let b := min k (c + duv - 1)
        (rangeDecomp k (w p.1) c b).flatMap fun t₁ ↦
          (rangeDecomp k (w p.2) c b).map fun t₂ ↦
            pairClauseX p.1 p.2 t₁ t₂
  stairs ++ dist

/-- Soundness of `encodeX` with exact `x`-variable correspondence: any satisfying assignment `σ`
yields a valid BCP coloring `c` of span `≤ k` with `σ (.x u j) = true ↔ j = c u` for `j ∈ [1, k]`.
-/
theorem eval_encodeX_sound {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : Sym2 V → ℕ} (hd : ∀ ⦃u v : V⦄, G.Adj u v → 1 ≤ d s(u, v))
    {w : V → ℕ} (hw : ∀ u, 1 ≤ w u) {k : ℕ} {σ : VarBlockX V → Bool}
    (hσ : (encodeX G d w k).eval σ = true) :
    ∃ c : V → ℕ, IsValidBCPColoring G d c ∧ (∀ v, c v ≤ k) ∧
      ∀ u j, 1 ≤ j → j ≤ k → (σ (.x u j) = true ↔ j = c u) := by
  unfold encodeX at hσ
  simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    mem_vertexList, true_implies] at hσ
  obtain ⟨hstairs, hdist⟩ := hσ
  by_cases hk : k = 0
  · subst hk
    have hempty : IsEmpty V := ⟨fun u ↦ by
      have := hstairs u
      simp [staircaseClauses] at this⟩
    exact ⟨fun u ↦ (hempty.false u).elim,
      isValidBCPColoring_iff.2
        ⟨fun u ↦ (hempty.false u).elim, fun u _ _ ↦ (hempty.false u).elim⟩,
      fun u ↦ (hempty.false u).elim, fun u _ _ _ ↦ (hempty.false u).elim⟩
  · have hcol : ∀ u : V, ∃ c : ℕ, 1 ≤ c ∧ c ≤ k ∧
        (∀ j, 1 ≤ j → j ≤ k → (σ (.x u j) = true ↔ j = c)) ∧
        (∀ r, r < numBlocks k (w u) → (r < numBlocks k (w u) - 1 ∨ numBlocks k (w u) = 1) →
          ∀ j, blockStart (w u) r ≤ j → j ≤ blockEnd k (w u) r →
            (σ (.range u j (blockEnd k (w u) r)) = true ↔ j ≤ c ∧ c ≤ blockEnd k (w u) r)) ∧
        (∀ r, 0 < r → r < numBlocks k (w u) →
          ∀ j, blockStart (w u) r ≤ j → j ≤ blockEnd k (w u) r →
            (σ (.range u (blockStart (w u) r) j) = true ↔ blockStart (w u) r ≤ c ∧ c ≤ j)) :=
      fun u ↦ eval_staircaseClauses_sound (hw u) (hstairs u)
    choose c hc1 hck hx hbw hfw using hcol
    simp only [hk, ↓reduceIte, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff,
      Prod.forall, mem_adjPairs_iff, List.mem_range'_1, eval_pairClauseX_iff] at hdist
    refine ⟨c, isValidBCPColoring_iff.2 ⟨hc1, fun u v huv ↦ ?_⟩, hck, hx⟩
    have hduv : 1 ≤ d s(u, v) := hd huv
    rw [eq_block_dist_clamped_iff (hc1 u) (hck u) (hc1 v) (hck v) hduv]
    intro off hoff1 hoffk ⟨h1, h2, h3, h4⟩
    have hoffle : off ≤ min k (off + d s(u, v) - 1) := by omega
    have hminle : min k (off + d s(u, v) - 1) ≤ k := Nat.min_le_left _ _
    obtain ⟨hru, _⟩ := rangeDecomp_correct (hw u) hoff1 hoffle hminle (hc1 u) (hck u)
      (hbw u) (hfw u)
    obtain ⟨hrv, _⟩ := rangeDecomp_correct (hw v) hoff1 hoffle hminle (hc1 v) (hck v)
      (hbw v) (hfw v)
    obtain ⟨t₁, ht₁, hevt₁⟩ := hru.2 ⟨h1, h2⟩
    obtain ⟨t₂, ht₂, hevt₂⟩ := hrv.2 ⟨h3, h4⟩
    exact hdist u v huv off ⟨hoff1, by omega⟩ t₁ ht₁ t₂ ht₂ ⟨hevt₁, hevt₂⟩

/-- Completeness of `encodeX` via `canonicalAssignX`. -/
theorem eval_encodeX_complete {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : Sym2 V → ℕ} (hd : ∀ ⦃u v : V⦄, G.Adj u v → 1 ≤ d s(u, v))
    {w : V → ℕ} (hw : ∀ u, 1 ≤ w u) {k : ℕ} {c : V → ℕ}
    (hvalid : IsValidBCPColoring G d c) (hle : ∀ v, c v ≤ k) :
    (encodeX G d w k).eval (canonicalAssignX c) = true := by
  obtain ⟨hpos, hdist⟩ := isValidBCPColoring_iff.1 hvalid
  unfold encodeX
  simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    mem_vertexList, true_implies]
  refine ⟨fun u ↦ eval_staircaseClauses_complete (hw u) (hpos u) (hle u), ?_⟩
  split_ifs with hk
  · simp
  · simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, Prod.forall,
      mem_adjPairs_iff, List.mem_range'_1, eval_pairClauseX_iff]
    intro u v huv off ⟨hoff1, hofflt⟩ t₁ ht₁ t₂ ht₂ ⟨hevt₁, hevt₂⟩
    have hduv : 1 ≤ d s(u, v) := hd huv
    have hoffle : off ≤ min k (off + d s(u, v) - 1) := by omega
    have hminle : min k (off + d s(u, v) - 1) ≤ k := Nat.min_le_left _ _
    have hbw_can : ∀ x : V, ∀ r, r < numBlocks k (w x) →
        (r < numBlocks k (w x) - 1 ∨ numBlocks k (w x) = 1) →
        ∀ j, blockStart (w x) r ≤ j → j ≤ blockEnd k (w x) r →
          (canonicalAssignX c (.range x j (blockEnd k (w x) r)) = true ↔
            j ≤ c x ∧ c x ≤ blockEnd k (w x) r) := by
      intro x _ _ _ j _ _; simp [canonicalAssignX]
    have hfw_can : ∀ x : V, ∀ r, 0 < r → r < numBlocks k (w x) →
        ∀ j, blockStart (w x) r ≤ j → j ≤ blockEnd k (w x) r →
          (canonicalAssignX c (.range x (blockStart (w x) r) j) = true ↔
            blockStart (w x) r ≤ c x ∧ c x ≤ j) := by
      intro x _ _ _ j _ _; simp [canonicalAssignX]
    obtain ⟨hru, _⟩ := rangeDecomp_correct (hw u) hoff1 hoffle hminle (hpos u) (hle u)
      (hbw_can u) (hfw_can u)
    obtain ⟨hrv, _⟩ := rangeDecomp_correct (hw v) hoff1 hoffle hminle (hpos v) (hle v)
      (hbw_can v) (hfw_can v)
    have hcu := hru.1 ⟨t₁, ht₁, hevt₁⟩
    have hcv := hrv.1 ⟨t₂, ht₂, hevt₂⟩
    have hwin := (eq_block_dist_clamped_iff (hpos u) (hle u) (hpos v) (hle v) hduv).1 (hdist huv)
    exact hwin off hoff1 (by omega) ⟨hcu.1, hcu.2, hcv.1, hcv.2⟩

/-- Correctness of the direct block encoding `X` (Section 4.5): for any finite graph `G` with
positive edge weights `d`, any positive width strategy `w` (`fixedWidth` or `varyWidth`), and any
span bound `k`, `encodeX G d w k` is satisfiable iff a valid BCP coloring of span `≤ k` exists. -/
theorem encodeX_satisfiable_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : Sym2 V → ℕ} (hd : ∀ ⦃u v : V⦄, G.Adj u v → 1 ≤ d s(u, v))
    {w : V → ℕ} (hw : ∀ u, 1 ≤ w u) {k : ℕ} :
    (encodeX G d w k).Satisfiable ↔ HasValidBCPColoring G d k := by
  rw [hasValidBCPColoring_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨c, hvalid, hle, _⟩ := eval_encodeX_sound hd hw hσ
    exact ⟨c, hvalid, hle⟩
  · rintro ⟨c, hvalid, hle⟩
    exact ⟨canonicalAssignX c, eval_encodeX_complete hd hw hvalid hle⟩

/-! ### Auxiliary-Variable Block Encoding `Xa` (`main.tex:575-585`) -/

/-- The four clauses of `Xa` (`main.tex:578-581`) defining an auxiliary subtraction variable `s`
for `r₁ - r₂`: `r₁ ∨ ¬r₂ ∨ s`, `¬r₁ ∨ r₂ ∨ s`, `¬s ∨ r₁`, `¬s ∨ ¬r₂`. -/
@[expose] def xaSubClauses {Var : Type*} (r₁ r₂ s : Var) : CNF Var :=
  [ [(r₁, true), (r₂, false), (s, true)],
    [(r₁, false), (r₂, true), (s, true)],
    [(s, false), (r₁, true)],
    [(s, false), (r₂, false)] ]

/-- Exact semantics of the four `Xa` subtraction clauses (`main.tex:578-581`): they hold iff both
the nesting implication `r₂ → r₁` and the subtraction equivalence `s ↔ (r₁ ∧ ¬r₂)` hold. -/
theorem xaSubClauses_eval_iff {Var : Type*} (σ : Var → Bool) (r₁ r₂ s : Var) :
    (xaSubClauses r₁ r₂ s).eval σ = true ↔
      (σ r₂ = true → σ r₁ = true) ∧ (σ s = (σ r₁ && !σ r₂)) := by
  simp only [xaSubClauses, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true,
    Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left]
  cases σ r₁ <;> cases σ r₂ <;> cases σ s <;> simp

/-- Witness showing that on unconstrained Boolean variables `(r₁, r₂, s)`, the first `Xa` clause
`r₁ ∨ ¬r₂ ∨ s` (`main.tex:578`) is strictly stronger than `s ↔ (r₁ ∧ ¬r₂)` (it rejects
`(false, true, false)`, enforcing the nesting invariant `r₂ → r₁`). -/
theorem xaSubClauses_unconstrained_counterexample :
    let σ : Fin 3 → Bool | 0 => false | 1 => true | 2 => false
    (σ 2 = (σ 0 && !σ 1)) ∧ (xaSubClauses (0 : Fin 3) 1 2).eval σ = false := by
  decide

/-- Map a `RangeTerm` for vertex `u` to its single `VarBlockXa` variable (reusing
`VarBlockXa.sub u a b a' b'` whenever the same subtraction term recurs, `main.tex:584`). -/
@[expose] def termVarXa {V : Type*} (u : V) : RangeTerm → VarBlockXa V
  | .single a b => .base (.range u a b)
  | .sub a b a' b' => .sub u a b a' b'

/-- Definition clauses emitted in `Xa` for a `RangeTerm` (empty for `.single`, and the four
`xaSubClauses` for `.sub`). -/
@[expose] def termDefClausesXa {V : Type*} (u : V) : RangeTerm → CNF (VarBlockXa V)
  | .single _ _ => []
  | .sub a b a' b' =>
      xaSubClauses (.base (.range u a b)) (.base (.range u a' b')) (.sub u a b a' b')

/-- The auxiliary-variable block SAT encoding `Xa` (Section 4.5, `main.tex:575-585`). -/
noncomputable def encodeXa {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : Sym2 V → ℕ) (w : V → ℕ) (k : ℕ) : CNF (VarBlockXa V) :=
  let stairs := CNF.relabel VarBlockXa.base
    ((vertexList V).flatMap fun u ↦ staircaseClauses k (w u) u)
  let dist :=
    if k = 0 then []
    else (adjPairs G).flatMap fun p ↦
      let duv := d s(p.1, p.2)
      (List.range' 1 (max 1 (k - duv + 1))).flatMap fun (c : ℕ) ↦
        let b := min k (c + duv - 1)
        let ts₁ := rangeDecomp k (w p.1) c b
        let ts₂ := rangeDecomp k (w p.2) c b
        (ts₁.flatMap fun t₁ ↦ termDefClausesXa p.1 t₁) ++
        (ts₂.flatMap fun t₂ ↦ termDefClausesXa p.2 t₂) ++
        (ts₁.flatMap fun t₁ ↦ ts₂.map fun t₂ ↦
          [(termVarXa p.1 t₁, false), (termVarXa p.2 t₂, false)])
  stairs ++ dist

/-- Canonical `VarBlockXa` assignment induced by a coloring `c : V → ℕ`. -/
@[expose] def canonicalAssignXa {V : Type*} (c : V → ℕ) : VarBlockXa V → Bool
  | .base v => canonicalAssignX c v
  | .sub u a b a' b' => canonicalAssignX c (.range u a b) && !canonicalAssignX c (.range u a' b')

/-- Evaluating `canonicalAssignXa` on a base color variable `x_{u, j}` checks `c u = j`. -/
theorem canonicalAssignXa_x {V : Type*} (c : V → ℕ) (u : V) (j : ℕ) :
    canonicalAssignXa c (.base (.x u j)) = decide (c u = j) :=
  rfl

/-- Soundness of `encodeXa` with exact `x`-variable correspondence. -/
theorem eval_encodeXa_sound {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : Sym2 V → ℕ} (hd : ∀ ⦃u v : V⦄, G.Adj u v → 1 ≤ d s(u, v))
    {w : V → ℕ} (hw : ∀ u, 1 ≤ w u) {k : ℕ} {σ : VarBlockXa V → Bool}
    (hσ : (encodeXa G d w k).eval σ = true) :
    ∃ c : V → ℕ, IsValidBCPColoring G d c ∧ (∀ v, c v ≤ k) ∧
      ∀ u j, 1 ≤ j → j ≤ k → (σ (.base (.x u j)) = true ↔ j = c u) := by
  unfold encodeXa at hσ
  simp only [CNF.eval_append, CNF.eval_relabel, Bool.and_eq_true,
    CNF.eval_flatMap_eq_true_iff, mem_vertexList, true_implies] at hσ
  obtain ⟨hstairs, hdist⟩ := hσ
  let σ₀ : VarBlockX V → Bool := σ ∘ VarBlockXa.base
  by_cases hk : k = 0
  · subst hk
    have hempty : IsEmpty V := ⟨fun u ↦ by
      have := hstairs u
      simp [staircaseClauses] at this⟩
    exact ⟨fun u ↦ (hempty.false u).elim,
      isValidBCPColoring_iff.2
        ⟨fun u ↦ (hempty.false u).elim, fun u _ _ ↦ (hempty.false u).elim⟩,
      fun u ↦ (hempty.false u).elim, fun u _ _ _ ↦ (hempty.false u).elim⟩
  · have hcol : ∀ u : V, ∃ c : ℕ, 1 ≤ c ∧ c ≤ k ∧
        (∀ j, 1 ≤ j → j ≤ k → (σ₀ (.x u j) = true ↔ j = c)) ∧
        (∀ r, r < numBlocks k (w u) → (r < numBlocks k (w u) - 1 ∨ numBlocks k (w u) = 1) →
          ∀ j, blockStart (w u) r ≤ j → j ≤ blockEnd k (w u) r →
            (σ₀ (.range u j (blockEnd k (w u) r)) = true ↔ j ≤ c ∧ c ≤ blockEnd k (w u) r)) ∧
        (∀ r, 0 < r → r < numBlocks k (w u) →
          ∀ j, blockStart (w u) r ≤ j → j ≤ blockEnd k (w u) r →
            (σ₀ (.range u (blockStart (w u) r) j) = true ↔ blockStart (w u) r ≤ c ∧ c ≤ j)) :=
      fun u ↦ eval_staircaseClauses_sound (hw u) (hstairs u)
    choose c hc1 hck hx hbw hfw using hcol
    simp only [hk, ↓reduceIte, CNF.eval_flatMap_eq_true_iff, CNF.eval_append,
      Bool.and_eq_true, CNF.eval_map_eq_true_iff, Prod.forall, mem_adjPairs_iff,
      List.mem_range'_1, Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left] at hdist
    have htermEq : ∀ (u : V) (t : RangeTerm),
        (termDefClausesXa u t).eval σ = true → σ (termVarXa u t) = evalRangeTerm σ₀ u t := by
      intro u t ht
      cases t with
      | single a b => rfl
      | sub a b a' b' =>
        simp only [termDefClausesXa, xaSubClauses_eval_iff] at ht
        exact ht.2
    refine ⟨c, isValidBCPColoring_iff.2 ⟨hc1, fun u v huv ↦ ?_⟩, hck, hx⟩
    have hduv : 1 ≤ d s(u, v) := hd huv
    rw [eq_block_dist_clamped_iff (hc1 u) (hck u) (hc1 v) (hck v) hduv]
    intro off hoff1 hoffk ⟨h1, h2, h3, h4⟩
    have hoffle : off ≤ min k (off + d s(u, v) - 1) := by omega
    have hminle : min k (off + d s(u, v) - 1) ≤ k := Nat.min_le_left _ _
    obtain ⟨hru, _⟩ := rangeDecomp_correct (hw u) hoff1 hoffle hminle (hc1 u) (hck u)
      (hbw u) (hfw u)
    obtain ⟨hrv, _⟩ := rangeDecomp_correct (hw v) hoff1 hoffle hminle (hc1 v) (hck v)
      (hbw v) (hfw v)
    obtain ⟨t₁, ht₁, hevt₁⟩ := hru.2 ⟨h1, h2⟩
    obtain ⟨t₂, ht₂, hevt₂⟩ := hrv.2 ⟨h3, h4⟩
    obtain ⟨⟨hdef₁, hdef₂⟩, hpair⟩ := hdist u v huv off ⟨hoff1, by omega⟩
    have hv1 : σ (termVarXa u t₁) = true := (htermEq u t₁ (hdef₁ t₁ ht₁)).trans hevt₁
    have hv2 : σ (termVarXa v t₂) = true := (htermEq v t₂ (hdef₂ t₂ ht₂)).trans hevt₂
    rcases hpair t₁ ht₁ t₂ ht₂ with hf1 | hf2
    · simp [hv1] at hf1
    · simp [hv2] at hf2

/-- Completeness of `encodeXa` via `canonicalAssignXa`. -/
theorem eval_encodeXa_complete {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : Sym2 V → ℕ} (hd : ∀ ⦃u v : V⦄, G.Adj u v → 1 ≤ d s(u, v))
    {w : V → ℕ} (hw : ∀ u, 1 ≤ w u) {k : ℕ} {c : V → ℕ}
    (hvalid : IsValidBCPColoring G d c) (hle : ∀ v, c v ≤ k) :
    (encodeXa G d w k).eval (canonicalAssignXa c) = true := by
  obtain ⟨hpos, hdist⟩ := isValidBCPColoring_iff.1 hvalid
  let σ₀ := canonicalAssignX c
  let σ := canonicalAssignXa c
  unfold encodeXa
  simp only [CNF.eval_append, CNF.eval_relabel, Bool.and_eq_true,
    CNF.eval_flatMap_eq_true_iff, mem_vertexList, true_implies]
  have hcomp : σ ∘ VarBlockXa.base = σ₀ := rfl
  change (∀ u, (staircaseClauses k (w u) u).eval (σ ∘ VarBlockXa.base) = true) ∧ _
  rw [hcomp]
  refine ⟨fun u ↦ eval_staircaseClauses_complete (hw u) (hpos u) (hle u), ?_⟩
  split_ifs with hk
  · simp
  · simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_append, Bool.and_eq_true,
      CNF.eval_map_eq_true_iff, Prod.forall, mem_adjPairs_iff, List.mem_range'_1,
      Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left]
    intro u v huv off ⟨hoff1, hofflt⟩
    have hduv : 1 ≤ d s(u, v) := hd huv
    have hoffle : off ≤ min k (off + d s(u, v) - 1) := by omega
    have hminle : min k (off + d s(u, v) - 1) ≤ k := Nat.min_le_left _ _
    have hbw_can : ∀ x : V, ∀ r, r < numBlocks k (w x) →
        (r < numBlocks k (w x) - 1 ∨ numBlocks k (w x) = 1) →
        ∀ j, blockStart (w x) r ≤ j → j ≤ blockEnd k (w x) r →
          (σ₀ (.range x j (blockEnd k (w x) r)) = true ↔
            j ≤ c x ∧ c x ≤ blockEnd k (w x) r) := by
      intro x _ _ _ j _ _; simp [σ₀, canonicalAssignX]
    have hfw_can : ∀ x : V, ∀ r, 0 < r → r < numBlocks k (w x) →
        ∀ j, blockStart (w x) r ≤ j → j ≤ blockEnd k (w x) r →
          (σ₀ (.range x (blockStart (w x) r) j) = true ↔
            blockStart (w x) r ≤ c x ∧ c x ≤ j) := by
      intro x _ _ _ j _ _; simp [σ₀, canonicalAssignX]
    obtain ⟨hru, hnestu⟩ := rangeDecomp_correct (hw u) hoff1 hoffle hminle (hpos u) (hle u)
      (hbw_can u) (hfw_can u)
    obtain ⟨hrv, hnestv⟩ := rangeDecomp_correct (hw v) hoff1 hoffle hminle (hpos v) (hle v)
      (hbw_can v) (hfw_can v)
    have hterm_val : ∀ (x : V) (t : RangeTerm), σ (termVarXa x t) = evalRangeTerm σ₀ x t := by
      intro x t
      cases t <;> rfl
    refine ⟨⟨fun t₁ ht₁ ↦ ?_, fun t₂ ht₂ ↦ ?_⟩, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    · cases t₁ with
      | single _ _ => simp [termDefClausesXa]
      | sub a b a' b' =>
        rw [termDefClausesXa, xaSubClauses_eval_iff]
        exact ⟨hnestu a b a' b' ht₁, rfl⟩
    · cases t₂ with
      | single _ _ => simp [termDefClausesXa]
      | sub a b a' b' =>
        rw [termDefClausesXa, xaSubClauses_eval_iff]
        exact ⟨hnestv a b a' b' ht₂, rfl⟩
    · change σ (termVarXa u t₁) = false ∨ σ (termVarXa v t₂) = false
      rw [hterm_val u t₁, hterm_val v t₂]
      by_cases h1 : evalRangeTerm σ₀ u t₁ = true
      · right
        refine Bool.eq_false_iff.2 fun h2 ↦ ?_
        have hcu := hru.1 ⟨t₁, ht₁, h1⟩
        have hcv := hrv.1 ⟨t₂, ht₂, h2⟩
        have hwin := (eq_block_dist_clamped_iff (hpos u) (hle u) (hpos v) (hle v) hduv).1
          (hdist huv)
        exact hwin off hoff1 (by omega) ⟨hcu.1, hcu.2, hcv.1, hcv.2⟩
      · left
        exact Bool.eq_false_iff.2 h1

/-- Correctness of the auxiliary-variable block encoding `Xa` (Section 4.5): for any finite graph
`G` with positive edge weights `d`, any positive width strategy `w`, and any span bound `k`,
`encodeXa G d w k` is satisfiable iff a valid BCP coloring of span `≤ k` exists. -/
theorem encodeXa_satisfiable_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : Sym2 V → ℕ} (hd : ∀ ⦃u v : V⦄, G.Adj u v → 1 ≤ d s(u, v))
    {w : V → ℕ} (hw : ∀ u, 1 ≤ w u) {k : ℕ} :
    (encodeXa G d w k).Satisfiable ↔ HasValidBCPColoring G d k := by
  rw [hasValidBCPColoring_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨c, hvalid, hle, _⟩ := eval_encodeXa_sound hd hw hσ
    exact ⟨c, hvalid, hle⟩
  · rintro ⟨c, hvalid, hle⟩
    exact ⟨canonicalAssignXa c, eval_encodeXa_complete hd hw hvalid hle⟩

end Papers.arxiv_2602_08423
