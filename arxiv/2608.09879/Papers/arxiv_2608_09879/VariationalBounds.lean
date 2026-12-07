module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian M. Cioabă, Abhay Jayarajan, M.
   Rajesh Kannan, Rahul Roy, "Maximizing the algebraic connectivity of graphs of given order and
   size: a proof of a conjecture of Kolokolnikov", arXiv:2608.09879 (v2),
   https://arxiv.org/abs/2608.09879. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.AlgebraicConnectivity.VertexDeletion
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Papers.arxiv_2608_09879.Preliminaries

/-!
# Variational Bounds, Cut Inequalities, and Degree Observations (`arXiv:2608.09879v2`)

This module formalizes the variational spectral tools and degree-excess identities used in the
proof of Kolokolnikov's conjecture (`arXiv:2608.09879v2`):
- Fiedler's all-pairs variational characterization (`isLeast_allPairsRayleigh`,
  `algebraicConnectivity_le_allPairsRayleigh`, `algebraicConnectivity_lt_of_allPairs_lt`).
- The Lin–Miao three-partition bound (`sum_adj_sq_of_three_partition`,
  `algebraicConnectivity_le_threePart_bound`) and quadratic polynomial tests
  (`algebraicConnectivity_le_of_threePartPoly_nonpos`,
  `algebraicConnectivity_lt_of_threePartPoly_neg`).
- The Liu–Hong–Gu–Lai disjoint-subset cut inequality
  (`edgeCountBetween_sq_ge_of_algebraicConnectivity_ge`,
  `edgeCountBetween_pos_of_lt_algebraicConnectivity`,
  `edgeCountBetween_pos_of_two_lt_algebraicConnectivity`).
- Minimum-degree and degree-excess observations on $(n, 2n - 4)$ graphs (Observations 4.1–4.3):
  `algebraicConnectivity_le_degree_of_ne_top`,
  `algebraicConnectivity_le_two_of_exists_degree_le_two`,
  `exists_degree_le_three_of_card_edgeFinset_eq`,
  `forall_three_le_degree_and_exists_degree_eq_three_of_two_lt_algebraicConnectivity`,
  `eight_le_card_degThreeSet`, `sum_degree_sub_four_eq_card_degThreeSet_sub_eight`.

## Source correspondence

- Section 2 (`document.tex`, lines 206–264): Theorem 2.1, Theorem 2.2, Remark 2.1, Theorem 2.3.
- Section 4 (`document.tex`, lines 375–409): Observations 4.1–4.3.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_09879

/-! ### 1. Fiedler's All-Pairs Variational Characterization -/

section AllPairsVariational

variable {V : Type*} [Fintype V]

/-- Squared coordinate difference $(x_a - x_b)^2$ lifted to unordered pairs `Sym2 V`. -/
def sym2SqDiff {V : Type*} (x : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun a b ↦ (x a - x b) ^ 2, fun a b ↦ by ring⟩

lemma sym2SqDiff_def {V : Type*} (x : V → ℝ) :
    sym2SqDiff x = Sym2.lift ⟨fun a b ↦ (x a - x b) ^ 2, fun a b ↦ by ring⟩ :=
  rfl

/-- Pointwise evaluation of `sym2SqDiff` on an unordered pair `s(a, b)`. -/
@[simp, grind =]
lemma sym2SqDiff_mk {V : Type*} (x : V → ℝ) (a b : V) :
    sym2SqDiff x s(a, b) = (x a - x b) ^ 2 :=
  rfl

/-- Diagonal unordered pairs have zero squared difference. -/
lemma sym2SqDiff_diag {V : Type*} (x : V → ℝ) (a : V) :
    sym2SqDiff x s(a, a) = 0 := by
  simp

private lemma sum_sum_eq_two_mul_sum_sym2 (f : V → V → ℝ)
    (hsymm : ∀ a b : V, f a b = f b a) (hdiag : ∀ a : V, f a a = 0) :
    ∑ a : V, ∑ b : V, f a b = 2 * ∑ e : Sym2 V, Sym2.lift ⟨f, hsymm⟩ e := by
  classical
  rw [← Finset.sum_product']
  have hfib :
      ∑ ab ∈ (Finset.univ : Finset (V × V)), f ab.1 ab.2 =
        ∑ e ∈ (Finset.univ : Finset (Sym2 V)),
          ∑ ab ∈ Finset.univ.filter (fun ab : V × V ↦ s(ab.1, ab.2) = e), f ab.1 ab.2 := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  change ∑ ab ∈ (Finset.univ : Finset (V × V)), f ab.1 ab.2 = _
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    by_cases hab : a = b
    · subst hab
      simp only [Sym2.lift_mk, hdiag, mul_zero]
      refine Finset.sum_eq_zero fun ab hab_mem ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff] at hab_mem
      rcases hab_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, hdiag]
    · have hset :
          Finset.univ.filter (fun ab : V × V ↦ s(ab.1, ab.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      rw [hset, Finset.sum_pair (fun h ↦ hab (Prod.mk.inj h).1), Sym2.lift_mk, hsymm b a]
      ring

/-- Expressing the sum of `sym2SqDiff x` over `G.edgeFinset` as half the ordered adjacency sum. -/
theorem sum_edgeFinset_sym2SqDiff_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    ∑ e ∈ G.edgeFinset, sym2SqDiff x e =
      (1 / 2 : ℝ) * ∑ a : V, ∑ b : V, if G.Adj a b then (x a - x b) ^ 2 else 0 := by
  classical
  let f : V → V → ℝ := fun a b ↦ if G.Adj a b then (x a - x b) ^ 2 else 0
  have hsymm : ∀ a b : V, f a b = f b a := fun a b ↦ by
    dsimp [f]
    by_cases h : G.Adj a b
    · simp [h, h.symm]; ring
    · have h' : ¬ G.Adj b a := fun hba ↦ h hba.symm
      simp [h, h']
  have hdiag : ∀ a : V, f a a = 0 := fun a ↦ by simp [f]
  have hdouble := sum_sum_eq_two_mul_sum_sym2 f hsymm hdiag
  have hfilter :
      ∑ e : Sym2 V, Sym2.lift ⟨f, hsymm⟩ e = ∑ e ∈ G.edgeFinset, sym2SqDiff x e := by
    rw [← Finset.sum_subset (Finset.subset_univ G.edgeFinset)]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
        simp [f, hadj]
    · intro e _ he
      induction e using Sym2.ind with
      | _ a b =>
        have hnadj : ¬ G.Adj a b := fun h ↦ he (G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr h))
        simp [f, hnadj]
  change ∑ e ∈ G.edgeFinset, sym2SqDiff x e = (1 / 2 : ℝ) * ∑ a : V, ∑ b : V, f a b
  rw [hdouble, hfilter]
  ring

/-- Expressing the sum of `sym2SqDiff x` over unordered pairs as half the double vertex sum. -/
theorem sum_filter_not_isDiag_sym2SqDiff_eq [DecidableEq V] (x : V → ℝ) :
    ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag), sym2SqDiff x e =
      (1 / 2 : ℝ) * ∑ a : V, ∑ b : V, (x a - x b) ^ 2 := by
  have hdouble :=
    sum_sum_eq_two_mul_sum_sym2 (fun a b : V ↦ (x a - x b) ^ 2) (fun a b ↦ by ring)
      (fun a ↦ by ring)
  have hfilter :
      ∑ e : Sym2 V, sym2SqDiff x e =
        ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag), sym2SqDiff x e := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Classical.not_not] at he
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at he
      subst he
      simp
  rw [← hfilter, sym2SqDiff_def, hdouble]
  ring

/-- Fiedler's all-pairs Rayleigh quotient
$\frac{|V| \sum_{ij \in E(G)} (x_i - x_j)^2}{\sum_{\{i, j\} \subseteq V} (x_i - x_j)^2}$. -/
noncomputable def allPairsRayleigh [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) : ℝ :=
  ((Fintype.card V : ℝ) * ∑ e ∈ G.edgeFinset, sym2SqDiff x e) /
    ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag), sym2SqDiff x e

/-- Definitional unfolding of `allPairsRayleigh`. -/
lemma allPairsRayleigh_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    allPairsRayleigh G x =
      ((Fintype.card V : ℝ) * ∑ e ∈ G.edgeFinset, sym2SqDiff x e) /
        ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag), sym2SqDiff x e :=
  rfl

private lemma sum_pairs_sq_eq_card_mul_centered (x : V → ℝ) :
    let μ : ℝ := (∑ a : V, x a) / (Fintype.card V : ℝ)
    ∑ a : V, ∑ b : V, (x a - x b) ^ 2 =
      2 * (Fintype.card V : ℝ) * ∑ a : V, (x a - μ) ^ 2 := by
  intro μ
  by_cases hne : Nonempty V
  · have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let u : V → ℝ := fun a ↦ x a - μ
    have hu_sum : ∑ a : V, u a = 0 := by
      simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, μ]
      field_simp
      ring
    have hdiff : ∀ a b : V, (x a - x b) ^ 2 = u a ^ 2 - 2 * (u a * u b) + u b ^ 2 :=
      fun a b ↦ by dsimp [u]; ring
    simp_rw [hdiff, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ a : V, ∑ _b : V, u a ^ 2 = (Fintype.card V : ℝ) * ∑ a : V, u a ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have h2 : ∑ a : V, ∑ b : V, 2 * (u a * u b) = 0 := by
      calc
        ∑ a : V, ∑ b : V, 2 * (u a * u b) = ∑ a : V, 2 * u a * ∑ b : V, u b := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
        _ = 0 := by simp [hu_sum]
    have h3 : ∑ _a : V, ∑ b : V, u b ^ 2 = (Fintype.card V : ℝ) * ∑ b : V, u b ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h1, h2, h3]
    dsimp [u]
    ring
  · have : IsEmpty V := not_nonempty_iff.mp hne
    simp

/-- Strict positivity of the all-pairs squared-difference sum for nonconstant `x`. -/
lemma sum_pairs_sq_pos {x : V → ℝ} (hx : ∃ a b : V, x a ≠ x b) :
    0 < (1 / 2 : ℝ) * ∑ a : V, ∑ b : V, (x a - x b) ^ 2 := by
  obtain ⟨a₀, b₀, hab⟩ := hx
  refine mul_pos (by norm_num) ?_
  refine Finset.sum_pos' (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _)
    ⟨a₀, Finset.mem_univ a₀, ?_⟩
  exact Finset.sum_pos' (fun b _ ↦ sq_nonneg _)
    ⟨b₀, Finset.mem_univ b₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hab)⟩

/-- Strict positivity of the denominator of `allPairsRayleigh` for nonconstant `x`. -/
lemma sum_filter_not_isDiag_sym2SqDiff_pos [DecidableEq V] {x : V → ℝ}
    (hx : ∃ a b : V, x a ≠ x b) :
    0 < ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag), sym2SqDiff x e := by
  rw [sum_filter_not_isDiag_sym2SqDiff_eq]
  exact sum_pairs_sq_pos hx

/-- Clearing-denominators form of Fiedler's all-pairs variational inequality. -/
theorem algebraicConnectivity_mul_sum_pairs_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) :
    G.algebraicConnectivity * ((1 / 2 : ℝ) * ∑ a : V, ∑ b : V, (x a - x b) ^ 2) ≤
      (Fintype.card V : ℝ) *
        ((1 / 2 : ℝ) * ∑ a : V, ∑ b : V, if G.Adj a b then (x a - x b) ^ 2 else 0) := by
  by_cases hne : Nonempty V
  · have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let μ : ℝ := (∑ a : V, x a) / (Fintype.card V : ℝ)
    let u : V → ℝ := fun a ↦ x a - μ
    have hu_sum : ∑ a : V, u a = 0 := by
      simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, μ]
      field_simp
      ring
    have hle := SimpleGraph.algebraicConnectivity_mul_sum_sq_le G hu_sum
    have hshift : ∀ a b : V, u a - u b = x a - x b := fun a b ↦ by dsimp [u]; ring
    simp_rw [hshift] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (Fintype.card V))
    rw [sum_pairs_sq_eq_card_mul_centered x]
    dsimp [u] at hmul
    linarith
  · have : IsEmpty V := not_nonempty_iff.mp hne
    simp

/-- Clearing-denominators form of Fiedler's all-pairs Rayleigh bound over `Sym2 V`. -/
theorem algebraicConnectivity_mul_sum_allPairs_le [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) :
    G.algebraicConnectivity *
        ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag), sym2SqDiff x e ≤
      (Fintype.card V : ℝ) * ∑ e ∈ G.edgeFinset, sym2SqDiff x e := by
  rw [sum_filter_not_isDiag_sym2SqDiff_eq, sum_edgeFinset_sym2SqDiff_eq]
  exact algebraicConnectivity_mul_sum_pairs_le G x

/-- Upper bound `G.algebraicConnectivity ≤ allPairsRayleigh G x` for any nonconstant vector `x`. -/
theorem algebraicConnectivity_le_allPairsRayleigh [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V → ℝ} (hx : ∃ a b : V, x a ≠ x b) :
    G.algebraicConnectivity ≤ allPairsRayleigh G x := by
  rw [allPairsRayleigh_def, le_div_iff₀ (sum_filter_not_isDiag_sym2SqDiff_pos hx)]
  exact algebraicConnectivity_mul_sum_allPairs_le G x

/-- Strict upper-bound principle for `G.algebraicConnectivity` via an all-pairs test vector. -/
theorem algebraicConnectivity_lt_of_allPairs_lt [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V → ℝ} {c : ℝ} (hx : ∃ a b : V, x a ≠ x b)
    (hlt : (Fintype.card V : ℝ) * ∑ e ∈ G.edgeFinset, sym2SqDiff x e <
      c * ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag), sym2SqDiff x e) :
    G.algebraicConnectivity < c := by
  have hpos := sum_filter_not_isDiag_sym2SqDiff_pos hx
  have hle := algebraicConnectivity_mul_sum_allPairs_le G x
  exact lt_of_mul_lt_mul_right (hle.trans_lt hlt) hpos.le

/-- Fiedler's all-pairs variational characterization: on a nontrivial finite vertex type `V`,
`G.algebraicConnectivity` is the least value of `allPairsRayleigh G x` over all nonconstant
vectors `x : V → ℝ`. -/
theorem isLeast_allPairsRayleigh [DecidableEq V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsLeast {r : ℝ | ∃ x : V → ℝ, (∃ a b : V, x a ≠ x b) ∧ r = allPairsRayleigh G x}
      G.algebraicConnectivity := by
  refine ⟨?_, fun r ⟨x, hx, hr⟩ ↦ hr ▸ algebraicConnectivity_le_allPairsRayleigh G hx⟩
  obtain ⟨u, hu1, hu0, heq⟩ := (SimpleGraph.isLeast_algebraicConnectivity G).1
  have hnc : ∃ a b : V, u a ≠ u b := by
    by_contra hconst
    push Not at hconst
    obtain ⟨a₀⟩ := (inferInstance : Nonempty V)
    have hall : ∀ a : V, u a = u a₀ := fun a ↦ hconst a a₀
    have hsum0 : (Fintype.card V : ℝ) * u a₀ = 0 := by simpa [hall, nsmul_eq_mul] using hu0
    have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hua0 : u a₀ = 0 := (mul_eq_zero.mp hsum0).resolve_left hn0
    have hsq0 : ∑ a : V, u a ^ 2 = 0 := by simp [hall, hua0]
    linarith
  refine ⟨u, hnc, ?_⟩
  rw [allPairsRayleigh_def, sum_edgeFinset_sym2SqDiff_eq, sum_filter_not_isDiag_sym2SqDiff_eq,
    ← heq, sum_pairs_sq_eq_card_mul_centered u]
  have hμ : (∑ a : V, u a) / (Fintype.card V : ℝ) = 0 := by simp [hu0]
  simp only [hμ, sub_zero, hu1]
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- Infimum formulation of `isLeast_allPairsRayleigh` on any finite vertex type. -/
theorem algebraicConnectivity_eq_sInf_allPairsRayleigh [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.algebraicConnectivity =
      sInf {r : ℝ | ∃ x : V → ℝ, (∃ a b : V, x a ≠ x b) ∧ r = allPairsRayleigh G x} := by
  by_cases hsub : Subsingleton V
  · rw [SimpleGraph.algebraicConnectivity_of_subsingleton]
    have hempty :
        {r : ℝ | ∃ x : V → ℝ, (∃ a b : V, x a ≠ x b) ∧ r = allPairsRayleigh G x} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x ⟨a, b, hab⟩
      exact False.elim (hab (congrArg x (Subsingleton.elim a b)))
    rw [hempty, Real.sInf_empty]
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    exact (isLeast_allPairsRayleigh G).csInf_eq.symm

end AllPairsVariational

/-! ### 2. Three-Partition Bound and Disjoint-Subset Cut Inequality -/

section PartitionAndCutBounds

variable {V : Type*} [Fintype V]

/-- For any partition of `V` into pairwise disjoint subsets `V₁`, `V₂`, `V₃` and any vector
`u : V → ℝ` taking constant values `c₁`, `c₂`, `c₃` on `V₁`, `V₂`, `V₃`, the Laplacian quadratic
form `(1 / 2) * ∑ x, ∑ y, if G.Adj x y then (u x - u y) ^ 2 else 0` equals
`e(V₁, V₂) (c₁ - c₂)^2 + e(V₁, V₃) (c₁ - c₃)^2 + e(V₂, V₃) (c₂ - c₃)^2`. -/
theorem sum_adj_sq_of_three_partition [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {V₁ V₂ V₃ : Finset V} (h₁₂ : Disjoint V₁ V₂)
    (h₁₃ : Disjoint V₁ V₃) (h₂₃ : Disjoint V₂ V₃) (huniv : V₁ ∪ V₂ ∪ V₃ = Finset.univ)
    {u : V → ℝ} {c₁ c₂ c₃ : ℝ} (hc₁ : ∀ v ∈ V₁, u v = c₁) (hc₂ : ∀ v ∈ V₂, u v = c₂)
    (hc₃ : ∀ v ∈ V₃, u v = c₃) :
    (1 / 2 : ℝ) * (∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0) =
      (edgeCountBetween G V₁ V₂ : ℝ) * (c₁ - c₂) ^ 2 +
        (edgeCountBetween G V₁ V₃ : ℝ) * (c₁ - c₃) ^ 2 +
        (edgeCountBetween G V₂ V₃ : ℝ) * (c₂ - c₃) ^ 2 := by
  let F : V → V → ℝ := fun x y ↦ if G.Adj x y then (u x - u y) ^ 2 else 0
  have hsplit : ∀ f : V → ℝ, ∑ x : V, f x = (∑ x ∈ V₁, f x) + (∑ x ∈ V₂, f x) + ∑ x ∈ V₃, f x := by
    intro f
    have h₁₂_₃ : Disjoint (V₁ ∪ V₂) V₃ := Finset.disjoint_union_left.mpr ⟨h₁₃, h₂₃⟩
    rw [← Finset.sum_union h₁₂, ← Finset.sum_union h₁₂_₃, huniv]
  have hdiag : ∀ (A : Finset V) (c : ℝ), (∀ v ∈ A, u v = c) →
      ∑ x ∈ A, ∑ y ∈ A, F x y = 0 := fun A c hc ↦
    Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ by simp [F, hc x hx, hc y hy]
  have hoff : ∀ (A B : Finset V) (cA cB : ℝ), Disjoint A B → (∀ v ∈ A, u v = cA) →
      (∀ v ∈ B, u v = cB) →
      ∑ x ∈ A, ∑ y ∈ B, F x y = (edgeCountBetween G A B : ℝ) * (cA - cB) ^ 2 := by
    intro A B cA cB hAB hcA hcB
    have hcongr : ∑ x ∈ A, ∑ y ∈ B, F x y =
        ∑ x ∈ A, ∑ y ∈ B, (if G.Adj x y then (1 : ℝ) else 0) * (cA - cB) ^ 2 := by
      refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
      simp only [F, hcA x hx, hcB y hy]
      split_ifs <;> ring
    rw [hcongr]
    simp_rw [← Finset.sum_mul]
    rw [← Finset.sum_product', Finset.sum_boole,
      ← edgeCountBetween_eq_card_filter_product_of_disjoint G hAB]
  have houter := hsplit (fun x ↦ ∑ y : V, F x y)
  have hinner : ∀ x : V,
      ∑ y : V, F x y = (∑ y ∈ V₁, F x y) + (∑ y ∈ V₂, F x y) + ∑ y ∈ V₃, F x y :=
    fun x ↦ hsplit (F x)
  have hexpand :
      ∑ x : V, ∑ y : V, F x y =
        (∑ x ∈ V₁, ∑ y ∈ V₁, F x y) + (∑ x ∈ V₁, ∑ y ∈ V₂, F x y) +
          (∑ x ∈ V₁, ∑ y ∈ V₃, F x y) + (∑ x ∈ V₂, ∑ y ∈ V₁, F x y) +
          (∑ x ∈ V₂, ∑ y ∈ V₂, F x y) + (∑ x ∈ V₂, ∑ y ∈ V₃, F x y) +
          (∑ x ∈ V₃, ∑ y ∈ V₁, F x y) + (∑ x ∈ V₃, ∑ y ∈ V₂, F x y) +
          ∑ x ∈ V₃, ∑ y ∈ V₃, F x y := by
    rw [houter]
    simp_rw [hinner, Finset.sum_add_distrib]
    ring
  change (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, F x y = _
  rw [hexpand, hdiag V₁ c₁ hc₁, hdiag V₂ c₂ hc₂, hdiag V₃ c₃ hc₃,
    hoff V₁ V₂ c₁ c₂ h₁₂ hc₁ hc₂, hoff V₂ V₁ c₂ c₁ h₁₂.symm hc₂ hc₁,
    hoff V₁ V₃ c₁ c₃ h₁₃ hc₁ hc₃, hoff V₃ V₁ c₃ c₁ h₁₃.symm hc₃ hc₁,
    hoff V₂ V₃ c₂ c₃ h₂₃ hc₂ hc₃, hoff V₃ V₂ c₃ c₂ h₂₃.symm hc₃ hc₂,
    edgeCountBetween_comm G V₂ V₁, edgeCountBetween_comm G V₃ V₁, edgeCountBetween_comm G V₃ V₂]
  ring

/-- The leading coefficient $\alpha = |V_1| |V_2| |V_3|$ in the three-partition bound. -/
def threePartAlpha {V : Type*} (V₁ V₂ V₃ : Finset V) : ℝ :=
  (V₁.card : ℝ) * (V₂.card : ℝ) * (V₃.card : ℝ)

/-- Definitional unfolding of `threePartAlpha`. -/
lemma threePartAlpha_def {V : Type*} (V₁ V₂ V₃ : Finset V) :
    threePartAlpha V₁ V₂ V₃ = (V₁.card : ℝ) * (V₂.card : ℝ) * (V₃.card : ℝ) :=
  rfl

/-- The linear coefficient $\beta$ in the three-partition bound. -/
noncomputable def threePartBeta [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₁ V₂ V₃ : Finset V) : ℝ :=
  ((edgeCountBetween G V₁ V₂ : ℝ) + (edgeCountBetween G V₁ V₃ : ℝ)) *
      (V₂.card : ℝ) * (V₃.card : ℝ) +
    ((edgeCountBetween G V₁ V₃ : ℝ) + (edgeCountBetween G V₂ V₃ : ℝ)) *
      (V₁.card : ℝ) * (V₂.card : ℝ) +
    ((edgeCountBetween G V₁ V₂ : ℝ) + (edgeCountBetween G V₂ V₃ : ℝ)) *
      (V₁.card : ℝ) * (V₃.card : ℝ)

/-- Definitional unfolding of `threePartBeta`. -/
lemma threePartBeta_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₁ V₂ V₃ : Finset V) :
    threePartBeta G V₁ V₂ V₃ =
      ((edgeCountBetween G V₁ V₂ : ℝ) + (edgeCountBetween G V₁ V₃ : ℝ)) *
          (V₂.card : ℝ) * (V₃.card : ℝ) +
        ((edgeCountBetween G V₁ V₃ : ℝ) + (edgeCountBetween G V₂ V₃ : ℝ)) *
          (V₁.card : ℝ) * (V₂.card : ℝ) +
        ((edgeCountBetween G V₁ V₂ : ℝ) + (edgeCountBetween G V₂ V₃ : ℝ)) *
          (V₁.card : ℝ) * (V₃.card : ℝ) :=
  rfl

/-- The constant term $\gamma = |V| (t_1 t_2 + t_2 t_3 + t_1 t_3)$ in the three-partition bound. -/
noncomputable def threePartGamma [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₁ V₂ V₃ : Finset V) : ℝ :=
  (Fintype.card V : ℝ) *
    ((edgeCountBetween G V₁ V₂ : ℝ) * (edgeCountBetween G V₁ V₃ : ℝ) +
      (edgeCountBetween G V₁ V₃ : ℝ) * (edgeCountBetween G V₂ V₃ : ℝ) +
      (edgeCountBetween G V₁ V₂ : ℝ) * (edgeCountBetween G V₂ V₃ : ℝ))

/-- Definitional unfolding of `threePartGamma`. -/
lemma threePartGamma_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₁ V₂ V₃ : Finset V) :
    threePartGamma G V₁ V₂ V₃ =
      (Fintype.card V : ℝ) *
        ((edgeCountBetween G V₁ V₂ : ℝ) * (edgeCountBetween G V₁ V₃ : ℝ) +
          (edgeCountBetween G V₁ V₃ : ℝ) * (edgeCountBetween G V₂ V₃ : ℝ) +
          (edgeCountBetween G V₁ V₂ : ℝ) * (edgeCountBetween G V₂ V₃ : ℝ)) :=
  rfl

/-- The quadratic polynomial $p(y) = \alpha y^2 - \beta y + \gamma$ for `(V₁, V₂, V₃)`. -/
noncomputable def threePartPoly [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₁ V₂ V₃ : Finset V) (y : ℝ) : ℝ :=
  threePartAlpha V₁ V₂ V₃ * y ^ 2 - threePartBeta G V₁ V₂ V₃ * y + threePartGamma G V₁ V₂ V₃

/-- Definitional unfolding of `threePartPoly`. -/
lemma threePartPoly_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₁ V₂ V₃ : Finset V) (y : ℝ) :
    threePartPoly G V₁ V₂ V₃ y =
      threePartAlpha V₁ V₂ V₃ * y ^ 2 - threePartBeta G V₁ V₂ V₃ * y +
        threePartGamma G V₁ V₂ V₃ :=
  rfl

/-- Discriminant nonnegativity $\beta^2 - 4 \alpha \gamma \ge 0$ for any three-partition. -/
theorem threePart_discriminant_nonneg [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {V₁ V₂ V₃ : Finset V} (h₁ : V₁.Nonempty) (h₂ : V₂.Nonempty) (h₃ : V₃.Nonempty)
    (h₁₂ : Disjoint V₁ V₂) (h₁₃ : Disjoint V₁ V₃) (h₂₃ : Disjoint V₂ V₃)
    (huniv : V₁ ∪ V₂ ∪ V₃ = Finset.univ) :
    0 ≤ threePartBeta G V₁ V₂ V₃ ^ 2 - 4 * threePartAlpha V₁ V₂ V₃ * threePartGamma G V₁ V₂ V₃ := by
  have hcard : V₁.card + V₂.card + V₃.card = Fintype.card V := by
    have h₁₂_₃ : Disjoint (V₁ ∪ V₂) V₃ := Finset.disjoint_union_left.mpr ⟨h₁₃, h₂₃⟩
    rw [← Finset.card_univ, ← huniv, Finset.card_union_of_disjoint h₁₂_₃,
      Finset.card_union_of_disjoint h₁₂]
  set n₁ : ℝ := (V₁.card : ℝ)
  set n₂ : ℝ := (V₂.card : ℝ)
  set n₃ : ℝ := (V₃.card : ℝ)
  set t₁ : ℝ := (edgeCountBetween G V₁ V₂ : ℝ)
  set t₂ : ℝ := (edgeCountBetween G V₁ V₃ : ℝ)
  set t₃ : ℝ := (edgeCountBetween G V₂ V₃ : ℝ)
  have hn₁ : 0 < n₁ := Nat.cast_pos.mpr h₁.card_pos
  have hn₂ : 0 < n₂ := Nat.cast_pos.mpr h₂.card_pos
  have hn₃ : 0 < n₃ := Nat.cast_pos.mpr h₃.card_pos
  have hn_eq : (Fintype.card V : ℝ) = n₁ + n₂ + n₃ := by
    have hc : (Fintype.card V : ℝ) = (V₁.card : ℝ) + (V₂.card : ℝ) + (V₃.card : ℝ) := by
      exact_mod_cast hcard.symm
    exact hc
  have hsum12 : 0 < n₁ + n₂ := by linarith
  have hident :
      (n₁ + n₂) ^ 2 *
          (threePartBeta G V₁ V₂ V₃ ^ 2 -
            4 * threePartAlpha V₁ V₂ V₃ * threePartGamma G V₁ V₂ V₃) =
        (n₃ * (t₁ * (n₁ + n₂) ^ 2 + t₂ * n₂ ^ 2 + t₃ * n₁ ^ 2) -
            n₁ * n₂ * (t₂ + t₃) * (n₁ + n₂ + n₃)) ^ 2 +
          4 * n₁ * n₂ * n₃ * (n₁ + n₂ + n₃) * (t₂ * n₂ - t₃ * n₁) ^ 2 := by
    rw [threePartAlpha_def, threePartBeta_def, threePartGamma_def, hn_eq]
    ring
  have hrhs :
      0 ≤ (n₃ * (t₁ * (n₁ + n₂) ^ 2 + t₂ * n₂ ^ 2 + t₃ * n₁ ^ 2) -
            n₁ * n₂ * (t₂ + t₃) * (n₁ + n₂ + n₃)) ^ 2 +
          4 * n₁ * n₂ * n₃ * (n₁ + n₂ + n₃) * (t₂ * n₂ - t₃ * n₁) ^ 2 := by
    positivity
  rw [← hident] at hrhs
  exact nonneg_of_mul_nonneg_right hrhs (pow_pos hsum12 2)

/-- Lin–Miao three-partition upper bound: for any partition $(V_1, V_2, V_3)$ of $V$ into nonempty
pairwise disjoint subsets, $a(G) \le \frac{\beta - \sqrt{\beta^2 - 4 \alpha \gamma}}{2 \alpha}$. -/
theorem algebraicConnectivity_le_threePart_bound [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {V₁ V₂ V₃ : Finset V} (h₁ : V₁.Nonempty) (h₂ : V₂.Nonempty)
    (h₃ : V₃.Nonempty) (h₁₂ : Disjoint V₁ V₂) (h₁₃ : Disjoint V₁ V₃) (h₂₃ : Disjoint V₂ V₃)
    (huniv : V₁ ∪ V₂ ∪ V₃ = Finset.univ) :
    G.algebraicConnectivity ≤
      (threePartBeta G V₁ V₂ V₃ -
          Real.sqrt (threePartBeta G V₁ V₂ V₃ ^ 2 -
            4 * threePartAlpha V₁ V₂ V₃ * threePartGamma G V₁ V₂ V₃)) /
        (2 * threePartAlpha V₁ V₂ V₃) := by
  have hcard : V₁.card + V₂.card + V₃.card = Fintype.card V := by
    have h₁₂_₃ : Disjoint (V₁ ∪ V₂) V₃ := Finset.disjoint_union_left.mpr ⟨h₁₃, h₂₃⟩
    rw [← Finset.card_univ, ← huniv, Finset.card_union_of_disjoint h₁₂_₃,
      Finset.card_union_of_disjoint h₁₂]
  set n₁ : ℝ := (V₁.card : ℝ)
  set n₂ : ℝ := (V₂.card : ℝ)
  set n₃ : ℝ := (V₃.card : ℝ)
  set n : ℝ := (Fintype.card V : ℝ)
  set t₁ : ℝ := (edgeCountBetween G V₁ V₂ : ℝ)
  set t₂ : ℝ := (edgeCountBetween G V₁ V₃ : ℝ)
  set t₃ : ℝ := (edgeCountBetween G V₂ V₃ : ℝ)
  have hn₁ : 0 < n₁ := Nat.cast_pos.mpr h₁.card_pos
  have hn₂ : 0 < n₂ := Nat.cast_pos.mpr h₂.card_pos
  have hn₃ : 0 < n₃ := Nat.cast_pos.mpr h₃.card_pos
  have hn_eq : n = n₁ + n₂ + n₃ := by
    have hc : (Fintype.card V : ℝ) = (V₁.card : ℝ) + (V₂.card : ℝ) + (V₃.card : ℝ) := by
      exact_mod_cast hcard.symm
    exact hc
  have hn : 0 < n := by linarith
  have hn12 : 0 < n₁ + n₂ := by linarith
  set S₁ : ℝ := n₁ * n₂ * (n₁ + n₂)
  set S₂ : ℝ := n * n₃ * (n₁ + n₂)
  have hS₁_pos : 0 < S₁ := by positivity
  have hS₂_pos : 0 < S₂ := by positivity
  set s₁ : ℝ := Real.sqrt S₁
  set s₂ : ℝ := Real.sqrt S₂
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr hS₁_pos
  have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr hS₂_pos
  have hs₁_sq : s₁ ^ 2 = S₁ := Real.sq_sqrt hS₁_pos.le
  have hs₂_sq : s₂ ^ 2 = S₂ := Real.sq_sqrt hS₂_pos.le
  set p₁₁ : ℝ := (t₁ * (n₁ + n₂) ^ 2 + t₂ * n₂ ^ 2 + t₃ * n₁ ^ 2) / S₁
  set p₂₂ : ℝ := (t₂ + t₃) * n ^ 2 / S₂
  set p₁₂ : ℝ := (t₂ * n₂ - t₃ * n₁) * n / (s₁ * s₂)
  set α : ℝ := threePartAlpha V₁ V₂ V₃
  set β : ℝ := threePartBeta G V₁ V₂ V₃
  set γ : ℝ := threePartGamma G V₁ V₂ V₃
  have hα_pos : 0 < α := by dsimp [α]; rw [threePartAlpha_def]; positivity
  have htrace : p₁₁ + p₂₂ = β / α := by
    dsimp [p₁₁, p₂₂, S₁, S₂, α, β]
    rw [threePartAlpha_def, threePartBeta_def, hn_eq]
    have hn₁0 : n₁ ≠ 0 := hn₁.ne'
    have hn₂0 : n₂ ≠ 0 := hn₂.ne'
    have hn₃0 : n₃ ≠ 0 := hn₃.ne'
    have hn120 : n₁ + n₂ ≠ 0 := hn12.ne'
    have hnn0 : n₁ + n₂ + n₃ ≠ 0 := hn.ne' ∘ hn_eq.trans
    field_simp
    ring
  have hp₁₂_sq : p₁₂ ^ 2 = (t₂ * n₂ - t₃ * n₁) ^ 2 * n ^ 2 / (S₁ * S₂) := by
    dsimp [p₁₂]; rw [div_pow, mul_pow, mul_pow, hs₁_sq, hs₂_sq]
  have hdet : p₁₁ * p₂₂ - p₁₂ ^ 2 = γ / α := by
    rw [hp₁₂_sq]
    dsimp [p₁₁, p₂₂, α, γ]
    rw [threePartAlpha_def, threePartGamma_def, hn_eq]
    have hn₁0 : n₁ ≠ 0 := hn₁.ne'
    have hn₂0 : n₂ ≠ 0 := hn₂.ne'
    have hn₃0 : n₃ ≠ 0 := hn₃.ne'
    have hS₁0 : S₁ ≠ 0 := hS₁_pos.ne'
    have hS₂0 : S₂ ≠ 0 := hS₂_pos.ne'
    rw [div_mul_div_comm, div_sub_div_same, div_eq_div_iff (mul_ne_zero hS₁0 hS₂0)
      (mul_ne_zero (mul_ne_zero hn₁0 hn₂0) hn₃0)]
    dsimp [S₁, S₂]
    have hnr : (Fintype.card V : ℝ) = n₁ + n₂ + n₃ := hn_eq
    have hn' : n = n₁ + n₂ + n₃ := hn_eq
    rw [hnr, hn']
    ring
  set Δp : ℝ := Real.sqrt ((p₁₁ - p₂₂) ^ 2 + 4 * p₁₂ ^ 2)
  set lam : ℝ := (p₁₁ + p₂₂ - Δp) / 2
  have hΔp_sq : Δp ^ 2 = (p₁₁ - p₂₂) ^ 2 + 4 * p₁₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hexists_vec :
      ∃ a₁ a₂ : ℝ, 0 < a₁ ^ 2 + a₂ ^ 2 ∧
        p₁₁ * a₁ ^ 2 + 2 * p₁₂ * a₁ * a₂ + p₂₂ * a₂ ^ 2 = lam * (a₁ ^ 2 + a₂ ^ 2) := by
    by_cases hp₁₂0 : p₁₂ = 0
    · by_cases hp_le : p₁₁ ≤ p₂₂
      · refine ⟨1, 0, by norm_num, ?_⟩
        have hΔp_eq : Δp = p₂₂ - p₁₁ := by
          dsimp [Δp]
          rw [hp₁₂0, show (p₁₁ - p₂₂) ^ 2 + 4 * 0 ^ 2 = (p₂₂ - p₁₁) ^ 2 by ring,
            Real.sqrt_sq (sub_nonneg.mpr hp_le)]
        dsimp [lam]; rw [hp₁₂0, hΔp_eq]; ring
      · refine ⟨0, 1, by norm_num, ?_⟩
        have hΔp_eq : Δp = p₁₁ - p₂₂ := by
          dsimp [Δp]
          rw [hp₁₂0, show (p₁₁ - p₂₂) ^ 2 + 4 * 0 ^ 2 = (p₁₁ - p₂₂) ^ 2 by ring,
            Real.sqrt_sq (sub_nonneg.mpr (le_of_not_ge hp_le))]
        dsimp [lam]; rw [hp₁₂0, hΔp_eq]; ring
    · refine ⟨-p₁₂, p₁₁ - lam, ?_, ?_⟩
      · have hpos : 0 < (-p₁₂) ^ 2 := sq_pos_of_ne_zero (neg_ne_zero.mpr hp₁₂0)
        nlinarith [sq_nonneg (p₁₁ - lam)]
      · have hlam_sq : (2 * lam - (p₁₁ + p₂₂)) ^ 2 = (p₁₁ - p₂₂) ^ 2 + 4 * p₁₂ ^ 2 := by
          have h : 2 * lam - (p₁₁ + p₂₂) = -Δp := by dsimp [lam]; ring
          rw [h, neg_sq, hΔp_sq]
        have hlam_root : lam ^ 2 - (p₁₁ + p₂₂) * lam + p₁₁ * p₂₂ - p₁₂ ^ 2 = 0 := by
          linarith [hlam_sq]
        have hdiff0 :
            p₁₁ * (-p₁₂) ^ 2 + 2 * p₁₂ * (-p₁₂) * (p₁₁ - lam) + p₂₂ * (p₁₁ - lam) ^ 2 -
              lam * ((-p₁₂) ^ 2 + (p₁₁ - lam) ^ 2) = 0 := by
          calc
            p₁₁ * (-p₁₂) ^ 2 + 2 * p₁₂ * (-p₁₂) * (p₁₁ - lam) + p₂₂ * (p₁₁ - lam) ^ 2 -
                lam * ((-p₁₂) ^ 2 + (p₁₁ - lam) ^ 2) =
              (p₁₁ - lam) * (lam ^ 2 - (p₁₁ + p₂₂) * lam + p₁₁ * p₂₂ - p₁₂ ^ 2) := by ring
            _ = 0 := by rw [hlam_root, mul_zero]
        exact sub_eq_zero.mp hdiff0
  obtain ⟨a₁, a₂, ha_pos, ha_quad⟩ := hexists_vec
  let c₁ : ℝ := a₁ * (n₂ / s₁) + a₂ * (n₃ / s₂)
  let c₂ : ℝ := -a₁ * (n₁ / s₁) + a₂ * (n₃ / s₂)
  let c₃ : ℝ := -a₂ * ((n₁ + n₂) / s₂)
  let u : V → ℝ := fun v ↦ if v ∈ V₁ then c₁ else if v ∈ V₂ then c₂ else c₃
  have hc₁ : ∀ v ∈ V₁, u v = c₁ := fun v hv ↦ by simp [u, hv]
  have hc₂ : ∀ v ∈ V₂, u v = c₂ := fun v hv ↦ by
    have hv1 : v ∉ V₁ := Finset.disjoint_left.mp h₁₂.symm hv
    simp [u, hv1, hv]
  have hc₃ : ∀ v ∈ V₃, u v = c₃ := fun v hv ↦ by
    have hv1 : v ∉ V₁ := Finset.disjoint_left.mp h₁₃.symm hv
    have hv2 : v ∉ V₂ := Finset.disjoint_left.mp h₂₃.symm hv
    simp [u, hv1, hv2]
  have hsplit : ∀ f : V → ℝ, ∑ v : V, f v = (∑ v ∈ V₁, f v) + (∑ v ∈ V₂, f v) + ∑ v ∈ V₃, f v :=
    fun f ↦ by
      have h₁₂_₃ : Disjoint (V₁ ∪ V₂) V₃ := Finset.disjoint_union_left.mpr ⟨h₁₃, h₂₃⟩
      rw [← Finset.sum_union h₁₂, ← Finset.sum_union h₁₂_₃, huniv]
  have hu_sum : ∑ v : V, u v = 0 := by
    rw [hsplit u, Finset.sum_congr rfl fun v hv ↦ hc₁ v hv,
      Finset.sum_congr rfl fun v hv ↦ hc₂ v hv, Finset.sum_congr rfl fun v hv ↦ hc₃ v hv]
    simp only [Finset.sum_const, nsmul_eq_mul]
    change n₁ * c₁ + n₂ * c₂ + n₃ * c₃ = 0
    dsimp [c₁, c₂, c₃]
    have hs₁0 : s₁ ≠ 0 := hs₁_pos.ne'
    have hs₂0 : s₂ ≠ 0 := hs₂_pos.ne'
    field_simp; ring
  have hu_sq : ∑ v : V, u v ^ 2 = a₁ ^ 2 + a₂ ^ 2 := by
    rw [hsplit (fun v ↦ u v ^ 2)]
    have h1 : ∑ v ∈ V₁, u v ^ 2 = ∑ _v ∈ V₁, c₁ ^ 2 :=
      Finset.sum_congr rfl fun v hv ↦ by rw [hc₁ v hv]
    have h2 : ∑ v ∈ V₂, u v ^ 2 = ∑ _v ∈ V₂, c₂ ^ 2 :=
      Finset.sum_congr rfl fun v hv ↦ by rw [hc₂ v hv]
    have h3 : ∑ v ∈ V₃, u v ^ 2 = ∑ _v ∈ V₃, c₃ ^ 2 :=
      Finset.sum_congr rfl fun v hv ↦ by rw [hc₃ v hv]
    rw [h1, h2, h3, Finset.sum_const, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
    change n₁ * c₁ ^ 2 + n₂ * c₂ ^ 2 + n₃ * c₃ ^ 2 = a₁ ^ 2 + a₂ ^ 2
    dsimp [c₁, c₂, c₃]
    have hs₁0 : s₁ ≠ 0 := hs₁_pos.ne'
    have hs₂0 : s₂ ≠ 0 := hs₂_pos.ne'
    have hS₁0 : S₁ ≠ 0 := hS₁_pos.ne'
    have hS₂0 : S₂ ≠ 0 := hS₂_pos.ne'
    have hcross :
        n₁ * (a₁ * n₂ / s₁ + a₂ * n₃ / s₂) ^ 2 +
            n₂ * (-a₁ * n₁ / s₁ + a₂ * n₃ / s₂) ^ 2 +
            n₃ * (-a₂ * (n₁ + n₂) / s₂) ^ 2 =
          a₁ ^ 2 * (n₁ * n₂ * (n₁ + n₂)) / s₁ ^ 2 +
            a₂ ^ 2 * ((n₁ + n₂ + n₃) * n₃ * (n₁ + n₂)) / s₂ ^ 2 := by
      field_simp; ring
    have hLHS :
        n₁ * (a₁ * (n₂ / s₁) + a₂ * (n₃ / s₂)) ^ 2 +
            n₂ * (-a₁ * (n₁ / s₁) + a₂ * (n₃ / s₂)) ^ 2 +
            n₃ * (-a₂ * ((n₁ + n₂) / s₂)) ^ 2 =
          a₁ ^ 2 * (n₁ * n₂ * (n₁ + n₂)) / s₁ ^ 2 +
            a₂ ^ 2 * ((n₁ + n₂ + n₃) * n₃ * (n₁ + n₂)) / s₂ ^ 2 := by
      simpa only [mul_div_assoc'] using hcross
    rw [hLHS, hs₁_sq, hs₂_sq]
    dsimp [S₁, S₂]
    rw [← hn_eq, mul_div_cancel_right₀ _ hS₁0, mul_div_cancel_right₀ _ hS₂0]
  have hu_ray :
      (1 / 2 : ℝ) * (∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0) =
        p₁₁ * a₁ ^ 2 + 2 * p₁₂ * a₁ * a₂ + p₂₂ * a₂ ^ 2 := by
    rw [sum_adj_sq_of_three_partition G h₁₂ h₁₃ h₂₃ huniv hc₁ hc₂ hc₃]
    change t₁ * (c₁ - c₂) ^ 2 + t₂ * (c₁ - c₃) ^ 2 + t₃ * (c₂ - c₃) ^ 2 = _
    have hd12 : c₁ - c₂ = a₁ * (n₁ + n₂) / s₁ := by dsimp [c₁, c₂]; ring
    have hd13 : c₁ - c₃ = a₁ * n₂ / s₁ + a₂ * n / s₂ := by dsimp [c₁, c₃]; rw [hn_eq]; ring
    have hd23 : c₂ - c₃ = -a₁ * n₁ / s₁ + a₂ * n / s₂ := by dsimp [c₂, c₃]; rw [hn_eq]; ring
    rw [hd12, hd13, hd23]
    dsimp [p₁₁, p₂₂, p₁₂]
    have hs₁0 : s₁ ≠ 0 := hs₁_pos.ne'
    have hs₂0 : s₂ ≠ 0 := hs₂_pos.ne'
    have hS₁0 : S₁ ≠ 0 := hS₁_pos.ne'
    have hS₂0 : S₂ ≠ 0 := hS₂_pos.ne'
    have hexpand1 :
        t₁ * (a₁ * (n₁ + n₂) / s₁) ^ 2 + t₂ * (a₁ * n₂ / s₁ + a₂ * n / s₂) ^ 2 +
            t₃ * (-a₁ * n₁ / s₁ + a₂ * n / s₂) ^ 2 =
          (t₁ * (n₁ + n₂) ^ 2 + t₂ * n₂ ^ 2 + t₃ * n₁ ^ 2) / s₁ ^ 2 * a₁ ^ 2 +
            2 * ((t₂ * n₂ - t₃ * n₁) * n / (s₁ * s₂)) * a₁ * a₂ +
            ((t₂ + t₃) * n ^ 2 / s₂ ^ 2) * a₂ ^ 2 := by
      field_simp; ring
    rw [hexpand1, hs₁_sq, hs₂_sq]
  have hle_lam : G.algebraicConnectivity ≤ lam := by
    have h := SimpleGraph.algebraicConnectivity_mul_sum_sq_le G hu_sum
    rw [hu_sq, hu_ray, ha_quad] at h
    exact le_of_mul_le_mul_right h ha_pos
  have hlam_eq : lam = (β - Real.sqrt (β ^ 2 - 4 * α * γ)) / (2 * α) := by
    have hdisc_rel : (p₁₁ - p₂₂) ^ 2 + 4 * p₁₂ ^ 2 = (β ^ 2 - 4 * α * γ) / α ^ 2 := by
      have h1 : (p₁₁ - p₂₂) ^ 2 + 4 * p₁₂ ^ 2 = (p₁₁ + p₂₂) ^ 2 - 4 * (p₁₁ * p₂₂ - p₁₂ ^ 2) := by
        ring
      rw [h1, htrace, hdet]
      have hα0 : α ≠ 0 := hα_pos.ne'
      field_simp
    have hΔp_rel : Δp = Real.sqrt (β ^ 2 - 4 * α * γ) / α := by
      dsimp [Δp]
      rw [hdisc_rel, Real.sqrt_div (threePart_discriminant_nonneg G h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ huniv),
        Real.sqrt_sq hα_pos.le]
    dsimp [lam]; rw [htrace, hΔp_rel]
    have hα0 : α ≠ 0 := hα_pos.ne'
    field_simp
  exact hlam_eq ▸ hle_lam

private lemma threePartPoly_factor [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {V₁ V₂ V₃ : Finset V} (h₁ : V₁.Nonempty) (h₂ : V₂.Nonempty) (h₃ : V₃.Nonempty)
    (h₁₂ : Disjoint V₁ V₂) (h₁₃ : Disjoint V₁ V₃) (h₂₃ : Disjoint V₂ V₃)
    (huniv : V₁ ∪ V₂ ∪ V₃ = Finset.univ) (y : ℝ) :
    let α := threePartAlpha V₁ V₂ V₃
    let β := threePartBeta G V₁ V₂ V₃
    let s := Real.sqrt (β ^ 2 - 4 * α * threePartGamma G V₁ V₂ V₃)
    threePartPoly G V₁ V₂ V₃ y =
      α * (y - (β - s) / (2 * α)) * (y - (β + s) / (2 * α)) := by
  intro α β s
  have hα_pos : 0 < α := by
    dsimp [α]; rw [threePartAlpha_def]
    exact mul_pos (mul_pos (Nat.cast_pos.mpr h₁.card_pos) (Nat.cast_pos.mpr h₂.card_pos))
      (Nat.cast_pos.mpr h₃.card_pos)
  have hα0 : α ≠ 0 := hα_pos.ne'
  have hs_sq : s ^ 2 = β ^ 2 - 4 * α * threePartGamma G V₁ V₂ V₃ :=
    Real.sq_sqrt (threePart_discriminant_nonneg G h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ huniv)
  rw [threePartPoly_def]
  change α * y ^ 2 - β * y + threePartGamma G V₁ V₂ V₃ = _
  field_simp
  nlinarith [hs_sq]

/-- Nonpositive quadratic-polynomial test for a three-partition $(V_1, V_2, V_3)$ into nonempty
pairwise disjoint parts: if `threePartPoly G V₁ V₂ V₃ y ≤ 0`, then `G.algebraicConnectivity ≤ y`. -/
theorem algebraicConnectivity_le_of_threePartPoly_nonpos [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {V₁ V₂ V₃ : Finset V} (h₁ : V₁.Nonempty) (h₂ : V₂.Nonempty)
    (h₃ : V₃.Nonempty) (h₁₂ : Disjoint V₁ V₂) (h₁₃ : Disjoint V₁ V₃) (h₂₃ : Disjoint V₂ V₃)
    (huniv : V₁ ∪ V₂ ∪ V₃ = Finset.univ) {y : ℝ}
    (hy : threePartPoly G V₁ V₂ V₃ y ≤ 0) :
    G.algebraicConnectivity ≤ y := by
  set α := threePartAlpha V₁ V₂ V₃
  set β := threePartBeta G V₁ V₂ V₃
  set s := Real.sqrt (β ^ 2 - 4 * α * threePartGamma G V₁ V₂ V₃)
  set r₁ := (β - s) / (2 * α)
  set r₂ := (β + s) / (2 * α)
  have hα_pos : 0 < α := by
    dsimp [α]; rw [threePartAlpha_def]
    exact mul_pos (mul_pos (Nat.cast_pos.mpr h₁.card_pos) (Nat.cast_pos.mpr h₂.card_pos))
      (Nat.cast_pos.mpr h₃.card_pos)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hr_le : r₁ ≤ r₂ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hfac := threePartPoly_factor G h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ huniv y
  change threePartPoly G V₁ V₂ V₃ y = α * (y - r₁) * (y - r₂) at hfac
  rw [hfac] at hy
  have hr₁_le_y : r₁ ≤ y := by
    by_contra hlt
    have hy1 : y - r₁ < 0 := by linarith
    have hy2 : y - r₂ < 0 := by linarith
    have hpos : 0 < α * (y - r₁) * (y - r₂) := by
      rw [mul_assoc]; exact mul_pos hα_pos (mul_pos_of_neg_of_neg hy1 hy2)
    linarith
  exact (algebraicConnectivity_le_threePart_bound G h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ huniv).trans hr₁_le_y

/-- Strict negative quadratic-polynomial test for a three-partition $(V_1, V_2, V_3)$ into nonempty
pairwise disjoint parts: if `threePartPoly G V₁ V₂ V₃ y < 0`, then `G.algebraicConnectivity < y`. -/
theorem algebraicConnectivity_lt_of_threePartPoly_neg [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {V₁ V₂ V₃ : Finset V} (h₁ : V₁.Nonempty) (h₂ : V₂.Nonempty)
    (h₃ : V₃.Nonempty) (h₁₂ : Disjoint V₁ V₂) (h₁₃ : Disjoint V₁ V₃) (h₂₃ : Disjoint V₂ V₃)
    (huniv : V₁ ∪ V₂ ∪ V₃ = Finset.univ) {y : ℝ}
    (hy : threePartPoly G V₁ V₂ V₃ y < 0) :
    G.algebraicConnectivity < y := by
  set α := threePartAlpha V₁ V₂ V₃
  set β := threePartBeta G V₁ V₂ V₃
  set s := Real.sqrt (β ^ 2 - 4 * α * threePartGamma G V₁ V₂ V₃)
  set r₁ := (β - s) / (2 * α)
  set r₂ := (β + s) / (2 * α)
  have hα_pos : 0 < α := by
    dsimp [α]; rw [threePartAlpha_def]
    exact mul_pos (mul_pos (Nat.cast_pos.mpr h₁.card_pos) (Nat.cast_pos.mpr h₂.card_pos))
      (Nat.cast_pos.mpr h₃.card_pos)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hr_le : r₁ ≤ r₂ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hfac := threePartPoly_factor G h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ huniv y
  change threePartPoly G V₁ V₂ V₃ y = α * (y - r₁) * (y - r₂) at hfac
  rw [hfac] at hy
  have hr₁_lt_y : r₁ < y := by
    by_contra hle
    have hy1 : y - r₁ ≤ 0 := by linarith
    have hy2 : y - r₂ ≤ 0 := by linarith
    have hnn : 0 ≤ α * (y - r₁) * (y - r₂) := by
      rw [mul_assoc]; exact mul_nonneg hα_pos.le (mul_nonneg_of_nonpos_of_nonpos hy1 hy2)
    linarith
  exact (algebraicConnectivity_le_threePart_bound G h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ huniv).trans_lt hr₁_lt_y

/-- Liu–Hong–Gu–Lai disjoint-subset cut inequality: for nonempty disjoint vertex subsets
$X, Y \subseteq V$ satisfying $\max(|\partial X| / |X|, |\partial Y| / |Y|) \le a(G)$,
$|X| |Y| (a(G) - |\partial X| / |X|) (a(G) - |\partial Y| / |Y|) \le e(X, Y)^2$. -/
theorem edgeCountBetween_sq_ge_of_algebraicConnectivity_ge [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {X Y : Finset V} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hXY : Disjoint X Y)
    (ha : max ((edgeBoundaryCard G X : ℝ) / (X.card : ℝ))
        ((edgeBoundaryCard G Y : ℝ) / (Y.card : ℝ)) ≤ G.algebraicConnectivity) :
    (X.card : ℝ) * (Y.card : ℝ) *
        (G.algebraicConnectivity - (edgeBoundaryCard G X : ℝ) / (X.card : ℝ)) *
        (G.algebraicConnectivity - (edgeBoundaryCard G Y : ℝ) / (Y.card : ℝ)) ≤
      (edgeCountBetween G X Y : ℝ) ^ 2 := by
  let Z : Finset V := (X ∪ Y)ᶜ
  have hXZ : Disjoint X Z := Disjoint.mono_left Finset.subset_union_left disjoint_compl_right
  have hYZ : Disjoint Y Z := Disjoint.mono_left Finset.subset_union_right disjoint_compl_right
  have huniv : X ∪ Y ∪ Z = Finset.univ := Finset.union_compl (X ∪ Y)
  set x : ℝ := (X.card : ℝ)
  set y : ℝ := (Y.card : ℝ)
  have hx_pos : 0 < x := Nat.cast_pos.mpr hX.card_pos
  have hy_pos : 0 < y := Nat.cast_pos.mpr hY.card_pos
  have hx0 : x ≠ 0 := hx_pos.ne'
  have hy0 : y ≠ 0 := hy_pos.ne'
  let u : V → ℝ := fun v ↦ if v ∈ X then y else if v ∈ Y then -x else 0
  have hcX : ∀ v ∈ X, u v = y := fun v hv ↦ by simp [u, hv]
  have hcY : ∀ v ∈ Y, u v = -x := fun v hv ↦ by
    have hvX : v ∉ X := Finset.disjoint_left.mp hXY.symm hv
    simp [u, hvX, hv]
  have hcZ : ∀ v ∈ Z, u v = 0 := fun v hv ↦ by
    have hvX : v ∉ X := Finset.disjoint_left.mp hXZ.symm hv
    have hvY : v ∉ Y := Finset.disjoint_left.mp hYZ.symm hv
    simp [u, hvX, hvY]
  have hXY_Z : Disjoint (X ∪ Y) Z := disjoint_compl_right
  have hu_sum : ∑ v : V, u v = 0 := by
    rw [← huniv, Finset.sum_union hXY_Z, Finset.sum_union hXY,
      Finset.sum_congr rfl fun v hv ↦ hcX v hv, Finset.sum_congr rfl fun v hv ↦ hcY v hv,
      Finset.sum_congr rfl fun v hv ↦ hcZ v hv]
    simp only [Finset.sum_const, nsmul_eq_mul]
    change x * y + y * (-x) + (Z.card : ℝ) * 0 = 0
    ring
  have hu_sq : ∑ v : V, u v ^ 2 = x * y * (x + y) := by
    rw [← huniv, Finset.sum_union hXY_Z, Finset.sum_union hXY]
    have h1 : ∑ v ∈ X, u v ^ 2 = ∑ _v ∈ X, y ^ 2 :=
      Finset.sum_congr rfl fun v hv ↦ by rw [hcX v hv]
    have h2 : ∑ v ∈ Y, u v ^ 2 = ∑ _v ∈ Y, (-x) ^ 2 :=
      Finset.sum_congr rfl fun v hv ↦ by rw [hcY v hv]
    have h3 : ∑ v ∈ Z, u v ^ 2 = ∑ _v ∈ Z, (0 : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun v hv ↦ by rw [hcZ v hv]
    rw [h1, h2, h3, Finset.sum_const, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
    change x * y ^ 2 + y * (-x) ^ 2 + (Z.card : ℝ) * 0 ^ 2 = x * y * (x + y)
    ring
  have hXc : Xᶜ = Y ∪ Z := by
    ext v; simp only [Z, Finset.mem_compl, Finset.mem_union]
    constructor
    · intro hvX; by_cases hvY : v ∈ Y
      · exact Or.inl hvY
      · exact Or.inr fun h ↦ by rcases h with hX | hY <;> contradiction
    · rintro (hvY | hXYn)
      · exact Finset.disjoint_left.mp hXY.symm hvY
      · exact fun h ↦ hXYn (Or.inl h)
  have hYc : Yᶜ = X ∪ Z := by
    ext v; simp only [Z, Finset.mem_compl, Finset.mem_union]
    constructor
    · intro hvY; by_cases hvX : v ∈ X
      · exact Or.inl hvX
      · exact Or.inr fun h ↦ by rcases h with hX | hY <;> contradiction
    · rintro (hvX | hXYn)
      · exact Finset.disjoint_left.mp hXY hvX
      · exact fun h ↦ hXYn (Or.inr h)
  have hbX : edgeBoundaryCard G X = edgeCountBetween G X Y + edgeCountBetween G X Z := by
    rw [edgeBoundaryCard_def, hXc, edgeCountBetween_union_right_of_disjoint G hXY hXZ hYZ]
  have hbY : edgeBoundaryCard G Y = edgeCountBetween G X Y + edgeCountBetween G Y Z := by
    rw [edgeBoundaryCard_def, hYc, edgeCountBetween_union_right_of_disjoint G hXY.symm hYZ hXZ,
      edgeCountBetween_comm G Y X]
  have hu_ray :
      (1 / 2 : ℝ) * (∑ a : V, ∑ b : V, if G.Adj a b then (u a - u b) ^ 2 else 0) =
        (edgeBoundaryCard G X : ℝ) * y ^ 2 + (edgeBoundaryCard G Y : ℝ) * x ^ 2 +
          2 * (edgeCountBetween G X Y : ℝ) * x * y := by
    rw [sum_adj_sq_of_three_partition G hXY hXZ hYZ huniv hcX hcY hcZ, hbX, hbY]
    push_cast; ring
  have hray := SimpleGraph.algebraicConnectivity_mul_sum_sq_le G hu_sum
  rw [hu_sq, hu_ray] at hray
  set A : ℝ := y * (G.algebraicConnectivity - (edgeBoundaryCard G X : ℝ) / x)
  set B : ℝ := x * (G.algebraicConnectivity - (edgeBoundaryCard G Y : ℝ) / y)
  have hA_nn : 0 ≤ A := mul_nonneg hy_pos.le (sub_nonneg.mpr ((le_max_left _ _).trans ha))
  have hB_nn : 0 ≤ B := mul_nonneg hx_pos.le (sub_nonneg.mpr ((le_max_right _ _).trans ha))
  have hlin_mul : x * y * (A + B) ≤ x * y * (2 * (edgeCountBetween G X Y : ℝ)) := by
    have hAB :
        x * y * (A + B) =
          G.algebraicConnectivity * (x * y * (x + y)) -
            (edgeBoundaryCard G X : ℝ) * y ^ 2 - (edgeBoundaryCard G Y : ℝ) * x ^ 2 := by
      dsimp [A, B]; field_simp; ring
    linarith
  have hlin : A + B ≤ 2 * (edgeCountBetween G X Y : ℝ) :=
    le_of_mul_le_mul_left hlin_mul (mul_pos hx_pos hy_pos)
  have hsq_le : 4 * A * B ≤ (2 * (edgeCountBetween G X Y : ℝ)) ^ 2 :=
    (show 4 * A * B ≤ (A + B) ^ 2 by nlinarith [sq_nonneg (A - B)]).trans
      (pow_le_pow_left₀ (by linarith) hlin 2)
  have hAB_prod :
      A * B =
        x * y * (G.algebraicConnectivity - (edgeBoundaryCard G X : ℝ) / x) *
          (G.algebraicConnectivity - (edgeBoundaryCard G Y : ℝ) / y) := by
    dsimp [A, B]; ring
  nlinarith [hsq_le, hAB_prod]

/-- If $X$ and $Y$ are nonempty disjoint vertex subsets with $|\partial X| / |X| < a(G)$ and
$|\partial Y| / |Y| < a(G)$, then `0 < edgeCountBetween G X Y`. -/
theorem edgeCountBetween_pos_of_lt_algebraicConnectivity [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {X Y : Finset V} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hXY : Disjoint X Y)
    (hX_lt : (edgeBoundaryCard G X : ℝ) / (X.card : ℝ) < G.algebraicConnectivity)
    (hY_lt : (edgeBoundaryCard G Y : ℝ) / (Y.card : ℝ) < G.algebraicConnectivity) :
    0 < edgeCountBetween G X Y := by
  have ha :
      max ((edgeBoundaryCard G X : ℝ) / (X.card : ℝ))
          ((edgeBoundaryCard G Y : ℝ) / (Y.card : ℝ)) ≤ G.algebraicConnectivity :=
    max_le hX_lt.le hY_lt.le
  have hle := edgeCountBetween_sq_ge_of_algebraicConnectivity_ge G hX hY hXY ha
  have hx : 0 < (X.card : ℝ) := Nat.cast_pos.mpr hX.card_pos
  have hy : 0 < (Y.card : ℝ) := Nat.cast_pos.mpr hY.card_pos
  have hdX : 0 < G.algebraicConnectivity - (edgeBoundaryCard G X : ℝ) / (X.card : ℝ) :=
    sub_pos.mpr hX_lt
  have hdY : 0 < G.algebraicConnectivity - (edgeBoundaryCard G Y : ℝ) / (Y.card : ℝ) :=
    sub_pos.mpr hY_lt
  have hsq_pos : 0 < (edgeCountBetween G X Y : ℝ) ^ 2 :=
    lt_of_lt_of_le (mul_pos (mul_pos (mul_pos hx hy) hdX) hdY) hle
  by_contra h0
  have heq0 : edgeCountBetween G X Y = 0 := by omega
  simp [heq0] at hsq_pos

/-- Division-free specialization when `2 < G.algebraicConnectivity` and
`edgeBoundaryCard ≤ 2 * card` on both `X` and `Y`. -/
theorem edgeCountBetween_pos_of_two_lt_algebraicConnectivity [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {X Y : Finset V} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hXY : Disjoint X Y) (hX_le : edgeBoundaryCard G X ≤ 2 * X.card)
    (hY_le : edgeBoundaryCard G Y ≤ 2 * Y.card) (ha : 2 < G.algebraicConnectivity) :
    0 < edgeCountBetween G X Y := by
  have hx_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hX.card_pos
  have hy_pos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hY.card_pos
  exact edgeCountBetween_pos_of_lt_algebraicConnectivity G hX hY hXY
    (((div_le_iff₀ hx_pos).mpr (by exact_mod_cast hX_le)).trans_lt ha)
    (((div_le_iff₀ hy_pos).mpr (by exact_mod_cast hY_le)).trans_lt ha)

end PartitionAndCutBounds

/-! ### 3. Minimum-Degree and Degree-Excess Observations on $(n, 2n - 4)$ Graphs -/

section DegreeObservations

variable {V : Type*} [Fintype V]

private lemma algebraicConnectivity_le_degree_of_exists_not_adj {G : SimpleGraph V}
    [DecidableRel G.Adj] {v w : V} (hne : w ≠ v) (hnadj : ¬ G.Adj v w) :
    G.algebraicConnectivity ≤ (G.degree v : ℝ) := by
  classical
  let U : Finset V := G.neighborFinset v
  have hvU : v ∉ U := by simp [U]
  have hwU : w ∉ U := by simp [U, hnadj]
  have hpair : ({v, w} : Finset V) ⊆ Uᶜ := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [hvU, hwU]
  have hcard_compl : 2 ≤ Uᶜ.card := by
    have h2 : ({v, w} : Finset V).card = 2 := Finset.card_pair hne.symm
    exact h2 ▸ Finset.card_le_card hpair
  have hU_card : U.card + 2 ≤ Fintype.card V := by
    have hsum := Finset.card_add_card_compl U; omega
  have hdisc : ¬ (G.induce (Uᶜ : Set V)).Connected := by
    intro hconn
    obtain ⟨p⟩ := hconn ⟨v, by simp [hvU]⟩ ⟨w, by simp [hwU]⟩
    cases p with
    | nil => exact hne rfl
    | @cons _ z _ hadj _ =>
      have hzU : z.1 ∈ U := by simpa [U] using hadj
      exact z.2 hzU
  have hle :=
    PaperLib.SimpleGraph.algebraicConnectivity_le_card_of_not_connected_induce_compl
      G U hU_card hdisc
  have hdeg : U.card = G.degree v := G.card_neighborFinset_eq_degree v
  rwa [hdeg] at hle

/-- Fiedler's vertex-degree upper bound: for any non-complete simple graph `G ≠ ⊤` and vertex `v`,
`G.algebraicConnectivity ≤ (G.degree v : ℝ)`. -/
theorem algebraicConnectivity_le_degree_of_ne_top {G : SimpleGraph V} [DecidableRel G.Adj]
    (hne_top : G ≠ ⊤) (v : V) :
    G.algebraicConnectivity ≤ (G.degree v : ℝ) := by
  classical
  by_cases hnotall : ∃ w : V, w ≠ v ∧ ¬ G.Adj v w
  · obtain ⟨w, hne, hnadj⟩ := hnotall
    exact algebraicConnectivity_le_degree_of_exists_not_adj hne hnadj
  · push Not at hnotall
    have hv_deg : G.degree v = Fintype.card V - 1 := by
      have hset : G.neighborFinset v = Finset.univ.erase v := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h ↦ h.ne', fun h ↦ hnotall w h⟩
      rw [← G.card_neighborFinset_eq_degree, hset, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ]
    have hex : ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y := by
      by_contra hall
      push Not at hall
      apply hne_top
      ext x y
      simp only [SimpleGraph.top_adj]
      exact ⟨fun h ↦ h.ne, fun h ↦ hall x y h⟩
    obtain ⟨x, y, hxy, hnadj_xy⟩ := hex
    have hx_le := algebraicConnectivity_le_degree_of_exists_not_adj hxy.symm hnadj_xy
    have hdeg_lt : G.degree x < Fintype.card V := G.degree_lt_card_verts x
    have hx_deg_le : (G.degree x : ℝ) ≤ (G.degree v : ℝ) := by
      exact_mod_cast (by omega : G.degree x ≤ G.degree v)
    exact hx_le.trans hx_deg_le

/-- No simple graph on $n \ge 4$ vertices with $2n - 4$ edges is complete (`G ≠ ⊤`). -/
theorem ne_top_of_card_edgeFinset_eq_two_mul_sub_four (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 4 ≤ Fintype.card V) (hm : G.edgeFinset.card = 2 * Fintype.card V - 4) :
    G ≠ ⊤ := by
  classical
  intro htop
  have hdeg : ∀ v : V, G.degree v = Fintype.card V - 1 := fun v ↦ by
    have hcard : G.neighborFinset v = (⊤ : SimpleGraph V).neighborFinset v := by
      ext w
      simp [SimpleGraph.mem_neighborFinset, htop, ne_comm]
    rw [← G.card_neighborFinset_eq_degree, hcard, SimpleGraph.card_neighborFinset_eq_degree]
    exact SimpleGraph.IsRegularOfDegree.top.degree_eq v
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [hm] at hsum
  set n := Fintype.card V
  have hmul : n * (n - 1) ≥ 4 * (n - 1) := Nat.mul_le_mul_right _ hn
  omega

/-- If a simple graph `G` on $n \ge 4$ vertices with $2n - 4$ edges has a vertex of degree at most
$2$, then `G.algebraicConnectivity ≤ 2`. -/
theorem algebraicConnectivity_le_two_of_exists_degree_le_two (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 4 ≤ Fintype.card V)
    (hm : G.edgeFinset.card = 2 * Fintype.card V - 4) (hdeg : ∃ v : V, G.degree v ≤ 2) :
    G.algebraicConnectivity ≤ 2 := by
  obtain ⟨v, hv⟩ := hdeg
  have hne_top := ne_top_of_card_edgeFinset_eq_two_mul_sub_four G hn hm
  exact (algebraicConnectivity_le_degree_of_ne_top hne_top v).trans (by exact_mod_cast hv)

/-- Every simple graph `G` on $n \ge 1$ vertices with $2n - 4$ edges has at least one vertex of
degree at most $3$. -/
theorem exists_degree_le_three_of_card_edgeFinset_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 1 ≤ Fintype.card V) (hm : G.edgeFinset.card = 2 * Fintype.card V - 4) :
    ∃ v : V, G.degree v ≤ 3 := by
  by_contra hall
  push Not at hall
  have h4 : 4 * Fintype.card V ≤ ∑ v : V, G.degree v := by
    calc
      4 * Fintype.card V = ∑ _v : V, 4 := by simp [mul_comm]
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hall v
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [hm] at hsum
  omega

/-- If a simple graph `G` on $n \ge 4$ vertices with $2n - 4$ edges satisfies
`2 < G.algebraicConnectivity`, then every vertex has degree at least $3$, at least one vertex has
degree $3$, and `G.minDegree = 3`. -/
theorem forall_three_le_degree_and_exists_degree_eq_three_of_two_lt_algebraicConnectivity
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 4 ≤ Fintype.card V)
    (hm : G.edgeFinset.card = 2 * Fintype.card V - 4) (ha : 2 < G.algebraicConnectivity) :
    (∀ v : V, 3 ≤ G.degree v) ∧ (∃ v : V, G.degree v = 3) ∧ G.minDegree = 3 := by
  have hge3 : ∀ v : V, 3 ≤ G.degree v := fun v ↦ by
    by_contra hlt
    linarith [algebraicConnectivity_le_two_of_exists_degree_le_two G hn hm ⟨v, by omega⟩]
  obtain ⟨v₀, hv₀_le⟩ := exists_degree_le_three_of_card_edgeFinset_eq G (by omega) hm
  have hv₀_eq : G.degree v₀ = 3 := le_antisymm hv₀_le (hge3 v₀)
  have hmin_le : G.minDegree ≤ 3 := hv₀_eq ▸ G.minDegree_le_degree v₀
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨w, hw⟩ := G.exists_minimal_degree_vertex
  exact ⟨hge3, ⟨v₀, hv₀_eq⟩, le_antisymm hmin_le (hw ▸ hge3 w)⟩

/-- For any simple graph `G` on $n \ge 2$ vertices with $2n - 4$ edges and minimum degree at least
$3$, at least $8$ vertices have degree $3$ (`8 ≤ (degThreeSet G).card`). -/
theorem eight_le_card_degThreeSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (hm : G.edgeFinset.card = 2 * Fintype.card V - 4)
    (hdeg : ∀ v : V, 3 ≤ G.degree v) :
    8 ≤ (degThreeSet G).card := by
  classical
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [hm, ← Finset.sum_add_sum_compl (degThreeSet G)] at hsum
  have hT : ∑ v ∈ degThreeSet G, G.degree v = 3 * (degThreeSet G).card := by
    rw [Finset.sum_congr rfl fun v hv ↦ mem_degThreeSet.mp hv, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hTc : 4 * (degThreeSet G)ᶜ.card ≤ ∑ v ∈ (degThreeSet G)ᶜ, G.degree v := by
    calc
      4 * (degThreeSet G)ᶜ.card = ∑ _v ∈ (degThreeSet G)ᶜ, 4 := by simp [mul_comm]
      _ ≤ ∑ v ∈ (degThreeSet G)ᶜ, G.degree v := Finset.sum_le_sum fun v hv ↦ by
        have hne3 : G.degree v ≠ 3 := by simpa [mem_degThreeSet] using hv
        have h3 := hdeg v
        omega
  have hcard := Finset.card_add_card_compl (degThreeSet G)
  omega

/-- Additive degree-excess identity: $(\sum_{u \in T^c} d(u)) + 8 = 4 |T^c| + |T|$. -/
theorem sum_compl_degThreeSet_degree_add_eight [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hm : G.edgeFinset.card = 2 * Fintype.card V - 4) :
    (∑ u ∈ (degThreeSet G)ᶜ, G.degree u) + 8 =
      4 * (degThreeSet G)ᶜ.card + (degThreeSet G).card := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [hm, ← Finset.sum_add_sum_compl (degThreeSet G)] at hsum
  have hT : ∑ v ∈ degThreeSet G, G.degree v = 3 * (degThreeSet G).card := by
    rw [Finset.sum_congr rfl fun v hv ↦ mem_degThreeSet.mp hv, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hcard := Finset.card_add_card_compl (degThreeSet G)
  omega

/-- Degree-excess identity on `(degThreeSet G)ᶜ`: for any simple graph `G` on $n \ge 2$ vertices
with $2n - 4$ edges and minimum degree at least $3$,
$\sum_{u \in T^c} (d(u) - 4) = |T| - 8$. -/
theorem sum_degree_sub_four_eq_card_degThreeSet_sub_eight [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hm : G.edgeFinset.card = 2 * Fintype.card V - 4) (hdeg : ∀ v : V, 3 ≤ G.degree v) :
    ∑ u ∈ (degThreeSet G)ᶜ, (G.degree u - 4) = (degThreeSet G).card - 8 := by
  have hge4 : ∀ u ∈ (degThreeSet G)ᶜ, 4 ≤ G.degree u := fun u hu ↦ by
    have hne3 : G.degree u ≠ 3 := by simpa [mem_degThreeSet] using hu
    have h3 := hdeg u
    omega
  have hadd :
      (∑ u ∈ (degThreeSet G)ᶜ, (G.degree u - 4)) + 4 * (degThreeSet G)ᶜ.card =
        ∑ u ∈ (degThreeSet G)ᶜ, G.degree u := by
    have h4 : 4 * (degThreeSet G)ᶜ.card = ∑ _u ∈ (degThreeSet G)ᶜ, 4 := by simp [mul_comm]
    rw [h4, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u hu ↦ Nat.sub_add_cancel (hge4 u hu)
  have hbase := sum_compl_degThreeSet_degree_add_eight G hn hm
  have ht8 := eight_le_card_degThreeSet G hn hm hdeg
  omega

/-- Degree-excess identity restricted to `highDegSet G`: $\sum_{u \in H} (d(u) - 4) = |T| - 8$. -/
theorem sum_highDegSet_degree_sub_four_eq [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (hm : G.edgeFinset.card = 2 * Fintype.card V - 4)
    (hdeg : ∀ v : V, 3 ≤ G.degree v) :
    ∑ u ∈ highDegSet G, (G.degree u - 4) = (degThreeSet G).card - 8 := by
  rw [← sum_degree_sub_four_eq_card_degThreeSet_sub_eight G hn hm hdeg]
  refine Finset.sum_subset (highDegSet_subset_compl_degThreeSet G) fun u huTc huH ↦ ?_
  have hlt5 : G.degree u < 5 := by simpa [mem_highDegSet] using huH
  omega

end DegreeObservations

end Papers.arxiv_2608_09879
