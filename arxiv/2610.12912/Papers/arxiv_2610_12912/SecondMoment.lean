module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Amit, Lucas Chen, Christopher
   Housholder, Joshua Im, Joshua Khan, Steven J. Miller, Mateo Palomares, Devayani Pradhan,
   "Product and Quotient Set Dominance in Finite Groups", arXiv:2610.12912v1,
   https://arxiv.org/abs/2610.12912v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12912.FirstMoment

import PaperLib.Combinatorics.SimpleGraph.IrregularIndepSet

/-!
# Second Moment Breakdown and Double-Forbiddance Bounds

Formalization of Section 4 of Amit et al.,
*Product and Quotient Set Dominance in Finite Groups* (`arXiv:2610.12912v1`), expressing the second
moment $M_2(G)$ via independent sets of the double forbiddance digraphs
`forbPPDigraph`, `forbQQDigraph`, and `forbPQDigraph`, bounding path
Merrifield–Simmons indices, and proving the exponential upper bounds on $i(\mathcal{F}_{QQ}(g,h))$
and $i(\mathcal{F}_{PP}(g,h))$ (both central and general) for $g \neq h$.

## Main declarations

- Real numerical bounds: `rpow_nineteen_sixth_lt`, `rpow_nineteen_div_six_lt`.
- Path-graph Merrifield–Simmons bound: `pathGraph_merrifieldSimmonsIndex_le`.
- Double-forbiddance independent-set identities:
  `forbPPDigraph_merrifieldSimmonsIndex_eq`,
  `forbQQDigraph_merrifieldSimmonsIndex_eq`,
  `forbPQDigraph_merrifieldSimmonsIndex_eq`.
- Second-moment identity and upper bounds:
  `momentSum_two_eq`, `forbPPDigraph_self`, `forbQQDigraph_self`,
  `momentSum_two_eq_split`, `momentSum_two_le`,
  `momentSum_two_le_erase`, `momentSum_two_le_offDiag`.
- Double-forbiddance upper bounds:
  `forbPPDigraph_merrifieldSimmonsIndex_le_min`,
  `forbQQDigraph_merrifieldSimmonsIndex_le`,
  `forbQQDigraph_merrifieldSimmonsIndex_lt`,
  `forbPPDigraph_merrifieldSimmonsIndex_le_of_mem_center`,
  `forbPPDigraph_merrifieldSimmonsIndex_le_of_commGroup`,
  `forbPPDigraph_merrifieldSimmonsIndex_le`,
  `forbPPDigraph_merrifieldSimmonsIndex_lt`.
- Concrete witnesses on `DihedralGroup 3` and `Multiplicative (ZMod 3)`:
  `dihedral_three_double_forbiddance_witness`,
  `multiplicative_zmod_three_double_forbiddance_witness`.

## Source correspondence

`main.tex` (`arXiv:2610.12912v1`), Section 4:
- `\label{rmk:two_elm_indep}`:
  `forbPPDigraph_merrifieldSimmonsIndex_eq`,
  `forbQQDigraph_merrifieldSimmonsIndex_eq`,
  `forbPQDigraph_merrifieldSimmonsIndex_eq`.
- `\label{lem:2nd_mom}`, `\label{eq:binomvar}`–`\label{eq:M2_final}`:
  `momentSum_two_eq`.
- `\label{eq:M2_singles}`–`\label{eq:M2_less_doubles}`:
  `forbPPDigraph_self`, `forbQQDigraph_self`, `momentSum_two_eq_split`,
  `momentSum_two_le`, `momentSum_two_le_erase`, `momentSum_two_le_offDiag`.
- `\label{thm:zhao_strong_indep}`, `\label{eq:cor_zhao}`:
  formalized in `PaperLib.Combinatorics.SimpleGraph.IrregularIndepSet` as
  `SimpleGraph.merrifieldSimmonsIndex_le_prod_edge_of_forall_degree_pos` and
  `SimpleGraph.merrifieldSimmonsIndex_le_rpow_nineteen_div_six`, applied directly in
  `forbQQDigraph_merrifieldSimmonsIndex_le`.
- `\label{lem:path_bound}`, `\label{eq:path_bound}`:
  `pathGraph_merrifieldSimmonsIndex_le`.
- `\label{lem:double_bound}`:
  - `\label{eq:PP_le_P}`: `forbPPDigraph_merrifieldSimmonsIndex_le_min`.
  - `\label{eq:FQQ_bound}`: `forbQQDigraph_merrifieldSimmonsIndex_le`,
    `forbQQDigraph_merrifieldSimmonsIndex_lt`.
  - `\label{eq:FPP_central}`, `\label{eq:central_PP_chain}`:
    `forbPPDigraph_merrifieldSimmonsIndex_le_of_mem_center`,
    `forbPPDigraph_merrifieldSimmonsIndex_le_of_commGroup`.
  - `\label{eq:FPP_bound}`: `forbPPDigraph_merrifieldSimmonsIndex_le`,
    `forbPPDigraph_merrifieldSimmonsIndex_lt`.

## Formalization Notes

None.
-/

@[expose] public section


namespace Papers.arxiv_2610_12912
open scoped Finset


/-- Numerical bound `(19 : ℝ) ^ ((1 : ℝ) / 6) < 1.68`. -/
theorem rpow_nineteen_sixth_lt : (19 : ℝ) ^ ((1 : ℝ) / 6) < (1.68 : ℝ) := by
  have h6 : ((19 : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 < (1.68 : ℝ) ^ 6 := by
    rw [← Real.rpow_natCast ((19 : ℝ) ^ ((1 : ℝ) / 6)) 6, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 6 (by norm_num) h6

/-- Strict power bound `(19 : ℝ) ^ ((N : ℝ) / 6) < (1.68 : ℝ) ^ N` for `1 ≤ N`. -/
theorem rpow_nineteen_div_six_lt {N : ℕ} (hN : 1 ≤ N) :
    (19 : ℝ) ^ ((N : ℝ) / 6) < (1.68 : ℝ) ^ N := by
  rw [show (N : ℝ) / 6 = ((1 : ℝ) / 6) * (N : ℝ) by ring, Real.rpow_mul (by norm_num),
    Real.rpow_natCast]
  exact pow_lt_pow_left₀ rpow_nineteen_sixth_lt (by positivity) (by omega)



/-- Exponential upper bound on the Merrifield–Simmons index of a nonempty path graph:
`i(SimpleGraph.pathGraph n) ≤ 2 * 7 ^ ((n - 1) / 4)` for `1 ≤ n`. -/
theorem pathGraph_merrifieldSimmonsIndex_le {n : ℕ} (hn : 1 ≤ n) :
    ((SimpleGraph.pathGraph n).merrifieldSimmonsIndex : ℝ) ≤ 2 * (7 : ℝ) ^ (((n : ℝ) - 1) / 4) := by
  rw [SimpleGraph.merrifieldSimmonsIndex_pathGraph]
  exact Real.fib_add_two_le_two_mul_rpow_seven hn



section SecondMomentIdentities

/-- Independent-set exclusion identity for `forbPPDigraph`:
`i(F_{PP}(g, h)) = #{A : Finset G | g ∉ (prodSet A) ∧ h ∉ (prodSet A)}`. -/
theorem forbPPDigraph_merrifieldSimmonsIndex_eq {G : Type*} [Group G] [Fintype G] (g h : G)
    [DecidablePred fun A : Finset G ↦ g ∉ (prodSet A) ∧ h ∉ (prodSet A)] :
    (forbPPDigraph G g h).merrifieldSimmonsIndex =
      #{A : Finset G | g ∉ (prodSet A) ∧ h ∉ (prodSet A)} := by
  rw [Digraph.merrifieldSimmonsIndex_def]
  congr 1
  ext A
  simp only [Digraph.mem_indepFinsets, forbPPDigraph_adj, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_prodSet_iff]
  push Not
  exact ⟨fun hA ↦ ⟨fun x hx y hy ↦ (hA hx hy).1, fun x hx y hy ↦ (hA hx hy).2⟩,
    fun ⟨hg, hh⟩ _ _ hx hy ↦ ⟨hg _ hx _ hy, hh _ hx _ hy⟩⟩

/-- Independent-set exclusion identity for `forbQQDigraph`:
`i(F_{QQ}(g, h)) = #{A : Finset G | g ∉ (quotSet A) ∧ h ∉ (quotSet A)}`. -/
theorem forbQQDigraph_merrifieldSimmonsIndex_eq {G : Type*} [Group G] [Fintype G] (g h : G)
    [DecidablePred fun A : Finset G ↦ g ∉ (quotSet A) ∧ h ∉ (quotSet A)] :
    (forbQQDigraph G g h).merrifieldSimmonsIndex =
      #{A : Finset G | g ∉ (quotSet A) ∧ h ∉ (quotSet A)} := by
  rw [Digraph.merrifieldSimmonsIndex_def]
  congr 1
  ext A
  simp only [Digraph.mem_indepFinsets, forbQQDigraph_adj, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_quotSet_iff]
  push Not
  exact ⟨fun hA ↦ ⟨fun x hx y hy ↦ (hA hx hy).1, fun x hx y hy ↦ (hA hx hy).2⟩,
    fun ⟨hg, hh⟩ _ _ hx hy ↦ ⟨hg _ hx _ hy, hh _ hx _ hy⟩⟩

/-- Independent-set exclusion identity for `forbPQDigraph`:
`i(F_{PQ}(g, h)) = #{A : Finset G | g ∉ (prodSet A) ∧ h ∉ (quotSet A)}`. -/
theorem forbPQDigraph_merrifieldSimmonsIndex_eq {G : Type*} [Group G] [Fintype G] (g h : G)
    [DecidablePred fun A : Finset G ↦ g ∉ (prodSet A) ∧ h ∉ (quotSet A)] :
    (forbPQDigraph G g h).merrifieldSimmonsIndex =
      #{A : Finset G | g ∉ (prodSet A) ∧ h ∉ (quotSet A)} := by
  rw [Digraph.merrifieldSimmonsIndex_def]
  congr 1
  ext A
  simp only [Digraph.mem_indepFinsets, forbPQDigraph_adj, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_prodSet_iff, mem_quotSet_iff]
  push Not
  exact ⟨fun hA ↦ ⟨fun x hx y hy ↦ (hA hx hy).1, fun x hx y hy ↦ (hA hx hy).2⟩,
    fun ⟨hg, hh⟩ _ _ hx hy ↦ ⟨hg _ hx _ hy, hh _ hx _ hy⟩⟩

private lemma card_and_eq_two_pow_sub {α : Type*} [Fintype α]
    (P Q : α → Prop)
    [DecidablePred fun x ↦ P x ∧ Q x] [DecidablePred fun x ↦ ¬ P x]
    [DecidablePred fun x ↦ ¬ Q x] [DecidablePred fun x ↦ ¬ P x ∧ ¬ Q x] :
    (#{x : α | P x ∧ Q x} : ℤ) =
      (Fintype.card α : ℤ) - (#{x : α | ¬ P x} : ℤ) - (#{x : α | ¬ Q x} : ℤ) +
        (#{x : α | ¬ P x ∧ ¬ Q x} : ℤ) := by
  have h1 : ∀ x : α,
      ((if P x ∧ Q x then (1 : ℤ) else 0)) =
        1 - (if ¬ P x then (1 : ℤ) else 0) - (if ¬ Q x then (1 : ℤ) else 0) +
          (if ¬ P x ∧ ¬ Q x then (1 : ℤ) else 0) := by
    intro x
    by_cases hP : P x <;> by_cases hQ : Q x <;> simp [hP, hQ]
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Second-moment forbiddance identity:
`M_2(G) = ∑ g : G, ∑ h : G, (i(F_{PP}(g, h)) + i(F_{QQ}(g, h)) - 2 * i(F_{PQ}(g, h)))`. -/
theorem momentSum_two_eq (G : Type*) [Group G] [Fintype G] :
    momentSum G 2 =
      ∑ g : G, ∑ h : G,
        ((forbPPDigraph G g h).merrifieldSimmonsIndex +
          (forbQQDigraph G g h).merrifieldSimmonsIndex -
          2 * ((forbPQDigraph G g h).merrifieldSimmonsIndex : ℤ)) := by
  classical
  have hprod_mul : ∀ S T : Finset G,
      (S.card : ℤ) * (T.card : ℤ) =
        ∑ g : G, ∑ h : G, if g ∈ S ∧ h ∈ T then (1 : ℤ) else 0 := by
    intro S T
    have hS : (S.card : ℤ) = ∑ g : G, if g ∈ S then (1 : ℤ) else 0 := by simp [Finset.sum_ite_mem]
    have hT : (T.card : ℤ) = ∑ h : G, if h ∈ T then (1 : ℤ) else 0 := by simp [Finset.sum_ite_mem]
    rw [hS, hT, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    by_cases hg : g ∈ S <;> by_cases hh : h ∈ T <;> simp [hg, hh]
  have hsq : ∀ A : Finset G, (prodQuotDiff A) ^ 2 =
      ∑ g : G, ∑ h : G,
        ((if g ∈ (prodSet A) ∧ h ∈ (prodSet A) then (1 : ℤ) else 0) +
          (if g ∈ (quotSet A) ∧ h ∈ (quotSet A) then (1 : ℤ) else 0) -
          2 * (if g ∈ (prodSet A) ∧ h ∈ (quotSet A) then (1 : ℤ) else 0)) := by
    intro A
    rw [prodQuotDiff_def]
    have hbin : (((prodSet A).card : ℤ) - ((quotSet A).card : ℤ)) ^ 2 =
        ((prodSet A).card : ℤ) * ((prodSet A).card : ℤ) +
          ((quotSet A).card : ℤ) * ((quotSet A).card : ℤ) -
          2 * (((prodSet A).card : ℤ) * ((quotSet A).card : ℤ)) := by ring
    rw [hbin, hprod_mul (prodSet A) (prodSet A), hprod_mul (quotSet A) (quotSet A),
      hprod_mul (prodSet A) (quotSet A), Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [momentSum_def]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hswap : (∑ g : G, ∑ A : Finset G, ∑ h : G,
      ((if g ∈ (prodSet A) ∧ h ∈ (prodSet A) then (1 : ℤ) else 0) +
        (if g ∈ (quotSet A) ∧ h ∈ (quotSet A) then (1 : ℤ) else 0) -
        2 * (if g ∈ (prodSet A) ∧ h ∈ (quotSet A) then (1 : ℤ) else 0))) =
      ∑ g : G, ∑ h : G,
        (((#{A : Finset G | g ∈ (prodSet A) ∧ h ∈ (prodSet A)} : ℤ) +
          (#{A : Finset G | g ∈ (quotSet A) ∧ h ∈ (quotSet A)} : ℤ)) -
          2 * (#{A : Finset G | g ∈ (prodSet A) ∧ h ∈ (quotSet A)} : ℤ)) := by
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  rw [hswap]
  have hie : ∀ g h : G,
      ((#{A : Finset G | g ∈ (prodSet A) ∧ h ∈ (prodSet A)} : ℤ) +
        (#{A : Finset G | g ∈ (quotSet A) ∧ h ∈ (quotSet A)} : ℤ) -
        2 * (#{A : Finset G | g ∈ (prodSet A) ∧ h ∈ (quotSet A)} : ℤ)) =
      (((forbProdDigraph G g).merrifieldSimmonsIndex : ℤ) -
        ((forbProdDigraph G h).merrifieldSimmonsIndex : ℤ) +
        ((forbQuotDigraph G h).merrifieldSimmonsIndex : ℤ) -
        ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℤ)) +
      ((forbPPDigraph G g h).merrifieldSimmonsIndex +
        (forbQQDigraph G g h).merrifieldSimmonsIndex -
        2 * ((forbPQDigraph G g h).merrifieldSimmonsIndex : ℤ)) := by
    intro g h
    have hPP := card_and_eq_two_pow_sub (fun A : Finset G ↦ g ∈ (prodSet A))
      (fun A : Finset G ↦ h ∈ (prodSet A))
    have hQQ := card_and_eq_two_pow_sub (fun A : Finset G ↦ g ∈ (quotSet A))
      (fun A : Finset G ↦ h ∈ (quotSet A))
    have hPQ := card_and_eq_two_pow_sub (fun A : Finset G ↦ g ∈ (prodSet A))
      (fun A : Finset G ↦ h ∈ (quotSet A))
    rw [← forbProdDigraph_merrifieldSimmonsIndex_eq g,
      ← forbProdDigraph_merrifieldSimmonsIndex_eq h,
      ← forbPPDigraph_merrifieldSimmonsIndex_eq g h] at hPP
    rw [← forbQuotDigraph_merrifieldSimmonsIndex_eq g,
      ← forbQuotDigraph_merrifieldSimmonsIndex_eq h,
      ← forbQQDigraph_merrifieldSimmonsIndex_eq g h] at hQQ
    rw [← forbProdDigraph_merrifieldSimmonsIndex_eq g,
      ← forbQuotDigraph_merrifieldSimmonsIndex_eq h,
      ← forbPQDigraph_merrifieldSimmonsIndex_eq g h] at hPQ
    linarith
  simp_rw [hie]
  have hsum_add : ∀ a b : G → G → ℤ,
      (∑ g : G, ∑ h : G, (a g h + b g h)) =
        (∑ g : G, ∑ h : G, a g h) + ∑ g : G, ∑ h : G, b g h := by
    intro a b
    simp_rw [Finset.sum_add_distrib]
  rw [hsum_add]
  have hcancel : (∑ g : G, ∑ h : G,
      (((forbProdDigraph G g).merrifieldSimmonsIndex : ℤ) -
        ((forbProdDigraph G h).merrifieldSimmonsIndex : ℤ) +
        ((forbQuotDigraph G h).merrifieldSimmonsIndex : ℤ) -
        ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℤ))) = 0 := by
    have hconst : ∀ f : G → ℤ,
        (∑ g : G, ∑ h : G, (f g - f h)) = 0 := fun f ↦ by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum, sub_self]
    have hrearr : ∀ g h : G,
        (((forbProdDigraph G g).merrifieldSimmonsIndex : ℤ) -
          ((forbProdDigraph G h).merrifieldSimmonsIndex : ℤ) +
          ((forbQuotDigraph G h).merrifieldSimmonsIndex : ℤ) -
          ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℤ)) =
        (((forbProdDigraph G g).merrifieldSimmonsIndex : ℤ) -
          ((forbProdDigraph G h).merrifieldSimmonsIndex : ℤ)) -
        (((forbQuotDigraph G g).merrifieldSimmonsIndex : ℤ) -
          ((forbQuotDigraph G h).merrifieldSimmonsIndex : ℤ)) := fun g h ↦ by ring
    have hsplit_gh : ∀ a b : G → G → ℤ,
        (∑ g : G, ∑ h : G, (a g h - b g h)) =
          (∑ g : G, ∑ h : G, a g h) - ∑ g : G, ∑ h : G, b g h := fun a b ↦ by
      simp_rw [Finset.sum_sub_distrib]
    simp_rw [hrearr]
    rw [hsplit_gh, hconst, hconst, sub_zero]
  rw [hcancel, zero_add]

/-- Diagonal specialization of `forbPPDigraph`: `F_{PP}(g, g) = F_P(g)`. -/
@[simp]
theorem forbPPDigraph_self (G : Type*) [Group G] (g : G) :
    forbPPDigraph G g g = forbProdDigraph G g := by
  rw [forbPPDigraph_eq_sup, sup_idem]

/-- Diagonal specialization of `forbQQDigraph`: `F_{QQ}(g, g) = F_Q(g)`. -/
@[simp]
theorem forbQQDigraph_self (G : Type*) [Group G] (g : G) :
    forbQQDigraph G g g = forbQuotDigraph G g := by
  rw [forbQQDigraph_eq_sup, sup_idem]

/-- Diagonal/off-diagonal split of `M_2(G)`:
`M_2(G) = ∑ g, (i(F_P(g)) + i(F_Q(g)) - 2 * i(F_{PQ}(g, g))) +
  ∑ p ∈ filter (p.1 ≠ p.2), (i(F_{PP}(p.1, p.2)) + i(F_{QQ}(p.1, p.2)) - 2 * i(F_{PQ}(p.1, p.2)))`.
-/
theorem momentSum_two_eq_split (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    momentSum G 2 =
      ∑ g : G,
        (((forbProdDigraph G g).merrifieldSimmonsIndex : ℤ) +
          ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℤ) -
          2 * ((forbPQDigraph G g g).merrifieldSimmonsIndex : ℤ)) +
      ∑ p ∈ Finset.univ.filter (fun p : G × G ↦ p.1 ≠ p.2),
        ((forbPPDigraph G p.1 p.2).merrifieldSimmonsIndex +
          (forbQQDigraph G p.1 p.2).merrifieldSimmonsIndex -
          2 * ((forbPQDigraph G p.1 p.2).merrifieldSimmonsIndex : ℤ)) := by
  rw [momentSum_two_eq, ← Finset.sum_product']
  let F : G × G → ℤ := fun p ↦
    ((forbPPDigraph G p.1 p.2).merrifieldSimmonsIndex +
      (forbQQDigraph G p.1 p.2).merrifieldSimmonsIndex -
      2 * ((forbPQDigraph G p.1 p.2).merrifieldSimmonsIndex : ℤ))
  change ∑ p : G × G, F p = _
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (G × G))
    (fun p : G × G ↦ p.1 = p.2) F]
  have hdiag : ∑ p ∈ Finset.univ.filter (fun p : G × G ↦ p.1 = p.2), F p =
      ∑ g : G,
        (((forbProdDigraph G g).merrifieldSimmonsIndex : ℤ) +
          ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℤ) -
          2 * ((forbPQDigraph G g g).merrifieldSimmonsIndex : ℤ)) := by
    refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        have h1 : p₁.1 = p₁.2 := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1 = p₂.2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext h (h1.symm.trans (h.trans h2)))
      (fun g _ ↦ ⟨(g, g), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun p hp ↦ by
        have h1 : p.1 = p.2 := (Finset.mem_filter.mp hp).2
        dsimp only [F]
        rw [← h1, forbPPDigraph_self, forbQQDigraph_self])
  have hoff : Finset.univ.filter (fun p : G × G ↦ ¬ p.1 = p.2) =
      Finset.univ.filter (fun p : G × G ↦ p.1 ≠ p.2) := by
    ext p
    simp
  rw [hdiag, hoff]

/-- Second-moment upper bound over ordered distinct pairs `(p.1, p.2)` with `p.1 ≠ p.2`:
`M_2(G) ≤ ∑ g, i(F_P(g)) + ∑ g, i(F_Q(g)) + ∑ p ∈ filter (p.1 ≠ p.2), i(F_{PP}(p.1, p.2)) +
  ∑ p ∈ filter (p.1 ≠ p.2), i(F_{QQ}(p.1, p.2))`. -/
theorem momentSum_two_le (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    (momentSum G 2 : ℝ) ≤
      ∑ g : G, ((forbProdDigraph G g).merrifieldSimmonsIndex : ℝ) +
      ∑ g : G, ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℝ) +
      ∑ p ∈ Finset.univ.filter (fun p : G × G ↦ p.1 ≠ p.2),
        ((forbPPDigraph G p.1 p.2).merrifieldSimmonsIndex : ℝ) +
      ∑ p ∈ Finset.univ.filter (fun p : G × G ↦ p.1 ≠ p.2),
        ((forbQQDigraph G p.1 p.2).merrifieldSimmonsIndex : ℝ) := by
  have hsplit := congrArg (Int.cast (R := ℝ)) (momentSum_two_eq_split G)
  push_cast at hsplit
  rw [hsplit]
  have h1 : ∀ g : G,
      ((forbProdDigraph G g).merrifieldSimmonsIndex : ℝ) +
        ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℝ) -
        2 * ((forbPQDigraph G g g).merrifieldSimmonsIndex : ℝ) ≤
      ((forbProdDigraph G g).merrifieldSimmonsIndex : ℝ) +
        ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℝ) := fun g ↦ by
    have hnn : (0 : ℝ) ≤ 2 * ((forbPQDigraph G g g).merrifieldSimmonsIndex : ℝ) := by positivity
    linarith
  have h2 : ∀ p : G × G,
      ((forbPPDigraph G p.1 p.2).merrifieldSimmonsIndex : ℝ) +
        ((forbQQDigraph G p.1 p.2).merrifieldSimmonsIndex : ℝ) -
        2 * ((forbPQDigraph G p.1 p.2).merrifieldSimmonsIndex : ℝ) ≤
      ((forbPPDigraph G p.1 p.2).merrifieldSimmonsIndex : ℝ) +
        ((forbQQDigraph G p.1 p.2).merrifieldSimmonsIndex : ℝ) := fun p ↦ by
    have hnn : (0 : ℝ) ≤ 2 * ((forbPQDigraph G p.1 p.2).merrifieldSimmonsIndex : ℝ) := by
      positivity
    linarith
  have hs1 := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) ↦ h1 g
  have hs2 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ.filter (fun p : G × G ↦ p.1 ≠ p.2)) ↦
    h2 p
  rw [Finset.sum_add_distrib] at hs1 hs2
  linarith

/-- Iterated `erase`-sum form of `momentSum_two_le`:
`M_2(G) ≤ ∑ g, i(F_P(g)) + ∑ g, i(F_Q(g)) +
  ∑ g, ∑ h ∈ Finset.univ.erase g, i(F_{PP}(g, h)) +
  ∑ g, ∑ h ∈ Finset.univ.erase g, i(F_{QQ}(g, h))`. -/
theorem momentSum_two_le_erase (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    (momentSum G 2 : ℝ) ≤
      ∑ g : G, ((forbProdDigraph G g).merrifieldSimmonsIndex : ℝ) +
      ∑ g : G, ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℝ) +
      ∑ g : G, ∑ h ∈ Finset.univ.erase g, ((forbPPDigraph G g h).merrifieldSimmonsIndex : ℝ) +
      ∑ g : G, ∑ h ∈ Finset.univ.erase g, ((forbQQDigraph G g h).merrifieldSimmonsIndex : ℝ) := by
  have hrew : ∀ F : G → G → ℝ,
      ∑ p ∈ Finset.univ.filter (fun p : G × G ↦ p.1 ≠ p.2), F p.1 p.2 =
        ∑ g : G, ∑ h ∈ Finset.univ.erase g, F g h := by
    intro F
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have her : Finset.univ.erase g = Finset.univ.filter (fun h : G ↦ g ≠ h) := by
      ext h
      simp [Finset.mem_erase, ne_comm]
    rw [her, Finset.sum_filter]
  calc
    (momentSum G 2 : ℝ)
      ≤ ∑ g : G, ((forbProdDigraph G g).merrifieldSimmonsIndex : ℝ) +
          ∑ g : G, ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℝ) +
          ∑ p ∈ Finset.univ.filter (fun p : G × G ↦ p.1 ≠ p.2),
            ((forbPPDigraph G p.1 p.2).merrifieldSimmonsIndex : ℝ) +
          ∑ p ∈ Finset.univ.filter (fun p : G × G ↦ p.1 ≠ p.2),
            ((forbQQDigraph G p.1 p.2).merrifieldSimmonsIndex : ℝ) := momentSum_two_le G
    _ = ∑ g : G, ((forbProdDigraph G g).merrifieldSimmonsIndex : ℝ) +
          ∑ g : G, ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℝ) +
          ∑ g : G, ∑ h ∈ Finset.univ.erase g,
            ((forbPPDigraph G g h).merrifieldSimmonsIndex : ℝ) +
          ∑ g : G, ∑ h ∈ Finset.univ.erase g,
            ((forbQQDigraph G g h).merrifieldSimmonsIndex : ℝ) := by
        rw [hrew (fun g h ↦ ((forbPPDigraph G g h).merrifieldSimmonsIndex : ℝ)),
          hrew (fun g h ↦ ((forbQQDigraph G g h).merrifieldSimmonsIndex : ℝ))]

/-- `DecidableEq`-free `Finset.offDiag` form of `momentSum_two_le`. -/
theorem momentSum_two_le_offDiag (G : Type*) [Group G] [Fintype G] :
    (momentSum G 2 : ℝ) ≤
      ∑ g : G, ((forbProdDigraph G g).merrifieldSimmonsIndex : ℝ) +
      ∑ g : G, ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℝ) +
      ∑ p ∈ (Finset.univ : Finset G).offDiag,
        ((forbPPDigraph G p.1 p.2).merrifieldSimmonsIndex : ℝ) +
      ∑ p ∈ (Finset.univ : Finset G).offDiag,
        ((forbQQDigraph G p.1 p.2).merrifieldSimmonsIndex : ℝ) := by
  classical
  have hoff : (Finset.univ : Finset G).offDiag =
      Finset.univ.filter (fun p : G × G ↦ p.1 ≠ p.2) := by
    ext p
    simp
  rw [hoff]
  exact momentSum_two_le G

end SecondMomentIdentities

section DoubleForbiddanceBounds

/-- Monotonicity bound `i(F_{PP}(g, h)) ≤ min (i(F_P(g))) (i(F_P(h)))`. -/
theorem forbPPDigraph_merrifieldSimmonsIndex_le_min {G : Type*} [Group G] [Fintype G]
    (g h : G) :
    (forbPPDigraph G g h).merrifieldSimmonsIndex ≤
      min (forbProdDigraph G g).merrifieldSimmonsIndex
        (forbProdDigraph G h).merrifieldSimmonsIndex := by
  rw [forbPPDigraph_eq_sup]
  exact le_min (Digraph.merrifieldSimmonsIndex_antitone le_sup_left)
    (Digraph.merrifieldSimmonsIndex_antitone le_sup_right)

/-- Exponential upper bound for distinct double-quotient forbiddance: for `g ≠ h`,
`(i(F_{QQ}(g, h)) : ℝ) ≤ (19 : ℝ) ^ ((Fintype.card G : ℝ) / 6)`. -/
theorem forbQQDigraph_merrifieldSimmonsIndex_le {G : Type*} [Group G] [Fintype G]
    {g h : G} (hgh : g ≠ h) :
    ((forbQQDigraph G g h).merrifieldSimmonsIndex : ℝ) ≤ (19 : ℝ) ^ ((Fintype.card G : ℝ) / 6) := by
  classical
  by_cases h1 : g = 1 ∨ h = 1
  · have hind : (forbQQDigraph G g h).indepFinsets = {∅} := by
      ext I
      simp only [Digraph.mem_indepFinsets, forbQQDigraph_adj, Finset.mem_singleton]
      constructor
      · intro hI
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        refine hI hx hx ?_
        rcases h1 with rfl | rfl <;> simp
      · rintro rfl
        simp
    rw [Digraph.merrifieldSimmonsIndex_def, hind, Finset.card_singleton, Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) (by positivity)
  · push Not at h1
    rcases h1 with ⟨hg1, hh1⟩
    have hloop : (forbQQDigraph G g h).IsLoopless := by
      rw [Digraph.isLoopless_iff]
      intro x hadj
      rw [forbQQDigraph_adj, mul_inv_cancel] at hadj
      exact hadj.elim (fun h1g ↦ hg1 h1g.symm) (fun h1h ↦ hh1 h1h.symm)
    let Γ : SimpleGraph G := (forbQQDigraph G g h).toSimpleGraphInclusive
    have hΓ_adj : ∀ x y : G, Γ.Adj x y ↔
        y = g⁻¹ * x ∨ y = h⁻¹ * x ∨ y = g * x ∨ y = h * x := by
      intro x y
      simp only [Γ, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, forbQQDigraph_adj]
      have hxy : x * y⁻¹ = g ↔ y = g⁻¹ * x := by
        constructor
        · intro heq
          calc
            y = (y⁻¹)⁻¹ := (inv_inv y).symm
            _ = (x⁻¹ * g)⁻¹ := by rw [eq_inv_mul_of_mul_eq heq]
            _ = g⁻¹ * x := by rw [mul_inv_rev, inv_inv]
        · rintro rfl
          rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
      have hxy' : x * y⁻¹ = h ↔ y = h⁻¹ * x := by
        constructor
        · intro heq
          calc
            y = (y⁻¹)⁻¹ := (inv_inv y).symm
            _ = (x⁻¹ * h)⁻¹ := by rw [eq_inv_mul_of_mul_eq heq]
            _ = h⁻¹ * x := by rw [mul_inv_rev, inv_inv]
        · rintro rfl
          rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
      have hyx : y * x⁻¹ = g ↔ y = g * x := mul_inv_eq_iff_eq_mul
      have hyx' : y * x⁻¹ = h ↔ y = h * x := mul_inv_eq_iff_eq_mul
      rw [hxy, hxy', hyx, hyx']
      constructor
      · rintro ⟨_, hrel⟩
        rcases hrel with (h' | h') | (h' | h') <;> simp [h']
      · intro hor
        refine ⟨?_, ?_⟩
        · rintro rfl
          rcases hor with heq | heq | heq | heq
          · exact hg1 (inv_eq_one.mp (mul_eq_right.mp heq.symm))
          · exact hh1 (inv_eq_one.mp (mul_eq_right.mp heq.symm))
          · exact hg1 (mul_eq_right.mp heq.symm)
          · exact hh1 (mul_eq_right.mp heq.symm)
        · rcases hor with h' | h' | h' | h'
          · exact Or.inl (Or.inl h')
          · exact Or.inl (Or.inr h')
          · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr h')
    have hnbhd : ∀ x : G, Γ.neighborFinset x = {g⁻¹ * x, h⁻¹ * x, g * x, h * x} := by
      intro x
      ext y
      rw [SimpleGraph.mem_neighborFinset, hΓ_adj]
      simp only [Finset.mem_insert, Finset.mem_singleton]
    have hdeg : ∀ x : G, 2 ≤ Γ.degree x ∧ Γ.degree x ≤ 4 := fun x ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbhd x]
      refine ⟨?_, ?_⟩
      · have hne : g⁻¹ * x ≠ h⁻¹ * x := fun heq ↦ hgh (inv_injective (mul_right_cancel heq))
        have hpair : ({g⁻¹ * x, h⁻¹ * x} : Finset G) ⊆ {g⁻¹ * x, h⁻¹ * x, g * x, h * x} := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
          tauto
        calc
          2 = ({g⁻¹ * x, h⁻¹ * x} : Finset G).card := (Finset.card_pair hne).symm
          _ ≤ ({g⁻¹ * x, h⁻¹ * x, g * x, h * x} : Finset G).card := Finset.card_le_card hpair
      · calc
          ({g⁻¹ * x, h⁻¹ * x, g * x, h * x} : Finset G).card
            ≤ ({h⁻¹ * x, g * x, h * x} : Finset G).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({g * x, h * x} : Finset G).card + 1 + 1 := by
                gcongr; exact Finset.card_insert_le _ _
          _ ≤ ({h * x} : Finset G).card + 1 + 1 + 1 := by
                gcongr; exact Finset.card_insert_le _ _
          _ = 4 := by simp
    rw [hloop.merrifieldSimmonsIndex_eq_toSimpleGraphInclusive]
    exact SimpleGraph.merrifieldSimmonsIndex_le_rpow_nineteen_div_six hdeg

/-- Strict `1.68 ^ |G|` bound for distinct double-quotient forbiddance (`g ≠ h`). -/
theorem forbQQDigraph_merrifieldSimmonsIndex_lt {G : Type*} [Group G] [Fintype G]
    {g h : G} (hgh : g ≠ h) :
    ((forbQQDigraph G g h).merrifieldSimmonsIndex : ℝ) < (1.68 : ℝ) ^ Fintype.card G :=
  (forbQQDigraph_merrifieldSimmonsIndex_le hgh).trans_lt
    (rpow_nineteen_div_six_lt Fintype.card_pos)

private lemma rpow_central_PP_chain {N s b : ℕ} (hsN : s ≤ N) (hbs : 2 * b ≤ s) :
    (7 : ℝ) ^ (((N - s : ℕ) : ℝ) / 4) * (2 * (7 : ℝ) ^ (-(1 : ℝ) / 4)) ^ b ≤
      (7 : ℝ) ^ ((N : ℝ) / 4) := by
  have h7pos : (0 : ℝ) < 7 := by norm_num
  have h2_ge : (1 : ℝ) ≤ 2 * (7 : ℝ) ^ (-(1 : ℝ) / 4) := by
    have hpow : (7 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
      have h4 : ((7 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 ≤ (2 : ℝ) ^ 4 := by
        rw [← Real.rpow_natCast ((7 : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul h7pos.le]
        norm_num
      exact le_of_pow_le_pow_left₀ (by decide) (by norm_num) h4
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg h7pos.le (-(1 : ℝ) / 4))
    rwa [← Real.rpow_add h7pos, show (1 : ℝ) / 4 + -(1 : ℝ) / 4 = 0 by ring, Real.rpow_zero] at hmul
  have hstep1 : (2 * (7 : ℝ) ^ (-(1 : ℝ) / 4)) ^ b ≤
      (2 * (7 : ℝ) ^ (-(1 : ℝ) / 4)) ^ ((s : ℝ) / 2) := by
    rw [← Real.rpow_natCast (2 * (7 : ℝ) ^ (-(1 : ℝ) / 4)) b]
    refine Real.rpow_le_rpow_of_exponent_le h2_ge ?_
    have hbs_r : (2 : ℝ) * (b : ℝ) ≤ (s : ℝ) := by exact_mod_cast hbs
    linarith
  have hsqrt2 : Real.sqrt 2 * (7 : ℝ) ^ (-(3 : ℝ) / 8) ≤ 1 := by
    have h8 : (Real.sqrt 2 * (7 : ℝ) ^ (-(3 : ℝ) / 8)) ^ 8 ≤ (1 : ℝ) ^ 8 := by
      rw [mul_pow, show (Real.sqrt 2) ^ 8 = ((Real.sqrt 2) ^ 2) ^ 4 by ring,
        Real.sq_sqrt (by norm_num), ← Real.rpow_natCast ((7 : ℝ) ^ (-(3 : ℝ) / 8)) 8,
        ← Real.rpow_mul h7pos.le]
      norm_num
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) h8
  have hsplit : (7 : ℝ) ^ (((N - s : ℕ) : ℝ) / 4) *
      (2 * (7 : ℝ) ^ (-(1 : ℝ) / 4)) ^ ((s : ℝ) / 2) =
      (7 : ℝ) ^ ((N : ℝ) / 4) * (Real.sqrt 2 * (7 : ℝ) ^ (-(3 : ℝ) / 8)) ^ (s : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg h7pos.le _),
      ← Real.rpow_mul h7pos.le, Nat.cast_sub hsN, Real.sqrt_eq_rpow,
      Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg h7pos.le _),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul h7pos.le]
    have h2exp : (2 : ℝ) ^ ((s : ℝ) / 2) = (2 : ℝ) ^ ((1 : ℝ) / 2 * (s : ℝ)) := by ring_nf
    have h7exp : (7 : ℝ) ^ (((N : ℝ) - (s : ℝ)) / 4) * (7 : ℝ) ^ (-(1 : ℝ) / 4 * ((s : ℝ) / 2)) =
        (7 : ℝ) ^ ((N : ℝ) / 4) * (7 : ℝ) ^ (-(3 : ℝ) / 8 * (s : ℝ)) := by
      rw [← Real.rpow_add h7pos, ← Real.rpow_add h7pos]
      congr 1
      ring
    rw [h2exp]
    calc
      (7 : ℝ) ^ (((N : ℝ) - (s : ℝ)) / 4) *
          ((2 : ℝ) ^ ((1 : ℝ) / 2 * (s : ℝ)) * (7 : ℝ) ^ (-(1 : ℝ) / 4 * ((s : ℝ) / 2)))
        = (7 : ℝ) ^ (((N : ℝ) - (s : ℝ)) / 4) * (7 : ℝ) ^ (-(1 : ℝ) / 4 * ((s : ℝ) / 2)) *
            (2 : ℝ) ^ ((1 : ℝ) / 2 * (s : ℝ)) := by ring
      _ = (7 : ℝ) ^ ((N : ℝ) / 4) * (7 : ℝ) ^ (-(3 : ℝ) / 8 * (s : ℝ)) *
            (2 : ℝ) ^ ((1 : ℝ) / 2 * (s : ℝ)) := by rw [h7exp]
      _ = (7 : ℝ) ^ ((N : ℝ) / 4) *
            ((2 : ℝ) ^ ((1 : ℝ) / 2 * (s : ℝ)) * (7 : ℝ) ^ (-(3 : ℝ) / 8 * (s : ℝ))) := by ring
  calc
    (7 : ℝ) ^ (((N - s : ℕ) : ℝ) / 4) * (2 * (7 : ℝ) ^ (-(1 : ℝ) / 4)) ^ b
      ≤ (7 : ℝ) ^ (((N - s : ℕ) : ℝ) / 4) *
          (2 * (7 : ℝ) ^ (-(1 : ℝ) / 4)) ^ ((s : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hstep1 (Real.rpow_nonneg h7pos.le _)
    _ = (7 : ℝ) ^ ((N : ℝ) / 4) * (Real.sqrt 2 * (7 : ℝ) ^ (-(3 : ℝ) / 8)) ^ (s : ℝ) := hsplit
    _ ≤ (7 : ℝ) ^ ((N : ℝ) / 4) * (1 : ℝ) ^ (s : ℝ) := by
        gcongr
    _ = (7 : ℝ) ^ ((N : ℝ) / 4) := by simp

private lemma adj_forbPPDigraph_iff {G : Type*} [Group G] (g h x y : G) :
    (forbPPDigraph G g h).Adj x y ↔ y = x⁻¹ * g ∨ y = x⁻¹ * h := by
  rw [forbPPDigraph_adj]
  exact or_congr eq_inv_mul_iff_mul_eq.symm eq_inv_mul_iff_mul_eq.symm

private lemma symmetric_forbPPDigraph_of_mem_center {G : Type*} [Group G] {g h : G}
    (hg : g ∈ Subgroup.center G) (hh : h ∈ Subgroup.center G) :
    (forbPPDigraph G g h).IsSymmetric := by
  intro x y hadj
  rw [forbPPDigraph_adj] at hadj ⊢
  have hcomm : ∀ c ∈ Subgroup.center G, x * y = c → y * x = c := fun c hc hxy ↦ by
    have hy : y = x⁻¹ * c := eq_inv_mul_of_mul_eq hxy
    rw [hy, mul_assoc, ← Subgroup.mem_center_iff.mp hc x, ← mul_assoc, inv_mul_cancel, one_mul]
  exact hadj.imp (hcomm g hg) (hcomm h hh)

private lemma degree_forbPPDigraph_toSimpleGraphInclusive_of_mem_center {G : Type*} [Group G]
    {g h : G} (hgh : g ≠ h) (hg : g ∈ Subgroup.center G) (hh : h ∈ Subgroup.center G)
    [(forbPPDigraph G g h).toSimpleGraphInclusive.LocallyFinite] :
    (∀ x : G, ¬ (forbPPDigraph G g h).Adj x x →
      (forbPPDigraph G g h).toSimpleGraphInclusive.degree x = 2) ∧
    (∀ x : G, (forbPPDigraph G g h).Adj x x →
      (forbPPDigraph G g h).toSimpleGraphInclusive.degree x = 1) := by
  let D : Digraph G := forbPPDigraph G g h
  let Γ : SimpleGraph G := D.toSimpleGraphInclusive
  have hsymm : D.IsSymmetric := symmetric_forbPPDigraph_of_mem_center hg hh
  have hΓ_adj : ∀ x y : G, Γ.Adj x y ↔ x ≠ y ∧ (y = x⁻¹ * g ∨ y = x⁻¹ * h) := by
    intro x y
    simp only [Γ, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    have hrev : D.Adj y x ↔ D.Adj x y := ⟨fun hxy ↦ hsymm hxy, fun hxy ↦ hsymm hxy⟩
    rw [hrev, or_self, adj_forbPPDigraph_iff]
  have hne_gh : ∀ x : G, x⁻¹ * g ≠ x⁻¹ * h := fun x heq ↦ hgh (mul_left_cancel heq)
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hxg : x ≠ x⁻¹ * g := fun h1 ↦ hx ((adj_forbPPDigraph_iff g h x x).mpr (Or.inl h1))
    have hxh : x ≠ x⁻¹ * h := fun h1 ↦ hx ((adj_forbPPDigraph_iff g h x x).mpr (Or.inr h1))
    have hnb : Γ.neighborSet x = {x⁻¹ * g, x⁻¹ * h} := by
      ext y
      rw [SimpleGraph.mem_neighborSet, hΓ_adj]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨by rcases hy with rfl | rfl <;> assumption, hy⟩⟩
    rw [← SimpleGraph.ncard_neighborSet, hnb, Set.ncard_pair (hne_gh x)]
  · rcases (adj_forbPPDigraph_iff g h x x).mp hx with hxg | hxh
    · have hxh : x ≠ x⁻¹ * h := fun h1 ↦ hne_gh x (hxg.symm.trans h1)
      have hnb : Γ.neighborSet x = {x⁻¹ * h} := by
        ext y
        rw [SimpleGraph.mem_neighborSet, hΓ_adj]
        simp only [Set.mem_singleton_iff]
        exact ⟨fun ⟨hxy, hor⟩ ↦ hor.resolve_left (fun h1 ↦ hxy (hxg.trans h1.symm)),
          fun hy ↦ ⟨hy ▸ hxh, Or.inr hy⟩⟩
      rw [← SimpleGraph.ncard_neighborSet, hnb, Set.ncard_singleton]
    · have hxg : x ≠ x⁻¹ * g := fun h1 ↦ hne_gh x (h1.symm.trans hxh)
      have hnb : Γ.neighborSet x = {x⁻¹ * g} := by
        ext y
        rw [SimpleGraph.mem_neighborSet, hΓ_adj]
        simp only [Set.mem_singleton_iff]
        exact ⟨fun ⟨hxy, hor⟩ ↦ hor.resolve_right (fun h1 ↦ hxy (hxh.trans h1.symm)),
          fun hy ↦ ⟨hy ▸ hxg, Or.inl hy⟩⟩
      rw [← SimpleGraph.ncard_neighborSet, hnb, Set.ncard_singleton]

private lemma simpleGraph_merrifieldSimmonsIndex_le_of_degree_le_two {W : Type*} [Fintype W]
    (H : SimpleGraph W) [H.LocallyFinite] (hdeg : ∀ v : W, H.degree v ≤ 2)
    {s : ℕ} (hs : ∑ v : W, (2 - H.degree v) ≤ s) :
    ∃ b : ℕ, 2 * b ≤ s ∧
      (H.merrifieldSimmonsIndex : ℝ) ≤
        (7 : ℝ) ^ ((Fintype.card W : ℝ) / 4) * (2 * (7 : ℝ) ^ (-(1 : ℝ) / 4)) ^ b := by
  classical
  let σEquiv : (Σ c : H.ConnectedComponent, c.supp) ≃ W :=
    { toFun := fun ⟨_, v⟩ ↦ v.1
      invFun := fun v ↦ ⟨H.connectedComponentMk v, ⟨v, rfl⟩⟩
      left_inv := fun ⟨c, v⟩ ↦ by
        obtain ⟨x, hx⟩ := v
        have h : H.connectedComponentMk x = c := hx
        subst h
        rfl
      right_inv := fun _ ↦ rfl }
  have hsum_supp_card : ∑ c : H.ConnectedComponent, Fintype.card c.supp = Fintype.card W := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr σEquiv
  have hdeg_comp : ∀ (c : H.ConnectedComponent) (v : c.supp),
      (H.induce c.supp).degree v = H.degree v.1 := fun c v ↦ by
    convert SimpleGraph.degree_induce_of_neighborSet_subset fun _ hw ↦
      (c.mem_supp_congr_adj hw).mp v.2
  let defSum : H.ConnectedComponent → ℕ :=
    fun c ↦ ∑ v : c.supp, (2 - (H.induce c.supp).degree v)
  have hdef_total : ∑ c : H.ConnectedComponent, defSum c = ∑ v : W, (2 - H.degree v) := by
    dsimp only [defSum]
    rw [← Fintype.sum_sigma
      (f := fun p : (Σ c : H.ConnectedComponent, c.supp) ↦ 2 - (H.induce p.1.supp).degree p.2)]
    refine Fintype.sum_equiv σEquiv _ _ fun ⟨c, v⟩ ↦ ?_
    dsimp only [σEquiv, Equiv.coe_fn_mk]
    rw [hdeg_comp c v]
  have hclass : ∀ c : H.ConnectedComponent,
      (defSum c = 2 ∧
        ((H.induce c.supp).merrifieldSimmonsIndex : ℝ) ≤
          2 * (7 : ℝ) ^ (((Fintype.card c.supp : ℝ) - 1) / 4)) ∨
      (defSum c = 0 ∧ 3 ≤ Fintype.card c.supp ∧
        ((H.induce c.supp).merrifieldSimmonsIndex : ℝ) ≤
          (7 : ℝ) ^ ((Fintype.card c.supp : ℝ) / 4)) := by
    intro c
    have hconn : (H.induce c.supp).Connected := c.connected_toSimpleGraph
    have hdegc : ∀ v : c.supp, (H.induce c.supp).degree v ≤ 2 := fun v ↦ by
      rw [hdeg_comp c v]
      exact hdeg v.1
    rcases hconn.merrifieldSimmonsIndex_of_degree_le_two hdegc with
      ⟨e, hms⟩ | ⟨h3, e, hms⟩
    · refine Or.inl ⟨?_, ?_⟩
      · have hdef_eq : defSum c =
            ∑ u : Fin (Fintype.card c.supp),
              (2 - (SimpleGraph.pathGraph (Fintype.card c.supp)).degree u) := by
          dsimp only [defSum]
          rw [← e.toEquiv.sum_comp]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          congr 1
          exact (e.degree_eq v).symm
        have hpos : 1 ≤ Fintype.card c.supp :=
          Fintype.card_pos_iff.mpr c.nonempty_supp.to_subtype
        rw [hdef_eq]
        convert SimpleGraph.sum_two_sub_degree_pathGraph hpos
      · rw [hms]
        have hpos : 1 ≤ Fintype.card c.supp :=
          Fintype.card_pos_iff.mpr c.nonempty_supp.to_subtype
        exact Real.fib_add_two_le_two_mul_rpow_seven hpos
    · refine Or.inr ⟨?_, h3, ?_⟩
      · have hdef_eq : defSum c =
            ∑ u : Fin (Fintype.card c.supp),
              (2 - (SimpleGraph.cycleGraph (Fintype.card c.supp)).degree u) := by
          dsimp only [defSum]
          rw [← e.toEquiv.sum_comp]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          congr 1
          exact (e.degree_eq v).symm
        rw [hdef_eq]
        convert SimpleGraph.sum_two_sub_degree_cycleGraph h3
      · rw [hms]
        exact Real.lucas_le_rpow_seven_div_four (by omega) (by omega)
  let Cpath := Finset.univ.filter fun c : H.ConnectedComponent ↦ defSum c = 2
  let Ccyc := Finset.univ.filter fun c : H.ConnectedComponent ↦ defSum c ≠ 2
  refine ⟨Cpath.card, ?_, ?_⟩
  · have hsplit : ∑ c : H.ConnectedComponent, defSum c =
        ∑ c ∈ Cpath, defSum c + ∑ c ∈ Ccyc, defSum c :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun c ↦ defSum c = 2) defSum).symm
    have hp : ∑ c ∈ Cpath, defSum c = 2 * Cpath.card := by
      rw [Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2, Finset.sum_const,
        smul_eq_mul, mul_comm]
    have hc : ∑ c ∈ Ccyc, defSum c = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      have hne2 : defSum c ≠ 2 := (Finset.mem_filter.mp hc).2
      rcases hclass c with ⟨h2, _⟩ | ⟨h0, _⟩
      · exact False.elim (hne2 h2)
      · exact h0
    rw [hp, hc, add_zero, hdef_total] at hsplit
    exact hsplit.symm.trans_le hs
  · have hprod_split : (H.merrifieldSimmonsIndex : ℝ) =
        (∏ c ∈ Cpath, ((H.induce c.supp).merrifieldSimmonsIndex : ℝ)) *
        (∏ c ∈ Ccyc, ((H.induce c.supp).merrifieldSimmonsIndex : ℝ)) := by
      rw [SimpleGraph.merrifieldSimmonsIndex_eq_prod_connectedComponent]
      push_cast
      exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c ↦ defSum c = 2)
        (fun c ↦ ((H.induce c.supp).merrifieldSimmonsIndex : ℝ))).symm
    have hprod_path : ∏ c ∈ Cpath, ((H.induce c.supp).merrifieldSimmonsIndex : ℝ) ≤
        (2 * (7 : ℝ) ^ (-(1 : ℝ) / 4)) ^ Cpath.card *
          (7 : ℝ) ^ ((∑ c ∈ Cpath, (Fintype.card c.supp : ℝ)) / 4) := by
      calc
        ∏ c ∈ Cpath, ((H.induce c.supp).merrifieldSimmonsIndex : ℝ)
          ≤ ∏ c ∈ Cpath, (2 * (7 : ℝ) ^ (((Fintype.card c.supp : ℝ) - 1) / 4)) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun c hc ↦ ?_
              rcases hclass c with ⟨_, hle⟩ | ⟨h0, _⟩
              · exact hle
              · have h2 := (Finset.mem_filter.mp hc).2
                omega
        _ = (∏ _c ∈ Cpath, (2 : ℝ) * (7 : ℝ) ^ (-(1 : ℝ) / 4)) *
              ∏ c ∈ Cpath, (7 : ℝ) ^ ((Fintype.card c.supp : ℝ) / 4) := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun c _ ↦ ?_
              rw [show ((Fintype.card c.supp : ℝ) - 1) / 4 =
                  -(1 : ℝ) / 4 + (Fintype.card c.supp : ℝ) / 4 by ring,
                Real.rpow_add (by norm_num)]
              ring
        _ = (2 * (7 : ℝ) ^ (-(1 : ℝ) / 4)) ^ Cpath.card *
              (7 : ℝ) ^ ((∑ c ∈ Cpath, (Fintype.card c.supp : ℝ)) / 4) := by
              rw [Finset.prod_const, ← Real.rpow_sum_of_pos (by norm_num)]
              simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    have hprod_cyc : ∏ c ∈ Ccyc, ((H.induce c.supp).merrifieldSimmonsIndex : ℝ) ≤
        (7 : ℝ) ^ ((∑ c ∈ Ccyc, (Fintype.card c.supp : ℝ)) / 4) := by
      calc
        ∏ c ∈ Ccyc, ((H.induce c.supp).merrifieldSimmonsIndex : ℝ)
          ≤ ∏ c ∈ Ccyc, (7 : ℝ) ^ ((Fintype.card c.supp : ℝ) / 4) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun c hc ↦ ?_
              have hne2 : defSum c ≠ 2 := (Finset.mem_filter.mp hc).2
              rcases hclass c with ⟨h2, _⟩ | ⟨_, _, hle⟩
              · exact False.elim (hne2 h2)
              · exact hle
        _ = (7 : ℝ) ^ ((∑ c ∈ Ccyc, (Fintype.card c.supp : ℝ)) / 4) := by
              rw [← Real.rpow_sum_of_pos (by norm_num)]
              simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    have hsum_W : ∑ c ∈ Cpath, (Fintype.card c.supp : ℝ) +
        ∑ c ∈ Ccyc, (Fintype.card c.supp : ℝ) = (Fintype.card W : ℝ) := by
      rw [Finset.sum_filter_add_sum_filter_not Finset.univ (fun c ↦ defSum c = 2)
          (fun c ↦ (Fintype.card c.supp : ℝ)),
        ← Nat.cast_sum, hsum_supp_card]
    calc
      (H.merrifieldSimmonsIndex : ℝ)
        = (∏ c ∈ Cpath, ((H.induce c.supp).merrifieldSimmonsIndex : ℝ)) *
            (∏ c ∈ Ccyc, ((H.induce c.supp).merrifieldSimmonsIndex : ℝ)) := hprod_split
      _ ≤ ((2 * (7 : ℝ) ^ (-(1 : ℝ) / 4)) ^ Cpath.card *
              (7 : ℝ) ^ ((∑ c ∈ Cpath, (Fintype.card c.supp : ℝ)) / 4)) *
            (7 : ℝ) ^ ((∑ c ∈ Ccyc, (Fintype.card c.supp : ℝ)) / 4) :=
          mul_le_mul hprod_path hprod_cyc (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
            (by positivity)
      _ = (7 : ℝ) ^ ((Fintype.card W : ℝ) / 4) *
            (2 * (7 : ℝ) ^ (-(1 : ℝ) / 4)) ^ Cpath.card := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num), ← add_div, hsum_W, mul_comm]

/-- Central double-product bound: if `g ≠ h` and `g, h ∈ Subgroup.center G`, then
`(i(F_{PP}(g, h)) : ℝ) ≤ (7 : ℝ) ^ ((Fintype.card G : ℝ) / 4)`. -/
theorem forbPPDigraph_merrifieldSimmonsIndex_le_of_mem_center {G : Type*} [Group G] [Fintype G]
    {g h : G} (hgh : g ≠ h) (hg : g ∈ Subgroup.center G) (hh : h ∈ Subgroup.center G) :
    ((forbPPDigraph G g h).merrifieldSimmonsIndex : ℝ) ≤ (7 : ℝ) ^ ((Fintype.card G : ℝ) / 4) := by
  classical
  let D : Digraph G := forbPPDigraph G g h
  let Γ : SimpleGraph G := D.toSimpleGraphInclusive
  let V' : Set G := {x : G | ¬ D.Adj x x}
  let S : Set G := {x : G | D.Adj x x}
  let Γ' : SimpleGraph V' := Γ.induce V'
  obtain ⟨hdeg_V', hdeg_S⟩ := degree_forbPPDigraph_toSimpleGraphInclusive_of_mem_center hgh hg hh
  have hdeg_split : ∀ v : V', Γ'.degree v + #{s : S | Γ.Adj v.1 s.1} = 2 := by
    intro v
    have h1 : Γ'.degree v = (Γ.neighborFinset v.1 ∩ V'.toFinset).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← Finset.card_map (Function.Embedding.subtype (· ∈ V')),
        SimpleGraph.map_neighborFinset_induce]
    have h2 : #{s : S | Γ.Adj v.1 s.1} = (Γ.neighborFinset v.1 ∩ S.toFinset).card := by
      refine Finset.card_bij (fun s _ ↦ s.1)
        (fun s hs ↦ Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset Γ v.1 s.1).mpr (Finset.mem_filter.mp hs).2,
            Set.mem_toFinset.mpr s.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ by
          rcases Finset.mem_inter.mp hx with ⟨hnb, hxS⟩
          exact ⟨⟨x, Set.mem_toFinset.mp hxS⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (SimpleGraph.mem_neighborFinset Γ v.1 x).mp hnb⟩, rfl⟩)
    have hdisj : Disjoint (Γ.neighborFinset v.1 ∩ V'.toFinset)
        (Γ.neighborFinset v.1 ∩ S.toFinset) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hv' : x ∈ V' := Set.mem_toFinset.mp (Finset.mem_inter.mp hx1).2
      have hs : x ∈ S := Set.mem_toFinset.mp (Finset.mem_inter.mp hx2).2
      exact hv' hs
    have hunion : (Γ.neighborFinset v.1 ∩ V'.toFinset) ∪ (Γ.neighborFinset v.1 ∩ S.toFinset) =
        Γ.neighborFinset v.1 := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Set.mem_toFinset]
      by_cases hx : D.Adj x x <;> simp [V', S, hx]
    rw [h1, h2, ← Finset.card_union_of_disjoint hdisj, hunion,
      SimpleGraph.card_neighborFinset_eq_degree, hdeg_V' v.1 v.2]
  have hdeg_le_two : ∀ v : V', Γ'.degree v ≤ 2 := fun v ↦ by
    have := hdeg_split v
    omega
  have hdef_sum_le : ∑ v : V', (2 - Γ'.degree v) ≤ Fintype.card S := by
    have hpoint : ∀ v : V', 2 - Γ'.degree v = ∑ s : S, if Γ.Adj v.1 s.1 then 1 else 0 := by
      intro v
      have := hdeg_split v
      rw [← Finset.card_filter]
      omega
    simp_rw [hpoint]
    rw [Finset.sum_comm]
    calc
      ∑ s : S, ∑ v : V', (if Γ.Adj v.1 s.1 then 1 else 0)
        = ∑ s : S, #{v : V' | Γ.Adj v.1 s.1} :=
            Finset.sum_congr rfl fun s _ ↦ (Finset.card_filter _ _).symm
      _ ≤ ∑ s : S, Γ.degree s.1 := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_le_card_of_injOn Subtype.val
              (fun v hv ↦ by
                rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, Γ.adj_comm]
                exact (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2)
              (fun _ _ _ _ h ↦ Subtype.ext h)
      _ = ∑ _s : S, 1 := Finset.sum_congr rfl fun s _ ↦ hdeg_S s.1 s.2
      _ = Fintype.card S := by simp
  have hcard_part : Fintype.card V' + Fintype.card S = Fintype.card G := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
      (p := fun x : G ↦ D.Adj x x)
    simp only [Finset.card_univ] at hpart
    simpa [V', S, add_comm] using hpart
  have hsN : Fintype.card S ≤ Fintype.card G := by omega
  have hcard_V' : Fintype.card V' = Fintype.card G - Fintype.card S := by omega
  obtain ⟨b, h2b, hb_le⟩ :=
    simpleGraph_merrifieldSimmonsIndex_le_of_degree_le_two Γ' hdeg_le_two hdef_sum_le
  calc
    (D.merrifieldSimmonsIndex : ℝ)
      = (Γ'.merrifieldSimmonsIndex : ℝ) := by
          exact_mod_cast D.merrifieldSimmonsIndex_eq_toSimpleGraphInclusive_induce
    _ ≤ (7 : ℝ) ^ ((Fintype.card V' : ℝ) / 4) *
          (2 * (7 : ℝ) ^ (-(1 : ℝ) / 4)) ^ b := hb_le
    _ = (7 : ℝ) ^ (((Fintype.card G - Fintype.card S : ℕ) : ℝ) / 4) *
          (2 * (7 : ℝ) ^ (-(1 : ℝ) / 4)) ^ b := by rw [hcard_V']
    _ ≤ (7 : ℝ) ^ ((Fintype.card G : ℝ) / 4) := rpow_central_PP_chain hsN h2b

/-- Commutative-group specialization of
`forbPPDigraph_merrifieldSimmonsIndex_le_of_mem_center`. -/
theorem forbPPDigraph_merrifieldSimmonsIndex_le_of_commGroup {G : Type*} [CommGroup G] [Fintype G]
    {g h : G} (hgh : g ≠ h) :
    ((forbPPDigraph G g h).merrifieldSimmonsIndex : ℝ) ≤ (7 : ℝ) ^ ((Fintype.card G : ℝ) / 4) :=
  forbPPDigraph_merrifieldSimmonsIndex_le_of_mem_center hgh
    (Subgroup.mem_center_iff.mpr fun _ ↦ mul_comm _ _)
    (Subgroup.mem_center_iff.mpr fun _ ↦ mul_comm _ _)

private lemma rpow_seven_quarter_le_three_quarter_mul_seven_eighth :
    (7 : ℝ) ^ ((1 : ℝ) / 4) ≤ (3 : ℝ) ^ ((1 : ℝ) / 4) * (7 : ℝ) ^ ((1 : ℝ) / 8) := by
  have h8 : ((7 : ℝ) ^ ((1 : ℝ) / 4)) ^ 8 ≤
      ((3 : ℝ) ^ ((1 : ℝ) / 4) * (7 : ℝ) ^ ((1 : ℝ) / 8)) ^ 8 := by
    rw [mul_pow, ← Real.rpow_natCast ((7 : ℝ) ^ ((1 : ℝ) / 4)) 8, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((3 : ℝ) ^ ((1 : ℝ) / 4)) 8, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((7 : ℝ) ^ ((1 : ℝ) / 8)) 8, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact le_of_pow_le_pow_left₀ (by decide) (by positivity) h8

/-- General exponential upper bound for distinct double-product forbiddance: for `g ≠ h`,
`(i(F_{PP}(g, h)) : ℝ) ≤ ((3 : ℝ) ^ ((1 : ℝ) / 4) * (7 : ℝ) ^ ((1 : ℝ) / 8)) ^ Fintype.card G`.
-/
theorem forbPPDigraph_merrifieldSimmonsIndex_le {G : Type*} [Group G] [Fintype G]
    {g h : G} (hgh : g ≠ h) :
    ((forbPPDigraph G g h).merrifieldSimmonsIndex : ℝ) ≤
      ((3 : ℝ) ^ ((1 : ℝ) / 4) * (7 : ℝ) ^ ((1 : ℝ) / 8)) ^ Fintype.card G := by
  by_cases hg : g ∈ Subgroup.center G
  · by_cases hh : h ∈ Subgroup.center G
    · have hcent := forbPPDigraph_merrifieldSimmonsIndex_le_of_mem_center hgh hg hh
      refine hcent.trans ?_
      rw [show (Fintype.card G : ℝ) / 4 = ((1 : ℝ) / 4) * (Fintype.card G : ℝ) by ring,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) rpow_seven_quarter_le_three_quarter_mul_seven_eighth _
    · have hmin : ((forbPPDigraph G g h).merrifieldSimmonsIndex : ℝ) ≤
          ((forbProdDigraph G h).merrifieldSimmonsIndex : ℝ) :=
        Nat.cast_le.mpr ((forbPPDigraph_merrifieldSimmonsIndex_le_min g h).trans (min_le_right _ _))
      exact hmin.trans (forbProdDigraph_merrifieldSimmonsIndex_le_of_notMem_center hh)
  · have hmin : ((forbPPDigraph G g h).merrifieldSimmonsIndex : ℝ) ≤
        ((forbProdDigraph G g).merrifieldSimmonsIndex : ℝ) :=
      Nat.cast_le.mpr ((forbPPDigraph_merrifieldSimmonsIndex_le_min g h).trans (min_le_left _ _))
    exact hmin.trans (forbProdDigraph_merrifieldSimmonsIndex_le_of_notMem_center hg)

/-- Strict `1.68 ^ |G|` bound for distinct double-product forbiddance (`g ≠ h`). -/
theorem forbPPDigraph_merrifieldSimmonsIndex_lt {G : Type*} [Group G] [Fintype G]
    {g h : G} (hgh : g ≠ h) :
    ((forbPPDigraph G g h).merrifieldSimmonsIndex : ℝ) < (1.68 : ℝ) ^ Fintype.card G :=
  (forbPPDigraph_merrifieldSimmonsIndex_le hgh).trans_lt
    (pow_lt_pow_left₀ rpow_three_quarter_mul_seven_eighth_lt (by positivity)
      Fintype.card_pos.ne')

end DoubleForbiddanceBounds

section Witnesses

private lemma forbPPDigraph_merrifieldSimmonsIndex_eq_filter_forall {G : Type*} [Group G]
    [Fintype G] [DecidableEq G] (g h : G) :
    (forbPPDigraph G g h).merrifieldSimmonsIndex =
      #((Finset.univ : Finset (Finset G)).filter fun A ↦
        (∀ x ∈ A, ∀ y ∈ A, x * y ≠ g) ∧ (∀ x ∈ A, ∀ y ∈ A, x * y ≠ h)) := by
  rw [forbPPDigraph_merrifieldSimmonsIndex_eq]
  congr 1
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_prodSet_iff]
  push Not
  rfl

private lemma forbQQDigraph_merrifieldSimmonsIndex_eq_filter_forall {G : Type*} [Group G]
    [Fintype G] [DecidableEq G] (g h : G) :
    (forbQQDigraph G g h).merrifieldSimmonsIndex =
      #((Finset.univ : Finset (Finset G)).filter fun A ↦
        (∀ x ∈ A, ∀ y ∈ A, x * y⁻¹ ≠ g) ∧ (∀ x ∈ A, ∀ y ∈ A, x * y⁻¹ ≠ h)) := by
  rw [forbQQDigraph_merrifieldSimmonsIndex_eq]
  congr 1
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_quotSet_iff]
  push Not
  rfl

/-- Non-abelian concrete sanity check on `DihedralGroup 3` for distinct elements `r 1 ≠ sr 0`:
explicit evaluations `i(F_{PP}(r 1, sr 0)) = 9` and `i(F_{QQ}(r 1, sr 0)) = 13` together with the
`1.68 ^ 6` and `19 ^ (6 / 6)` bounds. -/
theorem dihedral_three_double_forbiddance_witness :
    let g : DihedralGroup 3 := DihedralGroup.r 1
    let h : DihedralGroup 3 := DihedralGroup.sr 0
    g ≠ h ∧
      (forbPPDigraph (DihedralGroup 3) g h).merrifieldSimmonsIndex = 9 ∧
      (forbQQDigraph (DihedralGroup 3) g h).merrifieldSimmonsIndex = 13 ∧
      ((forbPPDigraph (DihedralGroup 3) g h).merrifieldSimmonsIndex : ℝ) <
        (1.68 : ℝ) ^ Fintype.card (DihedralGroup 3) ∧
      ((forbQQDigraph (DihedralGroup 3) g h).merrifieldSimmonsIndex : ℝ) ≤
        (19 : ℝ) ^ ((Fintype.card (DihedralGroup 3) : ℝ) / 6) := by
  intro g h
  have hgh : g ≠ h := by decide
  have hpp : (forbPPDigraph (DihedralGroup 3) g h).merrifieldSimmonsIndex = 9 := by
    rw [forbPPDigraph_merrifieldSimmonsIndex_eq_filter_forall]
    decide
  have hqq : (forbQQDigraph (DihedralGroup 3) g h).merrifieldSimmonsIndex = 13 := by
    rw [forbQQDigraph_merrifieldSimmonsIndex_eq_filter_forall]
    decide
  exact ⟨hgh, hpp, hqq, forbPPDigraph_merrifieldSimmonsIndex_lt hgh,
    forbQQDigraph_merrifieldSimmonsIndex_le hgh⟩

/-- Abelian concrete sanity check on `Multiplicative (ZMod 3)` for distinct elements
`ofAdd 1 ≠ ofAdd 2`: exact evaluations `i(F_{PP}) = 2`, `i(F_{QQ}) = 4`, `M_2 = 0`, and
verification of the central `7 ^ (3 / 4)` and `19 ^ (3 / 6)` upper bounds. -/
theorem multiplicative_zmod_three_double_forbiddance_witness :
    let g : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
    let h : Multiplicative (ZMod 3) := Multiplicative.ofAdd 2
    g ≠ h ∧
      (forbPPDigraph (Multiplicative (ZMod 3)) g h).merrifieldSimmonsIndex = 2 ∧
      (forbQQDigraph (Multiplicative (ZMod 3)) g h).merrifieldSimmonsIndex = 4 ∧
      momentSum (Multiplicative (ZMod 3)) 2 = 0 ∧
      ((forbPPDigraph (Multiplicative (ZMod 3)) g h).merrifieldSimmonsIndex : ℝ) ≤
        (7 : ℝ) ^ ((Fintype.card (Multiplicative (ZMod 3)) : ℝ) / 4) ∧
      ((forbQQDigraph (Multiplicative (ZMod 3)) g h).merrifieldSimmonsIndex : ℝ) ≤
        (19 : ℝ) ^ ((Fintype.card (Multiplicative (ZMod 3)) : ℝ) / 6) := by
  intro g h
  have hgh : g ≠ h := by decide
  have hpp : (forbPPDigraph (Multiplicative (ZMod 3)) g h).merrifieldSimmonsIndex = 2 := by
    rw [forbPPDigraph_merrifieldSimmonsIndex_eq_filter_forall]
    decide
  have hqq : (forbQQDigraph (Multiplicative (ZMod 3)) g h).merrifieldSimmonsIndex = 4 := by
    rw [forbQQDigraph_merrifieldSimmonsIndex_eq_filter_forall]
    decide
  have hm2 : momentSum (Multiplicative (ZMod 3)) 2 = 0 := by
    rw [momentSum_def]
    refine Finset.sum_eq_zero fun A _ ↦ ?_
    have hbal : IsBalancedProdQuot A := by
      rcases le_or_gt A.card 1 with hle | hgt
      · exact isBalancedProdQuot_of_card_le_one hle
      · refine isBalancedProdQuot_of_two_mul_card_gt ?_
        rw [Fintype.card_multiplicative, ZMod.card]
        omega
    rw [(prodQuotDiff_eq_zero_iff A).mpr hbal]
    norm_num
  exact ⟨hgh, hpp, hqq, hm2, forbPPDigraph_merrifieldSimmonsIndex_le_of_commGroup hgh,
    forbQQDigraph_merrifieldSimmonsIndex_le hgh⟩

end Witnesses

end Papers.arxiv_2610_12912
