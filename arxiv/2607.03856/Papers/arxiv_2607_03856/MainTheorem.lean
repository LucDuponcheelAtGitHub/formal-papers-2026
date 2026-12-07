module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zian Chen, Jinghua Deng, "The exact
   generalized Turán number for \(C_6\) in \(C_8\)-free graphs", arXiv:2607.03856,
   https://arxiv.org/abs/2607.03856. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03856.ExtremalGraph
public import Papers.arxiv_2607_03856.GlobalAndStability
public import Papers.arxiv_2607_03856.DefectAbsorption

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorem: Exact Generalized Turán Number and Extremal Uniqueness for `C_6`

This module formalizes Theorem 1.1 of Zian Chen and Jinghua Deng, "The exact
generalized Turán number for $C_6$ in $C_8$-free graphs" (`arXiv:2607.03856`), proving that for
all sufficiently large $n$,
$$\mathrm{ex}(n, C_6, C_8) = R(n) := 6\binom{n - 3}{3} + 12(n - 5),$$
and that up to graph isomorphism the unique extremal $n$-vertex $C_8$-free graph is
$H_n = K_3 \vee (K_2 \cup I_{n-5})$.

## Main declarations

* `Papers.arxiv_2607_03856.benchmarkC6Count_le_generalizedExtremalNumber_cycleGraph_six_eight`:
  the lower bound $\mathrm{ex}(n, C_6, C_8) \ge R(n)$ for all $n \ge 5$, witnessed by $H_n$.
* `Papers.arxiv_2607_03856.copyCount_cycleGraph_six_le_benchmarkC6Count_of_eventually`:
  the sharp upper bound $\mathrm{N}(C_6, G) \le R(|V|)$ and structural rigidity
  $G \cong H_{|V|}$ at equality for all sufficiently large finite $C_8$-free graphs $G$.
* `Papers.arxiv_2607_03856.exists_threshold_generalizedExtremalNumber_cycleGraph_six_eight`,
  `Papers.arxiv_2607_03856.eventually_generalizedExtremalNumber_cycleGraph_six_eight`:
  Theorem 1.1, Part 1, establishing $\mathrm{ex}(n, C_6, C_8) = R(n)$ for all
  sufficiently large $n$.
* `Papers.arxiv_2607_03856.exists_threshold_unique_extremal_cycleGraph_six_eight`,
  `Papers.arxiv_2607_03856.eventually_unique_extremal_cycleGraph_six_eight`:
  Theorem 1.1, Part 2, establishing that every sufficiently large $n$-vertex
  $C_8$-free graph $G$ attaining $\mathrm{N}(C_6, G) = \mathrm{ex}(n, C_6, C_8)$ is isomorphic to
  $H_n = K_3 \vee (K_2 \cup I_{n-5})$.

## Source correspondence

Corresponds to Theorem 1.1 (`thm:main`, lines 98–104) and its proof (lines 921–964) in
`Count_C6_full_rewrite_v8.tex` (`arXiv:2607.03856`). Verified under
the standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_03856

open SimpleGraph Finset Filter

/-! ### 1. Extremal Construction Lower Bound $\mathrm{ex}(n, C_6, C_8) \ge R(n)$ -/

section LowerBound

/-- Lower bound $\mathrm{ex}(n, C_6, C_8) \ge R(n)$ for all $n \ge 5$, witnessed by the
$C_8$-free graph $H_n = K_3 \vee (K_2 \cup I_{n-5})$ on `Fin n`. -/
theorem benchmarkC6Count_le_generalizedExtremalNumber_cycleGraph_six_eight
    {n : ℕ} (hn : 5 ≤ n) :
    benchmarkC6Count n ≤
      SimpleGraph.generalizedExtremalNumber n (cycleGraph 6) (cycleGraph 8) := by
  rw [← copyCount_cycleGraph_six_extremalC6FinGraph hn]
  exact SimpleGraph.copyCount_le_generalizedExtremalNumber (Fintype.card_fin n)
    (free_cycleGraph_eight_extremalC6FinGraph hn)

/-- Eventual lower bound $\mathrm{ex}(n, C_6, C_8) \ge R(n)$ as $n \to \infty$. -/
theorem eventually_benchmarkC6Count_le_generalizedExtremalNumber_cycleGraph_six_eight :
    ∀ᶠ n : ℕ in Filter.atTop,
      benchmarkC6Count n ≤
        SimpleGraph.generalizedExtremalNumber n (cycleGraph 6) (cycleGraph 8) := by
  filter_upwards [eventually_ge_atTop 5] with n hn
  exact benchmarkC6Count_le_generalizedExtremalNumber_cycleGraph_six_eight hn

end LowerBound

/-! ### 2. Terminal Structure and Isomorphism $G \cong K_3 \vee (K_2 \cup I_{n-5})$ -/

section TerminalIsomorphism

private def isoInduceUniv {V : Type*} [Fintype V] (G : SimpleGraph V) {S : Finset V}
    (hS : S = Finset.univ) : G.induce (S : Set V) ≃g G where
  toFun x := x.1
  invFun x := ⟨x, by rw [hS]; exact Finset.mem_coe.mpr (Finset.mem_univ x)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma adj_of_card_induce_three_edgeFinset_eq_three {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} (hA : #A = 3)
    (hr : #(G.induce (A : Set V)).edgeFinset = 3)
    {u v : V} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) :
    G.Adj u v := by
  classical
  have hcardA : Fintype.card (A : Set V) = #A := Fintype.card_coe A
  have hcard_top : #((⊤ : SimpleGraph (A : Set V)).edgeFinset) = 3 := by
    rw [card_edgeFinset_top_eq_card_choose_two, hcardA, hA]
    decide
  have heq : (G.induce (A : Set V)).edgeFinset = (⊤ : SimpleGraph (A : Set V)).edgeFinset :=
    Finset.eq_of_subset_of_card_le
      (fun e he ↦ mem_edgeFinset.mpr (by
        induction e using Sym2.ind with
        | _ x y =>
          intro hxy
          exact ((G.induce (A : Set V)).ne_of_adj (mem_edgeFinset.mp he)) hxy))
      (by omega)
  have hmem_top : s((⟨u, hu⟩ : (A : Set V)), ⟨v, hv⟩) ∈
      (⊤ : SimpleGraph (A : Set V)).edgeFinset :=
    mem_edgeFinset.mpr (Subtype.coe_ne_coe.mp huv)
  rw [← heq, mem_edgeFinset] at hmem_top
  exact hmem_top

private lemma exists_unique_edge_of_card_induce_edgeFinset_eq_one {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset V}
    (hs : #(G.induce (M : Set V)).edgeFinset = 1) :
    ∃ x₀ x₁ : V, x₀ ∈ M ∧ x₁ ∈ M ∧ x₀ ≠ x₁ ∧ G.Adj x₀ x₁ ∧
      ∀ u ∈ M, ∀ v ∈ M, G.Adj u v ↔ (u = x₀ ∧ v = x₁) ∨ (u = x₁ ∧ v = x₀) := by
  classical
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hs
  induction e using Sym2.ind with
  | _ y₀ y₁ =>
    have he_mem : s(y₀, y₁) ∈ (G.induce (M : Set V)).edgeFinset := by
      rw [he]
      exact Finset.mem_singleton_self _
    have hadj_y : G.Adj y₀.1 y₁.1 := mem_edgeFinset.mp he_mem
    refine ⟨y₀.1, y₁.1, y₀.2, y₁.2, G.ne_of_adj hadj_y, hadj_y, fun u hu v hv ↦ ?_⟩
    constructor
    · intro huv
      have hmem : s((⟨u, hu⟩ : (M : Set V)), ⟨v, hv⟩) ∈
          (G.induce (M : Set V)).edgeFinset :=
        mem_edgeFinset.mpr (show (G.induce (M : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
      rw [he, Finset.mem_singleton, Sym2.eq_iff] at hmem
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
      · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hadj_y
      · exact hadj_y.symm

private lemma exists_extremalC6Graph_iso_of_terminal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn : 6 ≤ n)
    {A M : Finset V} (hdisj : Disjoint A M) (hAM_univ : A ∪ M = Finset.univ)
    (hA : #A = 3) (hM : #M = n - 3)
    (hAM_adj : ∀ a ∈ A, ∀ m ∈ M, G.Adj a m)
    (hr : #(G.induce (A : Set V)).edgeFinset = 3)
    (hs : #(G.induce (M : Set V)).edgeFinset = 1) :
    Nonempty (extremalC6Graph n ≃g G) := by
  classical
  obtain ⟨a₀, a₁, a₂, ha01, ha02, ha12, hA_eq⟩ := Finset.card_eq_three.mp hA
  obtain ⟨x₀, x₁, hx₀M, hx₁M, hx01, hadj_x, hM_adj_iff⟩ :=
    exists_unique_edge_of_card_induce_edgeFinset_eq_one hs
  let fA : Fin 3 → V := ![a₀, a₁, a₂]
  have hfA_mem : ∀ i : Fin 3, fA i ∈ A := fun i ↦ by
    fin_cases i <;> simp [fA, hA_eq]
  have hfA_inj : Function.Injective fA := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [fA]
  let fK : Fin 2 → V := ![x₀, x₁]
  have hfK_mem : ∀ j : Fin 2, fK j ∈ M := fun j ↦ by
    fin_cases j <;> simp [fK, hx₀M, hx₁M]
  let I : Finset V := M \ {x₀, x₁}
  have hpair_sub : ({x₀, x₁} : Finset V) ⊆ M :=
    Finset.insert_subset_iff.mpr ⟨hx₀M, Finset.singleton_subset_iff.mpr hx₁M⟩
  have hI_card : #I = n - 5 := by
    rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_pair hx01, hM]
    omega
  let eI : (I : Set V) ≃ Fin (n - 5) :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe I).trans hI_card)
  have h_not_A_of_M : ∀ m ∈ M, m ∉ A := fun m hm ↦
    Finset.disjoint_right.mp hdisj hm
  have h_mem_M_of_not_A : ∀ v : V, v ∉ A → v ∈ M := fun v hvA ↦ by
    have hvU : v ∈ A ∪ M := by rw [hAM_univ]; exact Finset.mem_univ v
    exact Or.resolve_left (Finset.mem_union.mp hvU) hvA
  have h_mem_I : ∀ {v : V}, v ∉ A → v ∉ ({x₀, x₁} : Finset V) → v ∈ I := fun hvA hvK ↦
    Finset.mem_sdiff.mpr ⟨h_mem_M_of_not_A _ hvA, hvK⟩
  let toFun : Fin 3 ⊕ (Fin 2 ⊕ Fin (n - 5)) → V
    | .inl i => fA i
    | .inr (.inl j) => fK j
    | .inr (.inr k) => (eI.symm k).1
  let invFun : V → Fin 3 ⊕ (Fin 2 ⊕ Fin (n - 5)) := fun v ↦
    if hvA : v ∈ A then
      .inl (if v = a₀ then 0 else if v = a₁ then 1 else 2)
    else if hvK : v ∈ ({x₀, x₁} : Finset V) then
      .inr (.inl (if v = x₀ then 0 else 1))
    else
      .inr (.inr (eI ⟨v, h_mem_I hvA hvK⟩))
  have h_left : Function.LeftInverse invFun toFun := by
    intro p
    rcases p with i | j | k
    · fin_cases i <;> simp [toFun, invFun, fA, hA_eq, ha01.symm, ha02.symm, ha12.symm]
    · fin_cases j <;>
        simp [toFun, invFun, fK, hx₀M, hx₁M, h_not_A_of_M, hx01.symm]
    · have hkI : (eI.symm k).1 ∈ I := (eI.symm k).2
      have hkM : (eI.symm k).1 ∈ M := (Finset.mem_sdiff.mp hkI).1
      have hkK : (eI.symm k).1 ∉ ({x₀, x₁} : Finset V) := (Finset.mem_sdiff.mp hkI).2
      simp only [toFun, invFun, dite_eq_right (h_not_A_of_M _ hkM), dite_eq_right hkK,
        Subtype.coe_eta, Equiv.apply_symm_apply]
  have h_right : Function.RightInverse invFun toFun := by
    intro v
    by_cases hvA : v ∈ A
    · have hv_cases : v = a₀ ∨ v = a₁ ∨ v = a₂ := by
        simpa [hA_eq] using hvA
      rcases hv_cases with rfl | rfl | rfl <;>
        simp [toFun, invFun, fA, hvA, ha01.symm, ha02.symm, ha12.symm]
    · by_cases hvK : v ∈ ({x₀, x₁} : Finset V)
      · have hv_cases : v = x₀ ∨ v = x₁ := by
          simpa using hvK
        rcases hv_cases with rfl | rfl <;>
          simp [toFun, invFun, fK, hvA, hx01.symm]
      · simp only [toFun, invFun, dite_eq_right hvA, dite_eq_right hvK, Equiv.symm_apply_apply]
  refine ⟨
    { toEquiv := ⟨toFun, invFun, h_left, h_right⟩
      map_rel_iff' := ?_ }⟩
  intro p q
  rcases p with i | j | k <;> rcases q with i' | j' | k'
  · simp only [Equiv.coe_fn_mk, toFun, extremalC6Graph_adj_inl]
    refine ⟨fun hadj hii' ↦ G.loopless.irrefl _ (hii' ▸ hadj),
      fun hii' ↦ adj_of_card_induce_three_edgeFinset_eq_three hA hr
        (hfA_mem i) (hfA_mem i') (hfA_inj.ne hii')⟩
  · simp only [Equiv.coe_fn_mk, toFun, extremalC6Graph_adj_inl_inr, iff_true]
    exact hAM_adj (fA i) (hfA_mem i) (fK j') (hfK_mem j')
  · simp only [Equiv.coe_fn_mk, toFun, extremalC6Graph_adj_inl_inr, iff_true]
    exact hAM_adj (fA i) (hfA_mem i) (eI.symm k').1 (Finset.mem_sdiff.mp (eI.symm k').2).1
  · simp only [Equiv.coe_fn_mk, toFun, extremalC6Graph_adj_inr_inl, iff_true]
    exact (hAM_adj (fA i') (hfA_mem i') (fK j) (hfK_mem j)).symm
  · simp only [Equiv.coe_fn_mk, toFun, extremalC6Graph_adj_inr_inl_inr_inl]
    fin_cases j <;> fin_cases j' <;> simp [fK, hadj_x, hadj_x.symm]
  · simp only [Equiv.coe_fn_mk, toFun, not_extremalC6Graph_adj_inr_inl_inr_inr, iff_false]
    intro hadj
    have hk'I := (eI.symm k').2
    have hcases := (hM_adj_iff (fK j) (hfK_mem j) (eI.symm k').1
      (Finset.mem_sdiff.mp hk'I).1).mp hadj
    have hk'K := (Finset.mem_sdiff.mp hk'I).2
    rcases hcases with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h] at hk'K
  · simp only [Equiv.coe_fn_mk, toFun, extremalC6Graph_adj_inr_inl, iff_true]
    exact (hAM_adj (fA i') (hfA_mem i') (eI.symm k).1 (Finset.mem_sdiff.mp (eI.symm k).2).1).symm
  · simp only [Equiv.coe_fn_mk, toFun, not_extremalC6Graph_adj_inr_inr_inr_inl, iff_false]
    intro hadj
    have hkI := (eI.symm k).2
    have hcases := (hM_adj_iff (eI.symm k).1 (Finset.mem_sdiff.mp hkI).1
      (fK j') (hfK_mem j')).mp hadj
    have hkK := (Finset.mem_sdiff.mp hkI).2
    rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h] at hkK
  · simp only [Equiv.coe_fn_mk, toFun, not_extremalC6Graph_adj_inr_inr, iff_false]
    intro hadj
    have hkI := (eI.symm k).2
    have hk'I := (eI.symm k').2
    have hcases := (hM_adj_iff (eI.symm k).1 (Finset.mem_sdiff.mp hkI).1
      (eI.symm k').1 (Finset.mem_sdiff.mp hk'I).1).mp hadj
    have hkK := (Finset.mem_sdiff.mp hkI).2
    rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h] at hkK

private lemma terminal_copyCount_le_and_iso_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 8 ≤ Fintype.card V)
    (hfree : (cycleGraph 8).Free G) {A : Finset V} (hA : #A = 3)
    (hQ_empty : defectVertices G A = ∅) :
    G.copyCount (cycleGraph 6) ≤ benchmarkC6Count (Fintype.card V) ∧
      (G.copyCount (cycleGraph 6) = benchmarkC6Count (Fintype.card V) →
        Nonempty (G ≃g extremalC6Graph (Fintype.card V)) ∧
          Nonempty (G ≃g extremalC6FinGraph (Fintype.card V))) := by
  let M : Finset V := tripleCommonNeighbors G A
  have hQ_card : #(defectVertices G A) = 0 := by rw [hQ_empty, Finset.card_empty]
  have hcardV := card_eq_three_add_card_tripleCommonNeighbors_add_card_defectVertices G hA
  have hM_card : #M = Fintype.card V - 3 := by
    have hM_eq : M = tripleCommonNeighbors G A := rfl
    rw [hM_eq, hcardV, hQ_card]
    omega
  have hM5 : 5 ≤ #M := by
    rw [hM_card]
    omega
  have hAM_univ : A ∪ M = Finset.univ := by
    have hsub : Finset.univ ⊆ A ∪ M := Finset.sdiff_eq_empty_iff_subset.mp hQ_empty
    exact Finset.Subset.antisymm (Finset.subset_univ _) hsub
  have hs_le : #(G.induce (M : Set V)).edgeFinset ≤ 1 :=
    card_edgeFinset_induce_tripleCommonNeighbors_le_one hfree hA hM5
  have hr_le : #(G.induce (A : Set V)).edgeFinset ≤ 3 := by
    have hcardA : Fintype.card (A : Set V) = #A := Fintype.card_coe A
    have hsub : #(G.induce (A : Set V)).edgeFinset ≤ (Fintype.card (A : Set V)).choose 2 :=
      SimpleGraph.card_edgeFinset_le_card_choose_two
    rw [hcardA, hA] at hsub
    exact hsub.trans (by decide)
  have hcopy_eq : G.copyCount (cycleGraph 6) =
      6 * (Fintype.card V - 3).choose 3 +
        4 * #(G.induce (A : Set V)).edgeFinset *
          #(G.induce (M : Set V)).edgeFinset * (Fintype.card V - 5) := by
    rw [← copyCount_iso_congr (isoInduceUniv G hAM_univ) (RelIso.refl (cycleGraph 6).Adj),
      copyCount_cycleGraph_six_induce_union_tripleCommonNeighbors G hA hs_le]
    change 6 * (#M).choose 3 +
        4 * #(G.induce (A : Set V)).edgeFinset *
          #(G.induce (M : Set V)).edgeFinset * (#M - 2) = _
    rw [hM_card]
    have hsub5 : Fintype.card V - 3 - 2 = Fintype.card V - 5 := by omega
    rw [hsub5]
  refine ⟨?_, ?_⟩
  · rw [hcopy_eq, benchmarkC6Count_def]
    have hprod : 4 * #(G.induce (A : Set V)).edgeFinset *
        #(G.induce (M : Set V)).edgeFinset * (Fintype.card V - 5) ≤
        12 * (Fintype.card V - 5) := by
      have hrs : #(G.induce (A : Set V)).edgeFinset *
          #(G.induce (M : Set V)).edgeFinset ≤ 3 := by nlinarith
      nlinarith
    omega
  · intro heq
    rw [hcopy_eq, benchmarkC6Count_def] at heq
    have hterm : 4 * #(G.induce (A : Set V)).edgeFinset *
        #(G.induce (M : Set V)).edgeFinset * (Fintype.card V - 5) =
        12 * (Fintype.card V - 5) := by omega
    have hpos5 : 0 < Fintype.card V - 5 := by omega
    have hrs3 : #(G.induce (A : Set V)).edgeFinset *
        #(G.induce (M : Set V)).edgeFinset = 3 := by nlinarith
    have hr3 : #(G.induce (A : Set V)).edgeFinset = 3 := by nlinarith
    have hs1 : #(G.induce (M : Set V)).edgeFinset = 1 := by nlinarith
    have hAM_adj : ∀ a ∈ A, ∀ m ∈ M, G.Adj a m := fun a ha m hm ↦
      mem_tripleCommonNeighbors.mp hm a ha
    obtain ⟨iso⟩ := exists_extremalC6Graph_iso_of_terminal G (by omega)
      (disjoint_tripleCommonNeighbors G A) hAM_univ hA hM_card hAM_adj hr3 hs1
    exact ⟨⟨iso.symm⟩, ⟨iso.symm.trans (extremalC6GraphIsoFin (Fintype.card V) (by omega))⟩⟩

end TerminalIsomorphism

/-! ### 3. Proof of Theorem 1.1 (`thm:main`) -/

section MainTheorem

private lemma defect_ratio_le_of_stability {δ₀ δ n m q : ℝ}
    (hδ₀_pos : 0 < δ₀) (hδ₀_le1 : δ₀ ≤ 1) (hδ_eq : δ = δ₀ / 10)
    (hq_nonneg : 0 ≤ q) (hm_ge : (1 - δ) * n ≤ m) (hmq_le : m + q ≤ n) :
    q ≤ δ₀ * m := by
  have hq_le_δn : q ≤ δ * n := by linarith
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have hδ_pos : 0 < δ := by linarith
  have hstep1 : (1 - δ) * q ≤ (1 - δ) * (δ * n) :=
    mul_le_mul_of_nonneg_left hq_le_δn h1mδ_pos.le
  have hstep2 : δ * ((1 - δ) * n) ≤ δ * m :=
    mul_le_mul_of_nonneg_left hm_ge hδ_pos.le
  have hstep3 : (1 / 10) * q ≤ (1 - δ) * q :=
    mul_le_mul_of_nonneg_right (by linarith) hq_nonneg
  have hlin : (1 / 10) * q ≤ δ * m := by
    linarith [show (1 - δ) * (δ * n) = δ * ((1 - δ) * n) by ring]
  rw [hδ_eq] at hlin
  linarith [show (δ₀ / 10) * m = (1 / 10) * (δ₀ * m) by ring]

/-- Combined upper bound and structural uniqueness for sufficiently large $C_8$-free graphs:
there exists $N_0 \ge 6$ such that every finite $C_8$-free graph $G$ on $n \ge N_0$ vertices
satisfies $\mathrm{N}(C_6, G) \le R(n)$, and equality $\mathrm{N}(C_6, G) = R(n)$ holds only if
$G \cong H_n = K_3 \vee (K_2 \cup I_{n-5})$. -/
theorem copyCount_cycleGraph_six_le_benchmarkC6Count_of_eventually.{u} :
    ∃ N₀ : ℕ, 6 ≤ N₀ ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        N₀ ≤ Fintype.card V →
        (cycleGraph 8).Free G →
        G.copyCount (cycleGraph 6) ≤ benchmarkC6Count (Fintype.card V) ∧
          (G.copyCount (cycleGraph 6) = benchmarkC6Count (Fintype.card V) →
            Nonempty (G ≃g extremalC6Graph (Fintype.card V)) ∧
              Nonempty (G ≃g extremalC6FinGraph (Fintype.card V))) := by
  obtain ⟨δ₀, ⟨hδ₀_pos, hδ₀_le1⟩, m₀, hm₀5, habsorp⟩ :=
    exists_defect_absorption_lt_benchmarkC6Count
  let δ : ℝ := δ₀ / 10
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨ρ, _, N_stab, hstab⟩ := exists_rho_triple_finset_card_inf_neighborFinset_ge.{u} hδ_pos
  have h1mδ_pos : 0 < 1 - δ := by dsimp [δ]; linarith
  let N_m : ℕ := Nat.ceil ((m₀ : ℝ) / (1 - δ)) + 1
  let N₀ : ℕ := max (max N_stab 8) N_m
  have hN₀6 : 6 ≤ N₀ := by
    have h8 : 8 ≤ N₀ := (le_max_right N_stab 8).trans (le_max_left _ N_m)
    omega
  refine ⟨N₀, hN₀6, fun {V} _ G hN hfree ↦ ?_⟩
  by_cases hR : benchmarkC6Count (Fintype.card V) ≤ G.copyCount (cycleGraph 6)
  · classical
    have hN_stab : N_stab ≤ Fintype.card V :=
      (le_max_left N_stab 8).trans ((le_max_left _ N_m).trans hN)
    have hN8 : 8 ≤ Fintype.card V :=
      (le_max_right N_stab 8).trans ((le_max_left _ N_m).trans hN)
    have hNm : N_m ≤ Fintype.card V := (le_max_right _ N_m).trans hN
    obtain ⟨A, hA_mem, hA_inf⟩ := hstab G hN_stab hfree hR
    have hA : #A = 3 := (Finset.mem_powersetCard.mp hA_mem).2
    have hm_ge_real : (1 - δ) * (Fintype.card V : ℝ) ≤
        (#(tripleCommonNeighbors G A) : ℝ) := by
      rw [tripleCommonNeighbors_def]
      exact hA_inf
    have hm_ge_m₀ : m₀ ≤ #(tripleCommonNeighbors G A) := by
      have hceil : (m₀ : ℝ) / (1 - δ) ≤ (Fintype.card V : ℝ) :=
        (Nat.le_ceil _).trans
          (by exact_mod_cast (by omega : Nat.ceil ((m₀ : ℝ) / (1 - δ)) ≤ Fintype.card V))
      have hm₀_le : (m₀ : ℝ) ≤ (1 - δ) * (Fintype.card V : ℝ) :=
        ((div_le_iff₀ h1mδ_pos).mp hceil).trans_eq (mul_comm _ _)
      exact Nat.cast_le.mp (hm₀_le.trans hm_ge_real)
    have hcardV := card_eq_three_add_card_tripleCommonNeighbors_add_card_defectVertices G hA
    have hmq_le_real : (#(tripleCommonNeighbors G A) : ℝ) + (#(defectVertices G A) : ℝ) ≤
        (Fintype.card V : ℝ) := by
      exact_mod_cast
        (by omega : #(tripleCommonNeighbors G A) + #(defectVertices G A) ≤ Fintype.card V)
    have hQ_le : (#(defectVertices G A) : ℝ) ≤ δ₀ * (#(tripleCommonNeighbors G A) : ℝ) :=
      defect_ratio_le_of_stability hδ₀_pos hδ₀_le1 rfl (Nat.cast_nonneg _) hm_ge_real hmq_le_real
    have hQ_zero : #(defectVertices G A) = 0 := by
      by_contra hQ_ne
      have hlt := habsorp G hfree hA hm_ge_m₀ (by omega) hQ_le
      omega
    exact terminal_copyCount_le_and_iso_of_eq G hN8 hfree hA (Finset.card_eq_zero.mp hQ_zero)
  · exact ⟨by omega, fun heq ↦ False.elim (hR (by omega))⟩

/-- **Theorem 1.1, Part 1 (`thm:main` — threshold form)**: there exists
$N_0 \in \mathbb{N}$ such that for every $n \ge N_0$,
$$\mathrm{ex}(n, C_6, C_8) = 6\binom{n - 3}{3} + 12(n - 5).$$ -/
theorem exists_threshold_generalizedExtremalNumber_cycleGraph_six_eight :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      SimpleGraph.generalizedExtremalNumber n (cycleGraph 6) (cycleGraph 8) =
        benchmarkC6Count n := by
  obtain ⟨N₀, hN₀6, hmain⟩ := copyCount_cycleGraph_six_le_benchmarkC6Count_of_eventually.{0}
  refine ⟨N₀, fun n hn ↦ le_antisymm ?_ ?_⟩
  · rw [SimpleGraph.generalizedExtremalNumber_le_iff]
    intro G hfree
    simpa only [Fintype.card_fin] using (hmain G (by simpa using hn) hfree).1
  · exact benchmarkC6Count_le_generalizedExtremalNumber_cycleGraph_six_eight (by omega)

/-- **Theorem 1.1, Part 1 (`thm:main` — asymptotic filter form)**: for all sufficiently
large $n$, $\mathrm{ex}(n, C_6, C_8) = 6\binom{n - 3}{3} + 12(n - 5)$. -/
theorem eventually_generalizedExtremalNumber_cycleGraph_six_eight :
    ∀ᶠ n : ℕ in Filter.atTop,
      SimpleGraph.generalizedExtremalNumber n (cycleGraph 6) (cycleGraph 8) =
        benchmarkC6Count n := by
  obtain ⟨N₀, hN₀⟩ := exists_threshold_generalizedExtremalNumber_cycleGraph_six_eight
  filter_upwards [eventually_ge_atTop N₀] with n hn
  exact hN₀ n hn

/-- **Theorem 1.1, Part 2 (`thm:main` — threshold uniqueness form)**: there exists
$N_0 \in \mathbb{N}$ such that every finite $C_8$-free graph $G$ on $n \ge N_0$ vertices attaining
$\mathrm{N}(C_6, G) = \mathrm{ex}(n, C_6, C_8)$ is isomorphic to
$H_n = K_3 \vee (K_2 \cup I_{n-5})$. -/
theorem exists_threshold_unique_extremal_cycleGraph_six_eight.{u} :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      N₀ ≤ Fintype.card V →
      (cycleGraph 8).Free G →
      G.copyCount (cycleGraph 6) =
        SimpleGraph.generalizedExtremalNumber (Fintype.card V) (cycleGraph 6) (cycleGraph 8) →
      Nonempty (G ≃g extremalC6Graph (Fintype.card V)) ∧
        Nonempty (G ≃g extremalC6FinGraph (Fintype.card V)) := by
  obtain ⟨N₁, _, hmain⟩ := copyCount_cycleGraph_six_le_benchmarkC6Count_of_eventually.{u}
  obtain ⟨N₂, hex⟩ := exists_threshold_generalizedExtremalNumber_cycleGraph_six_eight
  refine ⟨max N₁ N₂, fun {V} _ G hN hfree heq ↦ ?_⟩
  have hN₁ : N₁ ≤ Fintype.card V := (le_max_left N₁ N₂).trans hN
  have hN₂ : N₂ ≤ Fintype.card V := (le_max_right N₁ N₂).trans hN
  rw [hex (Fintype.card V) hN₂] at heq
  exact (hmain G hN₁ hfree).2 heq

/-- **Theorem 1.1, Part 2 (`thm:main` — `Filter.atTop` / `SimpleGraph (Fin n)` form)**:
for all sufficiently large $n$, every $C_8$-free graph $G$ on `Fin n` attaining
$\mathrm{N}(C_6, G) = \mathrm{ex}(n, C_6, C_8)$ is isomorphic to
$H_n = K_3 \vee (K_2 \cup I_{n-5})$. -/
theorem eventually_unique_extremal_cycleGraph_six_eight :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ G : SimpleGraph (Fin n),
        (cycleGraph 8).Free G →
        G.copyCount (cycleGraph 6) =
          SimpleGraph.generalizedExtremalNumber n (cycleGraph 6) (cycleGraph 8) →
        Nonempty (G ≃g extremalC6Graph n) ∧
          Nonempty (G ≃g extremalC6FinGraph n) := by
  obtain ⟨N₀, huniq⟩ := exists_threshold_unique_extremal_cycleGraph_six_eight.{0}
  filter_upwards [eventually_ge_atTop N₀] with n hn G hfree heq
  have hres := huniq G (by simpa only [Fintype.card_fin] using hn) hfree
    (by simpa only [Fintype.card_fin] using heq)
  rw [Fintype.card_fin] at hres
  exact hres

end MainTheorem

end Papers.arxiv_2607_03856
