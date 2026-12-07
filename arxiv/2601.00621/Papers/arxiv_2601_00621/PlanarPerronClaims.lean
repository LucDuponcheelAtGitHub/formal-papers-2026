module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenqian Zhang, "Some lemmas on spectral
   radius of graphs: including an application", arXiv:2601.00621 (v3),
   https://arxiv.org/abs/2601.00621. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00621.Defs

import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
import Papers.arxiv_2601_00621.MultipartiteWalkSeries
import Papers.arxiv_2601_00621.PlanarBridgeSurgery
import Papers.arxiv_2601_00621.PlanarExtremalCandidates

/-!
# Perron Eigenvector Estimates and Claims 1–4 for Extremal $C_\ell$-Free Planar Graphs

This module establishes connectedness, the $\sqrt{2n-4}$ spectral-radius lower bound, Euler
bipartite cut bounds, the normalized Perron eigenvector with maximum entry `1`, and Claims 1–4
from the proof of Lemma 4.1 (`\label{spanning}`) of Wenqian Zhang's *Some lemmas on spectral
radius of graphs: including an application* (`arXiv:2601.00621v3`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2601.00621».two_mul_edgeFinset_card_le_six_mul_sub_twelve`: Euler planar bound
  $2 |E(G)| \le 6n - 12$.
- `Papers.«arxiv-2601.00621».sum_sdiff_card_le_two_mul_card_sub_four`: bipartite planar cut
  bound $\sum_{u \in A} |N(u) \setminus A| + 4 \le 2n$.
- `Papers.«arxiv-2601.00621».connected_of_mem_spex_cycleFreePlanar`: every graph in
  `spex (cycleFreePlanarFamily V ℓ)` for `ℓ ≥ 5` is connected.
- `Papers.«arxiv-2601.00621».sqrt_two_mul_sub_two_le_graphSpectralRadius_of_mem_spex`:
  $\rho(G) \ge \sqrt{2n - 4}$ by comparing with $K_{2,n-2}$.
- `Papers.«arxiv-2601.00621».exists_max_one_pos_eigenvector`: positive Perron eigenvector `x`
  with $\max_v x_v = x_{u'} = 1$.
- `Papers.«arxiv-2601.00621».claim1_bounds`: Claim 1 bound on `M = {u | x u ≥ 10⁻⁴}` and
  degrees on `M`.
- `Papers.«arxiv-2601.00621».claim2_second_max_ge`: Claim 2 second largest entry
  $x_{u''} \ge 997/1000$.
- `Papers.«arxiv-2601.00621».claim3_off_pair_le`: Claim 3 bound $x_u \le 3/100$ off `{u', u''}`.
- `Papers.«arxiv-2601.00621».claim4_off_pair_ge_inv_rho`: Claim 4 bound $x_u \ge 1/\rho$ off
  `{u', u''}` via leaf re-attachment `reattachLeafGraph`.

## Source correspondence

Corresponds to Section 4 (lines 470–526) of
`Lemmas_on_spectral_radius.tex` (`arXiv:2601.00621v3`):
- Lines 470–477 (`\label{spanning}`): connectivity of $G$ and $\rho(G) \ge \sqrt{2n-4}$.
- Lines 479–509 (Claims 1–3): large-entry set $M$, degree lower bound on $M$,
  $x_{u''} \ge 997/1000$, and $x_u \le 3/100$ off $\{u', u''\}$.
- Lines 516–526 (Claim 4): $x_u \ge 1/\rho$ off $\{u', u''\}$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_00621

open SimpleGraph Finset
open scoped Matrix

/-! ### 1. Connectedness, Spectral Lower Bound, and Euler Cut Bounds -/

section PlanarEulerHelpers

private lemma rayleigh_eq_iff_adj_diff_pos {V : Type*} [Fintype V] [Nonempty V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] (hGG' : G ≤ G')
    (x : V → ℝ) (hx_nn : ∀ v, 0 ≤ x v) (hx_unit : x ⬝ᵥ x = 1)
    (hGeig : G.adjMatrix ℝ *ᵥ x = graphSpectralRadius G • x)
    (hρ : graphSpectralRadius G' ≤ graphSpectralRadius G) :
    G'.adjMatrix ℝ *ᵥ x = graphSpectralRadius G • x := by
  have hle_mat : ∀ i j, G.adjMatrix ℝ i j ≤ G'.adjMatrix ℝ i j := fun i j ↦ by
    simp only [adjMatrix_apply]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (hGG' h1) h2
    · exact zero_le_one
    · exact le_rfl
  have hdot_le : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ x ⬝ᵥ (G'.adjMatrix ℝ *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hle_mat i j) (hx_nn j)) (hx_nn i)
  have hG_dot : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = graphSpectralRadius G := by
    rw [hGeig, dotProduct_smul, smul_eq_mul, hx_unit, mul_one]
  have hG'_dot : x ⬝ᵥ (G'.adjMatrix ℝ *ᵥ x) ≤ graphSpectralRadius G' := by
    have hray := G'.adjSpectralRadius_dotProduct_mulVec_le x
    rw [← graphSpectralRadius_eq_adjSpectralRadius G', hx_unit, mul_one] at hray
    exact hray
  have hEq : x ⬝ᵥ (G'.adjMatrix ℝ *ᵥ x) = graphSpectralRadius G := by linarith
  have hmax : (G'.isSymm_adjMatrix (α := ℝ)).maxEigenvalue = graphSpectralRadius G := by
    rw [← G'.adjSpectralRadius_eq_maxEigenvalue, ← graphSpectralRadius_eq_adjSpectralRadius G']
    exact le_antisymm hρ (graphSpectralRadius_mono hGG')
  have heig' : G'.adjMatrix ℝ *ᵥ x = (G'.isSymm_adjMatrix (α := ℝ)).maxEigenvalue • x :=
    (G'.isSymm_adjMatrix (α := ℝ)).mulVec_eq_maxEigenvalue_smul_of_dotProduct
      (by rw [hEq, hmax, hx_unit, mul_one])
  rwa [hmax] at heig'

/-- Every extremal graph in `spex (cycleFreePlanarFamily V ℓ)` for `ℓ ≥ 5` is connected. -/
theorem connected_of_mem_spex_cycleFreePlanar {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {ℓ : ℕ} (hℓ : 5 ≤ ℓ) (hG : G ∈ spex (cycleFreePlanarFamily V ℓ)) :
    G.Connected := by
  classical
  rw [mem_spex_iff, mem_cycleFreePlanarFamily_iff] at hG
  by_contra hnc
  obtain ⟨x, hx_nn, hx_unit, hx_eig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  rw [← graphSpectralRadius_eq_adjSpectralRadius G] at hx_eig
  have hex_u : ∃ u : V, 0 < x u := by
    by_contra! hall
    have hx0 : x = 0 := funext fun w ↦ le_antisymm (hall w) (hx_nn w)
    rw [hx0, zero_dotProduct] at hx_unit
    exact zero_ne_one hx_unit
  obtain ⟨u, hxu⟩ := hex_u
  have hex_v : ∃ v : V, ¬ G.Reachable u v := by
    by_contra! hall
    exact hnc ⟨fun a b ↦ (hall a).symm.trans (hall b)⟩
  obtain ⟨v, hnr⟩ := hex_v
  let G' := G ⊔ fromEdgeSet {s(u, v)}
  have hG'mem : G' ∈ cycleFreePlanarFamily V ℓ :=
    mem_cycleFreePlanarFamily_iff.mpr
      (sup_edge_isCycleFreePlanar_of_not_reachable (by omega) hG.1 hnr)
  have heig' := rayleigh_eq_iff_adj_diff_pos (le_sup_left : G ≤ G') x hx_nn hx_unit hx_eig
    (hG.2 G' hG'mem)
  have huv_ne : u ≠ v := fun h ↦ hnr (h ▸ Reachable.refl u)
  have heval_G : (G.adjMatrix ℝ *ᵥ x) v = graphSpectralRadius G * x v := by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hx_eig v
  have heval_G' : (G'.adjMatrix ℝ *ᵥ x) v = graphSpectralRadius G * x v := by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun heig' v
  have hrow_diff : (G'.adjMatrix ℝ *ᵥ x) v = (G.adjMatrix ℝ *ᵥ x) v + x u := by
    simp only [Matrix.mulVec, dotProduct, adjMatrix_apply]
    have hsplit : ∀ w : V,
        (if G'.Adj v w then (1 : ℝ) else 0) * x w =
          (if G.Adj v w then (1 : ℝ) else 0) * x w + (if w = u then x u else 0) := by
      intro w
      have hvw : G'.Adj v w ↔ G.Adj v w ∨ w = u := by
        rw [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · rintro (h | ⟨⟨hvu, _⟩ | ⟨_, hwu⟩, _⟩)
          · exact Or.inl h
          · exact absurd hvu.symm huv_ne
          · exact Or.inr hwu
        · rintro (h | rfl)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv_ne.symm⟩
      by_cases hGw : G.Adj v w <;> by_cases hwu : w = u
      · exact absurd (hwu ▸ hGw.symm).reachable hnr
      · have hG'w : G'.Adj v w := hvw.mpr (Or.inl hGw)
        simp [hGw, hG'w, hwu]
      · have hG'w : G'.Adj v w := hvw.mpr (Or.inr hwu)
        rw [hwu] at hGw hG'w ⊢
        simp [hGw, hG'w]
      · have hG'w : ¬ G'.Adj v w := fun h ↦ (hvw.mp h).elim hGw hwu
        simp [hGw, hG'w, hwu]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  linarith

/-- Comparing `G ∈ spex (cycleFreePlanarFamily V ℓ)` with $K_{2,|V|-2}$ gives
`Real.sqrt (2 * (|V| - 2)) ≤ graphSpectralRadius G`. -/
theorem sqrt_two_mul_sub_two_le_graphSpectralRadius_of_mem_spex {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ℓ : ℕ} (hn : 2 ≤ Fintype.card V) (hℓ : 5 ≤ ℓ)
    (hG : G ∈ spex (cycleFreePlanarFamily V ℓ)) :
    Real.sqrt (2 * ((Fintype.card V - 2 : ℕ) : ℝ)) ≤ graphSpectralRadius G := by
  let m := Fintype.card V - 2
  have hcard : Fintype.card (Fin 2 ⊕ Fin m) = Fintype.card V := by
    simp [m]; omega
  let e := Fintype.equivOfCardEq hcard
  let K : SimpleGraph V := (completeBipartiteGraph (Fin 2) (Fin m)).map e.toEmbedding
  have eIso : completeBipartiteGraph (Fin 2) (Fin m) ≃g K :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by
        change K.Adj (e a) (e b) ↔ _
        rw [SimpleGraph.map_adj]
        constructor
        · rintro ⟨a', b', hab', ha', hb'⟩
          rw [e.toEmbedding.injective ha', e.toEmbedding.injective hb'] at hab'
          exact hab'
        · intro hab
          exact ⟨a, b, hab, rfl, rfl⟩ }
  have hK_mem : K ∈ cycleFreePlanarFamily V ℓ := mem_cycleFreePlanarFamily_iff.mpr
    ((Iso.isCycleFreePlanar_iff eIso).mp (isCycleFreePlanar_completeBipartiteGraph_fin2 hℓ))
  have hle := (mem_spex_iff.mp hG).2 K hK_mem
  rwa [← Iso.graphSpectralRadius_eq eIso, graphSpectralRadius_completeBipartiteGraph_fin2] at hle

/-- Euler edge bound `2 * G.edgeFinset.card ≤ 6 * |V| - 12` for finite planar graphs of order
`3 ≤ |V|`. -/
theorem two_mul_edgeFinset_card_le_six_mul_sub_twelve {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    (hn : 3 ≤ Fintype.card V) :
    2 * G.edgeFinset.card ≤ 6 * Fintype.card V - 12 := by
  have hEuler := hpl.euler_edge_bounds.1 (by rwa [Nat.card_eq_fintype_card])
  rw [Nat.card_eq_fintype_card, ← G.coe_edgeFinset, Set.ncard_coe_finset] at hEuler
  omega

private def bipartiteCutGraph {V : Type*} (G : SimpleGraph V) (A : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (u ∈ A ↔ v ∉ A)
  symm := ⟨@fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨@fun _ h ↦ h.1.ne rfl⟩

private lemma bipartiteCutGraph_le {V : Type*} (G : SimpleGraph V) (A : Finset V) :
    bipartiteCutGraph G A ≤ G := fun _ _ h ↦ h.1

private lemma bipartiteCutGraph_cliqueFree_three {V : Type*} (G : SimpleGraph V) (A : Finset V) :
    (bipartiteCutGraph G A).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, hs_eq⟩ := Finset.card_eq_three.mp hs.card_eq
  have hadj := hs.isClique
  rw [hs_eq] at hadj
  have h1 := (hadj (by simp) (by simp) hxy).2
  have h2 := (hadj (by simp) (by simp) hxz).2
  have h3 := (hadj (by simp) (by simp) hyz).2
  tauto

private lemma sum_sdiff_card_eq_edgeSet_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    ∑ u ∈ A, (G.neighborFinset u \ A).card = (bipartiteCutGraph G A).edgeSet.ncard := by
  classical
  let H := bipartiteCutGraph G A
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
  let P := A.sigma fun u ↦ G.neighborFinset u \ A
  have hP_card : P.card = ∑ u ∈ A, (G.neighborFinset u \ A).card := by
    simp [P, Finset.card_sigma]
  rw [← hP_card]
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun e he ↦ ?_)
  · rcases Finset.mem_sigma.mp hp with ⟨ha, hb⟩
    rw [Finset.mem_sdiff, G.mem_neighborFinset] at hb
    exact H.mem_edgeFinset.mpr ⟨hb.1, by simp [ha, hb.2]⟩
  · rcases Finset.mem_sigma.mp hp₁ with ⟨ha₁, hb₁⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨ha₂, hb₂⟩
    rw [Finset.mem_sdiff] at hb₁ hb₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sigma.ext h1 (heq_of_eq h2)
    · exact absurd (h1 ▸ ha₁) hb₂.2
  · induction e using Sym2.ind with | _ a b =>
    obtain ⟨hab, hpart⟩ := H.mem_edgeFinset.mp he
    by_cases ha : a ∈ A
    · have hb : b ∉ A := hpart.mp ha
      refine ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨ha, Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset a b).mpr hab, hb⟩⟩, rfl⟩
    · have hb : b ∈ A := by by_contra hnb; exact ha (hpart.mpr hnb)
      refine ⟨⟨b, a⟩, Finset.mem_sigma.mpr ⟨hb, Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset b a).mpr hab.symm, ha⟩⟩, Sym2.eq_swap⟩

/-- Bipartite Euler cut bound `∑ u ∈ A, (G.neighborFinset u \ A).card + 4 ≤ 2 * |V|` for
topologically planar graphs of order `3 ≤ |V|`. -/
theorem sum_sdiff_card_le_two_mul_card_sub_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar) (A : Finset V)
    (hn : 3 ≤ Fintype.card V) :
    ∑ u ∈ A, (G.neighborFinset u \ A).card + 4 ≤ 2 * Fintype.card V := by
  have heq := sum_sdiff_card_eq_edgeSet_ncard G A
  have hEuler := (hpl.mono (bipartiteCutGraph_le G A)).euler_edge_bounds.2
    (by rwa [Nat.card_eq_fintype_card]) (bipartiteCutGraph_cliqueFree_three G A)
  rw [Nat.card_eq_fintype_card] at hEuler
  omega

private lemma sum_sdiff_card_le_two_mul_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar) (A : Finset V) :
    ∑ u ∈ A, (G.neighborFinset u \ A).card ≤ 2 * Fintype.card V := by
  by_cases hn3 : 3 ≤ Fintype.card V
  · have h := sum_sdiff_card_le_two_mul_card_sub_four hpl A hn3; omega
  · classical
    rw [sum_sdiff_card_eq_edgeSet_ncard]
    let H := bipartiteCutGraph G A
    rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
    rcases (by omega : Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2) with
      hc | hc | hc
    · have hem : IsEmpty V := Fintype.card_eq_zero_iff.mp hc
      have : H.edgeFinset = ∅ := by
        ext e; induction e using Sym2.ind with | _ u _ => exact isEmptyElim u
      simp [this]
    · have hsub1 : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have : H.edgeFinset = ∅ := by
        ext e; induction e using Sym2.ind with | _ u v =>
        simp only [mem_edgeFinset, mem_edgeSet, notMem_empty, iff_false]
        intro h; exact h.ne (Subsingleton.elim u v)
      simp [this]
    · have huniv2 : (Finset.univ : Finset V).card = 2 := by simpa [Finset.card_univ] using hc
      obtain ⟨u, v, huv, hpair⟩ := Finset.card_eq_two.mp huniv2
      have hsub2 : H.edgeFinset ⊆ {s(u, v)} := by
        intro e he; induction e using Sym2.ind with | _ a b =>
        have ha : a = u ∨ a = v := by
          have hm := Finset.mem_univ a
          rw [hpair] at hm
          simpa using hm
        have hb : b = u ∨ b = v := by
          have hm := Finset.mem_univ b
          rw [hpair] at hm
          simpa using hm
        have hab := (H.mem_edgeSet.mp (H.mem_edgeFinset.mp he)).ne
        simp only [Finset.mem_singleton]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hab
      exact (Finset.card_le_card hsub2).trans (by simp [Finset.card_singleton, hc])

private lemma sum_degree_induce_le_six_mul_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar) (M : Finset V) :
    ∑ v ∈ M, (G.neighborFinset v ∩ M).card ≤ 6 * M.card := by
  classical
  let GM := G.induce (M : Set V)
  have hdeg_sum : ∑ v ∈ M, (G.neighborFinset v ∩ M).card = ∑ m : M, GM.degree m := by
    rw [← Finset.sum_coe_sort M fun v ↦ (G.neighborFinset v ∩ M).card]
    refine Finset.sum_congr rfl fun ⟨m, hm⟩ _ ↦ ?_
    refine Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_inter.mp hw).2⟩)
      (fun w hw ↦ (GM.mem_neighborFinset ⟨m, hm⟩ _).mpr
        ((G.mem_neighborFinset m w).mp (Finset.mem_inter.mp hw).1))
      (fun _ _ _ _ h ↦ Subtype.mk.inj h) (fun ⟨w, hw⟩ hwm ↦ ?_)
    exact ⟨w, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset m w).mpr
      ((GM.mem_neighborFinset ⟨m, hm⟩ ⟨w, hw⟩).mp hwm), hw⟩, rfl⟩
  have h2e := GM.sum_degrees_eq_twice_card_edges
  rw [hdeg_sum]
  calc ∑ m : M, GM.degree m = 2 * GM.edgeFinset.card := h2e
    _ ≤ 6 * M.card := by
      by_cases hM3 : 3 ≤ M.card
      · have hcardM : 3 ≤ Fintype.card (M : Set V) := by simpa using hM3
        have he := two_mul_edgeFinset_card_le_six_mul_sub_twelve GM (hpl.induce (M : Set V))
          hcardM
        have he' : 2 * GM.edgeFinset.card ≤ 6 * M.card - 12 := by
          simpa using he
        omega
      · have hcard : GM.edgeFinset.card ≤ M.card.choose 2 := by
          have := GM.card_edgeFinset_le_card_choose_two
          simpa using this
        rcases (by omega : M.card = 0 ∨ M.card = 1 ∨ M.card = 2) with hm | hm | hm
        · rw [hm, Nat.choose_zero_succ] at hcard; rw [hm]; omega
        · rw [hm] at hcard ⊢
          have h12 : Nat.choose 1 2 = 0 := by decide
          omega
        · rw [hm] at hcard ⊢
          have h22 : Nat.choose 2 2 = 1 := by decide
          omega

end PlanarEulerHelpers

/-! ### 2. Normalized Perron Eigenvector and Claims 1–4 -/

section ClaimsOneToFour

/-- A connected finite graph admits a strictly positive eigenvector `x` for `graphSpectralRadius G`
normalized so that `x u' = 1` and `x v ≤ 1` for all `v`. -/
theorem exists_max_one_pos_eigenvector {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    ∃ (x : V → ℝ) (u' : V), (∀ v, 0 < x v) ∧ (∀ v, x v ≤ 1) ∧ x u' = 1 ∧
      ∀ u, graphSpectralRadius G * x u = ∑ v ∈ G.neighborFinset u, x v := by
  classical
  obtain ⟨y, hy_pos, _, hy_eig⟩ := hconn.exists_pos_unit_eigenvector_adjSpectralRadius
  rw [← graphSpectralRadius_eq_adjSpectralRadius G] at hy_eig
  obtain ⟨u', _, hu'_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty y
  let Mmax : ℝ := Finset.univ.sup' Finset.univ_nonempty y
  have hMmax : y u' = Mmax := hu'_max.symm
  have hMmax_pos : 0 < Mmax := hMmax ▸ hy_pos u'
  let x : V → ℝ := fun v ↦ y v / Mmax
  refine ⟨x, u', fun v ↦ div_pos (hy_pos v) hMmax_pos, fun v ↦ ?_, ?_, fun u ↦ ?_⟩
  · rw [div_le_one hMmax_pos]; exact Finset.le_sup' y (Finset.mem_univ v)
  · dsimp only [x]; rw [hMmax, div_self hMmax_pos.ne']
  · have hu := congrFun hy_eig u
    simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul] at hu
    have hsum_y : ∑ v : V, (if G.Adj u v then (1 : ℝ) else 0) * y v =
        ∑ v ∈ G.neighborFinset u, y v := by
      have heq : (∑ v : V, (if G.Adj u v then (1 : ℝ) else 0) * y v) =
          ∑ v : V, if v ∈ G.neighborFinset u then y v else 0 :=
        Finset.sum_congr rfl fun v _ ↦ by
          by_cases hadj : G.Adj u v
          · have hm : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hadj
            simp [hadj, hm]
          · have hm : v ∉ G.neighborFinset u := fun h ↦ hadj ((G.mem_neighborFinset u v).mp h)
            simp [hadj, hm]
      rw [heq, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsum_y] at hu
    calc graphSpectralRadius G * x u
        = (graphSpectralRadius G * y u) / Mmax := by dsimp only [x]; ring
      _ = (∑ v ∈ G.neighborFinset u, y v) / Mmax := by rw [← hu]
      _ = ∑ v ∈ G.neighborFinset u, x v := by simp [x, Finset.sum_div]

/-- **Claim 1** of Lemma `\label{spanning}`: for `M = {u | 10⁻⁴ ≤ x u}`, we have
`10⁴ * |M| ≤ |V|` and `(x u - 8 * 10⁻⁴) * |V| ≤ d_G(u)` for all `u ∈ M`. -/
theorem claim1_bounds {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar) (hn : 18 * 10 ^ 16 ≤ Fintype.card V)
    {ρ : ℝ} (hρ_lb : Real.sqrt (2 * ((Fintype.card V - 2 : ℕ) : ℝ)) ≤ ρ)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v) (hx_le : ∀ v, x v ≤ 1)
    (hx_eig : ∀ u, ρ * x u = ∑ v ∈ G.neighborFinset u, x v) :
    let M : Finset V := Finset.univ.filter fun u ↦ (1 / 10 ^ 4 : ℝ) ≤ x u
    10 ^ 4 * M.card ≤ Fintype.card V ∧
      ∀ u ∈ M, (x u - 8 / 10 ^ 4 : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree u : ℝ) := by
  classical
  intro M
  have hn3 : 3 ≤ Fintype.card V := by omega
  have h2n4_pos : (0 : ℝ) < 2 * ((Fintype.card V - 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 2 * (Fintype.card V - 2))
  have hsqrt_pos : 0 < Real.sqrt (2 * ((Fintype.card V - 2 : ℕ) : ℝ)) :=
    Real.sqrt_pos.mpr h2n4_pos
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hsqrt_pos hρ_lb
  have h2n4_le_sq : (2 * ((Fintype.card V - 2 : ℕ) : ℝ)) ≤ ρ ^ 2 := by
    calc (2 * ((Fintype.card V - 2 : ℕ) : ℝ))
        = Real.sqrt (2 * ((Fintype.card V - 2 : ℕ) : ℝ)) ^ 2 :=
          (Real.sq_sqrt h2n4_pos.le).symm
      _ ≤ ρ ^ 2 := pow_le_pow_left₀ hsqrt_pos.le hρ_lb 2
  have hdeg_sum_le : ∑ v : V, (G.degree v : ℝ) ≤ 3 * (2 * ((Fintype.card V - 2 : ℕ) : ℝ)) := by
    have hnat : ∑ v : V, G.degree v ≤ 6 * Fintype.card V - 12 := by
      rw [G.sum_degrees_eq_twice_card_edges]
      exact two_mul_edgeFinset_card_le_six_mul_sub_twelve G hpl hn3
    exact_mod_cast (by omega : ∑ v : V, G.degree v ≤ 3 * (2 * (Fintype.card V - 2)))
  have hsum_x : ∑ v : V, x v ≤ 3 * Real.sqrt (2 * ((Fintype.card V - 2 : ℕ) : ℝ)) := by
    have hmul : ρ * ∑ v : V, x v ≤ 3 * (2 * ((Fintype.card V - 2 : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      calc ∑ v : V, ρ * x v
          = ∑ v : V, ∑ w ∈ G.neighborFinset v, x w := Finset.sum_congr rfl fun v _ ↦ hx_eig v
        _ ≤ ∑ v : V, ∑ _w ∈ G.neighborFinset v, (1 : ℝ) :=
            Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun w _ ↦ hx_le w
        _ = ∑ v : V, (G.degree v : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
            simp_rw [G.card_neighborFinset_eq_degree]
        _ ≤ 3 * (2 * ((Fintype.card V - 2 : ℕ) : ℝ)) := hdeg_sum_le
    have hle1 : Real.sqrt (2 * ((Fintype.card V - 2 : ℕ) : ℝ)) * ∑ v : V, x v ≤
        3 * (2 * ((Fintype.card V - 2 : ℕ) : ℝ)) :=
      (mul_le_mul_of_nonneg_right hρ_lb
        (Finset.sum_nonneg fun v _ ↦ (hx_pos v).le)).trans hmul
    have h32 : 3 * (2 * ((Fintype.card V - 2 : ℕ) : ℝ)) =
        Real.sqrt (2 * ((Fintype.card V - 2 : ℕ) : ℝ)) *
          (3 * Real.sqrt (2 * ((Fintype.card V - 2 : ℕ) : ℝ))) := by
      calc 3 * (2 * ((Fintype.card V - 2 : ℕ) : ℝ))
          = 3 * (Real.sqrt (2 * ((Fintype.card V - 2 : ℕ) : ℝ)) *
              Real.sqrt (2 * ((Fintype.card V - 2 : ℕ) : ℝ))) := by
            rw [Real.mul_self_sqrt h2n4_pos.le]
        _ = Real.sqrt (2 * ((Fintype.card V - 2 : ℕ) : ℝ)) *
              (3 * Real.sqrt (2 * ((Fintype.card V - 2 : ℕ) : ℝ))) := by ring
    rw [h32] at hle1
    exact (mul_le_mul_iff_right₀ hsqrt_pos).mp hle1
  have hM_real : (M.card : ℝ) ≤ (Fintype.card V : ℝ) / 10 ^ 4 := by
    have hM_sum : (M.card : ℝ) / 10 ^ 4 ≤ ∑ v : V, x v := by
      have h1 : (M.card : ℝ) / 10 ^ 4 = ∑ _u ∈ M, (1 / 10 ^ 4 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [h1]
      exact (Finset.sum_le_sum fun u hu ↦ (Finset.mem_filter.mp hu).2).trans
        (Finset.sum_le_univ_sum_of_nonneg fun v ↦ (hx_pos v).le)
    have hM_sqrt : (M.card : ℝ) ≤ 3 * 10 ^ 4 * Real.sqrt (2 * ((Fintype.card V - 2 : ℕ) : ℝ)) := by
      linarith
    have hsq_bound :
        (3 * 10 ^ 4 * Real.sqrt (2 * ((Fintype.card V - 2 : ℕ) : ℝ))) ^ 2 ≤
          ((Fintype.card V : ℝ) / 10 ^ 4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h2n4_pos.le]
      have hnat_sq :
          (9 * 10 ^ 8 : ℕ) * (2 * (Fintype.card V - 2)) * 10 ^ 8 ≤
            Fintype.card V * Fintype.card V := by
        have hsub_le : Fintype.card V - 2 ≤ Fintype.card V := Nat.sub_le _ _
        have hmul_le : 18 * 10 ^ 16 * Fintype.card V ≤ Fintype.card V * Fintype.card V :=
          Nat.mul_le_mul_right _ hn
        calc (9 * 10 ^ 8 : ℕ) * (2 * (Fintype.card V - 2)) * 10 ^ 8
            ≤ (9 * 10 ^ 8 : ℕ) * (2 * Fintype.card V) * 10 ^ 8 := by gcongr
          _ = 18 * 10 ^ 16 * Fintype.card V := by ring
          _ ≤ Fintype.card V * Fintype.card V := hmul_le
      have hreal_sq :
          (9 * 10 ^ 8 : ℝ) * (2 * ((Fintype.card V - 2 : ℕ) : ℝ)) * (10 ^ 8 : ℝ) ≤
            (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by exact_mod_cast hnat_sq
      have hdiv : ((3 * 10 ^ 4 : ℝ) ^ 2 * (2 * ((Fintype.card V - 2 : ℕ) : ℝ))) ≤
          ((Fintype.card V : ℝ) / 10 ^ 4) ^ 2 := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        linarith
      exact hdiv
    have hle_abs := abs_le_of_sq_le_sq' hsq_bound (by positivity)
    exact hM_sqrt.trans hle_abs.2
  have hM_nat : 10 ^ 4 * M.card ≤ Fintype.card V := by
    have h1 : (10 ^ 4 * M.card : ℝ) ≤ (Fintype.card V : ℝ) := by linarith
    exact_mod_cast h1
  refine ⟨hM_nat, fun u huM ↦ ?_⟩
  have hsq_expand : ρ ^ 2 * x u = ∑ v ∈ G.neighborFinset u, ∑ w ∈ G.neighborFinset v, x w := by
    calc ρ ^ 2 * x u = ρ * (ρ * x u) := by ring
      _ = ρ * ∑ v ∈ G.neighborFinset u, x v := by rw [hx_eig u]
      _ = ∑ v ∈ G.neighborFinset u, ρ * x v := Finset.mul_sum _ _ _
      _ = ∑ v ∈ G.neighborFinset u, ∑ w ∈ G.neighborFinset v, x w :=
          Finset.sum_congr rfl fun v _ ↦ hx_eig v
  have hsplit_v : ∀ v ∈ G.neighborFinset u, ∑ w ∈ G.neighborFinset v, x w =
      ∑ w ∈ G.neighborFinset v ∩ M, x w + ∑ w ∈ G.neighborFinset v \ M, x w := fun v _ ↦ by
    rw [← Finset.sum_inter_add_sum_sdiff (G.neighborFinset v) M x]
  rw [Finset.sum_congr rfl hsplit_v, Finset.sum_add_distrib] at hsq_expand
  have hcompl_bound :
      ∑ v ∈ G.neighborFinset u, ∑ w ∈ G.neighborFinset v \ M, x w ≤
        (6 / 10 ^ 4 : ℝ) * (Fintype.card V : ℝ) := by
    have hpt : ∀ v ∈ G.neighborFinset u, ∑ w ∈ G.neighborFinset v \ M, x w ≤
        ((G.neighborFinset v).card : ℝ) / 10 ^ 4 := fun v _ ↦ by
      calc ∑ w ∈ G.neighborFinset v \ M, x w
          ≤ ∑ _w ∈ G.neighborFinset v \ M, (1 / 10 ^ 4 : ℝ) := by
            refine Finset.sum_le_sum fun w hw ↦ ?_
            have hwM := (Finset.mem_sdiff.mp hw).2
            simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hwM
            exact hwM.le
        _ = ((G.neighborFinset v \ M).card : ℝ) / 10 ^ 4 := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ((G.neighborFinset v).card : ℝ) / 10 ^ 4 := by
            gcongr; exact Finset.sdiff_subset
    calc ∑ v ∈ G.neighborFinset u, ∑ w ∈ G.neighborFinset v \ M, x w
        ≤ ∑ v ∈ G.neighborFinset u, ((G.neighborFinset v).card : ℝ) / 10 ^ 4 :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ v : V, ((G.neighborFinset v).card : ℝ) / 10 ^ 4 :=
          Finset.sum_le_univ_sum_of_nonneg fun v ↦ by positivity
      _ = (∑ v : V, (G.degree v : ℝ)) / 10 ^ 4 := by
          rw [← Finset.sum_div]; simp_rw [G.card_neighborFinset_eq_degree]
      _ ≤ (6 * (Fintype.card V : ℝ)) / 10 ^ 4 := by
          gcongr
          have : ∑ v : V, G.degree v ≤ 6 * Fintype.card V :=
            (G.sum_degrees_eq_twice_card_edges ▸
              two_mul_edgeFinset_card_le_six_mul_sub_twelve G hpl hn3).trans (by omega)
          exact_mod_cast this
      _ = (6 / 10 ^ 4 : ℝ) * (Fintype.card V : ℝ) := by ring
  rw [← Finset.sum_inter_add_sum_sdiff (G.neighborFinset u) M
    (fun v ↦ ∑ w ∈ G.neighborFinset v ∩ M, x w)] at hsq_expand
  have hMM_bound :
      ∑ v ∈ G.neighborFinset u ∩ M, ∑ w ∈ G.neighborFinset v ∩ M, x w ≤ 6 * (M.card : ℝ) := by
    have hsub1 :
        ∑ v ∈ G.neighborFinset u ∩ M, ∑ w ∈ G.neighborFinset v ∩ M, x w ≤
          ∑ v ∈ M, ((G.neighborFinset v ∩ M).card : ℝ) := by
      refine (Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun w _ ↦ hx_le w).trans ?_
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun v ↦ ((G.neighborFinset v ∩ M).card : ℝ))
        (Finset.inter_subset_right : G.neighborFinset u ∩ M ⊆ M) fun _ _ _ ↦ by positivity
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hsub
    have hnat_MM := sum_degree_induce_le_six_mul_card hpl M
    have hreal_MM : (∑ v ∈ M, ((G.neighborFinset v ∩ M).card : ℝ)) ≤ 6 * (M.card : ℝ) := by
      exact_mod_cast hnat_MM
    exact hsub1.trans hreal_MM
  have hNu_compl_bound :
      ∑ v ∈ G.neighborFinset u \ M, ∑ w ∈ G.neighborFinset v ∩ M, x w ≤
        2 * (M.card : ℝ) + 2 * (G.degree u : ℝ) := by
    have h1 :
        ∑ v ∈ G.neighborFinset u \ M, ∑ w ∈ G.neighborFinset v ∩ M, x w ≤
          ∑ v ∈ G.neighborFinset u \ M, ((G.neighborFinset v ∩ M).card : ℝ) := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      simpa using Finset.sum_le_sum fun w (_ : w ∈ G.neighborFinset v ∩ M) ↦ hx_le w
    let W : Finset V := M ∪ (G.neighborFinset u \ M)
    let GW := G.induce (W : Set V)
    let BW : Finset W := Finset.univ.filter fun z : W ↦ z.1 ∉ M
    have hnat_cross :
        ∑ v ∈ G.neighborFinset u \ M, (G.neighborFinset v ∩ M).card ≤
          ∑ b ∈ BW, (GW.neighborFinset b \ BW).card := by
      have hcard_le : ∀ (v : V) (hv : v ∈ G.neighborFinset u \ M),
          (G.neighborFinset v ∩ M).card ≤
            (GW.neighborFinset ⟨v, Finset.mem_union_right M hv⟩ \ BW).card := by
        intro v hv
        refine le_of_eq (Finset.card_bij
          (fun w hw ↦ (⟨w, Finset.mem_union_left _ (Finset.mem_inter.mp hw).2⟩ : W))
          (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.mk.inj h) ?_)
        · rcases Finset.mem_inter.mp hw with ⟨hwN, hwM⟩
          refine Finset.mem_sdiff.mpr ⟨(GW.mem_neighborFinset _ _).mpr
            ((G.mem_neighborFinset v w).mp hwN), ?_⟩
          simp [BW, hwM]
        · intro ⟨w, hwW⟩ hw_diff
          rcases Finset.mem_sdiff.mp hw_diff with ⟨hwN, hwB⟩
          have hwM : w ∈ M := by
            by_contra hnotM
            exact hwB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotM⟩)
          exact ⟨w, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v w).mpr
            ((GW.mem_neighborFinset _ _).mp hwN), hwM⟩, rfl⟩
      have hsum_s :
          ∑ v ∈ G.neighborFinset u \ M, (G.neighborFinset v ∩ M).card ≤
            ∑ v ∈ (G.neighborFinset u \ M).attach,
              (GW.neighborFinset ⟨v.1, Finset.mem_union_right M v.2⟩ \ BW).card := by
        rw [← Finset.sum_attach (G.neighborFinset u \ M)
          (fun v ↦ (G.neighborFinset v ∩ M).card)]
        exact Finset.sum_le_sum fun ⟨v, hv⟩ _ ↦ hcard_le v hv
      refine hsum_s.trans ?_
      let embW : { v : V // v ∈ G.neighborFinset u \ M } ↪ W :=
        ⟨fun v ↦ ⟨v.1, Finset.mem_union_right M v.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
      have hsub_map : (G.neighborFinset u \ M).attach.map embW ⊆ BW := fun z hz ↦ by
        rcases Finset.mem_map.mp hz with ⟨⟨v, hv⟩, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hv).2⟩
      have hcoe := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun b : W ↦ (GW.neighborFinset b \ BW).card)
        hsub_map (fun _ _ _ ↦ Nat.zero_le _)
      rw [Finset.sum_map] at hcoe
      exact hcoe
    have hGW_bound : ∑ b ∈ BW, (GW.neighborFinset b \ BW).card ≤ 2 * Fintype.card W :=
      sum_sdiff_card_le_two_mul_card (hpl.induce (W : Set V)) BW
    have hW_card : Fintype.card W ≤ M.card + G.degree u := by
      rw [Fintype.card_coe]
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_le_card (Finset.sdiff_subset :
          G.neighborFinset u \ M ⊆ G.neighborFinset u)) _)
    have hnat_final :
        ∑ v ∈ G.neighborFinset u \ M, (G.neighborFinset v ∩ M).card ≤
          2 * M.card + 2 * G.degree u := by
      omega
    have hreal_final :
        (∑ v ∈ G.neighborFinset u \ M, ((G.neighborFinset v ∩ M).card : ℝ)) ≤
          2 * (M.card : ℝ) + 2 * (G.degree u : ℝ) := by exact_mod_cast hnat_final
    exact h1.trans hreal_final
  have hmain : (2 * ((Fintype.card V - 2 : ℕ) : ℝ)) * x u ≤
      2 * (G.degree u : ℝ) + 8 * (M.card : ℝ) + (6 / 10 ^ 4 : ℝ) * (Fintype.card V : ℝ) := by
    have hxu_nn : 0 ≤ x u := (hx_pos u).le
    have h1 : (2 * ((Fintype.card V - 2 : ℕ) : ℝ)) * x u ≤ ρ ^ 2 * x u :=
      mul_le_mul_of_nonneg_right h2n4_le_sq hxu_nn
    linarith
  have hn_real : (2 * 10 ^ 4 : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (by omega : 2 * 10 ^ 4 ≤ Fintype.card V)
  have hsub2 : ((Fintype.card V - 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [hsub2] at hmain
  have hxu_le := hx_le u
  nlinarith

/-- **Claim 2** of Lemma `\label{spanning}`: the second largest entry `x u''` over `V \ {u'}`
satisfies `997 / 1000 ≤ x u''`. -/
theorem claim2_second_max_ge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar) (hn : 18 * 10 ^ 16 ≤ Fintype.card V)
    {ρ : ℝ} (hρ_lb : Real.sqrt (2 * ((Fintype.card V - 2 : ℕ) : ℝ)) ≤ ρ)
    {x : V → ℝ} {u' : V} (hx_pos : ∀ v, 0 < x v) (hx_le : ∀ v, x v ≤ 1) (hx_u' : x u' = 1)
    (hx_eig : ∀ u, ρ * x u = ∑ v ∈ G.neighborFinset u, x v)
    (hM_card : 10 ^ 4 * (Finset.univ.filter fun u ↦ (1 / 10 ^ 4 : ℝ) ≤ x u).card ≤
      Fintype.card V) :
    ∃ u'' : V, u'' ≠ u' ∧ (∀ v : V, v ≠ u' → x v ≤ x u'') ∧ (997 / 1000 : ℝ) ≤ x u'' := by
  classical
  let S_ne : Finset V := Finset.univ.erase u'
  have hS_ne : S_ne.Nonempty := by
    have hcard : 2 ≤ Fintype.card V := by omega
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ u'), Finset.card_univ]
    omega
  obtain ⟨u'', hu''_mem, hu''_max⟩ := Finset.exists_mem_eq_sup' hS_ne x
  have hu''_ne : u'' ≠ u' := (Finset.mem_erase.mp hu''_mem).1
  have hu''_top : ∀ v : V, v ≠ u' → x v ≤ x u'' := fun v hv ↦ by
    calc x v ≤ S_ne.sup' hS_ne x := Finset.le_sup' x (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)
      _ = x u'' := hu''_max
  refine ⟨u'', hu''_ne, hu''_top, ?_⟩
  let M : Finset V := Finset.univ.filter fun u ↦ (1 / 10 ^ 4 : ℝ) ≤ x u
  have hn3 : 3 ≤ Fintype.card V := by omega
  have h2n4_pos : (0 : ℝ) < 2 * ((Fintype.card V - 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 2 * (Fintype.card V - 2))
  have h2n4_le_sq : 2 * ((Fintype.card V : ℝ) - 2) ≤ ρ ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hρ_lb 2
    rw [Real.sq_sqrt h2n4_pos.le, Nat.cast_sub (by omega)] at h1
    simpa using h1
  have hsq : ρ ^ 2 = ∑ v ∈ G.neighborFinset u', ∑ w ∈ G.neighborFinset v, x w := by
    calc ρ ^ 2 = ρ * (ρ * x u') := by rw [hx_u']; ring
      _ = ρ * ∑ v ∈ G.neighborFinset u', x v := by rw [hx_eig u']
      _ = ∑ v ∈ G.neighborFinset u', ρ * x v := Finset.mul_sum _ _ _
      _ = ∑ v ∈ G.neighborFinset u', ∑ w ∈ G.neighborFinset v, x w :=
          Finset.sum_congr rfl fun v _ ↦ hx_eig v
  have hsplit_v : ∀ v ∈ G.neighborFinset u', ∑ w ∈ G.neighborFinset v, x w =
      ∑ w ∈ G.neighborFinset v ∩ M, x w + ∑ w ∈ G.neighborFinset v \ M, x w := fun v _ ↦ by
    rw [← Finset.sum_inter_add_sum_sdiff (G.neighborFinset v) M x]
  rw [Finset.sum_congr rfl hsplit_v, Finset.sum_add_distrib,
    ← Finset.sum_inter_add_sum_sdiff (G.neighborFinset u') M
      (fun v ↦ ∑ w ∈ G.neighborFinset v ∩ M, x w)] at hsq
  have hcompl_bound :
      ∑ v ∈ G.neighborFinset u', ∑ w ∈ G.neighborFinset v \ M, x w ≤
        (6 / 10 ^ 4 : ℝ) * (Fintype.card V : ℝ) := by
    have hpt : ∀ v ∈ G.neighborFinset u', ∑ w ∈ G.neighborFinset v \ M, x w ≤
        ((G.neighborFinset v).card : ℝ) / 10 ^ 4 := fun v _ ↦ by
      calc ∑ w ∈ G.neighborFinset v \ M, x w
          ≤ ∑ _w ∈ G.neighborFinset v \ M, (1 / 10 ^ 4 : ℝ) := by
            refine Finset.sum_le_sum fun w hw ↦ ?_
            have hwM := (Finset.mem_sdiff.mp hw).2
            simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hwM
            exact hwM.le
        _ = ((G.neighborFinset v \ M).card : ℝ) / 10 ^ 4 := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ((G.neighborFinset v).card : ℝ) / 10 ^ 4 := by
            gcongr; exact Finset.sdiff_subset
    calc ∑ v ∈ G.neighborFinset u', ∑ w ∈ G.neighborFinset v \ M, x w
        ≤ ∑ v ∈ G.neighborFinset u', ((G.neighborFinset v).card : ℝ) / 10 ^ 4 :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ v : V, ((G.neighborFinset v).card : ℝ) / 10 ^ 4 :=
          Finset.sum_le_univ_sum_of_nonneg fun v ↦ by positivity
      _ = (∑ v : V, (G.degree v : ℝ)) / 10 ^ 4 := by
          rw [← Finset.sum_div]; simp_rw [G.card_neighborFinset_eq_degree]
      _ ≤ (6 * (Fintype.card V : ℝ)) / 10 ^ 4 := by
          gcongr
          have : ∑ v : V, G.degree v ≤ 6 * Fintype.card V :=
            (G.sum_degrees_eq_twice_card_edges ▸
              two_mul_edgeFinset_card_le_six_mul_sub_twelve G hpl hn3).trans (by omega)
          exact_mod_cast this
      _ = (6 / 10 ^ 4 : ℝ) * (Fintype.card V : ℝ) := by ring
  have hMM_bound :
      ∑ v ∈ G.neighborFinset u' ∩ M, ∑ w ∈ G.neighborFinset v ∩ M, x w ≤ 6 * (M.card : ℝ) := by
    have hsub1 :
        ∑ v ∈ G.neighborFinset u' ∩ M, ∑ w ∈ G.neighborFinset v ∩ M, x w ≤
          ∑ v ∈ M, ((G.neighborFinset v ∩ M).card : ℝ) := by
      refine (Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun w _ ↦ hx_le w).trans ?_
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun v ↦ ((G.neighborFinset v ∩ M).card : ℝ))
        (Finset.inter_subset_right : G.neighborFinset u' ∩ M ⊆ M) fun _ _ _ ↦ by positivity
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hsub
    have hnat_MM := sum_degree_induce_le_six_mul_card hpl M
    have hreal_MM : (∑ v ∈ M, ((G.neighborFinset v ∩ M).card : ℝ)) ≤ 6 * (M.card : ℝ) := by
      exact_mod_cast hnat_MM
    exact hsub1.trans hreal_MM
  let B := ((G.neighborFinset u' \ M).card : ℝ)
  let A := ∑ v ∈ G.neighborFinset u' \ M, (((G.neighborFinset v ∩ M).erase u').card : ℝ)
  have hNu'_compl :
      ∑ v ∈ G.neighborFinset u' \ M, ∑ w ∈ G.neighborFinset v ∩ M, x w ≤ B + A * x u'' := by
    have hpt : ∀ v ∈ G.neighborFinset u' \ M,
        ∑ w ∈ G.neighborFinset v ∩ M, x w ≤
          1 + (((G.neighborFinset v ∩ M).erase u').card : ℝ) * x u'' := by
      intro v hv
      have hu'_mem : u' ∈ G.neighborFinset v ∩ M := by
        refine Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u').mpr
          ((G.mem_neighborFinset u' v).mp (Finset.mem_sdiff.mp hv).1).symm, ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hx_u']; norm_num⟩
      rw [← Finset.add_sum_erase _ _ hu'_mem, hx_u']
      gcongr
      calc ∑ w ∈ (G.neighborFinset v ∩ M).erase u', x w
          ≤ ∑ _w ∈ (G.neighborFinset v ∩ M).erase u', x u'' :=
            Finset.sum_le_sum fun w hw ↦ hu''_top w (Finset.ne_of_mem_erase hw)
        _ = (((G.neighborFinset v ∩ M).erase u').card : ℝ) * x u'' := by
            rw [Finset.sum_const, nsmul_eq_mul]
    calc ∑ v ∈ G.neighborFinset u' \ M, ∑ w ∈ G.neighborFinset v ∩ M, x w
        ≤ ∑ v ∈ G.neighborFinset u' \ M,
            (1 + (((G.neighborFinset v ∩ M).erase u').card : ℝ) * x u'') := Finset.sum_le_sum hpt
      _ = B + A * x u'' := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_mul]
  have hBA_nat :
      (G.neighborFinset u' \ M).card +
        ∑ v ∈ G.neighborFinset u' \ M, ((G.neighborFinset v ∩ M).erase u').card ≤
          2 * Fintype.card V - 4 := by
    let Mc := Finset.univ \ M
    have hsub_u' : G.neighborFinset u' \ M ⊆ Mc := fun z hz ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hz).2⟩
    have hle_mc :
        (G.neighborFinset u' \ M).card +
          ∑ v ∈ G.neighborFinset u' \ M, ((G.neighborFinset v ∩ M).erase u').card ≤
            ∑ v ∈ Mc, (G.neighborFinset v \ Mc).card := by
      have hcard_one : ∀ v ∈ G.neighborFinset u' \ M,
          1 + ((G.neighborFinset v ∩ M).erase u').card ≤ (G.neighborFinset v \ Mc).card := by
        intro v hv
        have hu'v : u' ∈ G.neighborFinset v \ Mc := by
          refine Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v u').mpr
            ((G.mem_neighborFinset u' v).mp (Finset.mem_sdiff.mp hv).1).symm, ?_⟩
          simp [Mc, M, hx_u']; norm_num
        have hsub_er : (G.neighborFinset v ∩ M).erase u' ⊆ (G.neighborFinset v \ Mc).erase u' := by
          intro w hw
          refine Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hw, Finset.mem_sdiff.mpr
            ⟨(Finset.mem_inter.mp (Finset.mem_of_mem_erase hw)).1, fun hwMc ↦
              (Finset.mem_sdiff.mp hwMc).2 (Finset.mem_inter.mp (Finset.mem_of_mem_erase hw)).2⟩⟩
        have hlen := Nat.add_le_add_left (Finset.card_le_card hsub_er) 1
        have her := Finset.card_erase_add_one hu'v
        omega
      calc (G.neighborFinset u' \ M).card +
            ∑ v ∈ G.neighborFinset u' \ M, ((G.neighborFinset v ∩ M).erase u').card
          = ∑ v ∈ G.neighborFinset u' \ M, (1 + ((G.neighborFinset v ∩ M).erase u').card) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ v ∈ G.neighborFinset u' \ M, (G.neighborFinset v \ Mc).card :=
              Finset.sum_le_sum hcard_one
        _ ≤ ∑ v ∈ Mc, (G.neighborFinset v \ Mc).card :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_u' fun _ _ _ ↦ Nat.zero_le _
    have hMc_euler := sum_sdiff_card_le_two_mul_card_sub_four hpl Mc hn3
    omega
  have hBA_real : B + A ≤ 2 * (Fintype.card V : ℝ) - 4 := by
    have hnat4 : (G.neighborFinset u' \ M).card +
        ∑ v ∈ G.neighborFinset u' \ M, ((G.neighborFinset v ∩ M).erase u').card + 4 ≤
          2 * Fintype.card V := by omega
    have hreal4 : (B + A) + 4 ≤ 2 * (Fintype.card V : ℝ) := by
      dsimp only [B, A]; exact_mod_cast hnat4
    linarith
  have hB_le : B ≤ (Fintype.card V : ℝ) := by
    dsimp only [B]; exact_mod_cast (Finset.card_le_univ (G.neighborFinset u' \ M))
  have hxu''_le1 : x u'' ≤ 1 := hx_le u''
  have hxu''_nn : 0 ≤ x u'' := (hx_pos u'').le
  have hBA_comb : B + A * x u'' ≤ (Fintype.card V : ℝ) + ((Fintype.card V : ℝ) - 4) * x u'' := by
    have hmul1 : (B + A) * x u'' ≤ (2 * (Fintype.card V : ℝ) - 4) * x u'' :=
      mul_le_mul_of_nonneg_right hBA_real hxu''_nn
    have hmul2 : B * (1 - x u'') ≤ (Fintype.card V : ℝ) * (1 - x u'') :=
      mul_le_mul_of_nonneg_right hB_le (sub_nonneg.mpr hxu''_le1)
    linarith [show B + A * x u'' = (B + A) * x u'' + B * (1 - x u'') by ring]
  have hM_real : 6 * (M.card : ℝ) ≤ (6 / 10 ^ 4 : ℝ) * (Fintype.card V : ℝ) := by
    have hM' : (10 ^ 4 * M.card : ℝ) ≤ (Fintype.card V : ℝ) := by
      change 10 ^ 4 * M.card ≤ Fintype.card V at hM_card
      exact_mod_cast hM_card
    linarith
  have hn_real : (10 ^ 4 : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (by omega : 10 ^ 4 ≤ Fintype.card V)
  nlinarith

/-- **Claim 3** of Lemma `\label{spanning}`: every vertex `u ∉ {u', u''}` satisfies
`x u ≤ 3 / 100`. -/
theorem claim3_off_pair_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar) (hn : 18 * 10 ^ 16 ≤ Fintype.card V)
    {x : V → ℝ} {u' u'' : V} (hu : u' ≠ u'')
    (hdeg_M : ∀ v : V, (1 / 10 ^ 4 : ℝ) ≤ x v →
      (x v - 8 / 10 ^ 4 : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ))
    (hx_u' : x u' = 1) (hx_u'' : (997 / 1000 : ℝ) ≤ x u'') :
    ∀ u : V, u ≠ u' → u ≠ u'' → x u ≤ (3 / 100 : ℝ) := by
  classical
  intro u hu' hu''
  by_contra hgt
  push Not at hgt
  let T : Finset V := {u', u'', u}
  have hT_euler := sum_sdiff_card_le_two_mul_card_sub_four hpl T (by omega)
  have hdeg_T : G.degree u' + G.degree u'' + G.degree u ≤ 2 * Fintype.card V + 2 := by
    have hsum_eq : G.degree u' + G.degree u'' + G.degree u =
        ∑ v ∈ T, ((G.neighborFinset v ∩ T).card + (G.neighborFinset v \ T).card) := by
      have hu'_n : u' ∉ ({u'', u} : Finset V) := by simp [hu, hu'.symm]
      have hu''_n : u'' ∉ ({u} : Finset V) := by simp [hu''.symm]
      simp only [T, Finset.sum_insert hu'_n, Finset.sum_insert hu''_n, Finset.sum_singleton]
      simp_rw [Finset.card_inter_add_card_sdiff, G.card_neighborFinset_eq_degree]
      omega
    have hT_in : ∀ v ∈ T, (G.neighborFinset v ∩ T).card ≤ 2 := fun v hv ↦ by
      have hsub : G.neighborFinset v ∩ T ⊆ T.erase v := fun w hw ↦ by
        rcases Finset.mem_inter.mp hw with ⟨hwN, hwT⟩
        exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hwN).ne.symm, hwT⟩
      have hcard3 : T.card = 3 := by
        have h1 : u' ∉ ({u'', u} : Finset V) := by simp [hu, hu'.symm]
        have h2 : u'' ∉ ({u} : Finset V) := by simp [hu''.symm]
        simp [T, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2]
      calc (G.neighborFinset v ∩ T).card ≤ (T.erase v).card := Finset.card_le_card hsub
        _ = 2 := by rw [Finset.card_erase_of_mem hv, hcard3]
    have hT_in_sum : ∑ v ∈ T, (G.neighborFinset v ∩ T).card ≤ 6 := by
      have hcard3 : T.card = 3 := by
        have h1 : u' ∉ ({u'', u} : Finset V) := by simp [hu, hu'.symm]
        have h2 : u'' ∉ ({u} : Finset V) := by simp [hu''.symm]
        simp [T, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2]
      calc ∑ v ∈ T, (G.neighborFinset v ∩ T).card ≤ ∑ _v ∈ T, 2 := Finset.sum_le_sum hT_in
        _ = 6 := by rw [Finset.sum_const, hcard3]; norm_num
    rw [hsum_eq, Finset.sum_add_distrib]
    omega
  have hd1 := hdeg_M u' (by rw [hx_u']; norm_num)
  have hd2 := hdeg_M u'' (by linarith)
  have hd3 := hdeg_M u (by linarith)
  have hdeg_real : (G.degree u' : ℝ) + (G.degree u'' : ℝ) + (G.degree u : ℝ) ≤
      2 * (Fintype.card V : ℝ) + 2 := by exact_mod_cast hdeg_T
  have hn_real : (1000 : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (by omega : 1000 ≤ Fintype.card V)
  nlinarith

/-- **Claim 4** of Lemma `\label{spanning}`: every vertex `u ∉ {u', u''}` satisfies
`1 / graphSpectralRadius G ≤ x u`. -/
theorem claim4_off_pair_ge_inv_rho {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 5 ≤ ℓ) (hG : G ∈ spex (cycleFreePlanarFamily V ℓ))
    {x : V → ℝ} {u' u'' : V} (hx_pos : ∀ v, 0 < x v) (hx_u' : x u' = 1)
    (hx_eig : ∀ u, graphSpectralRadius G * x u = ∑ v ∈ G.neighborFinset u, x v) :
    ∀ u : V, u ≠ u' → u ≠ u'' → 1 / graphSpectralRadius G ≤ x u := by
  intro u hu' _
  classical
  have hG_mem := (mem_spex_iff.mp hG)
  have hG_cfp : IsCycleFreePlanar ℓ G := mem_cycleFreePlanarFamily_iff.mp hG_mem.1
  by_contra hlt
  push Not at hlt
  have hρ_pos : 0 < graphSpectralRadius G := by
    have := div_pos zero_lt_one (lt_of_le_of_lt (hx_pos u).le hlt)
    by_contra! hle
    have hdiv_le : 1 / graphSpectralRadius G ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hle
    linarith [hx_pos u]
  have hsum_lt : ∑ v ∈ G.neighborFinset u, x v < x u' := by
    rw [← hx_eig u, hx_u']
    exact (lt_div_iff₀' hρ_pos).mp hlt
  let G₁ := reattachLeafGraph G u u'
  have hG₁_mem : G₁ ∈ cycleFreePlanarFamily V ℓ :=
    mem_cycleFreePlanarFamily_iff.mpr (reattachLeaf_isCycleFreePlanar (by omega) hu' hG_cfp)
  have hρ_le := hG_mem.2 G₁ hG₁_mem
  have hx_ne : x ≠ 0 := fun h0 ↦ by have := hx_pos u; rw [h0] at this; exact lt_irrefl _ this
  have hquad_gt : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) < x ⬝ᵥ (G₁.adjMatrix ℝ *ᵥ x) := by
    have hdiff_eq : x ⬝ᵥ (G₁.adjMatrix ℝ *ᵥ x) - x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
        2 * x u * (x u' - ∑ v ∈ G.neighborFinset u, x v) := by
      simp only [dotProduct, Matrix.mulVec, adjMatrix_apply]
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ a : V,
          (x a * ∑ b : V, (if G₁.Adj a b then (1 : ℝ) else 0) * x b -
            x a * ∑ b : V, (if G.Adj a b then (1 : ℝ) else 0) * x b) =
          if a = u then x u * (x u' - ∑ v ∈ G.neighborFinset u, x v)
          else (if a = u' then x u' * x u else 0) -
            (if a ∈ G.neighborFinset u then x a * x u else 0) := by
        intro a
        by_cases ha : a = u
        · rw [ha]
          simp only [ite_true, ← mul_sub]
          congr 1
          have hG1_u : ∀ b : V, (if G₁.Adj u b then (1 : ℝ) else 0) * x b =
              if b = u' then x u' else 0 := fun b ↦ by
            by_cases hb : b = u'
            · rw [hb]
              have h1 : G₁.Adj u u' := (reattachLeafGraph_adj).mpr (Or.inr ⟨hu', Or.inl ⟨rfl, rfl⟩⟩)
              simp [h1]
            · have h1 : ¬ G₁.Adj u b := fun h ↦ by
                rcases (reattachLeafGraph_adj).mp h with ⟨_, hnu, _⟩ | ⟨_, ⟨_, hbu'⟩ | ⟨huu', _⟩⟩
                · exact hnu rfl
                · exact hb hbu'
                · exact hu' huu'
              simp [h1, hb]
          have hG_u : ∑ b : V, (if G.Adj u b then (1 : ℝ) else 0) * x b =
              ∑ v ∈ G.neighborFinset u, x v := by
            have heq : (∑ b : V, (if G.Adj u b then (1 : ℝ) else 0) * x b) =
                ∑ b : V, if b ∈ G.neighborFinset u then x b else 0 :=
              Finset.sum_congr rfl fun b _ ↦ by
                by_cases h : G.Adj u b
                · have hm : b ∈ G.neighborFinset u := (G.mem_neighborFinset u b).mpr h
                  simp [h, hm]
                · have hm : b ∉ G.neighborFinset u := fun h' ↦ h ((G.mem_neighborFinset u b).mp h')
                  simp [h, hm]
            rw [heq, Finset.sum_ite_mem, Finset.univ_inter]
          simp_rw [hG1_u, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hG_u]
        · simp only [ha, ite_false]
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          have hother : ∀ b : V,
              ((if G₁.Adj a b then (1 : ℝ) else 0) * x b -
                (if G.Adj a b then (1 : ℝ) else 0) * x b) =
              if b = u then (if a = u' then x u else 0) -
                (if a ∈ G.neighborFinset u then x u else 0)
              else 0 := fun b ↦ by
            by_cases hb : b = u
            · have h1 : G₁.Adj a u ↔ a = u' := by
                rw [reattachLeafGraph_adj]
                constructor
                · rintro (⟨_, _, hnu⟩ | ⟨_, ⟨rfl, _⟩ | ⟨hau', _⟩⟩)
                  · exact absurd rfl hnu
                  · exact absurd rfl ha
                  · exact hau'
                · rintro rfl; exact Or.inr ⟨hu'.symm, Or.inr ⟨rfl, rfl⟩⟩
              have h2 : a ∈ G.neighborFinset u ↔ G.Adj a u := by
                rw [G.mem_neighborFinset, adj_comm]
              rw [hb]
              by_cases hau : a = u' <;> by_cases hadj : G.Adj a u
              · have h1a : G₁.Adj u' u := hau ▸ h1.mpr hau
                have h2a : G.Adj u' u := hau ▸ hadj
                have hau' : u' ∈ G.neighborFinset u := (G.mem_neighborFinset u u').mpr h2a.symm
                rw [hau]; simp [h1a, h2a, hau']
              · have h1a : G₁.Adj u' u := hau ▸ h1.mpr hau
                have h2a : ¬ G.Adj u' u := fun h ↦ hadj (hau ▸ h)
                have hau' : u' ∉ G.neighborFinset u := fun h ↦
                  h2a ((G.mem_neighborFinset u u').mp h).symm
                rw [hau]; simp [h1a, h2a, hau']
              · have h1a : ¬ G₁.Adj a u := fun h ↦ hau (h1.mp h)
                have h2a : a ∈ G.neighborFinset u := h2.mpr hadj
                simp [h1a, hadj, hau, h2a]
              · have h1a : ¬ G₁.Adj a u := fun h ↦ hau (h1.mp h)
                have h2a : a ∉ G.neighborFinset u := fun h ↦ hadj (h2.mp h)
                simp [h1a, hadj, hau, h2a]
            · have heqv : G₁.Adj a b ↔ G.Adj a b := by
                rw [reattachLeafGraph_adj]
                constructor
                · rintro (⟨h1, _⟩ | ⟨_, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩)
                  · exact h1
                  · exact absurd rfl ha
                  · exact absurd rfl hb
                · exact fun h ↦ Or.inl ⟨h, ha, hb⟩
              by_cases hGadj : G.Adj a b <;> simp [heqv, hGadj, hb]
          simp_rw [hother, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          by_cases hau : a = u' <;> by_cases hadj : a ∈ G.neighborFinset u
          · rw [hau]
            have hadj' : u' ∈ G.neighborFinset u := hau ▸ hadj
            simp [hadj']
          · rw [hau]
            have hadj' : u' ∉ G.neighborFinset u := hau ▸ hadj
            simp [hadj']
          · simp [hau, hadj]
          · simp [hau, hadj]
      rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_ite]
      simp only [Finset.sum_filter, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hcol : ∑ a : V, (if ¬a = u then
          (if a = u' then x u' * x u else 0) -
            (if a ∈ G.neighborFinset u then x a * x u else 0) else 0) =
          x u * (x u' - ∑ v ∈ G.neighborFinset u, x v) := by
        have hpt : ∀ a : V, (if ¬a = u then
            (if a = u' then x u' * x u else 0) -
              (if a ∈ G.neighborFinset u then x a * x u else 0) else 0) =
            (if a = u' then x u' * x u else 0) -
              (if a ∈ G.neighborFinset u then x a * x u else 0) := fun a ↦ by
          by_cases ha : a = u
          · have ha_not : u ∉ G.neighborFinset u := G.notMem_neighborFinset_self u
            rw [ha]
            simp [hu', ha_not]
          · simp [ha]
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul]
        ring
      rw [hcol]
      ring
    have hpos_prod : 0 < 2 * x u * (x u' - ∑ v ∈ G.neighborFinset u, x v) :=
      mul_pos (mul_pos two_pos (hx_pos u)) (sub_pos.mpr hsum_lt)
    linarith
  have hG_dot : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = graphSpectralRadius G * (x ⬝ᵥ x) := by
    have heig_vec : G.adjMatrix ℝ *ᵥ x = graphSpectralRadius G • x := by
      ext v; simpa using (hx_eig v).symm
    rw [heig_vec, dotProduct_smul, smul_eq_mul]
  have hG₁_dot : x ⬝ᵥ (G₁.adjMatrix ℝ *ᵥ x) ≤ graphSpectralRadius G₁ * (x ⬝ᵥ x) := by
    rw [graphSpectralRadius_eq_adjSpectralRadius G₁]
    exact G₁.adjSpectralRadius_dotProduct_mulVec_le x
  have hxx_pos : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx_ne
  have hlt_ρ : graphSpectralRadius G < graphSpectralRadius G₁ := by nlinarith
  linarith

end ClaimsOneToFour

end Papers.arxiv_2601_00621
