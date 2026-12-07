module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Wu, S. Lu, X. Dong, "A sharp upper bound
   on the number of spanning forests of regular graphs", arXiv:2610.05722v1,
   https://arxiv.org/abs/2610.05722v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05722.SpanningForest
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Chaiken's Principal-Minor Theorem and the Weighted Matrix-Forest Theorem

This module bridges `SimpleGraph.weightedLapMatrix` with Mathlib's `SimpleGraph.lapMatrix` and
`SimpleGraph.adjMatrix`, and proves both Chaiken's principal-minor matrix-tree theorem and the
weighted matrix-forest theorem via polynomial coefficient extraction on Kirchhoff's weighted
matrix-tree theorem (`SimpleGraph.det_groundedLapMatrix_eq_sum_spanningTree`, `arXiv:2610.05722`).

## Main declarations

- **Laplacian bridges**: `Papers.«arxiv-2610.05722».weightedLapMatrix_one_eq_lapMatrix`,
  `Papers.«arxiv-2610.05722».lapMatrix_add_diagonal_deg_sub`,
  `Papers.«arxiv-2610.05722».submatrix_x_smul_one_sub_adjMatrix`.
- **Matrix-forest & principal-minor theorems**:
  `Papers.«arxiv-2610.05722».det_lapMatrix_add_diagonal_submatrix_eq_ring`,
  `Papers.«arxiv-2610.05722».det_lapMatrix_add_diagonal_submatrix_eq`,
  `Papers.«arxiv-2610.05722».det_lapMatrix_submatrix_eq_card_spanningForest_ring`,
  `Papers.«arxiv-2610.05722».det_lapMatrix_submatrix_eq_card_spanningForest`.
- **Witnesses**: `Papers.«arxiv-2610.05722».witness_matrixForest_fin_three`,
  `Papers.«arxiv-2610.05722».witness_matrixForest_cycle_fin_four`.

## Source correspondence

Corresponds to `arXiv:2610.05722`
(`A_sharp_upper_bound_on_the_number_of_spanning_forests_of_regular_graphs.tex`,
`arXiv:2610.05722`):
- **Section 2, `\label{lem:10}` (lines 198–211)**:
  `Papers.«arxiv-2610.05722».det_lapMatrix_submatrix_eq_card_spanningForest` and `_ring`.
- **Section 2, `\label{lem:11}` (lines 218–354)**:
  `Papers.«arxiv-2610.05722».det_lapMatrix_add_diagonal_submatrix_eq` and `_ring`.

-/

public section

namespace Papers.arxiv_2610_05722

open Matrix
open SimpleGraph
open scoped BigOperators
open scoped _root_.Papers.arxiv_2610_05722

/-! ### 1. Bridges Between `weightedLapMatrix`, `lapMatrix`, and `adjMatrix` -/

section LaplacianBridges

/-- The unit-weight `weightedLapMatrix` coincides with Mathlib's `lapMatrix`. -/
theorem weightedLapMatrix_one_eq_lapMatrix {V R : Type*} [Fintype V] [DecidableEq V]
    [Ring R] (G : SimpleGraph V) [DecidableRel G.Adj] :
    weightedLapMatrix G (fun _ _ ↦ (1 : R)) = G.lapMatrix R := by
  ext i j; by_cases hij : i = j
  · subst hij; rw [weightedLapMatrix_apply_same, lapMatrix, Matrix.sub_apply, degMatrix,
      Matrix.diagonal_apply_eq, adjMatrix_apply, ite_eq_right_iff.mpr (fun h ↦
        absurd h (G.loopless.irrefl i)), sub_zero, G.degree_eq_sum_if_adj]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [adj_comm]
  · rw [weightedLapMatrix_apply_of_ne G _ hij, lapMatrix, Matrix.sub_apply, degMatrix,
      Matrix.diagonal_apply_ne _ hij, zero_sub, adjMatrix_apply]
    split_ifs <;> simp

/-- Adding `diagonal (fun i ↦ x - G.degree i)` to `G.lapMatrix ℝ` produces
`x • 1 - G.adjMatrix ℝ`. -/
theorem lapMatrix_add_diagonal_deg_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℝ) :
    G.lapMatrix ℝ + Matrix.diagonal (fun i ↦ x - (G.degree i : ℝ)) =
      x • (1 : Matrix V V ℝ) - G.adjMatrix ℝ := by
  ext i j; by_cases hij : i = j <;> simp [lapMatrix, degMatrix, hij]

/-- Deleting vertices `R` from `x • 1 - G.adjMatrix ℝ` gives
`x • 1 - (G.induce {v | v ∉ R}).adjMatrix ℝ`. -/
theorem submatrix_x_smul_one_sub_adjMatrix {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℝ) (R : Finset V) :
    (x • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).submatrix
        (Subtype.val : {v : V // v ∉ R} → V) Subtype.val =
      x • (1 : Matrix {v : V // v ∉ R} {v : V // v ∉ R} ℝ) -
        (G.induce {v : V | v ∉ R}).adjMatrix ℝ := by
  ext ⟨i, hi⟩ ⟨j, hj⟩; by_cases hij : i = j
  · subst hij; simp [Matrix.submatrix_apply]
  · have hne : (⟨i, hi⟩ : {v : V // v ∉ R}) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Subtype.val h)
    simp [Matrix.submatrix_apply, hij, hne, adjMatrix_apply]

end LaplacianBridges

/-! ### 2. Private Polynomial Extraction and Cone-Tree Bijection Helpers -/

section MatrixForestCore

private lemma coeff_prod_X_add_C_card {V α : Type*} [CommRing α] (S : Finset V) (a : V → α) :
    (∏ i ∈ S, (Polynomial.X + Polynomial.C (a i))).coeff S.card = 1 ∧
      ∀ k : ℕ, S.card < k → (∏ i ∈ S, (Polynomial.X + Polynomial.C (a i))).coeff k = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun k hk ↦ ?_⟩; rw [Finset.card_empty] at hk
    simp [Polynomial.coeff_one, hk.ne']
  | @insert x s hx ih =>
    have hcoeff : ∀ n, (∏ i ∈ insert x s, (Polynomial.X + Polynomial.C (a i))).coeff (n + 1) =
        (∏ i ∈ s, (Polynomial.X + Polynomial.C (a i))).coeff n +
          a x * (∏ i ∈ s, (Polynomial.X + Polynomial.C (a i))).coeff (n + 1) := fun n ↦ by
      rw [Finset.prod_insert hx, add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul,
        Polynomial.coeff_C_mul]
    rw [Finset.card_insert_of_notMem hx]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [hcoeff s.card, ih.1, ih.2 _ (Nat.lt_succ_self s.card), mul_zero, add_zero]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [hcoeff m, ih.2 m (by omega), ih.2 (m + 1) (by omega), mul_zero, add_zero]

private lemma lapMatrix_map_C {V α : Type*} [Fintype V] [DecidableEq V] [CommRing α]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapMatrix (Polynomial α) = (G.lapMatrix α).map Polynomial.C := by
  ext i j; by_cases hij : i = j <;> simp [lapMatrix, degMatrix, hij, adjMatrix_apply]

private lemma det_lapMatrix_add_diagonal_submatrix_eq_coneRoots
    {V α : Type*} [Fintype V] [DecidableEq V] [CommRing α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → α) (R : Finset V) :
    ((G.lapMatrix α + Matrix.diagonal c).submatrix
        (Subtype.val : {v : V // v ∉ R} → V) Subtype.val).det =
      ∑ T ∈ Finset.univ.filter (fun T : (coneGraph G).SpanningTree ↦ R ⊆ coneRoots T),
        ∏ i ∈ coneRoots T \ R, c i := by
  classical
  let d : V → Polynomial α := fun i ↦ if i ∈ R then Polynomial.X else Polynomial.C (c i)
  let M : Matrix V V (Polynomial α) := groundedLapMatrix G (fun _ _ ↦ (1 : Polynomial α)) d
  let L : Matrix V V α := G.lapMatrix α; let A : Matrix V V α := L + Matrix.diagonal c
  have hM_eq : M = L.map Polynomial.C + Matrix.diagonal d := by
    dsimp only [M, L]
    rw [groundedLapMatrix_def, weightedLapMatrix_one_eq_lapMatrix, lapMatrix_map_C]
  have hdet_poly : M.det.coeff R.card =
      (A.submatrix (Subtype.val : {v : V // v ∉ R} → V) Subtype.val).det := by
    rw [Matrix.det_apply', Polynomial.finsetSum_coeff]
    have hterm : ∀ σ : Equiv.Perm V,
        (((Equiv.Perm.sign σ : ℤ) : Polynomial α) * ∏ i : V, M (σ i) i).coeff R.card =
          if ∀ i ∈ R, σ i = i then ((Equiv.Perm.sign σ : ℤ) : α) *
            ∏ i ∈ Finset.univ.filter (fun i : V ↦ i ∉ R), A (σ i) i else 0 := fun σ ↦ by
      rw [show ((Equiv.Perm.sign σ : ℤ) : Polynomial α) =
          Polynomial.C ((Equiv.Perm.sign σ : ℤ) : α) by simp, Polynomial.coeff_C_mul]
      let S : Finset V := R.filter fun i ↦ σ i = i
      have hprod : (∏ i : V, M (σ i) i) = (∏ i ∈ S, (Polynomial.X + Polynomial.C (L i i))) *
          Polynomial.C (∏ i ∈ Finset.univ \ S, A (σ i) i) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm, map_prod]
        refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi ↦ ?_)
          (Finset.prod_congr rfl fun i hi ↦ ?_)
        · obtain ⟨hiR, hσi⟩ := Finset.mem_filter.mp hi
          rw [hσi, hM_eq, Matrix.add_apply, Matrix.map_apply, Matrix.diagonal_apply_eq]
          simp [d, hiR, L, add_comm]
        · rw [hM_eq, Matrix.add_apply, Matrix.map_apply]
          by_cases hσi : σ i = i
          · rw [hσi, Matrix.diagonal_apply_eq]; simp [d, show i ∉ R from fun hiR ↦
              (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hiR, hσi⟩), A, L]
          · rw [Matrix.diagonal_apply_ne d hσi, add_zero]
            simp [A, L, Matrix.diagonal_apply_ne c hσi]
      rw [hprod, Polynomial.coeff_mul_C]
      by_cases hfix : ∀ i ∈ R, σ i = i
      · have hSeq : S = R := Finset.filter_eq_self.mpr hfix
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hfix h),
          show Finset.univ \ S = Finset.univ.filter (fun i : V ↦ i ∉ R) by ext i; simp [hSeq],
          hSeq, (coeff_prod_X_add_C_card R (fun i ↦ L i i)).1, one_mul]
      · have hlt : S.card < R.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun heq ↦ hfix fun i hi ↦
            (Finset.mem_filter.mp (heq.symm ▸ hi : i ∈ S)).2⟩)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfix),
          (coeff_prod_X_add_C_card S (fun i ↦ L i i)).2 R.card hlt, zero_mul, mul_zero]
    simp_rw [hterm, ← Finset.sum_filter, Matrix.det_apply']; symm
    refine Finset.sum_bij (fun τ _ ↦ Equiv.Perm.ofSubtype τ) (fun τ _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun i hiR ↦ Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simp [hiR])⟩)
      (fun _ _ _ _ h ↦ by
        ext ⟨v, hv⟩
        simpa [Equiv.Perm.ofSubtype_apply_of_mem, hv] using congrFun (congrArg DFunLike.coe h) v)
      (fun σ hσ ↦ by
        have hfix : ∀ i ∈ R, σ i = i := (Finset.mem_filter.mp hσ).2
        refine ⟨σ.subtypePerm (fun v ↦ ⟨fun hσv hv ↦ hσv ((hfix v hv).symm ▸ hv),
          fun hv hσv ↦ hv (σ.injective ((hfix (σ v) hσv).trans rfl) ▸ hσv)⟩),
          Finset.mem_univ _, ?_⟩
        ext v; by_cases hv : v ∈ R
        · simp [Equiv.Perm.ofSubtype_apply_of_not_mem, hv, hfix v hv]
        · simp [Equiv.Perm.ofSubtype_apply_of_mem, hv])
      (fun τ _ ↦ by
        rw [Equiv.Perm.sign_ofSubtype]; congr 1
        rw [Finset.prod_subtype (p := fun i : V ↦ i ∉ R) (Finset.univ.filter (· ∉ R)) (by simp)]
        exact Finset.prod_congr rfl fun v _ ↦ by simp [Equiv.Perm.ofSubtype_apply_of_mem, v.2, A])
  have hkirch := congrArg (fun p : Polynomial α ↦ p.coeff R.card)
    (det_groundedLapMatrix_eq_sum_spanningTree G (w := fun _ _ ↦ (1 : Polynomial α))
      (fun _ _ ↦ rfl) d)
  change M.det.coeff R.card = _ at hkirch
  rw [hdet_poly, Polynomial.finsetSum_coeff] at hkirch; rw [hkirch, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have h1 : (∏ i ∈ (coneRoots T).filter (· ∈ R), d i) =
      Polynomial.X ^ (coneRoots T ∩ R).card := by
    rw [Finset.filter_mem_eq_inter, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_inter.mp hi).2 h
  have h2 : (∏ i ∈ (coneRoots T).filter (· ∉ R), d i) =
      Polynomial.C (∏ i ∈ coneRoots T \ R, c i) := by
    rw [show (coneRoots T).filter (· ∉ R) = coneRoots T \ R by ext; simp, map_prod]
    exact Finset.prod_congr rfl fun i hi ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_sdiff.mp hi).2
  rw [Finset.prod_eq_one (fun e _ ↦ by simp [sym2Weight_def]), one_mul,
    ← Finset.prod_filter_mul_prod_filter_not (coneRoots T) (· ∈ R), h1, h2,
    Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
  have hiff : (coneRoots T ∩ R).card = R.card ↔ R ⊆ coneRoots T := ⟨fun hc ↦
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_right hc.ge) ▸ Finset.inter_subset_left,
    fun hs ↦ by rw [Finset.inter_eq_right.mpr hs]⟩
  by_cases hsub : R ⊆ coneRoots T
  · simp only [hsub, (hiff.mpr hsub).symm, ↓reduceIte, one_mul]
  · simp only [hsub, show R.card ≠ (coneRoots T ∩ R).card from fun h ↦ hsub (hiff.mp h.symm),
      ↓reduceIte, zero_mul]

section ConeEquiv

variable {V : Type*} {G : SimpleGraph V}

private def coneExtendGraph (F : SimpleGraph V) (U : Finset V) : SimpleGraph (Option V) where
  Adj u v := match u, v with
    | none, none => False | none, some y => y ∈ U | some y, none => y ∈ U
    | some a, some b => F.Adj a b
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun u ↦ by cases u with | none => exact id | some a => exact F.loopless.irrefl a⟩
private lemma coneExtendGraph_le (F : SpanningForest G) (U : Finset V) :
    coneExtendGraph F.toSimpleGraph U ≤ coneGraph G := fun u v huv ↦ by
  cases u <;> cases v <;> first | exact huv | exact trivial | exact F.le huv
private lemma edgeFinset_coneExtendGraph [Fintype V] [DecidableEq V] (F : SpanningForest G)
    (U : Finset V) [DecidableRel (coneExtendGraph F.toSimpleGraph U).Adj] :
    (coneExtendGraph F.toSimpleGraph U).edgeFinset =
      F.edgeFinsetClassical.image (Sym2.map Option.some) ∪
        U.image (fun i : V ↦ s(some i, (none : Option V))) := by
  ext e; induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_union, Finset.mem_image,
      SpanningForest.mem_edgeFinsetClassical]
    cases u <;> cases v
    · refine ⟨fun h ↦ False.elim h, ?_⟩; rintro (⟨e', _, heq⟩ | ⟨_, _, heq⟩)
      · induction e' using Sym2.ind with | _ a b =>
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    · refine ⟨fun hy ↦ Or.inr ⟨_, hy, Sym2.eq_swap⟩, ?_⟩; rintro (⟨e', _, heq⟩ | ⟨_, hi, heq⟩)
      · induction e' using Sym2.ind with | _ a b =>
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [cases h1; cases h2]
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · cases h1
        · exact (Option.some.inj h1) ▸ hi
    · refine ⟨fun hx ↦ Or.inr ⟨_, hx, rfl⟩, ?_⟩; rintro (⟨e', _, heq⟩ | ⟨_, hi, heq⟩)
      · induction e' using Sym2.ind with | _ a b =>
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [cases h2; cases h1]
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (Option.some.inj h1) ▸ hi
        · cases h2
    · refine ⟨fun hab ↦ Or.inl ⟨s(_, _), hab, rfl⟩, ?_⟩; rintro (⟨e', he', heq⟩ | ⟨_, _, heq⟩)
      · induction e' using Sym2.ind with | _ x y =>
          simp only [Sym2.map_mk, Sym2.eq_iff, Option.some.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact he'; exact he'.symm]
      · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
private lemma isTree_coneExtendGraph [Fintype V] [DecidableEq V] (F : SpanningForest G)
    (U : Finset V) (hU : ∀ C : F.toSimpleGraph.ConnectedComponent,
      (U.filter fun v ↦ v ∈ F.componentFinset C).card = 1) :
    (coneExtendGraph F.toSimpleGraph U).IsTree := by
  classical
  let H := coneExtendGraph F.toSimpleGraph U
  have hreach : ∀ u : Option V, H.Reachable u none := fun u ↦ by
    cases u with
    | none => exact Reachable.rfl
    | some x =>
      let C := F.toSimpleGraph.connectedComponentMk x
      obtain ⟨r, hr⟩ := Finset.card_pos.mp (by rw [hU C]; decide)
      rw [Finset.mem_filter, F.mem_componentFinset] at hr
      exact ((ConnectedComponent.exact hr.2.symm).map ⟨Option.some, fun h ↦ h⟩).trans
        (Adj.reachable hr.1 : H.Reachable (some r) none)
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ (hreach u).trans (hreach v).symm⟩, ?_⟩
  have hU_card : U.card = Fintype.card F.toSimpleGraph.ConnectedComponent := by
    rw [show U = Finset.univ.biUnion (fun C : F.toSimpleGraph.ConnectedComponent ↦
        U.filter fun v ↦ v ∈ F.componentFinset C) from by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        F.mem_componentFinset]
      exact ⟨fun hv ↦ ⟨_, hv, rfl⟩, fun ⟨_, hv, _⟩ ↦ hv⟩,
      Finset.card_biUnion (fun C₁ _ C₂ _ hne ↦ (F.pairwise_disjoint_componentFinset hne).mono
        (fun _ hv ↦ (Finset.mem_filter.mp hv).2) (fun _ hv ↦ (Finset.mem_filter.mp hv).2)),
      Fintype.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun C _ ↦ hU C
  have hE_disj : Disjoint (F.edgeFinsetClassical.image (Sym2.map Option.some))
      (U.image (fun i : V ↦ s(some i, (none : Option V)))) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨e', _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
    induction e' using Sym2.ind with | _ a b =>
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  have hE_card : Nat.card H.edgeSet = F.edgeFinsetClassical.card + U.card := by
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card, edgeFinset_coneExtendGraph,
      Finset.card_union_of_disjoint hE_disj,
      Finset.card_image_of_injective _ (Sym2.map.injective (Option.some_injective V)),
      Finset.card_image_of_injective _ fun a b h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Option.some.inj h1; cases h1]]
  have hEuler := F.card_edgeFinsetClassical_add_card_connectedComponent
  rw [hE_card, hU_card, Nat.card_eq_fintype_card, Fintype.card_option]; omega

private lemma spanningTree_coneGraph_ext [Fintype V] {T₁ T₂ : (coneGraph G).SpanningTree}
    (hf : coneForest T₁ = coneForest T₂) (hr : coneRoots T₁ = coneRoots T₂) : T₁ = T₂ := by
  apply SpanningTree.ext; ext u v; cases u <;> cases v
  · exact ⟨fun h ↦ absurd h (T₁.toSimpleGraph.loopless.irrefl none),
      fun h ↦ absurd h (T₂.toSimpleGraph.loopless.irrefl none)⟩
  · rw [T₁.toSimpleGraph.adj_comm, T₂.toSimpleGraph.adj_comm, ← mem_coneRoots, ← mem_coneRoots,
      hr]
  · rw [← mem_coneRoots, ← mem_coneRoots, hr]
  · rw [← coneForest_adj T₁, ← coneForest_adj T₂, hf]

private def coneSpanningForest (T : (coneGraph G).SpanningTree) : SpanningForest G :=
  ⟨coneForest T, coneForest_le T, isAcyclic_coneForest T⟩
private lemma coneSpanningForest_toSimpleGraph (T : (coneGraph G).SpanningTree) :
    (coneSpanningForest T).toSimpleGraph = coneForest T := rfl
private lemma card_filter_coneRoots [Fintype V] [DecidableEq V] (T : (coneGraph G).SpanningTree)
    (C : (coneSpanningForest T).toSimpleGraph.ConnectedComponent) :
    ((coneRoots T).filter fun v ↦ v ∈ (coneSpanningForest T).componentFinset C).card = 1 := by
  obtain ⟨x, hx⟩ := (coneSpanningForest T).nonempty_componentFinset C
  rw [(coneSpanningForest T).mem_componentFinset] at hx
  obtain ⟨r, hr, huniq⟩ := existsUnique_mem_coneRoots_reachable T x
  have hfilt : (coneRoots T).filter (fun v ↦ v ∈ (coneSpanningForest T).componentFinset C) =
      {r} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_singleton,
      (coneSpanningForest T).mem_componentFinset]
    exact ⟨fun ⟨hvR, hvC⟩ ↦ huniq v ⟨hvR, ConnectedComponent.exact (hx.trans hvC.symm)⟩,
      fun h ↦ h ▸ ⟨hr.1, (ConnectedComponent.sound hr.2.symm).trans hx⟩⟩
  rw [hfilt, Finset.card_singleton]

variable [Fintype V] [DecidableEq V]

private noncomputable def disjointComponents (R : Finset V) (F : SpanningForest G) :
    Finset F.toSimpleGraph.ConnectedComponent :=
  Finset.univ.filter fun C ↦ Disjoint R (F.componentFinset C)
private noncomputable def forestChoiceSet (R : Finset V) (F : SpanningForest G)
    (q : ∀ C ∈ disjointComponents R F, V) : Finset V :=
  R ∪ (disjointComponents R F).attach.image (fun C ↦ q C.1 C.2)

private lemma card_filter_forestChoiceSet (R : Finset V) (F : SpanningForest G)
    (hF : ∀ C : F.toSimpleGraph.ConnectedComponent,
      (R.filter fun v ↦ v ∈ F.componentFinset C).card ≤ 1)
    (q : ∀ C ∈ disjointComponents R F, V)
    (hq : q ∈ (disjointComponents R F).pi (fun C ↦ F.componentFinset C))
    (C : F.toSimpleGraph.ConnectedComponent) :
    ((forestChoiceSet R F q).filter fun v ↦ v ∈ F.componentFinset C).card = 1 := by
  by_cases hC : C ∈ disjointComponents R F
  · have hfilt : (forestChoiceSet R F q).filter (fun v ↦ v ∈ F.componentFinset C) = {q C hC} := by
      ext v; simp only [forestChoiceSet, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_singleton]
      refine ⟨?_, fun h ↦ h ▸ ⟨Or.inr ⟨C, hC, rfl⟩, Finset.mem_pi.mp hq C hC⟩⟩
      rintro ⟨hvR | ⟨C', hC', rfl⟩, hvC⟩
      · exact absurd hvC (Finset.disjoint_left.mp (Finset.mem_filter.mp hC).2 hvR)
      · by_cases hEq : C' = C
        · subst hEq; rfl
        · exact absurd hvC (Finset.disjoint_left.mp
            (F.pairwise_disjoint_componentFinset hEq) (Finset.mem_pi.mp hq C' hC'))
    rw [hfilt, Finset.card_singleton]
  · obtain ⟨r₀, hr₀R, hr₀C⟩ := Finset.not_disjoint_iff.mp
      (fun h ↦ hC (Finset.mem_filter.mpr ⟨Finset.mem_univ C, h⟩))
    have hfilt : (forestChoiceSet R F q).filter (fun v ↦ v ∈ F.componentFinset C) =
        R.filter (fun v ↦ v ∈ F.componentFinset C) := by
      ext v; simp only [forestChoiceSet, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      refine ⟨?_, fun ⟨hvR, hvC⟩ ↦ ⟨Or.inl hvR, hvC⟩⟩
      rintro ⟨hvR | ⟨C', hC', rfl⟩, hvC⟩
      · exact ⟨hvR, hvC⟩
      · have hne : C' ≠ C := fun h ↦ hC (h ▸ hC')
        exact absurd hvC (Finset.disjoint_left.mp
          (F.pairwise_disjoint_componentFinset hne) (Finset.mem_pi.mp hq C' hC'))
    rw [hfilt]
    exact Nat.le_antisymm (hF C) (Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨hr₀R, hr₀C⟩⟩)

private noncomputable def coneTree (F : SpanningForest G) (U : Finset V)
    (hU : ∀ C : F.toSimpleGraph.ConnectedComponent,
      (U.filter fun v ↦ v ∈ F.componentFinset C).card = 1) : (coneGraph G).SpanningTree :=
  ⟨coneExtendGraph F.toSimpleGraph U, coneExtendGraph_le F U, isTree_coneExtendGraph F U hU⟩
private lemma coneForest_coneTree (F : SpanningForest G) (U : Finset V) (hU) :
    coneForest (coneTree F U hU) = F.toSimpleGraph := by ext a b; rw [coneForest_adj]; rfl
private lemma coneRoots_coneTree (F : SpanningForest G) (U : Finset V) (hU) :
    coneRoots (coneTree F U hU) = U := by ext i; rw [mem_coneRoots]; rfl

end ConeEquiv

end MatrixForestCore

/-! ### 3. Weighted Matrix-Forest Theorem and Chaiken's Principal-Minor Theorem -/

section MatrixForestTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Weighted matrix-forest theorem** (general commutative-ring form, without sign restriction):
for any `[CommRing α]`, `G : SimpleGraph V`, vertex weights `c : V → α`, and deleted vertex set
`R : Finset V`, the principal minor of `G.lapMatrix α + Matrix.diagonal c` deleting `R` equals
the weighted sum over spanning forests `F` having at most one vertex of `R` in each component,
weighted by the product of `∑ v ∈ V(C), c v` over all components `C` of `F` disjoint from `R`. -/
theorem det_lapMatrix_add_diagonal_submatrix_eq_ring {α : Type*} [CommRing α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → α) (R : Finset V) :
    ((G.lapMatrix α + Matrix.diagonal c).submatrix
        (Subtype.val : {v : V // v ∉ R} → V) Subtype.val).det =
      ∑ F ∈ Finset.univ.filter (fun F : SpanningForest G ↦
          ∀ C : F.toSimpleGraph.ConnectedComponent,
            (R.filter fun v ↦ v ∈ F.componentFinset C).card ≤ 1),
        ∏ C ∈ Finset.univ.filter (fun C : F.toSimpleGraph.ConnectedComponent ↦
            Disjoint R (F.componentFinset C)),
          ∑ v ∈ F.componentFinset C, c v := by
  rw [det_lapMatrix_add_diagonal_submatrix_eq_coneRoots]
  let Forests := Finset.univ.filter fun F : SpanningForest G ↦
    ∀ C : F.toSimpleGraph.ConnectedComponent, (R.filter fun v ↦ v ∈ F.componentFinset C).card ≤ 1
  change _ = ∑ F ∈ Forests, ∏ C ∈ disjointComponents R F, ∑ v ∈ F.componentFinset C, c v
  rw [show (∑ F ∈ Forests, ∏ C ∈ disjointComponents R F, ∑ v ∈ F.componentFinset C, c v) =
      ∑ p ∈ Forests.sigma (fun F ↦ (disjointComponents R F).pi (fun C ↦ F.componentFinset C)),
        ∏ C ∈ (disjointComponents R p.1).attach, c (p.2 C.1 C.2) from by
    symm; rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun F _ ↦ (Finset.prod_sum
      (disjointComponents R F) (fun C ↦ F.componentFinset C) (fun _ v ↦ c v)).symm]; symm
  refine Finset.sum_bij (fun p hp ↦ coneTree p.1 (forestChoiceSet R p.1 p.2)
      (card_filter_forestChoiceSet R p.1 (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2 p.2
        (Finset.mem_sigma.mp hp).2)) (fun p _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [coneRoots_coneTree]; exact Finset.subset_union_left⟩) ?_ ?_ ?_
  · intro ⟨F₁, q₁⟩ hp₁ ⟨F₂, q₂⟩ hp₂ hEq
    have hF : F₁ = F₂ := SpanningForest.ext (by
      have hc := congrArg coneForest hEq; rwa [coneForest_coneTree, coneForest_coneTree] at hc)
    subst hF
    have hU : forestChoiceSet R F₁ q₁ = forestChoiceSet R F₁ q₂ := by
      have hr := congrArg coneRoots hEq; rwa [coneRoots_coneTree, coneRoots_coneTree] at hr
    suffices hq_eq : q₁ = q₂ by subst hq_eq; rfl
    ext C hC
    rcases Finset.mem_union.mp (hU ▸ Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨C, hC⟩, Finset.mem_attach _ _, rfl⟩) :
        q₂ C hC ∈ forestChoiceSet R F₁ q₁) with hR | hIm
    · exact absurd (Finset.mem_pi.mp (Finset.mem_sigma.mp hp₂).2 C hC)
        (Finset.disjoint_left.mp (Finset.mem_filter.mp hC).2 hR)
    · rcases Finset.mem_image.mp hIm with ⟨⟨C', hC'⟩, _, hval⟩; dsimp only at hval
      have hCeq : C' = C := by
        by_contra hne
        have hm1 : q₁ C' hC' ∈ F₁.componentFinset C' :=
          Finset.mem_pi.mp (Finset.mem_sigma.mp hp₁).2 C' hC'
        rw [hval] at hm1
        exact Finset.disjoint_left.mp (F₁.pairwise_disjoint_componentFinset hne) hm1
          (Finset.mem_pi.mp (Finset.mem_sigma.mp hp₂).2 C hC)
      subst hCeq; exact hval
  · intro T hT
    have hR : R ⊆ coneRoots T := (Finset.mem_filter.mp hT).2
    let F := coneSpanningForest T; have hT_filt := card_filter_coneRoots T
    let q : ∀ C ∈ disjointComponents R F, V :=
      fun C _ ↦ (Finset.card_eq_one.mp (hT_filt C)).choose
    have hq_spec : ∀ C (hC : C ∈ disjointComponents R F),
        (coneRoots T).filter (fun v ↦ v ∈ F.componentFinset C) = {q C hC} := fun C _ ↦
      (Finset.card_eq_one.mp (hT_filt C)).choose_spec
    refine ⟨⟨F, q⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun C ↦
        (Finset.card_le_card (Finset.filter_subset_filter _ hR)).trans_eq (hT_filt C)⟩,
      Finset.mem_pi.mpr fun C hC ↦ (Finset.mem_filter.mp
        (by rw [hq_spec C hC]; exact Finset.mem_singleton_self _)).2⟩,
      spanningTree_coneGraph_ext
        (by rw [coneForest_coneTree, coneSpanningForest_toSimpleGraph]) ?_⟩
    rw [coneRoots_coneTree]; ext v; simp only [forestChoiceSet, Finset.mem_union,
      Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · rcases hv with hvR | ⟨C, hC, rfl⟩
      · exact hR hvR
      · exact (Finset.mem_filter.mp (by rw [hq_spec C hC]; exact Finset.mem_singleton_self _)).1
    · let C := F.toSimpleGraph.connectedComponentMk v
      have hvC : v ∈ F.componentFinset C := (F.mem_componentFinset C v).mpr rfl
      by_cases hC : C ∈ disjointComponents R F
      · exact Or.inr ⟨C, hC, (Finset.mem_singleton.mp
          (by rw [← hq_spec C hC]; exact Finset.mem_filter.mpr ⟨hv, hvC⟩)).symm⟩
      · obtain ⟨r₀, hr₀R, hr₀C⟩ := Finset.not_disjoint_iff.mp
          (fun h ↦ hC (Finset.mem_filter.mpr ⟨Finset.mem_univ C, h⟩))
        exact Or.inl ((Finset.card_le_one.mp (hT_filt C).le v (Finset.mem_filter.mpr ⟨hv, hvC⟩)
          r₀ (Finset.mem_filter.mpr ⟨hR hr₀R, hr₀C⟩)) ▸ hr₀R)
  · intro ⟨F, q⟩ hp
    have hq := Finset.mem_pi.mp (Finset.mem_sigma.mp hp).2; rw [coneRoots_coneTree]
    rw [show forestChoiceSet R F q \ R = (disjointComponents R F).attach.image
        (fun C ↦ q C.1 C.2) from by
      simp only [forestChoiceSet]
      refine Finset.union_sdiff_cancel_left (Finset.disjoint_left.mpr fun v hvR hvIm ↦ ?_)
      rcases Finset.mem_image.mp hvIm with ⟨⟨C, hC⟩, _, rfl⟩
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp hC).2 hvR (hq C hC), Finset.prod_image]
    intro ⟨C₁, hC₁⟩ _ ⟨C₂, hC₂⟩ _ hval; dsimp only at hval
    have hCeq : C₁ = C₂ := by
      by_contra hne; have hm1 : q C₁ hC₁ ∈ F.componentFinset C₁ := hq C₁ hC₁; rw [hval] at hm1
      exact Finset.disjoint_left.mp (F.pairwise_disjoint_componentFinset hne) hm1 (hq C₂ hC₂)
    exact Subtype.ext hCeq

/-- **Weighted matrix-forest theorem** (unconstrained real weights): for any `G : SimpleGraph V`,
arbitrary vertex weights `c : V → ℝ`, and deleted vertex set `R : Finset V`, the principal minor
of `G.lapMatrix ℝ + Matrix.diagonal c` deleting `R` equals the sum over spanning forests `F`
having at most one vertex of `R` in each component of the product of `∑ v ∈ V(C), c v` over
components `C` disjoint from `R`. -/
theorem det_lapMatrix_add_diagonal_submatrix_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → ℝ) (R : Finset V) :
    ((G.lapMatrix ℝ + Matrix.diagonal c).submatrix
        (Subtype.val : {v : V // v ∉ R} → V) Subtype.val).det =
      ∑ F ∈ Finset.univ.filter (fun F : SpanningForest G ↦
          ∀ C : F.toSimpleGraph.ConnectedComponent,
            (R.filter fun v ↦ v ∈ F.componentFinset C).card ≤ 1),
        ∏ C ∈ Finset.univ.filter (fun C : F.toSimpleGraph.ConnectedComponent ↦
            Disjoint R (F.componentFinset C)),
          ∑ v ∈ F.componentFinset C, c v :=
  det_lapMatrix_add_diagonal_submatrix_eq_ring G c R

/-- **Chaiken's principal-minor matrix-tree theorem** (general commutative-ring form): over any
`[CommRing α]`, the principal minor of `G.lapMatrix α` obtained by deleting rows and columns in
`R : Finset V` equals the number of spanning forests of `G` having exactly `|R|` connected
components, each containing exactly one vertex of `R`. -/
theorem det_lapMatrix_submatrix_eq_card_spanningForest_ring {α : Type*} [CommRing α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) :
    ((G.lapMatrix α).submatrix (Subtype.val : {v : V // v ∉ R} → V) Subtype.val).det =
      ((Finset.univ.filter fun F : SpanningForest G ↦
        Fintype.card F.toSimpleGraph.ConnectedComponent = R.card ∧
          ∀ C : F.toSimpleGraph.ConnectedComponent,
            (R.filter fun v ↦ v ∈ F.componentFinset C).card = 1).card : α) := by
  have hzero := det_lapMatrix_add_diagonal_submatrix_eq_ring (α := α) G 0 R
  rw [Matrix.diagonal_zero', add_zero] at hzero
  simp only [Pi.zero_apply, Finset.sum_const_zero] at hzero
  rw [hzero, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
    Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  by_cases hle : ∀ C : F.toSimpleGraph.ConnectedComponent,
      (R.filter fun v ↦ v ∈ F.componentFinset C).card ≤ 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
    let D := Finset.univ.filter fun C : F.toSimpleGraph.ConnectedComponent ↦
      Disjoint R (F.componentFinset C)
    have hD_iff : D = ∅ ↔ ∀ C : F.toSimpleGraph.ConnectedComponent,
          (R.filter fun v ↦ v ∈ F.componentFinset C).card = 1 := by
      rw [Finset.eq_empty_iff_forall_notMem]; refine ⟨fun h C ↦ ?_, fun h C hC ↦ ?_⟩
      · obtain ⟨v, hvR, hvC⟩ := Finset.not_disjoint_iff.mp
          (fun hd ↦ h C (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hd⟩))
        exact Nat.le_antisymm (hle C) (Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvR, hvC⟩⟩)
      · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [h C]; decide)
        exact Finset.disjoint_left.mp (Finset.mem_filter.mp hC).2
          (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2
    by_cases hP : ∀ C : F.toSimpleGraph.ConnectedComponent,
        (R.filter fun v ↦ v ∈ F.componentFinset C).card = 1
    · have hcard : Fintype.card F.toSimpleGraph.ConnectedComponent = R.card := by
        rw [show R = Finset.univ.biUnion (fun C : F.toSimpleGraph.ConnectedComponent ↦
            R.filter fun v ↦ v ∈ F.componentFinset C) from by
          ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
            F.mem_componentFinset]
          exact ⟨fun hv ↦ ⟨_, hv, rfl⟩, fun ⟨_, hv, _⟩ ↦ hv⟩,
          Finset.card_biUnion (fun C₁ _ C₂ _ hne ↦ (F.pairwise_disjoint_componentFinset hne).mono
            (fun _ hv ↦ (Finset.mem_filter.mp hv).2) (fun _ hv ↦ (Finset.mem_filter.mp hv).2)),
          Fintype.card_eq_sum_ones]
        exact Finset.sum_congr rfl fun C _ ↦ (hP C).symm
      change (∏ _C ∈ D, (0 : α)) = _
      rw [hD_iff.mpr hP, Finset.prod_empty, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcard, hP⟩ h]
    · obtain ⟨C₀, hC₀⟩ := Finset.nonempty_iff_ne_empty.mpr (mt hD_iff.mp hP)
      change (∏ _C ∈ D, (0 : α)) = _
      rw [Finset.prod_eq_zero hC₀ rfl, ite_eq_right_iff.mpr fun hc ↦ absurd hc.2 hP]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle),
      ite_eq_right_iff.mpr fun hc ↦ absurd (fun C ↦ (hc.2 C).le) hle]

/-- **Chaiken's principal-minor matrix-tree theorem**: the principal minor of `G.lapMatrix ℝ`
obtained by deleting rows and columns in `R : Finset V` equals the number of spanning forests of
`G` having exactly `|R|` connected components, each containing exactly one vertex of `R`. -/
theorem det_lapMatrix_submatrix_eq_card_spanningForest (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) :
    ((G.lapMatrix ℝ).submatrix (Subtype.val : {v : V // v ∉ R} → V) Subtype.val).det =
      ((Finset.univ.filter fun F : SpanningForest G ↦
        Fintype.card F.toSimpleGraph.ConnectedComponent = R.card ∧
          ∀ C : F.toSimpleGraph.ConnectedComponent,
            (R.filter fun v ↦ v ∈ F.componentFinset C).card = 1).card : ℝ) :=
  det_lapMatrix_submatrix_eq_card_spanningForest_ring G R

end MatrixForestTheorems

/-! ### 4. Non-Vacuity and Concrete Verification Witnesses -/

section Witnesses

private lemma det_submatrix_fin_two {n : ℕ} {R : Finset (Fin n)}
    (e : Fin 2 ≃ {v : Fin n // v ∉ R}) (A : Matrix (Fin n) (Fin n) ℝ) :
    (A.submatrix (Subtype.val : {v : Fin n // v ∉ R} → Fin n) Subtype.val).det =
      A (e 0).1 (e 0).1 * A (e 1).1 (e 1).1 - A (e 0).1 (e 1).1 * A (e 1).1 (e 0).1 := by
  rw [← Matrix.det_reindex_self e.symm, Matrix.det_fin_two]; rfl

/-- Concrete `Fin 3` verification of both the principal-minor matrix-tree theorem and the weighted
matrix-forest theorem on `⊤ : SimpleGraph (Fin 3)` with `R = {0}`. -/
theorem witness_matrixForest_fin_three (c₀ c₁ c₂ : ℝ) :
    let G : SimpleGraph (Fin 3) := ⊤; let R : Finset (Fin 3) := {0}
    let c : Fin 3 → ℝ := ![c₀, c₁, c₂]
    ((Finset.univ.filter fun F : SpanningForest G ↦
        Fintype.card F.toSimpleGraph.ConnectedComponent = R.card ∧
          ∀ C : F.toSimpleGraph.ConnectedComponent,
            (R.filter fun v ↦ v ∈ F.componentFinset C).card = 1).card : ℝ) = 3 ∧
    (∑ F ∈ Finset.univ.filter (fun F : SpanningForest G ↦
        ∀ C : F.toSimpleGraph.ConnectedComponent,
          (R.filter fun v ↦ v ∈ F.componentFinset C).card ≤ 1),
      ∏ C ∈ Finset.univ.filter (fun C : F.toSimpleGraph.ConnectedComponent ↦
          Disjoint R (F.componentFinset C)),
        ∑ v ∈ F.componentFinset C, c v) = 3 + 2 * c₁ + 2 * c₂ + c₁ * c₂ := by
  intro G R c
  let e : Fin 2 ≃ {v : Fin 3 // v ∉ R} :=
    { toFun := fun i ↦ if i = 0 then ⟨1, by simp [R]⟩ else ⟨2, by simp [R]⟩
      invFun := fun v ↦ if v.1 = 1 then 0 else 1, left_inv := fun i ↦ by fin_cases i <;> simp
      right_inv := fun ⟨v, hv⟩ ↦ by fin_cases v <;> first | rfl | exact absurd (by simp [R]) hv }
  refine ⟨(det_lapMatrix_submatrix_eq_card_spanningForest G R).symm.trans (by
      rw [det_submatrix_fin_two e]; simp [e, G, lapMatrix, degMatrix, adjMatrix]; norm_num),
    (det_lapMatrix_add_diagonal_submatrix_eq G c R).symm.trans
      (by rw [det_submatrix_fin_two e]; simp [e, G, c, lapMatrix, degMatrix, adjMatrix]; ring)⟩

/-- Concrete `Fin 4` verification on the 4-cycle `0 — 1 — 2 — 3 — 0` with deleted set
`R = {0, 2}`: checks both the principal-minor matrix-tree count (`4` spanning 2-forests separating
`0` and `2`) and the weighted matrix-forest formula `(2 + c₁) * (2 + c₃)`. -/
theorem witness_matrixForest_cycle_fin_four (c₀ c₁ c₂ c₃ : ℝ) :
    let C4 : SimpleGraph (Fin 4) := cycleGraph 4; let R : Finset (Fin 4) := {0, 2}
    let c : Fin 4 → ℝ := ![c₀, c₁, c₂, c₃]
    ((Finset.univ.filter fun F : SpanningForest C4 ↦
        Fintype.card F.toSimpleGraph.ConnectedComponent = R.card ∧
          ∀ C : F.toSimpleGraph.ConnectedComponent,
            (R.filter fun v ↦ v ∈ F.componentFinset C).card = 1).card : ℝ) = 4 ∧
    (∑ F ∈ Finset.univ.filter (fun F : SpanningForest C4 ↦
        ∀ C : F.toSimpleGraph.ConnectedComponent,
          (R.filter fun v ↦ v ∈ F.componentFinset C).card ≤ 1),
      ∏ C ∈ Finset.univ.filter (fun C : F.toSimpleGraph.ConnectedComponent ↦
          Disjoint R (F.componentFinset C)),
        ∑ v ∈ F.componentFinset C, c v) = (2 + c₁) * (2 + c₃) := by
  intro C4 R c
  let e : Fin 2 ≃ {v : Fin 4 // v ∉ R} :=
    { toFun := fun i ↦ if i = 0 then ⟨1, by simp [R]⟩ else ⟨3, by simp [R]⟩
      invFun := fun v ↦ if v.1 = 1 then 0 else 1, left_inv := fun i ↦ by fin_cases i <;> simp
      right_inv := fun ⟨v, hv⟩ ↦ by fin_cases v <;> first | rfl | exact absurd (by simp [R]) hv }
  have hdeg : ∀ v : Fin 4, C4.degree v = 2 := fun v ↦ by fin_cases v <;> decide
  have hadj13 : ¬C4.Adj 1 3 := by decide
  have hadj31 : ¬C4.Adj 3 1 := by decide
  refine ⟨(det_lapMatrix_submatrix_eq_card_spanningForest C4 R).symm.trans (by
      rw [det_submatrix_fin_two e]
      simp [e, lapMatrix, degMatrix, adjMatrix, hdeg, hadj13, hadj31]; norm_num),
    (det_lapMatrix_add_diagonal_submatrix_eq C4 c R).symm.trans (by
      rw [det_submatrix_fin_two e]
      simp [e, c, lapMatrix, degMatrix, adjMatrix, hdeg, hadj13, hadj31])⟩

end Witnesses

end Papers.arxiv_2610_05722
