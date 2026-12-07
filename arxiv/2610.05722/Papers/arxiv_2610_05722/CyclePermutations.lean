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

public import Papers.arxiv_2610_05722.CycleMatchingPoly

/-!
# Adjacency-Supported Permutations and Simple-Cycle Correspondences

This module develops the support-restricted permutations `Papers.«arxiv-2610.05722».detPerms`
contributing to $\det(x I - A(G))$, edge-induced transpositions
`Papers.«arxiv-2610.05722».swapOfEdge`, and the canonical correspondence
`Papers.«arxiv-2610.05722».permCycleToSimpleCycle` between graph-supported permutation cycles of
length at least $3$ and unoriented simple cycles `SimpleGraph.SimpleCycle G`.

## Main declarations

- `Papers.«arxiv-2610.05722».detPerms`, `Papers.«arxiv-2610.05722».detPerms_def`,
  `Papers.«arxiv-2610.05722».mem_detPerms_iff`,
  `Papers.«arxiv-2610.05722».sign_mul_neg_one_pow_card_support`,
  `Papers.«arxiv-2610.05722».det_smul_one_sub_adjMatrix_eq_sum_detPerms`.
- `Papers.«arxiv-2610.05722».swapOfEdge`, `Papers.«arxiv-2610.05722».swapOfEdge_def`,
  `Papers.«arxiv-2610.05722».swapOfEdge_apply_mk`,
  `Papers.«arxiv-2610.05722».sym2_eq_of_toFinset_eq`,
  `Papers.«arxiv-2610.05722».not_disjoint_self_of_pos`,
  `Papers.«arxiv-2610.05722».isCycle_swapOfEdge`,
  `Papers.«arxiv-2610.05722».support_swapOfEdge`,
  `Papers.«arxiv-2610.05722».card_support_swapOfEdge`,
  `Papers.«arxiv-2610.05722».adj_swapOfEdge`,
  `Papers.«arxiv-2610.05722».isCycle_eq_swap_of_card_two`,
  `Papers.«arxiv-2610.05722».cycle_apply_apply_ne_self`.
- `Papers.«arxiv-2610.05722».permCycleToSimpleCycle`,
  `Papers.«arxiv-2610.05722».permCycleToSimpleCycle_edges`,
  `Papers.«arxiv-2610.05722».permCycleToSimpleCycle_vertexFinset`,
  `Papers.«arxiv-2610.05722».permCycleToSimpleCycle_length`,
  `Papers.«arxiv-2610.05722».permCycleToSimpleCycle_inv`,
  `Papers.«arxiv-2610.05722».permCycleToSimpleCycle_eq_iff`,
  `Papers.«arxiv-2610.05722».exists_permCycle_of_simpleCycle`.

## Source correspondence

Corresponds to the permutation expansion and cycle-orientation bijection supporting the
Harary–Sachs determinant identity (Section 2, `eq:4`) in `arXiv:2610.05722`
(`arXiv:2610.05722`
`A_sharp_upper_bound_on_the_number_of_spanning_forests_of_regular_graphs.tex`).

-/

public section

namespace Papers.arxiv_2610_05722

open Matrix SimpleGraph

/-! ### Adjacency-Supported Permutations and Cycle Correspondences -/

section CyclePermutations

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Finite set of permutations `σ` whose moved vertices satisfy `G.Adj u (σ u)`. -/
noncomputable def detPerms (G : SimpleGraph V) : Finset (Equiv.Perm V) :=
  @Finset.filter (Equiv.Perm V)
    (fun σ : Equiv.Perm V ↦ ∀ u ∈ σ.support, G.Adj u (σ u))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Papers.«arxiv-2610.05722».detPerms`. -/
lemma detPerms_def (G : SimpleGraph V) :
    detPerms G = @Finset.filter (Equiv.Perm V)
      (fun σ : Equiv.Perm V ↦ ∀ u ∈ σ.support, G.Adj u (σ u))
      (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `Papers.«arxiv-2610.05722».detPerms`. -/
@[simp, grind =]
lemma mem_detPerms_iff {G : SimpleGraph V} {σ : Equiv.Perm V} :
    σ ∈ detPerms G ↔ ∀ u ∈ σ.support, G.Adj u (σ u) := by
  classical simp [detPerms]

/-- Sign-support identity `(sign σ) * (-1) ^ |supp σ| = (-1) ^ |cycleFactors σ|`. -/
lemma sign_mul_neg_one_pow_card_support (σ : Equiv.Perm V) :
    (Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ σ.support.card =
      (-1 : ℝ) ^ σ.cycleFactorsFinset.card := by
  have hsign : (Equiv.Perm.sign σ : ℝ) =
      ∏ c ∈ σ.cycleFactorsFinset, (Equiv.Perm.sign c : ℝ) := by
    let φ : Equiv.Perm V →* ℝ :=
      ((Int.castRingHom ℝ).toMonoidHom.comp (Units.coeHom ℤ)).comp Equiv.Perm.sign
    have h1 := congrArg φ (Equiv.Perm.cycleFactorsFinset_noncommProd σ)
    rw [Finset.map_noncommProd, Finset.noncommProd_eq_prod] at h1
    simpa [φ] using h1.symm
  have hcard : σ.support.card = ∑ c ∈ σ.cycleFactorsFinset, c.support.card := by
    have hsupp : σ.support = σ.cycleFactorsFinset.biUnion Equiv.Perm.support :=
      Finset.ext fun _ ↦ by
        rw [Finset.mem_biUnion,
          Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset]
    rw [hsupp, Finset.card_biUnion]
    exact fun _ h₁ _ h₂ hne ↦
      (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ h₁ h₂ hne).disjoint_support
  rw [hsign, hcard, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  have hterm : ∀ c ∈ σ.cycleFactorsFinset,
      (Equiv.Perm.sign c : ℝ) * (-1 : ℝ) ^ c.support.card = -1 := fun c hc ↦ by
    rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.sign,
      Units.val_neg, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    push_cast; rw [neg_mul, ← mul_pow]; simp
  rw [Finset.prod_congr rfl hterm, Finset.prod_const]

/-- Determinant expansion of `x • I - A(G)` indexed by `detPerms G`. -/
lemma det_smul_one_sub_adjMatrix_eq_sum_detPerms (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : ℝ) :
    (x • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).det =
      ∑ σ ∈ detPerms G,
        (-1 : ℝ) ^ σ.cycleFactorsFinset.card * x ^ (Fintype.card V - σ.support.card) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have hzero : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm V)),
      σ ∉ detPerms G →
      Equiv.Perm.sign σ • ∏ i : V, (x • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)ᵀ (σ i) i = 0 := by
    intro σ _ hnot
    rw [mem_detPerms_iff] at hnot; push Not at hnot
    obtain ⟨u, hu, hnadj⟩ := hnot
    have hfac : (x • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)ᵀ (σ u) u = 0 := by
      simp [Matrix.transpose_apply, (Equiv.Perm.mem_support.mp hu).symm, hnadj]
    have hprod : ∏ i : V, (x • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)ᵀ (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ u) hfac
    rw [hprod, smul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (detPerms G)) hzero]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have hsplit := Finset.prod_sdiff (f := fun i : V ↦
    (x • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)ᵀ (σ i) i) (Finset.subset_univ σ.support)
  have h1 : ∏ i ∈ Finset.univ \ σ.support,
      (x • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)ᵀ (σ i) i =
      x ^ (Fintype.card V - σ.support.card) := by
    have hconst : ∀ i ∈ Finset.univ \ σ.support,
        (x • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)ᵀ (σ i) i = x := fun i hi ↦ by
      simp [Matrix.transpose_apply, Equiv.Perm.notMem_support.mp (Finset.mem_sdiff.mp hi).2]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ σ.support), Finset.card_univ]
  have h2 : ∏ i ∈ σ.support,
      (x • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)ᵀ (σ i) i = (-1 : ℝ) ^ σ.support.card := by
    have hconst : ∀ i ∈ σ.support,
        (x • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)ᵀ (σ i) i = -1 := fun i hi ↦ by
      simp [Matrix.transpose_apply, (Equiv.Perm.mem_support.mp hi).symm,
        (mem_detPerms_iff.mp hσ) i hi]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  rw [← hsplit, h1, h2]
  calc
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (x ^ (Fintype.card V - σ.support.card) * (-1 : ℝ) ^ σ.support.card)
      = ((Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ σ.support.card) *
          x ^ (Fintype.card V - σ.support.card) := by ring
    _ = (-1 : ℝ) ^ σ.cycleFactorsFinset.card * x ^ (Fintype.card V - σ.support.card) := by
        rw [sign_mul_neg_one_pow_card_support σ]

/-- Transposition of `V` swapping the two endpoints of an unordered pair `e : Sym2 V`. -/
def swapOfEdge (e : Sym2 V) : Equiv.Perm V := e.lift ⟨Equiv.swap, Equiv.swap_comm⟩

omit [Fintype V] in
/-- Definitional unfolding of `Papers.«arxiv-2610.05722».swapOfEdge`. -/
lemma swapOfEdge_def (e : Sym2 V) :
    swapOfEdge e = e.lift ⟨Equiv.swap, Equiv.swap_comm⟩ := by rfl

omit [Fintype V] in
/-- Evaluation of `Papers.«arxiv-2610.05722».swapOfEdge` on `s(u, v)`. -/
@[simp, grind =]
lemma swapOfEdge_apply_mk (u v : V) : swapOfEdge s(u, v) = Equiv.swap u v := by rfl

omit [Fintype V] in
/-- Unordered pairs with equal `toFinset` are equal. -/
lemma sym2_eq_of_toFinset_eq {e₁ e₂ : Sym2 V} (h : e₁.toFinset = e₂.toFinset) :
    e₁ = e₂ := Sym2.ext fun x ↦ by simp only [← Sym2.mem_toFinset, h]

omit [Fintype V] [DecidableEq V] in
/-- A nonempty `Finset V` cannot be disjoint from itself. -/
lemma not_disjoint_self_of_pos {s : Finset V} (h : 0 < s.card) : ¬ Disjoint s s := fun hd ↦
  let ⟨_, hu⟩ := Finset.card_pos.mp h; Finset.disjoint_left.mp hd hu hu

omit [Fintype V] in
/-- `swapOfEdge e` is a permutation cycle whenever `e` is non-diagonal. -/
lemma isCycle_swapOfEdge {e : Sym2 V} (he : ¬ e.IsDiag) : (swapOfEdge e).IsCycle :=
  Sym2.ind (fun _ _ h ↦ Equiv.Perm.isCycle_swap (Sym2.mk_isDiag_iff.not.mp h)) e he

/-- The support of `swapOfEdge e` equals `e.toFinset` when `e` is non-diagonal. -/
lemma support_swapOfEdge {e : Sym2 V} (he : ¬ e.IsDiag) :
    (swapOfEdge e).support = e.toFinset :=
  Sym2.ind (fun _ _ h ↦
    (Equiv.Perm.support_swap (Sym2.mk_isDiag_iff.not.mp h)).trans Sym2.toFinset_mk_eq.symm) e he

/-- The support of `swapOfEdge e` has cardinality `2` when `e` is non-diagonal. -/
lemma card_support_swapOfEdge {e : Sym2 V} (he : ¬ e.IsDiag) :
    (swapOfEdge e).support.card = 2 := by
  rw [support_swapOfEdge he, Sym2.card_toFinset_of_not_isDiag e he]

/-- Every vertex in the support of `swapOfEdge e` is adjacent to its image when `e ∈ G.edgeSet`. -/
lemma adj_swapOfEdge {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet)
    {u : V} (hu : u ∈ (swapOfEdge e).support) : G.Adj u (swapOfEdge e u) :=
  Sym2.ind (fun a b (hab : G.Adj a b) hu ↦ by
    rw [swapOfEdge_apply_mk, Equiv.Perm.support_swap (G.ne_of_adj hab)] at hu
    rcases Finset.mem_insert.mp hu with rfl | h
    · simpa using hab
    · rw [Finset.mem_singleton.mp h]; simpa using hab.symm) e he hu

/-- A permutation cycle of support size `2` equals the swap of any moved point with its image. -/
lemma isCycle_eq_swap_of_card_two {c : Equiv.Perm V} (hc : c.IsCycle)
    (h2 : c.support.card = 2) {u : V} (hu : u ∈ c.support) : c = Equiv.swap u (c u) := by
  have hsq : c ^ 2 = 1 := by rw [← h2, ← hc.orderOf, pow_orderOf_eq_one]
  exact hc.eq_swap_of_apply_apply_eq_self (Equiv.Perm.mem_support.mp hu)
    (by simpa [sq] using congrFun (congrArg DFunLike.coe hsq) u)

/-- In a permutation cycle of support size at least `3`, no moved point has order `2`. -/
lemma cycle_apply_apply_ne_self {c : Equiv.Perm V} (hc : c.IsCycle)
    (h3 : 3 ≤ c.support.card) {u : V} (hu : u ∈ c.support) : c (c u) ≠ u := fun h ↦ by
  have hle : c.support.card ≤ 2 := hc.orderOf ▸ Nat.le_of_dvd (by decide)
    (orderOf_dvd_of_pow_eq_one <| (hc.pow_eq_one_iff' (Equiv.Perm.mem_support.mp hu)).mpr
      (by simpa only [sq, Equiv.Perm.coe_mul, Function.comp_apply] using h))
  omega

omit [Fintype V] [DecidableEq V] in
private lemma walk_support_eq_cons {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support = u :: w.support.tail := by cases w <;> rfl

private def permWalk {G : SimpleGraph V} {c : Equiv.Perm V}
    (hadj : ∀ x ∈ c.support, G.Adj x (c x)) :
    ∀ (k : ℕ) (x : V), x ∈ c.support → G.Walk x ((c ^ k) x)
  | 0, _, _ => Walk.nil
  | k + 1, x, hx => Walk.cons (hadj x hx)
      ((permWalk hadj k (c x) (Equiv.Perm.apply_mem_support.mpr hx)).copy rfl
        (by rw [← Equiv.Perm.mul_apply, ← pow_succ]))

private lemma length_permWalk {G : SimpleGraph V} {c : Equiv.Perm V}
    (hadj : ∀ x ∈ c.support, G.Adj x (c x)) (k : ℕ) (x : V) (hx : x ∈ c.support) :
    (permWalk hadj k x hx).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [permWalk, Walk.length_cons, Walk.length_copy, ih]

private lemma support_tail_permWalk {G : SimpleGraph V} {c : Equiv.Perm V}
    (hadj : ∀ x ∈ c.support, G.Adj x (c x)) (k : ℕ) (x : V) (hx : x ∈ c.support) :
    (permWalk hadj k x hx).support.tail = (List.range k).map (fun i ↦ (c ^ (i + 1)) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [permWalk, Walk.support_cons, List.tail_cons, Walk.support_copy,
      List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def]
    rw [walk_support_eq_cons, ih (c x) (Equiv.Perm.apply_mem_support.mpr hx)]
    exact congrArg (c x :: ·) <|
      List.map_congr_left fun i _ ↦ by rw [← Equiv.Perm.mul_apply, ← pow_succ]

private lemma edges_permWalk {G : SimpleGraph V} {c : Equiv.Perm V}
    (hadj : ∀ x ∈ c.support, G.Adj x (c x)) (k : ℕ) (x : V) (hx : x ∈ c.support) :
    (permWalk hadj k x hx).edges =
      (List.range k).map (fun i ↦ s((c ^ i) x, (c ^ (i + 1)) x)) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [permWalk, Walk.edges_cons, Walk.edges_copy, List.range_succ_eq_map,
      List.map_cons, List.map_map, Function.comp_def, pow_zero, Equiv.Perm.coe_one, id_eq]
    rw [ih (c x) (Equiv.Perm.apply_mem_support.mpr hx)]
    exact congrArg (s(x, c x) :: ·) <|
      List.map_congr_left fun i _ ↦ by simp only [← Equiv.Perm.mul_apply, ← pow_succ]

/-- Canonical unoriented simple cycle in `G` induced by an adjacency-supported permutation cycle
`c` of support size at least `3`. -/
def permCycleToSimpleCycle {G : SimpleGraph V} {c : Equiv.Perm V} (hc : c.IsCycle)
    (h3 : 3 ≤ c.support.card) (hadj : ∀ u ∈ c.support, G.Adj u (c u)) : SimpleCycle G :=
  ⟨c.support.image fun u ↦ s(u, c u), by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
    have hord : orderOf c = c.support.card := hc.orderOf
    have hend : (c ^ c.support.card) u = u := by
      rw [← hord, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
    let w : G.Walk u u := (permWalk hadj c.support.card u hu).copy rfl hend
    have hsub : ∀ a b, a ≤ b → b < c.support.card → (c ^ a) u = (c ^ b) u → a = b := by
      intro a b hab hb hEq
      have hba : (c ^ (b - a)) u = u := (c ^ a).injective <| by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab, hEq]
      have hdvd : c.support.card ∣ (b - a) := hord ▸ orderOf_dvd_of_pow_eq_one
        ((hc.pow_eq_one_iff' (Equiv.Perm.mem_support.mp hu)).mpr hba)
      have : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    have hinj : ∀ i < c.support.card, ∀ j < c.support.card, (c ^ i) u = (c ^ j) u → i = j :=
      fun i hi j hj hij ↦ (le_total i j).elim (fun h ↦ hsub i j h hj hij)
        (fun h ↦ (hsub j i h hi hij.symm).symm)
    have hw_cyc : w.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨⟨?_⟩, fun hnil ↦ by
        have : w.length = 0 := by rw [hnil]; rfl
        rw [Walk.length_copy, length_permWalk] at this; omega, ?_⟩
      · rw [Walk.edges_copy, edges_permWalk, List.nodup_map_iff_inj_on List.nodup_range]
        intro i hi j hj heq; rw [List.mem_range] at hi hj
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hinj i hi j hj h1
        · have h1' : (c ^ i) u = c ((c ^ j) u) := by
            simpa only [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply] using h1
          have h2' : c ((c ^ i) u) = (c ^ j) u := by
            simpa only [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply] using h2
          exact (cycle_apply_apply_ne_self hc h3 (Equiv.Perm.pow_apply_mem_support.mpr hu)
            (h1' ▸ h2')).elim
      · rw [Walk.support_copy, support_tail_permWalk, List.nodup_map_iff_inj_on List.nodup_range]
        intro i hi j hj heq; rw [List.mem_range] at hi hj
        exact hinj i hi j hj (c.injective (by
          simpa only [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply] using heq))
    refine ⟨u, w, hw_cyc, fun e ↦ ?_⟩
    rw [Finset.mem_image, Walk.edges_copy, edges_permWalk, List.mem_map]
    refine ⟨fun ⟨v, hv, heq⟩ ↦ ?_, fun ⟨i, _, heq⟩ ↦ ⟨(c ^ i) u,
        Equiv.Perm.pow_apply_mem_support.mpr hu, by
          rw [← heq, pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]⟩⟩
    obtain ⟨i, hi, hiv⟩ := (hc.sameCycle (Equiv.Perm.mem_support.mp hu)
      (Equiv.Perm.mem_support.mp hv)).exists_pow_eq'
    rw [hord] at hi
    exact ⟨i, List.mem_range.mpr hi, by
      rw [← heq, pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, hiv]⟩⟩

/-- Edge set of `Papers.«arxiv-2610.05722».permCycleToSimpleCycle`. -/
@[simp, grind =]
lemma permCycleToSimpleCycle_edges {G : SimpleGraph V} {c : Equiv.Perm V}
    (hc : c.IsCycle) (h3 : 3 ≤ c.support.card) (hadj : ∀ u ∈ c.support, G.Adj u (c u)) :
    (permCycleToSimpleCycle hc h3 hadj).edges = c.support.image fun u ↦ s(u, c u) :=
  SimpleCycle.edges_mk _ _

/-- Vertex set of `Papers.«arxiv-2610.05722».permCycleToSimpleCycle` equals `c.support`. -/
@[simp, grind =]
lemma permCycleToSimpleCycle_vertexFinset {G : SimpleGraph V} {c : Equiv.Perm V}
    (hc : c.IsCycle) (h3 : 3 ≤ c.support.card) (hadj : ∀ u ∈ c.support, G.Adj u (c u)) :
    simpleCycleVertexFinset (permCycleToSimpleCycle hc h3 hadj) = c.support := by
  ext v
  simp only [mem_simpleCycleVertexFinset_iff, permCycleToSimpleCycle_edges, Finset.mem_image]
  refine ⟨?_, fun hv ↦ ⟨s(v, c v), ⟨v, hv, rfl⟩, Sym2.mem_mk_left v (c v)⟩⟩
  rintro ⟨_, ⟨w, hw, rfl⟩, hvw⟩
  rcases Sym2.mem_iff.mp hvw with rfl | rfl
  · exact hw
  · exact Equiv.Perm.apply_mem_support.mpr hw

/-- Length of `Papers.«arxiv-2610.05722».permCycleToSimpleCycle` equals `c.support.card`. -/
@[simp, grind =]
lemma permCycleToSimpleCycle_length {G : SimpleGraph V} {c : Equiv.Perm V}
    (hc : c.IsCycle) (h3 : 3 ≤ c.support.card) (hadj : ∀ u ∈ c.support, G.Adj u (c u)) :
    (permCycleToSimpleCycle hc h3 hadj).length = c.support.card := by
  rw [← card_simpleCycleVertexFinset, permCycleToSimpleCycle_vertexFinset]

private lemma image_edge_inv_eq (c : Equiv.Perm V) :
    c⁻¹.support.image (fun y ↦ s(y, c⁻¹ y)) = c.support.image (fun y ↦ s(y, c y)) := by
  rw [Equiv.Perm.support_inv]; ext e; simp only [Finset.mem_image]
  exact ⟨fun ⟨u, hu, he⟩ ↦ ⟨c⁻¹ u, by rw [← Equiv.Perm.support_inv]; exact
      Equiv.Perm.apply_mem_support.mpr (by simpa using hu), by simp [← he, Sym2.eq_swap]⟩,
    fun ⟨u, hu, he⟩ ↦ ⟨c u, Equiv.Perm.apply_mem_support.mpr hu,
      by simp [← he, Sym2.eq_swap]⟩⟩

/-- Inverting a permutation cycle preserves the induced unoriented simple cycle. -/
lemma permCycleToSimpleCycle_inv {G : SimpleGraph V} {c : Equiv.Perm V} (hc : c.IsCycle)
    (h3 : 3 ≤ c.support.card) (hadj : ∀ u ∈ c.support, G.Adj u (c u))
    (hinv : ∀ u ∈ c⁻¹.support, G.Adj u (c⁻¹ u)) :
    permCycleToSimpleCycle hc.inv (by simpa using h3) hinv =
      permCycleToSimpleCycle hc h3 hadj :=
  SimpleCycle.ext <| by
    rw [permCycleToSimpleCycle_edges, permCycleToSimpleCycle_edges, image_edge_inv_eq]

/-- Two adjacency-supported permutation cycles of length at least `3` yield the same unoriented
simple cycle if and only if they are equal or mutually inverse. -/
lemma permCycleToSimpleCycle_eq_iff {G : SimpleGraph V} {c₁ c₂ : Equiv.Perm V}
    (hc₁ : c₁.IsCycle) (h3₁ : 3 ≤ c₁.support.card) (hadj₁ : ∀ u ∈ c₁.support, G.Adj u (c₁ u))
    (hc₂ : c₂.IsCycle) (h3₂ : 3 ≤ c₂.support.card) (hadj₂ : ∀ u ∈ c₂.support, G.Adj u (c₂ u)) :
    permCycleToSimpleCycle hc₁ h3₁ hadj₁ = permCycleToSimpleCycle hc₂ h3₂ hadj₂ ↔
      c₁ = c₂ ∨ c₁ = c₂⁻¹ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h.elim (fun h ↦ by subst h; rfl)
    (fun h ↦ by subst h; exact permCycleToSimpleCycle_inv hc₂ h3₂ hadj₂ hadj₁)⟩
  have hsupp : c₁.support = c₂.support := by
    simpa only [permCycleToSimpleCycle_vertexFinset] using
      congrArg simpleCycleVertexFinset heq
  have hedges : c₁.support.image (fun y ↦ s(y, c₁ y)) =
      c₂.support.image (fun y ↦ s(y, c₂ y)) := by
    simpa only [permCycleToSimpleCycle_edges] using congrArg SimpleCycle.edges heq
  have hstep : ∀ f : Equiv.Perm V, f.support = c₁.support →
      f.support.image (fun y ↦ s(y, f y)) = c₁.support.image (fun y ↦ s(y, c₁ y)) →
      ∀ x ∈ c₁.support, f x = c₁ x ∨ f x = c₁⁻¹ x := fun f hfs hfe x hx ↦ by
    have hmem : s(x, f x) ∈ c₁.support.image fun y ↦ s(y, c₁ y) := by
      rw [← hfe]; exact Finset.mem_image_of_mem _ (hfs ▸ hx)
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
    rcases Sym2.eq_iff.mp hy with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact Or.inl h2.symm
    · exact Or.inr (by simpa using congrArg (fun z ↦ c₁⁻¹ z) h2)
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < c₁.support.card)
  have hagree : ∀ f : Equiv.Perm V, f.IsCycle → 3 ≤ f.support.card →
      f.support = c₁.support → f.support.image (fun y ↦ s(y, f y)) =
        c₁.support.image (fun y ↦ s(y, c₁ y)) → f u = c₁ u → f = c₁ :=
    fun f hf hf3 hfs hfe hfu ↦ by
      have hpow : ∀ k : ℕ, f ((c₁ ^ k) u) = c₁ ((c₁ ^ k) u) := fun k ↦ by
        induction k with
        | zero => simpa using hfu
        | succ k ih =>
          have hx : (c₁ ^ k) u ∈ c₁.support := Equiv.Perm.pow_apply_mem_support.mpr hu
          have hy : c₁ ((c₁ ^ k) u) ∈ c₁.support := Equiv.Perm.apply_mem_support.mpr hx
          rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
          rcases hstep f hfs hfe _ hy with h | h
          · exact h
          · exfalso
            have h2 : f (f ((c₁ ^ k) u)) = (c₁ ^ k) u := by rw [ih, h]; simp
            exact cycle_apply_apply_ne_self hf hf3 (hfs ▸ hx) h2
      ext v
      by_cases hv : v ∈ c₁.support
      · obtain ⟨k, _, rfl⟩ := (hc₁.sameCycle (Equiv.Perm.mem_support.mp hu)
          (Equiv.Perm.mem_support.mp hv)).exists_pow_eq'
        exact hpow k
      · rw [Equiv.Perm.notMem_support.mp hv, Equiv.Perm.notMem_support.mp (hfs ▸ hv)]
  rcases hstep c₂ hsupp.symm hedges.symm u hu with h | h
  · exact Or.inl (hagree c₂ hc₂ h3₂ hsupp.symm hedges.symm h).symm
  · have hfs : c₂⁻¹.support = c₁.support := by rw [Equiv.Perm.support_inv, hsupp]
    have hfe : c₂⁻¹.support.image (fun y ↦ s(y, c₂⁻¹ y)) =
        c₁.support.image (fun y ↦ s(y, c₁ y)) := by
      rw [image_edge_inv_eq, hedges]
    rcases hstep c₂⁻¹ hfs hfe u hu with h2 | h2
    · exact Or.inr (hagree c₂⁻¹ hc₂.inv (by simpa using h3₂) hfs hfe h2).symm
    · exfalso
      have hsq : c₂ (c₂ u) = u := by rw [h, ← h2]; simp
      exact cycle_apply_apply_ne_self hc₂ h3₂ (hsupp ▸ hu) hsq

/-- Every unoriented simple cycle `C` in `G` arises from an adjacency-supported permutation cycle
of support size at least `3`. -/
lemma exists_permCycle_of_simpleCycle {G : SimpleGraph V} (C : SimpleCycle G) :
    ∃ (c : Equiv.Perm V) (hc : c.IsCycle) (h3 : 3 ≤ c.support.card)
      (hadj : ∀ u ∈ c.support, G.Adj u (c u)),
      permCycleToSimpleCycle hc h3 hadj = C := by
  obtain ⟨u, w, hw, hmem⟩ := C.isSimpleCycleEdgeSet
  let L : List V := w.support.tail
  have hnodup : L.Nodup := hw.support_nodup
  have hlen : L.length = w.length := by simp [L, Walk.length_support]
  have h3L : 3 ≤ L.length := hlen ▸ hw.three_le_length
  have hcard : L.formPerm.support.card = L.length := by
    rw [List.support_formPerm_of_nodup L hnodup fun x hx ↦ by
      have : L.length = 1 := hx ▸ rfl; omega, List.toFinset_card_of_nodup hnodup]
  have hc : L.formPerm.IsCycle := List.isCycle_formPerm hnodup (by omega)
  have h3 : 3 ≤ L.formPerm.support.card := hcard ▸ h3L
  have hedges : ∀ x ∈ L.formPerm.support, s(x, L.formPerm x) ∈ w.edges := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ :=
      List.getElem_of_mem (List.mem_of_formPerm_apply_ne (Equiv.Perm.mem_support.mp hx))
    rw [List.formPerm_apply_getElem L hnodup i hi, Walk.mk_mem_edges_iff_exists]
    have hsup_eq : ∀ k (hk : k < w.support.length), w.support[k] = w.getVert k := fun k hk ↦
      (w.getVert_eq_support_getElem (by
        have hls : w.support.length = w.length + 1 := w.length_support; omega)).symm
    have hws : w.support = u :: L := by cases w <;> rfl
    by_cases hlt : i + 1 < L.length
    · refine ⟨i + 1, by omega, ?_⟩
      have h1 : w.getVert (i + 1) = L[i] := by
        rw [← hsup_eq (i + 1) (by simp [hws]; omega)]; simp [hws]
      have h2 : w.getVert (i + 2) = L[i + 1] := by
        rw [← hsup_eq (i + 2) (by simp [hws]; omega)]; simp [hws]
      simp only [Nat.mod_eq_of_lt hlt, h1, h2]
    · have hi_eq : i = L.length - 1 := by omega
      have hmod : (i + 1) % L.length = 0 := by
        rw [show i + 1 = L.length by omega, Nat.mod_self]
      have h1 : w.getVert 0 = L[i] := by
        have hneL : L ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hl := Walk.getLast_support w
        rw [show w.support.getLast (Walk.support_ne_nil w) = L.getLast hneL by
          simp [hws, List.getLast_cons hneL], List.getLast_eq_getElem] at hl
        rw [Walk.getVert_zero, ← hl]; congr 1; omega
      have h2 : w.getVert 1 = L[(i + 1) % L.length] := by
        simp only [hmod]
        rw [← hsup_eq 1 (by simp [hws]; omega)]; simp [hws]
      exact ⟨0, by omega, by rw [h1, h2]⟩
  have hadj : ∀ x ∈ L.formPerm.support, G.Adj x (L.formPerm x) := fun x hx ↦
    w.adj_of_mem_edges (hedges x hx)
  refine ⟨L.formPerm, hc, h3, hadj, SimpleCycle.ext ?_⟩
  rw [permCycleToSimpleCycle_edges]
  have hsub : L.formPerm.support.image (fun x ↦ s(x, L.formPerm x)) ⊆ C.edges := fun e he ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he; exact (hmem _).mpr (hedges x hx)
  have hinj : Set.InjOn (fun x ↦ s(x, L.formPerm x)) (L.formPerm.support : Set V) :=
    fun x _ y hy hxy ↦ by
      rcases Sym2.eq_iff.mp hxy with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · exact (cycle_apply_apply_ne_self hc h3 hy (by rw [← h1, h2])).elim
  have hcard_eq : (L.formPerm.support.image (fun x ↦ s(x, L.formPerm x))).card =
      C.edges.card := by
    rw [Finset.card_image_of_injOn hinj, hcard, hlen]
    have hCw : C.length = w.length := by
      have he : C = SimpleCycle.ofWalk w hw := SimpleCycle.ext (by ext e; exact hmem e)
      rw [he, SimpleCycle.length_ofWalk]
    rw [← SimpleCycle.length_def, hCw]
  exact Finset.eq_of_subset_of_card_le hsub hcard_eq.ge

end CyclePermutations

end Papers.arxiv_2610_05722
