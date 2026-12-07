module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaizhao Sun, Baihao Wu, Kun Yuan, Wotao
   Yin, "Automating Reformulation for Parallel ADMM", arXiv:2603.19417 (v1),
   https://arxiv.org/abs/2603.19417. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19417.EdgeSubdivision

/-!
# Canonical Bipartite Two-Block Formulation and Parallel ADMM Separability

This module formalizes the canonical two-block reformulation induced by a bipartite `GraphProblem`,
its exact feasibility, objective, and optimality equivalence, the parallel nodal separability of
both ADMM primal subproblems, and Example 3 continued (including the explicit 6-row two-block
system Eq. (10)) in Kaizhao Sun, Baihao Wu, Kun Yuan, and Wotao Yin,
*Automating Reformulation for Parallel ADMM* (`arXiv:2603.19417v1`).

## Main declarations

- `Papers.«arxiv-2603.19417».existsUnique_leftEndpoint`,
  `Papers.«arxiv-2603.19417».existsUnique_rightEndpoint`,
  `Papers.«arxiv-2603.19417».leftEndpoint`, `Papers.«arxiv-2603.19417».rightEndpoint`,
  `Papers.«arxiv-2603.19417».bipartiteCombine`: unique left/right endpoints of edges under
  `SimpleGraph.IsFullBipartition` and primal block recombination.
- `Papers.«arxiv-2603.19417».bipartiteLeftErealObj`,
  `Papers.«arxiv-2603.19417».bipartiteRightErealObj`,
  `Papers.«arxiv-2603.19417».bipartiteEreal_isFeasible_iff`,
  `Papers.«arxiv-2603.19417».bipartiteEreal_objective_eq`,
  `Papers.«arxiv-2603.19417».bipartiteEreal_isOptimal_iff`: general extended-real bipartite
  reformulation (Eq. (12)) for arbitrary nodal nonsmooth terms $g_w$,
  without indicator specialization.
- `Papers.«arxiv-2603.19417».bipartiteToTwoBlockProblem`,
  `Papers.«arxiv-2603.19417».bipartiteToTwoBlockProblem_isFeasible_iff`,
  `Papers.«arxiv-2603.19417».bipartiteToTwoBlockProblem_objective_eq`,
  `Papers.«arxiv-2603.19417».bipartiteToTwoBlockProblem_isOptimal_iff`: canonical
  `TwoBlockProblem` Eq. (12) for indicator domains and exact equivalence
  with `GraphProblem`.
- `Papers.«arxiv-2603.19417».localLeftAugLag`, `Papers.«arxiv-2603.19417».localRightAugLag`,
  `Papers.«arxiv-2603.19417».localLeftErealAugLag`,
  `Papers.«arxiv-2603.19417».localRightErealAugLag`,
  `Papers.«arxiv-2603.19417».admm_left_subproblem_separable`,
  `Papers.«arxiv-2603.19417».admm_right_subproblem_separable`,
  `Papers.«arxiv-2603.19417».admm_left_ereal_subproblem_separable`,
  `Papers.«arxiv-2603.19417».admm_right_ereal_subproblem_separable`,
  `Papers.«arxiv-2603.19417».isADMMStep_bipartiteToTwoBlockProblem_iff`: exact decomposition of
  the augmented Lagrangian and parallel nodal separability of standard ADMM updates (both indicator
  and general extended-real cases).
- `Papers.«arxiv-2603.19417».example3CouplingGraph`,
  `Papers.«arxiv-2603.19417».example3_isEdgeBipartization`,
  `Papers.«arxiv-2603.19417».example3_twoBlock_system_iff`: Example 3 continued (Fig. 4 and
  Eq. (10)).

## Source correspondence

- `main.tex` Eq. (4) (lines 245--268) and Eq. (12)
  (lines 598--621): `bipartiteLeftErealObj`, `bipartiteRightErealObj`,
  `bipartiteEreal_isFeasible_iff`, `bipartiteEreal_objective_eq`,
  `bipartiteEreal_isOptimal_iff`, `bipartiteToTwoBlockProblem`, `localLeftAugLag`,
  `localRightAugLag`, `localLeftErealAugLag`, `localRightErealAugLag`,
  `augLagrangian_eq_sum_localLeftAugLag`, `augLagrangian_eq_sum_localRightAugLag`,
  `admm_left_subproblem_separable`, `admm_right_subproblem_separable`,
  `admm_left_ereal_subproblem_separable`, `admm_right_ereal_subproblem_separable`,
  `isADMMStep_bipartiteToTwoBlockProblem_iff`.
- `main.tex` Example 3 continued, Fig. 4, and
  Eq. (10) (lines 521--596): `example3CouplingGraph`,
  `example3SubdivColor`, `example3SubdivEdgeMap`, `example3_isEdgeBipartization`,
  `example3_isBipartiteWith`, `example3_card_subdivVertex`, `example3_card_edgeFinset`,
  `example3_twoBlock_system_iff`.
-/

public section

namespace Papers.arxiv_2603_19417

open scoped InnerProductSpace

/-! ### Unique Left/Right Endpoints and Primal Recombination -/

section BipartiteEndpoints

variable {W : Type*} {H : SimpleGraph W} {L R : Set W}

/-- Under `H.IsFullBipartition L R`, every edge `e : H.edgeSet` has a unique endpoint in `L`. -/
theorem existsUnique_leftEndpoint (hLR : H.IsFullBipartition L R) (e : H.edgeSet) :
    ∃! i : L, i.1 ∈ (e : Sym2 W) := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    rcases hLR.mem_of_adj (H.mem_edgeSet.mp hs) with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
    · refine ⟨⟨u, huL⟩, Sym2.mem_mk_left u v, fun ⟨w, hwL⟩ hw ↦ Subtype.ext ?_⟩
      exact (Sym2.mem_iff.mp hw).resolve_right fun h : w = v ↦
        Set.disjoint_left.mp hLR.disjoint hwL (h ▸ hvR)
    · refine ⟨⟨v, hvL⟩, Sym2.mem_mk_right u v, fun ⟨w, hwL⟩ hw ↦ Subtype.ext ?_⟩
      exact (Sym2.mem_iff.mp hw).resolve_left fun h : w = u ↦
        Set.disjoint_left.mp hLR.disjoint hwL (h ▸ huR)

/-- Under `H.IsFullBipartition L R`, every edge `e : H.edgeSet` has a unique endpoint in `R`. -/
theorem existsUnique_rightEndpoint (hLR : H.IsFullBipartition L R) (e : H.edgeSet) :
    ∃! j : R, j.1 ∈ (e : Sym2 W) :=
  existsUnique_leftEndpoint hLR.symm e

/-- The unique left endpoint in `L` of an edge `e : H.edgeSet`. -/
noncomputable def leftEndpoint (hLR : H.IsFullBipartition L R) (e : H.edgeSet) : L :=
  (existsUnique_leftEndpoint hLR e).choose

/-- The unique right endpoint in `R` of an edge `e : H.edgeSet`. -/
noncomputable def rightEndpoint (hLR : H.IsFullBipartition L R) (e : H.edgeSet) : R :=
  (existsUnique_rightEndpoint hLR e).choose

theorem leftEndpoint_mem (hLR : H.IsFullBipartition L R) (e : H.edgeSet) :
    (leftEndpoint hLR e).1 ∈ (e : Sym2 W) :=
  (existsUnique_leftEndpoint hLR e).choose_spec.1

theorem eq_leftEndpoint_of_mem (hLR : H.IsFullBipartition L R) (e : H.edgeSet)
    {i : L} (hi : i.1 ∈ (e : Sym2 W)) : i = leftEndpoint hLR e :=
  (existsUnique_leftEndpoint hLR e).choose_spec.2 i hi

theorem rightEndpoint_mem (hLR : H.IsFullBipartition L R) (e : H.edgeSet) :
    (rightEndpoint hLR e).1 ∈ (e : Sym2 W) :=
  (existsUnique_rightEndpoint hLR e).choose_spec.1

theorem eq_rightEndpoint_of_mem (hLR : H.IsFullBipartition L R) (e : H.edgeSet)
    {j : R} (hj : j.1 ∈ (e : Sym2 W)) : j = rightEndpoint hLR e :=
  (existsUnique_rightEndpoint hLR e).choose_spec.2 j hj

/-- Every edge `e : H.edgeSet` equals `s((leftEndpoint hLR e).1, (rightEndpoint hLR e).1)`. -/
theorem sym2_eq_leftEndpoint_rightEndpoint (hLR : H.IsFullBipartition L R) (e : H.edgeSet) :
    (e : Sym2 W) = s((leftEndpoint hLR e).1, (rightEndpoint hLR e).1) := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    change s(u, v) = s((leftEndpoint hLR ⟨s(u, v), hs⟩).1, (rightEndpoint hLR ⟨s(u, v), hs⟩).1)
    rcases hLR.mem_of_adj (H.mem_edgeSet.mp hs) with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
    · have hu := eq_leftEndpoint_of_mem hLR ⟨s(u, v), hs⟩ (i := ⟨u, huL⟩) (Sym2.mem_mk_left u v)
      have hv := eq_rightEndpoint_of_mem hLR ⟨s(u, v), hs⟩ (j := ⟨v, hvR⟩) (Sym2.mem_mk_right u v)
      rw [← congrArg Subtype.val hu, ← congrArg Subtype.val hv]
    · have hv := eq_leftEndpoint_of_mem hLR ⟨s(u, v), hs⟩ (i := ⟨v, hvL⟩) (Sym2.mem_mk_right u v)
      have hu := eq_rightEndpoint_of_mem hLR ⟨s(u, v), hs⟩ (j := ⟨u, huR⟩) (Sym2.mem_mk_left u v)
      rw [← congrArg Subtype.val hv, ← congrArg Subtype.val hu, Sym2.eq_swap]

/-- Recombines left-block variables `x` and right-block variables `z` into a full profile on `W`. -/
noncomputable def bipartiteCombine (hLR : H.IsFullBipartition L R) {X : W → Type*}
    (x : ∀ i : L, X i.1) (z : ∀ j : R, X j.1) (w : W) : X w := by
  classical
  exact if hw : w ∈ L then x ⟨w, hw⟩ else z ⟨w, hLR.notMem_left_iff.mp hw⟩

@[simp]
theorem bipartiteCombine_left (hLR : H.IsFullBipartition L R) {X : W → Type*}
    (x : ∀ i : L, X i.1) (z : ∀ j : R, X j.1) (i : L) :
    bipartiteCombine hLR x z i.1 = x i := by
  classical simp [bipartiteCombine, i.2]

@[simp]
theorem bipartiteCombine_right (hLR : H.IsFullBipartition L R) {X : W → Type*}
    (x : ∀ i : L, X i.1) (z : ∀ j : R, X j.1) (j : R) :
    bipartiteCombine hLR x z j.1 = z j := by
  classical
  have hnotL : j.1 ∉ L := Set.disjoint_right.mp hLR.disjoint j.2
  simp [bipartiteCombine, hnotL]

@[simp]
theorem bipartiteCombine_restrict (hLR : H.IsFullBipartition L R) {X : W → Type*}
    (u : ∀ w : W, X w) :
    bipartiteCombine hLR (fun i ↦ u i.1) (fun j ↦ u j.1) = u := by
  ext w; classical
  by_cases hw : w ∈ L
  · exact bipartiteCombine_left hLR _ _ ⟨w, hw⟩
  · exact bipartiteCombine_right hLR _ _ ⟨w, hLR.notMem_left_iff.mp hw⟩

end BipartiteEndpoints

/-! ### Canonical Bipartite Two-Block Formulation -/

section BipartiteTwoBlock

variable {W : Type*} {H : SimpleGraph W} {L R : Set W} [Fintype L] [Fintype R]
  {X : W → Type*} {Ye : H.edgeSet → Type*}
  [∀ w, AddCommGroup (X w)] [∀ w, Module ℝ (X w)]
  [∀ e, AddCommGroup (Ye e)] [∀ e, Module ℝ (Ye e)]

/-- Canonical `TwoBlockProblem` Eq. (12) (`main.tex` lines 598--611)
induced by a `GraphProblem` on a bipartite graph `H` with `hLR : H.IsFullBipartition L R`. -/
noncomputable def bipartiteToTwoBlockProblem (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (domX : ∀ w, Set (X w)) :
    TwoBlockProblem (∀ i : L, X i.1) (∀ j : R, X j.1)
      (PiLp 2 (fun e : H.edgeSet ↦ Ye e)) where
  f x := ∑ i : L, gp.f i.1 (x i)
  h z := ∑ j : R, gp.f j.1 (z j)
  X := { x | ∀ i : L, x i ∈ domX i.1 }
  Z := { z | ∀ j : R, z j ∈ domX j.1 }
  A :=
    { toFun := fun x ↦
        WithLp.toLp 2 (fun e ↦ gp.Q e (leftEndpoint hLR e).1 (x (leftEndpoint hLR e)))
      map_add' := fun x₁ x₂ ↦ by
        ext e
        exact map_add (gp.Q e (leftEndpoint hLR e).1)
          (x₁ (leftEndpoint hLR e)) (x₂ (leftEndpoint hLR e))
      map_smul' := fun c x ↦ by
        ext e
        exact map_smul (gp.Q e (leftEndpoint hLR e).1) c (x (leftEndpoint hLR e)) }
  B :=
    { toFun := fun z ↦
        WithLp.toLp 2 (fun e ↦ gp.Q e (rightEndpoint hLR e).1 (z (rightEndpoint hLR e)))
      map_add' := fun z₁ z₂ ↦ by
        ext e
        exact map_add (gp.Q e (rightEndpoint hLR e).1)
          (z₁ (rightEndpoint hLR e)) (z₂ (rightEndpoint hLR e))
      map_smul' := fun c z ↦ by
        ext e
        exact map_smul (gp.Q e (rightEndpoint hLR e).1) c (z (rightEndpoint hLR e)) }
  b := WithLp.toLp 2 gp.b

@[simp]
theorem bipartiteToTwoBlockProblem_f_apply (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (domX : ∀ w, Set (X w)) (x : ∀ i : L, X i.1) :
    (bipartiteToTwoBlockProblem hLR gp domX).f x = ∑ i : L, gp.f i.1 (x i) := by rfl

@[simp]
theorem bipartiteToTwoBlockProblem_h_apply (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (domX : ∀ w, Set (X w)) (z : ∀ j : R, X j.1) :
    (bipartiteToTwoBlockProblem hLR gp domX).h z = ∑ j : R, gp.f j.1 (z j) := by rfl

@[simp]
theorem bipartiteToTwoBlockProblem_A_ofLp (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (domX : ∀ w, Set (X w)) (x : ∀ i : L, X i.1) (e : H.edgeSet) :
    ((bipartiteToTwoBlockProblem hLR gp domX).A x).ofLp e =
      gp.Q e (leftEndpoint hLR e).1 (x (leftEndpoint hLR e)) := by rfl

@[simp]
theorem bipartiteToTwoBlockProblem_B_ofLp (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (domX : ∀ w, Set (X w)) (z : ∀ j : R, X j.1) (e : H.edgeSet) :
    ((bipartiteToTwoBlockProblem hLR gp domX).B z).ofLp e =
      gp.Q e (rightEndpoint hLR e).1 (z (rightEndpoint hLR e)) := by rfl

@[simp]
theorem bipartiteToTwoBlockProblem_b_ofLp (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (domX : ∀ w, Set (X w)) (e : H.edgeSet) :
    (bipartiteToTwoBlockProblem hLR gp domX).b.ofLp e = gp.b e := by rfl

theorem mem_bipartiteToTwoBlockProblem_X_iff (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (domX : ∀ w, Set (X w)) (x : ∀ i : L, X i.1) :
    x ∈ (bipartiteToTwoBlockProblem hLR gp domX).X ↔ ∀ i : L, x i ∈ domX i.1 := by rfl

theorem mem_bipartiteToTwoBlockProblem_Z_iff (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (domX : ∀ w, Set (X w)) (z : ∀ j : R, X j.1) :
    z ∈ (bipartiteToTwoBlockProblem hLR gp domX).Z ↔ ∀ j : R, z j ∈ domX j.1 := by rfl

/-- Equivalence of primal feasibility between `bipartiteToTwoBlockProblem hLR gp domX` and `gp`
when each nodal nonsmooth term is `VariationalAnalysis.charIndicator (domX w)`. -/
theorem bipartiteToTwoBlockProblem_isFeasible_iff (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (domX : ∀ w, Set (X w))
    (hg : ∀ w, gp.g w = VariationalAnalysis.charIndicator (domX w))
    (x : ∀ i : L, X i.1) (z : ∀ j : R, X j.1) :
    (bipartiteToTwoBlockProblem hLR gp domX).IsFeasible x z ↔
      gp.IsFeasible (bipartiteCombine hLR x z) := by
  rw [TwoBlockProblem.isFeasible_iff, GraphProblem.isFeasible_iff,
    mem_bipartiteToTwoBlockProblem_X_iff, mem_bipartiteToTwoBlockProblem_Z_iff]
  have hedge : (bipartiteToTwoBlockProblem hLR gp domX).A x +
        (bipartiteToTwoBlockProblem hLR gp domX).B z =
        (bipartiteToTwoBlockProblem hLR gp domX).b ↔
      gp.IsEdgeFeasible (bipartiteCombine hLR x z) := by
    rw [GraphProblem.isEdgeFeasible_def]
    refine ⟨fun hAB e w₁ w₂ hw ↦ ?_, fun hgp ↦ ?_⟩
    · have heq :
          gp.Q e (leftEndpoint hLR e).1 (x (leftEndpoint hLR e)) +
            gp.Q e (rightEndpoint hLR e).1 (z (rightEndpoint hLR e)) = gp.b e :=
        congrFun (congrArg WithLp.ofLp hAB) e
      rcases Sym2.eq_iff.mp (hw.symm.trans (sym2_eq_leftEndpoint_rightEndpoint hLR e)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [bipartiteCombine_left, bipartiteCombine_right]
        exact heq
      · rw [bipartiteCombine_left, bipartiteCombine_right, add_comm]
        exact heq
    · apply WithLp.ofLp_injective 2
      funext e
      rw [WithLp.ofLp_add, Pi.add_apply, bipartiteToTwoBlockProblem_A_ofLp,
        bipartiteToTwoBlockProblem_B_ofLp, bipartiteToTwoBlockProblem_b_ofLp]
      have h := hgp e (leftEndpoint hLR e).1 (rightEndpoint hLR e).1
        (sym2_eq_leftEndpoint_rightEndpoint hLR e)
      rwa [bipartiteCombine_left, bipartiteCombine_right] at h
  have hdom : ((∀ i : L, x i ∈ domX i.1) ∧ ∀ j : R, z j ∈ domX j.1) ↔
      ∀ w, gp.g w (bipartiteCombine hLR x z w) ≠ ⊤ := by
    simp only [hg, ne_eq, VariationalAnalysis.charIndicator_eq_top_iff, not_not]
    refine ⟨fun ⟨hx, hz⟩ w ↦ ?_, fun hall ↦
      ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
    · by_cases hw : w ∈ L
      · change bipartiteCombine hLR x z (⟨w, hw⟩ : L).1 ∈ domX _
        rw [bipartiteCombine_left]
        exact hx ⟨w, hw⟩
      · have hwR : w ∈ R := hLR.notMem_left_iff.mp hw
        change bipartiteCombine hLR x z (⟨w, hwR⟩ : R).1 ∈ domX _
        rw [bipartiteCombine_right]
        exact hz ⟨w, hwR⟩
    · rw [← bipartiteCombine_left hLR x z i]
      exact hall i.1
    · rw [← bipartiteCombine_right hLR x z j]
      exact hall j.1
  exact and_congr hedge hdom

private lemma sum_coe_real_to_ereal {α : Type*} (s : Finset α) (φ : α → ℝ) :
    ∑ a ∈ s, (φ a : EReal) = ((∑ a ∈ s, φ a : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

/-- Objective identity between `bipartiteToTwoBlockProblem hLR gp domX` and `gp` on domain-feasible
points `(x, z)`. -/
theorem bipartiteToTwoBlockProblem_objective_eq [Fintype W] (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (domX : ∀ w, Set (X w))
    (hg : ∀ w, gp.g w = VariationalAnalysis.charIndicator (domX w))
    {x : ∀ i : L, X i.1} {z : ∀ j : R, X j.1}
    (hx : x ∈ (bipartiteToTwoBlockProblem hLR gp domX).X)
    (hz : z ∈ (bipartiteToTwoBlockProblem hLR gp domX).Z) :
    gp.objective (bipartiteCombine hLR x z) =
      (((bipartiteToTwoBlockProblem hLR gp domX).objective x z : ℝ) : EReal) := by
  classical
  rw [GraphProblem.objective_def, TwoBlockProblem.objective_apply]
  have hmem : ∀ w, bipartiteCombine hLR x z w ∈ domX w := fun w ↦ by
    by_cases hw : w ∈ L
    · simpa [bipartiteCombine_left hLR x z ⟨w, hw⟩] using hx ⟨w, hw⟩
    · have hwR : w ∈ R := hLR.notMem_left_iff.mp hw
      simpa [bipartiteCombine_right hLR x z ⟨w, hwR⟩] using hz ⟨w, hwR⟩
  have hterm : ∀ w, (gp.f w (bipartiteCombine hLR x z w) : EReal) +
      gp.g w (bipartiteCombine hLR x z w) = (gp.f w (bipartiteCombine hLR x z w) : EReal) :=
    fun w ↦ by rw [hg w, VariationalAnalysis.charIndicator_of_mem (hmem w), add_zero]
  simp_rw [hterm, sum_coe_real_to_ereal]
  congr 1
  have hdisj := hLR.disjoint
  have hunion := hLR.union_eq
  let sL : Finset W := (Finset.univ : Finset L).map ⟨Subtype.val, Subtype.val_injective⟩
  let sR : Finset W := (Finset.univ : Finset R).map ⟨Subtype.val, Subtype.val_injective⟩
  have hdisj_fin : Disjoint sL sR := Finset.disjoint_left.mpr fun w hwL hwR ↦ by
    rcases Finset.mem_map.mp hwL with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hwR with ⟨j, _, hj⟩
    change j.1 = i.1 at hj
    exact Set.disjoint_left.mp hdisj i.2 (hj ▸ j.2)
  have huniv_eq : (Finset.univ : Finset W) = sL.disjUnion sR hdisj_fin := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_disjUnion, Finset.mem_map, Function.Embedding.coeFn_mk,
      true_and, true_iff, sL, sR]
    exact (hunion ▸ Set.mem_univ w).imp (fun hwL ↦ ⟨⟨w, hwL⟩, rfl⟩) (fun hwR ↦ ⟨⟨w, hwR⟩, rfl⟩)
  rw [huniv_eq, Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
  simp

/-- Equivalence of global optimality between `bipartiteToTwoBlockProblem hLR gp domX` and `gp`
when each nodal nonsmooth term is `VariationalAnalysis.charIndicator (domX w)`. -/
theorem bipartiteToTwoBlockProblem_isOptimal_iff [Fintype W] (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (domX : ∀ w, Set (X w))
    (hg : ∀ w, gp.g w = VariationalAnalysis.charIndicator (domX w))
    (x : ∀ i : L, X i.1) (z : ∀ j : R, X j.1) :
    (bipartiteToTwoBlockProblem hLR gp domX).IsOptimal x z ↔
      x ∈ (bipartiteToTwoBlockProblem hLR gp domX).X ∧
        z ∈ (bipartiteToTwoBlockProblem hLR gp domX).Z ∧
        gp.IsOptimal (bipartiteCombine hLR x z) := by
  classical
  let p := bipartiteToTwoBlockProblem hLR gp domX
  rw [TwoBlockProblem.isOptimal_iff, GraphProblem.isOptimal_iff]
  constructor
  · rintro ⟨hfeas, hmin⟩
    have hgp_feas := (bipartiteToTwoBlockProblem_isFeasible_iff hLR gp domX hg x z).mp hfeas
    rcases (TwoBlockProblem.isFeasible_iff p x z).mp hfeas with ⟨_, hx, hz⟩
    refine ⟨hx, hz, ((GraphProblem.isFeasible_iff gp _).mp hgp_feas).1, fun u' hu' ↦ ?_⟩
    by_cases hdom : ∀ w, u' w ∈ domX w
    · have hu'_feas : gp.IsFeasible u' := (GraphProblem.isFeasible_iff gp u').mpr
        ⟨hu', fun w ↦ by
          rw [hg w, ne_eq, VariationalAnalysis.charIndicator_eq_top_iff, not_not]; exact hdom w⟩
      have hp_feas' : p.IsFeasible (fun i ↦ u' i.1) (fun j ↦ u' j.1) := by
        rwa [bipartiteToTwoBlockProblem_isFeasible_iff hLR gp domX hg, bipartiteCombine_restrict]
      rw [bipartiteToTwoBlockProblem_objective_eq hLR gp domX hg hx hz,
        ← bipartiteCombine_restrict hLR u',
        bipartiteToTwoBlockProblem_objective_eq hLR gp domX hg (fun i ↦ hdom i.1)
          (fun j ↦ hdom j.1), EReal.coe_le_coe_iff]
      exact hmin _ _ hp_feas'
    · push Not at hdom
      rcases hdom with ⟨w₀, hw₀⟩
      have htop : gp.objective u' = ⊤ := by
        rw [GraphProblem.objective_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ w₀),
          hg w₀, VariationalAnalysis.charIndicator_of_notMem hw₀, EReal.coe_add_top]
        have hge : ((∑ w ∈ Finset.univ.erase w₀, gp.f w (u' w) : ℝ) : EReal) ≤
            ∑ w ∈ Finset.univ.erase w₀, ((gp.f w (u' w) : EReal) + gp.g w (u' w)) := by
          rw [← sum_coe_real_to_ereal]
          exact Finset.sum_le_sum fun w _ ↦ by
            rw [hg w]; exact le_add_of_nonneg_right (VariationalAnalysis.charIndicator_nonneg _ _)
        exact EReal.top_add_of_ne_bot (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hge)
      rw [htop]; exact le_top
  · rintro ⟨hx, hz, hedge, hmin⟩
    have hdom_all : ∀ w, gp.g w (bipartiteCombine hLR x z w) ≠ ⊤ := fun w ↦ by
      rw [hg w, ne_eq, VariationalAnalysis.charIndicator_eq_top_iff, not_not]
      by_cases hw : w ∈ L
      · simpa [bipartiteCombine_left hLR x z ⟨w, hw⟩] using hx ⟨w, hw⟩
      · have hwR : w ∈ R := hLR.notMem_left_iff.mp hw
        simpa [bipartiteCombine_right hLR x z ⟨w, hwR⟩] using hz ⟨w, hwR⟩
    refine ⟨(bipartiteToTwoBlockProblem_isFeasible_iff hLR gp domX hg x z).mpr
      ((GraphProblem.isFeasible_iff gp _).mpr ⟨hedge, hdom_all⟩), fun x' z' hfeas' ↦ ?_⟩
    rcases (TwoBlockProblem.isFeasible_iff p x' z').mp hfeas' with ⟨_, hx', hz'⟩
    have hgp_feas' := (bipartiteToTwoBlockProblem_isFeasible_iff hLR gp domX hg x' z').mp hfeas'
    have hle :=
      hmin (bipartiteCombine hLR x' z') ((GraphProblem.isFeasible_iff gp _).mp hgp_feas').1
    rwa [bipartiteToTwoBlockProblem_objective_eq hLR gp domX hg hx hz,
      bipartiteToTwoBlockProblem_objective_eq hLR gp domX hg hx' hz', EReal.coe_le_coe_iff] at hle

/-- Extended-real left-partition objective
$\sum_{i \in L} (f_i(x_i) + g_i(x_i))$ for Eq. (12)
(`main.tex` lines 604--606) with arbitrary nodal nonsmooth terms `gp.g`. -/
noncomputable def bipartiteLeftErealObj (gp : GraphProblem W H X Ye)
    (x : ∀ i : L, X i.1) : EReal :=
  ∑ i : L, ((gp.f i.1 (x i) : EReal) + gp.g i.1 (x i))

/-- Extended-real right-partition objective
$\sum_{j \in R} (f_j(z_j) + g_j(z_j))$ for Eq. (12)
(`main.tex` lines 604--606) with arbitrary nodal nonsmooth terms `gp.g`. -/
noncomputable def bipartiteRightErealObj (gp : GraphProblem W H X Ye)
    (z : ∀ j : R, X j.1) : EReal :=
  ∑ j : R, ((gp.f j.1 (z j) : EReal) + gp.g j.1 (z j))

theorem bipartiteLeftErealObj_def (gp : GraphProblem W H X Ye) (x : ∀ i : L, X i.1) :
    bipartiteLeftErealObj gp x = ∑ i : L, ((gp.f i.1 (x i) : EReal) + gp.g i.1 (x i)) := by
  rfl

theorem bipartiteRightErealObj_def (gp : GraphProblem W H X Ye) (z : ∀ j : R, X j.1) :
    bipartiteRightErealObj gp z = ∑ j : R, ((gp.f j.1 (z j) : EReal) + gp.g j.1 (z j)) := by
  rfl

/-- Coupling constraint equivalence $A x + B z = b \iff \mathrm{IsEdgeFeasible}$ for any
`GraphProblem`, independent of the nonsmooth terms `gp.g`. -/
theorem bipartiteToTwoBlockProblem_isEdgeFeasible_iff (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (domX : ∀ w, Set (X w))
    (x : ∀ i : L, X i.1) (z : ∀ j : R, X j.1) :
    (bipartiteToTwoBlockProblem hLR gp domX).A x +
        (bipartiteToTwoBlockProblem hLR gp domX).B z =
        (bipartiteToTwoBlockProblem hLR gp domX).b ↔
      gp.IsEdgeFeasible (bipartiteCombine hLR x z) := by
  rw [GraphProblem.isEdgeFeasible_def]
  refine ⟨fun hAB e w₁ w₂ hw ↦ ?_, fun hgp ↦ ?_⟩
  · have heq :
        gp.Q e (leftEndpoint hLR e).1 (x (leftEndpoint hLR e)) +
          gp.Q e (rightEndpoint hLR e).1 (z (rightEndpoint hLR e)) = gp.b e :=
      congrFun (congrArg WithLp.ofLp hAB) e
    rcases Sym2.eq_iff.mp (hw.symm.trans (sym2_eq_leftEndpoint_rightEndpoint hLR e)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [bipartiteCombine_left, bipartiteCombine_right]
      exact heq
    · rw [bipartiteCombine_left, bipartiteCombine_right, add_comm]
      exact heq
  · apply WithLp.ofLp_injective 2
    funext e
    rw [WithLp.ofLp_add, Pi.add_apply, bipartiteToTwoBlockProblem_A_ofLp,
      bipartiteToTwoBlockProblem_B_ofLp, bipartiteToTwoBlockProblem_b_ofLp]
    have h := hgp e (leftEndpoint hLR e).1 (rightEndpoint hLR e).1
      (sym2_eq_leftEndpoint_rightEndpoint hLR e)
    rwa [bipartiteCombine_left, bipartiteCombine_right] at h

/-- General primal feasibility equivalence for Eq. (12) without
specializing `gp.g` to `charIndicator`. -/
theorem bipartiteEreal_isFeasible_iff (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (x : ∀ i : L, X i.1) (z : ∀ j : R, X j.1) :
    let p := bipartiteToTwoBlockProblem hLR gp (fun _ ↦ Set.univ)
    (p.A x + p.B z = p.b ∧ (∀ i : L, gp.g i.1 (x i) ≠ ⊤) ∧
        (∀ j : R, gp.g j.1 (z j) ≠ ⊤)) ↔
      gp.IsFeasible (bipartiteCombine hLR x z) := by
  intro p
  rw [GraphProblem.isFeasible_iff, bipartiteToTwoBlockProblem_isEdgeFeasible_iff]
  refine and_congr Iff.rfl ⟨fun ⟨hx, hz⟩ w ↦ ?_, fun hall ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · by_cases hw : w ∈ L
    · change gp.g (⟨w, hw⟩ : L).1 (bipartiteCombine hLR x z (⟨w, hw⟩ : L).1) ≠ ⊤
      rw [bipartiteCombine_left]
      exact hx ⟨w, hw⟩
    · have hwR : w ∈ R := hLR.notMem_left_iff.mp hw
      change gp.g (⟨w, hwR⟩ : R).1 (bipartiteCombine hLR x z (⟨w, hwR⟩ : R).1) ≠ ⊤
      rw [bipartiteCombine_right]
      exact hz ⟨w, hwR⟩
  · rw [← bipartiteCombine_left hLR x z i]
    exact hall i.1
  · rw [← bipartiteCombine_right hLR x z j]
    exact hall j.1

/-- General extended-real objective decomposition
`gp.objective (bipartiteCombine hLR x z) = bipartiteLeftErealObj gp x + bipartiteRightErealObj gp z`
for arbitrary `gp.g` (Eq. (12), `main.tex` lines 604--606). -/
theorem bipartiteEreal_objective_eq [Fintype W] (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (x : ∀ i : L, X i.1) (z : ∀ j : R, X j.1) :
    gp.objective (bipartiteCombine hLR x z) =
      bipartiteLeftErealObj gp x + bipartiteRightErealObj gp z := by
  classical
  rw [GraphProblem.objective_def, bipartiteLeftErealObj_def, bipartiteRightErealObj_def]
  have hdisj := hLR.disjoint
  have hunion := hLR.union_eq
  let sL : Finset W := (Finset.univ : Finset L).map ⟨Subtype.val, Subtype.val_injective⟩
  let sR : Finset W := (Finset.univ : Finset R).map ⟨Subtype.val, Subtype.val_injective⟩
  have hdisj_fin : Disjoint sL sR := Finset.disjoint_left.mpr fun w hwL hwR ↦ by
    rcases Finset.mem_map.mp hwL with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hwR with ⟨j, _, hj⟩
    change j.1 = i.1 at hj
    exact Set.disjoint_left.mp hdisj i.2 (hj ▸ j.2)
  have huniv_eq : (Finset.univ : Finset W) = sL.disjUnion sR hdisj_fin := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_disjUnion, Finset.mem_map, Function.Embedding.coeFn_mk,
      true_and, true_iff, sL, sR]
    exact (hunion ▸ Set.mem_univ w).imp (fun hwL ↦ ⟨⟨w, hwL⟩, rfl⟩) (fun hwR ↦ ⟨⟨w, hwR⟩, rfl⟩)
  rw [huniv_eq, Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
  simp

/-- General global optimality equivalence for Eq. (12)
(`main.tex` lines 601--611) with arbitrary nodal nonsmooth terms `gp.g : ∀ w, X w → EReal`,
without specializing to `VariationalAnalysis.charIndicator`. -/
theorem bipartiteEreal_isOptimal_iff [Fintype W] (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (x : ∀ i : L, X i.1) (z : ∀ j : R, X j.1) :
    let p := bipartiteToTwoBlockProblem hLR gp (fun _ ↦ Set.univ)
    (p.A x + p.B z = p.b ∧
      ∀ x' z', p.A x' + p.B z' = p.b →
        bipartiteLeftErealObj gp x + bipartiteRightErealObj gp z ≤
          bipartiteLeftErealObj gp x' + bipartiteRightErealObj gp z') ↔
      gp.IsOptimal (bipartiteCombine hLR x z) := by
  intro p
  rw [GraphProblem.isOptimal_iff, bipartiteToTwoBlockProblem_isEdgeFeasible_iff]
  constructor
  · rintro ⟨hedge, hmin⟩
    refine ⟨hedge, fun u' hu' ↦ ?_⟩
    have hp : p.A (fun i ↦ u' i.1) + p.B (fun j ↦ u' j.1) = p.b :=
      (bipartiteToTwoBlockProblem_isEdgeFeasible_iff hLR gp _ _ _).mpr
        (by rwa [bipartiteCombine_restrict])
    rw [bipartiteEreal_objective_eq hLR gp x z, ← bipartiteCombine_restrict hLR u',
      bipartiteEreal_objective_eq hLR gp (fun i ↦ u' i.1) (fun j ↦ u' j.1)]
    exact hmin _ _ hp
  · rintro ⟨hedge, hmin⟩
    refine ⟨hedge, fun x' z' hp' ↦ ?_⟩
    have hu' : gp.IsEdgeFeasible (bipartiteCombine hLR x' z') :=
      (bipartiteToTwoBlockProblem_isEdgeFeasible_iff hLR gp _ _ _).mp hp'
    simpa only [bipartiteEreal_objective_eq] using hmin (bipartiteCombine hLR x' z') hu'

end BipartiteTwoBlock

/-! ### Incident Edges and Parallel ADMM Subproblem Separability -/

section IncidentEdges

variable {W : Type*} {H : SimpleGraph W} [Fintype H.edgeSet] {L R : Set W}

/-- Finset of coupling edges incident to left-block vertex `i : L`. -/
noncomputable def incidentLeftEdges (hLR : H.IsFullBipartition L R) (i : L) : Finset H.edgeSet :=
  by classical exact Finset.univ.filter (fun e ↦ leftEndpoint hLR e = i)

/-- Finset of coupling edges incident to right-block vertex `j : R`. -/
noncomputable def incidentRightEdges (hLR : H.IsFullBipartition L R) (j : R) : Finset H.edgeSet :=
  by classical exact Finset.univ.filter (fun e ↦ rightEndpoint hLR e = j)

@[simp]
theorem mem_incidentLeftEdges_iff (hLR : H.IsFullBipartition L R) (i : L) (e : H.edgeSet) :
    e ∈ incidentLeftEdges hLR i ↔ leftEndpoint hLR e = i := by
  classical simp [incidentLeftEdges]

theorem mem_incidentLeftEdges_iff_mem_sym2 (hLR : H.IsFullBipartition L R) (i : L)
    (e : H.edgeSet) : e ∈ incidentLeftEdges hLR i ↔ i.1 ∈ (e : Sym2 W) := by
  rw [mem_incidentLeftEdges_iff]
  exact ⟨fun h ↦ h ▸ leftEndpoint_mem hLR e, fun h ↦ (eq_leftEndpoint_of_mem hLR e h).symm⟩

@[simp]
theorem mem_incidentRightEdges_iff (hLR : H.IsFullBipartition L R) (j : R) (e : H.edgeSet) :
    e ∈ incidentRightEdges hLR j ↔ rightEndpoint hLR e = j := by
  classical simp [incidentRightEdges]

theorem mem_incidentRightEdges_iff_mem_sym2 (hLR : H.IsFullBipartition L R) (j : R)
    (e : H.edgeSet) : e ∈ incidentRightEdges hLR j ↔ j.1 ∈ (e : Sym2 W) := by
  rw [mem_incidentRightEdges_iff]
  exact ⟨fun h ↦ h ▸ rightEndpoint_mem hLR e, fun h ↦ (eq_rightEndpoint_of_mem hLR e h).symm⟩

end IncidentEdges

section BipartiteTwoBlockAndSeparability

variable {W : Type*} {H : SimpleGraph W} [Fintype H.edgeSet] {L R : Set W}
  {X : W → Type*} {Ye : H.edgeSet → Type*}
  [∀ w, AddCommGroup (X w)] [∀ w, Module ℝ (X w)]
  [∀ e, NormedAddCommGroup (Ye e)] [∀ e, InnerProductSpace ℝ (Ye e)]

/-- Local nodal augmented Lagrangian term for left-partition node `i : L`
(`main.tex` lines 268, 615--620). -/
noncomputable def localLeftAugLag (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (ρ : ℝ) (i : L) (x_i : X i.1) (z : ∀ j : R, X j.1)
    (lam : PiLp 2 (fun e : H.edgeSet ↦ Ye e)) : ℝ :=
  gp.f i.1 x_i + ∑ e ∈ incidentLeftEdges hLR i,
    (⟪lam.ofLp e,
        gp.Q e i.1 x_i + gp.Q e (rightEndpoint hLR e).1 (z (rightEndpoint hLR e)) - gp.b e⟫_ℝ +
      (ρ / 2) *
        ‖gp.Q e i.1 x_i + gp.Q e (rightEndpoint hLR e).1 (z (rightEndpoint hLR e)) - gp.b e‖ ^ 2)

/-- Local nodal augmented Lagrangian term for right-partition node `j : R`
(`main.tex` lines 268, 615--620). -/
noncomputable def localRightAugLag (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (ρ : ℝ) (j : R) (x : ∀ i : L, X i.1) (z_j : X j.1)
    (lam : PiLp 2 (fun e : H.edgeSet ↦ Ye e)) : ℝ :=
  gp.f j.1 z_j + ∑ e ∈ incidentRightEdges hLR j,
    (⟪lam.ofLp e,
        gp.Q e (leftEndpoint hLR e).1 (x (leftEndpoint hLR e)) + gp.Q e j.1 z_j - gp.b e⟫_ℝ +
      (ρ / 2) *
        ‖gp.Q e (leftEndpoint hLR e).1 (x (leftEndpoint hLR e)) + gp.Q e j.1 z_j - gp.b e‖ ^ 2)

/-- Unfolding lemma for `localLeftAugLag` for external `module` callers. -/
theorem localLeftAugLag_eq (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (ρ : ℝ) (i : L) (x_i : X i.1) (z : ∀ j : R, X j.1)
    (lam : PiLp 2 (fun e : H.edgeSet ↦ Ye e)) :
    localLeftAugLag hLR gp ρ i x_i z lam =
      gp.f i.1 x_i + ∑ e ∈ incidentLeftEdges hLR i,
        (⟪lam.ofLp e,
            gp.Q e i.1 x_i + gp.Q e (rightEndpoint hLR e).1 (z (rightEndpoint hLR e)) - gp.b e⟫_ℝ +
          (ρ / 2) *
            ‖gp.Q e i.1 x_i +
              gp.Q e (rightEndpoint hLR e).1 (z (rightEndpoint hLR e)) - gp.b e‖ ^ 2) := by
  rfl

/-- Unfolding lemma for `localRightAugLag` for external `module` callers. -/
theorem localRightAugLag_eq (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (ρ : ℝ) (j : R) (x : ∀ i : L, X i.1) (z_j : X j.1)
    (lam : PiLp 2 (fun e : H.edgeSet ↦ Ye e)) :
    localRightAugLag hLR gp ρ j x z_j lam =
      gp.f j.1 z_j + ∑ e ∈ incidentRightEdges hLR j,
        (⟪lam.ofLp e,
            gp.Q e (leftEndpoint hLR e).1 (x (leftEndpoint hLR e)) + gp.Q e j.1 z_j - gp.b e⟫_ℝ +
          (ρ / 2) *
            ‖gp.Q e (leftEndpoint hLR e).1 (x (leftEndpoint hLR e)) +
              gp.Q e j.1 z_j - gp.b e‖ ^ 2) := by
  rfl

variable [Fintype L] [Fintype R]

private lemma augLag_penalty_eq_fiberwise {α : Type*} [Fintype α] [DecidableEq α]
    (hLR : H.IsFullBipartition L R) (gp : GraphProblem W H X Ye) (domX : ∀ w, Set (X w))
    (ρ : ℝ) (x : ∀ i : L, X i.1) (z : ∀ j : R, X j.1) (lam : PiLp 2 (fun e : H.edgeSet ↦ Ye e))
    (ep : H.edgeSet → α) :
    let p := bipartiteToTwoBlockProblem hLR gp domX
    ⟪lam, p.A x + p.B z - p.b⟫_ℝ + (ρ / 2) * ‖p.A x + p.B z - p.b‖ ^ 2 =
      ∑ a : α, ∑ e ∈ Finset.univ.filter (fun e ↦ ep e = a),
        (⟪lam.ofLp e,
            gp.Q e (leftEndpoint hLR e).1 (x (leftEndpoint hLR e)) +
              gp.Q e (rightEndpoint hLR e).1 (z (rightEndpoint hLR e)) - gp.b e⟫_ℝ +
          (ρ / 2) *
            ‖gp.Q e (leftEndpoint hLR e).1 (x (leftEndpoint hLR e)) +
              gp.Q e (rightEndpoint hLR e).1 (z (rightEndpoint hLR e)) - gp.b e‖ ^ 2) := by
  intro p
  have hnorm : ‖p.A x + p.B z - p.b‖ ^ 2 = ∑ e : H.edgeSet, ‖(p.A x + p.B z - p.b).ofLp e‖ ^ 2 :=
    PiLp.norm_sq_eq_of_L2 (fun e : H.edgeSet ↦ Ye e) (p.A x + p.B z - p.b)
  rw [PiLp.inner_apply, hnorm, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := ep)
    (fun _ _ ↦ Finset.mem_univ _) _).symm

/-- Exact decomposition of the global augmented Lagrangian across left-partition nodes `i : L`. -/
theorem augLagrangian_eq_sum_localLeftAugLag (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (domX : ∀ w, Set (X w)) (ρ : ℝ)
    (x : ∀ i : L, X i.1) (z : ∀ j : R, X j.1) (lam : PiLp 2 (fun e : H.edgeSet ↦ Ye e)) :
    (bipartiteToTwoBlockProblem hLR gp domX).augLagrangian ρ x z lam =
      (∑ i : L, localLeftAugLag hLR gp ρ i (x i) z lam) +
        (bipartiteToTwoBlockProblem hLR gp domX).h z := by
  classical
  rw [TwoBlockProblem.augLagrangian_def, add_assoc,
    augLag_penalty_eq_fiberwise hLR gp domX ρ x z lam (leftEndpoint hLR)]
  have hloc : ∀ i : L, localLeftAugLag hLR gp ρ i (x i) z lam =
      gp.f i.1 (x i) + ∑ e ∈ Finset.univ.filter (fun e ↦ leftEndpoint hLR e = i),
        (⟪lam.ofLp e, gp.Q e (leftEndpoint hLR e).1 (x (leftEndpoint hLR e)) +
            gp.Q e (rightEndpoint hLR e).1 (z (rightEndpoint hLR e)) - gp.b e⟫_ℝ +
          (ρ / 2) * ‖gp.Q e (leftEndpoint hLR e).1 (x (leftEndpoint hLR e)) +
            gp.Q e (rightEndpoint hLR e).1 (z (rightEndpoint hLR e)) - gp.b e‖ ^ 2) := fun i ↦ by
    unfold localLeftAugLag
    congr 1
    refine Finset.sum_congr (by ext e; simp) fun e he ↦ ?_
    rw [(Finset.mem_filter.mp he).2]
  simp_rw [hloc, Finset.sum_add_distrib]
  have hf : (bipartiteToTwoBlockProblem hLR gp domX).f x = ∑ i : L, gp.f i.1 (x i) := rfl
  linarith [hf]

/-- Exact decomposition of the global augmented Lagrangian across right-partition nodes `j : R`. -/
theorem augLagrangian_eq_sum_localRightAugLag (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (domX : ∀ w, Set (X w)) (ρ : ℝ)
    (x : ∀ i : L, X i.1) (z : ∀ j : R, X j.1) (lam : PiLp 2 (fun e : H.edgeSet ↦ Ye e)) :
    (bipartiteToTwoBlockProblem hLR gp domX).augLagrangian ρ x z lam =
      (bipartiteToTwoBlockProblem hLR gp domX).f x +
        ∑ j : R, localRightAugLag hLR gp ρ j x (z j) lam := by
  classical
  rw [TwoBlockProblem.augLagrangian_def, add_assoc,
    augLag_penalty_eq_fiberwise hLR gp domX ρ x z lam (rightEndpoint hLR)]
  have hloc : ∀ j : R, localRightAugLag hLR gp ρ j x (z j) lam =
      gp.f j.1 (z j) + ∑ e ∈ Finset.univ.filter (fun e ↦ rightEndpoint hLR e = j),
        (⟪lam.ofLp e, gp.Q e (leftEndpoint hLR e).1 (x (leftEndpoint hLR e)) +
            gp.Q e (rightEndpoint hLR e).1 (z (rightEndpoint hLR e)) - gp.b e⟫_ℝ +
          (ρ / 2) * ‖gp.Q e (leftEndpoint hLR e).1 (x (leftEndpoint hLR e)) +
            gp.Q e (rightEndpoint hLR e).1 (z (rightEndpoint hLR e)) - gp.b e‖ ^ 2) := fun j ↦ by
    unfold localRightAugLag
    congr 1
    refine Finset.sum_congr (by ext e; simp) fun e he ↦ ?_
    rw [(Finset.mem_filter.mp he).2]
  simp_rw [hloc, Finset.sum_add_distrib]
  have hh : (bipartiteToTwoBlockProblem hLR gp domX).h z = ∑ j : R, gp.f j.1 (z j) := rfl
  linarith [hh]

private lemma isMinOn_pi_sum_add_const_iff {α : Type*} [Fintype α] {β : α → Type*}
    (S : ∀ a, Set (β a)) (φ : ∀ a, β a → ℝ) (c : ℝ) {xStar : ∀ a, β a}
    (hxStar : ∀ a, xStar a ∈ S a) :
    IsMinOn (fun x ↦ (∑ a, φ a (x a)) + c) { x | ∀ a, x a ∈ S a } xStar ↔
      ∀ a, IsMinOn (φ a) (S a) (xStar a) := by
  classical
  constructor
  · intro hmin a₀ v hv
    change φ a₀ (xStar a₀) ≤ φ a₀ v
    let x' : ∀ a, β a := Function.update xStar a₀ v
    have hx' : x' ∈ { x : ∀ a, β a | ∀ a, x a ∈ S a } := fun a ↦ by
      by_cases ha : a = a₀
      · subst ha; simpa [x'] using hv
      · simpa [x', ha] using hxStar a
    have hle : (∑ a, φ a (xStar a)) + c ≤ (∑ a, φ a (x' a)) + c := hmin hx'
    have hsum_le : ∑ a, φ a (xStar a) ≤ ∑ a, φ a (x' a) := by linarith
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
      ← Finset.add_sum_erase _ (fun a ↦ φ a (x' a)) (Finset.mem_univ a₀)] at hsum_le
    have herase : ∑ a ∈ Finset.univ.erase a₀, φ a (x' a) =
        ∑ a ∈ Finset.univ.erase a₀, φ a (xStar a) :=
      Finset.sum_congr rfl fun a ha ↦ by simp [x', Finset.ne_of_mem_erase ha]
    rw [herase] at hsum_le
    simp only [x', Function.update_self] at hsum_le
    linarith
  · intro hcoord x hx
    change (∑ a, φ a (xStar a)) + c ≤ (∑ a, φ a (x a)) + c
    linarith [Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ (hcoord a (hx a) : φ a (xStar a) ≤ _)]

/-- Parallel separability of the left ADMM primal update Eq. (4a)
(`main.tex` lines 268, 615--620). -/
theorem admm_left_subproblem_separable (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (domX : ∀ w, Set (X w)) (ρ : ℝ)
    {xStar : ∀ i : L, X i.1} (hxStar : xStar ∈ (bipartiteToTwoBlockProblem hLR gp domX).X)
    (z : ∀ j : R, X j.1) (lam : PiLp 2 (fun e : H.edgeSet ↦ Ye e)) :
    IsMinOn (fun x ↦ (bipartiteToTwoBlockProblem hLR gp domX).augLagrangian ρ x z lam)
      (bipartiteToTwoBlockProblem hLR gp domX).X xStar ↔
      ∀ i : L, IsMinOn (fun x_i ↦ localLeftAugLag hLR gp ρ i x_i z lam) (domX i.1) (xStar i) := by
  have hfun : (fun x ↦ (bipartiteToTwoBlockProblem hLR gp domX).augLagrangian ρ x z lam) =
      fun x ↦ (∑ i : L, localLeftAugLag hLR gp ρ i (x i) z lam) +
        (bipartiteToTwoBlockProblem hLR gp domX).h z :=
    funext fun x ↦ augLagrangian_eq_sum_localLeftAugLag hLR gp domX ρ x z lam
  have hX : (bipartiteToTwoBlockProblem hLR gp domX).X = { x | ∀ i : L, x i ∈ domX i.1 } := rfl
  rw [hfun, hX]
  exact isMinOn_pi_sum_add_const_iff (fun i ↦ domX i.1)
    (fun i x_i ↦ localLeftAugLag hLR gp ρ i x_i z lam) _
    ((mem_bipartiteToTwoBlockProblem_X_iff hLR gp domX xStar).mp hxStar)

/-- Parallel separability of the right ADMM primal update Eq. (4b)
(`main.tex` lines 268, 615--620). -/
theorem admm_right_subproblem_separable (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (domX : ∀ w, Set (X w)) (ρ : ℝ)
    (x : ∀ i : L, X i.1) {zStar : ∀ j : R, X j.1}
    (hzStar : zStar ∈ (bipartiteToTwoBlockProblem hLR gp domX).Z)
    (lam : PiLp 2 (fun e : H.edgeSet ↦ Ye e)) :
    IsMinOn (fun z ↦ (bipartiteToTwoBlockProblem hLR gp domX).augLagrangian ρ x z lam)
      (bipartiteToTwoBlockProblem hLR gp domX).Z zStar ↔
      ∀ j : R, IsMinOn (fun z_j ↦ localRightAugLag hLR gp ρ j x z_j lam) (domX j.1) (zStar j) := by
  have hfun : (fun z ↦ (bipartiteToTwoBlockProblem hLR gp domX).augLagrangian ρ x z lam) =
      fun z ↦ (∑ j : R, localRightAugLag hLR gp ρ j x (z j) lam) +
        (bipartiteToTwoBlockProblem hLR gp domX).f x :=
    funext fun z ↦ by rw [augLagrangian_eq_sum_localRightAugLag, add_comm]
  have hZ : (bipartiteToTwoBlockProblem hLR gp domX).Z = { z | ∀ j : R, z j ∈ domX j.1 } := rfl
  rw [hfun, hZ]
  exact isMinOn_pi_sum_add_const_iff (fun j ↦ domX j.1)
    (fun j z_j ↦ localRightAugLag hLR gp ρ j x z_j lam) _
    ((mem_bipartiteToTwoBlockProblem_Z_iff hLR gp domX zStar).mp hzStar)

/-- Full node- and edge-parallel characterization of one standard ADMM iteration Eq. (4)
on `bipartiteToTwoBlockProblem hLR gp domX`. -/
theorem isADMMStep_bipartiteToTwoBlockProblem_iff (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (domX : ∀ w, Set (X w)) (ρ : ℝ)
    (cur next :
      (∀ i : L, X i.1) × (∀ j : R, X j.1) × PiLp 2 (fun e : H.edgeSet ↦ Ye e)) :
    (bipartiteToTwoBlockProblem hLR gp domX).IsADMMStep ρ cur next ↔
      (∀ i : L, next.1 i ∈ domX i.1) ∧
        (∀ i : L, IsMinOn (fun x_i ↦ localLeftAugLag hLR gp ρ i x_i cur.2.1 cur.2.2)
          (domX i.1) (next.1 i)) ∧
        (∀ j : R, next.2.1 j ∈ domX j.1) ∧
        (∀ j : R, IsMinOn (fun z_j ↦ localRightAugLag hLR gp ρ j next.1 z_j cur.2.2)
          (domX j.1) (next.2.1 j)) ∧
        ∀ e : H.edgeSet, next.2.2.ofLp e = cur.2.2.ofLp e +
          ρ • (gp.Q e (leftEndpoint hLR e).1 (next.1 (leftEndpoint hLR e)) +
            gp.Q e (rightEndpoint hLR e).1 (next.2.1 (rightEndpoint hLR e)) - gp.b e) := by
  rw [TwoBlockProblem.isADMMStep_iff]
  constructor
  · rintro ⟨hx, hminx, hz, hminz, hlam⟩
    refine ⟨(mem_bipartiteToTwoBlockProblem_X_iff hLR gp domX _).mp hx,
      (admm_left_subproblem_separable hLR gp domX ρ hx cur.2.1 cur.2.2).mp hminx,
      (mem_bipartiteToTwoBlockProblem_Z_iff hLR gp domX _).mp hz,
      (admm_right_subproblem_separable hLR gp domX ρ next.1 hz cur.2.2).mp hminz, fun e ↦ ?_⟩
    exact congrFun (congrArg WithLp.ofLp hlam) e
  · rintro ⟨hx, hminx, hz, hminz, hlam⟩
    have hx' : next.1 ∈ (bipartiteToTwoBlockProblem hLR gp domX).X := hx
    have hz' : next.2.1 ∈ (bipartiteToTwoBlockProblem hLR gp domX).Z := hz
    refine ⟨hx', (admm_left_subproblem_separable hLR gp domX ρ hx' cur.2.1 cur.2.2).mpr hminx,
      hz', (admm_right_subproblem_separable hLR gp domX ρ next.1 hz' cur.2.2).mpr hminz, ?_⟩
    apply WithLp.ofLp_injective 2
    funext e
    exact hlam e

/-- Extended-real local augmented Lagrangian term for left-partition node `i : L`
(`main.tex` lines 268, 615--620) with general nonsmooth term `gp.g i.1`. -/
noncomputable def localLeftErealAugLag (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (ρ : ℝ) (i : L) (x_i : X i.1) (z : ∀ j : R, X j.1)
    (lam : PiLp 2 (fun e : H.edgeSet ↦ Ye e)) : EReal :=
  ((localLeftAugLag hLR gp ρ i x_i z lam : ℝ) : EReal) + gp.g i.1 x_i

/-- Extended-real local augmented Lagrangian term for right-partition node `j : R`
(`main.tex` lines 268, 615--620) with general nonsmooth term `gp.g j.1`. -/
noncomputable def localRightErealAugLag (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (ρ : ℝ) (j : R) (x : ∀ i : L, X i.1) (z_j : X j.1)
    (lam : PiLp 2 (fun e : H.edgeSet ↦ Ye e)) : EReal :=
  ((localRightAugLag hLR gp ρ j x z_j lam : ℝ) : EReal) + gp.g j.1 z_j

omit [Fintype L] [Fintype R] in
/-- Unfolding lemma for `localLeftErealAugLag` for external `module` callers. -/
theorem localLeftErealAugLag_eq (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (ρ : ℝ) (i : L) (x_i : X i.1) (z : ∀ j : R, X j.1)
    (lam : PiLp 2 (fun e : H.edgeSet ↦ Ye e)) :
    localLeftErealAugLag hLR gp ρ i x_i z lam =
      ((localLeftAugLag hLR gp ρ i x_i z lam : ℝ) : EReal) + gp.g i.1 x_i := by
  rfl

omit [Fintype L] [Fintype R] in
/-- Unfolding lemma for `localRightErealAugLag` for external `module` callers. -/
theorem localRightErealAugLag_eq (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (ρ : ℝ) (j : R) (x : ∀ i : L, X i.1) (z_j : X j.1)
    (lam : PiLp 2 (fun e : H.edgeSet ↦ Ye e)) :
    localRightErealAugLag hLR gp ρ j x z_j lam =
      ((localRightAugLag hLR gp ρ j x z_j lam : ℝ) : EReal) + gp.g j.1 z_j := by
  rfl

/-- Exact extended-real decomposition of the bipartite augmented Lagrangian across left-partition
nodes `i : L` for arbitrary `gp.g`. -/
theorem augLagrangian_ereal_eq_sum_localLeft (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (ρ : ℝ)
    (x : ∀ i : L, X i.1) (z : ∀ j : R, X j.1) (lam : PiLp 2 (fun e : H.edgeSet ↦ Ye e)) :
    let p := bipartiteToTwoBlockProblem hLR gp (fun _ ↦ Set.univ)
    bipartiteLeftErealObj gp x + bipartiteRightErealObj gp z +
        ((⟪lam, p.A x + p.B z - p.b⟫_ℝ + (ρ / 2) * ‖p.A x + p.B z - p.b‖ ^ 2 : ℝ) : EReal) =
      (∑ i : L, localLeftErealAugLag hLR gp ρ i (x i) z lam) + bipartiteRightErealObj gp z := by
  classical
  intro p
  have hreal := augLagrangian_eq_sum_localLeftAugLag hLR gp (fun _ ↦ Set.univ) ρ x z lam
  rw [TwoBlockProblem.augLagrangian_def] at hreal
  have hreal' : (∑ i : L, gp.f i.1 (x i)) +
      (⟪lam, p.A x + p.B z - p.b⟫_ℝ + (ρ / 2) * ‖p.A x + p.B z - p.b‖ ^ 2) =
      ∑ i : L, localLeftAugLag hLR gp ρ i (x i) z lam := by
    change p.f x + p.h z + ⟪lam, p.A x + p.B z - p.b⟫_ℝ +
      (ρ / 2) * ‖p.A x + p.B z - p.b‖ ^ 2 = _ at hreal
    have hf : p.f x = ∑ i : L, gp.f i.1 (x i) := rfl
    linarith
  have hL : bipartiteLeftErealObj gp x =
      ((∑ i : L, gp.f i.1 (x i) : ℝ) : EReal) + ∑ i : L, gp.g i.1 (x i) := by
    rw [bipartiteLeftErealObj_def, Finset.sum_add_distrib, sum_coe_real_to_ereal]
  have hLoc : (∑ i : L, localLeftErealAugLag hLR gp ρ i (x i) z lam) =
      ((∑ i : L, localLeftAugLag hLR gp ρ i (x i) z lam : ℝ) : EReal) +
        ∑ i : L, gp.g i.1 (x i) := by
    simp_rw [localLeftErealAugLag, Finset.sum_add_distrib, sum_coe_real_to_ereal]
  rw [hL, hLoc]
  calc
    (((∑ i : L, gp.f i.1 (x i) : ℝ) : EReal) + ∑ i : L, gp.g i.1 (x i)) +
        bipartiteRightErealObj gp z +
        ((⟪lam, p.A x + p.B z - p.b⟫_ℝ + (ρ / 2) * ‖p.A x + p.B z - p.b‖ ^ 2 : ℝ) : EReal)
      = (((∑ i : L, gp.f i.1 (x i) : ℝ) : EReal) +
          ((⟪lam, p.A x + p.B z - p.b⟫_ℝ + (ρ / 2) * ‖p.A x + p.B z - p.b‖ ^ 2 : ℝ) : EReal)) +
          (∑ i : L, gp.g i.1 (x i)) + bipartiteRightErealObj gp z := by ac_rfl
    _ = ((∑ i : L, localLeftAugLag hLR gp ρ i (x i) z lam : ℝ) : EReal) +
          (∑ i : L, gp.g i.1 (x i)) + bipartiteRightErealObj gp z := by
        rw [← EReal.coe_add, hreal']

/-- Exact extended-real decomposition of the bipartite augmented Lagrangian across right-partition
nodes `j : R` for arbitrary `gp.g`. -/
theorem augLagrangian_ereal_eq_sum_localRight (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (ρ : ℝ)
    (x : ∀ i : L, X i.1) (z : ∀ j : R, X j.1) (lam : PiLp 2 (fun e : H.edgeSet ↦ Ye e)) :
    let p := bipartiteToTwoBlockProblem hLR gp (fun _ ↦ Set.univ)
    bipartiteLeftErealObj gp x + bipartiteRightErealObj gp z +
        ((⟪lam, p.A x + p.B z - p.b⟫_ℝ + (ρ / 2) * ‖p.A x + p.B z - p.b‖ ^ 2 : ℝ) : EReal) =
      bipartiteLeftErealObj gp x + ∑ j : R, localRightErealAugLag hLR gp ρ j x (z j) lam := by
  classical
  intro p
  have hreal := augLagrangian_eq_sum_localRightAugLag hLR gp (fun _ ↦ Set.univ) ρ x z lam
  rw [TwoBlockProblem.augLagrangian_def] at hreal
  have hreal' : (∑ j : R, gp.f j.1 (z j)) +
      (⟪lam, p.A x + p.B z - p.b⟫_ℝ + (ρ / 2) * ‖p.A x + p.B z - p.b‖ ^ 2) =
      ∑ j : R, localRightAugLag hLR gp ρ j x (z j) lam := by
    change p.f x + p.h z + ⟪lam, p.A x + p.B z - p.b⟫_ℝ +
      (ρ / 2) * ‖p.A x + p.B z - p.b‖ ^ 2 = _ at hreal
    have hh : p.h z = ∑ j : R, gp.f j.1 (z j) := rfl
    linarith
  have hR : bipartiteRightErealObj gp z =
      ((∑ j : R, gp.f j.1 (z j) : ℝ) : EReal) + ∑ j : R, gp.g j.1 (z j) := by
    rw [bipartiteRightErealObj_def, Finset.sum_add_distrib, sum_coe_real_to_ereal]
  have hLoc : (∑ j : R, localRightErealAugLag hLR gp ρ j x (z j) lam) =
      ((∑ j : R, localRightAugLag hLR gp ρ j x (z j) lam : ℝ) : EReal) +
        ∑ j : R, gp.g j.1 (z j) := by
    simp_rw [localRightErealAugLag, Finset.sum_add_distrib, sum_coe_real_to_ereal]
  rw [hR, hLoc]
  calc
    bipartiteLeftErealObj gp x +
        (((∑ j : R, gp.f j.1 (z j) : ℝ) : EReal) + ∑ j : R, gp.g j.1 (z j)) +
        ((⟪lam, p.A x + p.B z - p.b⟫_ℝ + (ρ / 2) * ‖p.A x + p.B z - p.b‖ ^ 2 : ℝ) : EReal)
      = bipartiteLeftErealObj gp x +
          ((((∑ j : R, gp.f j.1 (z j) : ℝ) : EReal) +
            ((⟪lam, p.A x + p.B z - p.b⟫_ℝ + (ρ / 2) * ‖p.A x + p.B z - p.b‖ ^ 2 : ℝ) : EReal)) +
            ∑ j : R, gp.g j.1 (z j)) := by ac_rfl
    _ = bipartiteLeftErealObj gp x +
          (((∑ j : R, localRightAugLag hLR gp ρ j x (z j) lam : ℝ) : EReal) +
            ∑ j : R, gp.g j.1 (z j)) := by
        rw [← EReal.coe_add, hreal']

private lemma ereal_sum_ne_bot_and_ne_top {α : Type*} (s : Finset α) (φ : α → EReal)
    (hbot : ∀ a ∈ s, φ a ≠ ⊥) (htop : ∀ a ∈ s, φ a ≠ ⊤) :
    (∑ a ∈ s, φ a) ≠ ⊥ ∧ (∑ a ∈ s, φ a) ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 := ih (fun b hb ↦ hbot b (Finset.mem_insert_of_mem hb))
      (fun b hb ↦ htop b (Finset.mem_insert_of_mem hb))
    rw [Finset.sum_insert ha]
    have ha_bot := hbot a (Finset.mem_insert_self a t)
    have ha_top := htop a (Finset.mem_insert_self a t)
    exact ⟨EReal.add_ne_bot_iff.mpr ⟨ha_bot, h1.1⟩, EReal.add_ne_top ha_top h1.2⟩

private lemma ereal_le_of_add_le_add_right {a b c : EReal} (hc_bot : c ≠ ⊥) (hc_top : c ≠ ⊤)
    (h : a + c ≤ b + c) : a ≤ b := by
  have hc : c = (c.toReal : EReal) := (EReal.coe_toReal hc_top hc_bot).symm
  rw [hc] at h
  have h1 := add_le_add h (le_refl ((-c.toReal : ℝ) : EReal))
  rw [add_assoc, add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero,
    add_zero, add_zero] at h1
  exact h1

private lemma isMinOn_pi_sum_ereal_add_const_iff {α : Type*} [Fintype α] {β : α → Type*}
    (φ : ∀ a, β a → EReal) (c : EReal) (hc_bot : c ≠ ⊥) (hc_top : c ≠ ⊤)
    {xStar : ∀ a, β a} (hbot : ∀ a v, φ a v ≠ ⊥) (hxStar_top : ∀ a, φ a (xStar a) ≠ ⊤) :
    (∀ x : ∀ a, β a, (∑ a, φ a (xStar a)) + c ≤ (∑ a, φ a (x a)) + c) ↔
      ∀ a (v : β a), φ a (xStar a) ≤ φ a v := by
  classical
  constructor
  · intro hmin a₀ v
    let x' : ∀ a, β a := Function.update xStar a₀ v
    have hsum_le : ∑ a, φ a (xStar a) ≤ ∑ a, φ a (x' a) :=
      ereal_le_of_add_le_add_right hc_bot hc_top (hmin x')
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
      ← Finset.add_sum_erase _ (fun a ↦ φ a (x' a)) (Finset.mem_univ a₀)] at hsum_le
    have herase : ∑ a ∈ Finset.univ.erase a₀, φ a (x' a) =
        ∑ a ∈ Finset.univ.erase a₀, φ a (xStar a) :=
      Finset.sum_congr rfl fun a ha ↦ by simp [x', Finset.ne_of_mem_erase ha]
    rw [herase] at hsum_le
    simp only [x', Function.update_self] at hsum_le
    have hS := ereal_sum_ne_bot_and_ne_top (Finset.univ.erase a₀) (fun a ↦ φ a (xStar a))
      (fun a _ ↦ hbot a (xStar a)) (fun a _ ↦ hxStar_top a)
    exact ereal_le_of_add_le_add_right hS.1 hS.2 hsum_le
  · intro hcoord x
    exact add_le_add (Finset.sum_le_sum fun a _ ↦ hcoord a (x a)) le_rfl

/-- Parallel nodal separability of the left ADMM subproblem for arbitrary extended-real `gp.g`
(`main.tex` lines 268, 615--620), generalizing `admm_left_subproblem_separable` beyond
indicators. -/
theorem admm_left_ereal_subproblem_separable (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (ρ : ℝ)
    (hg_bot : ∀ w v, gp.g w v ≠ ⊥)
    {xStar : ∀ i : L, X i.1} (hxStar_top : ∀ i : L, gp.g i.1 (xStar i) ≠ ⊤)
    {z : ∀ j : R, X j.1} (hz_top : ∀ j : R, gp.g j.1 (z j) ≠ ⊤)
    (lam : PiLp 2 (fun e : H.edgeSet ↦ Ye e)) :
    let p := bipartiteToTwoBlockProblem hLR gp (fun _ ↦ Set.univ)
    (∀ x : ∀ i : L, X i.1,
        bipartiteLeftErealObj gp xStar + bipartiteRightErealObj gp z +
            ((⟪lam, p.A xStar + p.B z - p.b⟫_ℝ +
              (ρ / 2) * ‖p.A xStar + p.B z - p.b‖ ^ 2 : ℝ) : EReal) ≤
          bipartiteLeftErealObj gp x + bipartiteRightErealObj gp z +
            ((⟪lam, p.A x + p.B z - p.b⟫_ℝ +
              (ρ / 2) * ‖p.A x + p.B z - p.b‖ ^ 2 : ℝ) : EReal)) ↔
      ∀ i : L, ∀ v : X i.1,
        localLeftErealAugLag hLR gp ρ i (xStar i) z lam ≤
          localLeftErealAugLag hLR gp ρ i v z lam := by
  intro p
  have hfun : ∀ x : ∀ i : L, X i.1,
      bipartiteLeftErealObj gp x + bipartiteRightErealObj gp z +
          ((⟪lam, p.A x + p.B z - p.b⟫_ℝ +
            (ρ / 2) * ‖p.A x + p.B z - p.b‖ ^ 2 : ℝ) : EReal) =
        (∑ i : L, localLeftErealAugLag hLR gp ρ i (x i) z lam) + bipartiteRightErealObj gp z :=
    fun x ↦ augLagrangian_ereal_eq_sum_localLeft hLR gp ρ x z lam
  simp_rw [hfun]
  have hRz := ereal_sum_ne_bot_and_ne_top Finset.univ
    (fun j : R ↦ ((gp.f j.1 (z j) : EReal) + gp.g j.1 (z j)))
    (fun j _ ↦ EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hg_bot j.1 (z j)⟩)
    (fun j _ ↦ EReal.add_ne_top (EReal.coe_ne_top _) (hz_top j))
  exact isMinOn_pi_sum_ereal_add_const_iff
    (fun i v ↦ localLeftErealAugLag hLR gp ρ i v z lam)
    (bipartiteRightErealObj gp z) hRz.1 hRz.2
    (fun i v ↦ EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hg_bot i.1 v⟩)
    (fun i ↦ EReal.add_ne_top (EReal.coe_ne_top _) (hxStar_top i))

/-- Parallel nodal separability of the right ADMM subproblem for arbitrary extended-real `gp.g`
(`main.tex` lines 268, 615--620), generalizing `admm_right_subproblem_separable` beyond
indicators. -/
theorem admm_right_ereal_subproblem_separable (hLR : H.IsFullBipartition L R)
    (gp : GraphProblem W H X Ye) (ρ : ℝ)
    (hg_bot : ∀ w v, gp.g w v ≠ ⊥)
    {x : ∀ i : L, X i.1} (hx_top : ∀ i : L, gp.g i.1 (x i) ≠ ⊤)
    {zStar : ∀ j : R, X j.1} (hzStar_top : ∀ j : R, gp.g j.1 (zStar j) ≠ ⊤)
    (lam : PiLp 2 (fun e : H.edgeSet ↦ Ye e)) :
    let p := bipartiteToTwoBlockProblem hLR gp (fun _ ↦ Set.univ)
    (∀ z : ∀ j : R, X j.1,
        bipartiteLeftErealObj gp x + bipartiteRightErealObj gp zStar +
            ((⟪lam, p.A x + p.B zStar - p.b⟫_ℝ +
              (ρ / 2) * ‖p.A x + p.B zStar - p.b‖ ^ 2 : ℝ) : EReal) ≤
          bipartiteLeftErealObj gp x + bipartiteRightErealObj gp z +
            ((⟪lam, p.A x + p.B z - p.b⟫_ℝ +
              (ρ / 2) * ‖p.A x + p.B z - p.b‖ ^ 2 : ℝ) : EReal)) ↔
      ∀ j : R, ∀ v : X j.1,
        localRightErealAugLag hLR gp ρ j x (zStar j) lam ≤
          localRightErealAugLag hLR gp ρ j x v lam := by
  intro p
  have hfun : ∀ z : ∀ j : R, X j.1,
      bipartiteLeftErealObj gp x + bipartiteRightErealObj gp z +
          ((⟪lam, p.A x + p.B z - p.b⟫_ℝ +
            (ρ / 2) * ‖p.A x + p.B z - p.b‖ ^ 2 : ℝ) : EReal) =
        (∑ j : R, localRightErealAugLag hLR gp ρ j x (z j) lam) + bipartiteLeftErealObj gp x :=
    fun z ↦ (augLagrangian_ereal_eq_sum_localRight hLR gp ρ x z lam).trans (add_comm _ _)
  simp_rw [hfun]
  have hLx := ereal_sum_ne_bot_and_ne_top Finset.univ
    (fun i : L ↦ ((gp.f i.1 (x i) : EReal) + gp.g i.1 (x i)))
    (fun i _ ↦ EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hg_bot i.1 (x i)⟩)
    (fun i _ ↦ EReal.add_ne_top (EReal.coe_ne_top _) (hx_top i))
  exact isMinOn_pi_sum_ereal_add_const_iff
    (fun j v ↦ localRightErealAugLag hLR gp ρ j x v lam)
    (bipartiteLeftErealObj gp x) hLx.1 hLx.2
    (fun j v ↦ EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hg_bot j.1 v⟩)
    (fun j ↦ EReal.add_ne_top (EReal.coe_ne_top _) (hzStar_top j))

end BipartiteTwoBlockAndSeparability

/-! ### Example 3 Continued: Bipartizing the 4-Vertex Coupling Graph -/

section Example3Continued

/-- The 4-vertex, 5-edge coupling graph of Example 3 (`main.tex` Fig. 3, lines 457--475),
indexed on `Fin 4` as `0 = x₁`, `1 = x₂`, `2 = x₃`, `3 = C₁`, containing all pairs except
`{0, 2}`. -/
def example3CouplingGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ s(u, v) ≠ s(0, 2)
  symm := ⟨fun _ _ ⟨hne, hs⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableAdjExample3CouplingGraph : DecidableRel example3CouplingGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ s(u, v) ≠ s(0, 2)))

/-- `example3CouplingGraph` is not bipartite (`main.tex` line 522: odd cycle
$x_1 - x_2 - C_1 - x_1$). -/
theorem not_isBipartite_example3CouplingGraph : ¬ example3CouplingGraph.IsBipartite := by
  rintro ⟨f⟩
  have h01 : f 0 ≠ f 1 := f.valid (by decide : example3CouplingGraph.Adj 0 1)
  have h13 : f 1 ≠ f 3 := f.valid (by decide : example3CouplingGraph.Adj 1 3)
  have h03 : f 0 ≠ f 3 := f.valid (by decide : example3CouplingGraph.Adj 0 3)
  omega

/-- Vertex partition `![false, true, false, true]` (`x₁, x₃ ∈ L`, `x₂, C₁ ∈ R`) of Example 3
continued (`main.tex` Fig. 4, lines 531--546). -/
def example3SubdivColor : Fin 4 → Bool := ![false, true, false, true]

/-- Single-edge subdivision map on `example3CouplingGraph` subdividing `{x₂, C₁} = s(1, 3)` and
assigning the auxiliary vertex `w` to `L` (`false`). -/
def example3SubdivEdgeMap (e : example3CouplingGraph.edgeSet) : Bool × Bool :=
  if (e : Sym2 (Fin 4)) = s(1, 3) then (true, false) else (false, false)

/-- Subdividing `{x₂, C₁}` with `example3SubdivColor` and `example3SubdivEdgeMap` satisfies
`IsEdgeBipartization`. -/
theorem example3_isEdgeBipartization :
    IsEdgeBipartization example3CouplingGraph example3SubdivColor example3SubdivEdgeMap := by
  rw [isEdgeBipartization_def]
  intro ⟨s, hs⟩ u v huv; subst huv
  have hadj : example3CouplingGraph.Adj u v := example3CouplingGraph.mem_edgeSet.mp hs
  fin_cases u <;> fin_cases v <;>
    simp_all [example3CouplingGraph, example3SubdivColor, example3SubdivEdgeMap, Sym2.eq_swap]

/-- The subdivided graph of Example 3 continued is bipartite with partition `(L, R)`. -/
theorem example3_isBipartiteWith :
    (bipartiteConstructedGraph example3CouplingGraph example3SubdivEdgeMap).IsBipartiteWith
      (leftPart example3SubdivColor example3SubdivEdgeMap)
      (rightPart example3SubdivColor example3SubdivEdgeMap) :=
  (isBipartiteWith_bipartiteConstructedGraph_iff _ _ _).mpr example3_isEdgeBipartization

/-- The subdivided graph of Example 3 continued has `5` vertices (`x₁, x₂, x₃, C₁, w`). -/
theorem example3_card_subdivVertex :
    Fintype.card (SubdivVertex example3CouplingGraph example3SubdivEdgeMap) = 5 := by decide

/-- The subdivided graph of Example 3 continued has `6` coupling edges, matching the `6` block rows
of Eq. (10) (`main.tex` lines 553--585). -/
theorem example3_card_edgeFinset :
    (bipartiteConstructedGraph example3CouplingGraph example3SubdivEdgeMap).edgeFinset.card = 6 :=
  by decide

/-- Exact algebraic equivalence of the 6-row two-block system
Eq. (10) (`main.tex` lines 550--595) with the 3-block
constraints of Example 3 (`A₁ x₁ + A₂ x₂ + A₃ x₃ = a`, `B₁ x₁ + B₂ x₂ = b`,
`C₂ x₂ + C₃ x₃ = c`). -/
theorem example3_twoBlock_system_iff {X₁ X₂ X₃ Y₀ Y₁ Y₂ : Type*}
    [AddCommGroup X₁] [Module ℝ X₁] [AddCommGroup X₂] [Module ℝ X₂]
    [AddCommGroup X₃] [Module ℝ X₃]
    [AddCommGroup Y₀] [Module ℝ Y₀] [AddCommGroup Y₁] [Module ℝ Y₁]
    [AddCommGroup Y₂] [Module ℝ Y₂]
    (A₁ : X₁ →ₗ[ℝ] Y₀) (A₂ : X₂ →ₗ[ℝ] Y₀) (A₃ : X₃ →ₗ[ℝ] Y₀)
    (B₁ : X₁ →ₗ[ℝ] Y₁) (B₂ : X₂ →ₗ[ℝ] Y₁)
    (C₂ : X₂ →ₗ[ℝ] Y₂) (C₃ : X₃ →ₗ[ℝ] Y₂)
    (a : Y₀) (b : Y₁) (c : Y₂) (x₁ : X₁) (x₂ : X₂) (x₃ : X₃) :
    (∃ (w y₁ y₂ y₃ : Y₀),
      y₁ + y₂ + y₃ = a ∧
      A₁ x₁ + (-y₁) = 0 ∧
      B₁ x₁ + B₂ x₂ = b ∧
      A₃ x₃ + (-y₃) = 0 ∧
      C₃ x₃ + C₂ x₂ = c ∧
      (-w) + A₂ x₂ = 0 ∧
      (-w) + y₂ = 0) ↔
      A₁ x₁ + A₂ x₂ + A₃ x₃ = a ∧ B₁ x₁ + B₂ x₂ = b ∧ C₂ x₂ + C₃ x₃ = c := by
  constructor
  · rintro ⟨w, y₁, y₂, y₃, hsum, hr1, hr2, hr3, hr4, hr5, hr6⟩
    have hy₁ : y₁ = A₁ x₁ := (sub_eq_zero.mp (by rwa [← sub_eq_add_neg] at hr1)).symm
    have hy₃ : y₃ = A₃ x₃ := (sub_eq_zero.mp (by rwa [← sub_eq_add_neg] at hr3)).symm
    have hw : w = A₂ x₂ := (sub_eq_zero.mp (by rwa [add_comm, ← sub_eq_add_neg] at hr5)).symm
    have hy₂ : y₂ = w := sub_eq_zero.mp (by rwa [add_comm, ← sub_eq_add_neg] at hr6)
    refine ⟨?_, hr2, ?_⟩
    · rwa [hy₁, hy₂, hw, hy₃] at hsum
    · rwa [add_comm] at hr4
  · rintro ⟨ha, hb, hc⟩
    exact ⟨A₂ x₂, A₁ x₁, A₂ x₂, A₃ x₃, ha, add_neg_cancel _, hb, add_neg_cancel _,
      by rwa [add_comm], neg_add_cancel _, neg_add_cancel _⟩

end Example3Continued

end Papers.arxiv_2603_19417
