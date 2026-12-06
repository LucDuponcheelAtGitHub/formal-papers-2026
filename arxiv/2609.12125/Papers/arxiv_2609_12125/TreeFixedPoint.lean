module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia, "Curvature-Distortion Numbers of
   Graphs: Nonnegative Lin--Lu--Yau Curvature", arXiv:2609.12125,
   https://arxiv.org/abs/2609.12125. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12125.Defs

import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Rooted Subtree Weight Extension and the Finite-Tree Fixed-Point Formula

Proves the rooted subtree positive-weight extension lemma (Section 3.2) and the finite-tree
nonlinear fixed-point theorem and canonical optimal weight formula (Theorem 1.3 and Section 4.1)
of Qing Xia, *Curvature-Distortion Numbers of Graphs: Nonnegative Lin--Lu--Yau Curvature*
(`arXiv:2609.12125`):

* `exists_rooted_tree_extension`: given a finite induced subtree `R` of a locally finite graph `G`
  meeting `G - R` only at its root `r`, any positive edge weights fixed outside `R` and on all
  edges incident with `r` extend to positive weights on the remaining edges of `R` making every
  edge of `R` nonnegatively curved in `G`.
* `existsUnique_distortionFixedPoint` and `canonicalTreeWeight`: every finite tree `T` admits a
  unique fixed point `w_T^\star` of `distortionMap T`, which is the unique normalized optimal
  weight on `T`, is coordinatewise minimal among normalized admissible weights, satisfies
  `DN_LLY(T) = sup_e w_T^\star(e)` when `E(T) ≠ ∅`, assigns weight `1` to pendant edges, and has
  zero Lin–Lu–Yau curvature on every non-pendant edge.

## Source correspondence

Corresponds to Sections 1, 3.2, and 4.1 of `arXiv:2609.12125`:

* `\label{lem:rooted-tree-extension}`: `exists_rooted_tree_extension`.
* `\label{thm:tree-fixed-point}`: `existsUnique_distortionFixedPoint`, `canonicalTreeWeight`,
  `isDistortionFixedPoint_canonicalTreeWeight`, `llyDistortion_eq_sSup_canonicalTreeWeight`,
  `canonicalTreeWeight_le_of_normalized_admissible`, `isNormalizedWeight_canonicalTreeWeight`,
  `isOptimalWeight_canonicalTreeWeight`, `eq_canonicalTreeWeight_of_normalized_optimal`,
  `isOptimalWeight_iff_exists_pos_smul_canonicalTreeWeight`,
  `canonicalTreeWeight_of_isPendantEdge`,
  `edgeWeightedLinLuYau_canonicalTreeWeight_of_isNonPendantEdge`,
  `finite_tree_fixed_point_formula`.

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped BigOperators Pointwise

namespace Papers.arxiv_2609_12125

/-! ### 0. Projection Accessors for Weight and Fixed-Point Predicates -/

section Accessors

variable {V : Type*}

lemma IsNormalizedWeight.pos {G : SimpleGraph V} {w : G.edgeSet → ℝ}
    (hw : IsNormalizedWeight G w) : G.IsPosEdgeSetWeight w :=
  ((isNormalizedWeight_iff G w).1 hw).1

lemma IsNormalizedWeight.sInf_eq_one {G : SimpleGraph V} {w : G.edgeSet → ℝ}
    (hw : IsNormalizedWeight G w) (hne : Nonempty G.edgeSet) : sInf (Set.range w) = 1 :=
  ((isNormalizedWeight_iff G w).1 hw).2 hne

lemma IsAdmissibleWeight.pos {G : SimpleGraph V} [G.LocallyFinite] {w : G.edgeSet → ℝ}
    (hw : IsAdmissibleWeight G w) : G.IsPosEdgeSetWeight w :=
  ((isAdmissibleWeight_iff G w).1 hw).1

lemma IsAdmissibleWeight.curv_nonneg {G : SimpleGraph V} [G.LocallyFinite] {w : G.edgeSet → ℝ}
    (hw : IsAdmissibleWeight G w) (e : G.edgeSet) : 0 ≤ G.edgeWeightedLinLuYau w e :=
  ((isAdmissibleWeight_iff G w).1 hw).2 e

lemma IsOptimalWeight.admissible {G : SimpleGraph V} [G.LocallyFinite] {w : G.edgeSet → ℝ}
    (hw : IsOptimalWeight G w) : IsAdmissibleWeight G w :=
  ((isOptimalWeight_iff G w).1 hw).1

lemma IsOptimalWeight.distortion_eq {G : SimpleGraph V} [G.LocallyFinite] {w : G.edgeSet → ℝ}
    (hw : IsOptimalWeight G w) : weightDistortion G w = llyDistortion G :=
  ((isOptimalWeight_iff G w).1 hw).2

lemma IsDistortionFixedPoint.one_le {T : SimpleGraph V} [T.LocallyFinite] {x : T.edgeSet → ℝ}
    (hx : IsDistortionFixedPoint T x) (e : T.edgeSet) : 1 ≤ x e :=
  ((isDistortionFixedPoint_iff T x).1 hx).1 e

lemma IsDistortionFixedPoint.map_eq {T : SimpleGraph V} [T.LocallyFinite] {x : T.edgeSet → ℝ}
    (hx : IsDistortionFixedPoint T x) : distortionMap T x = x :=
  ((isDistortionFixedPoint_iff T x).1 hx).2

lemma IsDistortionFeasible.one_le {T : SimpleGraph V} [T.LocallyFinite] {x : T.edgeSet → ℝ}
    (hx : IsDistortionFeasible T x) (e : T.edgeSet) : 1 ≤ x e :=
  ((isDistortionFeasible_iff T x).1 hx).1 e

lemma IsDistortionFeasible.map_le {T : SimpleGraph V} [T.LocallyFinite] {x : T.edgeSet → ℝ}
    (hx : IsDistortionFeasible T x) (e : T.edgeSet) : distortionMap T x e ≤ x e :=
  ((isDistortionFeasible_iff T x).1 hx).2 e

end Accessors

/-! ### 1. Rooted Subtree Positive-Weight Extension -/

section RootedTreeExtension

variable {V : Type*}

private lemma adj_val_of_induce {G : SimpleGraph V} {R : Set V} {a b : R}
    (h : (G.induce R).Adj a b) : G.Adj a.1 b.1 := h

private lemma isTreeLikeEdge_of_rooted_subtree {G : SimpleGraph V} {R : Set V} {r : V}
    (hr : r ∈ R) (hR_tree : (G.induce R).IsTree)
    (hR_bdry : ∀ v ∈ R, v ≠ r → G.neighborSet v ⊆ R)
    {u v : V} (hu : u ∈ R) (hv : v ∈ R) (huv : G.Adj u v) :
    G.IsTreeLikeEdge u v := by
  let r' : R := ⟨r, hr⟩
  let u' : R := ⟨u, hu⟩
  let v' : R := ⟨v, hv⟩
  have huv' : (G.induce R).Adj u' v' := huv
  suffices ∀ {a b : R}, hR_tree.IsChild r' a b → G.IsBridge s(a.1, b.1) by
    rcases (hR_tree.adj_iff_isChild_or_isChild (o := r')).1 huv' with h | h
    · exact G.isTreeLikeEdge_of_isBridge huv (this h)
    · exact (G.isTreeLikeEdge_of_isBridge huv.symm (this h)).symm
  intro a b hchild
  have hab : G.Adj a.1 b.1 := adj_val_of_induce hchild.adj
  let S : Set V := Subtype.val '' hR_tree.sector r' b
  have hbS : b.1 ∈ S := ⟨b, hR_tree.self_mem_sector r' b, rfl⟩
  have haS : a.1 ∉ S := by
    rintro ⟨z, hz, hza⟩
    exact hR_tree.notMem_sector_of_isChild hchild ((Subtype.ext hza) ▸ hz)
  have hrS : r ∉ S := by
    rintro ⟨z, hz, hzr⟩
    have hzb : z = r' := Subtype.ext hzr
    exact hchild.ne_root ((hR_tree.isAncestor_root_iff).1 (hzb ▸ hz))
  have hcut : ∀ {x y : V}, x ∈ S → y ∉ S → (G.deleteEdges {s(a.1, b.1)}).Adj x y → False := by
    intro x y hxS hyS hdel
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hdel
    obtain ⟨x', hx'_sec, rfl⟩ := hxS
    have hxr : x'.1 ≠ r := fun h ↦ hrS (h ▸ ⟨x', hx'_sec, rfl⟩)
    have hyR : y ∈ R := hR_bdry x'.1 x'.2 hxr hdel.1
    let y' : R := ⟨y, hyR⟩
    have hxy' : (G.induce R).Adj x' y' := hdel.1
    rcases (hR_tree.adj_iff_isChild_or_isChild (o := r')).1 hxy' with hxy_c | hyx_c
    · exact hyS ⟨y', hR_tree.isAncestor_trans hx'_sec hxy_c.isAncestor, rfl⟩
    · rcases eq_or_ne x' b with rfl | hxb
      · have hy_eq : y = a.1 := congrArg Subtype.val (hyx_c.unique_parent hchild)
        exact hdel.2 (by rw [hy_eq, Sym2.eq_swap])
      · have hxr' : x' ≠ r' := fun h ↦ hxr (congrArg Subtype.val h)
        have hanc_p : hR_tree.IsAncestor r' b (hR_tree.treeParent r' x') := by
          rcases (hR_tree.isAncestor_iff_eq_or_isAncestor_treeParent hxr').1 hx'_sec with h1 | h2
          · exact (hxb h1.symm).elim
          · exact h2
        have hpy : hR_tree.treeParent r' x' = y' := hR_tree.isAncestor_treeParent_of_isChild hyx_c
        exact hyS ⟨y', hpy ▸ hanc_p, rfl⟩
  rw [G.isBridge_iff]
  intro ⟨p⟩
  have hwalk : ∀ {x y : V} (q : (G.deleteEdges {s(a.1, b.1)}).Walk x y), x ∈ S → y ∈ S := by
    intro x y q; induction q with
    | nil => exact id
    | @cons x m y hxm _ ih =>
      exact fun hxS ↦ ih (by by_contra hmS; exact hcut hxS hmS hxm)
  exact haS (hwalk p.reverse hbS)

/-- Given a finite induced subtree `R` rooted at `r ∈ R` of a locally finite graph `G` such that
`N_G(v) ⊆ R` for all `v ∈ R \ {r}`, any positive edge weight `w₀` on `G` can be modified solely on
edges with both endpoints in `R \ {r}` so that every edge of `R` has nonnegative weighted
Lin–Lu–Yau curvature in `G`. -/
theorem exists_rooted_tree_extension {G : SimpleGraph V} [G.LocallyFinite]
    {R : Set V} {r : V} (hr : r ∈ R) (hR_fin : R.Finite) (hR_tree : (G.induce R).IsTree)
    (hR_bdry : ∀ v ∈ R, v ≠ r → G.neighborSet v ⊆ R)
    {w₀ : G.edgeSet → ℝ} (hw₀ : G.IsPosEdgeSetWeight w₀) :
    ∃ w : G.edgeSet → ℝ,
      G.IsPosEdgeSetWeight w ∧
      (∀ e : G.edgeSet, (r ∈ e.1 ∨ ¬ ∀ z ∈ e.1, z ∈ R) → w e = w₀ e) ∧
      (∀ u ∈ R, ∀ v ∈ R, G.Adj u v → 0 ≤ G.weightedLinLuYau w u v) := by
  classical
  have := hR_fin.fintype
  let r' : R := ⟨r, hr⟩
  let edgeDepth : G.edgeSet → ℕ := fun e ↦
    if ∀ z ∈ e.1, z ∈ R then
      Finset.sup (Finset.univ.filter fun x : R ↦ x.1 ∈ e.1) ((G.induce R).vertexLength r')
    else 0
  have hedgeDepth_mk {a b : R} (hab : hR_tree.IsChild r' a b) :
      edgeDepth ⟨s(a.1, b.1), adj_val_of_induce hab.adj⟩ = (G.induce R).vertexLength r' b := by
    have hall : ∀ z ∈ (s(a.1, b.1) : Sym2 V), z ∈ R := by
      intro z hz
      simp only [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl <;> exact Subtype.prop _
    have h1 : edgeDepth ⟨s(a.1, b.1), adj_val_of_induce hab.adj⟩ =
        Finset.sup (Finset.univ.filter fun x : R ↦ x.1 ∈ (s(a.1, b.1) : Sym2 V))
          ((G.induce R).vertexLength r') := by
      dsimp only [edgeDepth]
      split_ifs; rfl
    have hfilt : (Finset.univ.filter fun x : R ↦ x.1 ∈ (s(a.1, b.1) : Sym2 V)) = {a, b} := by
      ext x; simp [Subtype.ext_iff]
    rw [h1, hfilt, Finset.sup_insert, Finset.sup_singleton]
    have hlen := hab.vertexLength_eq
    omega
  have hedgeDepth_le_one_of_preserve (e : G.edgeSet) (hp : r ∈ e.1 ∨ ¬ ∀ z ∈ e.1, z ∈ R) :
      edgeDepth e ≤ 1 := by
    rcases hp with hre | hnotR
    · by_cases hall : ∀ z ∈ e.1, z ∈ R
      · have h1 : edgeDepth e =
            Finset.sup (Finset.univ.filter fun x : R ↦ x.1 ∈ e.1)
              ((G.induce R).vertexLength r') := by
          dsimp only [edgeDepth]
          split_ifs; rfl
        rw [h1, Finset.sup_le_iff]
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := he
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff] at hx
          simp only [Sym2.mem_iff] at hre
          rcases hre with rfl | rfl
          · rcases hx with hxr | hxv
            · have : x = r' := Subtype.ext hxr; subst this; simp
            · have hrx : (G.induce R).Adj r' x := by change G.Adj r x.1; rwa [hxv]
              rcases (hR_tree.adj_iff_isChild_or_isChild (o := r')).1 hrx with hc | hc
              · rw [hc.vertexLength_eq, vertexLength_self]
              · exact (hc.ne_root rfl).elim
          · rcases hx with hxu | hxr
            · have hrx : (G.induce R).Adj r' x := by change G.Adj r x.1; rw [hxu]; exact huv.symm
              rcases (hR_tree.adj_iff_isChild_or_isChild (o := r')).1 hrx with hc | hc
              · rw [hc.vertexLength_eq, vertexLength_self]
              · exact (hc.ne_root rfl).elim
            · have : x = r' := Subtype.ext hxr; subst this; simp
      · simp [edgeDepth, hall]
    · simp [edgeDepth, hnotR]
  let maxD : ℕ := Finset.univ.sup ((G.induce R).vertexLength r')
  have hrec : ∀ k : ℕ, 1 ≤ k → ∃ w : G.edgeSet → ℝ,
      G.IsPosEdgeSetWeight w ∧
      (∀ e : G.edgeSet, edgeDepth e ≤ 1 → w e = w₀ e) ∧
      (∀ a b : R, hR_tree.IsChild r' a b → (G.induce R).vertexLength r' b < k →
        0 ≤ G.weightedLinLuYau w a.1 b.1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      refine ⟨w₀, hw₀, fun _ _ ↦ rfl, fun a b hc hlt ↦ False.elim ?_⟩
      have hpos := hR_tree.vertexLength_pos_of_ne hc.ne_root
      omega
    | succ k hk1 ih =>
      obtain ⟨wk, hwk_pos, hwk_pres, hwk_curv⟩ := ih
      let stepVal : R → ℝ := fun v ↦
        let u := hR_tree.treeParent r' v
        let a := G.edgeWeightFun wk u.1 v.1
        let P := G.edgeWeightedDegree wk u.1 - a
        let cCard := (hR_tree.childrenFinset r' v).card
        a ^ 2 / ((P + 1) * (cCard : ℝ))
      let isChildAt (e : G.edgeSet) (v c : R) : Prop :=
        hR_tree.IsChild r' v c ∧ (G.induce R).vertexLength r' v = k ∧ e.1 = s(v.1, c.1)
      let w' : G.edgeSet → ℝ := fun e ↦
        if hex : ∃ p : R × R, isChildAt e p.1 p.2 then
          stepVal hex.choose.1
        else wk e
      have hisChildAt_unique {e : G.edgeSet} {p₁ p₂ : R × R}
          (h₁ : isChildAt e p₁.1 p₁.2) (h₂ : isChildAt e p₂.1 p₂.2) : p₁ = p₂ := by
        have heq : s(p₁.1.1, p₁.2.1) = s(p₂.1.1, p₂.2.1) := h₁.2.2.symm.trans h₂.2.2
        have hd₁ : (G.induce R).vertexLength r' p₁.2 = k + 1 := by
          rw [h₁.1.vertexLength_eq, h₁.2.1]
        have hd₂ : (G.induce R).vertexLength r' p₂.2 = k + 1 := by
          rw [h₂.1.vertexLength_eq, h₂.2.1]
        rcases Sym2.eq_iff.1 heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
        · have hcontra : (G.induce R).vertexLength r' p₁.1 = (G.induce R).vertexLength r' p₂.2 :=
            congrArg ((G.induce R).vertexLength r') (Subtype.ext ha)
          rw [h₁.2.1, hd₂] at hcontra; omega
      have hw'_apply_child {v c : R} (hvc : hR_tree.IsChild r' v c)
          (hdv : (G.induce R).vertexLength r' v = k) :
          w' ⟨s(v.1, c.1), adj_val_of_induce hvc.adj⟩ = stepVal v := by
        let e_vc : G.edgeSet := ⟨s(v.1, c.1), adj_val_of_induce hvc.adj⟩
        have hmem : isChildAt e_vc v c := ⟨hvc, hdv, rfl⟩
        have hex : ∃ p : R × R, isChildAt e_vc p.1 p.2 := ⟨(v, c), hmem⟩
        have h1 : w' e_vc = stepVal hex.choose.1 := by simp only [w', hex, ↓reduceDIte]
        have h2 : hex.choose = (v, c) := hisChildAt_unique hex.choose_spec hmem
        exact h1.trans (congrArg (fun p : R × R ↦ stepVal p.1) h2)
      have hw'_eq_wk_of_depth_ne {e : G.edgeSet} (hne : edgeDepth e ≠ k + 1) : w' e = wk e := by
        by_cases hex : ∃ p : R × R, isChildAt e p.1 p.2
        · exfalso
          obtain ⟨⟨v, c⟩, hvc, hdv, heq⟩ := hex
          have he_eq : e = ⟨s(v.1, c.1), adj_val_of_induce hvc.adj⟩ := Subtype.ext heq
          have hed : edgeDepth e = k + 1 := by
            rw [he_eq, hedgeDepth_mk hvc, hvc.vertexLength_eq, hdv]
          exact hne hed
        · simp only [w', hex, ↓reduceDIte]
      have hw'_pos : G.IsPosEdgeSetWeight w' := by
        rw [G.isPosEdgeSetWeight_iff]
        intro e
        by_cases hex : ∃ p : R × R, isChildAt e p.1 p.2
        · have hw'_eq : w' e = stepVal hex.choose.1 := by simp only [w', hex, ↓reduceDIte]
          rw [hw'_eq]
          have hspec := hex.choose_spec
          obtain ⟨⟨v, c⟩, hvc, hdv, heq⟩ := hex
          have hv_ne : v ≠ r' := fun hv ↦ by
            rw [hv, vertexLength_self] at hdv; omega
          set u := hR_tree.treeParent r' v
          have huv : G.Adj u.1 v.1 := adj_val_of_induce (hR_tree.adj_treeParent hv_ne)
          have ha_pos : 0 < G.edgeWeightFun wk u.1 v.1 := G.edgeWeightFun_pos hwk_pos huv
          have hP_nonneg : 0 ≤ G.edgeWeightedDegree wk u.1 - G.edgeWeightFun wk u.1 v.1 := by
            simpa [compLoad_def] using compLoad_nonneg hwk_pos huv
          have hc_mem : c ∈ hR_tree.childrenFinset r' v := (hR_tree.mem_childrenFinset_iff).2 hvc
          have hc_pos : 0 < ((hR_tree.childrenFinset r' v).card : ℝ) :=
            Nat.cast_pos.2 (Finset.card_pos.2 ⟨c, hc_mem⟩)
          have heq_p := hisChildAt_unique hspec ⟨hvc, hdv, heq⟩
          rw [congrArg Prod.fst heq_p]
          exact div_pos (sq_pos_of_pos ha_pos) (mul_pos (by linarith) hc_pos)
        · have hw'_eq : w' e = wk e := by simp only [w', hex, ↓reduceDIte]
          rw [hw'_eq]
          exact hwk_pos.pos e
      have hdeg_eq_of_lt {x : R} (hx : (G.induce R).vertexLength r' x < k) :
          G.edgeWeightedDegree w' x.1 = G.edgeWeightedDegree wk x.1 := by
        rw [edgeWeightedDegree_def, edgeWeightedDegree_def]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hxy : G.Adj x.1 y := (G.mem_neighborFinset x.1 y).1 hy
        rw [G.edgeWeightFun_of_adj w' hxy, G.edgeWeightFun_of_adj wk hxy]
        refine hw'_eq_wk_of_depth_ne ?_
        by_cases hyR : y ∈ R
        · let y' : R := ⟨y, hyR⟩
          have hxy' : (G.induce R).Adj x y' := hxy
          rcases (hR_tree.adj_iff_isChild_or_isChild (o := r')).1 hxy' with hc | hc
          · rw [hedgeDepth_mk hc, hc.vertexLength_eq]; omega
          · rw [show (⟨s(x.1, y), hxy⟩ : G.edgeSet) = ⟨s(y'.1, x.1), adj_val_of_induce hc.adj⟩ by
              ext1; exact Sym2.eq_swap, hedgeDepth_mk hc]
            omega
        · have hnot : ¬ ∀ z ∈ (s(x.1, y) : Sym2 V), z ∈ R :=
            fun h ↦ hyR (h y (Sym2.mem_mk_right _ _))
          simp only [edgeDepth, hnot, ↓reduceIte]; omega
      refine ⟨w', hw'_pos, fun e he ↦ (hw'_eq_wk_of_depth_ne (by omega)).trans (hwk_pres e he), ?_⟩
      intro a b hab hdb
      have habG : G.Adj a.1 b.1 := adj_val_of_induce hab.adj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hdb with hlt | heq_k
      · have hda : (G.induce R).vertexLength r' a < k := by
          have := hab.vertexLength_eq; omega
        have htl := isTreeLikeEdge_of_rooted_subtree hr hR_tree hR_bdry a.2 b.2 habG
        have hprev := hwk_curv a b hab hlt
        rw [G.weightedLinLuYau_of_isTreeLikeEdge hw'_pos htl]
        rw [G.weightedLinLuYau_of_isTreeLikeEdge hwk_pos htl] at hprev
        have hew : G.edgeWeightFun w' a.1 b.1 = G.edgeWeightFun wk a.1 b.1 := by
          rw [G.edgeWeightFun_of_adj w' habG, G.edgeWeightFun_of_adj wk habG]
          exact hw'_eq_wk_of_depth_ne (by rw [hedgeDepth_mk hab]; omega)
        rw [hew, hdeg_eq_of_lt hda, hdeg_eq_of_lt hlt]
        exact hprev
      · have htl := isTreeLikeEdge_of_rooted_subtree hr hR_tree hR_bdry a.2 b.2 habG
        rw [G.weightedLinLuYau_nonneg_iff_of_isTreeLikeEdge hw'_pos htl]
        have hda : (G.induce R).vertexLength r' a < k := by
          have := hab.vertexLength_eq; omega
        have ha_eq : a = hR_tree.treeParent r' b :=
          (hR_tree.isAncestor_treeParent_of_isChild hab).symm
        have hew : G.edgeWeightFun w' a.1 b.1 = G.edgeWeightFun wk a.1 b.1 := by
          rw [G.edgeWeightFun_of_adj w' habG, G.edgeWeightFun_of_adj wk habG]
          exact hw'_eq_wk_of_depth_ne (by rw [hedgeDepth_mk hab]; omega)
        rw [hdeg_eq_of_lt hda, hew]
        set W := G.edgeWeightFun wk a.1 b.1
        set P := G.edgeWeightedDegree wk a.1 - W
        have hP_nonneg : 0 ≤ P := by simpa [P, W, compLoad_def] using compLoad_nonneg hwk_pos habG
        have hb_ne_r : b.1 ≠ r := fun h ↦ hab.ne_root (Subtype.ext h)
        have hnb_eq : (G.neighborFinset b.1).erase a.1 =
            (hR_tree.childrenFinset r' b).map ⟨Subtype.val, Subtype.val_injective⟩ := by
          ext z
          simp only [Finset.mem_erase, G.mem_neighborFinset, Finset.mem_map,
            hR_tree.mem_childrenFinset_iff, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨hza, hbz⟩
            have hzR : z ∈ R := hR_bdry b.1 b.2 hb_ne_r hbz
            let z' : R := ⟨z, hzR⟩
            have hbz' : (G.induce R).Adj b z' := hbz
            rcases (hR_tree.adj_iff_isChild_or_isChild (o := r')).1 hbz' with hc | hc
            · exact ⟨z', hc, rfl⟩
            · exact False.elim (hza (congrArg Subtype.val (hc.unique_parent hab)))
          · rintro ⟨z', hcz, rfl⟩
            refine ⟨fun hza ↦ ?_, adj_val_of_induce hcz.adj⟩
            have hza' : z' = a := Subtype.ext hza
            have h1 := hab.vertexLength_eq
            have h2 := hcz.vertexLength_eq
            rw [hza'] at h2; omega
        have hcomp_b : G.edgeWeightedDegree w' b.1 - W =
            ∑ c ∈ hR_tree.childrenFinset r' b, stepVal b := by
          have hsym : W = G.edgeWeightFun w' b.1 a.1 := by
            rw [G.edgeWeightFun_symm w' b.1 a.1, hew]
          rw [hsym, ← compLoad_def G w' b.1 a.1, compLoad_eq_sum_erase G w' habG.symm,
            hnb_eq, Finset.sum_map]
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          have hbc : hR_tree.IsChild r' b c := (hR_tree.mem_childrenFinset_iff).1 hc
          rw [Function.Embedding.coeFn_mk, G.edgeWeightFun_of_adj w' (adj_val_of_induce hbc.adj)]
          exact hw'_apply_child hbc heq_k
        rw [hcomp_b, Finset.sum_const, nsmul_eq_mul]
        by_cases hcard : (hR_tree.childrenFinset r' b).card = 0
        · simp [hcard, sq_nonneg W]
        · have hc_pos : (0 : ℝ) < (hR_tree.childrenFinset r' b).card :=
            Nat.cast_pos.2 (Nat.pos_of_ne_zero hcard)
          have hstep_eq :
              ((hR_tree.childrenFinset r' b).card : ℝ) * stepVal b = W ^ 2 / (P + 1) := by
            dsimp only [stepVal, W, P]
            rw [← ha_eq]
            field_simp [hc_pos.ne', (by linarith : (0 : ℝ) < P + 1).ne']
          rw [hstep_eq]
          have hle1 : P / (P + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
          calc P * (W ^ 2 / (P + 1)) = W ^ 2 * (P / (P + 1)) := by ring
            _ ≤ W ^ 2 * 1 := mul_le_mul_of_nonneg_left hle1 (sq_nonneg W)
            _ = W ^ 2 := mul_one _
  obtain ⟨w, hw_pos, hw_pres, hw_curv⟩ := hrec (maxD + 1) (by omega)
  refine ⟨w, hw_pos, fun e hp ↦ hw_pres e (hedgeDepth_le_one_of_preserve e hp), ?_⟩
  intro u hu v hv huv
  let u' : R := ⟨u, hu⟩
  let v' : R := ⟨v, hv⟩
  have huv' : (G.induce R).Adj u' v' := huv
  rcases (hR_tree.adj_iff_isChild_or_isChild (o := r')).1 huv' with hc | hc
  · exact hw_curv u' v' hc (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ v')))
  · rw [G.weightedLinLuYau_comm]
    exact hw_curv v' u' hc (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ u')))

end RootedTreeExtension

/-! ### 2. Finite-Tree Fixed-Point Formula and Canonical Optimal Weight -/

section FiniteTreeFixedPoint

variable {V : Type*}

private lemma exists_pendant_reachable_edge {T : SimpleGraph V} [Finite V]
    (hT : T.IsTree) (e : T.edgeSet) :
    ∃ e_end : T.edgeSet, IsPendantEdge T e_end ∧
      ∀ P : T.edgeSet → Prop, P e →
        (∀ f g : T.edgeSet, ¬ Disjoint (f.1 : Set V) (g.1 : Set V) → P f → P g) →
        P e_end := by
  classical
  have := Fintype.ofFinite V
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u₀ v₀ =>
    have huv₀ : T.Adj u₀ v₀ := hs
    have : Nonempty V := ⟨u₀⟩
    obtain ⟨ℓ, _, hℓ_max⟩ :=
      Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := V)) (T.vertexLength u₀)
    have hℓ_ne : ℓ ≠ u₀ := fun h ↦ by
      have hv₀_le : T.vertexLength u₀ v₀ ≤ T.vertexLength u₀ ℓ :=
        hℓ_max ▸ Finset.le_sup' (T.vertexLength u₀) (Finset.mem_univ v₀)
      have hv₀_pos : 0 < T.vertexLength u₀ v₀ := hT.vertexLength_pos_of_ne huv₀.ne.symm
      rw [h, T.vertexLength_self] at hv₀_le; omega
    have hℓ_leaf : T.IsLeaf ℓ := isLeaf_iff.2 ⟨hT.treeParent u₀ ℓ, (hT.adj_treeParent hℓ_ne).symm,
      fun z hz ↦ by
        rcases (hT.adj_iff_isChild_or_isChild (o := u₀)).1 hz with hc | hc
        · have hlt : T.vertexLength u₀ ℓ < T.vertexLength u₀ z := by
            rw [hc.vertexLength_eq]; omega
          have hle : T.vertexLength u₀ z ≤ T.vertexLength u₀ ℓ :=
            hℓ_max ▸ Finset.le_sup' (T.vertexLength u₀) (Finset.mem_univ z)
          omega
        · exact (hT.isAncestor_treeParent_of_isChild hc).symm⟩
    obtain ⟨w, hℓw, _⟩ := isLeaf_iff.1 hℓ_leaf
    let e_end : T.edgeSet := ⟨s(ℓ, w), hℓw⟩
    have hp_end : IsPendantEdge T e_end := (isPendantEdge_mk_iff T hℓw).2 (Or.inl hℓ_leaf)
    refine ⟨e_end, hp_end, fun P hPe hprop ↦ ?_⟩
    obtain ⟨p⟩ := hT.connected u₀ ℓ
    have hwalk : ∀ {a b : V} (q : T.Walk a b) (f₀ : T.edgeSet),
        a ∈ f₀.1 → P f₀ → ∀ f₁ : T.edgeSet, b ∈ f₁.1 → P f₁ := by
      intro a b q
      induction q with
      | @nil a =>
        intro f₀ ha hPf₀ f₁ hb
        exact hprop f₀ f₁ (Set.not_disjoint_iff.2 ⟨a, ha, hb⟩) hPf₀
      | @cons a m b ham q ih =>
        intro f₀ ha hPf₀ f₁ hb
        let e_am : T.edgeSet := ⟨s(a, m), ham⟩
        have hPam : P e_am := hprop f₀ e_am
          (Set.not_disjoint_iff.2 ⟨a, ha, Sym2.mem_mk_left a m⟩) hPf₀
        exact ih e_am (Sym2.mem_mk_right a m) hPam f₁ hb
    exact hwalk p ⟨s(u₀, v₀), huv₀⟩ (Sym2.mem_mk_left u₀ v₀) hPe e_end (Sym2.mem_mk_left ℓ w)

/-- Every finite tree `T` admits a unique fixed point of `distortionMap T` in `[1, ∞)^{E(T)}`. -/
theorem existsUnique_distortionFixedPoint {T : SimpleGraph V} [Finite V] [T.LocallyFinite]
    (hT : T.IsTree) :
    ∃! wStar : T.edgeSet → ℝ, IsDistortionFixedPoint T wStar := by
  classical
  by_cases hne : Nonempty T.edgeSet
  · have := Fintype.ofFinite V
    have := Fintype.ofFinite T.edgeSet
    obtain ⟨r⟩ := hT.connected.nonempty
    have hind_tree : (T.induce (Set.univ : Set V)).IsTree := by
      let iso : T.induce (Set.univ : Set V) ≃g T :=
        { toEquiv := Equiv.Set.univ V, map_rel_iff' := Iff.rfl }
      exact ⟨iso.symm.connected_iff.1 hT.connected,
        fun u p hp ↦ hT.isAcyclic (p.map iso.toHom) (hp.map iso.injective)⟩
    obtain ⟨w_adm, hw_pos, _, hw_curv⟩ := exists_rooted_tree_extension
      (Set.mem_univ r) Set.finite_univ hind_tree (fun _ _ _ _ _ ↦ Set.mem_univ _)
      (T.isPosEdgeSetWeight_const zero_lt_one)
    have hadm : IsAdmissibleWeight T w_adm := (isAdmissibleWeight_iff T w_adm).2
      ⟨hw_pos, fun ⟨e, he⟩ ↦ by
        induction e using Sym2.ind with
        | _ u v => rw [T.edgeWeightedLinLuYau_mk _ he]; exact hw_curv u trivial v trivial he⟩
    obtain ⟨c, hc, hynorm, _⟩ := exists_normalized_smul hw_pos
      (weightDistortion_lt_top_of_finite hw_pos)
    have hy_feas : IsDistortionFeasible T (c • w_adm) :=
      (isDistortionFeasible_iff_admissible hT.isAcyclic (fun e ↦ hynorm.one_le e)).2
        (hadm.smul hc)
    obtain ⟨wStar, _, _, hwStar_fp, _, _, _⟩ :=
      monotone_iteration_converges hy_feas (Set.finite_range _).bddAbove
    refine ⟨wStar, hwStar_fp, fun x hx_fp ↦ ?_⟩
    suffices hle : ∀ a b : T.edgeSet → ℝ,
        IsDistortionFixedPoint T a → IsDistortionFixedPoint T b → ∀ e, a e ≤ b e by
      ext e; exact le_antisymm (hle x wStar hx_fp hwStar_fp e) (hle wStar x hwStar_fp hx_fp e)
    intro a b ha hb
    have ha_prop := ha.admissible_and_zero_on_nonPendant hT.isAcyclic
    have hb_prop := hb.admissible_and_zero_on_nonPendant hT.isAcyclic
    let ratio : T.edgeSet → ℝ := fun e ↦ a e / b e
    obtain ⟨e₀, _, he₀_max⟩ :=
      Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := T.edgeSet)) ratio
    set Rat : ℝ := ratio e₀
    have hRat_ge : ∀ f : T.edgeSet, ratio f ≤ Rat := fun f ↦
      he₀_max ▸ Finset.le_sup' ratio (Finset.mem_univ f)
    have ha_le_Rat : ∀ f : T.edgeSet, a f ≤ Rat * b f := fun f ↦ by
      have hb_pos : 0 < b f := lt_of_lt_of_le zero_lt_one (hb.one_le f)
      exact (div_le_iff₀ hb_pos).1 (hRat_ge f)
    have hRat_le_one : Rat ≤ 1 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨e_end, hp_end, hwalk_prop⟩ := exists_pendant_reachable_edge hT e₀
      have hprop_step : ∀ f g : T.edgeSet,
          ¬ Disjoint (f.1 : Set V) (g.1 : Set V) → ratio f = Rat → ratio g = Rat := by
        intro f g hnd hf_eq
        by_cases hfg : f = g
        · rwa [← hfg]
        · have hf_np : IsNonPendantEdge T f := by
            rw [isNonPendantEdge_iff]
            intro hp
            have h1 : ratio f = 1 := by simp [ratio, ha_prop.2.1 f hp, hb_prop.2.1 f hp]
            linarith
          obtain ⟨u, huf, hug⟩ := Set.not_disjoint_iff.1 hnd
          rcases f with ⟨sf, hsf⟩
          obtain ⟨v, hsf_eq⟩ := Sym2.mem_iff_exists.1 huf
          subst hsf_eq
          have huv : T.Adj u v := hsf
          rcases g with ⟨sg, hsg⟩
          obtain ⟨z, hsg_eq⟩ := Sym2.mem_iff_exists.1 hug
          subst hsg_eq
          have huz : T.Adj u z := hsg
          have hzv : z ≠ v := fun h ↦ hfg (by subst h; rfl)
          have hnp_uv : IsNonPendantEdge T ⟨s(u, v), huv⟩ := hf_np
          obtain ⟨hnu, hnv⟩ := (isNonPendantEdge_mk_iff T huv).1 hnp_uv
          have ha_eq : a ⟨s(u, v), huv⟩ = Real.sqrt (compLoad T a u v * compLoad T a v u) := by
            rw [← congrFun ha.map_eq ⟨s(u, v), huv⟩,
              distortionMap_of_isNonPendantEdge ha.one_le huv hnp_uv]
          have hb_eq : b ⟨s(u, v), huv⟩ = Real.sqrt (compLoad T b u v * compLoad T b v u) := by
            rw [← congrFun hb.map_eq ⟨s(u, v), huv⟩,
              distortionMap_of_isNonPendantEdge hb.one_le huv hnp_uv]
          have hb_pos : 0 < b ⟨s(u, v), huv⟩ := lt_of_lt_of_le zero_lt_one (hb.one_le _)
          have ha_val : a ⟨s(u, v), huv⟩ = Rat * b ⟨s(u, v), huv⟩ :=
            (div_eq_iff hb_pos.ne').1 hf_eq
          have hbu_pos : 0 < compLoad T b u v :=
            compLoad_pos_of_not_isLeaf hb_prop.1.pos huv hnu
          have hbv_pos : 0 < compLoad T b v u :=
            compLoad_pos_of_not_isLeaf hb_prop.1.pos huv.symm hnv
          have hau_nonneg : 0 ≤ compLoad T a u v := compLoad_nonneg ha_prop.1.pos huv
          have hav_nonneg : 0 ≤ compLoad T a v u := compLoad_nonneg ha_prop.1.pos huv.symm
          have hsq_eq : compLoad T a u v * compLoad T a v u =
              (Rat * compLoad T b u v) * (Rat * compLoad T b v u) := by
            have h1 : (a ⟨s(u, v), huv⟩) ^ 2 = (Rat * b ⟨s(u, v), huv⟩) ^ 2 :=
              congrArg (· ^ 2) ha_val
            rw [ha_eq, hb_eq, mul_pow, Real.sq_sqrt (mul_nonneg hau_nonneg hav_nonneg),
              Real.sq_sqrt (mul_nonneg hbu_pos.le hbv_pos.le)] at h1
            linarith
          have hload_le (x y : V) (hxy : T.Adj x y) :
              compLoad T a x y ≤ Rat * compLoad T b x y := by
            rw [compLoad_eq_sum_erase T a hxy, compLoad_eq_sum_erase T b hxy, Finset.mul_sum]
            refine Finset.sum_le_sum fun w hw ↦ ?_
            have hxw := (T.mem_neighborFinset x w).1 (Finset.mem_of_mem_erase hw)
            rw [T.edgeWeightFun_of_adj a hxw, T.edgeWeightFun_of_adj b hxw]
            exact ha_le_Rat ⟨s(x, w), hxw⟩
          have hlu := hload_le u v huv
          have hlv := hload_le v u huv.symm
          have hRat_pos : 0 < Rat := lt_trans zero_lt_one hgt
          have heq_u : compLoad T a u v = Rat * compLoad T b u v := by
            by_contra hne_u
            have hlt_u : compLoad T a u v < Rat * compLoad T b u v := lt_of_le_of_ne hlu hne_u
            have hstrict : compLoad T a u v * compLoad T a v u <
                (Rat * compLoad T b u v) * (Rat * compLoad T b v u) := by
              nlinarith [mul_pos hRat_pos hbu_pos, mul_pos hRat_pos hbv_pos]
            linarith
          rw [compLoad_eq_sum_erase T a huv, compLoad_eq_sum_erase T b huv, Finset.mul_sum] at heq_u
          have hz_mem : z ∈ (T.neighborFinset u).erase v :=
            Finset.mem_erase.2 ⟨hzv, (T.mem_neighborFinset u z).2 huz⟩
          have hterm_eq := (Finset.sum_eq_sum_iff_of_le fun w hw ↦ by
            have hxw := (T.mem_neighborFinset u w).1 (Finset.mem_of_mem_erase hw)
            rw [T.edgeWeightFun_of_adj a hxw, T.edgeWeightFun_of_adj b hxw]
            exact ha_le_Rat ⟨s(u, w), hxw⟩).1 heq_u z hz_mem
          rw [T.edgeWeightFun_of_adj a huz, T.edgeWeightFun_of_adj b huz] at hterm_eq
          have hbz_pos : 0 < b ⟨s(u, z), huz⟩ := lt_of_lt_of_le zero_lt_one (hb.one_le _)
          exact (div_eq_iff hbz_pos.ne').2 hterm_eq
      have hend_eq : ratio e_end = Rat := hwalk_prop (fun f ↦ ratio f = Rat) rfl hprop_step
      have hend_one : ratio e_end = 1 := by
        simp [ratio, ha_prop.2.1 e_end hp_end, hb_prop.2.1 e_end hp_end]
      linarith
    intro e
    have hb_pos : 0 < b e := lt_of_lt_of_le zero_lt_one (hb.one_le e)
    calc a e ≤ Rat * b e := ha_le_Rat e
      _ ≤ 1 * b e := mul_le_mul_of_nonneg_right hRat_le_one hb_pos.le
      _ = b e := one_mul _
  · have hemp : IsEmpty T.edgeSet := not_nonempty_iff.1 hne
    refine ⟨fun _ ↦ 1, (isDistortionFixedPoint_iff T _).2
      ⟨fun e ↦ IsEmpty.elim hemp e, funext fun e ↦ IsEmpty.elim hemp e⟩,
      fun x _ ↦ funext fun e ↦ IsEmpty.elim hemp e⟩

/-- The **canonical edge weight** `w_T^\star` of a finite tree `T`: the unique fixed point of
`distortionMap T` in `[1, ∞)^{E(T)}`. -/
noncomputable def canonicalTreeWeight (T : SimpleGraph V) [Finite V] [T.LocallyFinite]
    (hT : T.IsTree) : T.edgeSet → ℝ :=
  (existsUnique_distortionFixedPoint hT).choose

/-- `canonicalTreeWeight T hT` is a fixed point of `distortionMap T` in `[1, ∞)^{E(T)}`. -/
theorem isDistortionFixedPoint_canonicalTreeWeight {T : SimpleGraph V} [Finite V]
    [T.LocallyFinite] (hT : T.IsTree) :
    IsDistortionFixedPoint T (canonicalTreeWeight T hT) :=
  (existsUnique_distortionFixedPoint hT).choose_spec.1

/-- Uniqueness of `canonicalTreeWeight`: any fixed point of `distortionMap T` equals
`canonicalTreeWeight T hT`. -/
theorem eq_canonicalTreeWeight_of_isDistortionFixedPoint {T : SimpleGraph V} [Finite V]
    [T.LocallyFinite] (hT : T.IsTree) {x : T.edgeSet → ℝ} (hx : IsDistortionFixedPoint T x) :
    x = canonicalTreeWeight T hT :=
  (existsUnique_distortionFixedPoint hT).choose_spec.2 x hx

/-- `canonicalTreeWeight T hT` is at least `1` on every edge. -/
theorem one_le_canonicalTreeWeight {T : SimpleGraph V} [Finite V] [T.LocallyFinite]
    (hT : T.IsTree) (e : T.edgeSet) : 1 ≤ canonicalTreeWeight T hT e :=
  (isDistortionFixedPoint_canonicalTreeWeight hT).one_le e

/-- `canonicalTreeWeight T hT` is a positive edge-set weight. -/
theorem isPosEdgeSetWeight_canonicalTreeWeight {T : SimpleGraph V} [Finite V] [T.LocallyFinite]
    (hT : T.IsTree) : T.IsPosEdgeSetWeight (canonicalTreeWeight T hT) :=
  (T.isPosEdgeSetWeight_iff _).2 fun e ↦
    lt_of_lt_of_le zero_lt_one (one_le_canonicalTreeWeight hT e)

/-- `canonicalTreeWeight T hT` is admissible on `T`. -/
theorem isAdmissibleWeight_canonicalTreeWeight {T : SimpleGraph V} [Finite V] [T.LocallyFinite]
    (hT : T.IsTree) : IsAdmissibleWeight T (canonicalTreeWeight T hT) :=
  ((isDistortionFixedPoint_canonicalTreeWeight hT).admissible_and_zero_on_nonPendant
    hT.isAcyclic).1

/-- Every pendant edge of a finite tree `T` has canonical weight `1`. -/
theorem canonicalTreeWeight_of_isPendantEdge {T : SimpleGraph V} [Finite V] [T.LocallyFinite]
    (hT : T.IsTree) {e : T.edgeSet} (hp : IsPendantEdge T e) :
    canonicalTreeWeight T hT e = 1 :=
  ((isDistortionFixedPoint_canonicalTreeWeight hT).admissible_and_zero_on_nonPendant
    hT.isAcyclic).2.1 e hp

/-- Every non-pendant edge of a finite tree `T` has zero Lin–Lu–Yau curvature under
`canonicalTreeWeight T hT`. -/
theorem edgeWeightedLinLuYau_canonicalTreeWeight_of_isNonPendantEdge {T : SimpleGraph V}
    [Finite V] [T.LocallyFinite] (hT : T.IsTree) {e : T.edgeSet} (hnp : IsNonPendantEdge T e) :
    T.edgeWeightedLinLuYau (canonicalTreeWeight T hT) e = 0 :=
  ((isDistortionFixedPoint_canonicalTreeWeight hT).admissible_and_zero_on_nonPendant
    hT.isAcyclic).2.2 e hnp

/-- `canonicalTreeWeight T hT` is normalized (`inf_e w_T^\star(e) = 1`). -/
theorem isNormalizedWeight_canonicalTreeWeight {T : SimpleGraph V} [Finite V] [T.LocallyFinite]
    (hT : T.IsTree) : IsNormalizedWeight T (canonicalTreeWeight T hT) := by
  rw [isNormalizedWeight_iff]
  refine ⟨isPosEdgeSetWeight_canonicalTreeWeight hT, fun hne ↦ ?_⟩
  obtain ⟨e₀⟩ := hne
  obtain ⟨e_end, hp_end, _⟩ := exists_pendant_reachable_edge hT e₀
  have h1 : canonicalTreeWeight T hT e_end = 1 := canonicalTreeWeight_of_isPendantEdge hT hp_end
  have hbb : BddBelow (Set.range (canonicalTreeWeight T hT)) :=
    ⟨1, by rintro _ ⟨e, rfl⟩; exact one_le_canonicalTreeWeight hT e⟩
  have hne_range : (Set.range (canonicalTreeWeight T hT)).Nonempty :=
    ⟨canonicalTreeWeight T hT e₀, e₀, rfl⟩
  refine le_antisymm ((csInf_le hbb ⟨e_end, rfl⟩).trans_eq h1)
    (le_csInf hne_range (by rintro _ ⟨e, rfl⟩; exact one_le_canonicalTreeWeight hT e))

/-- `canonicalTreeWeight T hT` is coordinatewise minimal among normalized admissible weights. -/
theorem canonicalTreeWeight_le_of_normalized_admissible {T : SimpleGraph V} [Finite V]
    [T.LocallyFinite] (hT : T.IsTree) {z : T.edgeSet → ℝ}
    (hzn : IsNormalizedWeight T z) (hza : IsAdmissibleWeight T z) (e : T.edgeSet) :
    canonicalTreeWeight T hT e ≤ z e := by
  have hz_feas : IsDistortionFeasible T z :=
    (isDistortionFeasible_iff_admissible hT.isAcyclic (fun f ↦ hzn.one_le f)).2 hza
  obtain ⟨xStar, _, _, hxStar_fp, _, hxStar_le, _⟩ :=
    monotone_iteration_converges hz_feas (Set.finite_range z).bddAbove
  rw [← eq_canonicalTreeWeight_of_isDistortionFixedPoint hT hxStar_fp]
  exact hxStar_le e

/-- On every finite tree `T` with `E(T) ≠ ∅`, `DN_LLY(T) = sup_{e ∈ E(T)} w_T^\star(e)`. -/
theorem llyDistortion_eq_sSup_canonicalTreeWeight {T : SimpleGraph V} [Finite V]
    [T.LocallyFinite] (hT : T.IsTree) [Nonempty T.edgeSet] :
    llyDistortion T = ((sSup (Set.range (canonicalTreeWeight T hT)) : ℝ) : EReal) := by
  have hnorm := isNormalizedWeight_canonicalTreeWeight hT
  have hadm := isAdmissibleWeight_canonicalTreeWeight hT
  have hbdd : BddAbove (Set.range (canonicalTreeWeight T hT)) := (Set.finite_range _).bddAbove
  have hdist_w : weightDistortion T (canonicalTreeWeight T hT) =
      ((sSup (Set.range (canonicalTreeWeight T hT)) : ℝ) : EReal) :=
    weightDistortion_eq_sSup_of_normalized hnorm hbdd
  refine le_antisymm (hdist_w ▸ llyDistortion_le_of_admissible hadm) ?_
  rw [le_llyDistortion_iff]
  intro w hw
  obtain ⟨c, hc, hcnorm, hcdist⟩ := exists_normalized_smul hw.pos
    (weightDistortion_lt_top_of_finite hw.pos)
  rw [← hcdist, weightDistortion_eq_sSup_of_normalized hcnorm (Set.finite_range _).bddAbove]
  have hle_real : sSup (Set.range (canonicalTreeWeight T hT)) ≤ sSup (Set.range (c • w)) :=
    csSup_le (Set.range_nonempty _) (by
      rintro _ ⟨e, rfl⟩
      exact (canonicalTreeWeight_le_of_normalized_admissible hT hcnorm (hw.smul hc) e).trans
        (le_csSup (Set.finite_range (c • w)).bddAbove ⟨e, rfl⟩))
  exact_mod_cast hle_real

/-- Every finite tree has finite Lin–Lu–Yau curvature-distortion number `DN_LLY(T) < ∞`. -/
theorem llyDistortion_lt_top_of_finite_isTree {T : SimpleGraph V} [Finite V] [T.LocallyFinite]
    (hT : T.IsTree) : llyDistortion T < ⊤ := by
  by_cases hne : Nonempty T.edgeSet
  · rw [llyDistortion_eq_sSup_canonicalTreeWeight hT]; exact EReal.coe_lt_top _
  · rw [llyDistortion_of_isEmpty (not_nonempty_iff.1 hne)]; exact EReal.coe_lt_top 1

/-- `canonicalTreeWeight T hT` is an optimal edge weight on `T`. -/
theorem isOptimalWeight_canonicalTreeWeight {T : SimpleGraph V} [Finite V] [T.LocallyFinite]
    (hT : T.IsTree) : IsOptimalWeight T (canonicalTreeWeight T hT) := by
  rw [isOptimalWeight_iff]
  refine ⟨isAdmissibleWeight_canonicalTreeWeight hT, ?_⟩
  by_cases hne : Nonempty T.edgeSet
  · rw [weightDistortion_eq_sSup_of_normalized (isNormalizedWeight_canonicalTreeWeight hT)
      (Set.finite_range _).bddAbove, llyDistortion_eq_sSup_canonicalTreeWeight hT]
  · rw [weightDistortion_of_isEmpty (not_nonempty_iff.1 hne),
      llyDistortion_of_isEmpty (not_nonempty_iff.1 hne)]

/-- `canonicalTreeWeight T hT` is the unique normalized optimal edge weight on `T`. -/
theorem eq_canonicalTreeWeight_of_normalized_optimal {T : SimpleGraph V} [Finite V]
    [T.LocallyFinite] (hT : T.IsTree) {z : T.edgeSet → ℝ}
    (hzn : IsNormalizedWeight T z) (hzo : IsOptimalWeight T z) :
    z = canonicalTreeWeight T hT := by
  classical
  by_cases hne : Nonempty T.edgeSet
  · have := Fintype.ofFinite V
    have := Fintype.ofFinite T.edgeSet
    set wStar := canonicalTreeWeight T hT
    have hge : ∀ e, wStar e ≤ z e :=
      canonicalTreeWeight_le_of_normalized_admissible hT hzn hzo.admissible
    have hz_feas : IsDistortionFeasible T z :=
      (isDistortionFeasible_iff_admissible hT.isAcyclic (fun f ↦ hzn.one_le f)).2 hzo.admissible
    have hw_fp : IsDistortionFixedPoint T wStar := isDistortionFixedPoint_canonicalTreeWeight hT
    set D : ℝ := sSup (Set.range wStar)
    have hD_eq : llyDistortion T = (D : EReal) := llyDistortion_eq_sSup_canonicalTreeWeight hT
    have hz_sup : sSup (Set.range z) = D := by
      have h1 := hzo.distortion_eq
      rw [weightDistortion_eq_sSup_of_normalized hzn (Set.finite_range z).bddAbove, hD_eq] at h1
      exact_mod_cast h1
    have hz_le_D : ∀ e, z e ≤ D := fun e ↦
      hz_sup ▸ le_csSup (Set.finite_range z).bddAbove ⟨e, rfl⟩
    by_cases hD1 : D ≤ 1
    · ext e
      exact le_antisymm ((hz_le_D e).trans (hD1.trans (one_le_canonicalTreeWeight hT e))) (hge e)
    · push Not at hD1
      obtain ⟨e₀, _, he₀_sup⟩ :=
        Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := T.edgeSet)) wStar
      have hw_e₀ : wStar e₀ = D := by
        rw [← he₀_sup]
        obtain ⟨a₀, _, ha₀⟩ :=
          Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := T.edgeSet)) wStar
        refine (IsGreatest.csSup_eq (s := Set.range wStar)
          ⟨⟨a₀, ha₀.symm⟩, fun _ ⟨a, ha⟩ ↦
            ha ▸ ha₀.symm ▸ Finset.le_sup' wStar (Finset.mem_univ a)⟩).symm
      by_contra hne_z
      have hex_gt : ∃ f : T.edgeSet, wStar f < z f := by
        by_contra hall; push Not at hall
        exact hne_z (funext fun f ↦ le_antisymm (hall f) (hge f))
      obtain ⟨f, hf_gt⟩ := hex_gt
      have hprop : ∀ g₁ g₂ : T.edgeSet,
          ¬ Disjoint (g₁.1 : Set V) (g₂.1 : Set V) →
          IsNonPendantEdge T g₂ → wStar g₁ < z g₁ → wStar g₂ < z g₂ := by
        intro g₁ g₂ hnd hnp₂ hlt₁
        by_cases hg : g₁ = g₂
        · rwa [← hg]
        · obtain ⟨u, hu₁, hu₂⟩ := Set.not_disjoint_iff.1 hnd
          rcases g₁ with ⟨s₁, hs₁⟩
          obtain ⟨x, hs₁_eq⟩ := Sym2.mem_iff_exists.1 hu₁; subst hs₁_eq
          rcases g₂ with ⟨s₂, hs₂⟩
          obtain ⟨v, hs₂_eq⟩ := Sym2.mem_iff_exists.1 hu₂; subst hs₂_eq
          have hux : T.Adj u x := hs₁
          have huv : T.Adj u v := hs₂
          have hxv : x ≠ v := fun h ↦ hg (Subtype.ext (show s(u, x) = s(u, v) by rw [h]))
          obtain ⟨hnu, hnv⟩ := (isNonPendantEdge_mk_iff T huv).1 hnp₂
          have hlu_lt : compLoad T wStar u v < compLoad T z u v := by
            rw [compLoad_eq_sum_erase T wStar huv, compLoad_eq_sum_erase T z huv]
            refine Finset.sum_lt_sum (fun w hw ↦ ?_) ⟨x, Finset.mem_erase.2
              ⟨hxv, (T.mem_neighborFinset u x).2 hux⟩, ?_⟩
            · have huw := (T.mem_neighborFinset u w).1 (Finset.mem_of_mem_erase hw)
              rw [T.edgeWeightFun_of_adj wStar huw, T.edgeWeightFun_of_adj z huw]
              exact hge ⟨s(u, w), huw⟩
            · rw [T.edgeWeightFun_of_adj wStar hux, T.edgeWeightFun_of_adj z hux]
              exact hlt₁
          have hlv_le : compLoad T wStar v u ≤ compLoad T z v u := compLoad_mono hge huv.symm
          have hlu_pos : 0 < compLoad T wStar u v :=
            compLoad_pos_of_not_isLeaf (isPosEdgeSetWeight_canonicalTreeWeight hT) huv hnu
          have hlv_pos : 0 < compLoad T wStar v u :=
            compLoad_pos_of_not_isLeaf (isPosEdgeSetWeight_canonicalTreeWeight hT) huv.symm hnv
          have hw_eq : wStar ⟨s(u, v), huv⟩ =
              Real.sqrt (compLoad T wStar u v * compLoad T wStar v u) := by
            rw [← congrFun hw_fp.map_eq ⟨s(u, v), huv⟩,
              distortionMap_of_isNonPendantEdge hw_fp.one_le huv hnp₂]
          have hz_ge : Real.sqrt (compLoad T z u v * compLoad T z v u) ≤ z ⟨s(u, v), huv⟩ := by
            have h := hz_feas.map_le ⟨s(u, v), huv⟩
            rw [distortionMap_mk T z huv, max_le_iff] at h; exact h.2
          have hmul_lt : compLoad T wStar u v * compLoad T wStar v u <
              compLoad T z u v * compLoad T z v u := by nlinarith
          rw [hw_eq]
          exact (Real.sqrt_lt_sqrt (mul_pos hlu_pos hlv_pos).le hmul_lt).trans_le hz_ge
      have hnp_e₀ : IsNonPendantEdge T e₀ := by
        rw [isNonPendantEdge_iff]
        intro hp
        have h1 : wStar e₀ = 1 := canonicalTreeWeight_of_isPendantEdge hT hp
        linarith
      rcases f with ⟨sf, hsf⟩
      rcases e₀ with ⟨se₀, hse₀⟩
      induction sf using Sym2.ind with
      | _ uf vf =>
        induction se₀ using Sym2.ind with
        | _ u₀ v₀ =>
          obtain ⟨p, hp⟩ := (hT.connected uf u₀).exists_isPath
          have hwalk_gt : ∀ {a b : V} (q : T.Walk a b), q.IsPath →
              ∀ g_start : T.edgeSet, a ∈ g_start.1 → wStar g_start < z g_start →
              ∀ g_end : T.edgeSet, b ∈ g_end.1 → IsNonPendantEdge T g_end →
              wStar g_end < z g_end := by
            intro a b q
            induction q with
            | @nil a =>
              intro _ g_s ha hlt_s g_e hb hnp_e
              exact hprop g_s g_e (Set.not_disjoint_iff.2 ⟨a, ha, hb⟩) hnp_e hlt_s
            | @cons a m b ham q ih =>
              intro hqp g_s ha hlt_s g_e hb hnp_e
              let e_am : T.edgeSet := ⟨s(a, m), ham⟩
              cases q with
              | nil =>
                by_cases hge_am : g_e = e_am
                · rw [hge_am] at hnp_e ⊢
                  exact hprop g_s e_am
                    (Set.not_disjoint_iff.2 ⟨a, ha, Sym2.mem_mk_left a m⟩) hnp_e hlt_s
                · by_cases hgs_am : g_s = e_am
                  · exact hprop g_s g_e (Set.not_disjoint_iff.2 ⟨m,
                      hgs_am ▸ Sym2.mem_mk_right a m, hb⟩) hnp_e hlt_s
                  · have hna : ¬ T.IsLeaf a := by
                      intro hla
                      rcases g_s with ⟨ss, hss⟩
                      obtain ⟨x, hss_eq⟩ := Sym2.mem_iff_exists.1 ha; subst hss_eq
                      have hxm : x = m := hla.eq_of_adj hss ham
                      exact hgs_am (Subtype.ext (show s(a, x) = s(a, m) by rw [hxm]))
                    have hnm : ¬ T.IsLeaf m := by
                      intro hlm
                      rcases g_e with ⟨se, hse⟩
                      obtain ⟨y, hse_eq⟩ := Sym2.mem_iff_exists.1 hb; subst hse_eq
                      have hya : y = a := hlm.eq_of_adj hse ham.symm
                      exact hge_am (Subtype.ext (show s(m, y) = s(a, m) by rw [hya, Sym2.eq_swap]))
                    have hnp_am : IsNonPendantEdge T e_am :=
                      (isNonPendantEdge_mk_iff T ham).2 ⟨hna, hnm⟩
                    have hlt_am := hprop g_s e_am
                      (Set.not_disjoint_iff.2 ⟨a, ha, Sym2.mem_mk_left a m⟩) hnp_am hlt_s
                    exact hprop e_am g_e
                      (Set.not_disjoint_iff.2 ⟨m, Sym2.mem_mk_right a m, hb⟩) hnp_e hlt_am
              | @cons m m₂ b hmm₂ q' =>
                have hne_am₂ : a ≠ m₂ := fun h ↦ by
                  subst h
                  have hnd := hqp.support_nodup
                  simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                  exact hnd.1 (Or.inr (Walk.start_mem_support q'))
                have hnm : ¬ T.IsLeaf m := fun hlm ↦ hne_am₂ (hlm.eq_of_adj ham.symm hmm₂)
                by_cases hgs_am : g_s = e_am
                · exact ih (Walk.IsPath.of_cons hqp) g_s
                    (hgs_am ▸ Sym2.mem_mk_right a m) hlt_s g_e hb hnp_e
                · have hna : ¬ T.IsLeaf a := by
                    intro hla
                    rcases g_s with ⟨ss, hss⟩
                    obtain ⟨x, hss_eq⟩ := Sym2.mem_iff_exists.1 ha; subst hss_eq
                    have hxm : x = m := hla.eq_of_adj hss ham
                    exact hgs_am (Subtype.ext (show s(a, x) = s(a, m) by rw [hxm]))
                  have hnp_am : IsNonPendantEdge T e_am :=
                    (isNonPendantEdge_mk_iff T ham).2 ⟨hna, hnm⟩
                  have hlt_am := hprop g_s e_am
                    (Set.not_disjoint_iff.2 ⟨a, ha, Sym2.mem_mk_left a m⟩) hnp_am hlt_s
                  exact ih (Walk.IsPath.of_cons hqp) e_am
                    (Sym2.mem_mk_right a m) hlt_am g_e hb hnp_e
          have hgt_e₀ : wStar ⟨s(u₀, v₀), hse₀⟩ < z ⟨s(u₀, v₀), hse₀⟩ :=
            hwalk_gt p hp ⟨s(uf, vf), hsf⟩ (Sym2.mem_mk_left uf vf) hf_gt
              ⟨s(u₀, v₀), hse₀⟩ (Sym2.mem_mk_left u₀ v₀) hnp_e₀
          have hz_le := hz_le_D ⟨s(u₀, v₀), hse₀⟩
          linarith [hw_e₀]
  · have hemp : IsEmpty T.edgeSet := not_nonempty_iff.1 hne
    exact funext fun e ↦ IsEmpty.elim hemp e

/-- On a finite tree `T`, optimal weights are precisely the positive scalar multiples of
`canonicalTreeWeight T hT`. -/
theorem isOptimalWeight_iff_exists_pos_smul_canonicalTreeWeight {T : SimpleGraph V} [Finite V]
    [T.LocallyFinite] (hT : T.IsTree) (z : T.edgeSet → ℝ) :
    IsOptimalWeight T z ↔ ∃ c : ℝ, 0 < c ∧ z = c • canonicalTreeWeight T hT := by
  constructor
  · intro hzo
    obtain ⟨c, hc, hcnorm, _⟩ := exists_normalized_smul hzo.admissible.pos
      (weightDistortion_lt_top_of_finite hzo.admissible.pos)
    have hco : IsOptimalWeight T (c • z) := hzo.smul hc
    have heq := eq_canonicalTreeWeight_of_normalized_optimal hT hcnorm hco
    refine ⟨c⁻¹, inv_pos.2 hc, ?_⟩
    rw [← heq, inv_smul_smul₀ hc.ne']
  · rintro ⟨c, hc, rfl⟩
    exact (isOptimalWeight_canonicalTreeWeight hT).smul hc

/-- Complete finite-tree fixed-point formula and canonical optimal weight characterization for a
finite tree `T` with `E(T) ≠ ∅`. -/
theorem finite_tree_fixed_point_formula {T : SimpleGraph V} [Finite V] [T.LocallyFinite]
    (hT : T.IsTree) [Nonempty T.edgeSet] :
    (∃! wStar : T.edgeSet → ℝ, IsDistortionFixedPoint T wStar) ∧
    llyDistortion T = ((sSup (Set.range (canonicalTreeWeight T hT)) : ℝ) : EReal) ∧
    (∀ z : T.edgeSet → ℝ, IsNormalizedWeight T z → IsAdmissibleWeight T z →
      ∀ e : T.edgeSet, canonicalTreeWeight T hT e ≤ z e) ∧
    IsNormalizedWeight T (canonicalTreeWeight T hT) ∧
    IsOptimalWeight T (canonicalTreeWeight T hT) ∧
    (∀ z : T.edgeSet → ℝ, IsNormalizedWeight T z → IsOptimalWeight T z →
      z = canonicalTreeWeight T hT) ∧
    (∀ z : T.edgeSet → ℝ, IsOptimalWeight T z ↔
      ∃ c : ℝ, 0 < c ∧ z = c • canonicalTreeWeight T hT) ∧
    (∀ e : T.edgeSet, IsPendantEdge T e → canonicalTreeWeight T hT e = 1) ∧
    (∀ e : T.edgeSet, IsNonPendantEdge T e →
      T.edgeWeightedLinLuYau (canonicalTreeWeight T hT) e = 0) :=
  ⟨existsUnique_distortionFixedPoint hT,
   llyDistortion_eq_sSup_canonicalTreeWeight hT,
   fun _ hzn hza e ↦ canonicalTreeWeight_le_of_normalized_admissible hT hzn hza e,
   isNormalizedWeight_canonicalTreeWeight hT,
   isOptimalWeight_canonicalTreeWeight hT,
   fun _ hzn hzo ↦ eq_canonicalTreeWeight_of_normalized_optimal hT hzn hzo,
   isOptimalWeight_iff_exists_pos_smul_canonicalTreeWeight hT,
   fun _ hp ↦ canonicalTreeWeight_of_isPendantEdge hT hp,
   fun _ hnp ↦ edgeWeightedLinLuYau_canonicalTreeWeight_of_isNonPendantEdge hT hnp⟩

end FiniteTreeFixedPoint

end Papers.arxiv_2609_12125
