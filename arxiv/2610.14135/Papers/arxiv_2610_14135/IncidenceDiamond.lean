module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Luo, Hao Hu, "Reconstruction and
   Symmetry of Two-Token Graphs", arXiv:2610.14135, https://arxiv.org/abs/2610.14135v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14135.Prerequisites.Combinatorics.SimpleGraph.TokenGraph.Basic

import Papers.arxiv_2610_14135.CorrectedMoment
import Mathlib.Tactic.Linarith

/-!
# Incidence Pairs and Diamond Lemma for Two-Token Graphs

Formalization under standard Lean axioms of the unlabelled incidence/diamond lemma of Section 5.3
("Incidence and boundary pairs") of Yuanming Luo and Hao Hu, *Reconstruction and Symmetry of
Two-Token Graphs* (`arXiv:2610.14135v1`,
`Reconstruction_and_Symmetry_of_Two_Token_Graphs.tex`).

## Main declarations

- `Papers.arxiv_2610_14135.PairwiseIntersecting`: predicate asserting that no two configurations
  in a set of token pairs are disjoint.
- `Papers.arxiv_2610_14135.pairwiseIntersecting_of_mem`: sets sharing a vertex are pairwise
  intersecting.
- `Papers.arxiv_2610_14135.codeg_two_of_disjoint_images`: disjoint images with a non-edge
  common neighbor force two-token codegree `2`.
- `Papers.arxiv_2610_14135.incidence_diamond`: the unlabelled incidence/diamond lemma of Section
  5.3, showing that disjoint images `φ(vx), φ(vy)` of incident edges force a twin pair `{v, w}` in
  `G`, a twin pair `{V', W'}` in `H`, and the six-pair diamond correspondence.

## Source correspondence

`Reconstruction_and_Symmetry_of_Two_Token_Graphs.tex`, Section 5.3:
- Lines 595–683 (unlabelled incidence/diamond lemma): `incidence_diamond`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14135

open SimpleGraph Finset Function

/-! ### 1. Basic Graph, Codegree, and Cross-Moment Helpers -/

section Helpers

variable {V W : Type*}

private lemma finite_tokenPair [Finite V] : Finite {s : Finset V // s.card = 2} := by
  let _ : Fintype V := Fintype.ofFinite V
  exact inferInstance

private lemma tokenPair_ne_of_notMem {α : Type*} {a b c d : α}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) :
    tokenPair hab ≠ tokenPair hcd := by
  intro h; rw [tokenPair_eq_iff hab hcd] at h
  rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> contradiction

/-- A set of two-element configurations is pairwise intersecting if no two elements are disjoint. -/
def PairwiseIntersecting (S : Set {s : Finset W // s.card = 2}) : Prop :=
  ∀ ⦃P Q : {s : Finset W // s.card = 2}⦄, P ∈ S → Q ∈ S → ¬ Disjoint P.1 Q.1

/-- Definitional unfolding of `PairwiseIntersecting`. -/
theorem pairwiseIntersecting_def (S : Set {s : Finset W // s.card = 2}) :
    PairwiseIntersecting S =
      ∀ ⦃P Q : {s : Finset W // s.card = 2}⦄, P ∈ S → Q ∈ S → ¬ Disjoint P.1 Q.1 := by
  rfl

/-- Characterization of `PairwiseIntersecting`. -/
@[simp] theorem pairwiseIntersecting_iff (S : Set {s : Finset W // s.card = 2}) :
    PairwiseIntersecting S ↔
      ∀ ⦃P Q : {s : Finset W // s.card = 2}⦄, P ∈ S → Q ∈ S → ¬ Disjoint P.1 Q.1 := by
  rfl

/-- Any set of two-element configurations sharing a common vertex is pairwise intersecting. -/
lemma pairwiseIntersecting_of_mem {S : Set {s : Finset W // s.card = 2}} {w : W}
    (hw : ∀ P ∈ S, w ∈ P.1) : PairwiseIntersecting S := fun _ _ hP hQ hdisj ↦
  Finset.disjoint_left.mp hdisj (hw _ hP) (hw _ hQ)

private lemma isTwins_adj_iff {G : SimpleGraph V} {a b z : V} (h : G.IsTwin a b)
    (hza : z ≠ a) (hzb : z ≠ b) : G.Adj a z ↔ G.Adj b z :=
  ((isTwin_iff_forall_adj_of_ne G a b).mp h).2 z hza hzb

private lemma image_commonNeighbors {α β : Type*} {X : SimpleGraph α} {Y : SimpleGraph β}
    (e : X ≃g Y) (x y : α) :
    e '' X.commonNeighbors x y = Y.commonNeighbors (e x) (e y) := by
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨e.map_adj_iff.mpr hz.1, e.map_adj_iff.mpr hz.2⟩
  · intro hw
    refine ⟨e.symm w, ⟨?_, ?_⟩, e.apply_symm_apply w⟩
    · simpa using e.symm.map_adj_iff.mpr hw.1
    · simpa using e.symm.map_adj_iff.mpr hw.2

private lemma ncard_commonNeighbors_iso {α β : Type*} {X : SimpleGraph α} {Y : SimpleGraph β}
    (e : X ≃g Y) (x y : α) :
    (Y.commonNeighbors (e x) (e y)).ncard = (X.commonNeighbors x y).ncard := by
  rw [← image_commonNeighbors e x y, Set.ncard_image_of_injective _ e.injective]

/-- If an edge-preserving isomorphism sends `P₁, P₂` to disjoint pairs and `P₁, P₂` share a
non-edge common neighbor, then `P₁` and `P₂` have codegree `2` in `G.twoTokenGraph`. -/
lemma codeg_two_of_disjoint_images [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G.twoTokenGraph ≃g H.twoTokenGraph) (hφ : φ '' G.tokenEdgeSet = H.tokenEdgeSet)
    {P₁ P₂ : {s : Finset V // s.card = 2}} (hdisj : Disjoint (φ P₁).1 (φ P₂).1)
    (hnon : ∃ Q ∈ G.twoTokenGraph.commonNeighbors P₁ P₂, Q ∉ G.tokenEdgeSet) :
    (G.twoTokenGraph.commonNeighbors P₁ P₂).ncard = 2 := by
  classical
  let _ := finite_tokenPair (V := V)
  obtain ⟨Q, hQ_mem, hQ_not⟩ := hnon
  obtain ⟨a, b, hab, h1⟩ := exists_tokenPair_eq (φ P₁)
  obtain ⟨c, d, hcd, h2⟩ := exists_tokenPair_eq (φ P₂)
  have hdisj' : Disjoint (tokenPair hab).1 (tokenPair hcd).1 := by rwa [← h1, ← h2]
  have hne : ∀ {u u' : W}, u ∈ (tokenPair hab).1 → u' ∈ (tokenPair hcd).1 → u ≠ u' :=
    fun hu hu' heq ↦ Finset.disjoint_left.mp hdisj' hu (heq ▸ hu')
  have hac : a ≠ c := hne ((mem_tokenPair_iff hab).mpr (.inl rfl))
    ((mem_tokenPair_iff hcd).mpr (.inl rfl))
  have had : a ≠ d := hne ((mem_tokenPair_iff hab).mpr (.inl rfl))
    ((mem_tokenPair_iff hcd).mpr (.inr rfl))
  have hbc : b ≠ c := hne ((mem_tokenPair_iff hab).mpr (.inr rfl))
    ((mem_tokenPair_iff hcd).mpr (.inl rfl))
  have hbd : b ≠ d := hne ((mem_tokenPair_iff hab).mpr (.inr rfl))
    ((mem_tokenPair_iff hcd).mpr (.inr rfl))
  have hnc_eq : (G.twoTokenGraph.commonNeighbors P₁ P₂).ncard =
      (H.twoTokenGraph.commonNeighbors (tokenPair hab) (tokenPair hcd)).ncard := by
    rw [← ncard_commonNeighbors_iso φ P₁ P₂, h1, h2]
  have hpos : 0 < (H.twoTokenGraph.commonNeighbors (tokenPair hab) (tokenPair hcd)).ncard := by
    have hfin : (G.twoTokenGraph.commonNeighbors P₁ P₂).Finite := Set.toFinite _
    rw [← hnc_eq]
    exact (Set.ncard_pos hfin).mpr ⟨Q, hQ_mem⟩
  rw [ncard_commonNeighbors_twoTokenGraph_tokenPair_disjoint H hab hcd hac had hbc hbd]
    at hnc_eq hpos
  have hnot4 : (H.twoTokenGraph.commonNeighbors (tokenPair hab) (tokenPair hcd)).ncard ≠ 4 := by
    intro h4
    rw [ncard_commonNeighbors_twoTokenGraph_disjoint_eq_four_iff H hab hcd hac had hbc hbd] at h4
    obtain ⟨hac_a, hbd_a, had_a, hbc_a⟩ := h4
    have hφQ : φ Q ∈ H.twoTokenGraph.commonNeighbors (tokenPair hab) (tokenPair hcd) := by
      rw [← h1, ← h2, ← image_commonNeighbors φ P₁ P₂]; exact ⟨Q, hQ_mem, rfl⟩
    rw [mem_commonNeighbors_twoTokenGraph_tokenPair_disjoint H hab hcd hac had hbc hbd] at hφQ
    have hmemH : φ Q ∈ H.tokenEdgeSet := by
      rcases hφQ with ⟨_, _, h | h⟩ | ⟨_, _, h | h⟩ <;>
        rw [h, tokenPair_mem_tokenEdgeSet_iff]
      exacts [had_a, hbc_a, hac_a, hbd_a]
    rw [← hφ] at hmemH
    obtain ⟨Q', hQ', hQQ'⟩ := hmemH
    exact hQ_not (φ.injective hQQ' ▸ hQ')
  rw [ncard_commonNeighbors_twoTokenGraph_tokenPair_disjoint H hab hcd hac had hbc hbd] at hnot4
  by_cases h1 : H.Adj a c ∧ H.Adj b d <;> by_cases h2 : H.Adj a d ∧ H.Adj b c <;>
    simp only [h1, h2, and_self, ite_true, ite_false] at hnc_eq hpos hnot4
  all_goals omega

private lemma commonNeighbors_two_of_ncard_eq_two [Finite V] {G : SimpleGraph V} {x y v : V}
    (hv : v ∈ G.commonNeighbors x y) (hnc : (G.commonNeighbors x y).ncard = 2) :
    ∃ w : V, w ≠ v ∧ w ≠ x ∧ w ≠ y ∧ G.commonNeighbors x y = {v, w} := by
  have hnt : (G.commonNeighbors x y).Nontrivial :=
    (Set.one_lt_ncard_iff_nontrivial_and_finite.mp (by omega)).1
  obtain ⟨w, hw, hwv⟩ := hnt.exists_ne v
  have hsub : ({v, w} : Set V) ⊆ G.commonNeighbors x y := by
    intro z hz; rcases Set.mem_insert_iff.mp hz with rfl | hz'
    exacts [hv, (Set.mem_singleton_iff.mp hz') ▸ hw]
  have hnc_pair : ({v, w} : Set V).ncard = 2 := Set.ncard_pair hwv.symm
  have hwx : w ≠ x := fun h ↦ G.loopless.irrefl x (h ▸ hw.1.symm)
  have hwy : w ≠ y := fun h ↦ G.loopless.irrefl y (h ▸ hw.2.symm)
  exact ⟨w, hwv, hwx, hwy,
    (Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)).symm⟩

private lemma not_closed_four_subset [Finite W] {H : SimpleGraph W} (hH : H.Connected)
    (hW : 5 ≤ Nat.card W) {V' W' X' Y' : W}
    (htw_VW : H.IsTwin V' W') (htw_XY : H.IsTwin X' Y')
    (hnVW : ¬ H.Adj V' W') (hnXY : ¬ H.Adj X' Y')
    (hcn_XY : H.commonNeighbors X' Y' = {V', W'})
    (hcn_WV : H.commonNeighbors W' V' = {X', Y'}) : False := by
  let S : Set W := {V', W', X', Y'}
  have step_pair : ∀ {p q r s b : W}, H.IsTwin p q → ¬ H.Adj p q →
      H.commonNeighbors p q = {r, s} → H.Adj p b → b = r ∨ b = s := by
    intro p q r s b htw hnpq hcn hpb
    have hbp : b ≠ p := hpb.ne.symm
    have hbq : b ≠ q := fun h ↦ hnpq (h ▸ hpb)
    have hqb : H.Adj q b := (isTwins_adj_iff htw hbp hbq).mp hpb
    have hbc : b ∈ H.commonNeighbors p q := ⟨hpb, hqb⟩
    rw [hcn] at hbc; simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hbc
  have hclosed : ∀ a ∈ S, ∀ b : W, H.Adj a b → b ∈ S := by
    intro a ha b hab
    have hcn_VW : H.commonNeighbors V' W' = {X', Y'} := by rw [commonNeighbors_symm, hcn_WV]
    have hcn_YX : H.commonNeighbors Y' X' = {V', W'} := by rw [commonNeighbors_symm, hcn_XY]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, S] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl
    · rcases step_pair htw_VW hnVW hcn_VW hab with rfl | rfl <;> tauto
    · rcases step_pair htw_VW.symm (fun h ↦ hnVW h.symm) hcn_WV hab with rfl | rfl <;> tauto
    · rcases step_pair htw_XY hnXY hcn_XY hab with rfl | rfl <;> tauto
    · rcases step_pair htw_XY.symm (fun h ↦ hnXY h.symm) hcn_YX hab with rfl | rfl <;> tauto
  have hwalk : ∀ {a b : W}, H.Walk a b → a ∈ S → b ∈ S := by
    intro a b p; induction p with
    | nil => exact fun h ↦ h
    | @cons u v _ huv _ ih => exact fun hu ↦ ih (hclosed u hu v huv)
  have huniv : Set.univ ⊆ S := fun b _ ↦ by
    obtain ⟨p⟩ := hH V' b
    exact hwalk p (by simp [S])
  have hcard_le : Nat.card W ≤ S.ncard := by
    rw [← Set.ncard_univ]; exact Set.ncard_le_ncard huniv (Set.toFinite S)
  have hS_le : S.ncard ≤ 4 := by
    have h1 := Set.ncard_insert_le V' ({W', X', Y'} : Set W)
    have h2 := Set.ncard_insert_le W' ({X', Y'} : Set W)
    have h3 := Set.ncard_insert_le X' ({Y'} : Set W)
    rw [Set.ncard_singleton] at h3
    dsimp only [S]; omega
  omega

private lemma moment_cross_step [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G.twoTokenGraph ≃g H.twoTokenGraph) (hφ : φ '' G.tokenEdgeSet = H.tokenEdgeSet)
    {v w x y : V} (hvw : v ≠ w) (hxy : x ≠ y)
    (hvx : G.Adj v x) (hwx : G.Adj w x) (hvy : G.Adj v y) (hwy : G.Adj w y)
    (hnxy : ¬ G.Adj x y) (hcn_xy : G.commonNeighbors x y = {v, w})
    {V' W' P Q R S : W} (hVW' : V' ≠ W') (hPQ : P ≠ Q) (hRS : R ≠ S)
    (hPR : H.Adj P R) (hQR : H.Adj Q R) (hPS : H.Adj P S) (hQS : H.Adj Q S)
    (hnRS : ¬ H.Adj R S) (hcn_RS : H.commonNeighbors R S = {P, Q})
    (hneq_diag : tokenPair hPQ ≠ tokenPair hRS)
    (hset : ({φ (tokenPair hvw), φ (tokenPair hxy)} : Set {s : Finset W // s.card = 2}) =
      {tokenPair hPQ, tokenPair hRS})
    (hφ_vw : φ (tokenPair hvw) = tokenPair hVW')
    (hφ_vx : φ (tokenPair hvx.ne) = tokenPair hPR.ne)
    (hφ_wx : φ (tokenPair hwx.ne) = tokenPair hQR.ne)
    (hφ_vy : φ (tokenPair hvy.ne) = tokenPair hQS.ne)
    (hφ_wy : φ (tokenPair hwy.ne) = tokenPair hPS.ne) :
    G.IsTwin v w ∧ H.IsTwin P Q ∧ H.IsTwin V' W' := by
  classical
  let _ := finite_tokenPair (V := V)
  let _ := finite_tokenPair (V := W)
  let _ : Fintype {s : Finset V // s.card = 2} := Fintype.ofFinite _
  let _ : Fintype {s : Finset W // s.card = 2} := Fintype.ofFinite _
  have hφ_dx : isoPermVec φ (diffVec hvw ⟨x, mem_complPair_of_adj hvx hwx⟩) =
      diffVec hPQ ⟨R, mem_complPair_of_adj hPR hQR⟩ := by
    rw [diffVec_def, diffVec_def, isoPermVec_sub, isoPermVec_tokenBasisVec,
      isoPermVec_tokenBasisVec]
    dsimp only
    rw [show tokenPair (ne_fst_of_mem_compl ⟨x, mem_complPair_of_adj hvx hwx⟩) =
        tokenPair hvx.ne from rfl,
      show tokenPair (ne_snd_of_mem_compl ⟨x, mem_complPair_of_adj hvx hwx⟩) =
        tokenPair hwx.ne from rfl,
      hφ_vx, hφ_wx]
  have hφ_dy : isoPermVec φ (diffVec hvw ⟨y, mem_complPair_of_adj hvy hwy⟩) =
      - diffVec hPQ ⟨S, mem_complPair_of_adj hPS hQS⟩ := by
    rw [diffVec_def, diffVec_def, isoPermVec_sub, isoPermVec_tokenBasisVec,
      isoPermVec_tokenBasisVec]
    dsimp only
    rw [show tokenPair (ne_fst_of_mem_compl ⟨y, mem_complPair_of_adj hvy hwy⟩) =
        tokenPair hvy.ne from rfl,
      show tokenPair (ne_snd_of_mem_compl ⟨y, mem_complPair_of_adj hvy hwy⟩) =
        tokenPair hwy.ne from rfl,
      hφ_vy, hφ_wy]
    rw [neg_sub]
  have hinter := isoPermVec_correctedMomentOp φ hvw hxy hPQ hRS hneq_diag hset
    (diffVec hvw ⟨y, mem_complPair_of_adj hvy hwy⟩)
  have hdot :
      diffVec hvw ⟨x, mem_complPair_of_adj hvx hwx⟩ ⬝ᵥ
        correctedMomentOp G hvw hxy (diffVec hvw ⟨y, mem_complPair_of_adj hvy hwy⟩) =
      -(diffVec hPQ ⟨R, mem_complPair_of_adj hPR hQR⟩ ⬝ᵥ
        correctedMomentOp H hPQ hRS (diffVec hPQ ⟨S, mem_complPair_of_adj hPS hQS⟩)) := by
    rw [← isoPermVec_dotProduct φ, hinter, hφ_dx, hφ_dy, map_neg, dotProduct_neg]
  have hge1 := corrected_moment_nonneg G hvw hxy hvx hwx hvy hwy hnxy hcn_xy
  have hge2 := corrected_moment_nonneg H hPQ hRS hPR hQR hPS hQS hnRS hcn_RS
  have hz1 : diffVec hvw ⟨x, mem_complPair_of_adj hvx hwx⟩ ⬝ᵥ
      correctedMomentOp G hvw hxy (diffVec hvw ⟨y, mem_complPair_of_adj hvy hwy⟩) = 0 := by
    linarith
  have hz2 : diffVec hPQ ⟨R, mem_complPair_of_adj hPR hQR⟩ ⬝ᵥ
      correctedMomentOp H hPQ hRS (diffVec hPQ ⟨S, mem_complPair_of_adj hPS hQS⟩) = 0 := by
    linarith
  have htw_vw := isTwins_of_corrected_moment_eq_zero G hvw hxy hvx hwx hvy hwy hnxy hcn_xy hz1
  have htw_PQ := isTwins_of_corrected_moment_eq_zero H hPQ hRS hPR hQR hPS hQS hnRS hcn_RS hz2
  have htw_VW' : H.IsTwin V' W' := by
    rw [isTwin_iff_neighborSet_subset_tokenEdgeSet H hVW']
    intro T hT
    have hT' : G.twoTokenGraph.Adj (tokenPair hvw) (φ.symm T) := by
      have hadj : H.twoTokenGraph.Adj (φ (tokenPair hvw)) (φ (φ.symm T)) := by
        simpa [hφ_vw, φ.apply_symm_apply] using hT
      exact φ.map_adj_iff.mp hadj
    have hmemG : φ.symm T ∈ G.tokenEdgeSet :=
      (isTwin_iff_neighborSet_subset_tokenEdgeSet G hvw).mp htw_vw hT'
    rw [← hφ]
    exact ⟨φ.symm T, hmemG, φ.apply_symm_apply T⟩
  exact ⟨htw_vw, htw_PQ, htw_VW'⟩

end Helpers

/-! ### 2. Unlabelled Incidence and Boundary-Pair Lemma (Section 5.3) -/

section IncidenceDiamond

variable {V W : Type*}

/-- Section 5.3 incidence/diamond lemma: if an edge-preserving isomorphism `φ` between the
two-token graphs of connected finite simple graphs `G` and `H` of common order at least `5` maps
two incident edges `vx, vy` to disjoint pairs, then `x, y` have exactly two common neighbors
`{v, w}` with `v, w` twins, and on the target side `φ` matches the `{v, w}`–`{x, y}` diamond onto a
twin pair `{V', W'}` and nonadjacent pair `{X', Y'}` with `H.commonNeighbors X' Y' = {V', W'}`. -/
theorem incidence_diamond [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (_ : G.Connected) (hH : H.Connected) (hcard : Nat.card V = Nat.card W)
    (hV : 5 ≤ Nat.card V) (φ : G.twoTokenGraph ≃g H.twoTokenGraph)
    (hφ : φ '' G.tokenEdgeSet = H.tokenEdgeSet)
    {v x y : V} (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : x ≠ y)
    (hdisj : Disjoint (φ (tokenPair hvx.ne)).1 (φ (tokenPair hvy.ne)).1) :
    ∃ (w : V) (V' W' X' Y' : W),
      v ≠ w ∧ w ≠ x ∧ w ≠ y ∧
      V' ≠ W' ∧ V' ≠ X' ∧ V' ≠ Y' ∧ W' ≠ X' ∧ W' ≠ Y' ∧ X' ≠ Y' ∧
      ¬ G.Adj x y ∧ ¬ H.Adj X' Y' ∧
      G.commonNeighbors x y = {v, w} ∧
      H.commonNeighbors X' Y' = {V', W'} ∧
      G.IsTwin v w ∧ H.IsTwin V' W' ∧
      (∀ (hwx : w ≠ x) (hwy : w ≠ y) (hvw : v ≠ w)
         (hWX' : W' ≠ X') (hVX' : V' ≠ X') (hVY' : V' ≠ Y')
         (hWY' : W' ≠ Y') (hXY' : X' ≠ Y') (hVW' : V' ≠ W'),
        φ (tokenPair hvx.ne) = tokenPair hWX' ∧
        φ (tokenPair hwx) = tokenPair hVX' ∧
        φ (tokenPair hvy.ne) = tokenPair hVY' ∧
        φ (tokenPair hwy) = tokenPair hWY' ∧
        φ (tokenPair hxy) = tokenPair hXY' ∧
        φ (tokenPair hvw) = tokenPair hVW') := by
  classical
  let _ := finite_tokenPair (V := V)
  let _ := finite_tokenPair (V := W)
  have hW : 5 ≤ Nat.card W := hcard ▸ hV
  have hnxy : ¬ G.Adj x y := fun hadj ↦ not_twoTokenGraph_adj_of_disjoint H hdisj
    (φ.map_adj_iff.mpr ((tokenGraph_two_adj_tokenPair_left G hvx.ne hvy.ne).mpr hadj))
  have hxy_not_edge : tokenPair hxy ∉ G.tokenEdgeSet := by
    rwa [tokenPair_mem_tokenEdgeSet_iff]
  have hxy_cn : tokenPair hxy ∈
      G.twoTokenGraph.commonNeighbors (tokenPair hvx.ne) (tokenPair hvy.ne) := by
    refine ⟨?_, ?_⟩
    · rw [tokenPair_comm hvx.ne]
      exact (tokenGraph_two_adj_tokenPair_left G hvx.ne.symm hxy).mpr hvy
    · rw [tokenPair_comm hvy.ne, tokenPair_comm hxy]
      exact (tokenGraph_two_adj_tokenPair_left G hvy.ne.symm hxy.symm).mpr hvx
  have hcodeg_fg :
      (G.twoTokenGraph.commonNeighbors (tokenPair hvx.ne) (tokenPair hvy.ne)).ncard = 2 :=
    codeg_two_of_disjoint_images φ hφ hdisj ⟨tokenPair hxy, hxy_cn, hxy_not_edge⟩
  have hcodeg_xy : (G.commonNeighbors x y).ncard = 2 := by
    rw [← ncard_commonNeighbors_twoTokenGraph_tokenPair_shared G hxy hvx.ne.symm hvy.ne.symm,
      tokenPair_comm hvx.ne.symm, tokenPair_comm hvy.ne.symm, hcodeg_fg]
  obtain ⟨w, hwv, hwx, hwy, hcn_xy⟩ :=
    commonNeighbors_two_of_ncard_eq_two (⟨hvx.symm, hvy.symm⟩ : v ∈ G.commonNeighbors x y) hcodeg_xy
  have hvw : v ≠ w := hwv.symm
  have hwx_adj : G.Adj w x :=
    (hcn_xy ▸ Set.mem_insert_of_mem v rfl : w ∈ G.commonNeighbors x y).1.symm
  have hwy_adj : G.Adj w y :=
    (hcn_xy ▸ Set.mem_insert_of_mem v rfl : w ∈ G.commonNeighbors x y).2.symm
  have hvw_cn : tokenPair hvw ∈
      G.twoTokenGraph.commonNeighbors (tokenPair hvx.ne) (tokenPair hvy.ne) :=
    ⟨(tokenGraph_two_adj_tokenPair_left G hvx.ne hvw).mpr hwx_adj.symm,
     (tokenGraph_two_adj_tokenPair_left G hvy.ne hvw).mpr hwy_adj.symm⟩
  have hxy_ne_vw : tokenPair hxy ≠ tokenPair hvw :=
    tokenPair_ne_of_notMem hxy hvw hvx.ne.symm hwx.symm
  have hcn_fg_eq : G.twoTokenGraph.commonNeighbors (tokenPair hvx.ne) (tokenPair hvy.ne) =
      {tokenPair hxy, tokenPair hvw} :=
    (Set.eq_of_subset_of_ncard_le (fun P hP ↦ by
      rcases Set.mem_insert_iff.mp hP with rfl | hP'
      exacts [hxy_cn, (Set.mem_singleton_iff.mp hP') ▸ hvw_cn])
      (by rw [Set.ncard_pair hxy_ne_vw, hcodeg_fg]) (Set.toFinite _)).symm
  have hadj_x_xy : H.twoTokenGraph.Adj (φ (tokenPair hxy)) (φ (tokenPair hvx.ne)) :=
    φ.map_adj_iff.mpr hxy_cn.1.symm
  obtain ⟨X', Y', W', hXY', hX'W', hYW', hφ_xy, hφ_vx_tmp⟩ :=
    (twoTokenGraph_adj_iff H).mp hadj_x_xy
  have hWX' : W' ≠ X' := hX'W'.symm
  have hφ_vx : φ (tokenPair hvx.ne) = tokenPair hWX' := hφ_vx_tmp.trans (tokenPair_comm hX'W')
  have hadj_xy_y : H.twoTokenGraph.Adj (φ (tokenPair hxy)) (φ (tokenPair hvy.ne)) :=
    φ.map_adj_iff.mpr hxy_cn.2.symm
  have hdisj' : Disjoint (tokenPair hWX').1 (φ (tokenPair hvy.ne)).1 := by rwa [← hφ_vx]
  have hX'_not : X' ∉ (φ (tokenPair hvy.ne)).1 :=
    Finset.disjoint_left.mp hdisj' ((mem_tokenPair_iff hWX').mpr (.inr rfl))
  obtain ⟨s, t, V', hst, hsV', htV', hxy_st, hφ_vy_tmp⟩ :=
    (twoTokenGraph_adj_iff H).mp hadj_xy_y
  have hst_eq : s = Y' ∧ t = X' := by
    have heq : tokenPair hst = tokenPair hXY' := hxy_st.symm.trans hφ_xy
    rw [tokenPair_eq_iff] at heq
    rcases heq with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exfalso; apply hX'_not
      rw [hφ_vy_tmp, mem_tokenPair_iff, hs]; exact .inl rfl
    · exact ⟨hs, ht⟩
  obtain ⟨hs, ht⟩ := hst_eq
  subst s t
  have hVY' : V' ≠ Y' := hsV'.symm
  have hφ_vy : φ (tokenPair hvy.ne) = tokenPair hVY' := hφ_vy_tmp.trans (tokenPair_comm hsV')
  have hX'V' : H.Adj X' V' := htV'
  have hW'Y' : H.Adj W' Y' := hYW'.symm
  have hVW' : V' ≠ W' := fun h ↦ Finset.disjoint_left.mp hdisj'
    ((mem_tokenPair_iff hWX').mpr (.inl rfl))
    (by rw [hφ_vy, mem_tokenPair_iff]; exact .inl h.symm)
  have hVX' : V' ≠ X' := hX'V'.ne.symm
  have hWY' : W' ≠ Y' := hW'Y'.ne
  have hnXY' : ¬ H.Adj X' Y' := by
    rw [← tokenPair_mem_tokenEdgeSet_iff H hXY', ← hφ_xy, ← hφ, φ.injective.mem_set_image]
    exact hxy_not_edge
  have hW'X'_adj : H.Adj W' X' := by
    rw [← tokenPair_mem_tokenEdgeSet_iff H hWX', ← hφ_vx, ← hφ]
    exact ⟨tokenPair hvx.ne, (tokenPair_mem_tokenEdgeSet_iff G hvx.ne).mpr hvx, rfl⟩
  have hV'Y'_adj : H.Adj V' Y' := by
    rw [← tokenPair_mem_tokenEdgeSet_iff H hVY', ← hφ_vy, ← hφ]
    exact ⟨tokenPair hvy.ne, (tokenPair_mem_tokenEdgeSet_iff G hvy.ne).mpr hvy, rfl⟩
  have hVW'_cn : tokenPair hVW' ∈
      H.twoTokenGraph.commonNeighbors (tokenPair hWX') (tokenPair hVY') := by
    refine ⟨?_, ?_⟩
    · rw [tokenPair_comm hVW']
      exact (tokenGraph_two_adj_tokenPair_left H hWX' hVW'.symm).mpr hX'V'
    · exact (tokenGraph_two_adj_tokenPair_left H hVY' hVW').mpr hW'Y'.symm
  have hVW'_ne_XY' : tokenPair hVW' ≠ tokenPair hXY' :=
    tokenPair_ne_of_notMem hVW' hXY' hVX' hVY'
  have hφ_vw : φ (tokenPair hvw) = tokenPair hVW' := by
    have himg : tokenPair hVW' ∈
        φ '' G.twoTokenGraph.commonNeighbors (tokenPair hvx.ne) (tokenPair hvy.ne) := by
      rw [image_commonNeighbors, hφ_vx, hφ_vy]; exact hVW'_cn
    rw [hcn_fg_eq] at himg
    rcases himg with ⟨Q, hQ, hQeq⟩
    rcases Set.mem_insert_iff.mp hQ with rfl | hQ'
    · exact (hVW'_ne_XY' (hQeq.symm.trans hφ_xy)).elim
    · rw [Set.mem_singleton_iff.mp hQ'] at hQeq; exact hQeq
  let S_G : Set {s : Finset V // s.card = 2} :=
    G.twoTokenGraph.neighborSet (tokenPair hxy) ∩ G.tokenEdgeSet
  let S_H : Set {s : Finset W // s.card = 2} :=
    H.twoTokenGraph.neighborSet (tokenPair hXY') ∩ H.tokenEdgeSet
  have himg_S : φ '' S_G = S_H := by
    ext T; constructor
    · rintro ⟨P, ⟨hP1, hP2⟩, rfl⟩
      exact ⟨by simpa [← hφ_xy] using φ.map_adj_iff.mpr hP1, hφ ▸ ⟨P, hP2, rfl⟩⟩
    · rintro ⟨hT1, hT2⟩
      obtain ⟨P, hP, rfl⟩ := hφ ▸ hT2
      refine ⟨P, ⟨?_, hP⟩, rfl⟩
      rw [← hφ_xy] at hT1; exact φ.map_adj_iff.mp hT1
  have hS_G_sub : S_G ⊆ {tokenPair hvx.ne, tokenPair hvy.ne, tokenPair hwx, tokenPair hwy} := by
    intro P hP
    dsimp only [S_G] at hP
    rw [neighborSet_inter_tokenEdgeSet_tokenPair G hxy] at hP
    rcases hP with ⟨z, hz, hxz, hyz, rfl | rfl⟩
    · rw [hcn_xy] at hz; rcases Set.mem_insert_iff.mp hz with rfl | hz'
      · rw [tokenPair_comm hxz]; exact Set.mem_insert _ _
      · obtain rfl := Set.mem_singleton_iff.mp hz'
        rw [tokenPair_comm hxz]
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · rw [hcn_xy] at hz; rcases Set.mem_insert_iff.mp hz with rfl | hz'
      · rw [tokenPair_comm hyz]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · obtain rfl := Set.mem_singleton_iff.mp hz'
        rw [tokenPair_comm hyz]
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hS_H_le : S_H.ncard ≤ 4 := by
    rw [← himg_S, Set.ncard_image_of_injective _ φ.injective]
    have h1 := Set.ncard_le_ncard hS_G_sub (Set.toFinite _)
    have h2 := Set.ncard_insert_le (tokenPair hvx.ne)
      {tokenPair hvy.ne, tokenPair hwx, tokenPair hwy}
    have h3 := Set.ncard_insert_le (tokenPair hvy.ne) {tokenPair hwx, tokenPair hwy}
    have h4 := Set.ncard_insert_le (tokenPair hwx) {tokenPair hwy}
    rw [Set.ncard_singleton] at h4
    omega
  have hcn_XY' : H.commonNeighbors X' Y' = {V', W'} := by
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
    · intro Z hZ
      rcases Set.mem_insert_iff.mp hZ with rfl | hZ'
      · exact ⟨hX'V', hV'Y'_adj.symm⟩
      · obtain rfl := Set.mem_singleton_iff.mp hZ'; exact ⟨hW'X'_adj.symm, hW'Y'.symm⟩
    · rw [Set.ncard_pair hVW']
      by_contra hgt
      have hsub_VW : H.commonNeighbors X' Y' ⊆ ({V', W'} : Set W) := by
        intro Z hZ
        by_contra hnot
        have hZV' : Z ≠ V' := fun h ↦ hnot (by simp [h])
        have hZW' : Z ≠ W' := fun h ↦ hnot (by simp [h])
        have hX'Z : H.Adj X' Z := hZ.1
        have hY'Z : H.Adj Y' Z := hZ.2
        have h5 : ({tokenPair hWX', tokenPair hVY', tokenPair hVX', tokenPair hWY',
            tokenPair hX'Z.ne} : Set {s : Finset W // s.card = 2}) ⊆ S_H := by
          intro T hT; dsimp only [S_H]; rw [neighborSet_inter_tokenEdgeSet_tokenPair H hXY']
          rcases hT with rfl | rfl | rfl | rfl | hT4
          · exact ⟨W', ⟨hW'X'_adj.symm, hW'Y'.symm⟩, hWX'.symm, hWY'.symm,
              Or.inl (tokenPair_comm _)⟩
          · exact ⟨V', ⟨hX'V', hV'Y'_adj.symm⟩, hVX'.symm, hVY'.symm, Or.inr (tokenPair_comm _)⟩
          · exact ⟨V', ⟨hX'V', hV'Y'_adj.symm⟩, hVX'.symm, hVY'.symm, Or.inl (tokenPair_comm _)⟩
          · exact ⟨W', ⟨hW'X'_adj.symm, hW'Y'.symm⟩, hWX'.symm, hWY'.symm,
              Or.inr (tokenPair_comm _)⟩
          · obtain rfl := Set.mem_singleton_iff.mp hT4
            exact ⟨Z, ⟨hX'Z, hY'Z⟩, hX'Z.ne, hY'Z.ne, Or.inl rfl⟩
        have hm1 : tokenPair hWX' ∉ ({tokenPair hVY', tokenPair hVX', tokenPair hWY',
            tokenPair hX'Z.ne} : Set {s : Finset W // s.card = 2}) := by
          rintro (h | h | h | h)
          · exact tokenPair_ne_of_notMem hWX' hVY' hVW'.symm hWY' h
          · exact tokenPair_ne_of_notMem hWX' hVX' hVW'.symm hWX' h
          · rw [tokenPair_comm hWX', tokenPair_comm hWY'] at h
            exact tokenPair_ne_of_notMem hWX'.symm hWY'.symm hXY' hWX'.symm h
          · exact tokenPair_ne_of_notMem hWX' hX'Z.ne hWX' hZW'.symm h
        have hm2 : tokenPair hVY' ∉ ({tokenPair hVX', tokenPair hWY',
            tokenPair hX'Z.ne} : Set {s : Finset W // s.card = 2}) := by
          rintro (h | h | h)
          · rw [tokenPair_comm hVY', tokenPair_comm hVX'] at h
            exact tokenPair_ne_of_notMem hVY'.symm hVX'.symm hXY'.symm hVY'.symm h
          · exact tokenPair_ne_of_notMem hVY' hWY' hVW' hVY' h
          · exact tokenPair_ne_of_notMem hVY' hX'Z.ne hVX' hZV'.symm h
        have hm3 : tokenPair hVX' ∉
            ({tokenPair hWY', tokenPair hX'Z.ne} : Set {s : Finset W // s.card = 2}) := by
          rintro (h | h)
          · exact tokenPair_ne_of_notMem hVX' hWY' hVW' hVY' h
          · exact tokenPair_ne_of_notMem hVX' hX'Z.ne hVX' hZV'.symm h
        have hm4 : tokenPair hWY' ≠ tokenPair hX'Z.ne :=
          tokenPair_ne_of_notMem hWY' hX'Z.ne hWX' hZW'.symm
        have hnc5 : ({tokenPair hWX', tokenPair hVY', tokenPair hVX', tokenPair hWY',
            tokenPair hX'Z.ne} : Set {s : Finset W // s.card = 2}).ncard = 5 := by
          rw [Set.ncard_insert_of_notMem hm1 (Set.toFinite _),
            Set.ncard_insert_of_notMem hm2 (Set.toFinite _),
            Set.ncard_insert_of_notMem hm3 (Set.toFinite _), Set.ncard_pair hm4]
        have hle5 := Set.ncard_le_ncard h5 (Set.toFinite S_H); omega
      have hle2 := Set.ncard_le_ncard hsub_VW (Set.toFinite _)
      rw [Set.ncard_pair hVW'] at hle2; omega
  have hwx_mem_SH : φ (tokenPair hwx) ∈ S_H := by
    rw [← himg_S]
    refine ⟨tokenPair hwx, ⟨?_, (tokenPair_mem_tokenEdgeSet_iff G hwx).mpr hwx_adj⟩, rfl⟩
    rw [tokenPair_comm hwx]
    exact (tokenGraph_two_adj_tokenPair_left G hxy hwx.symm).mpr hwy_adj.symm
  have hwy_mem_SH : φ (tokenPair hwy) ∈ S_H := by
    rw [← himg_S]
    refine ⟨tokenPair hwy, ⟨?_, (tokenPair_mem_tokenEdgeSet_iff G hwy).mpr hwy_adj⟩, rfl⟩
    rw [tokenPair_comm hxy, tokenPair_comm hwy]
    exact (tokenGraph_two_adj_tokenPair_left G hxy.symm hwy.symm).mpr hwx_adj.symm
  have mem_SH_cases : ∀ {T : {s : Finset W // s.card = 2}}, T ∈ S_H →
      T = tokenPair hWX' ∨ T = tokenPair hVY' ∨ T = tokenPair hVX' ∨ T = tokenPair hWY' := by
    intro T hT; dsimp only [S_H] at hT
    rw [neighborSet_inter_tokenEdgeSet_tokenPair H hXY', hcn_XY'] at hT
    rcases hT with ⟨z, hz, hxz, hyz, rfl | rfl⟩
    · rcases Set.mem_insert_iff.mp hz with rfl | hz'
      · exact .inr (.inr (.inl (tokenPair_comm hxz)))
      · obtain rfl := Set.mem_singleton_iff.mp hz'; exact .inl (tokenPair_comm hxz)
    · rcases Set.mem_insert_iff.mp hz with rfl | hz'
      · exact .inr (.inl (tokenPair_comm hyz))
      · obtain rfl := Set.mem_singleton_iff.mp hz'; exact .inr (.inr (.inr (tokenPair_comm hyz)))
  have hwx_ne_vx : tokenPair hwx ≠ tokenPair hvx.ne :=
    tokenPair_ne_of_notMem hwx hvx.ne hvw.symm hwx
  have hwx_ne_vy : tokenPair hwx ≠ tokenPair hvy.ne :=
    tokenPair_ne_of_notMem hwx hvy.ne hvw.symm hwy
  have hwy_ne_vx : tokenPair hwy ≠ tokenPair hvx.ne :=
    tokenPair_ne_of_notMem hwy hvx.ne hvw.symm hwx
  have hwy_ne_vy : tokenPair hwy ≠ tokenPair hvy.ne :=
    tokenPair_ne_of_notMem hwy hvy.ne hvw.symm hwy
  have hwx_ne_wy : tokenPair hwx ≠ tokenPair hwy := by
    rw [tokenPair_comm hwx, tokenPair_comm hwy]
    exact tokenPair_ne_of_notMem hwx.symm hwy.symm hxy hwx.symm
  have hwx_or : (φ (tokenPair hwx) = tokenPair hVX' ∧ φ (tokenPair hwy) = tokenPair hWY') ∨
      (φ (tokenPair hwx) = tokenPair hWY' ∧ φ (tokenPair hwy) = tokenPair hVX') := by
    have hnx1 : φ (tokenPair hwx) ≠ tokenPair hWX' :=
      fun h ↦ hwx_ne_vx (φ.injective (h.trans hφ_vx.symm))
    have hnx2 : φ (tokenPair hwx) ≠ tokenPair hVY' :=
      fun h ↦ hwx_ne_vy (φ.injective (h.trans hφ_vy.symm))
    have hny1 : φ (tokenPair hwy) ≠ tokenPair hWX' :=
      fun h ↦ hwy_ne_vx (φ.injective (h.trans hφ_vx.symm))
    have hny2 : φ (tokenPair hwy) ≠ tokenPair hVY' :=
      fun h ↦ hwy_ne_vy (φ.injective (h.trans hφ_vy.symm))
    rcases mem_SH_cases hwx_mem_SH with h | h | h | h <;>
      rcases mem_SH_cases hwy_mem_SH with h' | h' | h' | h'
    all_goals first
      | exact (hnx1 h).elim | exact (hnx2 h).elim
      | exact (hny1 h').elim | exact (hny2 h').elim
      | exact (hwx_ne_wy (φ.injective (h.trans h'.symm))).elim
      | exact .inl ⟨h, h'⟩ | exact .inr ⟨h, h'⟩
  have hcodeg_vx_wy :
      (G.twoTokenGraph.commonNeighbors (tokenPair hvx.ne) (tokenPair hwy)).ncard = 2 := by
    rw [ncard_commonNeighbors_twoTokenGraph_tokenPair_disjoint G hvx.ne hwy hvw hvy.ne hwx.symm hxy]
    simp [hnxy, hvy, hwx_adj.symm]
  rcases hwx_or with ⟨hφ_wx, hφ_wy⟩ | ⟨hφ_wx, hφ_wy⟩
  · have hset1 : ({φ (tokenPair hvw), φ (tokenPair hxy)} :
        Set {s : Finset W // s.card = 2}) = {tokenPair hVW'.symm, tokenPair hXY'} := by
      rw [hφ_vw, hφ_xy, tokenPair_comm hVW']
    have hcn_XY'_swap : H.commonNeighbors X' Y' = {W', V'} := by rw [hcn_XY', Set.pair_comm]
    have hneq_d1 : tokenPair hVW'.symm ≠ tokenPair hXY' :=
      fun h ↦ hVW'_ne_XY' ((tokenPair_comm hVW').trans h)
    obtain ⟨htw_vw, _, htw_VW'⟩ := moment_cross_step φ hφ hvw hxy hvx hwx_adj hvy hwy_adj hnxy
      hcn_xy hVW' hVW'.symm hXY' hW'X'_adj hX'V'.symm hW'Y' hV'Y'_adj hnXY' hcn_XY'_swap
      hneq_d1 hset1 hφ_vw hφ_vx hφ_wx hφ_vy hφ_wy
    refine ⟨w, V', W', X', Y', hvw, hwx, hwy, hVW', hVX', hVY', hWX', hWY', hXY',
      hnxy, hnXY', hcn_xy, hcn_XY', htw_vw, htw_VW', ?_⟩
    intro _ _ _ _ _ _ _ _ _
    exact ⟨hφ_vx, hφ_wx, hφ_vy, hφ_wy, hφ_xy, hφ_vw⟩
  · have hcn_WV : H.commonNeighbors W' V' = {X', Y'} := by
      have hcodeg_H :
          (H.twoTokenGraph.commonNeighbors (tokenPair hWX') (tokenPair hVX')).ncard = 2 := by
        rw [← hφ_vx, ← hφ_wy, ncard_commonNeighbors_iso φ, hcodeg_vx_wy]
      have hcodeg_WV' : (H.commonNeighbors W' V').ncard = 2 := by
        rw [← ncard_commonNeighbors_twoTokenGraph_tokenPair_shared H hVW'.symm hWX' hVX']
        exact hcodeg_H
      refine (Set.eq_of_subset_of_ncard_le ?_ (by rw [hcodeg_WV', Set.ncard_pair hXY'])
        (Set.toFinite _)).symm
      intro Z hZ
      rcases Set.mem_insert_iff.mp hZ with rfl | hZ'
      · exact ⟨hW'X'_adj, hX'V'.symm⟩
      · obtain rfl := Set.mem_singleton_iff.mp hZ'; exact ⟨hW'Y', hV'Y'_adj⟩
    have hVW'_adj_iff : H.Adj V' W' ↔ H.Adj X' Y' := by
      have h1 : H.Adj V' W' ↔ G.Adj v w := by
        rw [← tokenPair_mem_tokenEdgeSet_iff H hVW', ← hφ_vw, ← hφ, φ.injective.mem_set_image,
          tokenPair_mem_tokenEdgeSet_iff]
      have h2 : G.Adj v w ↔ G.twoTokenGraph.Adj (tokenPair hvx.ne) (tokenPair hwx) :=
        (tokenGraph_two_adj_tokenPair_right G hvx.ne hwx).symm
      have h3 : G.twoTokenGraph.Adj (tokenPair hvx.ne) (tokenPair hwx) ↔
          H.twoTokenGraph.Adj (tokenPair hWX') (tokenPair hWY') := by
        rw [← hφ_vx, ← hφ_wx, φ.map_adj_iff]
      have h4 : H.twoTokenGraph.Adj (tokenPair hWX') (tokenPair hWY') ↔ H.Adj X' Y' :=
        tokenGraph_two_adj_tokenPair_left H hWX' hWY'
      exact h1.trans (h2.trans (h3.trans h4))
    have hnVW' : ¬ H.Adj V' W' := fun h ↦ hnXY' (hVW'_adj_iff.mp h)
    have hset2 : ({φ (tokenPair hvw), φ (tokenPair hxy)} :
        Set {s : Finset W // s.card = 2}) = {tokenPair hXY', tokenPair hVW'.symm} := by
      rw [hφ_vw, hφ_xy, tokenPair_comm hVW', Set.pair_comm]
    have hneq_d2 : tokenPair hXY' ≠ tokenPair hVW'.symm :=
      fun h ↦ hVW'_ne_XY' (h.trans (tokenPair_comm hVW'.symm)).symm
    obtain ⟨_, htw_XY', htw_VW'⟩ := moment_cross_step φ hφ hvw hxy hvx hwx_adj hvy hwy_adj hnxy
      hcn_xy hVW' hXY' hVW'.symm hW'X'_adj.symm hW'Y'.symm hX'V' hV'Y'_adj.symm
      (fun h ↦ hnVW' h.symm) hcn_WV hneq_d2 hset2 hφ_vw (hφ_vx.trans (tokenPair_comm hWX'))
      (hφ_wx.trans (tokenPair_comm hWY')) (hφ_vy.trans (tokenPair_comm hVY'))
      (hφ_wy.trans (tokenPair_comm hVX'))
    exact (not_closed_four_subset hH hW htw_VW' htw_XY' hnVW' hnXY' hcn_XY' hcn_WV).elim

end IncidenceDiamond

end Papers.arxiv_2610_14135
