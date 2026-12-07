module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25391.BufferedMarginals
public import Papers.arxiv_2610_25391.EntropicContraction
public import Papers.arxiv_2610_25391.MarkovComparison

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Single-Block Connectivity and Poincaré Inequality (`prop:single-block-relaxation-time`)

Proves the component-size bound `1 + D * K₁` times `log n` (`single_block_component_card_le`),
`3`-degeneracy of `G[insert u (bufS G D)]`, single-site recoloring connectivity on each block and
its components (`single_block_hasSingleSiteConnectedSupport`), canonical-path Poincaré inequality
for recoloring-connected uniform list-colorings (`uniformListColoringDist_poincare`), and the
within-block relaxation-time bound `single_block_relaxation_time`
(`prop:single-block-relaxation-time`, `arXiv:2610.25391v2`, `section/rapid-mixing.tex`,
lines 687--813).

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

- `Papers.arxiv_2610_25391.single_block_component_card_le`
- `Papers.arxiv_2610_25391.uniformListColoringDist_poincare`
- `Papers.arxiv_2610_25391.single_block_hasSingleSiteConnectedSupport`
- `Papers.arxiv_2610_25391.single_block_relaxation_time`

## Source correspondence

`section/rapid-mixing.tex`, lines 687--813 (`arXiv:2610.25391v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open SimpleGraph ProbabilityTheory
open scoped BigOperators Finset

/-! ### 1. Component Size Bound and 3-Degeneracy of `G[B_u]` -/

section StructureAndDegeneracy

private lemma real_one_le_log_of_three_le {n : ℕ} (hn3 : 3 ≤ n) : 1 ≤ Real.log n := by
  have hexp : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (hexp.trans h3)

private lemma isInducedComponent_pairwise_disjoint' {V : Type*} (G : SimpleGraph V) (W : Finset V)
    {R₁ R₂ : Finset V} (h1 : IsInducedComponent G W R₁) (h2 : IsInducedComponent G W R₂)
    (hne : R₁ ≠ R₂) : Disjoint R₁ R₂ := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  exact hne (Finset.Subset.antisymm
    (h2.subset_of_connected h1.1 h1.2.2.1 ⟨x, hx1, hx2⟩)
    (h1.subset_of_connected h2.1 h2.2.2.1 ⟨x, hx2, hx1⟩))

private lemma walk_mem_component_of_ne {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {W R C : Finset V} {u : V} (hRB : R ⊆ insert u W) (hC : IsInducedComponent G W C)
    {a b : ↥R} (p : (G.induce (R : Set V)).Walk a b)
    (hno_u : ∀ z ∈ p.support, z.1 ≠ u) (ha : a.1 ∈ C) : b.1 ∈ C := by
  induction p with
  | nil => exact ha
  | @cons a c b hac p' ih =>
    have hc_ne : c.1 ≠ u := hno_u c (SimpleGraph.Walk.support_cons hac p' ▸
      List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p'))
    have hcW : c.1 ∈ W := (Finset.mem_insert.mp (hRB c.2)).resolve_left hc_ne
    exact ih (fun z hz ↦ hno_u z (SimpleGraph.Walk.support_cons hac p' ▸
      List.mem_cons_of_mem _ hz)) (hC.2.2.2 a.1 ha c.1 hcW hac)

/-- Every connected component `R` of `G[insert u (bufS G D)]` (for `u ∈ bufU G D`, `3 ≤ n`,
`1 ≤ D`, and component bound `K₁ * log n` on `G[bufS G D]`) has cardinality at most
`(1 + D * K₁) * log n`. -/
theorem single_block_component_card_le {n D : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn3 : 3 ≤ n) (hD : 1 ≤ D) {K₁ : ℝ} (hK₁ : 0 ≤ K₁)
    (hcomp_size : ∀ C : Finset (Fin n), IsInducedComponent G (bufS G D) C →
      (C.card : ℝ) ≤ K₁ * Real.log n)
    {u : Fin n} (hu : u ∈ bufU G D) {R : Finset (Fin n)}
    (hR : IsInducedComponent G (insert u (bufS G D)) R) :
    (R.card : ℝ) ≤ (1 + (D : ℝ) * K₁) * Real.log n := by
  have hlog1 : 1 ≤ Real.log n := real_one_le_log_of_three_le hn3
  have hlog0 : 0 ≤ Real.log n := zero_le_one.trans hlog1
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  by_cases huR : u ∈ R
  · let R' := R.erase u
    have hlast : ∀ {a b : ↥R} (p : (G.induce (R : Set (Fin n))).Walk a b),
        b.1 ≠ u → (∃ z ∈ p.support, z.1 = u) →
          ∃ (w : ↥R) (q : (G.induce (R : Set (Fin n))).Walk w b),
            G.Adj u w.1 ∧ ∀ z ∈ q.support, z.1 ≠ u := by
      intro a b p hb hhit
      induction p with
      | nil =>
        obtain ⟨z, hz, hzu⟩ := hhit
        rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        exact absurd (hz ▸ hzu) hb
      | @cons a c b hac p' ih =>
        by_cases hhit' : ∃ z ∈ p'.support, z.1 = u
        · exact ih hb hhit'
        · have hau : a.1 = u := by
            obtain ⟨z, hz, hzu⟩ := hhit
            rw [SimpleGraph.Walk.support_cons] at hz
            rcases List.mem_cons.mp hz with hza | hz'
            · exact hza ▸ hzu
            · exact absurd ⟨z, hz', hzu⟩ hhit'
          exact ⟨c, p', hau ▸ hac, fun z hz hzu ↦ hhit' ⟨z, hz, hzu⟩⟩
    classical
    let C_of (w : Fin n) : Finset (Fin n) :=
      if hw : w ∈ bufS G D then (exists_isInducedComponent_mem G (bufS G D) hw).choose else ∅
    have hR'_sub : R' ⊆ (G.neighborFinset u ∩ bufS G D).biUnion C_of := by
      intro x hxR'
      have hx_ne : x ≠ u := (Finset.mem_erase.mp hxR').1
      have hxR : x ∈ R := (Finset.mem_erase.mp hxR').2
      obtain ⟨p⟩ := hR.2.2.1 ⟨u, huR⟩ ⟨x, hxR⟩
      obtain ⟨w, q, hadj, hno_u⟩ :=
        hlast p hx_ne ⟨⟨u, huR⟩, SimpleGraph.Walk.start_mem_support p, rfl⟩
      have hw_ne : w.1 ≠ u := hno_u w (SimpleGraph.Walk.start_mem_support q)
      have hwS : w.1 ∈ bufS G D := (Finset.mem_insert.mp (hR.1 w.2)).resolve_left hw_ne
      have hCw : IsInducedComponent G (bufS G D) (C_of w.1) ∧ w.1 ∈ C_of w.1 := by
        have hspec := (exists_isInducedComponent_mem G (bufS G D) hwS).choose_spec
        dsimp only [C_of]; simp only [hwS, ↓reduceDIte]; exact hspec
      refine Finset.mem_biUnion.mpr ⟨w.1, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset u w.1).mpr hadj, hwS⟩, ?_⟩
      exact walk_mem_component_of_ne hR.1 hCw.1 q hno_u hCw.2
    have hR'_card : (R'.card : ℝ) ≤ (D : ℝ) * K₁ * Real.log n := by
      have hcard_le : R'.card ≤ ∑ w ∈ G.neighborFinset u ∩ bufS G D, (C_of w).card :=
        (Finset.card_le_card hR'_sub).trans Finset.card_biUnion_le
      have hsum_le : (∑ w ∈ G.neighborFinset u ∩ bufS G D, ((C_of w).card : ℝ)) ≤
          ∑ _w ∈ G.neighborFinset u ∩ bufS G D, K₁ * Real.log n := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        have hwS : w ∈ bufS G D := (Finset.mem_inter.mp hw).2
        have hCw : IsInducedComponent G (bufS G D) (C_of w) := by
          have hspec := (exists_isInducedComponent_mem G (bufS G D) hwS).choose_spec
          dsimp only [C_of]; simp only [hwS, ↓reduceDIte]; exact hspec.1
        exact hcomp_size (C_of w) hCw
      have hdeg_le : (G.neighborFinset u ∩ bufS G D).card ≤ D :=
        (Finset.card_le_card Finset.inter_subset_left).trans
          (by rw [G.card_neighborFinset_eq_degree]; exact degree_le_of_mem_bufU hu)
      calc (R'.card : ℝ)
          ≤ ∑ w ∈ G.neighborFinset u ∩ bufS G D, ((C_of w).card : ℝ) := by exact_mod_cast hcard_le
        _ ≤ ((G.neighborFinset u ∩ bufS G D).card : ℝ) * (K₁ * Real.log n) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using hsum_le
        _ ≤ (D : ℝ) * (K₁ * Real.log n) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg_le) (mul_nonneg hK₁ hlog0)
        _ = (D : ℝ) * K₁ * Real.log n := by ring
    have hR_eq : R.card = R'.card + 1 := (Finset.card_erase_add_one huR).symm
    have hR_real : (R.card : ℝ) = (R'.card : ℝ) + 1 := by exact_mod_cast hR_eq
    nlinarith
  · have hRS : R ⊆ bufS G D := fun x hx ↦
      (Finset.mem_insert.mp (hR.1 hx)).resolve_left (fun h ↦ huR (h ▸ hx))
    have hRCS : IsInducedComponent G (bufS G D) R :=
      ⟨hRS, hR.2.1, hR.2.2.1, fun a ha b hb hadj ↦
        hR.2.2.2 a ha b (Finset.mem_insert_of_mem hb) hadj⟩
    have hle := hcomp_size R hRCS
    have hKD : K₁ ≤ (1 + (D : ℝ) * K₁) := by nlinarith
    exact hle.trans (mul_le_mul_of_nonneg_right hKD hlog0)

private lemma induce_bufS_isTreeOrUnicyclic {n D : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (hcomp : ∀ R : Finset (Fin n), IsInducedComponent G (bufS G D) R →
      ∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
        IsTreeOrUnicyclic (G.induce (R : Set (Fin n))))
    {C : Finset ↥(bufS G D)}
    (hCconn : ((G.induce (bufS G D : Set (Fin n))).induce (C : Set ↥(bufS G D))).Connected) :
    ∀ [DecidableRel
        ((G.induce (bufS G D : Set (Fin n))).induce (C : Set ↥(bufS G D))).Adj],
      IsTreeOrUnicyclic
        ((G.induce (bufS G D : Set (Fin n))).induce (C : Set ↥(bufS G D))) := by
  classical
  let CW : Finset (Fin n) := C.map ⟨Subtype.val, Subtype.val_injective⟩
  have hCWW : CW ⊆ bufS G D := fun _ hx ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact y.2
  let gIso : (G.induce (bufS G D : Set (Fin n))).induce (C : Set ↥(bufS G D)) ≃g
      G.induce (CW : Set (Fin n)) :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, hCWW y.2⟩, by
        obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp y.2
        exact (Subtype.ext hzy : z = ⟨y.1, hCWW y.2⟩) ▸ hz⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  have hCWconn : (G.induce (CW : Set (Fin n))).Connected := gIso.connected_iff.mp hCconn
  obtain ⟨x⟩ := hCconn.nonempty
  obtain ⟨R, hR, hCWR⟩ := exists_isInducedComponent_superset_of_connected G (bufS G D) CW hCWW
    ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩ hCWconn
  let CR : Finset ↥R := Finset.univ.filter fun z : ↥R ↦ z.1 ∈ CW
  let gIsoR : G.induce (CW : Set (Fin n)) ≃g (G.induce (R : Set (Fin n))).induce (CR : Set ↥R) :=
    { toFun := fun z ↦ ⟨⟨z.1, hCWR z.2⟩, by simp [CR]⟩
      invFun := fun y ↦ ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := Iff.rfl }
  have hCR_tu := (hcomp R hR).induce_of_connected (gIsoR.connected_iff.mp hCWconn)
  let phi : (G.induce (bufS G D : Set (Fin n))).induce (C : Set ↥(bufS G D)) ≃g
      (G.induce (R : Set (Fin n))).induce (CR : Set ↥R) :=
    { toEquiv := gIso.toEquiv.trans gIsoR.toEquiv, map_rel_iff' := Iff.rfl }
  intro inst
  rw [isTreeOrUnicyclic_iff] at hCR_tu ⊢
  exact ⟨hCconn, by rw [phi.card_edgeFinset_eq, Fintype.card_congr phi.toEquiv]; exact hCR_tu.2⟩

private lemma forall_exists_degree_le_three_of_subset {n D : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (hcomp : ∀ R : Finset (Fin n), IsInducedComponent G (bufS G D) R →
      ∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
        IsTreeOrUnicyclic (G.induce (R : Set (Fin n))))
    (u : Fin n) {W : Finset (Fin n)} (hWB : W ⊆ insert u (bufS G D))
    (A : Finset ↥W) (hA : A.Nonempty) :
    ∃ (v : ↥W) (hv : v ∈ A),
      ((G.induce (W : Set (Fin n))).induce (A : Set ↥W)).degree ⟨v, hv⟩ ≤ 3 := by
  classical
  let A_S : Finset ↥(bufS G D) := Finset.univ.filter fun w : ↥(bufS G D) ↦
    ∃ hw : w.1 ∈ W, ⟨w.1, hw⟩ ∈ A
  by_cases hAS : A_S.Nonempty
  · let GS := G.induce (bufS G D : Set (Fin n))
    obtain ⟨v, hvS, hvdeg⟩ := exists_vertex_degree_le_two_of_forall_connected_induce (G := GS)
      (fun C hC ↦ induce_bufS_isTreeOrUnicyclic G hcomp hC) hAS
    obtain ⟨hvW, hvA⟩ := (Finset.mem_filter.mp hvS).2
    refine ⟨⟨v.1, hvW⟩, hvA, ?_⟩
    let HA := (G.induce (W : Set (Fin n))).induce (A : Set ↥W)
    let Nv := HA.neighborFinset ⟨⟨v.1, hvW⟩, hvA⟩
    have hsplit : Nv.card ≤ (Nv.filter (fun w ↦ w.1.1 ≠ u)).card + 1 := by
      have hunion : Nv ⊆ Nv.filter (fun w ↦ w.1.1 ≠ u) ∪ Nv.filter (fun w ↦ w.1.1 = u) := by
        intro w hw; by_cases h : w.1.1 = u
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h⟩)
      have hcard1 : (Nv.filter (fun w ↦ w.1.1 = u)).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb ↦
          Subtype.ext (Subtype.ext ((Finset.mem_filter.mp ha).2.trans
            (Finset.mem_filter.mp hb).2.symm))
      exact (Finset.card_le_card hunion).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hcard1 _))
    let f : ↥A → ↥A_S := fun w ↦
      if hw : w.1.1 ∈ bufS G D then
        ⟨⟨w.1.1, hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.1.2, w.2⟩⟩
      else ⟨v, hvS⟩
    have hmap_le : (Nv.filter (fun w ↦ w.1.1 ≠ u)).card ≤
        (GS.induce (A_S : Set ↥(bufS G D))).degree ⟨v, hvS⟩ := by
      rw [degree]
      refine Finset.card_le_card_of_injOn f (fun w hw ↦ ?_) (fun a ha b hb heq ↦ ?_)
      · have hw' := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
        have hwS : w.1.1 ∈ bufS G D := (Finset.mem_insert.mp (hWB w.1.2)).resolve_left hw'.2
        have hadj : G.Adj v.1 w.1.1 := (HA.mem_neighborFinset ⟨⟨v.1, hvW⟩, hvA⟩ w).mp hw'.1
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
        change GS.Adj v (f w).1
        dsimp only [f]; simp only [hwS, ↓reduceDIte]; exact hadj
      · have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
        have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
        have haS : a.1.1 ∈ bufS G D := (Finset.mem_insert.mp (hWB a.1.2)).resolve_left ha'.2
        have hbS : b.1.1 ∈ bufS G D := (Finset.mem_insert.mp (hWB b.1.2)).resolve_left hb'.2
        simp only [f, haS, hbS, ↓reduceDIte] at heq
        exact Subtype.ext (Subtype.ext (congrArg (fun z : ↥A_S ↦ z.1.1) heq))
    rw [← HA.card_neighborFinset_eq_degree]
    exact hsplit.trans (Nat.add_le_add_right (hmap_le.trans hvdeg) 1)
  · obtain ⟨x₀, hx₀⟩ := hA
    refine ⟨x₀, hx₀, ?_⟩
    have hsub_u : ∀ w ∈ A, w.1 = u := fun w hw ↦ by
      by_contra hne
      have hwS : w.1 ∈ bufS G D := (Finset.mem_insert.mp (hWB w.2)).resolve_left hne
      exact hAS ⟨⟨w.1, hwS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hw⟩⟩
    have hempty : ((G.induce (W : Set (Fin n))).induce (A : Set ↥W)).neighborFinset
        ⟨x₀, hx₀⟩ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have hadj := ((G.induce (W : Set (Fin n))).induce (A : Set ↥W)).mem_neighborFinset
        ⟨x₀, hx₀⟩ w |>.mp hw
      exact hadj.ne (Subtype.ext (Subtype.ext ((hsub_u x₀ hx₀).trans (hsub_u w.1 w.2).symm)))
    rw [degree, hempty, Finset.card_empty]
    exact Nat.zero_le 3

end StructureAndDegeneracy

/-! ### 2. Recoloring Connectivity on Blocks and Their Components -/

section BlockConnectivity

private lemma single_block_recoloringConnected_of_subset {n D q : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hq5 : 5 ≤ q) (hqD : D + 2 ≤ q)
    (hcompTU : ∀ R : Finset (Fin n), IsInducedComponent G (bufS G D) R →
      ∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
        IsTreeOrUnicyclic (G.induce (R : Set (Fin n))))
    (u : Fin n) {W : Finset (Fin n)} (hWB : W ⊆ insert u (bufS G D))
    (τ : (((insert u (bufS G D))ᶜ : Finset (Fin n)) : Finset (Fin n)) → Fin q) :
    let B_u := insert u (bufS G D)
    let H_W := G.induce (W : Set (Fin n))
    let L_W : ↥W → Finset (Fin q) := fun w ↦
      effectiveList G (fun _ ↦ Finset.univ) B_uᶜ τ w.1
    (properListColorings H_W L_W).Nonempty ∧ IsRecoloringConnected H_W L_W := by
  classical
  intro B_u H_W L_W
  obtain ⟨e, he⟩ := exists_degeneracy_ordering_of_forall_exists_degree_le H_W 3
    (forall_exists_degree_le_three_of_subset G hcompTU u hWB)
  refine exists_and_isRecoloringConnected_of_degeneracy H_W L_W e fun i ↦ ?_
  have hback_le_3 :
      (H_W.neighborFinset (e i) ∩
        (Finset.univ.filter (fun j ↦ i ≤ j)).image e).card ≤ 3 := he i
  have hback_le_deg :
      (H_W.neighborFinset (e i) ∩
        (Finset.univ.filter (fun j ↦ i ≤ j)).image e).card ≤ H_W.degree (e i) :=
    Finset.card_le_card Finset.inter_subset_left
  have heff := effectiveList_card_add_ge (G := G)
    (L := fun _ ↦ (Finset.univ : Finset (Fin q))) B_uᶜ τ (e i).1
  rw [Finset.card_univ, Fintype.card_fin] at heff
  by_cases hxHD : (e i).1 ∈ highDegVerts G D
  · have hinter_empty : G.neighborFinset (e i).1 ∩ B_uᶜ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      rw [Finset.mem_inter, mem_neighborFinset, Finset.mem_compl] at hz
      exact hz.2 (Finset.mem_insert_of_mem (mem_bufS.mpr (Or.inr ⟨(e i).1, hxHD, hz.1⟩)))
    rw [hinter_empty, Finset.card_empty, add_zero] at heff
    change q ≤ (L_W (e i)).card at heff
    omega
  · have hxdeg : G.degree (e i).1 ≤ D := by
      by_contra hlt
      exact hxHD (mem_highDegVerts_degree.mpr (by omega))
    have hdeg_sum : H_W.degree (e i) + (G.neighborFinset (e i).1 ∩ B_uᶜ).card ≤
        G.degree (e i).1 := by
      rw [degree_induce_eq_card_neighborFinset_inter G W (e i),
        ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 ↦
          (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2)
            (hWB (Finset.mem_inter.mp h1).2)),
        ← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
        Finset.inter_subset_left)
    change q ≤ (L_W (e i)).card + (G.neighborFinset (e i).1 ∩ B_uᶜ).card at heff
    omega

private lemma extendPin_mem' {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (U : Finset V)
    (τ : (Uᶜ : Finset V) → Fin q) (σ : ↥U → Fin q) {v : V} (hv : v ∈ U) :
    extendPin U τ σ v = σ ⟨v, hv⟩ := by
  change (if h : v ∈ U then σ ⟨v, h⟩ else τ ⟨v, Finset.mem_compl.mpr h⟩) = σ ⟨v, hv⟩
  split_ifs; rfl

private lemma extendPin_notMem' {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (U : Finset V)
    (τ : (Uᶜ : Finset V) → Fin q) (σ : ↥U → Fin q) {v : V} (hv : v ∉ U) :
    extendPin U τ σ v = τ ⟨v, Finset.mem_compl.mpr hv⟩ := by
  change (if h : v ∈ U then σ ⟨v, h⟩ else τ ⟨v, Finset.mem_compl.mpr h⟩) =
    τ ⟨v, Finset.mem_compl.mpr hv⟩
  split_ifs; rfl

private lemma condSpinDist_apply_of' {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (Λ : Finset V) (τ : Λ → Fin q)
    {x : V → Fin q} (hx : ∀ v : Λ, x v.1 = τ v) :
    condSpinDist μ Λ τ x = μ x / pinMass μ Λ τ := by
  rw [condSpinDist_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

private lemma condSpinDist_apply_of_not' {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (Λ : Finset V) (τ : Λ → Fin q)
    {x : V → Fin q} (hx : ¬ ∀ v : Λ, x v.1 = τ v) :
    condSpinDist μ Λ τ x = 0 := by
  rw [condSpinDist_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

private lemma agree_of_condSpinDist_pos' {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {μ : (V → Fin q) → ℝ} {Λ : Finset V} {τ : Λ → Fin q} {x : V → Fin q}
    (hx : 0 < condSpinDist μ Λ τ x) : ∀ v : Λ, x v.1 = τ v := by
  by_contra hnot
  rw [condSpinDist_apply_of_not' μ Λ τ hnot] at hx
  exact lt_irrefl 0 hx

private lemma pos_of_condSpinDist_pos' {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x) {Λ : Finset V} {τ : Λ → Fin q}
    {x : V → Fin q} (hx : 0 < condSpinDist μ Λ τ x) : 0 < μ x := by
  by_contra hle
  have hx0 : μ x = 0 := le_antisymm (not_lt.mp hle) (hμ x)
  rw [condSpinDist_def] at hx; dsimp only at hx; rw [hx0, zero_div] at hx
  simp at hx

/-- Under `5 ≤ q`, `D + 2 ≤ q`, and tree-or-unicyclic components on `G[bufS G D]`, for every
`u : Fin n` and feasible outside pinning `τ` on `(insert u (bufS G D))ᶜ`, the conditional
distribution `condSpinDist μ (insert u (bufS G D))ᶜ τ` has single-site connected support
(`prop:single-block-relaxation-time`). -/
theorem single_block_hasSingleSiteConnectedSupport {n D q : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hq5 : 5 ≤ q) (hqD : D + 2 ≤ q)
    (hcompTU : ∀ R : Finset (Fin n), IsInducedComponent G (bufS G D) R →
      ∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
        IsTreeOrUnicyclic (G.induce (R : Set (Fin n))))
    (u : Fin n) {τ : (((insert u (bufS G D))ᶜ : Finset (Fin n)) : Finset (Fin n)) → Fin q}
    (hτ : 0 < pinMass
      (uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q))))
      (insert u (bufS G D))ᶜ τ) :
    HasSingleSiteConnectedSupport
      (condSpinDist (uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q))))
        (insert u (bufS G D))ᶜ τ) := by
  classical
  let μ := uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))
  let B_u := insert u (bufS G D)
  let π := condSpinDist μ B_uᶜ τ
  let H_B := G.induce (B_u : Set (Fin n))
  let L_B : ↥B_u → Finset (Fin q) := fun w ↦
    effectiveList G (fun _ ↦ Finset.univ) B_uᶜ τ w.1
  have hconn_B : IsRecoloringConnected H_B L_B :=
    (single_block_recoloringConnected_of_subset G hq5 hqD hcompTU u Finset.Subset.rfl τ).2
  obtain ⟨x₀, hx₀_pos, hx₀_pin⟩ :
      ∃ x₀ : Fin n → Fin q, 0 < μ x₀ ∧ ∀ v : (B_uᶜ : Finset (Fin n)), x₀ v.1 = τ v := by
    by_contra hno
    have h0 : pinMass μ B_uᶜ τ = 0 := by
      rw [pinMass_def]
      refine Finset.sum_eq_zero fun x hx ↦ le_antisymm (not_lt.mp fun hp ↦
        hno ⟨x, hp, (Finset.mem_filter.mp hx).2⟩) (uniformListColoringDist_nonneg G _ x)
    linarith
  have hx₀_prop := mem_properListColorings.mp (uniformListColoringDist_pos_iff.mp hx₀_pos)
  have hlift_pos : ∀ {σ : ↥B_u → Fin q}, σ ∈ properListColorings H_B L_B →
      0 < π (extendPin B_u τ σ) := fun {σ} hσ ↦ by
    have hσ_mem := mem_properListColorings.mp hσ
    have hprop :
        extendPin B_u τ σ ∈ properListColorings G (fun _ ↦ (Finset.univ : Finset (Fin q))) := by
      refine mem_properListColorings.mpr ⟨fun _ ↦ Finset.mem_univ _, fun a b hab ↦ ?_⟩
      by_cases ha : a ∈ B_u <;> by_cases hb : b ∈ B_u
      · rw [extendPin_mem' B_u τ σ ha, extendPin_mem' B_u τ σ hb]
        exact hσ_mem.2 ⟨a, ha⟩ ⟨b, hb⟩ hab
      · rw [extendPin_mem' B_u τ σ ha, extendPin_notMem' B_u τ σ hb]
        exact ((mem_effectiveList_iff.mp (hσ_mem.1 ⟨a, ha⟩)).2
          ⟨b, Finset.mem_compl.mpr hb⟩ hab).symm
      · rw [extendPin_notMem' B_u τ σ ha, extendPin_mem' B_u τ σ hb]
        exact (mem_effectiveList_iff.mp (hσ_mem.1 ⟨b, hb⟩)).2
          ⟨a, Finset.mem_compl.mpr ha⟩ hab.symm
      · rw [extendPin_notMem' B_u τ σ ha, extendPin_notMem' B_u τ σ hb,
          ← hx₀_pin ⟨a, Finset.mem_compl.mpr ha⟩, ← hx₀_pin ⟨b, Finset.mem_compl.mpr hb⟩]
        exact hx₀_prop.2 a b hab
    have hag : ∀ v : (B_uᶜ : Finset (Fin n)), extendPin B_u τ σ v.1 = τ v := fun v ↦
      extendPin_notMem' B_u τ σ (Finset.mem_compl.mp v.2)
    dsimp only [π]
    rw [condSpinDist_apply_of' μ B_uᶜ τ hag]
    exact div_pos (uniformListColoringDist_pos_iff.mpr hprop) hτ
  have hlift_adj : ∀ {σ₁ σ₂ : ↥B_u → Fin q}, RecoloringAdj σ₁ σ₂ →
      RecoloringAdj (extendPin B_u τ σ₁) (extendPin B_u τ σ₂) := fun {σ₁ σ₂} hadj ↦ by
    obtain ⟨w₀, hw₀, huniq⟩ := recoloringAdj_iff_existsUnique.mp hadj
    refine recoloringAdj_iff_existsUnique.mpr ⟨w₀.1, by
      dsimp only
      rw [extendPin_mem' B_u τ σ₁ w₀.2, extendPin_mem' B_u τ σ₂ w₀.2]; exact hw₀, fun v hv ↦ ?_⟩
    dsimp only at hv
    by_cases hvB : v ∈ B_u
    · rw [extendPin_mem' B_u τ σ₁ hvB, extendPin_mem' B_u τ σ₂ hvB] at hv
      exact congrArg Subtype.val (huniq ⟨v, hvB⟩ hv)
    · rw [extendPin_notMem' B_u τ σ₁ hvB, extendPin_notMem' B_u τ σ₂ hvB] at hv
      exact absurd rfl hv
  intro x y
  have hx_prop := mem_properListColorings.mp (uniformListColoringDist_pos_iff.mp
    (pos_of_condSpinDist_pos' (uniformListColoringDist_nonneg G _) x.2))
  have hy_prop := mem_properListColorings.mp (uniformListColoringDist_pos_iff.mp
    (pos_of_condSpinDist_pos' (uniformListColoringDist_nonneg G _) y.2))
  have hx_pin := agree_of_condSpinDist_pos' x.2
  have hy_pin := agree_of_condSpinDist_pos' y.2
  let res (z : Fin n → Fin q) : ↥B_u → Fin q := fun w ↦ z w.1
  have hres_mem : ∀ {z : Fin n → Fin q}, IsProperListColoring G (fun _ ↦ Finset.univ) z →
      (∀ v : (B_uᶜ : Finset (Fin n)), z v.1 = τ v) →
      res z ∈ properListColorings H_B L_B := fun {z} hz_prop hz_pin ↦
    mem_properListColorings.mpr ⟨fun w ↦ mem_effectiveList_iff.mpr ⟨Finset.mem_univ _,
      fun v hadj ↦ by rw [← hz_pin v]; exact (hz_prop.2 w.1 v.1 hadj).symm⟩,
      fun a b hab ↦ hz_prop.2 a.1 b.1 hab⟩
  have hext_res : ∀ {z : Fin n → Fin q}, (∀ v : (B_uᶜ : Finset (Fin n)), z v.1 = τ v) →
      extendPin B_u τ (res z) = z := fun {z} hz_pin ↦ funext fun v ↦ by
    by_cases hvB : v ∈ B_u
    · exact extendPin_mem' B_u τ (res z) hvB
    · rw [extendPin_notMem' B_u τ (res z) hvB]
      exact (hz_pin ⟨v, Finset.mem_compl.mpr hvB⟩).symm
  obtain ⟨l, hhead, hlast, hl_mem, hl_chain⟩ :=
    hconn_B _ (hres_mem hx_prop hx_pin) _ (hres_mem hy_prop hy_pin)
  have hbuild : ∀ (l : List (↥B_u → Fin q)) (a b : ↥B_u → Fin q),
      l.head? = some a → l.getLast? = some b →
      (∀ c ∈ l, c ∈ properListColorings H_B L_B) → l.IsChain RecoloringAdj →
      ∃ (m : ℕ) (γ : Fin (m + 1) → {z : Fin n → Fin q // 0 < π z}),
        (γ 0).1 = extendPin B_u τ a ∧ (γ (Fin.last m)).1 = extendPin B_u τ b ∧
          ∀ i : Fin m, ∃ v : Fin n, ∀ w : Fin n, w ≠ v →
            (γ i.castSucc).1 w = (γ i.succ).1 w := by
    intro l
    induction l with
    | nil => intro _ _ hh; simp at hh
    | cons c t ih =>
      intro a b hh hl hmem hch
      rw [List.head?_cons, Option.some.injEq] at hh; subst hh
      cases t with
      | nil =>
        rw [List.getLast?_singleton, Option.some.injEq] at hl; subst hl
        exact ⟨0, fun _ ↦ ⟨extendPin B_u τ c, hlift_pos (hmem c List.mem_cons_self)⟩,
          rfl, rfl, fun i ↦ Fin.elim0 i⟩
      | cons d t' =>
        rw [List.isChain_cons_cons] at hch
        have hlast' : (d :: t').getLast? = some b := by
          rw [List.getLast?_cons_cons] at hl; exact hl
        obtain ⟨m, γ', h0', hm', hstep'⟩ :=
          ih d b rfl hlast' (fun z hz ↦ hmem z (List.mem_cons_of_mem c hz)) hch.2
        refine ⟨m + 1,
          Fin.cases ⟨extendPin B_u τ c, hlift_pos (hmem c List.mem_cons_self)⟩ γ',
          rfl, ?_, fun i ↦ ?_⟩
        · rw [← Fin.succ_last]
          dsimp only
          rw [Fin.cases_succ]
          exact hm'
        refine Fin.cases ?_ (fun j ↦ hstep' j) i
        · obtain ⟨v, _, hv_uniq⟩ := recoloringAdj_iff_existsUnique.mp (hlift_adj hch.1)
          refine ⟨v, fun w hw ↦ ?_⟩
          have hw_not : ¬ extendPin B_u τ c w ≠ extendPin B_u τ d w := fun hne ↦ hw (hv_uniq w hne)
          push Not at hw_not
          change extendPin B_u τ c w = (γ' 0).1 w
          rw [h0', hw_not]
  obtain ⟨m, γ, h0, hm, hstep⟩ := hbuild l (res x.1) (res y.1) hhead hlast hl_mem hl_chain
  exact ⟨m, γ, Subtype.ext (h0.trans (hext_res hx_pin)),
    Subtype.ext (hm.trans (hext_res hy_pin)), hstep⟩

end BlockConnectivity

/-! ### 3. Canonical-Path Poincaré Inequality on Uniform List-Colorings -/

section CanonicalPathPoincare

private noncomputable def walkSqSum' {W : Type*} {q : ℕ} {Ω : Finset (W → Fin q)}
    (H : SimpleGraph ↥Ω) (g : (W → Fin q) → ℝ) : ∀ {a b : ↥Ω}, H.Walk a b → ℝ
  | _, _, .nil => 0
  | a, _, .cons (v := c) _ w' => (g a.1 - g c.1) ^ 2 + walkSqSum' H g w'

private lemma walkSqSum'_nonneg {W : Type*} {q : ℕ} {Ω : Finset (W → Fin q)}
    (H : SimpleGraph ↥Ω) (g : (W → Fin q) → ℝ) :
    ∀ {a b : ↥Ω} (w : H.Walk a b), 0 ≤ walkSqSum' H g w
  | _, _, .nil => le_rfl
  | _, _, .cons _ w' => add_nonneg (sq_nonneg _) (walkSqSum'_nonneg H g w')

private lemma sq_sub_le_length_mul_walkSqSum' {W : Type*} {q : ℕ}
    {Ω : Finset (W → Fin q)} (H : SimpleGraph ↥Ω) (g : (W → Fin q) → ℝ) :
    ∀ {a b : ↥Ω} (w : H.Walk a b), (g a.1 - g b.1) ^ 2 ≤ (w.length : ℝ) * walkSqSum' H g w
  | a, _, .nil => by simp [walkSqSum']
  | a, b, .cons (v := c) _ w' => by
    have ih := sq_sub_le_length_mul_walkSqSum' H g w'
    have hnn := walkSqSum'_nonneg H g w'
    have hlen : ((SimpleGraph.Walk.cons ‹_› w').length : ℝ) = (w'.length : ℝ) + 1 := by simp
    rw [hlen, walkSqSum']; set A := g a.1 - g c.1; set B := g c.1 - g b.1
    rw [show g a.1 - g b.1 = A + B by ring]
    rcases eq_or_lt_of_le (Nat.cast_nonneg w'.length : (0 : ℝ) ≤ w'.length) with hL0 | hL_pos
    · rw [← hL0, zero_mul] at ih
      have hB0 : B = 0 := sq_eq_zero_iff.mp (le_antisymm ih (sq_nonneg B))
      rw [← hL0, zero_add, one_mul, hB0, add_zero]; exact le_add_of_nonneg_right hnn
    · have hrhs : 0 ≤ (w'.length : ℝ) * (((w'.length : ℝ) + 1) * (A ^ 2 + walkSqSum' H g w') -
          (A + B) ^ 2) := by
        rw [show (w'.length : ℝ) * (((w'.length : ℝ) + 1) * (A ^ 2 + walkSqSum' H g w') -
            (A + B) ^ 2) = ((w'.length : ℝ) * A - B) ^ 2 +
            ((w'.length : ℝ) + 1) * ((w'.length : ℝ) * walkSqSum' H g w' - B ^ 2) by ring]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr ih))
      linarith [nonneg_of_mul_nonneg_right hrhs hL_pos]

private lemma walkSqSum'_le_sum_adj {W : Type*} [Fintype W] {q : ℕ}
    {Ω : Finset (W → Fin q)} (H : SimpleGraph ↥Ω) [DecidableRel H.Adj] (g : (W → Fin q) → ℝ) :
    ∀ {a b : ↥Ω} (w : H.Walk a b), w.support.Nodup →
      walkSqSum' H g w ≤ ∑ u ∈ w.support.toFinset,
        ∑ v : ↥Ω, if H.Adj u v then (g u.1 - g v.1) ^ 2 else 0
  | _, _, .nil, _ => by
    rw [walkSqSum']
    exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ by split_ifs <;> positivity
  | a, _, .cons (v := c) h w', hnd => by
    obtain ⟨ha_not, hw'_nd⟩ := List.nodup_cons.mp hnd
    have ih := walkSqSum'_le_sum_adj H g w' hw'_nd
    rw [walkSqSum', show (SimpleGraph.Walk.cons h w').support = a :: w'.support from rfl,
      List.toFinset_cons, Finset.sum_insert (fun ha ↦ ha_not (List.mem_toFinset.mp ha))]
    have hstep :
        (g a.1 - g c.1) ^ 2 ≤ ∑ v : ↥Ω, if H.Adj a v then (g a.1 - g v.1) ^ 2 else 0 := by
      simpa [h] using Finset.single_le_sum (s := Finset.univ)
        (f := fun v : ↥Ω ↦ if H.Adj a v then (g a.1 - g v.1) ^ 2 else 0)
        (fun v _ ↦ by split_ifs <;> positivity) (Finset.mem_univ c)
    exact add_le_add hstep ih

/-- **Canonical-path Poincaré inequality for uniform list-colorings**
(`prop:single-block-relaxation-time`): if `Ω = properListColorings H L` is nonempty and
recoloring-connected (`IsRecoloringConnected H L`), then `π = uniformListColoringDist H L`
satisfies `spinVar π g ≤ q * |Ω|^2 * ∑ w, condSpinVar π {w} g`. -/
theorem uniformListColoringDist_poincare {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ}
    (H : SimpleGraph W) [DecidableRel H.Adj] (L : W → Finset (Fin q))
    (hΩ_ne : (properListColorings H L).Nonempty) (hconn : IsRecoloringConnected H L)
    (g : (W → Fin q) → ℝ) :
    let π := uniformListColoringDist H L
    let Ω := properListColorings H L
    spinVar π g ≤ (q : ℝ) * (Ω.card : ℝ) ^ 2 * ∑ w : W, condSpinVar π {w} g := by
  classical
  intro π Ω
  have hπ_prob : IsProbDist π :=
    ⟨uniformListColoringDist_nonneg H L, sum_uniformListColoringDist hΩ_ne⟩
  by_cases hW : IsEmpty W
  · have hvar0 : spinVar π g = 0 := by
      rw [spinVar_eq_half_double_sum hπ_prob]
      have hzero : ∀ x y : W → Fin q, (g x - g y) ^ 2 = 0 := fun x y ↦ by
        rw [show x = y from funext fun w ↦ hW.elim w, sub_self, zero_pow two_ne_zero]
      simp_rw [hzero, mul_zero, Finset.sum_const_zero, mul_zero]
    rw [hvar0]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg q) (sq_nonneg _))
      (Finset.sum_nonneg fun w _ ↦ condSpinVar_nonneg hπ_prob {w} g)
  · rw [not_isEmpty_iff] at hW
    obtain ⟨w₀⟩ := hW
    obtain ⟨σ₀, hσ₀⟩ := hΩ_ne
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (σ₀ w₀).isLt)
    have hN_pos : (0 : ℝ) < Ω.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨σ₀, hσ₀⟩)
    let HR : SimpleGraph ↥Ω :=
      { Adj := fun a b ↦ RecoloringAdj a.1 b.1
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ let ⟨_, hv, _⟩ := recoloringAdj_iff_existsUnique.mp h; hv rfl⟩ }
    have hwalk : ∀ (l : List (W → Fin q)) (a b : ↥Ω),
        l.head? = some a.1 → l.getLast? = some b.1 →
        (∀ c ∈ l, c ∈ Ω) → l.IsChain RecoloringAdj → Nonempty (HR.Walk a b) := by
      intro l
      induction l with
      | nil => intro _ _ hh; simp at hh
      | cons c t ih =>
        intro a b hh hl hmem hch
        rw [List.head?_cons, Option.some.injEq] at hh
        have ha : a = ⟨c, hmem c List.mem_cons_self⟩ := Subtype.ext hh.symm
        cases t with
        | nil =>
          rw [List.getLast?_singleton, Option.some.injEq] at hl
          have hab : a = b := ha.trans (Subtype.ext hl)
          subst hab; exact ⟨SimpleGraph.Walk.nil⟩
        | cons d t' =>
          rw [List.isChain_cons_cons] at hch
          have hlast' : (d :: t').getLast? = some b.1 := by
            rw [List.getLast?_cons_cons] at hl; exact hl
          have hd_mem : d ∈ Ω := hmem d (List.mem_cons_of_mem c List.mem_cons_self)
          obtain ⟨w⟩ := ih ⟨d, hd_mem⟩ b rfl hlast'
            (fun z hz ↦ hmem z (List.mem_cons_of_mem c hz)) hch.2
          have hadj : HR.Adj a ⟨d, hd_mem⟩ := by
            change RecoloringAdj a.1 d; rw [← hh]; exact hch.1
          exact ⟨SimpleGraph.Walk.cons hadj w⟩
    have hpath (a b : ↥Ω) : ∃ p : HR.Walk a b, p.IsPath ∧ (p.length : ℝ) ≤ (Ω.card : ℝ) - 1 := by
      obtain ⟨l, hh, hl, hmem, hch⟩ := hconn a.1 a.2 b.1 b.2
      obtain ⟨w⟩ := hwalk l a b hh hl hmem hch
      refine ⟨w.bypass, w.bypass_isPath, ?_⟩
      have hlen : w.bypass.length + 1 ≤ Ω.card := by
        rw [← SimpleGraph.Walk.length_support]
        exact w.bypass_isPath.support_nodup.length_le_card.trans_eq (Fintype.card_coe Ω)
      have hle : (w.bypass.length : ℝ) + 1 ≤ Ω.card := by exact_mod_cast hlen
      linarith
    choose p hp_path hp_len using hpath
    let E_dir : ℝ := ∑ x : W → Fin q, ∑ y : W → Fin q,
      if x ∈ Ω ∧ y ∈ Ω ∧ RecoloringAdj x y then (g x - g y) ^ 2 else 0
    have hE_dir_nn : 0 ≤ E_dir := Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have hvar_le : spinVar π g ≤ (((Ω.card : ℝ) - 1) / 2) * E_dir := by
      rw [spinVar_eq_half_double_sum hπ_prob]
      have hsum_eq : ∑ x : W → Fin q, ∑ y : W → Fin q, π x * π y * (g x - g y) ^ 2 =
          ((Ω.card : ℝ) ^ 2)⁻¹ * ∑ x ∈ Ω, ∑ y ∈ Ω, (g x - g y) ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ Ω) (fun x _ hx ↦
          Finset.sum_eq_zero fun y _ ↦ by
            rw [show π x = 0 from uniformListColoringDist_of_notMem hx, zero_mul, zero_mul])]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [← Finset.sum_subset (Finset.subset_univ Ω) (fun y _ hy ↦ by
          rw [show π y = 0 from uniformListColoringDist_of_notMem hy, mul_zero, zero_mul]),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [show π x = (Ω.card : ℝ)⁻¹ from uniformListColoringDist_of_mem hx,
          show π y = (Ω.card : ℝ)⁻¹ from uniformListColoringDist_of_mem hy]
        field_simp [hN_pos.ne']
      have hpair_le (x y : ↥Ω) : (g x.1 - g y.1) ^ 2 ≤ ((Ω.card : ℝ) - 1) * E_dir := by
        let innerFn (u x z : W → Fin q) : ℝ :=
          if u ∈ Ω ∧ z ∈ Ω ∧ RecoloringAdj u z then (g u - g z) ^ 2 else 0
        have hsub : (∑ u : ↥Ω, ∑ v : ↥Ω,
            if HR.Adj u v then (g u.1 - g v.1) ^ 2 else 0) ≤ E_dir := by
          have h1 (u : ↥Ω) : (∑ v : ↥Ω, if HR.Adj u v then (g u.1 - g v.1) ^ 2 else 0) ≤
              ∑ z : W → Fin q, innerFn u.1 u.1 z := by
            calc ∑ v : ↥Ω, (if HR.Adj u v then (g u.1 - g v.1) ^ 2 else 0)
                = ∑ v : ↥Ω, innerFn u.1 u.1 v.1 :=
                  Finset.sum_congr rfl fun v _ ↦ by simp [HR, innerFn, u.2, v.2]
              _ = ∑ z ∈ Ω, innerFn u.1 u.1 z := Finset.sum_coe_sort Ω (fun z ↦ innerFn u.1 u.1 z)
              _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun z ↦ by
                  dsimp [innerFn]; split_ifs <;> positivity
          have h2 : (∑ u : ↥Ω, ∑ z : W → Fin q, innerFn u.1 u.1 z) =
              ∑ x ∈ Ω, ∑ z : W → Fin q, innerFn x x z :=
            Finset.sum_coe_sort Ω (fun x ↦ ∑ z : W → Fin q, innerFn x x z)
          calc ∑ u : ↥Ω, ∑ v : ↥Ω, (if HR.Adj u v then (g u.1 - g v.1) ^ 2 else 0)
              ≤ ∑ u : ↥Ω, ∑ z : W → Fin q, innerFn u.1 u.1 z :=
                Finset.sum_le_sum fun u _ ↦ h1 u
            _ = ∑ x ∈ Ω, ∑ z : W → Fin q, innerFn x x z := h2
            _ ≤ E_dir := Finset.sum_le_univ_sum_of_nonneg fun x ↦
                  Finset.sum_nonneg fun z _ ↦ by dsimp [innerFn]; split_ifs <;> positivity
        have hwalk_le : walkSqSum' HR g (p x y) ≤
            ∑ u : ↥Ω, ∑ v : ↥Ω, if HR.Adj u v then (g u.1 - g v.1) ^ 2 else 0 := by
          refine (walkSqSum'_le_sum_adj HR g (p x y) (hp_path x y).support_nodup).trans ?_
          exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by
            split_ifs <;> positivity
        have h3 : walkSqSum' HR g (p x y) ≤ E_dir := hwalk_le.trans hsub
        have hN_ge1 : (1 : ℝ) ≤ Ω.card := by exact_mod_cast Finset.card_pos.mpr ⟨σ₀, hσ₀⟩
        exact (sq_sub_le_length_mul_walkSqSum' HR g (p x y)).trans
          (mul_le_mul (hp_len x y) h3 (walkSqSum'_nonneg HR g (p x y)) (by linarith [hN_ge1]))
      have hdouble_le : ∑ x ∈ Ω, ∑ y ∈ Ω, (g x - g y) ^ 2 ≤
          (Ω.card : ℝ) ^ 2 * (((Ω.card : ℝ) - 1) * E_dir) := by
        rw [← Finset.sum_coe_sort Ω (fun x ↦ ∑ y ∈ Ω, (g x - g y) ^ 2)]
        calc ∑ x : ↥Ω, ∑ y ∈ Ω, (g x.1 - g y) ^ 2
            = ∑ x : ↥Ω, ∑ y : ↥Ω, (g x.1 - g y.1) ^ 2 :=
              Finset.sum_congr rfl fun x _ ↦
                (Finset.sum_coe_sort Ω (fun y ↦ (g x.1 - g y) ^ 2)).symm
          _ ≤ ∑ _x : ↥Ω, ∑ _y : ↥Ω, ((Ω.card : ℝ) - 1) * E_dir :=
              Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hpair_le x y
          _ = (Ω.card : ℝ) ^ 2 * (((Ω.card : ℝ) - 1) * E_dir) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hsum_eq]
      calc (1 / 2 : ℝ) * (((Ω.card : ℝ) ^ 2)⁻¹ * ∑ x ∈ Ω, ∑ y ∈ Ω, (g x - g y) ^ 2)
          ≤ (1 / 2 : ℝ) * (((Ω.card : ℝ) ^ 2)⁻¹ *
              ((Ω.card : ℝ) ^ 2 * (((Ω.card : ℝ) - 1) * E_dir))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdouble_le (by positivity))
              (by norm_num)
        _ = (((Ω.card : ℝ) - 1) / 2) * E_dir := by
            field_simp [hN_pos.ne']
    have hEdir_le : E_dir ≤ 2 * (q : ℝ) * (Ω.card : ℝ) * ∑ w : W, condSpinVar π {w} g := by
      have hsplit_E : E_dir = ∑ w : W, ∑ x : W → Fin q, ∑ y : W → Fin q,
          if x ∈ Ω ∧ y ∈ Ω ∧ RecoloringAdj x y ∧ x w ≠ y w then (g x - g y) ^ 2 else 0 := by
        calc E_dir = ∑ x : W → Fin q, ∑ y : W → Fin q, ∑ w : W,
              if x ∈ Ω ∧ y ∈ Ω ∧ RecoloringAdj x y ∧ x w ≠ y w then (g x - g y) ^ 2 else 0 := by
              refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
              by_cases h : x ∈ Ω ∧ y ∈ Ω ∧ RecoloringAdj x y
              · obtain ⟨w, hw, huniq⟩ := recoloringAdj_iff_existsUnique.mp h.2.2
                rw [Finset.sum_eq_single w (fun z _ hne ↦ ite_eq_right_iff.mpr fun hz ↦
                  absurd (huniq z hz.2.2.2) hne) (fun hmem ↦ absurd (Finset.mem_univ w) hmem),
                  ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
                  ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨h.1, h.2.1, h.2.2, hw⟩ hn)]
              · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn h]
                exact (Finset.sum_eq_zero fun w _ ↦ ite_eq_right_iff.mpr fun hw ↦
                  absurd ⟨hw.1, hw.2.1, hw.2.2.1⟩ h).symm
          _ = ∑ x : W → Fin q, ∑ w : W, ∑ y : W → Fin q,
                if x ∈ Ω ∧ y ∈ Ω ∧ RecoloringAdj x y ∧ x w ≠ y w then
                  (g x - g y) ^ 2 else 0 := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ w : W, ∑ x : W → Fin q, ∑ y : W → Fin q,
                if x ∈ Ω ∧ y ∈ Ω ∧ RecoloringAdj x y ∧ x w ≠ y w then
                  (g x - g y) ^ 2 else 0 := Finset.sum_comm
      have hsite (w : W) :
          (1 / (2 * (q : ℝ) * (Ω.card : ℝ))) * ∑ x : W → Fin q, ∑ y : W → Fin q,
              (if x ∈ Ω ∧ y ∈ Ω ∧ RecoloringAdj x y ∧ x w ≠ y w then (g x - g y) ^ 2 else 0) ≤
            condSpinVar π {w} g := by
        let term (x y : W → Fin q) : ℝ :=
          if x ∈ Ω ∧ y ∈ Ω ∧ RecoloringAdj x y ∧ x w ≠ y w then
            (1 / (2 * (q : ℝ) * (Ω.card : ℝ))) * (g x - g y) ^ 2 else 0
        rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
        rw [show (∑ x, ∑ y, (1 / (2 * (q : ℝ) * (Ω.card : ℝ))) *
            if x ∈ Ω ∧ y ∈ Ω ∧ RecoloringAdj x y ∧ x w ≠ y w then (g x - g y) ^ 2 else 0) =
            ∑ x, ∑ y, term x y from
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            dsimp [term]; split_ifs <;> ring]
        rw [← sum_fiberwise_pin (fun x ↦ ∑ y, term x y) {w}ᶜ, condSpinVar_def]
        refine Finset.sum_le_sum fun τ _ ↦ ?_
        have hfilt :
            ∑ x ∈ Finset.univ.filter (fun x : W → Fin q ↦ ∀ v : ({w}ᶜ : Finset W), x v.1 = τ v),
              ∑ y, term x y =
            ∑ x ∈ Finset.univ.filter (fun x : W → Fin q ↦ ∀ v : ({w}ᶜ : Finset W), x v.1 = τ v),
              ∑ y ∈ Finset.univ.filter (fun y : W → Fin q ↦ ∀ v : ({w}ᶜ : Finset W), y v.1 = τ v),
                term x y := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun y : W → Fin q ↦ ∀ v : ({w}ᶜ : Finset W), y v.1 = τ v) (term x)]
          refine add_eq_left.mpr (Finset.sum_eq_zero fun y hy ↦ ?_)
          dsimp [term]; split_ifs with h
          · exfalso; refine (Finset.mem_filter.mp hy).2 fun v ↦ ?_
            obtain ⟨z, _, huniq⟩ := recoloringAdj_iff_existsUnique.mp h.2.2.1
            have hne : v.1 ≠ w := Finset.notMem_singleton.mp (Finset.mem_compl.mp v.2)
            have hxyv : x v.1 = y v.1 := by_contra fun hneq ↦
              hne ((huniq v.1 hneq).trans (huniq w h.2.2.2).symm)
            exact hxyv.symm.trans ((Finset.mem_filter.mp hx).2 v)
          · rfl
        rw [hfilt]
        by_cases hτ : pinMass π {w}ᶜ τ = 0
        · simp only [marginalSpinDist_def, hτ, zero_mul]
          exact (Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y _ ↦
            ite_eq_right_iff.mpr fun h ↦ by
              have h0 := eq_zero_of_pinMass_eq_zero hπ_prob.nonneg hτ (Finset.mem_filter.mp hx).2
              have hpos : 0 < π x := uniformListColoringDist_pos_iff.mpr h.1
              linarith).le
        · have hτ_pos : 0 < pinMass π {w}ᶜ τ :=
            lt_of_le_of_ne (pinMass_nonneg hπ_prob.nonneg _ _) (Ne.symm hτ)
          have hν := isProbDist_condSpinDist hπ_prob hτ_pos
          let Fτ := Ω.filter fun z : W → Fin q ↦ ∀ v : ({w}ᶜ : Finset W), z v.1 = τ v
          have hFτ_card_le : Fτ.card ≤ q := by
            refine (Finset.card_le_card_of_injOn (fun z ↦ z w) (fun _ _ ↦ Finset.mem_univ _)
              fun z₁ h₁ z₂ h₂ heq ↦ ?_).trans_eq (by simp)
            refine funext fun v ↦ ?_
            by_cases hvw : v = w
            · subst hvw; exact heq
            · exact ((Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
                ⟨v, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hvw)⟩).trans
                ((Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
                  ⟨v, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hvw)⟩).symm
          have hpin_eq : pinMass π {w}ᶜ τ = (Fτ.card : ℝ) / (Ω.card : ℝ) := by
            rw [pinMass_def]
            have hite (x : W → Fin q) : π x = if x ∈ Ω then (Ω.card : ℝ)⁻¹ else 0 := by
              by_cases hx : x ∈ Ω
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
                exact uniformListColoringDist_of_mem hx
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
                exact uniformListColoringDist_of_notMem hx
            rw [Finset.sum_congr rfl (fun x _ ↦ hite x), ← Finset.sum_filter]
            have hfeq : (Finset.univ.filter fun x : W → Fin q ↦
                ∀ v : ({w}ᶜ : Finset W), x v.1 = τ v).filter (· ∈ Ω) = Fτ := by
              ext x; simp only [Fτ, Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
            rw [hfeq, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
          have hFτ_pos : (0 : ℝ) < Fτ.card := by
            by_contra hle; push Not at hle
            have h0 : (Fτ.card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
            rw [h0, zero_div] at hpin_eq; linarith
          rw [marginalSpinDist_def, spinVar_eq_half_double_sum hν]
          have hterm_nn (x y : W → Fin q) :
              0 ≤ pinMass π {w}ᶜ τ * ((1 / 2 : ℝ) *
                (condSpinDist π {w}ᶜ τ x * condSpinDist π {w}ᶜ τ y * (g x - g y) ^ 2)) :=
            mul_nonneg hτ_pos.le (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg
              (condSpinDist_nonneg_of hπ_prob.nonneg {w}ᶜ τ x)
              (condSpinDist_nonneg_of hπ_prob.nonneg {w}ᶜ τ y))
              (sq_nonneg _)))
          calc ∑ x ∈ Finset.univ.filter (fun x : W → Fin q ↦
                  ∀ v : ({w}ᶜ : Finset W), x v.1 = τ v),
                ∑ y ∈ Finset.univ.filter (fun y : W → Fin q ↦
                  ∀ v : ({w}ᶜ : Finset W), y v.1 = τ v), term x y
              ≤ ∑ x ∈ Finset.univ.filter (fun x : W → Fin q ↦
                    ∀ v : ({w}ᶜ : Finset W), x v.1 = τ v),
                  ∑ y ∈ Finset.univ.filter (fun y : W → Fin q ↦
                    ∀ v : ({w}ᶜ : Finset W), y v.1 = τ v),
                    pinMass π {w}ᶜ τ * ((1 / 2 : ℝ) *
                      (condSpinDist π {w}ᶜ τ x * condSpinDist π {w}ᶜ τ y * (g x - g y) ^ 2)) := by
                refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ ?_
                dsimp [term]; split_ifs with h
                · have hxτ := (Finset.mem_filter.mp hx).2
                  have hyτ := (Finset.mem_filter.mp hy).2
                  rw [condSpinDist_apply_of' π {w}ᶜ τ hxτ, condSpinDist_apply_of' π {w}ᶜ τ hyτ]
                  dsimp only [π]
                  rw [uniformListColoringDist_of_mem h.1, uniformListColoringDist_of_mem h.2.1,
                    show pinMass (uniformListColoringDist H L) {w}ᶜ τ =
                      (Fτ.card : ℝ) / (Ω.card : ℝ) from hpin_eq]
                  have hFτ_le_q : (Fτ.card : ℝ) ≤ q := by exact_mod_cast hFτ_card_le
                  have hw_le : 1 / (2 * (q : ℝ) * (Ω.card : ℝ)) ≤
                      ((Fτ.card : ℝ) / (Ω.card : ℝ)) * ((1 / 2 : ℝ) *
                        (((Ω.card : ℝ)⁻¹ / ((Fτ.card : ℝ) / (Ω.card : ℝ))) *
                          ((Ω.card : ℝ)⁻¹ / ((Fτ.card : ℝ) / (Ω.card : ℝ))))) := by
                    have heq : ((Fτ.card : ℝ) / (Ω.card : ℝ)) * ((1 / 2 : ℝ) *
                        (((Ω.card : ℝ)⁻¹ / ((Fτ.card : ℝ) / (Ω.card : ℝ))) *
                          ((Ω.card : ℝ)⁻¹ / ((Fτ.card : ℝ) / (Ω.card : ℝ))))) =
                        1 / (2 * (Fτ.card : ℝ) * (Ω.card : ℝ)) := by
                      field_simp [hN_pos.ne', hFτ_pos.ne']
                    rw [heq]
                    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
                  have hmul := mul_le_mul_of_nonneg_right hw_le (sq_nonneg (g x - g y))
                  refine hmul.trans_eq ?_; ring
                · exact hterm_nn x y
            _ ≤ ∑ x : W → Fin q, ∑ y : W → Fin q,
                  pinMass π {w}ᶜ τ * ((1 / 2 : ℝ) *
                    (condSpinDist π {w}ᶜ τ x * condSpinDist π {w}ᶜ τ y * (g x - g y) ^ 2)) :=
                (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_univ_sum_of_nonneg fun y ↦
                  hterm_nn _ y).trans (Finset.sum_le_univ_sum_of_nonneg fun x ↦
                  Finset.sum_nonneg fun y _ ↦ hterm_nn x y)
            _ = pinMass π {w}ᶜ τ * ((1 / 2 : ℝ) *
                  ∑ x : W → Fin q, ∑ y : W → Fin q,
                    condSpinDist π {w}ᶜ τ x * condSpinDist π {w}ᶜ τ y * (g x - g y) ^ 2) := by
                simp_rw [← Finset.mul_sum]
      have htot : (1 / (2 * (q : ℝ) * (Ω.card : ℝ))) * E_dir ≤ ∑ w : W, condSpinVar π {w} g := by
        rw [hsplit_E, Finset.mul_sum]
        exact Finset.sum_le_sum fun w _ ↦ hsite w
      have hmul := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ 2 * (q : ℝ) * (Ω.card : ℝ))
      rwa [← mul_assoc, mul_one_div_cancel (by positivity : 2 * (q : ℝ) * (Ω.card : ℝ) ≠ 0),
        one_mul] at hmul
    have hΩ1 : (1 : ℝ) ≤ Ω.card := by exact_mod_cast Finset.card_pos.mpr ⟨σ₀, hσ₀⟩
    calc spinVar π g ≤ (((Ω.card : ℝ) - 1) / 2) * E_dir := hvar_le
      _ ≤ (((Ω.card : ℝ) - 1) / 2) *
            (2 * (q : ℝ) * (Ω.card : ℝ) * ∑ w : W, condSpinVar π {w} g) :=
          mul_le_mul_of_nonneg_left hEdir_le (by linarith)
      _ = (q : ℝ) * (Ω.card : ℝ) * ((Ω.card : ℝ) - 1) * ∑ w : W, condSpinVar π {w} g := by ring
      _ ≤ (q : ℝ) * (Ω.card : ℝ) ^ 2 * ∑ w : W, condSpinVar π {w} g := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun w _ ↦
            condSpinVar_nonneg hπ_prob {w} g)
          nlinarith [hq_pos, hN_pos]
where
  condSpinDist_nonneg_of {μ : (W → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset W)
      (τ : Λ → Fin q) (x : W → Fin q) : 0 ≤ condSpinDist μ Λ τ x := by
    rw [condSpinDist_def]; dsimp only
    split_ifs <;> [exact div_nonneg (hμ x) (pinMass_nonneg hμ Λ τ); exact le_rfl]

end CanonicalPathPoincare

/-! ### 4. Tensorization and Single-Block Relaxation Time (`prop:single-block-relaxation-time`) -/

section SingleBlockRelaxationTime

private lemma restrictDist_eq_marginal' {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (U : Finset V) (τ : (Uᶜ : Finset V) → Fin q) (σ : ↥U → Fin q) :
    restrictDist μ U τ σ = marginalSpinDist (condSpinDist μ Uᶜ τ) U σ := rfl

private lemma restrictDist_apply' {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (U : Finset V) (τ : (Uᶜ : Finset V) → Fin q) (σ : ↥U → Fin q) :
    restrictDist μ U τ σ = condSpinDist μ Uᶜ τ (extendPin U τ σ) := by
  rw [restrictDist_eq_marginal', marginalSpinDist_def, pinMass_def]
  refine Finset.sum_eq_single (extendPin U τ σ) (fun x hx hne ↦ ?_) (fun hnot ↦
    absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun u ↦ extendPin_mem' U τ σ u.2⟩) hnot)
  by_cases hcompl : ∀ v : (Uᶜ : Finset V), x v.1 = τ v
  · exfalso; refine hne (funext fun v ↦ ?_)
    by_cases hv : v ∈ U
    · exact (extendPin_mem' U τ σ hv).symm ▸ (Finset.mem_filter.mp hx).2 ⟨v, hv⟩
    · exact (hcompl ⟨v, Finset.mem_compl.mpr hv⟩).trans
        (extendPin_notMem' U τ σ hv).symm
  · exact condSpinDist_apply_of_not' μ Uᶜ τ hcompl

private lemma sum_condSpinDist_mul_eq_restrictDist' {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (μ : (V → Fin q) → ℝ) (U : Finset V) (τ : (Uᶜ : Finset V) → Fin q)
    (g : (V → Fin q) → ℝ) :
    ∑ x : V → Fin q, condSpinDist μ Uᶜ τ x * g x =
      ∑ σ : ↥U → Fin q, restrictDist μ U τ σ * g (extendPin U τ σ) := by
  have hinj : Function.Injective (extendPin U τ) := fun σ₁ σ₂ h ↦ funext fun u ↦ by
    have h1 := congrFun h u.1
    rwa [extendPin_mem' U τ σ₁ u.2, extendPin_mem' U τ σ₂ u.2] at h1
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (extendPin U τ)))
      fun x _ hx ↦ ?_,
    Finset.sum_image fun _ _ _ _ h ↦ hinj h]
  · exact Finset.sum_congr rfl fun σ _ ↦ by rw [restrictDist_apply']
  · rw [condSpinDist_apply_of_not' μ Uᶜ τ fun hcompl ↦ hx (Finset.mem_image.mpr ⟨fun u ↦ x u.1,
      Finset.mem_univ _, funext fun v ↦ by
        by_cases hv : v ∈ U
        · exact extendPin_mem' U τ _ hv
        · exact (extendPin_notMem' U τ _ hv).trans
            (hcompl ⟨v, Finset.mem_compl.mpr hv⟩).symm⟩), zero_mul]

private lemma spinVar_restrictDist {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (U : Finset V) (τ : (Uᶜ : Finset V) → Fin q)
    (f : (V → Fin q) → ℝ) :
    spinVar (restrictDist μ U τ) (fun σ ↦ f (extendPin U τ σ)) =
      spinVar (condSpinDist μ Uᶜ τ) f := by
  simp only [spinVar_def, spinExpect_def]
  rw [← sum_condSpinDist_mul_eq_restrictDist' μ U τ (fun x ↦ f x ^ 2),
    ← sum_condSpinDist_mul_eq_restrictDist' μ U τ f]

private lemma condSpinVar_restrictDist {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) (U : Finset V)
    {τ : (Uᶜ : Finset V) → Fin q} (hτ : 0 < pinMass μ Uᶜ τ) (S : Finset ↥U)
    (f : (V → Fin q) → ℝ) :
    condSpinVar (restrictDist μ U τ) S (fun σ ↦ f (extendPin U τ σ)) =
      condSpinVar (condSpinDist μ Uᶜ τ) (S.map ⟨Subtype.val, Subtype.val_injective⟩) f := by
  let S_V := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hagree (σ σ' : ↥U → Fin q) :
      (∀ v : (S_Vᶜ : Finset V), extendPin U τ σ' v.1 = extendPin U τ σ v.1) ↔
        (∀ u : (Sᶜ : Finset ↥U), σ' u.1 = σ u.1) :=
    ⟨fun h u ↦ by
      have h0 := h ⟨u.1.1, Finset.mem_compl.mpr fun hm ↦
        let ⟨_, hu', hu''⟩ := Finset.mem_map.mp hm
        Finset.mem_compl.mp u.2 (Subtype.ext hu'' ▸ hu')⟩
      rwa [extendPin_mem' U τ σ' u.1.2, extendPin_mem' U τ σ u.1.2] at h0, fun h v ↦ by
      by_cases hv : v.1 ∈ U
      · rw [extendPin_mem' U τ σ' hv, extendPin_mem' U τ σ hv]
        exact h ⟨⟨v.1, hv⟩, Finset.mem_compl.mpr fun hm ↦
          Finset.mem_compl.mp v.2 (Finset.mem_map.mpr ⟨_, hm, rfl⟩)⟩
      · rw [extendPin_notMem' U τ σ' hv, extendPin_notMem' U τ σ hv]⟩
  have hfilt (σ : ↥U → Fin q) (g : (V → Fin q) → ℝ) :
      ∑ x ∈ Finset.univ.filter (fun x : V → Fin q ↦ ∀ v : (S_Vᶜ : Finset V),
          x v.1 = extendPin U τ σ v.1),
        condSpinDist μ Uᶜ τ x * g x =
      ∑ σ' ∈ Finset.univ.filter (fun σ' : ↥U → Fin q ↦ ∀ u : (Sᶜ : Finset ↥U),
          σ' u.1 = σ u.1),
        restrictDist μ U τ σ' * g (extendPin U τ σ') := by
    rw [Finset.sum_filter, Finset.sum_filter,
      Finset.sum_congr rfl fun x _ ↦ show (if ∀ v : (S_Vᶜ : Finset V),
        x v.1 = extendPin U τ σ v.1 then condSpinDist μ Uᶜ τ x * g x else 0) =
        condSpinDist μ Uᶜ τ x * (if ∀ v : (S_Vᶜ : Finset V), x v.1 = extendPin U τ σ v.1
          then g x else 0) by split_ifs <;> ring,
      sum_condSpinDist_mul_eq_restrictDist']
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [hagree]; split_ifs <;> [rfl; exact mul_zero _]
  rw [condSpinVar_eq_spinExpect_sub_blockHeatBath (isProbDist_restrictDist hμ U hτ).nonneg S,
    condSpinVar_eq_spinExpect_sub_blockHeatBath (isProbDist_condSpinDist hμ hτ).nonneg S_V,
    spinExpect_def, spinExpect_def, sum_condSpinDist_mul_eq_restrictDist' μ U τ]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [show blockHeatBath (restrictDist μ U τ) S (fun σ' ↦ f (extendPin U τ σ')) σ =
      blockHeatBath (condSpinDist μ Uᶜ τ) S_V f (extendPin U τ σ) by
    rw [blockHeatBath_def, blockHeatBath_def, spinExpect_condSpinDist_eq_div,
      spinExpect_condSpinDist_eq_div, hfilt σ f, pinMass_def, pinMass_def]
    have h1 := hfilt σ (fun _ ↦ 1); simp only [mul_one] at h1; rw [h1]]

private lemma spinVar_equiv {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {q : ℕ} (e : X ≃ Y) (π : (Y → Fin q) → ℝ) (g : (X → Fin q) → ℝ) :
    spinVar (fun s ↦ π (s ∘ e.symm)) g = spinVar π (fun y ↦ g (y ∘ e)) := by
  let eF : (X → Fin q) ≃ (Y → Fin q) :=
    { toFun := fun s ↦ s ∘ e.symm
      invFun := fun y ↦ y ∘ e
      left_inv := fun s ↦ funext fun x ↦ by simp
      right_inv := fun y ↦ funext fun y₀ ↦ by simp }
  have hexp (h : (X → Fin q) → ℝ) :
      spinExpect (fun s ↦ π (s ∘ e.symm)) h = spinExpect π (fun y ↦ h (y ∘ e)) := by
    simp only [spinExpect_def]
    refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans
      (Equiv.sum_comp eF (fun y ↦ π y * h (y ∘ e)))
    change π (s ∘ e.symm) * h s = π (s ∘ e.symm) * h ((s ∘ e.symm) ∘ e)
    rw [show (s ∘ e.symm) ∘ e = s from funext fun x ↦ congrArg s (e.symm_apply_apply x)]
  simp only [spinVar_def, hexp]

private lemma condSpinVar_equiv {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] {q : ℕ} (e : X ≃ Y) (π : (Y → Fin q) → ℝ) (x : X) (g : (X → Fin q) → ℝ) :
    condSpinVar (fun s ↦ π (s ∘ e.symm)) {x} g = condSpinVar π {e x} (fun y ↦ g (y ∘ e)) := by
  let ν : (X → Fin q) → ℝ := fun s ↦ π (s ∘ e.symm)
  let g' : (Y → Fin q) → ℝ := fun y ↦ g (y ∘ e)
  let eF : (X → Fin q) ≃ (Y → Fin q) :=
    { toFun := fun s ↦ s ∘ e.symm
      invFun := fun y ↦ y ∘ e
      left_inv := fun s ↦ funext fun w ↦ by simp
      right_inv := fun y ↦ funext fun w ↦ by simp }
  let eC : ↥(({x} : Finset X)ᶜ) ≃ ↥(({e x} : Finset Y)ᶜ) :=
    { toFun := fun w ↦ ⟨e w.1, Finset.mem_compl.mpr fun hm ↦
        Finset.mem_compl.mp w.2 (Finset.mem_singleton.mpr
          (e.injective (Finset.mem_singleton.mp hm)))⟩
      invFun := fun w ↦ ⟨e.symm w.1, Finset.mem_compl.mpr fun hm ↦
        Finset.mem_compl.mp w.2 (Finset.mem_singleton.mpr
          ((e.apply_symm_apply w.1).symm.trans (congrArg e (Finset.mem_singleton.mp hm))))⟩
      left_inv := fun w ↦ Subtype.ext (e.symm_apply_apply w.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1) }
  let eT : (↥(({x} : Finset X)ᶜ) → Fin q) ≃ (↥(({e x} : Finset Y)ᶜ) → Fin q) :=
    { toFun := fun τ ↦ τ ∘ eC.symm
      invFun := fun τ' ↦ τ' ∘ eC
      left_inv := fun τ ↦ funext fun w ↦ by simp
      right_inv := fun τ' ↦ funext fun w ↦ by simp }
  have hiff (s : X → Fin q) (τ : ↥(({x} : Finset X)ᶜ) → Fin q) :
      (∀ v : ↥(({x} : Finset X)ᶜ), s v.1 = τ v) ↔
        (∀ w : ↥(({e x} : Finset Y)ᶜ), eF s w.1 = eT τ w) :=
    ⟨fun h w ↦ h (eC.symm w), fun h v ↦ by simpa [eF, eT, eC] using h (eC v)⟩
  have hpin (τ : ↥(({x} : Finset X)ᶜ) → Fin q) :
      pinMass ν {x}ᶜ τ = pinMass π {e x}ᶜ (eT τ) := by
    rw [pinMass_def, pinMass_def, Finset.sum_filter, Finset.sum_filter]
    refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans
      (Equiv.sum_comp eF (fun y ↦ if ∀ w : ↥(({e x} : Finset Y)ᶜ), y w.1 = eT τ w
        then π y else 0))
    simp only [hiff s τ]; rfl
  have hexp (τ : ↥(({x} : Finset X)ᶜ) → Fin q) (h : (X → Fin q) → ℝ) :
      spinExpect (condSpinDist ν {x}ᶜ τ) h =
        spinExpect (condSpinDist π {e x}ᶜ (eT τ)) (fun y ↦ h (y ∘ e)) := by
    rw [spinExpect_condSpinDist_eq_div, spinExpect_condSpinDist_eq_div, hpin τ]
    congr 1
    rw [Finset.sum_filter, Finset.sum_filter]
    refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans
      (Equiv.sum_comp eF (fun y ↦ if ∀ w : ↥(({e x} : Finset Y)ᶜ), y w.1 = eT τ w
        then π y * h (y ∘ e) else 0))
    simp only [hiff s τ]
    change (if ∀ (w : ↥(({e x} : Finset Y)ᶜ)), eF s w.1 = eT τ w then π (eF s) * h s else 0) =
      if ∀ (w : ↥(({e x} : Finset Y)ᶜ)), eF s w.1 = eT τ w then π (eF s) * h ((eF s) ∘ e)
      else 0
    rw [show (eF s) ∘ e = s from funext fun w ↦ congrArg s (e.symm_apply_apply w)]
  rw [condSpinVar_def, condSpinVar_def]
  refine (Finset.sum_congr rfl fun τ _ ↦ ?_).trans
    (Equiv.sum_comp eT (fun τ' ↦ marginalSpinDist π {e x}ᶜ τ' *
      spinVar (condSpinDist π {e x}ᶜ τ') g'))
  rw [marginalSpinDist_def, marginalSpinDist_def, hpin τ]
  congr 1
  dsimp only [ν, g']
  rw [spinVar_def, spinVar_def, hexp τ (fun x ↦ g x ^ 2), hexp τ g]

private lemma restrictDist_of_prod' {X : Type*} [Fintype X] [DecidableEq X] {q k : ℕ}
    (B : Fin k → Finset X) (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (_hcov : Finset.univ.biUnion B = Finset.univ)
    (νs : ∀ i : Fin k, (↥(B i) → Fin q) → ℝ) (hνs : ∀ i, IsProbDist (νs i))
    {ρ : (X → Fin q) → ℝ} (hρ : ∀ σ : X → Fin q, ρ σ = ∏ i : Fin k, νs i (fun u ↦ σ u.1))
    (i : Fin k) {τ : ((B i)ᶜ : Finset X) → Fin q} (hτ : 0 < pinMass ρ (B i)ᶜ τ) :
    restrictDist ρ (B i) τ = νs i := by
  let c : ℝ := ∏ j : Fin k,
    if hj : j = i then 1
    else νs j (fun u ↦ τ ⟨u.1, Finset.mem_compl.mpr fun hu ↦
      Finset.disjoint_left.mp (hdisj hj) u.2 hu⟩)
  have hρ_ext (s : ↥(B i) → Fin q) : ρ (extendPin (B i) τ s) = νs i s * c := by
    rw [hρ, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · exact congrArg (νs i) (funext fun u ↦ extendPin_mem' (B i) τ s u.2)
    · dsimp only [c]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceDIte, one_mul]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [hji, ↓reduceDIte]
      refine congrArg (νs j) (funext fun u ↦ ?_)
      have hu_not : u.1 ∉ B i := fun hu ↦ Finset.disjoint_left.mp (hdisj hji) u.2 hu
      exact extendPin_notMem' (B i) τ s hu_not
  have hext_bij : pinMass ρ (B i)ᶜ τ = ∑ s : ↥(B i) → Fin q, ρ (extendPin (B i) τ s) := by
    rw [pinMass_def]
    refine Finset.sum_bij (fun σ _ u ↦ σ u.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun σ₁ h₁ σ₂ h₂ heq ↦ funext fun x ↦ ?_)
      (fun s _ ↦ ⟨extendPin (B i) τ s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v ↦
          extendPin_notMem' (B i) τ s (Finset.mem_compl.mp v.2)⟩,
        funext fun u ↦ extendPin_mem' (B i) τ s u.2⟩)
      (fun σ hσ ↦ congrArg ρ (funext fun x ↦ ?_))
    · by_cases hx : x ∈ B i
      · exact congrFun heq ⟨x, hx⟩
      · exact ((Finset.mem_filter.mp h₁).2 ⟨x, Finset.mem_compl.mpr hx⟩).trans
          ((Finset.mem_filter.mp h₂).2 ⟨x, Finset.mem_compl.mpr hx⟩).symm
    · by_cases hx : x ∈ B i
      · exact (extendPin_mem' (B i) τ (fun u ↦ σ u.1) hx).symm
      · rw [extendPin_notMem' (B i) τ (fun u ↦ σ u.1) hx]
        exact (Finset.mem_filter.mp hσ).2 ⟨x, Finset.mem_compl.mpr hx⟩
  have hpin_eq : pinMass ρ (B i)ᶜ τ = c := by
    rw [hext_bij]; simp_rw [hρ_ext, ← Finset.sum_mul, (hνs i).sum_eq_one, one_mul]
  ext s
  rw [restrictDist_apply', condSpinDist_apply_of' ρ (B i)ᶜ τ (fun v ↦
    extendPin_notMem' (B i) τ s (Finset.mem_compl.mp v.2)), hρ_ext, hpin_eq,
    mul_div_cancel_right₀ _ (hpin_eq ▸ hτ).ne']

private lemma var_le_of_prod_poincare {X : Type*} [Fintype X] [DecidableEq X] {q k : ℕ}
    {ρ : (X → Fin q) → ℝ} (hρ_prob : IsProbDist ρ) {M : ℝ}
    (B : Fin k → Finset X) (hB_disj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hB_cov : Finset.univ.biUnion B = Finset.univ)
    (νs : ∀ i : Fin k, (↥(B i) → Fin q) → ℝ) (hνs : ∀ i, IsProbDist (νs i))
    (hprod : ∀ σ : X → Fin q, ρ σ = ∏ i : Fin k, νs i (fun u ↦ σ u.1))
    (hpoin : ∀ (i : Fin k) (f_i : (↥(B i) → Fin q) → ℝ),
      spinVar (νs i) f_i ≤ M * ∑ u : ↥(B i), condSpinVar (νs i) {u} f_i)
    (g : (X → Fin q) → ℝ) :
    spinVar ρ g ≤ M * ∑ u : X, condSpinVar ρ {u} g := by
  have htens := tensor_product_variance_factorization B hB_disj hB_cov νs hνs hprod g
  have hcomp_bound (i : Fin k) :
      condSpinVar ρ (B i) g ≤ M * ∑ u ∈ B i, condSpinVar ρ {u} g := by
    rw [condSpinVar_def]
    have hsub (τ_i : ((B i)ᶜ : Finset X) → Fin q) :
        marginalSpinDist ρ (B i)ᶜ τ_i * spinVar (condSpinDist ρ (B i)ᶜ τ_i) g ≤
          marginalSpinDist ρ (B i)ᶜ τ_i *
            (M * ∑ u ∈ B i, condSpinVar (condSpinDist ρ (B i)ᶜ τ_i) {u} g) := by
      rcases eq_or_lt_of_le (pinMass_nonneg hρ_prob.nonneg (B i)ᶜ τ_i) with h0i | hτi
      · simp [marginalSpinDist_def, ← h0i]
      · refine mul_le_mul_of_nonneg_left ?_ hτi.le
        have hrest_eq : restrictDist ρ (B i) τ_i = νs i :=
          restrictDist_of_prod' B hB_disj hB_cov νs hνs hprod i hτi
        have hfac := hpoin i (fun s ↦ g (extendPin (B i) τ_i s))
        rw [← hrest_eq, spinVar_restrictDist] at hfac
        refine hfac.trans_eq (congrArg (M * ·) ?_)
        rw [← Finset.sum_attach (B i)]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [condSpinVar_restrictDist hρ_prob (B i) hτi {u} g, Finset.map_singleton]; rfl
    refine (Finset.sum_le_sum fun τ_i _ ↦ hsub τ_i).trans_eq ?_
    simp_rw [mul_left_comm (marginalSpinDist ρ (B i)ᶜ _) M, ← Finset.mul_sum]
    congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u hu ↦ sum_marginalSpinDist_mul_condSpinVar hρ_prob
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_compl.mpr hu)) g
  have htot := htens.trans (Finset.sum_le_sum fun i _ ↦ hcomp_bound i)
  rwa [← Finset.mul_sum, ← Finset.sum_biUnion (fun i _ j _ hij ↦ hB_disj hij), hB_cov] at htot

private lemma mem_filter_classical' {α : Type*} {s : Finset α} {p : α → Prop} {x : α} :
    x ∈ @Finset.filter α p (Classical.decPred p) s ↔ x ∈ s ∧ p x :=
  @Finset.mem_filter α p (Classical.decPred p) s x

private lemma condSpinDist_block_prod_comps {n D q : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hq5 : 5 ≤ q) (hqD : D + 2 ≤ q)
    (hcompTU : ∀ R : Finset (Fin n), IsInducedComponent G (bufS G D) R →
      ∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
        IsTreeOrUnicyclic (G.induce (R : Set (Fin n))))
    (u : Fin n) {τ : (((insert u (bufS G D))ᶜ : Finset (Fin n)) : Finset (Fin n)) → Fin q}
    (hτ : 0 < pinMass
      (uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q))))
      (insert u (bufS G D))ᶜ τ) :
    let μ := uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))
    let B_u := insert u (bufS G D)
    let Comps : Finset (Finset (Fin n)) :=
      @Finset.filter (Finset (Fin n)) (fun R ↦ IsInducedComponent G B_u R)
        (Classical.decPred _) Finset.univ
    let L_τ : Fin n → Finset (Fin q) := fun v ↦
      effectiveList G (fun _ ↦ Finset.univ) B_uᶜ τ v
    let B_R : Finset (Fin n) → Finset ↥B_u := fun R ↦ Finset.univ.filter fun w ↦ w.1 ∈ R
    ∃ (νs : ∀ R : ↥Comps, (↥(B_R R.1) → Fin q) → ℝ)
      (e_R : ∀ R : ↥Comps, ↥(B_R R.1) ≃ ↥R.1),
      (∀ R : ↥Comps, IsProbDist (νs R)) ∧
      (∀ (R : ↥Comps) (s : ↥(B_R R.1) → Fin q),
        νs R s = uniformListColoringDist (G.induce (R.1 : Set (Fin n)))
          (fun w ↦ L_τ w.1) (s ∘ (e_R R).symm)) ∧
      (∀ σ : ↥B_u → Fin q, restrictDist μ B_u τ σ = ∏ R : ↥Comps, νs R (fun w ↦ σ w.1)) := by
  classical
  intro μ B_u Comps L_τ B_R
  have hComps_disj : ∀ {R₁ R₂ : Finset (Fin n)},
      R₁ ∈ Comps → R₂ ∈ Comps → R₁ ≠ R₂ → Disjoint R₁ R₂ := fun h1 h2 hne ↦
    isInducedComponent_pairwise_disjoint' G B_u (mem_filter_classical'.mp h1).2
      (mem_filter_classical'.mp h2).2 hne
  have hComps_cover : ∀ v ∈ B_u, ∃ R ∈ Comps, v ∈ R := fun v hv ↦ by
    obtain ⟨R, hR, hvR⟩ := exists_isInducedComponent_mem G B_u hv
    exact ⟨R, mem_filter_classical'.mpr ⟨Finset.mem_univ _, hR⟩, hvR⟩
  let Ω_all := properListColorings G (fun _ ↦ (Finset.univ : Finset (Fin q)))
  let Ω_τ := Ω_all.filter fun x ↦ ∀ v : (B_uᶜ : Finset (Fin n)), x v.1 = τ v
  obtain ⟨x₀, hx₀, _⟩ : ∃ x₀ ∈ Ω_τ, True := by
    by_contra hno
    have h0 : pinMass μ B_uᶜ τ = 0 := by
      rw [pinMass_def]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      by_cases hxΩ : x ∈ Ω_all
      · exact absurd ⟨x, Finset.mem_filter.mpr ⟨hxΩ, (Finset.mem_filter.mp hx).2⟩, trivial⟩ hno
      · exact uniformListColoringDist_of_notMem hxΩ
    linarith
  have hx₀_prop := mem_properListColorings.mp (Finset.mem_filter.mp hx₀).1
  have hx₀_pin := (Finset.mem_filter.mp hx₀).2
  let Ω_R (R : Finset (Fin n)) :=
    properListColorings (G.induce (R : Set (Fin n))) (fun w ↦ L_τ w.1)
  have hΩR_pos (R : Finset (Fin n)) (hR : R ∈ Comps) : 0 < (Ω_R R).card := by
    refine Finset.card_pos.mpr ⟨fun w ↦ x₀ w.1, mem_properListColorings.mpr ⟨fun w ↦ ?_,
      fun a b hab ↦ hx₀_prop.2 a.1 b.1 hab⟩⟩
    refine mem_effectiveList_iff.mpr ⟨Finset.mem_univ _, fun z hadj ↦ ?_⟩
    rw [← hx₀_pin z]; exact (hx₀_prop.2 w.1 z.1 hadj).symm
  have hcard_prod : ∀ (S_R : ∀ R : ↥Comps, Finset (↥R.1 → Fin q)),
      (∀ R : ↥Comps, S_R R ⊆ Ω_R R.1) →
      (Ω_τ.filter fun x ↦ ∀ R : ↥Comps, (fun w : ↥R.1 ↦ x w.1) ∈ S_R R).card =
        ∏ R : ↥Comps, (S_R R).card := by
    intro S_R hSR
    let A := Ω_τ.filter fun x ↦ ∀ R : ↥Comps, (fun w : ↥R.1 ↦ x w.1) ∈ S_R R
    let R_of (v : Fin n) (hv : v ∈ B_u) : ↥Comps :=
      ⟨(hComps_cover v hv).choose, (hComps_cover v hv).choose_spec.1⟩
    have hv_mem (v : Fin n) (hv : v ∈ B_u) : v ∈ (R_of v hv).1 :=
      (hComps_cover v hv).choose_spec.2
    have hRof_eq {R : ↥Comps} {v : Fin n} (hv : v ∈ B_u) (hvR : v ∈ R.1) : R_of v hv = R := by
      by_contra hne
      exact Finset.disjoint_left.mp (hComps_disj (R_of v hv).2 R.2 (Subtype.coe_ne_coe.mpr hne))
        (hv_mem v hv) hvR
    have hψ_eq (ψ : ∀ R : ↥Comps, ↥(S_R R)) {R₁ R₂ : ↥Comps} (h : R₁ = R₂) {v : Fin n}
        (h1 : v ∈ R₁.1) (h2 : v ∈ R₂.1) : (ψ R₁).1 ⟨v, h1⟩ = (ψ R₂).1 ⟨v, h2⟩ := by
      subst h; rfl
    let e : ↥A ≃ ∀ R : ↥Comps, ↥(S_R R) :=
      { toFun := fun x R ↦ ⟨fun w ↦ x.1 w.1, (Finset.mem_filter.mp x.2).2 R⟩
        invFun := fun ψ ↦ ⟨fun v ↦
          if hv : v ∈ B_u then (ψ (R_of v hv)).1 ⟨v, hv_mem v hv⟩
          else τ ⟨v, Finset.mem_compl.mpr hv⟩, by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_properListColorings.mpr
              ⟨fun _ ↦ Finset.mem_univ _, fun a b hab ↦ ?_⟩, fun v ↦ ?_⟩, fun R ↦ ?_⟩
            · by_cases ha : a ∈ B_u <;> by_cases hb : b ∈ B_u
              · simp only [ha, hb, ↓reduceDIte]
                have hRa : IsInducedComponent G B_u (R_of a ha).1 :=
                  (mem_filter_classical'.mp (R_of a ha).2).2
                have hbRa : b ∈ (R_of a ha).1 := hRa.2.2.2 a (hv_mem a ha) b hb hab
                have hReq : R_of b hb = R_of a ha := hRof_eq hb hbRa
                have hmemΩ := mem_properListColorings.mp (hSR (R_of a ha) (ψ (R_of a ha)).2)
                rw [hψ_eq ψ hReq (hv_mem b hb) hbRa]
                exact hmemΩ.2 ⟨a, hv_mem a ha⟩ ⟨b, hbRa⟩ hab
              · simp only [ha, hb, ↓reduceDIte]
                have hmemΩ := mem_properListColorings.mp (hSR (R_of a ha) (ψ (R_of a ha)).2)
                exact ((mem_effectiveList_iff.mp (hmemΩ.1 ⟨a, hv_mem a ha⟩)).2
                  ⟨b, Finset.mem_compl.mpr hb⟩ hab).symm
              · simp only [ha, hb, ↓reduceDIte]
                have hmemΩ := mem_properListColorings.mp (hSR (R_of b hb) (ψ (R_of b hb)).2)
                exact (mem_effectiveList_iff.mp (hmemΩ.1 ⟨b, hv_mem b hb⟩)).2
                  ⟨a, Finset.mem_compl.mpr ha⟩ hab.symm
              · simp only [ha, hb, ↓reduceDIte]
                rw [← hx₀_pin ⟨a, Finset.mem_compl.mpr ha⟩,
                  ← hx₀_pin ⟨b, Finset.mem_compl.mpr hb⟩]
                exact hx₀_prop.2 a b hab
            · have hv : v.1 ∉ B_u := Finset.mem_compl.mp v.2
              simp [hv]
            · have hRB : R.1 ⊆ B_u := (mem_filter_classical'.mp R.2).2.1
              have hfun : (fun w : ↥R.1 ↦
                  if hw : w.1 ∈ B_u then (ψ (R_of w.1 hw)).1 ⟨w.1, hv_mem w.1 hw⟩
                  else τ ⟨w.1, Finset.mem_compl.mpr hw⟩) = (ψ R).1 := funext fun w ↦ by
                have hw := hRB w.2
                simp only [hw, ↓reduceDIte]
                exact hψ_eq ψ (hRof_eq hw w.2) (hv_mem w.1 hw) w.2
              rw [hfun]; exact (ψ R).2⟩
        left_inv := fun x ↦ Subtype.ext (funext fun v ↦ by
          by_cases hv : v ∈ B_u
          · simp [hv]
          · simp only [hv, ↓reduceDIte]
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2
              ⟨v, Finset.mem_compl.mpr hv⟩ |>.symm)
        right_inv := fun ψ ↦ funext fun R ↦ Subtype.ext (funext fun w ↦ by
          have hRB : R.1 ⊆ B_u := (mem_filter_classical'.mp R.2).2.1
          have hw := hRB w.2
          simp only [hw, ↓reduceDIte]
          exact hψ_eq ψ (hRof_eq hw w.2) (hv_mem w.1 hw) w.2) }
    rw [← Fintype.card_coe A, Fintype.card_congr e, Fintype.card_pi]
    exact Finset.prod_congr rfl fun R _ ↦ Fintype.card_coe (S_R R)
  have hΩτ_card : Ω_τ.card = ∏ R : ↥Comps, (Ω_R R.1).card := by
    have h1 := hcard_prod (fun R ↦ Ω_R R.1) (fun _ ↦ Finset.Subset.rfl)
    have hfilt : Ω_τ.filter (fun x ↦ ∀ R : ↥Comps, (fun w : ↥R.1 ↦ x w.1) ∈ Ω_R R.1) = Ω_τ := by
      refine Finset.filter_true_of_mem fun x hx R ↦ ?_
      have hx_prop := mem_properListColorings.mp (Finset.mem_filter.mp hx).1
      have hx_pin := (Finset.mem_filter.mp hx).2
      refine mem_properListColorings.mpr ⟨fun w ↦ mem_effectiveList_iff.mpr ⟨Finset.mem_univ _,
        fun z hadj ↦ ?_⟩, fun a b hab ↦ hx_prop.2 a.1 b.1 hab⟩
      rw [← hx_pin z]; exact (hx_prop.2 w.1 z.1 hadj).symm
    rwa [hfilt] at h1
  let e_R (R : ↥Comps) : ↥(B_R R.1) ≃ ↥R.1 :=
    { toFun := fun w ↦ ⟨w.1.1, (Finset.mem_filter.mp w.2).2⟩
      invFun := fun w ↦ ⟨⟨w.1, (mem_filter_classical'.mp R.2).2.1 w.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  let νs (R : ↥Comps) (s : ↥(B_R R.1) → Fin q) : ℝ :=
    uniformListColoringDist (G.induce (R.1 : Set (Fin n))) (fun w ↦ L_τ w.1)
      (s ∘ (e_R R).symm)
  have hνs_prob (R : ↥Comps) : IsProbDist (νs R) := by
    have hR_ne := (single_block_recoloringConnected_of_subset G hq5 hqD hcompTU u
      (mem_filter_classical'.mp R.2).2.1 τ).1
    refine ⟨fun s ↦ uniformListColoringDist_nonneg _ _ _, ?_⟩
    let eF : (↥(B_R R.1) → Fin q) ≃ (↥R.1 → Fin q) :=
      { toFun := fun s ↦ s ∘ (e_R R).symm
        invFun := fun y ↦ y ∘ (e_R R)
        left_inv := fun s ↦ funext fun w ↦ by simp
        right_inv := fun y ↦ funext fun w ↦ by simp }
    let fR : (↥R.1 → Fin q) → ℝ :=
      uniformListColoringDist (G.induce (R.1 : Set (Fin n))) (fun w ↦ L_τ w.1)
    exact (Equiv.sum_comp eF fR).trans (sum_uniformListColoringDist hR_ne)
  refine ⟨νs, e_R, hνs_prob, fun _ _ ↦ rfl, fun σ ↦ ?_⟩
  have hΩτ_pos : 0 < Ω_τ.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
  have hpin_eq : pinMass μ B_uᶜ τ = (Ω_τ.card : ℝ) / (Ω_all.card : ℝ) := by
    have hite (x : Fin n → Fin q) : μ x = if x ∈ Ω_all then (Ω_all.card : ℝ)⁻¹ else 0 := by
      by_cases hx : x ∈ Ω_all
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]; exact uniformListColoringDist_of_mem hx
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]; exact uniformListColoringDist_of_notMem hx
    rw [pinMass_def, Finset.sum_congr rfl (fun x _ ↦ hite x), ← Finset.sum_filter]
    have hfeq : (Finset.univ.filter fun x : Fin n → Fin q ↦
        ∀ v : (B_uᶜ : Finset (Fin n)), x v.1 = τ v).filter (· ∈ Ω_all) = Ω_τ := by
      ext x; simp only [Ω_τ, Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
    rw [hfeq, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hΩ_all_pos : (0 : ℝ) < Ω_all.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x₀, (Finset.mem_filter.mp hx₀).1⟩)
  rw [restrictDist_apply', condSpinDist_apply_of' μ B_uᶜ τ (fun v ↦
    extendPin_notMem' B_u τ σ (Finset.mem_compl.mp v.2)), hpin_eq]
  have hext_iff : extendPin B_u τ σ ∈ Ω_all ↔
      ∀ R : ↥Comps, ((fun w : ↥(B_R R.1) ↦ σ w.1) ∘ (e_R R).symm) ∈ Ω_R R.1 := by
    have hext_eq_x (R : ↥Comps) :
        ((fun w : ↥(B_R R.1) ↦ σ w.1) ∘ (e_R R).symm) =
          fun w : ↥R.1 ↦ extendPin B_u τ σ w.1 := funext fun w ↦ by
      have hwB : w.1 ∈ B_u := (mem_filter_classical'.mp R.2).2.1 w.2
      exact (extendPin_mem' B_u τ σ hwB).symm
    simp_rw [hext_eq_x]
    constructor
    · intro hmem R
      have hm := mem_properListColorings.mp hmem
      refine mem_properListColorings.mpr ⟨fun w ↦ mem_effectiveList_iff.mpr ⟨Finset.mem_univ _,
        fun z hadj ↦ ?_⟩, fun a b hab ↦ hm.2 a.1 b.1 hab⟩
      rw [← extendPin_notMem' B_u τ σ (Finset.mem_compl.mp z.2)]
      exact (hm.2 w.1 z.1 hadj).symm
    · intro hR_mem
      refine mem_properListColorings.mpr ⟨fun _ ↦ Finset.mem_univ _, fun a b hab ↦ ?_⟩
      by_cases ha : a ∈ B_u <;> by_cases hb : b ∈ B_u
      · obtain ⟨R, hRC, haR⟩ := hComps_cover a ha
        have hRc : IsInducedComponent G B_u R := (mem_filter_classical'.mp hRC).2
        have hbR : b ∈ R := hRc.2.2.2 a haR b hb hab
        exact (mem_properListColorings.mp (hR_mem ⟨R, hRC⟩)).2 ⟨a, haR⟩ ⟨b, hbR⟩ hab
      · obtain ⟨R, hRC, haR⟩ := hComps_cover a ha
        have hmem := (mem_properListColorings.mp (hR_mem ⟨R, hRC⟩)).1 ⟨a, haR⟩
        rw [extendPin_notMem' B_u τ σ hb]
        exact ((mem_effectiveList_iff.mp hmem).2 ⟨b, Finset.mem_compl.mpr hb⟩ hab).symm
      · obtain ⟨R, hRC, hbR⟩ := hComps_cover b hb
        have hmem := (mem_properListColorings.mp (hR_mem ⟨R, hRC⟩)).1 ⟨b, hbR⟩
        rw [extendPin_notMem' B_u τ σ ha]
        exact (mem_effectiveList_iff.mp hmem).2 ⟨a, Finset.mem_compl.mpr ha⟩ hab.symm
      · rw [extendPin_notMem' B_u τ σ ha, extendPin_notMem' B_u τ σ hb,
          ← hx₀_pin ⟨a, Finset.mem_compl.mpr ha⟩, ← hx₀_pin ⟨b, Finset.mem_compl.mpr hb⟩]
        exact hx₀_prop.2 a b hab
  by_cases hmem : extendPin B_u τ σ ∈ Ω_all
  · dsimp only [μ]
    rw [uniformListColoringDist_of_mem hmem,
      show ((properListColorings G fun x ↦ Finset.univ).card : ℝ)⁻¹ =
        1 / (Ω_all.card : ℝ) from inv_eq_one_div _,
      div_div_div_cancel_right₀ hΩ_all_pos.ne', hΩτ_card, Nat.cast_prod,
      one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun R _ ↦ ?_
    dsimp only [νs]
    rw [uniformListColoringDist_of_mem (hext_iff.mp hmem R)]
  · dsimp only [μ]
    rw [uniformListColoringDist_of_notMem hmem, zero_div]
    have hnot_all : ¬ ∀ R : ↥Comps, ((fun w : ↥(B_R R.1) ↦ σ w.1) ∘ (e_R R).symm) ∈ Ω_R R.1 :=
      fun h ↦ hmem (hext_iff.mpr h)
    push Not at hnot_all
    obtain ⟨R₀, hR₀⟩ := hnot_all
    exact (Finset.prod_eq_zero (Finset.mem_univ R₀) (uniformListColoringDist_of_notMem hR₀)).symm

/-- **Single-block connectivity and relaxation-time bound (`prop:single-block-relaxation-time`)**:
assume `3 ≤ n`, `1 ≤ D`, `5 ≤ q`, `D + 2 ≤ q`, `0 ≤ K₁`, every component `R` of `G[bufS G D]` is
tree-or-unicyclic with `|R| ≤ K₁ * log n`, and `u ∈ bufU G D`. Then for every feasible outside
pinning `τ` on `(insert u (bufS G D))ᶜ`, the conditional distribution `condSpinDist μ B_uᶜ τ` has
single-site connected support, satisfies the Poincaré inequality with constant
`q ^ (2 * (1 + D * K₁) * log n + 1)` with respect to `withinBlockGen μ (insert u (bufS G D)) τ`,
and satisfies `discRelaxationTime ≤ q ^ (2 * (1 + D * K₁) * log n + 1)` (as well as
`0 < spinSpectralGap` whenever a non-constant observable exists). -/
theorem single_block_relaxation_time {n D q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn3 : 3 ≤ n) (hD : 1 ≤ D) (hq5 : 5 ≤ q) (hqD : D + 2 ≤ q) {K₁ : ℝ} (hK₁ : 0 ≤ K₁)
    (hcompTU : ∀ R : Finset (Fin n), IsInducedComponent G (bufS G D) R →
      ∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
        IsTreeOrUnicyclic (G.induce (R : Set (Fin n))))
    (hcomp_size : ∀ R : Finset (Fin n), IsInducedComponent G (bufS G D) R →
      (R.card : ℝ) ≤ K₁ * Real.log n)
    {u : Fin n} (hu : u ∈ bufU G D)
    {τ : (((insert u (bufS G D))ᶜ : Finset (Fin n)) : Finset (Fin n)) → Fin q}
    (hτ : 0 < pinMass
      (uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q))))
      (insert u (bufS G D))ᶜ τ) :
    let μ := uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))
    let B_u := insert u (bufS G D)
    let M : ℝ := (q : ℝ) ^ (2 * (1 + (D : ℝ) * K₁) * Real.log n + 1)
    HasSingleSiteConnectedSupport (condSpinDist μ B_uᶜ τ) ∧
      (∀ g : (Fin n → Fin q) → ℝ,
        spinVar (condSpinDist μ B_uᶜ τ) g ≤
          M * spinDirichletEnergy (condSpinDist μ B_uᶜ τ) (withinBlockGen μ B_u τ) g) ∧
      discRelaxationTime (condSpinDist μ B_uᶜ τ) (withinBlockGen μ B_u τ) ≤ M ∧
      ((∃ f : (Fin n → Fin q) → ℝ, 0 < spinVar (condSpinDist μ B_uᶜ τ) f) →
        0 < spinSpectralGap (condSpinDist μ B_uᶜ τ) (withinBlockGen μ B_u τ)) := by
  intro μ B_u M
  have hμ_prob : IsProbDist μ :=
    isProbDist_uniformListColoringDist_of_bufS_treeOrUnicyclic G (by omega) (by omega) hcompTU
  have hconn := single_block_hasSingleSiteConnectedSupport G hq5 hqD hcompTU u hτ
  have hpoin : ∀ g : (Fin n → Fin q) → ℝ,
      spinVar (condSpinDist μ B_uᶜ τ) g ≤
        M * spinDirichletEnergy (condSpinDist μ B_uᶜ τ) (withinBlockGen μ B_u τ) g := by
    intro g
    let Comps : Finset (Finset (Fin n)) :=
      @Finset.filter (Finset (Fin n)) (fun R ↦ IsInducedComponent G B_u R)
        (Classical.decPred _) Finset.univ
    let L_τ : Fin n → Finset (Fin q) := fun v ↦
      effectiveList G (fun _ ↦ Finset.univ) B_uᶜ τ v
    let B_R : Finset (Fin n) → Finset ↥B_u := fun R ↦ Finset.univ.filter fun w ↦ w.1 ∈ R
    obtain ⟨νs, e_R, hνs_prob, hνs_eq, hprod⟩ :=
      condSpinDist_block_prod_comps G hq5 hqD hcompTU u hτ
    let eC : Fin Comps.card ≃ ↥Comps :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe Comps)).symm
    let B_fin : Fin Comps.card → Finset ↥B_u := fun i ↦ B_R (eC i).1
    have hB_disj : Pairwise fun i j ↦ Disjoint (B_fin i) (B_fin j) := by
      intro i j hij
      have hne : (eC i).1 ≠ (eC j).1 := Subtype.coe_ne_coe.mpr (eC.injective.ne hij)
      have hR1 : IsInducedComponent G B_u (eC i).1 := (mem_filter_classical'.mp (eC i).2).2
      have hR2 : IsInducedComponent G B_u (eC j).1 := (mem_filter_classical'.mp (eC j).2).2
      have hdisj := isInducedComponent_pairwise_disjoint' G B_u hR1 hR2 hne
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hw1).2
        (Finset.mem_filter.mp hw2).2
    have hB_cov : Finset.univ.biUnion B_fin = Finset.univ := by
      ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      obtain ⟨R, hR, hwR⟩ := exists_isInducedComponent_mem G B_u w.2
      have hRC : R ∈ Comps := mem_filter_classical'.mpr ⟨Finset.mem_univ _, hR⟩
      exact ⟨eC.symm ⟨R, hRC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [eC] using hwR⟩⟩
    have hprod' : ∀ σ : ↥B_u → Fin q,
        restrictDist μ B_u τ σ = ∏ i : Fin Comps.card, νs (eC i) (fun w ↦ σ w.1) :=
      fun σ ↦ (hprod σ).trans (Fintype.prod_equiv eC _ _ (fun _ ↦ rfl)).symm
    have hpoin_i : ∀ (i : Fin Comps.card) (f_i : (↥(B_fin i) → Fin q) → ℝ),
        spinVar (νs (eC i)) f_i ≤
          M * ∑ w : ↥(B_fin i), condSpinVar (νs (eC i)) {w} f_i := fun i f_i ↦ by
      let R := eC i
      have hR_comp : IsInducedComponent G B_u R.1 := (mem_filter_classical'.mp R.2).2
      obtain ⟨hR_ne, hR_conn⟩ :=
        single_block_recoloringConnected_of_subset G hq5 hqD hcompTU u hR_comp.1 τ
      have hpi_eq : νs R = fun s ↦ uniformListColoringDist (G.induce (R.1 : Set (Fin n)))
          (fun z ↦ L_τ z.1) (s ∘ (e_R R).symm) := funext fun s ↦ hνs_eq R s
      have hpoin_R := uniformListColoringDist_poincare (G.induce (R.1 : Set (Fin n)))
        (fun z ↦ L_τ z.1) hR_ne hR_conn (fun y ↦ f_i (y ∘ e_R R))
      have hvar_eq : spinVar (νs R) f_i =
          spinVar (uniformListColoringDist (G.induce (R.1 : Set (Fin n))) (fun z ↦ L_τ z.1))
            (fun y ↦ f_i (y ∘ e_R R)) := by
        rw [hpi_eq]; exact spinVar_equiv (e_R R) _ f_i
      have hsum_eq :
          (∑ z : ↥R.1, condSpinVar (uniformListColoringDist (G.induce (R.1 : Set (Fin n)))
              (fun z ↦ L_τ z.1)) {z} (fun y ↦ f_i (y ∘ e_R R))) =
            ∑ w : ↥(B_fin i), condSpinVar (νs R) {w} f_i := by
        rw [← Equiv.sum_comp (e_R R)]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [hpi_eq]; exact (condSpinVar_equiv (e_R R) _ w f_i).symm
      have hcard_R_le : (R.1.card : ℝ) ≤ (1 + (D : ℝ) * K₁) * Real.log n :=
        single_block_component_card_le G hn3 hD hK₁ hcomp_size hu hR_comp
      have hΩ_card :
          (properListColorings (G.induce (R.1 : Set (Fin n))) (fun z ↦ L_τ z.1)).card ≤
            q ^ R.1.card := by
        have hsub : properListColorings (G.induce (R.1 : Set (Fin n))) (fun z ↦ L_τ z.1) ⊆
            Finset.univ := Finset.subset_univ _
        exact (Finset.card_le_card hsub).trans_eq (by simp)
      have hM_ge : (q : ℝ) * ((properListColorings (G.induce (R.1 : Set (Fin n)))
            (fun z ↦ L_τ z.1)).card : ℝ) ^ 2 ≤ M := by
        have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
        have hq_nn : (0 : ℝ) ≤ q := by positivity
        have h1 : (q : ℝ) * ((properListColorings (G.induce (R.1 : Set (Fin n)))
              (fun z ↦ L_τ z.1)).card : ℝ) ^ 2 ≤
            (q : ℝ) ^ (2 * R.1.card + 1) := by
          have hΩr : ((properListColorings (G.induce (R.1 : Set (Fin n)))
              (fun z ↦ L_τ z.1)).card : ℝ) ≤ (q : ℝ) ^ R.1.card := by exact_mod_cast hΩ_card
          calc (q : ℝ) * ((properListColorings (G.induce (R.1 : Set (Fin n)))
                (fun z ↦ L_τ z.1)).card : ℝ) ^ 2
              ≤ (q : ℝ) * ((q : ℝ) ^ R.1.card) ^ 2 := by gcongr
            _ = (q : ℝ) ^ (2 * R.1.card + 1) := by ring
        refine h1.trans ?_
        rw [← Real.rpow_natCast (q : ℝ) (2 * R.1.card + 1)]
        refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
        push_cast; linarith
      rw [hvar_eq, ← hsum_eq]
      refine hpoin_R.trans (mul_le_mul_of_nonneg_right hM_ge (Finset.sum_nonneg fun z _ ↦
        condSpinVar_nonneg (⟨uniformListColoringDist_nonneg _ _,
          sum_uniformListColoringDist hR_ne⟩) {z} _))
    have hvar_B := var_le_of_prod_poincare (isProbDist_restrictDist hμ_prob B_u hτ)
      B_fin hB_disj hB_cov (fun i ↦ νs (eC i)) (fun i ↦ hνs_prob (eC i)) hprod' hpoin_i
      (fun σ ↦ g (extendPin B_u τ σ))
    rw [spinVar_restrictDist] at hvar_B
    refine hvar_B.trans_eq (congrArg (M * ·) ?_)
    rw [spinDirichletEnergy_withinBlockGen hμ_prob B_u hτ g, ← Finset.sum_attach B_u]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [condSpinVar_restrictDist hμ_prob B_u hτ {w} g, Finset.map_singleton]; rfl
  have hM_nn : 0 ≤ M := by positivity
  refine ⟨hconn, hpoin, discRelaxationTime_le_of_poincare hM_nn hpoin, fun ⟨f₀, hf₀⟩ ↦ ?_⟩
  have hM_pos : 0 < M := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < q)) _
  have hgap : 1 / M ≤ spinSpectralGap (condSpinDist μ B_uᶜ τ) (withinBlockGen μ B_u τ) :=
    le_csInf ⟨_, f₀, hf₀, rfl⟩ fun _ ⟨f, hf, hr⟩ ↦
      hr ▸ (div_le_div_iff₀ hM_pos hf).mpr (by rw [one_mul, mul_comm]; exact hpoin f)
  exact lt_of_lt_of_le (div_pos one_pos hM_pos) hgap

end SingleBlockRelaxationTime

end Papers.arxiv_2610_25391
