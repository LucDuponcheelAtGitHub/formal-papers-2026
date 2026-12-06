module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Hilal Hama Karim, "Induced
   planar Turán numbers", arXiv:2604.25829, https://arxiv.org/abs/2604.25829. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25829.Defs
public import Papers.arxiv_2604_25829.Theta4Blocks
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation

import Papers.arxiv_2604_25829.Theta4CommonNeighbors
import Papers.arxiv_2604_25829.Theta4TwoFaceBlock
import Mathlib.Tactic.Linarith

/-!
# Classification and Discharging Bound for Triangular Blocks

Formalizes `Proposition \ref{tr-blocksinTheta4-free}` (`Proposition 2.3`, `main.tex:357-403`)
for $\Theta_4^{\mathrm{ind}}$-free planar graphs without assuming finiteness, `5 ≤ |V|`, or
`2`-vertex-connectivity (`triangularBlock_classification`), together with the core discharging
inequality `8 * f(B) - 5 * e(B) ≤ 0` (`main.tex:543`) for `2`-vertex-connected
$\Theta_4^{\mathrm{ind}}$-free planar graphs on `5 ≤ |V|` vertices
(`eight_mul_faceContribution_sub_five_mul_edgeCount_le_zero`).

## Main declarations

* `four_le_minimalPeriod_of_not_threeFace`, `card_dartFinset_eq_two_mul_edgeCount`,
  `faceContribution_le_of_ext`, `iso_of_subgraph_edges`.
* `triangularBlock_classification` (`Proposition 2.3`, `\label{tr-blocksinTheta4-free}`).
* `eight_mul_faceContribution_sub_five_mul_edgeCount_le_zero`.
-/

public section

open Equiv Equiv.Perm SimpleGraph TauCeti

namespace Papers.arxiv_2604_25829

section BlockClassification

variable {V : Type*} {G : SimpleGraph V}

/-- Any dart in a `2`-vertex-connected planar rotation system not lying on a `3`-face has face
cycle length at least `4`. -/
lemma four_le_minimalPeriod_of_not_threeFace [Finite V]
    (P : PlanarRotation G) (h2 : G.IsVertexConnected 2) {d : G.Dart}
    (hnot3 : (P.facePerm ^ 3) d ≠ d) :
    4 ≤ Function.minimalPeriod P.facePerm d := by
  have h3 := three_le_minimalPeriod_facePerm P h2 d
  by_contra hlt
  have hm3 : Function.minimalPeriod P.facePerm d = 3 := by omega
  have hfix : (P.facePerm ^ 3) d = d := by
    rw [← hm3]
    simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := P.facePerm) (x := d)
  exact hnot3 hfix

/-- Each triangular block has twice as many darts as edges. -/
lemma card_dartFinset_eq_two_mul_edgeCount [Finite V] (P : PlanarRotation G)
    (B : TriangularBlock P) :
    (TriangularBlock.dartFinset P B).card = 2 * TriangularBlock.edgeCount P B := by
  classical
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := fun d : G.Dart ↦ (⟨d.edge, d.edge_mem⟩ : G.edgeSet))
    (s := TriangularBlock.dartFinset P B) (t := TriangularBlock.edgeFinset P B)
    (fun d hd ↦ by simpa [TriangularBlock.ofDart_apply] using hd)
  rw [hsum, TriangularBlock.edgeCount_def, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rcases Sym2.exists.mp ⟨e.1, rfl⟩ with ⟨u, v, he_eq⟩
  have huv : G.Adj u v := G.mem_edgeSet.mp (he_eq ▸ e.2)
  let d₁ : G.Dart := ⟨(u, v), huv⟩
  let d₂ : G.Dart := ⟨(v, u), huv.symm⟩
  have he_sub1 : (⟨d₁.edge, d₁.edge_mem⟩ : G.edgeSet) = e := Subtype.ext he_eq.symm
  have he_sub2 : (⟨d₂.edge, d₂.edge_mem⟩ : G.edgeSet) = e :=
    Subtype.ext (Sym2.eq_swap.trans he_eq.symm)
  have hfiber : (TriangularBlock.dartFinset P B).filter
      (fun d : G.Dart ↦ (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = e) = {d₁, d₂} := by
    ext d
    simp only [Finset.mem_filter, mem_triangularBlock_dartFinset, Finset.mem_insert,
      Finset.mem_singleton]
    have hB : TriangularBlock.ofEdge P e = B := (mem_triangularBlock_edgeFinset P B e).mp he
    constructor
    · rintro ⟨_, hd⟩
      have hedge : d.edge = s(u, v) := (congrArg Subtype.val hd).trans he_eq
      rcases Sym2.eq_iff.mp hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (dart_eq_of_fst_snd h1 h2)
      · exact Or.inr (dart_eq_of_fst_snd h1 h2)
    · rintro (rfl | rfl)
      · exact ⟨by rw [TriangularBlock.ofDart_apply, he_sub1]; exact hB, he_sub1⟩
      · exact ⟨by rw [TriangularBlock.ofDart_apply, he_sub2]; exact hB, he_sub2⟩
  rw [hfiber, Finset.card_pair]
  intro h
  exact huv.ne (congrArg (fun d : G.Dart ↦ d.fst) h)

/-- Upper bound on `faceContribution P B` given a subset `ext` of non-`3`-face darts in `B`. -/
lemma faceContribution_le_of_ext [Finite V] (P : PlanarRotation G)
    (h2 : G.IsVertexConnected 2) (B : TriangularBlock P)
    (ext : Finset G.Dart) (hsub : ext ⊆ TriangularBlock.dartFinset P B)
    (hnot3 : ∀ d ∈ ext, (P.facePerm ^ 3) d ≠ d) :
    TriangularBlock.faceContribution P B ≤
      ((2 * TriangularBlock.edgeCount P B - ext.card : ℕ) : ℚ) * (1 / 3 : ℚ) +
        (ext.card : ℚ) * (1 / 4 : ℚ) := by
  classical
  rw [TriangularBlock.faceContribution_def, ← Finset.sum_sdiff hsub]
  have h1 : ∑ d ∈ ext, (1 : ℚ) / (Function.minimalPeriod P.facePerm d : ℚ) ≤
      (ext.card : ℚ) * (1 / 4 : ℚ) := by
    calc ∑ d ∈ ext, (1 : ℚ) / (Function.minimalPeriod P.facePerm d : ℚ)
        ≤ ∑ _d ∈ ext, (1 / 4 : ℚ) := Finset.sum_le_sum fun d hd ↦ by
          have h4 : (4 : ℚ) ≤ (Function.minimalPeriod P.facePerm d : ℚ) := by
            exact_mod_cast four_le_minimalPeriod_of_not_threeFace P h2 (hnot3 d hd)
          exact one_div_le_one_div_of_le (by norm_num) h4
      _ = (ext.card : ℚ) * (1 / 4 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2_sum : ∑ d ∈ TriangularBlock.dartFinset P B \ ext,
      (1 : ℚ) / (Function.minimalPeriod P.facePerm d : ℚ) ≤
      ((2 * TriangularBlock.edgeCount P B - ext.card : ℕ) : ℚ) * (1 / 3 : ℚ) := by
    calc ∑ d ∈ TriangularBlock.dartFinset P B \ ext,
          (1 : ℚ) / (Function.minimalPeriod P.facePerm d : ℚ)
        ≤ ∑ _d ∈ TriangularBlock.dartFinset P B \ ext, (1 / 3 : ℚ) :=
          Finset.sum_le_sum fun d _ ↦ by
            have h3 : (3 : ℚ) ≤ (Function.minimalPeriod P.facePerm d : ℚ) := by
              exact_mod_cast three_le_minimalPeriod_facePerm P h2 d
            exact one_div_le_one_div_of_le (by norm_num) h3
      _ = ((TriangularBlock.dartFinset P B \ ext).card : ℚ) * (1 / 3 : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((2 * TriangularBlock.edgeCount P B - ext.card : ℕ) : ℚ) * (1 / 3 : ℚ) := by
          rw [Finset.card_sdiff_of_subset hsub, card_dartFinset_eq_two_mul_edgeCount]
  linarith

/-- Graph isomorphism from a subgraph `H` to a model graph `K` induced by a bijection onto
`H.verts`. -/
lemma iso_of_subgraph_edges {G : SimpleGraph V} {H : G.Subgraph} {W : Type*}
    {K : SimpleGraph W} (f : W → V) (hinj : Function.Injective f)
    (hverts : ∀ v : V, v ∈ H.verts ↔ ∃ i : W, f i = v)
    (hadj : ∀ i j : W, H.Adj (f i) (f j) ↔ K.Adj i j) :
    Nonempty (H.coe ≃g K) := by
  refine ⟨{ toFun := fun ⟨v, hv⟩ ↦ (hverts v |>.mp hv).choose
            invFun := fun i ↦ ⟨f i, (hverts (f i)).mpr ⟨i, rfl⟩⟩
            left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext ((hverts v |>.mp hv).choose_spec)
            right_inv := fun i ↦
              hinj ((hverts (f i) |>.mp ((hverts (f i)).mpr ⟨i, rfl⟩)).choose_spec)
            map_rel_iff' := fun {a b} ↦ ?_ }⟩
  change K.Adj ((hverts a.1 |>.mp a.2).choose) ((hverts b.1 |>.mp b.2).choose) ↔ H.Adj a.1 b.1
  have ha := (hverts a.1 |>.mp a.2).choose_spec
  have hb := (hverts b.1 |>.mp b.2).choose_spec
  rw [← hadj, ha, hb]

private lemma block_trichotomy (P : PlanarRotation G) (B : TriangularBlock P) :
    (∃ duv : G.Dart, TriangularBlock.ofDart P duv = B ∧
      (P.facePerm ^ 3) duv ≠ duv ∧ (P.facePerm ^ 3) duv.symm ≠ duv.symm) ∨
    (∃ d₀ : G.Dart, TriangularBlock.ofDart P d₀ = B ∧ (P.facePerm ^ 3) d₀ = d₀ ∧
      ¬ ((P.facePerm ^ 3) d₀.symm = d₀.symm ∨
         (P.facePerm ^ 3) (P.facePerm d₀).symm = (P.facePerm d₀).symm ∨
         (P.facePerm ^ 3) ((P.facePerm ^ 2) d₀).symm = ((P.facePerm ^ 2) d₀).symm)) ∨
    (∃ d_star : G.Dart, TriangularBlock.ofDart P d_star = B ∧
      (P.facePerm ^ 3) d_star = d_star ∧
      (P.facePerm ^ 3) (P.facePerm d_star).symm = (P.facePerm d_star).symm) := by
  obtain ⟨e₀, he₀⟩ := triangularBlock_ofEdge_surjective P B
  rcases Sym2.exists.mp ⟨e₀.1, rfl⟩ with ⟨u, v, he₀_eq⟩
  let duv : G.Dart := ⟨(u, v), G.mem_edgeSet.mp (he₀_eq ▸ e₀.2)⟩
  have hduv_B : TriangularBlock.ofDart P duv = B := by
    rw [TriangularBlock.ofDart_apply, show (⟨duv.edge, duv.edge_mem⟩ : G.edgeSet) = e₀ from
      Subtype.ext he₀_eq.symm]
    exact he₀
  by_cases hface : (P.facePerm ^ 3) duv = duv ∨ (P.facePerm ^ 3) duv.symm = duv.symm
  · have ⟨d₀, hd₀_B, hT1⟩ : ∃ d₀ : G.Dart,
        TriangularBlock.ofDart P d₀ = B ∧ (P.facePerm ^ 3) d₀ = d₀ := by
      rcases hface with h | h
      · exact ⟨duv, hduv_B, h⟩
      · exact ⟨duv.symm, by rw [triangularBlock_ofDart_symm]; exact hduv_B, h⟩
    by_cases hopp : (P.facePerm ^ 3) d₀.symm = d₀.symm ∨
        (P.facePerm ^ 3) (P.facePerm d₀).symm = (P.facePerm d₀).symm ∨
        (P.facePerm ^ 3) ((P.facePerm ^ 2) d₀).symm = ((P.facePerm ^ 2) d₀).symm
    · right; right
      let d01 := P.facePerm d₀; let d02 := (P.facePerm ^ 2) d₀
      have hT01 : (P.facePerm ^ 3) d01 = d01 := by
        change (P.facePerm ^ 3) (P.facePerm d₀) = P.facePerm d₀
        rw [← Perm.mul_apply, ← pow_succ, pow_succ', Perm.mul_apply, hT1]
      have hT02 : (P.facePerm ^ 3) d02 = d02 := by
        change (P.facePerm ^ 3) ((P.facePerm ^ 2) d₀) = (P.facePerm ^ 2) d₀
        rw [← Perm.mul_apply, ← pow_add, show 3 + 2 = 2 + 3 from rfl, pow_add, Perm.mul_apply,
          hT1]
      rcases hopp with h | h | h
      · refine ⟨d02, ?_, hT02, ?_⟩
        · rw [← hd₀_B, TriangularBlock.ofDart_apply, TriangularBlock.ofDart_apply,
            triangularBlock_ofEdge_eq_iff]
          exact (Relation.EqvGen.rel _ _
            (threeFaceEdgeAdj_of_threeFace_dart P hT1 ⟨2, by norm_cast⟩)).symm
        · have hst := threeFace_step P hT1; rwa [show P.facePerm d02 = d₀ from hst.2.2.2.1]
      · exact ⟨d₀, hd₀_B, hT1, h⟩
      · refine ⟨d01, ?_, hT01, h⟩
        rw [← hd₀_B, TriangularBlock.ofDart_apply, TriangularBlock.ofDart_apply,
          triangularBlock_ofEdge_eq_iff]
        exact (Relation.EqvGen.rel _ _
          (threeFaceEdgeAdj_of_threeFace_dart P hT1 ⟨1, by rw [zpow_one]⟩)).symm
    · exact Or.inr (Or.inl ⟨d₀, hd₀_B, hT1, hopp⟩)
  · push Not at hface
    exact Or.inl ⟨duv, hduv_B, hface.1, hface.2⟩

private lemma k2_edges_of_no_threeFace (P : PlanarRotation G) {B : TriangularBlock P}
    {duv : G.Dart} (hd : TriangularBlock.ofDart P duv = B)
    (hno3 : (P.facePerm ^ 3) duv ≠ duv ∧ (P.facePerm ^ 3) duv.symm ≠ duv.symm) :
    ∀ e : G.edgeSet, TriangularBlock.ofEdge P e = B ↔ e = ⟨duv.edge, duv.edge_mem⟩ := by
  let e₀ : G.edgeSet := ⟨duv.edge, duv.edge_mem⟩
  have hclosed : ∀ e : G.edgeSet, Relation.EqvGen (ThreeFaceEdgeAdj P) e₀ e → e = e₀ := by
    have hstep : ∀ {e₁ e₂ : G.edgeSet}, ThreeFaceEdgeAdj P e₁ e₂ → e₁ = e₀ → False := by
      intro e₁ e₂ hadj he1
      obtain ⟨d₁, _, hd₁e, _, h3₁, _⟩ := (threeFaceEdgeAdj_iff P _ _).mp hadj
      have hd₁_eq : d₁.edge = s(duv.fst, duv.snd) := hd₁e.trans (congrArg Subtype.val he1)
      rcases Sym2.eq_iff.mp hd₁_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hno3.1 ((dart_eq_of_fst_snd (d₂ := duv) h1 h2) ▸ h3₁)
      · exact hno3.2 ((dart_eq_of_fst_snd (d₂ := duv.symm) h1 h2) ▸ h3₁)
    have heqv_iff : ∀ {e₁ e₂ : G.edgeSet}, Relation.EqvGen (ThreeFaceEdgeAdj P) e₁ e₂ →
        (e₁ = e₀ ↔ e₂ = e₀) := by
      intro e₁ e₂ hr; induction hr with
      | rel _ _ h =>
        exact ⟨fun h1 ↦ (hstep h h1).elim, fun h2 ↦ (hstep (threeFaceEdgeAdj_symm P h) h2).elim⟩
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    intro e hr; exact (heqv_iff hr).mp rfl
  intro e
  refine ⟨fun he ↦ hclosed e ((triangularBlock_ofEdge_eq_iff P e₀ e).mp ?_), ?_⟩
  · rw [← TriangularBlock.ofDart_apply, hd, he]
  · rintro rfl; rw [← TriangularBlock.ofDart_apply]; exact hd

private lemma k2_classification_of_dart (P : PlanarRotation G) {B : TriangularBlock P}
    (duv : G.Dart)
    (hone : ∀ e : G.edgeSet, TriangularBlock.ofEdge P e = B ↔ e = ⟨duv.edge, duv.edge_mem⟩) :
    Nat.card (TriangularBlock.toSubgraph P B).verts ≤ 4 ∧
      Nonempty ((TriangularBlock.toSubgraph P B).coe ≃g (⊤ : SimpleGraph (Fin 2))) := by
  set u := duv.fst; set v := duv.snd; have huv : G.Adj u v := duv.adj
  have hverts : ∀ w : V, w ∈ (TriangularBlock.toSubgraph P B).verts ↔
      ∃ i : Fin 2, (![u, v] : Fin 2 → V) i = w := by
    intro w; simp only [TriangularBlock.mem_toSubgraph_verts]
    constructor
    · rintro ⟨z, hz, heqz⟩
      have hw : w ∈ s(w, z) := Sym2.mem_mk_left w z
      have heq : s(w, z) = s(u, v) := congrArg Subtype.val ((hone ⟨s(w, z), hz⟩).mp heqz)
      rw [heq, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨v, huv, (hone _).mpr rfl⟩
      · exact ⟨u, huv.symm, (hone _).mpr (Subtype.ext Sym2.eq_swap)⟩
  have hfinj : Function.Injective (![u, v] : Fin 2 → V) := by
    intro i j hij; fin_cases i <;> fin_cases j
    · rfl
    · exact (huv.ne hij).elim
    · exact (huv.ne hij.symm).elim
    · rfl
  have hcard_v : Nat.card (TriangularBlock.toSubgraph P B).verts ≤ 4 := by
    have hset : (TriangularBlock.toSubgraph P B).verts = Set.range (![u, v] : Fin 2 → V) := by
      ext w; exact hverts w
    rw [hset, Nat.card_coe_set_eq, Set.ncard_range_of_injective hfinj, Nat.card_fin]; decide
  refine ⟨hcard_v, iso_of_subgraph_edges ![u, v] hfinj hverts fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp only [TriangularBlock.toSubgraph_adj,
    top_adj, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact ⟨fun h ↦ (G.loopless.irrefl _ h.1).elim, fun h ↦ (h rfl).elim⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨huv, (hone _).mpr rfl⟩⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨huv.symm, (hone _).mpr (Subtype.ext Sym2.eq_swap)⟩⟩
  · exact ⟨fun h ↦ (G.loopless.irrefl _ h.1).elim, fun h ↦ (h rfl).elim⟩

private lemma threeFace_edges_mem_block (P : PlanarRotation G) {B : TriangularBlock P}
    {d₀ : G.Dart} (hd₀_B : TriangularBlock.ofDart P d₀ = B) (hT1 : (P.facePerm ^ 3) d₀ = d₀) :
    ∀ e : G.edgeSet,
      (e.1 = s(d₀.fst, d₀.snd) ∨ e.1 = s(d₀.snd, (P.facePerm d₀).fst) ∨
        e.1 = s((P.facePerm d₀).fst, d₀.fst)) →
      TriangularBlock.ofEdge P e = B := by
  have hst := threeFace_step P hT1
  let d01 := P.facePerm d₀
  let d02 := (P.facePerm ^ 2) d₀
  intro e he
  rw [← hd₀_B, TriangularBlock.ofDart_apply, triangularBlock_ofEdge_eq_iff]
  rcases he with h | h | h
  · have : e = ⟨d₀.edge, d₀.edge_mem⟩ := Subtype.ext (by rw [h]; rfl)
    rw [this]; exact Relation.EqvGen.refl _
  · have : e = ⟨d02.edge, d02.edge_mem⟩ := Subtype.ext (by
      change e.1 = s(d02.fst, d02.snd); rw [h, hst.2.2.1, hst.2.1])
    rw [this]
    exact (Relation.EqvGen.rel _ _
      (threeFaceEdgeAdj_of_threeFace_dart P hT1 ⟨2, by norm_cast⟩)).symm
  · have : e = ⟨d01.edge, d01.edge_mem⟩ := Subtype.ext (by
      change e.1 = s(d01.fst, d01.snd); rw [h, hst.1])
    rw [this]
    exact (Relation.EqvGen.rel _ _
      (threeFaceEdgeAdj_of_threeFace_dart P hT1 ⟨1, by rw [zpow_one]⟩)).symm

private lemma k3_edges_of_no_opp_threeFace (P : PlanarRotation G) {B : TriangularBlock P}
    {d₀ : G.Dart} (hd₀_B : TriangularBlock.ofDart P d₀ = B) (hT1 : (P.facePerm ^ 3) d₀ = d₀)
    (hopp : ¬ ((P.facePerm ^ 3) d₀.symm = d₀.symm ∨
      (P.facePerm ^ 3) (P.facePerm d₀).symm = (P.facePerm d₀).symm ∨
      (P.facePerm ^ 3) ((P.facePerm ^ 2) d₀).symm = ((P.facePerm ^ 2) d₀).symm)) :
    let a := d₀.fst; let b := d₀.snd; let c := (P.facePerm d₀).fst
    ∀ e : G.edgeSet, TriangularBlock.ofEdge P e = B ↔
      e.1 = s(a, b) ∨ e.1 = s(b, c) ∨ e.1 = s(c, a) := by
  push Not at hopp
  let d01 := P.facePerm d₀; let d02 := (P.facePerm ^ 2) d₀
  have hst := threeFace_step P hT1
  set a := d₀.fst; set b := d₀.snd; set c := d01.fst
  have hclosed : ∀ e : G.edgeSet,
      Relation.EqvGen (ThreeFaceEdgeAdj P) ⟨d₀.edge, d₀.edge_mem⟩ e →
      e.1 = s(a, b) ∨ e.1 = s(b, c) ∨ e.1 = s(c, a) := by
    have hstep : ∀ {e₁ e₂ : G.edgeSet}, ThreeFaceEdgeAdj P e₁ e₂ →
        (e₁.1 = s(a, b) ∨ e₁.1 = s(b, c) ∨ e₁.1 = s(c, a)) →
        (e₂.1 = s(a, b) ∨ e₂.1 = s(b, c) ∨ e₂.1 = s(c, a)) := by
      intro e₁ e₂ hadj he1
      obtain ⟨d₁, d₂, hd₁e, hd₂e, h3₁, hcyc⟩ := (threeFaceEdgeAdj_iff P _ _).mp hadj
      have hd₁_in : d₁ = d₀ ∨ d₁ = d01 ∨ d₁ = d02 := by
        rw [← hd₁e] at he1
        rcases he1 with h | h | h
        · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (dart_eq_of_fst_snd h1 h2)
          · exact absurd ((dart_eq_of_fst_snd h1 h2 : d₁ = d₀.symm) ▸ h3₁) hopp.1
        · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr (dart_eq_of_fst_snd (h1.trans hst.2.2.1.symm)
              (h2.trans hst.2.1.symm)))
          · exact absurd ((dart_eq_of_fst_snd
              (h1.trans hst.2.1.symm) (h2.trans hst.2.2.1.symm) : d₁ = d02.symm) ▸ h3₁) hopp.2.2
        · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl (dart_eq_of_fst_snd h1 (h2.trans hst.1.symm)))
          · exact absurd ((dart_eq_of_fst_snd
              (h1.trans hst.1.symm) h2 : d₁ = d01.symm) ▸ h3₁) hopp.2.1
      have hsame0 : P.facePerm.SameCycle d₀ d₁ := by
        rcases hd₁_in with rfl | rfl | rfl
        · exact Perm.SameCycle.refl _ _
        · exact ⟨1, by rw [zpow_one]⟩
        · exact ⟨2, by norm_cast⟩
      rw [← hd₂e]
      rcases (sameCycle_threeFace_iff P hT1 d₂).mp (hsame0.trans hcyc) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (by change s(d01.fst, d01.snd) = s(c, a); rw [hst.1]))
      · exact Or.inr (Or.inl (by
          change s(d02.fst, d02.snd) = s(b, c); rw [hst.2.2.1, hst.2.1]))
    have heqv_iff : ∀ {e₁ e₂ : G.edgeSet}, Relation.EqvGen (ThreeFaceEdgeAdj P) e₁ e₂ →
        ((e₁.1 = s(a, b) ∨ e₁.1 = s(b, c) ∨ e₁.1 = s(c, a)) ↔
         (e₂.1 = s(a, b) ∨ e₂.1 = s(b, c) ∨ e₂.1 = s(c, a))) := by
      intro e₁ e₂ heqv
      induction heqv with
      | rel _ _ h => exact ⟨hstep h, hstep (threeFaceEdgeAdj_symm P h)⟩
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    intro e heqv; exact (heqv_iff heqv).mp (Or.inl rfl)
  refine fun e ↦ ⟨fun he ↦ hclosed e ?_, threeFace_edges_mem_block P hd₀_B hT1 e⟩
  rw [← triangularBlock_ofEdge_eq_iff, ← TriangularBlock.ofDart_apply, hd₀_B, he]

private lemma k3_classification_of_threeFace (P : PlanarRotation G) {B : TriangularBlock P}
    {d₀ : G.Dart} (hT1 : (P.facePerm ^ 3) d₀ = d₀)
    (hthree : ∀ e : G.edgeSet, TriangularBlock.ofEdge P e = B ↔
      e.1 = s(d₀.fst, d₀.snd) ∨ e.1 = s(d₀.snd, (P.facePerm d₀).fst) ∨
        e.1 = s((P.facePerm d₀).fst, d₀.fst)) :
    Nat.card (TriangularBlock.toSubgraph P B).verts ≤ 4 ∧
      Nonempty ((TriangularBlock.toSubgraph P B).coe ≃g (⊤ : SimpleGraph (Fin 3))) := by
  have hst := threeFace_step P hT1
  set a := d₀.fst; set b := d₀.snd; set c := (P.facePerm d₀).fst
  have hab : G.Adj a b := d₀.adj
  have hca : G.Adj c a := by have h := (P.facePerm d₀).adj; rwa [hst.1] at h
  have hbc : G.Adj b c := by
    have h := ((P.facePerm ^ 2) d₀).adj; rwa [hst.2.2.1, hst.2.1] at h
  have hne_ab : a ≠ b := hab.ne; have hne_ac : a ≠ c := hca.ne.symm; have hne_bc : b ≠ c := hbc.ne
  have hverts : ∀ w : V, w ∈ (TriangularBlock.toSubgraph P B).verts ↔
      ∃ i : Fin 3, (![a, b, c] : Fin 3 → V) i = w := by
    intro w; simp only [TriangularBlock.mem_toSubgraph_verts]
    constructor
    · rintro ⟨z, hz, heqz⟩
      rcases (hthree ⟨s(w, z), hz⟩).mp heqz with h | h | h
      all_goals
        have hw : w ∈ s(w, z) := Sym2.mem_mk_left w z
        dsimp only at h; rw [h, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨b, hab, (hthree ⟨s(a, b), hab⟩).mpr (Or.inl rfl)⟩
      · exact ⟨c, hbc, (hthree ⟨s(b, c), hbc⟩).mpr (Or.inr (Or.inl rfl))⟩
      · exact ⟨a, hca, (hthree ⟨s(c, a), hca⟩).mpr (Or.inr (Or.inr rfl))⟩
  have hfinj : Function.Injective (![a, b, c] : Fin 3 → V) := by
    intro i j hij; fin_cases i <;> fin_cases j
    all_goals first
      | rfl | exact (hne_ab hij).elim | exact (hne_ac hij).elim
      | exact (hne_ab hij.symm).elim | exact (hne_bc hij).elim
      | exact (hne_ac hij.symm).elim | exact (hne_bc hij.symm).elim
  have hcard_v : Nat.card (TriangularBlock.toSubgraph P B).verts ≤ 4 := by
    have hset : (TriangularBlock.toSubgraph P B).verts = Set.range (![a, b, c] : Fin 3 → V) := by
      ext w; exact hverts w
    rw [hset, Nat.card_coe_set_eq, Set.ncard_range_of_injective hfinj, Nat.card_fin]; decide
  refine ⟨hcard_v, iso_of_subgraph_edges ![a, b, c] hfinj hverts fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp only [TriangularBlock.toSubgraph_adj,
    top_adj, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  all_goals first
    | exact ⟨fun h ↦ (G.loopless.irrefl _ h.1).elim, fun h ↦ (h rfl).elim⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hab, (hthree _).mpr (Or.inl rfl)⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hab.symm, (hthree _).mpr (Or.inl Sym2.eq_swap)⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦
        ⟨hca.symm, (hthree _).mpr (Or.inr (Or.inr Sym2.eq_swap))⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hca, (hthree _).mpr (Or.inr (Or.inr rfl))⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hbc, (hthree _).mpr (Or.inr (Or.inl rfl))⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦
        ⟨hbc.symm, (hthree _).mpr (Or.inr (Or.inl Sym2.eq_swap))⟩⟩

private lemma closed_block_edges_subset (P : PlanarRotation G) {S : Set V}
    (hclosed : ∀ u ∈ S, ∀ w : V, G.Adj u w → w ∈ S)
    {e₀ : G.edgeSet} (he₀ : ∀ v ∈ e₀.1, v ∈ S) :
    ∀ e : G.edgeSet, Relation.EqvGen (ThreeFaceEdgeAdj P) e₀ e → ∀ v ∈ e.1, v ∈ S := by
  have hstep : ∀ {e₁ e₂ : G.edgeSet}, ThreeFaceEdgeAdj P e₁ e₂ →
      (∀ v ∈ e₁.1, v ∈ S) → (∀ v ∈ e₂.1, v ∈ S) := by
    intro e₁ e₂ hadj hS1
    obtain ⟨d₁, d₂, hd₁e, hd₂e, h3, hcyc⟩ := (threeFaceEdgeAdj_iff P _ _).mp hadj
    have hd₁_fst : d₁.fst ∈ S := hS1 _ (hd₁e ▸ Sym2.mem_mk_left d₁.fst d₁.snd)
    have hd₁_snd : d₁.snd ∈ S := hS1 _ (hd₁e ▸ Sym2.mem_mk_right d₁.fst d₁.snd)
    have hthird : (P.facePerm d₁).fst ∈ S := by
      have ha : G.Adj d₁.fst (P.facePerm d₁).fst := by
        have h := (P.facePerm d₁).adj.symm; rwa [P.facePerm_snd d₁] at h
      exact hclosed d₁.fst hd₁_fst (P.facePerm d₁).fst ha
    intro v hv
    have hmem : ∀ w ∈ d₂.edge, w ∈ S := by
      rcases (sameCycle_threeFace_iff P h3 d₂).mp hcyc with rfl | rfl | rfl
      · exact fun w hw ↦ hS1 w (hd₁e ▸ hw)
      · have hst := threeFace_step P h3
        intro w hw; simp only [Dart.edge, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl <;> [exact hthird; exact hst.1 ▸ hd₁_fst]
      · have hst := threeFace_step P h3
        intro w hw; simp only [Dart.edge, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl <;> [exact hst.2.2.1 ▸ hd₁_snd; exact hst.2.1 ▸ hthird]
    exact hmem v (hd₂e ▸ hv)
  have heqv_iff : ∀ {e₁ e₂ : G.edgeSet}, Relation.EqvGen (ThreeFaceEdgeAdj P) e₁ e₂ →
      ((∀ v ∈ e₁.1, v ∈ S) ↔ (∀ v ∈ e₂.1, v ∈ S)) := by
    intro e₁ e₂ heqv
    induction heqv with
    | rel _ _ h => exact ⟨hstep h, hstep (threeFaceEdgeAdj_symm P h)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  intro e heqv; exact (heqv_iff heqv).mp he₀

private lemma k3_edges_of_twoFaces_eq_bd (P : PlanarRotation G) {B : TriangularBlock P}
    {d_star : G.Dart} (hd_star_B : TriangularBlock.ofDart P d_star = B)
    (hT1 : (P.facePerm ^ 3) d_star = d_star)
    (hT2 : (P.facePerm ^ 3) (P.facePerm d_star).symm = (P.facePerm d_star).symm)
    (hbd_eq : d_star.snd = (P.facePerm (P.facePerm d_star).symm).fst) :
    let a := d_star.fst; let b := d_star.snd; let c := (P.facePerm d_star).fst
    ∀ e : G.edgeSet, TriangularBlock.ofEdge P e = B ↔
      e.1 = s(a, b) ∨ e.1 = s(b, c) ∨ e.1 = s(c, a) := by
  set a := d_star.fst; set b := d_star.snd; set d01 := P.facePerm d_star; set c := d01.fst
  set d02 := (P.facePerm ^ 2) d_star; set d1 := d01.symm
  set d11 := P.facePerm d1; set d12 := (P.facePerm ^ 2) d1
  have hst1 := threeFace_step P hT1; have hst2 := threeFace_step P hT2
  have hd1_fst : d1.fst = a := hst1.1; have hd1_snd : d1.snd = c := rfl
  have ha_cl : ∀ w : V, G.Adj a w → w = b ∨ w = c := fun w hw ↦ by
    have h11_symm : d11.symm = d_star := dart_eq_of_fst_snd (hst2.1.trans hd1_fst) hbd_eq.symm
    have h := adj_subset_pair_of_rot_twoCycle P hd1_fst.symm hst1.2.2.2.2.1
      (h11_symm ▸ hst2.2.2.2.2.1) hw
    rwa [hd1_snd] at h
  have hc_cl : ∀ w : V, G.Adj c w → w = a ∨ w = b := fun w hw ↦ by
    have h02_symm : d02.symm = d12 := dart_eq_of_fst_snd
      (hst1.2.1.trans (hst2.2.2.1.trans hd1_snd).symm)
      (hst1.2.2.1.trans (hbd_eq.trans hst2.2.1.symm))
    have hrot1 : P.rot d01 = d12 := by
      have h : P.rot d01 = d02.symm := hst1.2.2.2.2.2.1
      rwa [h02_symm] at h
    have hrot2 : P.rot d12 = d01 := by
      have h : P.rot d12 = d1.symm := hst2.2.2.2.2.2.2
      rwa [Dart.symm_symm] at h
    have h := adj_subset_pair_of_rot_twoCycle P (hst2.2.2.1.trans hd1_snd).symm hrot1 hrot2 hw
    rw [show d01.snd = a from hst1.1, show d12.snd = d11.fst from hst2.2.1, ← hbd_eq] at h
    exact h
  have hb_cl : ∀ w : V, G.Adj b w → w = c ∨ w = a := fun w hw ↦ by
    have hd11_eq : d11 = d_star.symm := dart_eq_of_fst_snd hbd_eq.symm (hst2.1.trans hd1_fst)
    have hd12_symm : d12.symm = d02 := dart_eq_of_fst_snd
      (hst2.2.1.trans (hbd_eq.symm.trans hst1.2.2.1.symm))
      ((hst2.2.2.1.trans hd1_snd).trans hst1.2.1.symm)
    have hrot2 : P.rot d_star.symm = d02 := by
      have h : P.rot d11 = d12.symm := hst2.2.2.2.2.2.1; rwa [hd11_eq, hd12_symm] at h
    have hw' : G.Adj d02.fst w := by
      change G.Adj d_star.snd w at hw; exact hst1.2.2.1.symm ▸ hw
    have h := adj_subset_pair_of_rot_twoCycle P hst1.2.2.1 hst1.2.2.2.2.2.2 hrot2 hw'
    change w = d02.snd ∨ w = d_star.fst at h; rwa [hst1.2.1] at h
  have hclosed : ∀ u ∈ ({a, b, c} : Set V), ∀ w : V, G.Adj u w → w ∈ ({a, b, c} : Set V) := by
    intro u hu w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
    rcases hu with rfl | rfl | rfl
    · rcases ha_cl w hw with rfl | rfl <;> simp
    · rcases hb_cl w hw with rfl | rfl <;> simp
    · rcases hc_cl w hw with rfl | rfl <;> simp
  have he0_in : ∀ v ∈ (⟨d_star.edge, d_star.edge_mem⟩ : G.edgeSet).1,
      v ∈ ({a, b, c} : Set V) := fun v hv ↦ by
    simp only [Dart.edge, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
  dsimp only; intro e
  refine ⟨fun he ↦ ?_, threeFace_edges_mem_block P hd_star_B hT1 e⟩
  have he' : TriangularBlock.ofEdge P ⟨d_star.edge, d_star.edge_mem⟩ =
      TriangularBlock.ofEdge P e := by rw [← TriangularBlock.ofDart_apply, hd_star_B, he]
  have hev := closed_block_edges_subset P hclosed he0_in e
    ((triangularBlock_ofEdge_eq_iff P _ _).mp he')
  rcases Sym2.exists.mp ⟨e.1, rfl⟩ with ⟨u, v, he_eq⟩
  have hu := hev u (he_eq ▸ Sym2.mem_mk_left u v)
  have hv := hev v (he_eq ▸ Sym2.mem_mk_right u v)
  have huv : u ≠ v := (G.mem_edgeSet.mp (he_eq ▸ e.2)).ne
  rw [he_eq]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  all_goals first
    | exact (huv rfl).elim | exact Or.inl rfl | exact Or.inl Sym2.eq_swap
    | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap)
    | exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inr Sym2.eq_swap)

private lemma four_vertex_block_verts (P : PlanarRotation G) {B : TriangularBlock P}
    {a b c d : V} (hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hB_ab : TriangularBlock.ofEdge P ⟨s(a, b), hab⟩ = B)
    (hB_bc : TriangularBlock.ofEdge P ⟨s(b, c), hbc⟩ = B)
    (hB_cd : TriangularBlock.ofEdge P ⟨s(c, d), hcd⟩ = B)
    (hall : ∀ e : G.edgeSet, TriangularBlock.ofEdge P e = B →
      e.1 = s(a, b) ∨ e.1 = s(b, c) ∨ e.1 = s(c, d) ∨ e.1 = s(d, a) ∨
        e.1 = s(a, c) ∨ e.1 = s(b, d)) :
    (∀ w : V, w ∈ (TriangularBlock.toSubgraph P B).verts ↔
        ∃ i : Fin 4, (![a, b, c, d] : Fin 4 → V) i = w) ∧
      Function.Injective (![a, b, c, d] : Fin 4 → V) ∧
      Nat.card (TriangularBlock.toSubgraph P B).verts ≤ 4 := by
  have ⟨hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne⟩ := hne
  have hverts : ∀ w : V, w ∈ (TriangularBlock.toSubgraph P B).verts ↔
      ∃ i : Fin 4, (![a, b, c, d] : Fin 4 → V) i = w := by
    intro w; simp only [TriangularBlock.mem_toSubgraph_verts]
    constructor
    · rintro ⟨z, hz, heqz⟩
      rcases hall ⟨s(w, z), hz⟩ heqz with h | h | h | h | h | h
      all_goals
        have hw : w ∈ s(w, z) := Sym2.mem_mk_left w z
        dsimp only at h; rw [h, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
      all_goals first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨b, hab, hB_ab⟩
      · exact ⟨a, hab.symm, (congrArg (TriangularBlock.ofEdge P)
          (Subtype.ext Sym2.eq_swap)).trans hB_ab⟩
      · exact ⟨b, hbc.symm, (congrArg (TriangularBlock.ofEdge P)
          (Subtype.ext Sym2.eq_swap)).trans hB_bc⟩
      · exact ⟨c, hcd.symm, (congrArg (TriangularBlock.ofEdge P)
          (Subtype.ext Sym2.eq_swap)).trans hB_cd⟩
  have hfinj : Function.Injective (![a, b, c, d] : Fin 4 → V) := by
    intro i j hij; fin_cases i <;> fin_cases j
    all_goals first
      | rfl | exact (hab_ne hij).elim | exact (hac_ne hij).elim
      | exact (had_ne hij).elim | exact (hab_ne hij.symm).elim
      | exact (hbc_ne hij).elim | exact (hbd_ne hij).elim
      | exact (hac_ne hij.symm).elim | exact (hbc_ne hij.symm).elim
      | exact (hcd_ne hij).elim | exact (had_ne hij.symm).elim
      | exact (hbd_ne hij.symm).elim | exact (hcd_ne hij.symm).elim
  have hcard_v : Nat.card (TriangularBlock.toSubgraph P B).verts ≤ 4 := by
    have hset : (TriangularBlock.toSubgraph P B).verts =
        Set.range (![a, b, c, d] : Fin 4 → V) := by ext w; exact hverts w
    rw [hset, Nat.card_coe_set_eq, Set.ncard_range_of_injective hfinj, Nat.card_fin]
  exact ⟨hverts, hfinj, hcard_v⟩

private lemma thetaFour_classification_of_edges_eq (P : PlanarRotation G) {B : TriangularBlock P}
    {a b c d : V} (hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) (hac : G.Adj a c)
    (hfive : ∀ e : G.edgeSet, TriangularBlock.ofEdge P e = B ↔
      e.1 = s(a, b) ∨ e.1 = s(b, c) ∨ e.1 = s(c, d) ∨ e.1 = s(d, a) ∨ e.1 = s(a, c)) :
    Nat.card (TriangularBlock.toSubgraph P B).verts ≤ 4 ∧
      Nonempty ((TriangularBlock.toSubgraph P B).coe ≃g thetaFourGraph) := by
  have ⟨hab_ne, _, had_ne, hbc_ne, hbd_ne, hcd_ne⟩ := hne
  have ⟨hverts, hfinj, hcard_v⟩ := four_vertex_block_verts P hne hab hbc hcd
    ((hfive _).mpr (Or.inl rfl)) ((hfive _).mpr (Or.inr (Or.inl rfl)))
    ((hfive _).mpr (Or.inr (Or.inr (Or.inl rfl))))
    fun e he ↦ by rcases (hfive e).mp he with h | h | h | h | h <;> tauto
  have hbd_not : ∀ h : G.Adj b d, TriangularBlock.ofEdge P ⟨s(b, d), h⟩ ≠ B := fun h hb ↦ by
    have hmem := (hfive ⟨s(b, d), h⟩).mp hb
    simp only [Sym2.eq_iff] at hmem
    rcases hmem with (⟨h1, _⟩ | ⟨_, h2⟩) | (⟨_, h2⟩ | ⟨h1, _⟩) |
        (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact hab_ne h1.symm
    · exact had_ne h2.symm
    · exact hcd_ne h2.symm
    · exact hbc_ne h1
    · exact hbc_ne h1
    · exact hbd_ne h1
    · exact hbd_ne h1
    · exact hab_ne h1.symm
    · exact hab_ne h1.symm
    · exact hbc_ne h1
  refine ⟨hcard_v, iso_of_subgraph_edges ![a, b, c, d] hfinj hverts fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp only [TriangularBlock.toSubgraph_adj,
    thetaFourGraph_adj, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  all_goals first
    | exact ⟨fun h ↦ (G.loopless.irrefl _ h.1).elim, fun h ↦ (h.1 rfl).elim⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hab, (hfive _).mpr (Or.inl rfl)⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hab.symm, (hfive _).mpr (Or.inl Sym2.eq_swap)⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦
        ⟨hac, (hfive _).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦
        ⟨hac.symm, (hfive _).mpr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦
        ⟨hda.symm, (hfive _).mpr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦
        ⟨hda, (hfive _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hbc, (hfive _).mpr (Or.inr (Or.inl rfl))⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hbc.symm, (hfive _).mpr (Or.inr (Or.inl Sym2.eq_swap))⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hcd, (hfive _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦
        ⟨hcd.symm, (hfive _).mpr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))⟩⟩
    | exact ⟨fun h ↦ (hbd_not h.1 h.2).elim, fun h ↦ (h.2 rfl).elim⟩
    | exact ⟨fun h ↦ (hbd_not h.1.symm ((congrArg (TriangularBlock.ofEdge P)
        (Subtype.ext Sym2.eq_swap)).trans h.2)).elim, fun h ↦ (h.2 Sym2.eq_swap).elim⟩

private lemma k4_classification_of_edges_eq (P : PlanarRotation G) {B : TriangularBlock P}
    {a b c d : V} (hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hda : G.Adj d a) (hac : G.Adj a c) (hbd : G.Adj b d)
    (hsix : ∀ e : G.edgeSet, TriangularBlock.ofEdge P e = B ↔
      e.1 = s(a, b) ∨ e.1 = s(b, c) ∨ e.1 = s(c, d) ∨ e.1 = s(d, a) ∨
        e.1 = s(a, c) ∨ e.1 = s(b, d)) :
    Nat.card (TriangularBlock.toSubgraph P B).verts ≤ 4 ∧
      Nonempty ((TriangularBlock.toSubgraph P B).coe ≃g (⊤ : SimpleGraph (Fin 4))) := by
  have ⟨hverts, hfinj, hcard_v⟩ := four_vertex_block_verts P hne hab hbc hcd
    ((hsix _).mpr (Or.inl rfl)) ((hsix _).mpr (Or.inr (Or.inl rfl)))
    ((hsix _).mpr (Or.inr (Or.inr (Or.inl rfl)))) fun e he ↦ (hsix e).mp he
  refine ⟨hcard_v, iso_of_subgraph_edges ![a, b, c, d] hfinj hverts fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp only [TriangularBlock.toSubgraph_adj,
    top_adj, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  all_goals first
    | exact ⟨fun h ↦ (G.loopless.irrefl _ h.1).elim, fun h ↦ (h rfl).elim⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hab, (hsix _).mpr (Or.inl rfl)⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hab.symm, (hsix _).mpr (Or.inl Sym2.eq_swap)⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦
        ⟨hac, (hsix _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦
        ⟨hac.symm, (hsix _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))))⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦
        ⟨hda.symm, (hsix _).mpr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦
        ⟨hda, (hsix _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hbc, (hsix _).mpr (Or.inr (Or.inl rfl))⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hbc.symm, (hsix _).mpr (Or.inr (Or.inl Sym2.eq_swap))⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦
        ⟨hbd, (hsix _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦
        ⟨hbd.symm, (hsix _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))))⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hcd, (hsix _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦
        ⟨hcd.symm, (hsix _).mpr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))⟩⟩

private lemma twoFaces_classification_ne_bd (hpl : G.IsTopologicallyPlanar)
    (hfree : G.IsInducedSubgraphFree thetaFourGraph) (P : PlanarRotation G)
    {B : TriangularBlock P} {d_star : G.Dart}
    (hd_star_B : TriangularBlock.ofDart P d_star = B)
    (hT1 : (P.facePerm ^ 3) d_star = d_star)
    (hT2 : (P.facePerm ^ 3) (P.facePerm d_star).symm = (P.facePerm d_star).symm)
    (hne_bd : d_star.snd ≠ (P.facePerm (P.facePerm d_star).symm).fst) :
    Nat.card (TriangularBlock.toSubgraph P B).verts ≤ 4 ∧
      (Nonempty ((TriangularBlock.toSubgraph P B).coe ≃g thetaFourGraph) ∨
       Nonempty ((TriangularBlock.toSubgraph P B).coe ≃g (⊤ : SimpleGraph (Fin 4)))) := by
  classical
  set a := d_star.fst; set b := d_star.snd; set d01 := P.facePerm d_star
  set c := d01.fst; set d1 := d01.symm; set d11 := P.facePerm d1; set d := d11.fst
  have hst1 := threeFace_step P hT1; have hst2 := threeFace_step P hT2
  have hab : G.Adj a b := d_star.adj
  have hca : G.Adj c a := by have h := d01.adj; rw [show d01.snd = a from hst1.1] at h; exact h
  have hbc : G.Adj b c := by
    have h := ((P.facePerm ^ 2) d_star).adj
    rwa [show ((P.facePerm ^ 2) d_star).fst = b from hst1.2.2.1,
      show ((P.facePerm ^ 2) d_star).snd = c from hst1.2.1] at h
  have hac : G.Adj a c := hca.symm
  have hd1_fst : d1.fst = a := hst1.1; have hd1_snd : d1.snd = c := rfl
  have hda : G.Adj d a := by
    have h := d11.adj; rwa [show d11.snd = a from hst2.1.trans hd1_fst] at h
  have hcd : G.Adj c d := by
    have h := ((P.facePerm ^ 2) d1).adj
    rwa [show ((P.facePerm ^ 2) d1).fst = c from hst2.2.2.1.trans hd1_snd,
      show ((P.facePerm ^ 2) d1).snd = d from hst2.2.1] at h
  have hbd : G.Adj b d :=
    commonNeighbors_isClique_of_isInducedSubgraphFree_thetaFour hfree hac
      ((mem_commonNeighbors G).mpr ⟨hab, hbc.symm⟩)
      ((mem_commonNeighbors G).mpr ⟨hda.symm, hcd⟩) hne_bd
  have hScard : ({a, b, c, d} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne, hda.ne.symm]),
      Finset.card_insert_of_notMem (by simp [hbc.ne, hne_bd]), Finset.card_pair hcd.ne]
  have hScl : G.IsClique (({a, b, c, d} : Finset V) : Set V) := fun u hu v hv huv ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    all_goals first
      | exact (huv rfl).elim | exact hab | exact hac | exact hda.symm
      | exact hab.symm | exact hbc | exact hbd | exact hac.symm | exact hbc.symm
      | exact hcd | exact hda | exact hbd.symm | exact hcd.symm
  have he0_in_S :
      ∀ v ∈ (⟨d_star.edge, d_star.edge_mem⟩ : G.edgeSet).1, v ∈ ({a, b, c, d} : Finset V) := by
    intro v hv; simp only [Dart.edge, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_insert_self a _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
  have hall_in_S : ∀ e : G.edgeSet, TriangularBlock.ofEdge P e = B →
      e.1 = s(a, b) ∨ e.1 = s(b, c) ∨ e.1 = s(c, d) ∨ e.1 = s(d, a) ∨
        e.1 = s(a, c) ∨ e.1 = s(b, d) := fun e he ↦ by
    have he' : TriangularBlock.ofEdge P ⟨d_star.edge, d_star.edge_mem⟩ =
        TriangularBlock.ofEdge P e := by rw [← TriangularBlock.ofDart_apply, hd_star_B, he]
    have hev := fourClique_block_edges_subset P hpl hfree hScard hScl he0_in_S e
      ((triangularBlock_ofEdge_eq_iff P _ _).mp he')
    rcases Sym2.exists.mp ⟨e.1, rfl⟩ with ⟨u, v, he_eq⟩
    have hu := hev u (he_eq ▸ Sym2.mem_mk_left u v)
    have hv := hev v (he_eq ▸ Sym2.mem_mk_right u v)
    have huv : u ≠ v := (G.mem_edgeSet.mp (he_eq ▸ e.2)).ne
    rw [he_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    all_goals first
      | exact (huv rfl).elim | exact Or.inl rfl | exact Or.inl Sym2.eq_swap
      | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap)
      | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
  have hfive_in_B : ∀ e : G.edgeSet,
      (e.1 = s(a, b) ∨ e.1 = s(b, c) ∨ e.1 = s(c, d) ∨ e.1 = s(d, a) ∨ e.1 = s(a, c)) →
      TriangularBlock.ofEdge P e = B := fun e he ↦ by
    have hac_B : TriangularBlock.ofDart P d1 = B := by
      have hd1_e : (⟨d1.edge, d1.edge_mem⟩ : G.edgeSet) = ⟨d01.edge, d01.edge_mem⟩ :=
        Subtype.ext d01.edge_symm
      rw [← hd_star_B, TriangularBlock.ofDart_apply, TriangularBlock.ofDart_apply, hd1_e,
        triangularBlock_ofEdge_eq_iff]
      exact (Relation.EqvGen.rel _ _
        (threeFaceEdgeAdj_of_threeFace_dart P hT1 (x := d01) ⟨1, by rw [zpow_one]⟩)).symm
    rcases he with h | h | h | h | h
    · exact threeFace_edges_mem_block P hd_star_B hT1 e (Or.inl h)
    · exact threeFace_edges_mem_block P hd_star_B hT1 e (Or.inr (Or.inl h))
    · exact threeFace_edges_mem_block P hac_B hT2 e
        (Or.inr (Or.inl (by rw [hd1_snd, show d11.fst = d from rfl]; exact h)))
    · exact threeFace_edges_mem_block P hac_B hT2 e
        (Or.inr (Or.inr (by rw [hd1_fst, show d11.fst = d from rfl]; exact h)))
    · exact threeFace_edges_mem_block P hac_B hT2 e (Or.inl (by rw [hd1_fst, hd1_snd]; exact h))
  have hne_all : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d :=
    ⟨hab.ne, hac.ne, hda.ne.symm, hbc.ne, hne_bd, hcd.ne⟩
  by_cases hbd_B : TriangularBlock.ofEdge P ⟨s(b, d), hbd⟩ = B
  · have hsix : ∀ e : G.edgeSet, TriangularBlock.ofEdge P e = B ↔
        e.1 = s(a, b) ∨ e.1 = s(b, c) ∨ e.1 = s(c, d) ∨ e.1 = s(d, a) ∨
          e.1 = s(a, c) ∨ e.1 = s(b, d) := fun e ↦ ⟨hall_in_S e, fun he ↦ by
      rcases he with h | h | h | h | h | h
      · exact hfive_in_B e (Or.inl h)
      · exact hfive_in_B e (Or.inr (Or.inl h))
      · exact hfive_in_B e (Or.inr (Or.inr (Or.inl h)))
      · exact hfive_in_B e (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact hfive_in_B e (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · exact (Subtype.ext h : e = ⟨s(b, d), hbd⟩).symm ▸ hbd_B⟩
    have hk4 := k4_classification_of_edges_eq P hne_all hab hbc hcd hda hac hbd hsix
    exact ⟨hk4.1, Or.inr hk4.2⟩
  · have hfive : ∀ e : G.edgeSet, TriangularBlock.ofEdge P e = B ↔
        e.1 = s(a, b) ∨ e.1 = s(b, c) ∨ e.1 = s(c, d) ∨ e.1 = s(d, a) ∨ e.1 = s(a, c) :=
      fun e ↦ ⟨fun he ↦ by
        rcases hall_in_S e he with h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · exact absurd ((Subtype.ext h : e = ⟨s(b, d), hbd⟩) ▸ he) hbd_B, hfive_in_B e⟩
    have hth4 := thetaFour_classification_of_edges_eq P hne_all hab hbc hcd hda hac hfive
    exact ⟨hth4.1, Or.inl hth4.2⟩

/-- **Proposition 2.3 (`\label{tr-blocksinTheta4-free}`)**: in any
$\Theta_4^{\mathrm{ind}}$-free planar graph (without assuming finiteness, `5 ≤ |V|`, or
`2`-connectivity), every triangular block has at most `4` vertices and is isomorphic to `K_2`,
`K_3`, `thetaFourGraph`, or `K_4`. -/
theorem triangularBlock_classification
    (hpl : G.IsTopologicallyPlanar) (hfree : G.IsInducedSubgraphFree thetaFourGraph)
    (P : PlanarRotation G) (B : TriangularBlock P) :
    Nat.card (TriangularBlock.toSubgraph P B).verts ≤ 4 ∧
      (Nonempty ((TriangularBlock.toSubgraph P B).coe ≃g (⊤ : SimpleGraph (Fin 2))) ∨
       Nonempty ((TriangularBlock.toSubgraph P B).coe ≃g (⊤ : SimpleGraph (Fin 3))) ∨
       Nonempty ((TriangularBlock.toSubgraph P B).coe ≃g thetaFourGraph) ∨
       Nonempty ((TriangularBlock.toSubgraph P B).coe ≃g (⊤ : SimpleGraph (Fin 4)))) := by
  classical
  rcases block_trichotomy P B with ⟨duv, hd, hno3⟩ | ⟨d₀, hd₀_B, hT1, hopp⟩ |
      ⟨d_star, hd_star_B, hT1s, hT2s⟩
  · have hk2 := k2_classification_of_dart P duv (k2_edges_of_no_threeFace P hd hno3)
    exact ⟨hk2.1, Or.inl hk2.2⟩
  · have hk3 := k3_classification_of_threeFace P hT1
      (k3_edges_of_no_opp_threeFace P hd₀_B hT1 hopp)
    exact ⟨hk3.1, Or.inr (Or.inl hk3.2)⟩
  · by_cases hbd_eq : d_star.snd = (P.facePerm (P.facePerm d_star).symm).fst
    · have hk3 := k3_classification_of_threeFace P hT1s
        (k3_edges_of_twoFaces_eq_bd P hd_star_B hT1s hT2s hbd_eq)
      exact ⟨hk3.1, Or.inr (Or.inl hk3.2)⟩
    · obtain ⟨hcard, h4⟩ :=
        twoFaces_classification_ne_bd hpl hfree P hd_star_B hT1s hT2s hbd_eq
      rcases h4 with hth4 | hk4
      · exact ⟨hcard, Or.inr (Or.inr (Or.inl hth4))⟩
      · exact ⟨hcard, Or.inr (Or.inr (Or.inr hk4))⟩

private lemma triangularBlock_structure [Finite V]
    (hV : 5 ≤ Nat.card V) (h2 : G.IsVertexConnected 2)
    (hpl : G.IsTopologicallyPlanar) (hfree : G.IsInducedSubgraphFree thetaFourGraph)
    (P : PlanarRotation G) (B : TriangularBlock P) :
    8 * TriangularBlock.faceContribution P B - 5 * (TriangularBlock.edgeCount P B : ℚ) ≤ 0 := by
  classical
  have : Finite G.Dart := finite_dart G
  rcases block_trichotomy P B with ⟨duv, hd, hno3⟩ | ⟨d₀, hd₀_B, hT1, hopp⟩ |
      ⟨d_star, hd_star_B, hT1s, hT2s⟩
  · have hone := k2_edges_of_no_threeFace P hd hno3
    have hedge_card : TriangularBlock.edgeCount P B = 1 := by
      rw [TriangularBlock.edgeCount_def]
      have heq : TriangularBlock.edgeFinset P B = {⟨duv.edge, duv.edge_mem⟩} := by
        ext e; simp [hone e]
      rw [heq, Finset.card_singleton]
    let ext2 : Finset G.Dart := {duv, duv.symm}
    have hext2_card : ext2.card = 2 := Finset.card_pair duv.symm_ne.symm
    have hbound := faceContribution_le_of_ext P h2 B ext2
      (fun x hx ↦ by
        simp only [ext2, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rwa [mem_triangularBlock_dartFinset]
        · rwa [mem_triangularBlock_dartFinset, triangularBlock_ofDart_symm])
      (fun x hx ↦ by
        simp only [ext2, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> [exact hno3.1; exact hno3.2])
    rw [hedge_card, hext2_card] at hbound; rw [hedge_card]; norm_num at hbound ⊢; linarith
  · have hthree := k3_edges_of_no_opp_threeFace P hd₀_B hT1 hopp
    push Not at hopp
    let d01 := P.facePerm d₀; let d02 := (P.facePerm ^ 2) d₀
    have hst := threeFace_step P hT1
    set a := d₀.fst; set b := d₀.snd; set c := d01.fst
    have hab : G.Adj a b := d₀.adj
    have hca : G.Adj c a := by have h := d01.adj; rw [show d01.snd = a from hst.1] at h; exact h
    have hbc : G.Adj b c := by
      have h := d02.adj
      rw [show d02.fst = b from hst.2.2.1, show d02.snd = c from hst.2.1] at h
      exact h
    have hedge_card : TriangularBlock.edgeCount P B = 3 := by
      rw [TriangularBlock.edgeCount_def]
      have heq : TriangularBlock.edgeFinset P B =
          {⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(c, a), hca⟩} := by
        ext e; simp only [mem_triangularBlock_edgeFinset, Finset.mem_insert,
          Finset.mem_singleton, Subtype.ext_iff]; exact hthree e
      rw [heq]; repeat rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Sym2.eq_iff]
        grind)]
      rw [Finset.card_singleton]
    let ext3 : Finset G.Dart := {d₀.symm, d01.symm, d02.symm}
    have hext3_card : ext3.card = 3 := by
      have h12 : d₀.symm ≠ d01.symm := fun h ↦
        hab.ne (by have hf := congrArg (fun d : G.Dart ↦ d.fst) h
                   change b = d01.snd at hf; rw [hst.1] at hf; exact hf.symm)
      have h13 : d₀.symm ≠ d02.symm := fun h ↦
        hbc.ne (by have hf := congrArg (fun d : G.Dart ↦ d.fst) h
                   change b = d02.snd at hf; rwa [hst.2.1] at hf)
      have h23 : d01.symm ≠ d02.symm := fun h ↦
        hca.ne.symm (by have hf := congrArg (fun d : G.Dart ↦ d.fst) h
                        change d01.snd = d02.snd at hf; rwa [hst.1, hst.2.1] at hf)
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    have hbound := faceContribution_le_of_ext P h2 B ext3
      (fun x hx ↦ by
        simp only [ext3, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · rw [mem_triangularBlock_dartFinset, triangularBlock_ofDart_symm,
            TriangularBlock.ofDart_apply]; exact (hthree _).mpr (Or.inl rfl)
        · rw [mem_triangularBlock_dartFinset, triangularBlock_ofDart_symm,
            TriangularBlock.ofDart_apply]
          exact (hthree _).mpr (Or.inr (Or.inr (by
            change s(d01.fst, d01.snd) = s(c, a); rw [hst.1])))
        · rw [mem_triangularBlock_dartFinset, triangularBlock_ofDart_symm,
            TriangularBlock.ofDart_apply]
          exact (hthree _).mpr (Or.inr (Or.inl (by
            change s(d02.fst, d02.snd) = s(b, c); rw [hst.2.2.1, hst.2.1]))))
      (fun x hx ↦ by
        simp only [ext3, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> [exact hopp.1; exact hopp.2.1; exact hopp.2.2])
    rw [hedge_card, hext3_card] at hbound; rw [hedge_card]; norm_num at hbound ⊢; linarith
  · have hcls := twoFaces_shared_edge_classification hV h2 hpl hfree P d_star hT1s hT2s
    dsimp only at hcls
    obtain ⟨hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne,
      hab, hbc, hcd, hda, hac, hbd, hcases⟩ := hcls
    set a := d_star.fst; set b := d_star.snd
    set c := (P.facePerm d_star).fst; set d := (P.facePerm (P.facePerm d_star).symm).fst
    rcases hcases with ⟨hfive, hext4⟩ | ⟨hsix, ext, hext3, hext_prop⟩
    · rw [hd_star_B] at hfive
      have hedge_card : TriangularBlock.edgeCount P B = 5 := by
        rw [TriangularBlock.edgeCount_def]
        have heq : TriangularBlock.edgeFinset P B =
            {⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(c, d), hcd⟩,
              ⟨s(d, a), hda⟩, ⟨s(a, c), hac⟩} := by
          ext e; simp only [mem_triangularBlock_edgeFinset, Finset.mem_insert,
            Finset.mem_singleton, Subtype.ext_iff]; exact hfive e
        rw [heq]; repeat rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Sym2.eq_iff]
          grind)]
        rw [Finset.card_singleton]
      let ext4 : Finset G.Dart :=
        {⟨(b, a), hab.symm⟩, ⟨(c, b), hbc.symm⟩, ⟨(a, d), hda.symm⟩, ⟨(d, c), hcd.symm⟩}
      have hext4_card : ext4.card = 4 := by
        dsimp [ext4]; repeat rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, Dart.ext_iff, Prod.ext_iff]
          grind)]
        rw [Finset.card_singleton]
      have hbound := faceContribution_le_of_ext P h2 B ext4
        (fun x hx ↦ by
          simp only [ext4, Finset.mem_insert, Finset.mem_singleton] at hx
          rw [mem_triangularBlock_dartFinset, TriangularBlock.ofDart_apply]
          rcases hx with rfl | rfl | rfl | rfl
          · exact (hfive _).mpr (Or.inl Sym2.eq_swap)
          · exact (hfive _).mpr (Or.inr (Or.inl Sym2.eq_swap))
          · exact (hfive _).mpr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
          · exact (hfive _).mpr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
        (fun x hx ↦ by
          simp only [ext4, Finset.mem_insert, Finset.mem_singleton] at hx; apply hext4
          rcases hx with rfl | rfl | rfl | rfl
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      rw [hedge_card, hext4_card] at hbound; rw [hedge_card]; norm_num at hbound ⊢; linarith
    · rw [hd_star_B] at hsix hext_prop
      have hedge_card : TriangularBlock.edgeCount P B = 6 := by
        rw [TriangularBlock.edgeCount_def]
        have heq : TriangularBlock.edgeFinset P B =
            {⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(c, d), hcd⟩,
              ⟨s(d, a), hda⟩, ⟨s(a, c), hac⟩, ⟨s(b, d), hbd⟩} := by
          ext e; simp only [mem_triangularBlock_edgeFinset, Finset.mem_insert,
            Finset.mem_singleton, Subtype.ext_iff]; exact hsix e
        rw [heq]; repeat rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Sym2.eq_iff]
          grind)]
        rw [Finset.card_singleton]
      have hbound := faceContribution_le_of_ext P h2 B ext
        (fun x hx ↦ (mem_triangularBlock_dartFinset P B x).mpr (hext_prop x hx).1)
        (fun x hx ↦ (hext_prop x hx).2)
      rw [hedge_card, hext3] at hbound; rw [hedge_card]; norm_num at hbound ⊢; linarith

/-- Core discharging inequality (`main.tex:543`): for every triangular block `B` in a
`2`-vertex-connected $\Theta_4^{\mathrm{ind}}$-free planar graph on `5 ≤ |V|` vertices,
`8 * f(B) - 5 * e(B) ≤ 0`. -/
theorem eight_mul_faceContribution_sub_five_mul_edgeCount_le_zero [Finite V]
    (hV : 5 ≤ Nat.card V) (h2 : G.IsVertexConnected 2)
    (hpl : G.IsTopologicallyPlanar) (hfree : G.IsInducedSubgraphFree thetaFourGraph)
    (P : PlanarRotation G) (B : TriangularBlock P) :
    8 * TriangularBlock.faceContribution P B - 5 * (TriangularBlock.edgeCount P B : ℚ) ≤ 0 :=
  triangularBlock_structure hV h2 hpl hfree P B

end BlockClassification

end Papers.arxiv_2604_25829
