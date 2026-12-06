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
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation

import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
import PaperLib.Combinatorics.PlanarExtremal.Outerplanar
import PaperLib.Combinatorics.StructuralDecomposition.CombinatorialWagner
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Triangulation 3-Connectivity, Rotation Systems, and Degree-4/5 Neighbor Cycles

Formalizes the supporting degree and neighborhood-cycle properties of finite topologically planar
triangulations (`4 ≤ Nat.card V` and `G.edgeSet.ncard = 3 * Nat.card V - 6`) used in Section 4
(`main.tex:978-982`) of `arXiv:2604.25829` under standard Lean axioms:

* `isVertexConnected_three_of_ncard_edgeSet_eq`: 3-vertex-connectivity of triangulations.
* `triangulation_three_le_degree`: minimum degree at least `3`.
* `exists_planarRotation_triangular_of_triangulation`,
  `exists_cyclic_neighbors_of_triangularRotation`: triangular `PlanarRotation` and cyclic neighbor
  enumerations.
* `exists_degFour_cycle_missing_diag`, `exists_degFive_cycle_missing_diags`: cyclic neighborhood
  structure with missing diagonals around degree-4 and degree-5 vertices.
* `triangulation_exists_deg_le_four_of_le_eleven`, `triangulation_exists_deg_le_five`: degree
  bounds for triangulations.

## Source correspondence

Corresponds to `main.tex` (arXiv:2604.25829, Section 4):
* Lines 978–982 (triangulation degree $\le 4$ for $n \le 11$, minimum degree $\ge 3$,
  $3$-connectivity, cyclic neighbor cycles around degree-$4$ and degree-$5$ vertices):
  `isVertexConnected_three_of_ncard_edgeSet_eq`, `triangulation_three_le_degree`,
  `exists_planarRotation_triangular_of_triangulation`,
  `exists_cyclic_neighbors_of_triangularRotation`, `exists_degFour_cycle_missing_diag`,
  `exists_degFive_cycle_missing_diags`, `triangulation_exists_deg_le_four_of_le_eleven`,
  `triangulation_exists_deg_le_five`.

## Formalization notes

None.
-/

public section

open Equiv Equiv.Perm SimpleGraph TauCeti

namespace Papers.arxiv_2604_25829

section TriangulationStructure

private lemma ncard_edgeSet_eq_of_iso {U₁ U₂ : Type*} {G₁ : SimpleGraph U₁}
    {G₂ : SimpleGraph U₂} (e : G₁ ≃g G₂) : G₁.edgeSet.ncard = G₂.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e.mapEdgeSet

/-- Any finite topologically planar triangulation (`4 ≤ Nat.card V` and
`G.edgeSet.ncard = 3 * Nat.card V - 6`) is `3`-vertex-connected. -/
theorem isVertexConnected_three_of_ncard_edgeSet_eq {V : Type*} [Finite V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (hV : 4 ≤ Nat.card V)
    (hedge : G.edgeSet.ncard = 3 * Nat.card V - 6) :
    G.IsVertexConnected 3 := by
  cases nonempty_fintype V
  have hmax : G.IsMaximalPlanarGraph :=
    IsMaximalPlanarGraph.of_isTopologicallyPlanar (by omega) hpl (by omega)
  exact hmax.isVertexConnected_three (by rwa [← Nat.card_eq_fintype_card])

/-- Every vertex in a finite topologically planar triangulation (`4 ≤ Nat.card V`) has degree at
least `3`. -/
theorem triangulation_three_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar) (hV : 4 ≤ Nat.card V)
    (hedge : G.edgeSet.ncard = 3 * Nat.card V - 6) (u : V) :
    3 ≤ G.degree u := by
  have hmax : G.IsMaximalPlanarGraph :=
    IsMaximalPlanarGraph.of_isTopologicallyPlanar (by omega) hpl (by omega)
  exact hmax.three_le_degree (by rwa [← Nat.card_eq_fintype_card]) u

/-- Every finite topologically planar triangulation (`4 ≤ Nat.card V` and
`G.edgeSet.ncard = 3 * Nat.card V - 6`) admits a triangular `PlanarRotation` where every face
cycle has minimal period `3`. -/
theorem exists_planarRotation_triangular_of_triangulation {V : Type*} [Finite V]
    {G : SimpleGraph V} (hpl : G.IsTopologicallyPlanar) (hV : 4 ≤ Nat.card V)
    (hedge : G.edgeSet.ncard = 3 * Nat.card V - 6) :
    ∃ P : G.PlanarRotation, ∀ d : G.Dart, Function.minimalPeriod P.facePerm d = 3 := by
  cases nonempty_fintype V
  classical
  have h3 : G.IsVertexConnected 3 := isVertexConnected_three_of_ncard_edgeSet_eq hpl hV hedge
  have h2 : G.IsVertexConnected 2 := h3.anti (by decide)
  have hW : G.IsWagnerPlanar := (isTopologicallyPlanar_iff_isWagnerPlanar G).mp hpl
  obtain ⟨P⟩ := hW.hasPlanarRotation_of_isVertexConnected_two h2
  have hdeg3 : ∀ v : V, 3 ≤ G.degree v := triangulation_three_le_degree hpl hV hedge
  have hnoiso : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦ by
    have hpos : 0 < (G.neighborFinset v).card := by
      rw [card_neighborFinset_eq_degree]; have := hdeg3 v; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (G.mem_neighborFinset v w).mp hw⟩
  have htwo_nbr : ∀ v : V, ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.Adj v w₂ := fun v ↦ by
    have hlt : 1 < (G.neighborFinset v).card := by
      rw [card_neighborFinset_eq_degree]; have := hdeg3 v; omega
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp hlt
    exact ⟨w₁, w₂, hne, (G.mem_neighborFinset v w₁).mp hw₁, (G.mem_neighborFinset v w₂).mp hw₂⟩
  have hmin3 : ∀ d : G.Dart, 3 ≤ Function.minimalPeriod P.facePerm d := by
    intro d
    set m := Function.minimalPeriod P.facePerm d
    have hpos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts
      (P.facePerm.injective.mem_periodicPts d)
    have hfix : (P.facePerm ^ m) d = d := by
      simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := P.facePerm) (x := d)
    by_contra hlt
    push Not at hlt
    have hm : m = 1 ∨ m = 2 := by omega
    rcases hm with hm | hm
    · rw [hm] at hfix
      simp only [pow_one, PlanarRotation.facePerm_apply] at hfix
      have h1 : (P.rot d).snd = d.fst := by
        have := congrArg (fun x : G.Dart ↦ x.fst) hfix; simpa using this
      have hadj := (P.rot d).adj
      rw [P.fst_rot d, h1] at hadj
      exact G.loopless.irrefl d.fst hadj
    · rw [hm] at hfix
      simp only [pow_two, Perm.mul_apply, PlanarRotation.facePerm_apply] at hfix
      have hrot2 : P.rot (P.rot d).symm = d.symm := by
        have := congrArg Dart.symm hfix; simpa using this
      have hfst_eq : (P.rot d).snd = d.snd := by
        have h1 := congrArg (fun x : G.Dart ↦ x.fst) hrot2
        rw [P.fst_rot] at h1
        simpa using h1
      have hrotd : P.rot d = d := by
        apply Dart.ext; apply Prod.ext
        · exact P.fst_rot d
        · exact hfst_eq
      obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := htwo_nbr d.fst
      let d₁ : G.Dart := ⟨(d.fst, w₁), hw₁⟩
      let d₂ : G.Dart := ⟨(d.fst, w₂), hw₂⟩
      have hinvd : P.rot⁻¹ d = d :=
        P.rot.injective (by rw [Perm.inv_def, P.rot.apply_symm_apply, hrotd])
      have hfix_pow : ∀ k : ℤ, (P.rot ^ k) d = d := fun k ↦ by
        induction k using Int.induction_on with
        | zero => simp
        | succ k ih => rw [zpow_add_one, Perm.mul_apply, hrotd, ih]
        | pred k ih => rw [zpow_sub_one, Perm.mul_apply, hinvd, ih]
      obtain ⟨k₁, hk₁⟩ := P.sameCycle_of_fst_eq d d₁ rfl
      obtain ⟨k₂, hk₂⟩ := P.sameCycle_of_fst_eq d d₂ rfl
      rw [hfix_pow k₁] at hk₁
      rw [hfix_pow k₂] at hk₂
      exact hne (congrArg (fun x : G.Dart ↦ x.snd) (hk₁.symm.trans hk₂))
  have heu := P.euler_formula hnoiso
  rw [← Nat.card_eq_fintype_card] at heu
  have h3F : 3 * orbitCount P.facePerm = 2 * G.edgeSet.ncard := by omega
  let _ : Fintype (Quotient (SameCycle.setoid P.facePerm)) := Fintype.ofFinite _
  have hfiber_ge : ∀ d : G.Dart,
      Function.minimalPeriod P.facePerm d ≤
        (Finset.univ.filter fun x : G.Dart ↦
          Quotient.mk (SameCycle.setoid P.facePerm) x = ⟦d⟧).card := by
    intro d
    set m := Function.minimalPeriod P.facePerm d
    have hinj : Function.Injective (fun i : Fin m ↦ (P.facePerm ^ i.1) d) := by
      intro i j hij
      apply Fin.ext
      exact Function.iterate_injOn_Iio_minimalPeriod i.2 j.2
        (by simpa only [Perm.coe_pow] using hij)
    let img : Finset G.Dart := Finset.univ.image (fun i : Fin m ↦ (P.facePerm ^ i.1) d)
    have hsub : img ⊆ Finset.univ.filter (fun x : G.Dart ↦
        Quotient.mk (SameCycle.setoid P.facePerm) x = ⟦d⟧) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.sound ?_⟩
      exact Perm.SameCycle.symm ⟨i.1, by rw [zpow_natCast]⟩
    have hcard_img : img.card = m := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact hcard_img ▸ Finset.card_le_card hsub
  refine ⟨P, fun d₀ ↦ ?_⟩
  set q₀ : Quotient (SameCycle.setoid P.facePerm) := ⟦d₀⟧
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := Quotient.mk (SameCycle.setoid P.facePerm)) (s := Finset.univ) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _
  have hsplit := Finset.add_sum_erase
    (Finset.univ : Finset (Quotient (SameCycle.setoid P.facePerm)))
    (fun q ↦ (Finset.univ.filter fun x : G.Dart ↦
      Quotient.mk (SameCycle.setoid P.facePerm) x = q).card) (Finset.mem_univ q₀)
  have hrest : ∑ _q ∈ Finset.univ.erase q₀, 3 ≤
      ∑ q ∈ Finset.univ.erase q₀,
        (Finset.univ.filter fun x : G.Dart ↦
          Quotient.mk (SameCycle.setoid P.facePerm) x = q).card := by
    refine Finset.sum_le_sum fun q _ ↦ ?_
    obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    exact (hmin3 d).trans (hfiber_ge d)
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ q₀), Finset.card_univ,
    smul_eq_mul] at hrest
  have hforb : orbitCount P.facePerm =
      Fintype.card (Quotient (SameCycle.setoid P.facePerm)) := by
    rw [orbitCount_def, Nat.card_eq_fintype_card]
  have hdart_card : Fintype.card G.Dart = 2 * G.edgeSet.ncard := by
    rw [G.dart_card_eq_twice_card_edges, ← G.coe_edgeFinset, Set.ncard_coe_finset]
  have hq0 : Function.minimalPeriod P.facePerm d₀ ≤
      (Finset.univ.filter fun x : G.Dart ↦
        Quotient.mk (SameCycle.setoid P.facePerm) x = q₀).card := hfiber_ge d₀
  have hpos_orb : 1 ≤ Fintype.card (Quotient (SameCycle.setoid P.facePerm)) :=
    Finset.card_pos.mpr ⟨q₀, Finset.mem_univ _⟩
  rw [Finset.card_univ, hdart_card, ← hsplit] at hsum
  rw [hforb] at h3F
  have hle3 : Function.minimalPeriod P.facePerm d₀ ≤ 3 := by omega
  exact le_antisymm hle3 (hmin3 d₀)

/-- Around any vertex `u` with `1 ≤ G.degree u` in a triangular `PlanarRotation P`, the outgoing
darts ordered by `P.rot` enumerate `G.neighborSet u` as an injective cyclic sequence
`v : Fin (G.degree u) → V` with consecutive neighbors adjacent. -/
theorem exists_cyclic_neighbors_of_triangularRotation {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : G.PlanarRotation}
    (htri : ∀ d : G.Dart, Function.minimalPeriod P.facePerm d = 3)
    {u : V} (hu : 1 ≤ G.degree u) :
    ∃ v : Fin (G.degree u) → V, Function.Injective v ∧ G.neighborSet u = Set.range v ∧
      ∀ i : Fin (G.degree u), G.Adj (v i) (v ⟨(i.1 + 1) % G.degree u, Nat.mod_lt _ hu⟩) := by
  have hpos_deg : 0 < (G.neighborFinset u).card := by rwa [card_neighborFinset_eq_degree]
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hpos_deg
  let d₀ : G.Dart := ⟨(u, w₀), (G.mem_neighborFinset u w₀).mp hw₀⟩
  let m := Function.minimalPeriod P.rot d₀
  have hm_pos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts
    (P.rot.injective.mem_periodicPts d₀)
  have hrot_fst : ∀ r : ℕ, ((P.rot ^ r) d₀).fst = u := fun r ↦ by
    simpa [zpow_natCast] using P.fst_rot_zpow (r : ℤ) d₀
  let φ : Fin m → G.neighborFinset u := fun i ↦
    ⟨((P.rot ^ i.1) d₀).snd,
      (G.mem_neighborFinset u _).mpr ((hrot_fst i.1) ▸ ((P.rot ^ i.1) d₀).adj)⟩
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    have hsnd : ((P.rot ^ i.1) d₀).snd = ((P.rot ^ j.1) d₀).snd := congrArg Subtype.val hij
    have hd : (P.rot ^ i.1) d₀ = (P.rot ^ j.1) d₀ := by
      apply Dart.ext; apply Prod.ext
      · exact (hrot_fst i.1).trans (hrot_fst j.1).symm
      · exact hsnd
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2
      (by simpa only [Perm.coe_pow] using hd))
  have hφ_surj : Function.Surjective φ := by
    intro ⟨w, hw⟩
    let d : G.Dart := ⟨(u, w), (G.mem_neighborFinset u w).mp hw⟩
    obtain ⟨r, hr⟩ := (P.sameCycle_of_fst_eq d₀ d rfl).exists_nat_pow_eq
    refine ⟨⟨r % m, Nat.mod_lt r hm_pos⟩, Subtype.ext ?_⟩
    have hmod := Function.iterate_mod_minimalPeriod_eq (f := P.rot) (x := d₀) (n := r)
    simp only [← Perm.coe_pow] at hmod
    exact congrArg (fun x : G.Dart ↦ x.snd) (hmod.trans hr)
  have hm_eq : m = G.degree u := by
    rw [← card_neighborFinset_eq_degree, ← Fintype.card_coe,
      ← Fintype.card_of_bijective ⟨hφ_inj, hφ_surj⟩, Fintype.card_fin]
  let v : Fin (G.degree u) → V := fun i ↦ (φ ⟨i.1, hm_eq.symm ▸ i.2⟩).1
  have hv_inj : Function.Injective v := fun i j hij ↦
    Fin.ext (congrArg (fun x : Fin m ↦ x.1) (hφ_inj (Subtype.ext hij)))
  have hv_range : G.neighborSet u = Set.range v := by
    ext t
    constructor
    · intro ht
      obtain ⟨i, hi⟩ := hφ_surj ⟨t, (G.mem_neighborFinset u t).mpr ((mem_neighborSet _ _ _).mp ht)⟩
      exact ⟨⟨i.1, hm_eq ▸ i.2⟩, congrArg Subtype.val hi⟩
    · rintro ⟨i, rfl⟩
      exact (mem_neighborSet _ _ _).mpr ((G.mem_neighborFinset u _).mp (φ _).2)
  refine ⟨v, hv_inj, hv_range, fun i ↦ ?_⟩
  let d : G.Dart := (P.rot ^ i.1) d₀
  have hnext : (P.rot ^ ((i.1 + 1) % G.degree u)) d₀ = P.rot d := by
    have hmod := Function.iterate_mod_minimalPeriod_eq (f := P.rot) (x := d₀) (n := i.1 + 1)
    simp only [← Perm.coe_pow] at hmod
    have hidx : (i.1 + 1) % G.degree u = (i.1 + 1) % m := congrArg ((i.1 + 1) % ·) hm_eq.symm
    change (P.rot ^ ((i.1 + 1) % G.degree u)) d₀ = P.rot ((P.rot ^ i.1) d₀)
    rw [hidx, hmod, pow_succ', Perm.mul_apply]
  change G.Adj d.snd ((P.rot ^ ((i.1 + 1) % G.degree u)) d₀).snd
  rw [hnext]
  set d₁ := P.facePerm d
  set d₂ := P.facePerm d₁
  have h3 : (P.facePerm ^ 3) d = d := by
    have := Function.iterate_minimalPeriod (f := P.facePerm) (x := d)
    rw [htri d] at this
    simpa only [Perm.coe_pow] using this
  have hd₃ : P.facePerm d₂ = d := by
    simpa [d₁, d₂, pow_succ, Perm.mul_apply] using h3
  have hfst₂ : d₂.fst = d.snd := by
    have h := P.facePerm_snd d₂
    rw [hd₃] at h
    exact h.symm
  have hsnd₂ : d₂.snd = (P.rot d).snd := by
    have h := P.facePerm_snd d₁
    rw [PlanarRotation.facePerm_apply] at h
    exact h
  rw [← hfst₂, ← hsnd₂]
  exact d₂.adj

private lemma cycleGraph_four_missing_diag {H : SimpleGraph (Fin 4)} [DecidableRel H.Adj]
    (hcyc : ∀ i : Fin 4, H.Adj i (i + 1)) (hedge : H.edgeFinset.card ≤ 5) :
    ¬ H.Adj 0 2 ∨ ¬ H.Adj 1 3 := by
  by_contra hboth
  push Not at hboth
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ i : Fin 4, 3 ≤ H.degree i := fun i ↦ by
    fin_cases i
    · have h01 : (1 : Fin 4) ∈ H.neighborFinset 0 := (H.mem_neighborFinset 0 1).mpr (hcyc 0)
      have h02 : (2 : Fin 4) ∈ H.neighborFinset 0 := (H.mem_neighborFinset 0 2).mpr hboth.1
      have h03 : (3 : Fin 4) ∈ H.neighborFinset 0 := (H.mem_neighborFinset 0 3).mpr (hcyc 3).symm
      rw [← card_neighborFinset_eq_degree]
      calc 3 = ({1, 2, 3} : Finset (Fin 4)).card := by decide
        _ ≤ (H.neighborFinset 0).card :=
          Finset.card_le_card (by intro x hx; fin_cases x <;> simp_all)
    · have h10 : (0 : Fin 4) ∈ H.neighborFinset 1 := (H.mem_neighborFinset 1 0).mpr (hcyc 0).symm
      have h12 : (2 : Fin 4) ∈ H.neighborFinset 1 := (H.mem_neighborFinset 1 2).mpr (hcyc 1)
      have h13 : (3 : Fin 4) ∈ H.neighborFinset 1 := (H.mem_neighborFinset 1 3).mpr hboth.2
      rw [← card_neighborFinset_eq_degree]
      calc 3 = ({0, 2, 3} : Finset (Fin 4)).card := by decide
        _ ≤ (H.neighborFinset 1).card :=
          Finset.card_le_card (by intro x hx; fin_cases x <;> simp_all)
    · have h20 : (0 : Fin 4) ∈ H.neighborFinset 2 := (H.mem_neighborFinset 2 0).mpr hboth.1.symm
      have h21 : (1 : Fin 4) ∈ H.neighborFinset 2 := (H.mem_neighborFinset 2 1).mpr (hcyc 1).symm
      have h23 : (3 : Fin 4) ∈ H.neighborFinset 2 := (H.mem_neighborFinset 2 3).mpr (hcyc 2)
      rw [← card_neighborFinset_eq_degree]
      calc 3 = ({0, 1, 3} : Finset (Fin 4)).card := by decide
        _ ≤ (H.neighborFinset 2).card :=
          Finset.card_le_card (by intro x hx; fin_cases x <;> simp_all)
    · have h30 : (0 : Fin 4) ∈ H.neighborFinset 3 := (H.mem_neighborFinset 3 0).mpr (hcyc 3)
      have h31 : (1 : Fin 4) ∈ H.neighborFinset 3 := (H.mem_neighborFinset 3 1).mpr hboth.2.symm
      have h32 : (2 : Fin 4) ∈ H.neighborFinset 3 := (H.mem_neighborFinset 3 2).mpr (hcyc 2).symm
      rw [← card_neighborFinset_eq_degree]
      calc 3 = ({0, 1, 2} : Finset (Fin 4)).card := by decide
        _ ≤ (H.neighborFinset 3).card :=
          Finset.card_le_card (by intro x hx; fin_cases x <;> simp_all)
  have h12 : 12 ≤ ∑ i : Fin 4, H.degree i :=
    (by decide : 12 = ∑ _i : Fin 4, 3).symm ▸ Finset.sum_le_sum fun i _ ↦ hdeg i
  omega

private lemma cycleGraph_five_missing_diags {H : SimpleGraph (Fin 5)} [DecidableRel H.Adj]
    (hcyc : ∀ i : Fin 5, H.Adj i (i + 1)) (hedge : H.edgeFinset.card ≤ 7) :
    ∃ i : Fin 5, ¬ H.Adj i (i + 2) ∧ ¬ H.Adj i (i + 3) := by
  by_contra hall
  push Not at hall
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ i : Fin 5, 3 ≤ H.degree i := fun i ↦ by
    have h1 : i + 1 ∈ H.neighborFinset i := (H.mem_neighborFinset i (i + 1)).mpr (hcyc i)
    have h4 : i + 4 ∈ H.neighborFinset i :=
      (H.mem_neighborFinset i (i + 4)).mpr (by simpa [add_assoc] using (hcyc (i + 4)).symm)
    have h14 : i + 1 ≠ i + 4 := by fin_cases i <;> decide
    rw [← card_neighborFinset_eq_degree]
    by_cases h2 : H.Adj i (i + 2)
    · have h12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
      have h42 : i + 4 ≠ i + 2 := by fin_cases i <;> decide
      have hsub : ({i + 1, i + 4, i + 2} : Finset (Fin 5)) ⊆ H.neighborFinset i := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h1
        · exact h4
        · exact (H.mem_neighborFinset i (i + 2)).mpr h2
      have hcard : ({i + 1, i + 4, i + 2} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h42]
        simp [h14, h12]
      exact hcard ▸ Finset.card_le_card hsub
    · have h3 := hall i h2
      have h13 : i + 1 ≠ i + 3 := by fin_cases i <;> decide
      have h43 : i + 4 ≠ i + 3 := by fin_cases i <;> decide
      have hsub : ({i + 1, i + 4, i + 3} : Finset (Fin 5)) ⊆ H.neighborFinset i := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h1
        · exact h4
        · exact (H.mem_neighborFinset i (i + 3)).mpr h3
      have hcard : ({i + 1, i + 4, i + 3} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h43]
        simp [h14, h13]
      exact hcard ▸ Finset.card_le_card hsub
  have h15 : 15 ≤ ∑ i : Fin 5, H.degree i :=
    (by decide : 15 = ∑ _i : Fin 5, 3).symm ▸ Finset.sum_le_sum fun i _ ↦ hdeg i
  omega

private lemma induce_neighborSet_edgeFinset_card_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : V} {k : ℕ} {v : Fin k → V} (hv_inj : Function.Injective v)
    (hv_range : G.neighborSet u = Set.range v)
    [DecidableRel (G.comap v).Adj] [DecidableRel (G.induce (G.neighborSet u)).Adj] :
    (G.comap v).edgeFinset.card = (G.induce (G.neighborSet u)).edgeFinset.card := by
  classical
  let f : Fin k ≃ G.neighborSet u :=
    Equiv.ofBijective (fun i ↦ ⟨v i, hv_range ▸ Set.mem_range_self i⟩)
      ⟨fun _ _ h ↦ hv_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        rw [hv_range] at hy; obtain ⟨i, hi⟩ := hy; exact ⟨i, Subtype.ext hi⟩⟩
  let iso : G.comap v ≃g G.induce (G.neighborSet u) := ⟨f, by intro a b; rfl⟩
  rw [← Set.ncard_coe_finset, (G.comap v).coe_edgeFinset,
    ← Set.ncard_coe_finset, (G.induce (G.neighborSet u)).coe_edgeFinset]
  exact ncard_edgeSet_eq_of_iso iso

/-- Around any degree-$4$ vertex `u` in a triangular `PlanarRotation` of a planar graph `G`,
`N_G(u)` is a $4$-cycle `x - y - z - w - x` with a missing diagonal `¬ G.Adj x z`. -/
theorem exists_degFour_cycle_missing_diag {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar) {P : G.PlanarRotation}
    (htri : ∀ d : G.Dart, Function.minimalPeriod P.facePerm d = 3)
    {u : V} (hdeg : G.degree u = 4) :
    ∃ x y z w : V,
      x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
      G.neighborSet u = {x, y, z, w} ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w x ∧ ¬ G.Adj x z := by
  obtain ⟨v0, hv0_inj, hv0_range, hcyc0⟩ :=
    exists_cyclic_neighbors_of_triangularRotation htri (by omega : 1 ≤ G.degree u)
  let v : Fin 4 → V := fun i ↦ v0 ⟨i.1, by omega⟩
  have hv_inj : Function.Injective v := fun i j h ↦
    Fin.ext (congrArg (fun x : Fin (G.degree u) ↦ x.1) (hv0_inj h))
  have hv_range : G.neighborSet u = Set.range v := by
    rw [hv0_range]
    ext t
    simp only [Set.mem_range, v]
    constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩; exact ⟨⟨k, by omega⟩, rfl⟩
    · rintro ⟨⟨k, hk⟩, rfl⟩; exact ⟨⟨k, by omega⟩, rfl⟩
  have hcyc : ∀ i : Fin 4, G.Adj (v i) (v (i + 1)) := fun i ↦ by
    have h := hcyc0 ⟨i.1, by omega⟩
    have hmod : (⟨(i.1 + 1) % G.degree u, Nat.mod_lt _ (by omega)⟩ : Fin (G.degree u)) =
        ⟨(i + 1).1, by omega⟩ := Fin.ext (by
      change (i.1 + 1) % G.degree u = (i.1 + 1 % 4) % 4
      rw [hdeg])
    simpa only [v, hmod] using h
  have houter := hpl.card_edgeFinset_induce_neighborSet_add_three_le (by omega : 2 ≤ G.degree u)
  let instComap : DecidableRel (G.comap v).Adj :=
    fun a b ↦ inferInstanceAs (Decidable (G.Adj (v a) (v b)))
  have hcard_le : (G.comap v).edgeFinset.card ≤ 5 := by
    rw [induce_neighborSet_edgeFinset_card_eq hv_inj hv_range]
    omega
  rcases cycleGraph_four_missing_diag (H := G.comap v) hcyc hcard_le with h02 | h13
  · refine ⟨v 0, v 1, v 2, v 3, hv_inj.ne (by decide), hv_inj.ne (by decide),
      hv_inj.ne (by decide), hv_inj.ne (by decide), hv_inj.ne (by decide),
      hv_inj.ne (by decide), ?_, hcyc 0, hcyc 1, hcyc 2, hcyc 3, h02⟩
    rw [hv_range]
    ext t
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩; fin_cases j <;> tauto
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  · refine ⟨v 1, v 2, v 3, v 0, hv_inj.ne (by decide), hv_inj.ne (by decide),
      hv_inj.ne (by decide), hv_inj.ne (by decide), hv_inj.ne (by decide),
      hv_inj.ne (by decide), ?_, hcyc 1, hcyc 2, hcyc 3, hcyc 0, h13⟩
    rw [hv_range]
    ext t
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩; fin_cases j <;> tauto
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨0, rfl⟩

/-- Around any degree-$5$ vertex `u` in a triangular `PlanarRotation` of a planar graph `G`,
`N_G(u)` is a $5$-cycle `x - y - z - w - v - x` such that `x` has no chords to `z` or `w`. -/
theorem exists_degFive_cycle_missing_diags {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar) {P : G.PlanarRotation}
    (htri : ∀ d : G.Dart, Function.minimalPeriod P.facePerm d = 3)
    {u : V} (hdeg : G.degree u = 5) :
    ∃ x y z w v : V,
      x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ x ≠ v ∧ y ≠ z ∧ y ≠ w ∧ y ≠ v ∧ z ≠ w ∧ z ≠ v ∧ w ≠ v ∧
      G.neighborSet u = {x, y, z, w, v} ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w v ∧ G.Adj v x ∧
      ¬ G.Adj x z ∧ ¬ G.Adj x w := by
  obtain ⟨seq0, hseq0_inj, hseq0_range, hcyc0⟩ :=
    exists_cyclic_neighbors_of_triangularRotation htri (by omega : 1 ≤ G.degree u)
  let seq : Fin 5 → V := fun i ↦ seq0 ⟨i.1, by omega⟩
  have hseq_inj : Function.Injective seq := fun i j h ↦
    Fin.ext (congrArg (fun x : Fin (G.degree u) ↦ x.1) (hseq0_inj h))
  have hseq_range : G.neighborSet u = Set.range seq := by
    rw [hseq0_range]
    ext t
    simp only [Set.mem_range, seq]
    constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩; exact ⟨⟨k, by omega⟩, rfl⟩
    · rintro ⟨⟨k, hk⟩, rfl⟩; exact ⟨⟨k, by omega⟩, rfl⟩
  have hcyc : ∀ i : Fin 5, G.Adj (seq i) (seq (i + 1)) := fun i ↦ by
    have h := hcyc0 ⟨i.1, by omega⟩
    have hmod : (⟨(i.1 + 1) % G.degree u, Nat.mod_lt _ (by omega)⟩ : Fin (G.degree u)) =
        ⟨(i + 1).1, by omega⟩ := Fin.ext (by
      change (i.1 + 1) % G.degree u = (i.1 + 1 % 5) % 5
      rw [hdeg])
    simpa only [seq, hmod] using h
  have houter := hpl.card_edgeFinset_induce_neighborSet_add_three_le (by omega : 2 ≤ G.degree u)
  let instComap : DecidableRel (G.comap seq).Adj :=
    fun a b ↦ inferInstanceAs (Decidable (G.Adj (seq a) (seq b)))
  have hcard_le : (G.comap seq).edgeFinset.card ≤ 7 := by
    rw [induce_neighborSet_edgeFinset_card_eq hseq_inj hseq_range]
    omega
  obtain ⟨i, hiz, hiw⟩ := cycleGraph_five_missing_diags (H := G.comap seq) hcyc hcard_le
  have hne01 : i ≠ i + 1 := by fin_cases i <;> decide
  have hne02 : i ≠ i + 2 := by fin_cases i <;> decide
  have hne03 : i ≠ i + 3 := by fin_cases i <;> decide
  have hne04 : i ≠ i + 4 := by fin_cases i <;> decide
  have hne12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  have hne13 : i + 1 ≠ i + 3 := by fin_cases i <;> decide
  have hne14 : i + 1 ≠ i + 4 := by fin_cases i <;> decide
  have hne23 : i + 2 ≠ i + 3 := by fin_cases i <;> decide
  have hne24 : i + 2 ≠ i + 4 := by fin_cases i <;> decide
  have hne34 : i + 3 ≠ i + 4 := by fin_cases i <;> decide
  refine ⟨seq i, seq (i + 1), seq (i + 2), seq (i + 3), seq (i + 4),
    hseq_inj.ne hne01, hseq_inj.ne hne02, hseq_inj.ne hne03, hseq_inj.ne hne04,
    hseq_inj.ne hne12, hseq_inj.ne hne13, hseq_inj.ne hne14,
    hseq_inj.ne hne23, hseq_inj.ne hne24, hseq_inj.ne hne34, ?_,
    hcyc i, by simpa [add_assoc] using hcyc (i + 1),
    by simpa [add_assoc] using hcyc (i + 2),
    by simpa [add_assoc] using hcyc (i + 3),
    by simpa [add_assoc] using hcyc (i + 4), hiz, hiw⟩
  rw [hseq_range]
  ext t
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    have hj : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by
      fin_cases i <;> fin_cases j <;> decide
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> tauto
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨i, rfl⟩
    · exact ⟨i + 1, rfl⟩
    · exact ⟨i + 2, rfl⟩
    · exact ⟨i + 3, rfl⟩
    · exact ⟨i + 4, rfl⟩

/-- Any triangulation on `4 ≤ Nat.card V ≤ 11` vertices has a vertex of degree at most `4`. -/
theorem triangulation_exists_deg_le_four_of_le_eleven {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hV4 : 4 ≤ Nat.card V) (hV11 : Nat.card V ≤ 11)
    (hedge : G.edgeSet.ncard = 3 * Nat.card V - 6) :
    ∃ u : V, G.degree u ≤ 4 := by
  by_contra hall
  push Not at hall
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hedge
  rw [Nat.card_eq_fintype_card] at hV4 hV11
  have h5 : ∑ _v : V, 5 ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hall v
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hsum, hedge] at h5
  omega

/-- Any triangulation on `4 ≤ Nat.card V` vertices has a vertex of degree at most `5`. -/
theorem triangulation_exists_deg_le_five {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hV4 : 4 ≤ Nat.card V) (hedge : G.edgeSet.ncard = 3 * Nat.card V - 6) :
    ∃ u : V, G.degree u ≤ 5 := by
  by_contra hall
  push Not at hall
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hedge
  rw [Nat.card_eq_fintype_card] at hV4
  have h6 : ∑ _v : V, 6 ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hall v
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hsum, hedge] at h6
  omega

end TriangulationStructure

end Papers.arxiv_2604_25829
