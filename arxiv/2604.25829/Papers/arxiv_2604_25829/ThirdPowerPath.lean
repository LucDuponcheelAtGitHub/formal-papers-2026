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
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.PlanarExtremal.StellarTriangulation

/-!
# Third Power of a Path $P_n^3$ as a Claw-Free Planar Triangulation

Formalizes the third power $P_n^3$ (`thirdPowerPathGraph n`) from Section 1 (`main.tex:233-235`)
of `arXiv:2604.25829`:
* `thirdPowerPathGraph n`: simple graph on `Fin n` where distinct `i, j` are adjacent iff
  `|i - j| ≤ 3`.
* `isTopologicallyPlanar_thirdPowerPathGraph` and `thirdPowerPathGraph_ncard_edgeSet`: proved for
  all `3 ≤ n` by constructing a triangular rotation (`PlanarRotation.IsTriangularRotation`) on
  $P_{k+3}^3$ via induction on `k`, applying one-face stellar subdivision
  (`PlanarRotation.stellarSubdivide`) to the triangle `{0, 1, 2}` and relabeling via
  `(finSuccEquiv (k + 3)).symm`.
* `isClawFree_thirdPowerPathGraph`: proved by covering each open neighborhood $N(v)$ with two
  cliques (predecessors `{u < v | |v - u| ≤ 3}` and successors `{u > v | |u - v| ≤ 3}`).
* `IsClawFree.isInducedSubgraphFree_starGraph`: any claw-free graph avoids every induced star
  $S_k$ (`3 ≤ k`).
-/

public section

open SimpleGraph

namespace Papers.arxiv_2604_25829

/-- The third power $P_n^3$ of the $n$-vertex path: distinct vertices `i, j : Fin n` are adjacent
iff `|i - j| ≤ 3`. -/
@[expose] def thirdPowerPathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ i.val - j.val ≤ 3 ∧ j.val - i.val ≤ 3
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem thirdPowerPathGraph_def (n : ℕ) :
    thirdPowerPathGraph n =
      SimpleGraph.mk (fun i j : Fin n ↦ i ≠ j ∧ i.val - j.val ≤ 3 ∧ j.val - i.val ≤ 3)
        ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩ ⟨fun _ h ↦ h.1 rfl⟩ := rfl

instance instDecidableRelThirdPowerPathGraphAdj (n : ℕ) :
    DecidableRel (thirdPowerPathGraph n).Adj := fun i j ↦
  inferInstanceAs (Decidable (i ≠ j ∧ i.val - j.val ≤ 3 ∧ j.val - i.val ≤ 3))

@[simp]
theorem thirdPowerPathGraph_adj {n : ℕ} {i j : Fin n} :
    (thirdPowerPathGraph n).Adj i j ↔ i ≠ j ∧ i.val - j.val ≤ 3 ∧ j.val - i.val ≤ 3 := Iff.rfl

private def graphIsoOfEq {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂) : G₁ ≃g G₂ where
  toEquiv := Equiv.refl V
  map_rel_iff' := by subst h; intro _ _; rfl

private def thirdPowerPathStepIso (k : ℕ) :
    stellarSubdivide (thirdPowerPathGraph (k + 3))
      ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ≃g
      thirdPowerPathGraph (k + 4) where
  toFun := (finSuccEquiv (k + 3)).symm
  invFun := finSuccEquiv (k + 3)
  left_inv := (finSuccEquiv (k + 3)).apply_symm_apply
  right_inv := (finSuccEquiv (k + 3)).symm_apply_apply
  map_rel_iff' := by
    have hnone : ((finSuccEquiv (k + 3)).symm (none : Option (Fin (k + 3)))).val = 0 := rfl
    have hsome : ∀ i : Fin (k + 3),
        ((finSuccEquiv (k + 3)).symm (some i)).val = i.val + 1 := fun _ ↦ rfl
    rintro (_ | i) (_ | j)
    · simp
    · change (thirdPowerPathGraph (k + 4)).Adj ((finSuccEquiv (k + 3)).symm none)
          ((finSuccEquiv (k + 3)).symm (some j)) ↔
        (stellarSubdivide (thirdPowerPathGraph (k + 3))
          ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩).Adj none (some j)
      simp only [stellarSubdivide_adj_none_some, thirdPowerPathGraph_adj, ne_eq, Fin.ext_iff,
        hnone, hsome]
      constructor
      · rintro ⟨_, _, h2⟩
        have hcases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
        rcases hcases with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h) <;> omega
    · change (thirdPowerPathGraph (k + 4)).Adj ((finSuccEquiv (k + 3)).symm (some i))
          ((finSuccEquiv (k + 3)).symm none) ↔
        (stellarSubdivide (thirdPowerPathGraph (k + 3))
          ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩).Adj (some i) none
      simp only [stellarSubdivide_adj_some_none, thirdPowerPathGraph_adj, ne_eq, Fin.ext_iff,
        hnone, hsome]
      constructor
      · rintro ⟨_, h1, _⟩
        have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
        rcases hcases with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h) <;> omega
    · change (thirdPowerPathGraph (k + 4)).Adj ((finSuccEquiv (k + 3)).symm (some i))
          ((finSuccEquiv (k + 3)).symm (some j)) ↔
        (stellarSubdivide (thirdPowerPathGraph (k + 3))
          ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩).Adj (some i) (some j)
      simp only [stellarSubdivide_adj_some_some, thirdPowerPathGraph_adj, ne_eq, Fin.ext_iff, hsome]
      omega

private lemma thirdPowerPathGraph_connected {n : ℕ} (hn : 3 ≤ n) :
    (thirdPowerPathGraph n).Connected := by
  refine (connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨⟨0, by omega⟩⟩⟩
  have h0 : ∀ i : Fin n, (thirdPowerPathGraph n).Reachable ⟨0, by omega⟩ i := by
    intro ⟨m, hm⟩
    induction m with
    | zero => exact Reachable.refl _
    | succ m ih =>
      have hadj : (thirdPowerPathGraph n).Adj ⟨m, by omega⟩ ⟨m + 1, hm⟩ := by
        rw [thirdPowerPathGraph_adj]
        refine ⟨by simp, ?_, ?_⟩ <;> dsimp only <;> omega
      exact (ih (by omega)).trans hadj.reachable
  exact (h0 u).symm.trans (h0 v)

private lemma exists_triangularRotation_thirdPowerPathGraph (k : ℕ) :
    ∃ (P : (thirdPowerPathGraph (k + 3)).PlanarRotation),
      P.IsTriangularRotation ∧
      ∃ d₀ : (thirdPowerPathGraph (k + 3)).Dart,
        d₀.fst = ⟨0, by omega⟩ ∧
        d₀.snd = ⟨1, by omega⟩ ∧
        (P.facePerm d₀).fst = ⟨2, by omega⟩ := by
  induction k with
  | zero =>
    let iso0 : completeGraph (Fin 3) ≃g thirdPowerPathGraph 3 :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := by
          intro a b
          fin_cases a <;> fin_cases b <;> decide }
    let P0 := planarRotationCompleteGraphFin3.ofIso iso0
    have htri0 : P0.IsTriangularRotation :=
      isTriangularRotation_planarRotationCompleteGraphFin3.ofIso iso0
    let d₀ : (thirdPowerPathGraph 3).Dart := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by decide⟩
    refine ⟨P0, htri0, d₀, rfl, rfl, ?_⟩
    obtain ⟨_, _, _, _, _, hne0, hne1⟩ := htri0.triangle_of_dart d₀
    set x : ℕ := (P0.facePerm d₀).fst.val
    have hlt : x < 3 := (P0.facePerm d₀).fst.isLt
    have hv0 : x ≠ 0 := fun h ↦ hne0 (Fin.ext h.symm)
    have hv1 : x ≠ 1 := fun h ↦ hne1 (Fin.ext h.symm)
    apply Fin.ext
    change x = 2
    omega
  | succ k ih =>
    obtain ⟨P, htri, d₀, hfst0, hsnd0, hface0⟩ := ih
    let a : Fin (k + 3) := ⟨0, by omega⟩
    let b : Fin (k + 3) := ⟨1, by omega⟩
    let c : Fin (k + 3) := ⟨2, by omega⟩
    have htri_d₀ : P.facePerm (P.facePerm (P.facePerm d₀)) = d₀ := htri.facePerm_apply_three d₀
    let G' := stellarSubdivide (thirdPowerPathGraph (k + 3)) d₀.fst d₀.snd (P.facePerm d₀).fst
    let P' := P.stellarSubdivide d₀ htri_d₀
    have htri' : P'.IsTriangularRotation := htri.stellarSubdivide d₀
    have hsub_eq : G' = stellarSubdivide (thirdPowerPathGraph (k + 3)) a b c := by
      dsimp only [G']
      rw [hfst0, hsnd0, hface0]
    let iso : G' ≃g thirdPowerPathGraph (k + 4) :=
      (graphIsoOfEq hsub_eq).trans (thirdPowerPathStepIso k)
    let P₂ := P'.ofIso iso
    have htri₂ : P₂.IsTriangularRotation := htri'.ofIso iso
    let e₀ : G'.Dart := d₀.toStellarSubdivide
    let e₁ : G'.Dart := P'.facePerm e₀
    have he₁_fst : e₁.fst = none :=
      (P.stellarSubdivide_facePerm_toStellarSubdivide htri_d₀).1
    have he₁_snd : e₁.snd = some d₀.fst := P'.facePerm_snd e₀
    have he₁_face_fst : (P'.facePerm e₁).fst = some d₀.snd :=
      (htri'.triangle_of_dart e₀).1
    let d₂ : (thirdPowerPathGraph (k + 4)).Dart := isoDartEquiv iso e₁
    refine ⟨P₂, htri₂, d₂, ?_, ?_, ?_⟩
    · change (thirdPowerPathStepIso k) e₁.fst = ⟨0, by omega⟩
      rw [he₁_fst]
      rfl
    · change (thirdPowerPathStepIso k) e₁.snd = ⟨1, by omega⟩
      rw [he₁_snd, hfst0]
      rfl
    · have hface_iso : P₂.facePerm d₂ = isoDartEquiv iso (P'.facePerm e₁) := by
        rw [PlanarRotation.facePerm_apply, PlanarRotation.facePerm_apply]
        change (isoDartEquiv iso (P'.rot ((isoDartEquiv iso).symm (isoDartEquiv iso e₁)))).symm =
          isoDartEquiv iso (P'.rot e₁).symm
        rw [(isoDartEquiv iso).symm_apply_apply]
        rfl
      rw [hface_iso]
      change (thirdPowerPathStepIso k) ((P'.facePerm e₁).fst) = ⟨2, by omega⟩
      rw [he₁_face_fst, hsnd0]
      rfl

theorem isTopologicallyPlanar_thirdPowerPathGraph {n : ℕ} (hn : 3 ≤ n) :
    (thirdPowerPathGraph n).IsTopologicallyPlanar := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  obtain ⟨P, htri, _⟩ := exists_triangularRotation_thirdPowerPathGraph k
  exact htri.isTopologicallyPlanar (thirdPowerPathGraph_connected (by omega))
    (by rw [Nat.card_fin]; omega)

theorem thirdPowerPathGraph_ncard_edgeSet {n : ℕ} (hn : 3 ≤ n) :
    (thirdPowerPathGraph n).edgeSet.ncard = 3 * n - 6 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  obtain ⟨P, htri, _⟩ := exists_triangularRotation_thirdPowerPathGraph k
  have h := htri.ncard_edgeSet_add_six (thirdPowerPathGraph_connected (by omega))
    (by rw [Nat.card_fin]; omega)
  rw [Nat.card_fin] at h
  omega

theorem isClawFree_thirdPowerPathGraph (n : ℕ) : (thirdPowerPathGraph n).IsClawFree := by
  intro v
  let C : Bool → Set (Fin n)
    | false => {u : Fin n | (thirdPowerPathGraph n).Adj v u ∧ u.val < v.val}
    | true => {u : Fin n | (thirdPowerPathGraph n).Adj v u ∧ v.val < u.val}
  have hC : ∀ b : Bool, (thirdPowerPathGraph n).IsClique (C b) := by
    intro b x hx y hy hxy
    cases b
    · obtain ⟨⟨_, hx1, _⟩, hxlt⟩ := hx
      obtain ⟨⟨_, hy1, _⟩, hylt⟩ := hy
      rw [thirdPowerPathGraph_adj]
      refine ⟨hxy, by omega, by omega⟩
    · obtain ⟨⟨_, _, hx2⟩, hxgt⟩ := hx
      obtain ⟨⟨_, _, hy2⟩, hygt⟩ := hy
      rw [thirdPowerPathGraph_adj]
      refine ⟨hxy, by omega, by omega⟩
  have hsub : (thirdPowerPathGraph n).neighborSet v ⊆ ⋃ b : Bool, C b := by
    intro u hu
    rw [mem_neighborSet] at hu
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hu.1) with hlt | hgt
    · exact Set.mem_iUnion.mpr ⟨true, hu, hlt⟩
    · exact Set.mem_iUnion.mpr ⟨false, hu, hgt⟩
  simpa using indepSetFreeOn_neighborSet_of_subset_iUnion_isClique (G := thirdPowerPathGraph n)
    (v := v) hC hsub

/-- Characterization of `G.IsClawFree` as $S_3^{\mathrm{ind}}$-freeness. -/
theorem isClawFree_iff_isInducedSubgraphFree_starThree {V : Type*} {G : SimpleGraph V} :
    G.IsClawFree ↔ G.IsInducedSubgraphFree (starGraph (0 : Fin 4)) := by
  classical
  constructor
  · intro hcf ⟨f⟩
    let t : Finset V := Finset.univ.image (fun i : Fin 3 ↦ f i.succ)
    refine hcf (f 0) (t := t) ?_ ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      rw [mem_neighborSet]
      exact f.map_rel_iff.mpr (by simp [starGraph_adj, (Fin.succ_ne_zero i).symm])
    · intro x hx y hy hxy hadj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have hij : i ≠ j := fun h ↦ hxy (h ▸ rfl)
      have hadj' := f.map_rel_iff.mp hadj
      simp [starGraph_adj] at hadj'
    · rw [Finset.card_image_of_injective _ (fun i j h ↦ Fin.succ_injective _ (f.injective h)),
        Finset.card_univ, Fintype.card_fin]
  · intro hfree v t ht hnt
    obtain ⟨a, b, c, hab, hac, hbc, ht_eq⟩ := Finset.card_eq_three.mp hnt.2
    rw [ht_eq] at ht hnt
    have hva : G.Adj v a := ht (by simp)
    have hvb : G.Adj v b := ht (by simp)
    have hvc : G.Adj v c := ht (by simp)
    have nab : ¬ G.Adj a b := fun h ↦ hnt.1 (by simp) (by simp) hab h
    have nac : ¬ G.Adj a c := fun h ↦ hnt.1 (by simp) (by simp) hac h
    have nbc : ¬ G.Adj b c := fun h ↦ hnt.1 (by simp) (by simp) hbc h
    let toFun : Fin 4 → V
      | 0 => v | 1 => a | 2 => b | 3 => c
    have hinj : Function.Injective toFun := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [toFun] at hij
      all_goals first
        | rfl | exact (hva.ne hij).elim | exact (hvb.ne hij).elim | exact (hvc.ne hij).elim
        | exact (hva.ne hij.symm).elim | exact (hab hij).elim | exact (hac hij).elim
        | exact (hvb.ne hij.symm).elim | exact (hab hij.symm).elim | exact (hbc hij).elim
        | exact (hvc.ne hij.symm).elim | exact (hac hij.symm).elim | exact (hbc hij.symm).elim
    refine hfree ⟨⟨⟨toFun, hinj⟩, ?_⟩⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [toFun, starGraph_adj, ne_eq]
    all_goals first
      | exact iff_of_false (fun h ↦ G.loopless.irrefl _ h) (by decide)
      | exact iff_of_true hva (by decide) | exact iff_of_true hva.symm (by decide)
      | exact iff_of_true hvb (by decide) | exact iff_of_true hvb.symm (by decide)
      | exact iff_of_true hvc (by decide) | exact iff_of_true hvc.symm (by decide)
      | exact iff_of_false nab (by decide) | exact iff_of_false (fun h ↦ nab h.symm) (by decide)
      | exact iff_of_false nac (by decide) | exact iff_of_false (fun h ↦ nac h.symm) (by decide)
      | exact iff_of_false nbc (by decide) | exact iff_of_false (fun h ↦ nbc h.symm) (by decide)

theorem IsClawFree.isInducedSubgraphFree_starGraph {V : Type*} {G : SimpleGraph V}
    (hcf : G.IsClawFree) {k : ℕ} (hk : 3 ≤ k) :
    G.IsInducedSubgraphFree (starGraph (0 : Fin (k + 1))) := by
  have hfree3 := isClawFree_iff_isInducedSubgraphFree_starThree.mp hcf
  let emb : Fin 4 ↪ Fin (k + 1) :=
    ⟨fun i ↦ ⟨i.val, by omega⟩, fun i j h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hsub : starGraph (0 : Fin 4) ⊴ starGraph (0 : Fin (k + 1)) := by
    refine ⟨⟨emb, fun {i j} ↦ ?_⟩⟩
    simp only [starGraph_adj, ne_eq, emb, Fin.ext_iff]
    rfl
  exact hfree3.mono_right hsub

end Papers.arxiv_2604_25829
