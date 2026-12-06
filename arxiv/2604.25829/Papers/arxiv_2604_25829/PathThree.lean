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
public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin

import PaperLib.Topology.JordanCurve.PlanarGraph.Models
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import Mathlib.Tactic.Linarith

/-!
# Induced Planar Turán Number of $P_3$ (`Theorem \ref{P3}`)

Formalizes Section 3 (`Theorem \ref{P3}`, `main.tex:285-296, 576-578`) of `arXiv:2604.25829`,
determining $\mathrm{ex}_{\mathcal{P}}(n, P_3^{\mathrm{ind}})$ for all `n ≥ 1` (and `n = 0`)
together with uniqueness of the extremal graph up to graph isomorphism:
* `pathThreeExtremalGraph n`: disjoint union of `n / 4` copies of $K_4$ and one remainder
  clique $K_{n \% 4}$.
* `isTopologicallyPlanar_pathThreeExtremalGraph`,
  `isInducedSubgraphFree_pathThree_pathThreeExtremalGraph`,
  `pathThreeExtremalGraph_ncard_edgeSet`: planarity, $P_3^{\mathrm{ind}}$-freeness, and edge count.
* `ncard_edgeSet_pathThree_free_le`, `iso_pathThreeExtremalGraph_of_ncard_edgeSet_eq`:
  every connected component of a $P_3^{\mathrm{ind}}$-free planar graph is a clique of order at
  most `4`, giving the sharp edge upper bound and uniqueness at equality.
* `inducedPlanarExtremalNumber_pathThree`, `inducedPlanarExtremalNumber_pathThree_mod_four`,
  `isInducedPlanarExtremal_pathThree_iff_iso`: exact formula across the four residue classes
  mod `4` and uniqueness up to graph isomorphism.

## Main declarations

* `pathThreeExtremalGraph`, `pathThreeExtremalGraph_ncard_edgeSet`,
  `isTopologicallyPlanar_pathThreeExtremalGraph`,
  `isInducedSubgraphFree_pathThree_pathThreeExtremalGraph`.
* `isInducedSubgraphFree_pathThree_iff`, `ncard_edgeSet_pathThree_free_le`,
  `iso_pathThreeExtremalGraph_of_ncard_edgeSet_eq`.
* `inducedPlanarExtremalNumber_pathThree`, `inducedPlanarExtremalNumber_pathThree_mod_four`,
  `isInducedPlanarExtremal_pathThree_iff_iso`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2604.25829):
* Lines 285–296, 576–578 (`Theorem \ref{P3}`): `pathThreeExtremalGraph`,
  `inducedPlanarExtremalNumber_pathThree`, `inducedPlanarExtremalNumber_pathThree_mod_four`,
  `isInducedPlanarExtremal_pathThree_iff_iso`.

## Formalization notes

None.
-/

public section

open Complex Equiv SimpleGraph TauCeti

namespace Papers.arxiv_2604_25829

section ExtremalGraph

/-- The $P_3^{\mathrm{ind}}$-extremal graph on `n` vertices (`main.tex:295`): the disjoint union
of `n / 4` copies of $K_4$ and one remainder clique $K_{n \% 4}$ on
`(Fin (n / 4) × Fin 4) ⊕ Fin (n % 4)`. -/
def pathThreeExtremalGraph (n : ℕ) :
    SimpleGraph ((Fin (n / 4) × Fin 4) ⊕ Fin (n % 4)) where
  Adj u v := match u, v with
    | .inl x, .inl y => x.1 = y.1 ∧ x.2 ≠ y.2
    | .inr a, .inr b => a ≠ b
    | _, _ => False
  symm := ⟨by
    rintro (x | a) (y | b) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (x | a) h
    · exact h.2 rfl
    · exact h rfl⟩

/-- Adjacency characterization for `pathThreeExtremalGraph`. -/
theorem pathThreeExtremalGraph_adj (n : ℕ)
    (u v : (Fin (n / 4) × Fin 4) ⊕ Fin (n % 4)) :
    (pathThreeExtremalGraph n).Adj u v ↔ match u, v with
      | .inl x, .inl y => x.1 = y.1 ∧ x.2 ≠ y.2
      | .inr a, .inr b => a ≠ b
      | _, _ => False := Iff.rfl

instance instDecidableRelPathThreeExtremalGraphAdj (n : ℕ) :
    DecidableRel (pathThreeExtremalGraph n).Adj := by
  intro u v
  rw [pathThreeExtremalGraph_adj]
  rcases u with x | a <;> rcases v with y | b <;> dsimp <;> infer_instance

@[simp]
theorem pathThreeExtremalGraph_adj_inl (n : ℕ) (x y : Fin (n / 4) × Fin 4) :
    (pathThreeExtremalGraph n).Adj (.inl x) (.inl y) ↔ x.1 = y.1 ∧ x.2 ≠ y.2 := Iff.rfl

@[simp]
theorem pathThreeExtremalGraph_adj_inr (n : ℕ) (a b : Fin (n % 4)) :
    (pathThreeExtremalGraph n).Adj (.inr a) (.inr b) ↔ a ≠ b := Iff.rfl

@[simp]
theorem pathThreeExtremalGraph_not_adj_inl_inr (n : ℕ) (x : Fin (n / 4) × Fin 4)
    (b : Fin (n % 4)) : ¬ (pathThreeExtremalGraph n).Adj (.inl x) (.inr b) := not_false

@[simp]
theorem pathThreeExtremalGraph_not_adj_inr_inl (n : ℕ) (a : Fin (n % 4))
    (y : Fin (n / 4) × Fin 4) : ¬ (pathThreeExtremalGraph n).Adj (.inr a) (.inl y) := not_false

private lemma card_pathThreeExtremalVert (n : ℕ) :
    Fintype.card ((Fin (n / 4) × Fin 4) ⊕ Fin (n % 4)) = n := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

private lemma natCard_pathThreeExtremalVert (n : ℕ) :
    Nat.card ((Fin (n / 4) × Fin 4) ⊕ Fin (n % 4)) = n := by
  rw [Nat.card_eq_fintype_card, card_pathThreeExtremalVert]

/-- Graph isomorphism between `pathThreeExtremalGraph n` and the `cliqueUnion` of `n / 4`
cliques of order `4` plus one clique of order `n % 4`. -/
def pathThreeExtremalGraphIsoCliqueUnion (n : ℕ) :
    pathThreeExtremalGraph n ≃g
      cliqueUnion
        (fun i : Option (Fin (n / 4)) ↦ match i with | some _ => 4 | none => n % 4) where
  toFun
    | .inl (i, a) => ⟨some i, a⟩
    | .inr r => ⟨none, r⟩
  invFun
    | ⟨some i, a⟩ => .inl (i, a)
    | ⟨none, r⟩ => .inr r
  left_inv := by rintro (⟨i, a⟩ | r) <;> rfl
  right_inv := by rintro ⟨i | _, x⟩ <;> rfl
  map_rel_iff' := by
    rintro (⟨i₁, a₁⟩ | r₁) (⟨i₂, a₂⟩ | r₂)
    · simp only [Equiv.coe_fn_mk, cliqueUnion_adj, pathThreeExtremalGraph_adj_inl, ne_eq,
        Sigma.mk.inj_iff, Option.some.injEq]
      exact ⟨fun ⟨hne, heq⟩ ↦ ⟨heq, fun ha ↦ hne ⟨heq, heq_of_eq ha⟩⟩,
        fun ⟨heq, ha⟩ ↦ ⟨fun ⟨_, h2⟩ ↦ ha (eq_of_heq h2), heq⟩⟩
    · simp [cliqueUnion_adj]
    · simp [cliqueUnion_adj]
    · simp [cliqueUnion_adj]

theorem pathThreeExtremalGraph_ncard_edgeSet (n : ℕ) :
    (pathThreeExtremalGraph n).edgeSet.ncard = 6 * (n / 4) + (n % 4).choose 2 := by
  classical
  let ns : Option (Fin (n / 4)) → ℕ
    | some _ => 4
    | none => n % 4
  have heq : (pathThreeExtremalGraph n).edgeSet.ncard = (cliqueUnion ns).edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (pathThreeExtremalGraphIsoCliqueUnion n).mapEdgeSet
  rw [heq, ← (cliqueUnion ns).coe_edgeFinset, Set.ncard_coe_finset,
    card_edgeFinset_cliqueUnion, Fintype.sum_option]
  simp only [ns, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h4 : Nat.choose 4 2 = 6 := by decide
  rw [h4]
  ring

end ExtremalGraph

section PlanarityAndFreeness

private def pathThreeBlockIdx (n : ℕ) : (Fin (n / 4) × Fin 4) ⊕ Fin (n % 4) → ℕ
  | .inl (i, _) => i.val
  | .inr _ => n / 4

private def pathThreeWithinBlock (n : ℕ) : (Fin (n / 4) × Fin 4) ⊕ Fin (n % 4) → Fin 4
  | .inl (_, a) => a
  | .inr r => Fin.castLE (Nat.mod_lt n (by decide)).le r

private lemma pathThreeBlockIdx_eq_of_adj {n : ℕ}
    {u v : (Fin (n / 4) × Fin 4) ⊕ Fin (n % 4)} (h : (pathThreeExtremalGraph n).Adj u v) :
    pathThreeBlockIdx n u = pathThreeBlockIdx n v := by
  rcases u with ⟨i₁, a₁⟩ | r₁ <;> rcases v with ⟨i₂, a₂⟩ | r₂
  · exact congrArg Fin.val h.1
  · exact h.elim
  · exact h.elim
  · rfl

private lemma pathThreeWithinBlock_ne_of_adj {n : ℕ}
    {u v : (Fin (n / 4) × Fin 4) ⊕ Fin (n % 4)} (h : (pathThreeExtremalGraph n).Adj u v) :
    pathThreeWithinBlock n u ≠ pathThreeWithinBlock n v := by
  rcases u with ⟨i₁, a₁⟩ | r₁ <;> rcases v with ⟨i₂, a₂⟩ | r₂
  · exact h.2
  · exact h.elim
  · exact h.elim
  · simp only [pathThreeWithinBlock]
    exact fun heq ↦ h (Fin.ext (by simpa [Fin.val_castLE] using congrArg Fin.val heq))

private lemma pathThree_eq_of_block_and_within {n : ℕ}
    {u v : (Fin (n / 4) × Fin 4) ⊕ Fin (n % 4)}
    (hb : pathThreeBlockIdx n u = pathThreeBlockIdx n v)
    (hw : pathThreeWithinBlock n u = pathThreeWithinBlock n v) : u = v := by
  rcases u with ⟨i₁, a₁⟩ | r₁ <;> rcases v with ⟨i₂, a₂⟩ | r₂
  · simp only [pathThreeBlockIdx] at hb
    simp only [pathThreeWithinBlock] at hw
    rw [Fin.ext hb, hw]
  · simp [pathThreeBlockIdx] at hb; omega
  · simp [pathThreeBlockIdx] at hb; omega
  · simp only [pathThreeWithinBlock] at hw
    exact congrArg Sum.inr (Fin.ext (by simpa [Fin.val_castLE] using congrArg Fin.val hw))

private noncomputable def pathThreePlanarVertex (n : ℕ)
    (u : (Fin (n / 4) × Fin 4) ⊕ Fin (n % 4)) : ℂ :=
  k4PlanarVertex (pathThreeWithinBlock n u) + ((10 * pathThreeBlockIdx n u : ℕ) : ℝ)

private lemma k4PlanarVertex_re_bounds (a : Fin 4) :
    0 ≤ (k4PlanarVertex a).re ∧ (k4PlanarVertex a).re ≤ 3 := by
  fin_cases a <;> simp

private lemma pathThreePlanarVertex_re_bounds {n : ℕ}
    (u : (Fin (n / 4) × Fin 4) ⊕ Fin (n % 4)) :
    10 * (pathThreeBlockIdx n u : ℝ) ≤ (pathThreePlanarVertex n u).re ∧
      (pathThreePlanarVertex n u).re ≤ 10 * (pathThreeBlockIdx n u : ℝ) + 3 := by
  have hb := k4PlanarVertex_re_bounds (pathThreeWithinBlock n u)
  simp only [pathThreePlanarVertex, Complex.add_re, Complex.ofReal_re, Nat.cast_mul,
    Nat.cast_ofNat]
  constructor <;> linarith

private lemma pathThreePlanarSegment_re_bounds {n : ℕ}
    {u v : (Fin (n / 4) × Fin 4) ⊕ Fin (n % 4)} (h : (pathThreeExtremalGraph n).Adj u v)
    (t : unitInterval) :
    10 * (pathThreeBlockIdx n u : ℝ) ≤
        (_root_.Path.segment (pathThreePlanarVertex n u) (pathThreePlanarVertex n v) t).re ∧
      (_root_.Path.segment (pathThreePlanarVertex n u) (pathThreePlanarVertex n v) t).re ≤
        10 * (pathThreeBlockIdx n u : ℝ) + 3 := by
  have hbu := pathThreePlanarVertex_re_bounds u
  have hbv := pathThreePlanarVertex_re_bounds v
  rw [pathThreeBlockIdx_eq_of_adj h] at hbu
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero, zero_mul]
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
  have ht1 : (0 : ℝ) ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  rw [pathThreeBlockIdx_eq_of_adj h]
  constructor <;> nlinarith

private lemma pathThreePlanarSegment_translate {n : ℕ}
    {u v : (Fin (n / 4) × Fin 4) ⊕ Fin (n % 4)} (h : (pathThreeExtremalGraph n).Adj u v)
    (t : unitInterval) :
    _root_.Path.segment (pathThreePlanarVertex n u) (pathThreePlanarVertex n v) t =
      _root_.Path.segment (k4PlanarVertex (pathThreeWithinBlock n u))
          (k4PlanarVertex (pathThreeWithinBlock n v)) t +
        ((10 * pathThreeBlockIdx n u : ℕ) : ℝ) := by
  rw [_root_.Path.segment_apply, _root_.Path.segment_apply,
    AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
  simp only [pathThreePlanarVertex, pathThreeBlockIdx_eq_of_adj h, Complex.real_smul]
  push_cast
  ring

private lemma pathThreePlanarVertex_injective (n : ℕ) :
    Function.Injective (pathThreePlanarVertex n) := by
  intro u v huv
  by_cases hb : pathThreeBlockIdx n u = pathThreeBlockIdx n v
  · have hsub : k4PlanarVertex (pathThreeWithinBlock n u) =
        k4PlanarVertex (pathThreeWithinBlock n v) := by
      have := huv
      simp only [pathThreePlanarVertex, hb] at this
      exact add_right_cancel this
    exact pathThree_eq_of_block_and_within hb
      (isPlanarDrawing_completeGraph_fin4.injective_vertex hsub)
  · exfalso
    have hre := congrArg Complex.re huv
    have hu := pathThreePlanarVertex_re_bounds u
    have hv := pathThreePlanarVertex_re_bounds v
    rcases lt_or_gt_of_ne hb with hlt | hgt
    · have : (pathThreeBlockIdx n u : ℝ) + 1 ≤ pathThreeBlockIdx n v := by exact_mod_cast hlt
      linarith
    · have : (pathThreeBlockIdx n v : ℝ) + 1 ≤ pathThreeBlockIdx n u := by exact_mod_cast hgt
      linarith

theorem isTopologicallyPlanar_pathThreeExtremalGraph (n : ℕ) :
    (pathThreeExtremalGraph n).IsTopologicallyPlanar := by
  let ν := pathThreePlanarVertex n
  have hν : Function.Injective ν := pathThreePlanarVertex_injective n
  have hD4 := isPlanarDrawing_completeGraph_fin4
  refine IsPlanarDrawing.of_unsymmetrized hν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v))
    (fun _ _ h ↦ _root_.Path.segment_injective_of_ne (hν.ne h.ne)) ?_ ?_
  · rintro u v huv w ⟨t, ht, htw⟩
    by_cases hb : pathThreeBlockIdx n u = pathThreeBlockIdx n w
    · have h1 := pathThreePlanarSegment_translate huv t
      have h2 : ν w = k4PlanarVertex (pathThreeWithinBlock n w) +
          ((10 * pathThreeBlockIdx n u : ℕ) : ℝ) := by
        simp only [ν, pathThreePlanarVertex, hb]
      exact hD4.vertex_notMem_image_Ioo (pathThreeWithinBlock_ne_of_adj huv)
        (pathThreeWithinBlock n w) ⟨t, ht, add_right_cancel (h1.symm.trans (htw.trans h2))⟩
    · have hre := congrArg Complex.re htw
      have hs := pathThreePlanarSegment_re_bounds huv t
      have hw := pathThreePlanarVertex_re_bounds w
      rcases lt_or_gt_of_ne hb with hlt | hgt
      · have : (pathThreeBlockIdx n u : ℝ) + 1 ≤ pathThreeBlockIdx n w := by exact_mod_cast hlt
        linarith
      · have : (pathThreeBlockIdx n w : ℝ) + 1 ≤ pathThreeBlockIdx n u := by exact_mod_cast hgt
        linarith
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨t₁, ht₁, hz₁⟩ ⟨t₂, ht₂, hz₂⟩
    by_cases hb : pathThreeBlockIdx n u₁ = pathThreeBlockIdx n u₂
    · have hne4 : s(pathThreeWithinBlock n u₁, pathThreeWithinBlock n v₁) ≠
          s(pathThreeWithinBlock n u₂, pathThreeWithinBlock n v₂) := by
        intro heq; apply hne
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
        · rw [pathThree_eq_of_block_and_within hb ha, pathThree_eq_of_block_and_within
            ((pathThreeBlockIdx_eq_of_adj h₁).symm.trans
              (hb.trans (pathThreeBlockIdx_eq_of_adj h₂))) hb']
        · rw [pathThree_eq_of_block_and_within (hb.trans (pathThreeBlockIdx_eq_of_adj h₂)) ha,
            pathThree_eq_of_block_and_within ((pathThreeBlockIdx_eq_of_adj h₁).symm.trans hb) hb',
            Sym2.eq_swap]
      have htr1 := pathThreePlanarSegment_translate h₁ t₁
      have htr2 := pathThreePlanarSegment_translate h₂ t₂
      rw [hb] at htr1
      have hz1' := add_right_cancel (htr1.symm.trans ((hz₁.trans hz₂.symm).trans htr2))
      exact Set.disjoint_left.mp (hD4.disjoint_image_Ioo (pathThreeWithinBlock_ne_of_adj h₁)
        (pathThreeWithinBlock_ne_of_adj h₂) hne4) ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hz1'.symm⟩
    · have hs1 := pathThreePlanarSegment_re_bounds h₁ t₁
      have hs2 := pathThreePlanarSegment_re_bounds h₂ t₂
      rw [hz₁] at hs1; rw [hz₂] at hs2
      rcases lt_or_gt_of_ne hb with hlt | hgt
      · have : (pathThreeBlockIdx n u₁ : ℝ) + 1 ≤ pathThreeBlockIdx n u₂ := by exact_mod_cast hlt
        linarith
      · have : (pathThreeBlockIdx n u₂ : ℝ) + 1 ≤ pathThreeBlockIdx n u₁ := by exact_mod_cast hgt
        linarith

/-- Characterization of $P_3^{\mathrm{ind}}$-freeness: every vertex's neighbors form a clique,
equivalently `a ~ b`, `b ~ c`, `a ≠ c` implies `a ~ c`. -/
theorem isInducedSubgraphFree_pathThree_iff {V : Type*} {G : SimpleGraph V} :
    G.IsInducedSubgraphFree (pathGraph 3) ↔
      ∀ ⦃a b c : V⦄, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c := by
  constructor
  · intro hfree a b c hab hbc hac
    by_contra hnac
    apply hfree
    let toFun : Fin 3 → V | 0 => a | 1 => b | 2 => c
    have hinj : Function.Injective toFun := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [toFun] at hij
      all_goals first
        | rfl | exact (hab.ne hij).elim | exact (hac hij).elim
        | exact (hab.ne hij.symm).elim | exact (hbc.ne hij).elim
        | exact (hac hij.symm).elim | exact (hbc.ne hij.symm).elim
    refine ⟨⟨⟨toFun, hinj⟩, ?_⟩⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [toFun, pathGraph_adj]
    all_goals first
      | exact iff_of_false (G.loopless.irrefl _) (by decide)
      | exact iff_of_true hab (by decide) | exact iff_of_true hab.symm (by decide)
      | exact iff_of_true hbc (by decide) | exact iff_of_true hbc.symm (by decide)
      | exact iff_of_false hnac (by decide)
      | exact iff_of_false (fun h ↦ hnac h.symm) (by decide)
  · intro hall ⟨f⟩
    have hab : G.Adj (f 0) (f 1) := f.map_rel_iff.mpr (by simp [pathGraph_adj])
    have hbc : G.Adj (f 1) (f 2) := f.map_rel_iff.mpr (by simp [pathGraph_adj])
    have hnac : ¬ G.Adj (f 0) (f 2) := fun h ↦ by
      have := f.map_rel_iff.mp h
      simp [pathGraph_adj] at this
    exact hnac (hall hab hbc (f.injective.ne (by decide)))

theorem isInducedSubgraphFree_pathThree_pathThreeExtremalGraph (n : ℕ) :
    (pathThreeExtremalGraph n).IsInducedSubgraphFree (pathGraph 3) := by
  rw [isInducedSubgraphFree_pathThree_iff]
  rintro (⟨i₁, a₁⟩ | r₁) (⟨i₂, a₂⟩ | r₂) (⟨i₃, a₃⟩ | r₃) hab hbc hac
  · simp only [pathThreeExtremalGraph_adj_inl] at hab hbc ⊢
    exact ⟨hab.1.trans hbc.1, fun h ↦ hac (by rw [hab.1, hbc.1, h])⟩
  · exfalso; exact hbc
  · exfalso; exact hab
  · exfalso; exact hab
  · exfalso; exact hab
  · exfalso; exact hab
  · exfalso; exact hbc
  · simp only [pathThreeExtremalGraph_adj_inr, ne_eq] at hac ⊢
    exact fun h ↦ hac (congrArg Sum.inr h)

end PlanarityAndFreeness

section UpperBoundAndUniqueness

private noncomputable def compSize {V : Type*} [Fintype V] {G : SimpleGraph V}
    (C : G.ConnectedComponent) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : V ↦ G.connectedComponentMk v = C).card

private noncomputable def countCompSize {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun C : G.ConnectedComponent ↦ compSize C = k).card

private lemma fin_heq_of_val_eq {a b : ℕ} {x : Fin a} {y : Fin b}
    (hab : a = b) (hval : x.1 = y.1) : HEq x y := by
  subst hab; exact heq_of_eq (Fin.ext hval)

private lemma adj_of_reachable_of_pathThree_free {V : Type*} {G : SimpleGraph V}
    (hfree : G.IsInducedSubgraphFree (pathGraph 3)) {u v : V} (hr : G.Reachable u v)
    (hne : u ≠ v) : G.Adj u v := by
  rw [isInducedSubgraphFree_pathThree_iff] at hfree
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact (hne rfl).elim
  | @cons u x v h _ ih =>
    by_cases hxv : x = v
    · subst hxv; exact h
    · exact hfree h (ih hxv) hne

private lemma connectedComponent_card_le_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (hfree : G.IsInducedSubgraphFree (pathGraph 3))
    (C : G.ConnectedComponent) : compSize C ≤ 4 := by
  classical
  rw [compSize]
  by_contra hgt
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq (by omega :
    5 ≤ (Finset.univ.filter fun v : V ↦ G.connectedComponentMk v = C).card)
  have hs' : s ≃ Fin 5 := Fintype.equivFinOfCardEq (by simp [hcard])
  let f : Copy (completeGraph (Fin 5)) G :=
    { toHom :=
        { toFun := fun i ↦ (hs'.symm i).1
          map_rel' := fun {i j} hij ↦ adj_of_reachable_of_pathThree_free hfree
            (ConnectedComponent.exact ((Finset.mem_filter.mp (hs (hs'.symm i).2)).2.trans
              (Finset.mem_filter.mp (hs (hs'.symm j).2)).2.symm))
            fun h ↦ hij (hs'.symm.injective (Subtype.ext h)) }
      injective' := fun i j hij ↦ hs'.symm.injective (Subtype.ext hij) }
  exact not_isTopologicallyPlanar_completeGraph_fin5 (f.isTopologicallyPlanar hpl)

private noncomputable def isoCliqueUnionOfPathThreeFree {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hfree : G.IsInducedSubgraphFree (pathGraph 3)) :
    G ≃g cliqueUnion (fun C : G.ConnectedComponent ↦ compSize C) := by
  classical
  have hcard : ∀ C : G.ConnectedComponent,
      Fintype.card {v : V // G.connectedComponentMk v = C} = compSize C := fun C ↦ by
    rw [Fintype.card_subtype]; simp only [compSize]
  let ψ : V ≃ Σ C : G.ConnectedComponent, Fin (compSize C) :=
    (Equiv.sigmaFiberEquiv G.connectedComponentMk).symm.trans
      (Equiv.sigmaCongrRight fun C ↦ Fintype.equivFinOfCardEq (hcard C))
  exact
    { toEquiv := ψ
      map_rel_iff' := fun {u v} ↦ by
        simp only [cliqueUnion_adj]
        have h1 : (ψ u).1 = G.connectedComponentMk u := rfl
        have h2 : (ψ v).1 = G.connectedComponentMk v := rfl
        rw [h1, h2]
        exact ⟨fun ⟨hne, hc⟩ ↦ adj_of_reachable_of_pathThree_free hfree
            (ConnectedComponent.exact hc) (fun h ↦ hne (congrArg ψ h)),
          fun huv ↦ ⟨fun h ↦ huv.ne (ψ.injective h), ConnectedComponent.sound huv.reachable⟩⟩ }

private lemma component_sum_split {ι : Type*} [Fintype ι] (ns : ι → ℕ)
    (h14 : ∀ i, 1 ≤ ns i ∧ ns i ≤ 4) (f : ℕ → ℕ) :
    ∑ i : ι, f (ns i) =
      (Finset.univ.filter fun i ↦ ns i = 1).card * f 1 +
      (Finset.univ.filter fun i ↦ ns i = 2).card * f 2 +
      (Finset.univ.filter fun i ↦ ns i = 3).card * f 3 +
      (Finset.univ.filter fun i ↦ ns i = 4).card * f 4 := by
  have hpt : ∀ i : ι, f (ns i) =
      (if ns i = 1 then f 1 else 0) + (if ns i = 2 then f 2 else 0) +
      (if ns i = 3 then f 3 else 0) + (if ns i = 4 then f 4 else 0) := by
    intro i; obtain ⟨hlo, hhi⟩ := h14 i
    rcases (by omega : ns i = 1 ∨ ns i = 2 ∨ ns i = 3 ∨ ns i = 4) with h | h | h | h <;> simp [h]
  have hsum : ∀ k : ℕ, ∑ i : ι, (if ns i = k then f k else 0) =
      (Finset.univ.filter fun i ↦ ns i = k).card * f k := fun k ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  simp_rw [hpt, Finset.sum_add_distrib]
  rw [hsum 1, hsum 2, hsum 3, hsum 4]

private lemma component_counts_bound {a₁ a₂ a₃ a₄ n e : ℕ}
    (hn : a₁ + 2 * a₂ + 3 * a₃ + 4 * a₄ = n) (he : a₂ + 3 * a₃ + 6 * a₄ = e) :
    e ≤ 6 * (n / 4) + (n % 4).choose 2 ∧
      (e = 6 * (n / 4) + (n % 4).choose 2 → a₄ = n / 4 ∧
        (n % 4 = 0 → a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0) ∧
        (n % 4 = 1 → a₁ = 1 ∧ a₂ = 0 ∧ a₃ = 0) ∧
        (n % 4 = 2 → a₁ = 0 ∧ a₂ = 1 ∧ a₃ = 0) ∧
        (n % 4 = 3 → a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 1)) := by
  have hr : n % 4 < 4 := Nat.mod_lt n (by decide)
  have hdiv : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
  interval_cases hrem : n % 4
  · have hc : Nat.choose 0 2 = 0 := rfl
    rw [hc, add_zero]
    exact ⟨by omega, fun heq ↦ ⟨by omega, fun _ ↦ ⟨by omega, by omega, by omega⟩,
      fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩⟩
  · have hc : Nat.choose 1 2 = 0 := rfl
    rw [hc, add_zero]
    have hge : 3 ≤ 3 * a₁ + 4 * a₂ + 3 * a₃ := by
      by_contra hlt; have : a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 := ⟨by omega, by omega, by omega⟩; omega
    refine ⟨by omega, fun heq ↦ ?_⟩
    have h3 : 3 * a₁ + 4 * a₂ + 3 * a₃ = 3 := by omega
    have h20 : a₂ = 0 := by omega
    have h30 : a₃ = 0 := by by_contra; omega
    exact ⟨by omega, fun h ↦ by omega, fun _ ↦ ⟨by omega, h20, h30⟩,
      fun h ↦ by omega, fun h ↦ by omega⟩
  · have hc : Nat.choose 2 2 = 1 := rfl
    rw [hc]
    have hge : 4 ≤ 3 * a₁ + 4 * a₂ + 3 * a₃ := by
      by_contra hlt
      have h20 : a₂ = 0 := by omega
      omega
    refine ⟨by omega, fun heq ↦ ?_⟩
    have h4 : 3 * a₁ + 4 * a₂ + 3 * a₃ = 4 := by omega
    exact ⟨by omega, fun h ↦ by omega, fun h ↦ by omega,
      fun _ ↦ ⟨by omega, by omega, by omega⟩, fun h ↦ by omega⟩
  · have hc : Nat.choose 3 2 = 3 := by decide
    rw [hc]
    have hge : 3 ≤ 3 * a₁ + 4 * a₂ + 3 * a₃ := by
      by_contra hlt; have : a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 := ⟨by omega, by omega, by omega⟩; omega
    refine ⟨by omega, fun heq ↦ ?_⟩
    have h3 : 3 * a₁ + 4 * a₂ + 3 * a₃ = 3 := by omega
    have h20 : a₂ = 0 := by omega
    have h10 : a₁ = 0 := by by_contra; omega
    exact ⟨by omega, fun h ↦ by omega, fun h ↦ by omega,
      fun h ↦ by omega, fun _ ↦ ⟨h10, h20, by omega⟩⟩

private lemma compSize_one_le_le_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (hfree : G.IsInducedSubgraphFree (pathGraph 3))
    (C : G.ConnectedComponent) : 1 ≤ compSize C ∧ compSize C ≤ 4 := by
  classical
  refine ⟨?_, connectedComponent_card_le_four hpl hfree C⟩
  rw [compSize]
  exact Finset.card_pos.mpr ⟨C.exists_rep.choose,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.exists_rep.choose_spec⟩⟩

private lemma pathThree_component_counts {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (hfree : G.IsInducedSubgraphFree (pathGraph 3)) :
    countCompSize G 1 + 2 * countCompSize G 2 + 3 * countCompSize G 3 +
      4 * countCompSize G 4 = Nat.card V ∧
    countCompSize G 2 + 3 * countCompSize G 3 + 6 * countCompSize G 4 = G.edgeSet.ncard := by
  classical
  let ns : G.ConnectedComponent → ℕ := fun C ↦ compSize C
  have h14 := compSize_one_le_le_four hpl hfree
  have iso := isoCliqueUnionOfPathThreeFree hfree
  have hV : ∑ C : G.ConnectedComponent, ns C = Nat.card V := by
    rw [← card_cliqueUnion_verts ns, ← Fintype.card_congr iso.toEquiv, Nat.card_eq_fintype_card]
  have hE : ∑ C : G.ConnectedComponent, (ns C).choose 2 = G.edgeSet.ncard := by
    rw [← card_edgeFinset_cliqueUnion ns, ← Set.ncard_coe_finset,
      (cliqueUnion ns).coe_edgeFinset, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr iso.mapEdgeSet).symm
  have hV' := component_sum_split ns h14 (fun k : ℕ ↦ k)
  have hE' := component_sum_split ns h14 (fun k ↦ k.choose 2)
  have hc1 : Nat.choose 1 2 = 0 := rfl
  have hc2 : Nat.choose 2 2 = 1 := rfl
  have hc3 : Nat.choose 3 2 = 3 := by decide
  have hc4 : Nat.choose 4 2 = 6 := by decide
  have hcnt : ∀ k, (Finset.univ.filter fun C : G.ConnectedComponent ↦ ns C = k).card =
      countCompSize G k := fun k ↦ by
    simp only [countCompSize, ns]
  constructor
  · rw [← hV, hV', hcnt 1, hcnt 2, hcnt 3, hcnt 4]; ring
  · rw [← hE, hE', hcnt 1, hcnt 2, hcnt 3, hcnt 4, hc1, hc2, hc3, hc4]; ring

/-- **Upper bound (`Theorem \ref{P3}`)**: every finite topologically planar
$P_3^{\mathrm{ind}}$-free graph on `V` has at most
`6 * (Nat.card V / 4) + (Nat.card V % 4).choose 2` edges (`main.tex:285-296, 576-578`). -/
theorem ncard_edgeSet_pathThree_free_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (hfree : G.IsInducedSubgraphFree (pathGraph 3)) :
    G.edgeSet.ncard ≤ 6 * (Nat.card V / 4) + (Nat.card V % 4).choose 2 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨hV, hE⟩ := pathThree_component_counts hpl hfree
  exact (component_counts_bound hV hE).1

/-- **Uniqueness (`Theorem \ref{P3}`)**: any finite topologically planar $P_3^{\mathrm{ind}}$-free
graph attaining `6 * (Nat.card V / 4) + (Nat.card V % 4).choose 2` edges is isomorphic to
`pathThreeExtremalGraph (Nat.card V)` (`main.tex:295`). -/
theorem iso_pathThreeExtremalGraph_of_ncard_edgeSet_eq {V : Type*} [Finite V]
    {G : SimpleGraph V} (hpl : G.IsTopologicallyPlanar)
    (hfree : G.IsInducedSubgraphFree (pathGraph 3))
    (heq : G.edgeSet.ncard = 6 * (Nat.card V / 4) + (Nat.card V % 4).choose 2) :
    Nonempty (G ≃g pathThreeExtremalGraph (Nat.card V)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let n := Nat.card V
  obtain ⟨hV, hE⟩ := pathThree_component_counts hpl hfree
  obtain ⟨ha4, hm0, hm1, hm2, hm3⟩ := (component_counts_bound hV hE).2 heq
  let C4 : Finset G.ConnectedComponent := Finset.univ.filter fun C ↦ compSize C = 4
  have hC4 : C4.card = n / 4 := by rw [← ha4, countCompSize]
  have e4 : {C : G.ConnectedComponent // C ∈ C4} ≃ Fin (n / 4) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hC4)
  have h14 := compSize_one_le_le_four hpl hfree
  have hno : ∀ k : ℕ, countCompSize G k = 0 → ∀ C : G.ConnectedComponent, compSize C ≠ k := by
    intro k hk C hC
    have hpos : 0 < countCompSize G k := by
      rw [countCompSize]
      exact Finset.card_pos.mpr ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩⟩
    omega
  have hrem : ∀ C : G.ConnectedComponent,
      compSize C = 4 ∨ (n % 4 ≠ 0 ∧ compSize C = n % 4) := by
    intro C; have hns := h14 C; have hr := Nat.mod_lt n (by decide : 0 < 4)
    interval_cases hmod : n % 4
    · obtain ⟨h1, h2, h3⟩ := hm0 rfl
      left; have := hno 1 h1 C; have := hno 2 h2 C; have := hno 3 h3 C; omega
    · obtain ⟨_, h2, h3⟩ := hm1 rfl; have := hno 2 h2 C; have := hno 3 h3 C
      rcases (by omega : compSize C = 4 ∨ compSize C = 1) with h4 | h1'
      · exact Or.inl h4
      · exact Or.inr ⟨by decide, h1'⟩
    · obtain ⟨h1, _, h3⟩ := hm2 rfl; have := hno 1 h1 C; have := hno 3 h3 C
      rcases (by omega : compSize C = 4 ∨ compSize C = 2) with h4 | h2'
      · exact Or.inl h4
      · exact Or.inr ⟨by decide, h2'⟩
    · obtain ⟨h1, h2, _⟩ := hm3 rfl; have := hno 1 h1 C; have := hno 2 h2 C
      rcases (by omega : compSize C = 4 ∨ compSize C = 3) with h4 | h3'
      · exact Or.inl h4
      · exact Or.inr ⟨by decide, h3'⟩
  have huniqRem : ∀ (h0 : n % 4 ≠ 0), ∃! C : G.ConnectedComponent, compSize C = n % 4 := by
    intro h0
    let Cr : Finset G.ConnectedComponent := Finset.univ.filter fun C ↦ compSize C = n % 4
    have hcard1 : Cr.card = 1 := by
      have hr := Nat.mod_lt n (by decide : 0 < 4)
      have hcnt : Cr.card = countCompSize G (n % 4) := by rw [countCompSize]
      rw [hcnt]
      interval_cases hmod : n % 4
      · exact (h0 rfl).elim
      · exact (hm1 rfl).1
      · exact (hm2 rfl).2.1
      · exact (hm3 rfl).2.2
    obtain ⟨C, hC⟩ := Finset.card_eq_one.mp hcard1
    have hmemC : C ∈ Cr := by rw [hC]; exact Finset.mem_singleton_self C
    exact ⟨C, (Finset.mem_filter.mp hmemC).2, fun D hD ↦
      Finset.mem_singleton.mp (by rw [← hC]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩)⟩
  have hcomp_iso : Nonempty (cliqueUnion (fun C : G.ConnectedComponent ↦ compSize C) ≃g
      pathThreeExtremalGraph n) := by
    refine ⟨{
      toFun := fun ⟨C, x⟩ ↦
        if h4 : compSize C = 4 then
          .inl (e4 ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩⟩, Fin.cast h4 x)
        else
          have hr : n % 4 ≠ 0 ∧ compSize C = n % 4 := (hrem C).resolve_left h4
          .inr (Fin.cast hr.2 x)
      invFun := fun
        | .inl (i, a) =>
          ⟨(e4.symm i).1, Fin.cast (Finset.mem_filter.mp (e4.symm i).2).2.symm a⟩
        | .inr r =>
          have h0 : n % 4 ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt r.isLt)
          ⟨(huniqRem h0).choose, Fin.cast (huniqRem h0).choose_spec.1.symm r⟩
      left_inv := by
        rintro ⟨C, x⟩; dsimp only [Equiv.coe_fn_mk]
        split_ifs with h4
        · have hsub := e4.symm_apply_apply ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩⟩
          have hC : (e4.symm (e4 ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩⟩)).1 = C :=
            congrArg Subtype.val hsub
          exact Sigma.ext hC (fin_heq_of_val_eq (congrArg compSize hC) rfl)
        · have hr : n % 4 ≠ 0 ∧ compSize C = n % 4 := (hrem C).resolve_left h4
          have h0 : n % 4 ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt (Fin.cast hr.2 x).isLt)
          have hC : (huniqRem h0).choose = C := ((huniqRem h0).choose_spec.2 C hr.2).symm
          exact Sigma.ext hC (fin_heq_of_val_eq (congrArg compSize hC) rfl)
      right_inv := by
        rintro (⟨i, a⟩ | r)
        · dsimp only [Equiv.coe_fn_mk]
          have h4 : compSize (e4.symm i).1 = 4 := (Finset.mem_filter.mp (e4.symm i).2).2
          rw [dite_eq_left h4]; congr 1
          have hmem : (⟨(e4.symm i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩⟩ :
              {C // C ∈ C4}) = e4.symm i := Subtype.ext rfl
          rw [hmem, e4.apply_symm_apply]; exact Prod.ext rfl (Fin.ext rfl)
        · dsimp only [Equiv.coe_fn_mk]
          have h0 : n % 4 ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt r.isLt)
          have hns : compSize (huniqRem h0).choose = n % 4 := (huniqRem h0).choose_spec.1
          have hne4 : ¬ compSize (huniqRem h0).choose = 4 := by
            have := Nat.mod_lt n (by decide : 0 < 4); omega
          rw [dite_eq_right hne4]; exact congrArg Sum.inr (Fin.ext rfl)
      map_rel_iff' := by
        rintro ⟨C₁, x₁⟩ ⟨C₂, x₂⟩; dsimp only [Equiv.coe_fn_mk]
        split_ifs with h1 h2 h2
        · simp only [pathThreeExtremalGraph_adj_inl, cliqueUnion_adj, ne_eq]
          have he4_inj : e4 ⟨C₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩ =
              e4 ⟨C₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩ ↔ C₁ = C₂ :=
            ⟨fun h ↦ congrArg Subtype.val (e4.injective h), fun h ↦ by subst h; rfl⟩
          rw [he4_inj]
          refine ⟨fun ⟨hC, hx⟩ ↦ ⟨fun heq ↦ hx (by subst hC; cases heq; rfl), hC⟩,
            fun ⟨hne, hC⟩ ↦ ⟨hC, fun hx ↦ hne ?_⟩⟩
          exact Sigma.ext hC (fin_heq_of_val_eq (congrArg compSize hC) (congrArg Fin.val hx))
        · have hC : C₁ ≠ C₂ := fun h ↦ h2 (h ▸ h1)
          simp [cliqueUnion_adj, hC]
        · have hC : C₁ ≠ C₂ := fun h ↦ h1 (h.symm ▸ h2)
          simp [cliqueUnion_adj, hC]
        · have hr1 := (hrem C₁).resolve_left h1; have hr2 := (hrem C₂).resolve_left h2
          have hC : C₁ = C₂ := ((huniqRem hr1.1).choose_spec.2 C₁ hr1.2).trans
            ((huniqRem hr1.1).choose_spec.2 C₂ hr2.2).symm
          simp only [pathThreeExtremalGraph_adj_inr, cliqueUnion_adj, ne_eq, hC, and_true]
          exact ⟨fun hx heq ↦ hx (by cases heq; rfl), fun hne hx ↦ by
            have hval : x₁.1 = x₂.1 := congrArg Fin.val hx
            subst hC; exact hne (Sigma.ext rfl (heq_of_eq (Fin.ext hval)))⟩ }⟩
  exact ⟨(isoCliqueUnionOfPathThreeFree hfree).trans hcomp_iso.some⟩

end UpperBoundAndUniqueness

section MainTheorem

/-- **Theorem 1.2 (`\label{P3}`, exact formula)**: for every `n : ℕ`,
$\mathrm{ex}_{\mathcal{P}}(n, P_3^{\mathrm{ind}}) = 6 \lfloor n / 4 \rfloor + \binom{n \% 4}{2}$
(`main.tex:285-296, 576-578`). -/
theorem inducedPlanarExtremalNumber_pathThree (n : ℕ) :
    inducedPlanarExtremalNumber n (pathGraph 3) = 6 * (n / 4) + (n % 4).choose 2 := by
  refine le_antisymm ?_ ?_
  · rw [inducedPlanarExtremalNumber_le_iff]
    intro G hpl hfree
    have h := ncard_edgeSet_pathThree_free_le hpl hfree
    rwa [Nat.card_fin] at h
  · exact le_inducedPlanarExtremalNumber_of_exists (natCard_pathThreeExtremalVert n)
      (isTopologicallyPlanar_pathThreeExtremalGraph n)
      (isInducedSubgraphFree_pathThree_pathThreeExtremalGraph n)
      (pathThreeExtremalGraph_ncard_edgeSet n).ge

/-- Residue-class form of **Theorem 1.2 (`\label{P3}`)** matching `main.tex:288-291`:
* `n % 4 = 0`: `6 * n / 4`
* `n % 4 = 1`: `6 * (n - 1) / 4`
* `n % 4 = 2`: `6 * (n - 2) / 4 + 1`
* `n % 4 = 3`: `6 * (n - 3) / 4 + 3` -/
theorem inducedPlanarExtremalNumber_pathThree_mod_four (n : ℕ) :
    (n % 4 = 0 → inducedPlanarExtremalNumber n (pathGraph 3) = 6 * n / 4) ∧
    (n % 4 = 1 → inducedPlanarExtremalNumber n (pathGraph 3) = 6 * (n - 1) / 4) ∧
    (n % 4 = 2 → inducedPlanarExtremalNumber n (pathGraph 3) = 6 * (n - 2) / 4 + 1) ∧
    (n % 4 = 3 → inducedPlanarExtremalNumber n (pathGraph 3) = 6 * (n - 3) / 4 + 3) := by
  rw [inducedPlanarExtremalNumber_pathThree]
  have h3 : Nat.choose 3 2 = 3 := by decide
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;> rw [h]
  · simp; omega
  · simp; omega
  · simp; omega
  · rw [h3]; simp; omega

/-- **Theorem 1.2 (`\label{P3}`, uniqueness)**: a finite graph `G` on `V` is
`IsInducedPlanarExtremal` for forbidding $P_3^{\mathrm{ind}}$ if and only if `G` is isomorphic to
`pathThreeExtremalGraph (Nat.card V)` (`main.tex:295`). -/
theorem isInducedPlanarExtremal_pathThree_iff_iso {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.IsInducedPlanarExtremal (pathGraph 3) ↔
      Nonempty (G ≃g pathThreeExtremalGraph (Nat.card V)) := by
  constructor
  · rintro ⟨hpl, hfree, hmax⟩
    let _ : Fintype V := Fintype.ofFinite V
    have hcard : Fintype.card V =
        Fintype.card ((Fin (Nat.card V / 4) × Fin 4) ⊕ Fin (Nat.card V % 4)) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, natCard_pathThreeExtremalVert]
    let e : V ≃ (Fin (Nat.card V / 4) × Fin 4) ⊕ Fin (Nat.card V % 4) :=
      Fintype.equivOfCardEq hcard
    let G' : SimpleGraph V := (pathThreeExtremalGraph (Nat.card V)).comap e
    let iso' : G' ≃g pathThreeExtremalGraph (Nat.card V) :=
      { toEquiv := e, map_rel_iff' := Iff.rfl }
    have hedge' : G'.edgeSet.ncard = 6 * (Nat.card V / 4) + (Nat.card V % 4).choose 2 := by
      rw [← Nat.card_coe_set_eq, Nat.card_congr iso'.mapEdgeSet, Nat.card_coe_set_eq,
        pathThreeExtremalGraph_ncard_edgeSet]
    have hge : 6 * (Nat.card V / 4) + (Nat.card V % 4).choose 2 ≤ G.edgeSet.ncard :=
      hedge'.symm.le.trans (hmax G'
        (iso'.isTopologicallyPlanar_iff.mpr (isTopologicallyPlanar_pathThreeExtremalGraph _))
        ((iso'.isInducedSubgraphFree_iff_left _).mpr
          (isInducedSubgraphFree_pathThree_pathThreeExtremalGraph _)))
    exact iso_pathThreeExtremalGraph_of_ncard_edgeSet_eq hpl hfree
      (le_antisymm (ncard_edgeSet_pathThree_free_le hpl hfree) hge)
  · rintro ⟨iso⟩
    refine ⟨iso.isTopologicallyPlanar_iff.mpr (isTopologicallyPlanar_pathThreeExtremalGraph _),
      (iso.isInducedSubgraphFree_iff_left _).mpr
        (isInducedSubgraphFree_pathThree_pathThreeExtremalGraph _),
      fun G' hpl' hfree' ↦ ?_⟩
    have hedge : G.edgeSet.ncard = 6 * (Nat.card V / 4) + (Nat.card V % 4).choose 2 := by
      rw [← Nat.card_coe_set_eq, Nat.card_congr iso.mapEdgeSet, Nat.card_coe_set_eq,
        pathThreeExtremalGraph_ncard_edgeSet]
    exact (ncard_edgeSet_pathThree_free_le hpl' hfree').trans hedge.symm.le

end MainTheorem

end Papers.arxiv_2604_25829
