module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chakshu Gupta, "Height functions on the $m
   \times n$ Miura-ori flip graph: degree sequence and diameter", arXiv:2606.22614,
   https://arxiv.org/abs/2606.22614. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22614.Method
public import Papers.arxiv_2606_22614.Defs
public import PaperLib.Combinatorics.OrigamiFlatFold.MiuraOri
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Low-Degree Sequence and Three-Row Vertex Count of the Miura-Ori Flip Graph

Formalization of the minimum-degree bound, degree-$2$ and degree-$3$ counts, degree-$4$
extremum characterization, and the $3$-row OEIS `A052913` vertex-count recurrence from
Section 3 of Chakshu Gupta, *Height functions on the $m \times n$ Miura-ori
flip graph: degree sequence and diameter* (`arXiv:2606.22614v2`).

## Main declarations

- **Minimum degree (Lemma 3.1)**:
  `Papers.«arxiv-2606.22614».exists_strictLocalMax_and_strictLocalMin`,
  `Papers.«arxiv-2606.22614».two_le_degree_heightFlipGraph`,
  `Papers.«arxiv-2606.22614».degree_heightFlipGraph_standard_eq_two`,
  `Papers.«arxiv-2606.22614».two_le_degree_miuraOrigamiFlipGraph`,
  `Papers.«arxiv-2606.22614».exists_degree_two_miuraOrigamiFlipGraph`,
  `Papers.«arxiv-2606.22614».not_exists_degree_two_miuraOrigamiFlipGraph_one_three`.
- **Degree-2 vertices (Theorem 3.2)**:
  `Papers.«arxiv-2606.22614».degree_eq_two_iff_cornerGradient`,
  `Papers.«arxiv-2606.22614».card_degree_two_heightFlipGraph`,
  `Papers.«arxiv-2606.22614».card_degree_two_miuraOrigamiFlipGraph`.
- **Degree-3 count (Theorem 3.3)**:
  `Papers.«arxiv-2606.22614».degree_eq_three_iff`,
  `Papers.«arxiv-2606.22614».card_degree_three_heightFlipGraph`,
  `Papers.«arxiv-2606.22614».card_degree_three_miuraOrigamiFlipGraph`.
- **Degree-4 characterization (Theorem 3.4)**:
  `Papers.«arxiv-2606.22614».degree_eq_four_iff_two_min_two_max`,
  `Papers.«arxiv-2606.22614».not_cone_not_antiCone_of_degree_four`,
  `Papers.«arxiv-2606.22614».degree_miuraOrigamiFlipGraph_eq_four_iff_two_min_two_max`,
  `Papers.«arxiv-2606.22614».not_cone_not_antiCone_of_degree_miuraOrigamiFlipGraph_eq_four`.
- **Three-row vertex count (Remark 3.13, OEIS `A052913`)**:
  `Papers.«arxiv-2606.22614».isStraightLastCol`,
  `Papers.«arxiv-2606.22614».straightCountThree`,
  `Papers.«arxiv-2606.22614».bentCountThree`,
  `Papers.«arxiv-2606.22614».card_rectGridHeightFn_three`,
  `Papers.«arxiv-2606.22614».card_miuraOri_three`.

## Source correspondence

- `main.tex` (`arXiv:2606.22614v2`, Section 3):
  Lemma 3.1, Theorem 3.2, Theorem 3.3, Theorem 3.4,
  Remark 3.13.

## Formalization notes

- On the `1 × 3` strip (`m * n = 3`), Lemma 3.1's claim that degree `2` occurs
  in $\mathrm{OFG}(M_{m,n})$ fails (`\mathrm{OFG}(M_{1,3}) \cong K_4` is `3`-regular; see
  `not_exists_degree_two_miuraOrigamiFlipGraph_one_three`). Degree `2` attainment holds for all
  `m, n ≥ 2` on `OrigamiFlatFold.miuraOrigamiFlipGraph` and for all `m * n ≥ 3` on
  `Combinatorics.Grid.heightFlipGraph`.

All results hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_22614

open Combinatorics.Grid OrigamiFlatFold

section MinimumDegree

/-- On every nonempty `m × n` grid, every `RectGridHeightFn` attains at least one strict local
maximum and at least one strict local minimum (at global extrema). -/
theorem exists_strictLocalMax_and_strictLocalMin {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : RectGridHeightFn m n) :
    ∃ q p : Fin m × Fin n, IsStrictLocalMax h q ∧ IsStrictLocalMin h p := by
  have hne : (Finset.univ : Finset (Fin m × Fin n)).Nonempty :=
    ⟨(⟨0, hm⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
  obtain ⟨q, _, hq⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m × Fin n)) h hne
  obtain ⟨p, _, hp⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m × Fin n)) h hne
  refine ⟨q, p, ?_, ?_⟩
  · rw [isStrictLocalMax_iff]
    intro u hu
    have hle : h u ≤ h q := hq u (Finset.mem_univ u)
    have h1 := isHeightFn_iff.mp h.isHeight hu
    omega
  · rw [isStrictLocalMin_iff]
    intro u hu
    have hle : h p ≤ h u := hp u (Finset.mem_univ u)
    have h1 := isHeightFn_iff.mp h.isHeight hu
    omega

/-- Every `RectGridHeightFn` on a nonempty grid has at least one strict local maximum. -/
lemma one_le_card_strictLocalMaxSet {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : RectGridHeightFn m n) :
    1 ≤ (strictLocalMaxSet h).card := by
  obtain ⟨q, _, hq, _⟩ := exists_strictLocalMax_and_strictLocalMin hm hn h
  exact Finset.card_pos.mpr ⟨q, mem_strictLocalMaxSet_iff.mpr hq⟩

/-- Every `RectGridHeightFn` on a nonempty grid has at least one strict local minimum. -/
lemma one_le_card_strictLocalMinSet {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : RectGridHeightFn m n) :
    1 ≤ (strictLocalMinSet h).card := by
  obtain ⟨_, p, _, hp⟩ := exists_strictLocalMax_and_strictLocalMin hm hn h
  exact Finset.card_pos.mpr ⟨p, mem_strictLocalMinSet_iff.mpr hp⟩

/-- When `2 ≤ m * n`, every `RectGridHeightFn` has at least `2` strict local extrema. -/
lemma two_le_card_strictLocalExtremaSet {m n : ℕ} (hmn : 2 ≤ m * n)
    (h : RectGridHeightFn m n) :
    2 ≤ (strictLocalExtremaSet h).card := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hmn
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hmn
  rw [card_strictLocalExtremaSet_eq hmn]
  have h1 := one_le_card_strictLocalMaxSet hm hn h
  have h2 := one_le_card_strictLocalMinSet hm hn h
  omega

/-- **Minimum degree (Lemma 3.1 on `heightFlipGraph`)**: for `3 ≤ m * n`, every
vertex in `Combinatorics.Grid.heightFlipGraph` has degree at least `2`. -/
theorem two_le_degree_heightFlipGraph {m n : ℕ} (hmn : 3 ≤ m * n) (h : RectGridHeightFn m n) :
    2 ≤ (heightFlipGraph m n).degree h := by
  rw [degree_heightFlipGraph_eq_card_strictLocalExtremaSet hmn]
  exact two_le_card_strictLocalExtremaSet (by omega) h

/-- **Minimum degree attainment (Lemma 3.1 on `heightFlipGraph`)**: for all
`3 ≤ m * n`, the standard gradient `(i, j) ↦ i + j` has degree `2` in
`Combinatorics.Grid.heightFlipGraph`. -/
theorem degree_heightFlipGraph_standard_eq_two {m n : ℕ} (hmn : 3 ≤ m * n) :
    (heightFlipGraph m n).degree (RectGridHeightFn.standard m n) = 2 := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hmn
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hmn
  have hmin : strictLocalMinSet (RectGridHeightFn.standard m n) = {(⟨0, hm⟩, ⟨0, hn⟩)} := by
    ext v
    rw [mem_strictLocalMinSet_iff, isStrictLocalMin_iff, Finset.mem_singleton]
    constructor
    · intro hv
      have hv1 : v.1.1 = 0 := by
        by_contra hne
        let u : Fin m × Fin n := (⟨v.1.1 - 1, by omega⟩, v.2)
        have hadj : (rectGridGraph m n).Adj v u :=
          rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inr (by dsimp [u]; omega)⟩)
        have hu := hv u hadj
        simp only [RectGridHeightFn.standard_apply, u] at hu
        omega
      have hv2 : v.2.1 = 0 := by
        by_contra hne
        let u : Fin m × Fin n := (v.1, ⟨v.2.1 - 1, by omega⟩)
        have hadj : (rectGridGraph m n).Adj v u :=
          rectGridGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inr (by dsimp [u]; omega)⟩)
        have hu := hv u hadj
        simp only [RectGridHeightFn.standard_apply, u] at hu
        omega
      exact Prod.ext (Fin.ext hv1) (Fin.ext hv2)
    · rintro rfl u hu
      rw [rectGridGraph_adj, rectGridDist_def] at hu
      simp only [RectGridHeightFn.standard_apply] at hu ⊢
      omega
  have hmax : strictLocalMaxSet (RectGridHeightFn.standard m n) =
      {(⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)} := by
    ext v
    rw [mem_strictLocalMaxSet_iff, isStrictLocalMax_iff, Finset.mem_singleton]
    constructor
    · intro hv
      have hv1 : v.1.1 = m - 1 := by
        by_contra hne
        have h1lt := v.1.isLt
        let u : Fin m × Fin n := (⟨v.1.1 + 1, by omega⟩, v.2)
        have hadj : (rectGridGraph m n).Adj v u :=
          rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩)
        have hu := hv u hadj
        simp only [RectGridHeightFn.standard_apply, u] at hu
        omega
      have hv2 : v.2.1 = n - 1 := by
        by_contra hne
        have h2lt := v.2.isLt
        let u : Fin m × Fin n := (v.1, ⟨v.2.1 + 1, by omega⟩)
        have hadj : (rectGridGraph m n).Adj v u :=
          rectGridGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
        have hu := hv u hadj
        simp only [RectGridHeightFn.standard_apply, u] at hu
        omega
      exact Prod.ext (Fin.ext hv1) (Fin.ext hv2)
    · rintro rfl u hu
      rw [rectGridGraph_adj, rectGridDist_def] at hu
      have h1lt := u.1.isLt
      have h2lt := u.2.isLt
      simp only [RectGridHeightFn.standard_apply] at hu ⊢
      omega
  rw [degree_heightFlipGraph_eq_card_strictLocalExtremaSet hmn,
    card_strictLocalExtremaSet_eq (by omega), hmax, hmin]
  simp only [Finset.card_singleton]

/-- **Minimum degree (Lemma 3.1 on `miuraOrigamiFlipGraph`)**: for `2 ≤ m` and
`2 ≤ n`, every vertex in `OrigamiFlatFold.miuraOrigamiFlipGraph` has degree at least `2`. -/
theorem two_le_degree_miuraOrigamiFlipGraph {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (f : {g : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ g}) :
    2 ≤ (miuraOrigamiFlipGraph α₁ α₂ m n).degree f := by
  rw [degree_miuraOrigamiFlipGraph_eq_heightFlipGraph h1 h2 (Or.inl ⟨hm, hn⟩)]
  exact two_le_degree_heightFlipGraph (by nlinarith) _

/-- **Minimum degree attainment (Lemma 3.1 on `miuraOrigamiFlipGraph`)**: for
`2 ≤ m` and `2 ≤ n`, `OrigamiFlatFold.miuraOrigamiFlipGraph` has a vertex of degree `2`. -/
theorem exists_degree_two_miuraOrigamiFlipGraph {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ f : {g : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ g},
      (miuraOrigamiFlipGraph α₁ α₂ m n).degree f = 2 := by
  refine ⟨(miuraOriEquivHeightFn h1 h2 m n).symm (RectGridHeightFn.standard m n), ?_⟩
  rw [degree_miuraOrigamiFlipGraph_eq_heightFlipGraph h1 h2 (Or.inl ⟨hm, hn⟩),
    ← miuraOriEquivHeightFn_apply, Equiv.apply_symm_apply]
  exact degree_heightFlipGraph_standard_eq_two (by nlinarith)

/-- **Erratum witness (Lemma 3.1 at `1 × 3`)**: on the `1 × 3` strip (`m * n = 3`),
`OrigamiFlatFold.miuraOrigamiFlipGraph` is `3`-regular (`K₄`), so no vertex has degree `2`. -/
theorem not_exists_degree_two_miuraOrigamiFlipGraph_one_three {R : Type*} [AddCommGroup R]
    [LinearOrder R] (α₁ α₂ : R) :
    ¬ ∃ f : {g : MVAssignment (StampCrease 1 3) // IsLocallyFlatFoldableMiuraOri α₁ α₂ g},
      (miuraOrigamiFlipGraph α₁ α₂ 1 3).degree f = 2 := by
  rintro ⟨f, hf⟩
  have h3 := degree_miuraOrigamiFlipGraph_one_three α₁ α₂ f
  omega

end MinimumDegree

section DegreeTwoThreeFour

/-- Transfer of degree-`d` vertex counts from `OrigamiFlatFold.miuraOrigamiFlipGraph` to
`Combinatorics.Grid.heightFlipGraph` under `(2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2`. -/
lemma card_filter_degree_miuraOrigamiFlipGraph_eq {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    {m n : ℕ} (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) (d : ℕ) :
    (Finset.univ.filter fun f :
        {g : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ g} ↦
        (miuraOrigamiFlipGraph α₁ α₂ m n).degree f = d).card =
      (Finset.univ.filter fun h : RectGridHeightFn m n ↦
        (heightFlipGraph m n).degree h = d).card := by
  refine Finset.card_bij (fun f _ ↦ miuraOriToHeightFn h1 h2 f.2) ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter] at hf ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← degree_miuraOrigamiFlipGraph_eq_heightFlipGraph h1 h2 hmn f]
    exact hf.2
  · intro f₁ _ f₂ _ heq
    apply (miuraOriEquivHeightFn h1 h2 m n).injective
    rwa [miuraOriEquivHeightFn_apply, miuraOriEquivHeightFn_apply]
  · intro h hh
    rw [Finset.mem_filter] at hh
    refine ⟨(miuraOriEquivHeightFn h1 h2 m n).symm h,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [degree_miuraOrigamiFlipGraph_eq_heightFlipGraph h1 h2 hmn,
        ← miuraOriEquivHeightFn_apply, Equiv.apply_symm_apply]
      exact hh.2
    · rw [← miuraOriEquivHeightFn_apply, Equiv.apply_symm_apply]

/-- **Degree-2 characterization (Theorem 3.2)**: for `m, n ≥ 2`, a height function has
degree `2` if and only if it is one of the four corner gradients `cornerGradient m n b₁ b₂`. -/
theorem degree_eq_two_iff_cornerGradient {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (h : RectGridHeightFn m n) :
    (heightFlipGraph m n).degree h = 2 ↔ ∃ b₁ b₂ : Bool, h = cornerGradient m n b₁ b₂ := by
  constructor
  · intro hdeg
    have hmul : 3 ≤ m * n := by nlinarith
    rw [degree_heightFlipGraph_eq_card_strictLocalExtremaSet hmul,
      card_strictLocalExtremaSet_eq (by omega)] at hdeg
    have h1 := one_le_card_strictLocalMaxSet (by omega) (by omega) h
    have h2 := one_le_card_strictLocalMinSet (by omega) (by omega) h
    have hmax1 : (strictLocalMaxSet h).card = 1 := by omega
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hmax1
    have hcone : h = coneHeightFn q := eq_coneHeightFn_of_unique_max hq
    have hk : coneKappa q = 1 := by
      have hd := degree_coneHeightFn hm hn q
      rw [← hcone, degree_heightFlipGraph_eq_card_strictLocalExtremaSet hmul,
        card_strictLocalExtremaSet_eq (by omega)] at hd
      omega
    rw [coneKappa_eq hm hn q] at hk
    have hqc : IsCornerCell q := by
      by_contra hnc
      simp only [hnc, ↓reduceIte] at hk
      split_ifs at hk <;> omega
    obtain ⟨⟨b₁, b₂⟩, hb, -⟩ := existsUnique_cornerGradient_eq_coneHeightFn hm hn hqc
    exact ⟨b₁, b₂, hcone.trans hb.symm⟩
  · rintro ⟨b₁, b₂, rfl⟩
    rw [cornerGradient_eq_coneHeightFn (by omega) (by omega) b₁ b₂,
      degree_coneHeightFn hm hn, coneKappa_eq hm hn]
    have hqc := isCornerCell_cornerVertex m n (by omega) (by omega) b₁ b₂
    simp only [hqc, ↓reduceIte]

/-- **Degree-2 count (Theorem 3.2 on `heightFlipGraph`)**: for `m, n ≥ 2`, there are
exact `4` vertices of degree `2`. -/
theorem card_degree_two_heightFlipGraph {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (Finset.univ.filter fun h : RectGridHeightFn m n ↦
      (heightFlipGraph m n).degree h = 2).card = 4 := by
  have heq : (Finset.univ.filter fun h : RectGridHeightFn m n ↦
        (heightFlipGraph m n).degree h = 2) =
      (Finset.univ : Finset (Bool × Bool)).image (fun p ↦ cornerGradient m n p.1 p.2) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      degree_eq_two_iff_cornerGradient hm hn]
    exact ⟨fun ⟨b₁, b₂, hb⟩ ↦ ⟨(b₁, b₂), hb.symm⟩, fun ⟨⟨b₁, b₂⟩, hb⟩ ↦ ⟨b₁, b₂, hb.symm⟩⟩
  rw [heq, Finset.card_image_of_injective _ (cornerGradient_injective hm hn)]
  decide

/-- **Degree-2 count (Theorem 3.2 on `miuraOrigamiFlipGraph`)**: for `m, n ≥ 2`,
`OrigamiFlatFold.miuraOrigamiFlipGraph` has exactly `4` vertices of degree `2`. -/
theorem card_degree_two_miuraOrigamiFlipGraph {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (Finset.univ.filter fun f :
        {g : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ g} ↦
        (miuraOrigamiFlipGraph α₁ α₂ m n).degree f = 2).card = 4 := by
  rw [card_filter_degree_miuraOrigamiFlipGraph_eq h1 h2 (Or.inl ⟨hm, hn⟩) 2]
  exact card_degree_two_heightFlipGraph hm hn

private lemma coneKappa_eq_two_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (q : Fin m × Fin n) :
    coneKappa q = 2 ↔ IsNonCornerEdgeCell q := by
  rw [coneKappa_eq hm hn q]
  by_cases hc : IsCornerCell q
  · simp only [hc, ↓reduceIte]
    constructor
    · intro h; cases h
    · intro hne; exact absurd hc (isNonCornerEdgeCell_iff.mp hne).2
  · by_cases hne : IsNonCornerEdgeCell q
    · simp only [hc, hne, ↓reduceIte]
    · simp only [hc, hne, ↓reduceIte]
      decide

/-- **Degree-3 characterization (Theorem 3.3)**: for `m, n ≥ 2`, a height function has
degree `3` if and only if it is a cone `coneHeightFn q` or anti-cone `antiConeHeightFn q` at
some non-corner boundary edge cell `q`. -/
theorem degree_eq_three_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (h : RectGridHeightFn m n) :
    (heightFlipGraph m n).degree h = 3 ↔
      ∃ q : Fin m × Fin n, IsNonCornerEdgeCell q ∧
        (h = coneHeightFn q ∨ h = antiConeHeightFn q) := by
  constructor
  · intro hdeg
    have hmul : 3 ≤ m * n := by nlinarith
    rw [degree_heightFlipGraph_eq_card_strictLocalExtremaSet hmul,
      card_strictLocalExtremaSet_eq (by omega)] at hdeg
    have h1 := one_le_card_strictLocalMaxSet (by omega) (by omega) h
    have h2 := one_le_card_strictLocalMinSet (by omega) (by omega) h
    rcases (by omega : (strictLocalMaxSet h).card = 1 ∨ (strictLocalMinSet h).card = 1) with
      hmax1 | hmin1
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hmax1
      have hcone : h = coneHeightFn q := eq_coneHeightFn_of_unique_max hq
      have hk : coneKappa q = 2 := by
        have hd := degree_coneHeightFn hm hn q
        rw [← hcone, degree_heightFlipGraph_eq_card_strictLocalExtremaSet hmul,
          card_strictLocalExtremaSet_eq (by omega)] at hd
        omega
      exact ⟨q, (coneKappa_eq_two_iff hm hn q).mp hk, Or.inl hcone⟩
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hmin1
      have hanti : h = antiConeHeightFn p := eq_antiConeHeightFn_of_unique_min hp
      have hk : coneKappa p = 2 := by
        have hd := degree_antiConeHeightFn hm hn p
        rw [← hanti, degree_heightFlipGraph_eq_card_strictLocalExtremaSet hmul,
          card_strictLocalExtremaSet_eq (by omega)] at hd
        omega
      exact ⟨p, (coneKappa_eq_two_iff hm hn p).mp hk, Or.inr hanti⟩
  · rintro ⟨q, hq, rfl | rfl⟩
    · rw [degree_coneHeightFn hm hn q, (coneKappa_eq_two_iff hm hn q).mpr hq]
    · rw [degree_antiConeHeightFn hm hn q, (coneKappa_eq_two_iff hm hn q).mpr hq]

/-- For `m, n ≥ 2`, cones and anti-cones at non-corner boundary edge cells are disjoint. -/
lemma coneHeightFn_ne_antiConeHeightFn_of_isNonCornerEdgeCell {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {q p : Fin m × Fin n} (hq : IsNonCornerEdgeCell q) :
    coneHeightFn q ≠ antiConeHeightFn p := by
  intro heq
  have hmax : (strictLocalMaxSet (coneHeightFn q)).card = 1 := by
    rw [strictLocalMaxSet_coneHeightFn, Finset.card_singleton]
  have hmin : (strictLocalMinSet (coneHeightFn q)).card = 1 := by
    rw [heq, strictLocalMinSet_antiConeHeightFn, Finset.card_singleton]
  have hk : coneKappa q = 1 := by rw [coneKappa_def, hmin]
  have hk2 : coneKappa q = 2 := (coneKappa_eq_two_iff hm hn q).mpr hq
  omega

/-- **Degree-3 count (Theorem 3.3 on `heightFlipGraph`)**: for `m, n ≥ 2`, there are
exactly `4 * (m + n - 4)` vertices of degree `3`. -/
theorem card_degree_three_heightFlipGraph {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (Finset.univ.filter fun h : RectGridHeightFn m n ↦
      (heightFlipGraph m n).degree h = 3).card = 4 * (m + n - 4) := by
  have heq : (Finset.univ.filter fun h : RectGridHeightFn m n ↦
        (heightFlipGraph m n).degree h = 3) =
      (nonCornerEdgeCells m n).image coneHeightFn ∪
        (nonCornerEdgeCells m n).image antiConeHeightFn := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, mem_nonCornerEdgeCells_iff, degree_eq_three_iff hm hn]
    constructor
    · rintro ⟨q, hq, rfl | rfl⟩
      · exact Or.inl ⟨q, hq, rfl⟩
      · exact Or.inr ⟨q, hq, rfl⟩
    · rintro (⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨q, hq, Or.inl rfl⟩
      · exact ⟨p, hp, Or.inr rfl⟩
  have hdisj : Disjoint ((nonCornerEdgeCells m n).image coneHeightFn)
      ((nonCornerEdgeCells m n).image antiConeHeightFn) := by
    rw [Finset.disjoint_left]
    intro h h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨q, hq, rfl⟩ := h1
    obtain ⟨p, _, hp⟩ := h2
    rw [mem_nonCornerEdgeCells_iff] at hq
    exact coneHeightFn_ne_antiConeHeightFn_of_isNonCornerEdgeCell hm hn hq hp.symm
  rw [heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ coneHeightFn_injective,
    Finset.card_image_of_injective _ antiConeHeightFn_injective,
    card_nonCornerEdgeCells hm hn]
  omega

/-- **Degree-3 count (Theorem 3.3 on `miuraOrigamiFlipGraph`)**: for `m, n ≥ 2`,
`OrigamiFlatFold.miuraOrigamiFlipGraph` has exactly `4 * (m + n - 4)` vertices of degree `3`. -/
theorem card_degree_three_miuraOrigamiFlipGraph {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (Finset.univ.filter fun f :
        {g : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ g} ↦
        (miuraOrigamiFlipGraph α₁ α₂ m n).degree f = 3).card = 4 * (m + n - 4) := by
  rw [card_filter_degree_miuraOrigamiFlipGraph_eq h1 h2 (Or.inl ⟨hm, hn⟩) 3]
  exact card_degree_three_heightFlipGraph hm hn

private lemma coneKappa_ne_three {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (q : Fin m × Fin n) :
    coneKappa q ≠ 3 := by
  rw [coneKappa_eq hm hn q]
  split_ifs <;> omega

/-- **Degree-4 characterization (Theorem 3.4 on `heightFlipGraph`)**: for `m, n ≥ 2`, a
height function has degree `4` if and only if it has `2` strict local minima and `2` strict local
maxima. -/
theorem degree_eq_four_iff_two_min_two_max {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (h : RectGridHeightFn m n) :
    (heightFlipGraph m n).degree h = 4 ↔
      (strictLocalMinSet h).card = 2 ∧ (strictLocalMaxSet h).card = 2 := by
  have hmul : 3 ≤ m * n := by nlinarith
  rw [degree_heightFlipGraph_eq_card_strictLocalExtremaSet hmul,
    card_strictLocalExtremaSet_eq (by omega)]
  constructor
  · intro hsum
    have h1 := one_le_card_strictLocalMaxSet (by omega) (by omega) h
    have h2 := one_le_card_strictLocalMinSet (by omega) (by omega) h
    have hmax_ne : (strictLocalMaxSet h).card ≠ 1 := by
      intro hmax1
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hmax1
      have hcone := eq_coneHeightFn_of_unique_max hq
      have hdeg := degree_coneHeightFn hm hn q
      rw [← hcone, degree_heightFlipGraph_eq_card_strictLocalExtremaSet hmul,
        card_strictLocalExtremaSet_eq (by omega), hsum] at hdeg
      exact coneKappa_ne_three hm hn q (by omega)
    have hmin_ne : (strictLocalMinSet h).card ≠ 1 := by
      intro hmin1
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hmin1
      have hanti := eq_antiConeHeightFn_of_unique_min hp
      have hdeg := degree_antiConeHeightFn hm hn p
      rw [← hanti, degree_heightFlipGraph_eq_card_strictLocalExtremaSet hmul,
        card_strictLocalExtremaSet_eq (by omega), hsum] at hdeg
      exact coneKappa_ne_three hm hn p (by omega)
    omega
  · rintro ⟨hmin2, hmax2⟩
    omega

/-- No degree-`4` vertex in `Combinatorics.Grid.heightFlipGraph` (`m, n ≥ 2`) is a cone or an
anti-cone. -/
theorem not_cone_not_antiCone_of_degree_four {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {h : RectGridHeightFn m n} (hdeg : (heightFlipGraph m n).degree h = 4) :
    (∀ q : Fin m × Fin n, h ≠ coneHeightFn q) ∧
      (∀ p : Fin m × Fin n, h ≠ antiConeHeightFn p) := by
  obtain ⟨hmin2, hmax2⟩ := (degree_eq_four_iff_two_min_two_max hm hn h).mp hdeg
  refine ⟨fun q heq ↦ ?_, fun p heq ↦ ?_⟩
  · rw [heq, strictLocalMaxSet_coneHeightFn, Finset.card_singleton] at hmax2
    omega
  · rw [heq, strictLocalMinSet_antiConeHeightFn, Finset.card_singleton] at hmin2
    omega

/-- **Degree-4 characterization (Theorem 3.4 on `miuraOrigamiFlipGraph`)**: for
`m, n ≥ 2`, a vertex of `OrigamiFlatFold.miuraOrigamiFlipGraph` has degree `4` iff its height
function has `2` strict local minima and `2` strict local maxima. -/
theorem degree_miuraOrigamiFlipGraph_eq_four_iff_two_min_two_max {R : Type*} [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (f : {g : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ g}) :
    (miuraOrigamiFlipGraph α₁ α₂ m n).degree f = 4 ↔
      (strictLocalMinSet (miuraOriToHeightFn h1 h2 f.2)).card = 2 ∧
        (strictLocalMaxSet (miuraOriToHeightFn h1 h2 f.2)).card = 2 := by
  rw [degree_miuraOrigamiFlipGraph_eq_heightFlipGraph h1 h2 (Or.inl ⟨hm, hn⟩)]
  exact degree_eq_four_iff_two_min_two_max hm hn _

/-- No degree-`4` vertex in `OrigamiFlatFold.miuraOrigamiFlipGraph` (`m, n ≥ 2`) lifts to a
cone or an anti-cone. -/
theorem not_cone_not_antiCone_of_degree_miuraOrigamiFlipGraph_eq_four {R : Type*} [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {f : {g : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ g}}
    (hdeg : (miuraOrigamiFlipGraph α₁ α₂ m n).degree f = 4) :
    (∀ q : Fin m × Fin n, miuraOriToHeightFn h1 h2 f.2 ≠ coneHeightFn q) ∧
      (∀ p : Fin m × Fin n, miuraOriToHeightFn h1 h2 f.2 ≠ antiConeHeightFn p) := by
  rw [degree_miuraOrigamiFlipGraph_eq_heightFlipGraph h1 h2 (Or.inl ⟨hm, hn⟩)] at hdeg
  exact not_cone_not_antiCone_of_degree_four hm hn hdeg

end DegreeTwoThreeFour

section ThreeRowVertexCount

/-- A `RectGridHeightFn 3 (n + 1)` has a *straight last column* if the two vertical height steps
in column `n` are equal (either `(1, 1)` or `(-1, -1)`). -/
def isStraightLastCol (n : ℕ) (h : RectGridHeightFn 3 (n + 1)) : Prop :=
  h (2, ⟨n, Nat.lt_succ_self n⟩) - h (1, ⟨n, Nat.lt_succ_self n⟩) =
    h (1, ⟨n, Nat.lt_succ_self n⟩) - h (0, ⟨n, Nat.lt_succ_self n⟩)

/-- Definitional expansion of `isStraightLastCol`. -/
lemma isStraightLastCol_def (n : ℕ) (h : RectGridHeightFn 3 (n + 1)) :
    isStraightLastCol n h =
      (h (2, ⟨n, Nat.lt_succ_self n⟩) - h (1, ⟨n, Nat.lt_succ_self n⟩) =
        h (1, ⟨n, Nat.lt_succ_self n⟩) - h (0, ⟨n, Nat.lt_succ_self n⟩)) := by rfl

/-- Characterization of `isStraightLastCol`. -/
lemma isStraightLastCol_iff (n : ℕ) (h : RectGridHeightFn 3 (n + 1)) :
    isStraightLastCol n h ↔
      h (2, ⟨n, Nat.lt_succ_self n⟩) - h (1, ⟨n, Nat.lt_succ_self n⟩) =
        h (1, ⟨n, Nat.lt_succ_self n⟩) - h (0, ⟨n, Nat.lt_succ_self n⟩) := Iff.rfl

/-- Decidability of `isStraightLastCol`. -/
instance instDecidablePredIsStraightLastCol (n : ℕ) :
    DecidablePred (isStraightLastCol n) :=
  fun h ↦ decidable_of_iff
    (h (2, ⟨n, Nat.lt_succ_self n⟩) - h (1, ⟨n, Nat.lt_succ_self n⟩) =
      h (1, ⟨n, Nat.lt_succ_self n⟩) - h (0, ⟨n, Nat.lt_succ_self n⟩))
    (isStraightLastCol_iff n h).symm

/-- Number `A(n)` of `RectGridHeightFn 3 n` (`n ≥ 1`) with a straight last column. -/
noncomputable def straightCountThree : ℕ → ℕ
  | 0 => 0
  | n + 1 => (Finset.univ.filter fun h : RectGridHeightFn 3 (n + 1) ↦
      isStraightLastCol n h).card

/-- Number `B(n)` of `RectGridHeightFn 3 n` (`n ≥ 1`) with a bent last column. -/
noncomputable def bentCountThree : ℕ → ℕ
  | 0 => 0
  | n + 1 => (Finset.univ.filter fun h : RectGridHeightFn 3 (n + 1) ↦
      ¬ isStraightLastCol n h).card

/-- Evaluation of `straightCountThree` at `n + 1`. -/
lemma straightCountThree_succ (n : ℕ) :
    straightCountThree (n + 1) =
      (Finset.univ.filter fun h : RectGridHeightFn 3 (n + 1) ↦
        isStraightLastCol n h).card := by rfl

/-- Evaluation of `bentCountThree` at `n + 1`. -/
lemma bentCountThree_succ (n : ℕ) :
    bentCountThree (n + 1) =
      (Finset.univ.filter fun h : RectGridHeightFn 3 (n + 1) ↦
        ¬ isStraightLastCol n h).card := by rfl

/-- Total count of `RectGridHeightFn 3 (n + 1)` splits into straight- and bent-last-column counts.
-/
theorem card_rectGridHeightFn_three_succ (n : ℕ) :
    Fintype.card (RectGridHeightFn 3 (n + 1)) =
      straightCountThree (n + 1) + bentCountThree (n + 1) := by
  rw [straightCountThree_succ, bentCountThree_succ, ← Finset.card_univ]
  exact (Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun h : RectGridHeightFn 3 (n + 1) ↦ isStraightLastCol n h)).symm

private def threeOneOfBoolPair (p : Bool × Bool) : RectGridHeightFn 3 1 where
  toFun v := match v.1 with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => if p.1 then 1 else -1
    | ⟨2, _⟩ => (if p.1 then 1 else -1) + (if p.2 then 1 else -1)
  isHeight' := by
    rw [isHeightFn_iff]
    intro u v huv
    rw [rectGridGraph_adj, rectGridDist_def] at huv
    rcases u with ⟨ur, uc⟩
    rcases v with ⟨vr, vc⟩
    fin_cases uc; fin_cases vc
    fin_cases ur <;> fin_cases vr <;> cases p.1 <;> cases p.2 <;> simp at huv ⊢
  origin_zero' _ _ := rfl

private lemma threeOne_equiv_left (h : RectGridHeightFn 3 1) :
    threeOneOfBoolPair (decide (h (1, 0) = 1), decide (h (2, 0) - h (1, 0) = 1)) = h := by
  have h0 : h (0, 0) = 0 := h.origin_zero (by omega) (by omega)
  have ha1 : (h (1, 0) - h (0, 0)).natAbs = 1 :=
    isHeightFn_iff.mp h.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; decide))
  have ha2 : (h (2, 0) - h (1, 0)).natAbs = 1 :=
    isHeightFn_iff.mp h.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; decide))
  ext v
  rcases v with ⟨r, c⟩
  fin_cases c; fin_cases r
  · exact h0.symm
  · change (if decide (h (1, 0) = 1) then (1 : ℤ) else -1) = h (1, 0)
    by_cases h1 : h (1, 0) = 1
    · simp [h1]
    · simp [h1]; omega
  · change (if decide (h (1, 0) = 1) then (1 : ℤ) else -1) +
        (if decide (h (2, 0) - h (1, 0) = 1) then (1 : ℤ) else -1) = h (2, 0)
    by_cases h1 : h (1, 0) = 1 <;> by_cases h2 : h (2, 0) - h (1, 0) = 1 <;>
      simp [h1, h2] <;> omega

private def threeOneEquiv : RectGridHeightFn 3 1 ≃ Bool × Bool where
  toFun h := (decide (h (1, 0) = 1), decide (h (2, 0) - h (1, 0) = 1))
  invFun := threeOneOfBoolPair
  left_inv := threeOne_equiv_left
  right_inv := fun ⟨b₁, b₂⟩ ↦ by cases b₁ <;> cases b₂ <;> decide

/-- Base counts at `n = 1`: `A(1) = 2`. -/
theorem straightCountThree_one : straightCountThree 1 = 2 := by
  rw [straightCountThree_succ]
  have hbij : (Finset.univ.filter fun h : RectGridHeightFn 3 1 ↦ isStraightLastCol 0 h).card =
      ((Finset.univ : Finset (Bool × Bool)).filter fun p ↦ p.1 = p.2).card := by
    refine Finset.card_bij (fun h _ ↦ threeOneEquiv h) ?_ ?_ ?_
    · intro h hh
      rw [Finset.mem_filter] at hh ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h0 : h (0, 0) = 0 := h.origin_zero (by omega) (by omega)
      have ha1 : (h (1, 0) - h (0, 0)).natAbs = 1 :=
        isHeightFn_iff.mp h.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; decide))
      have ha2 : (h (2, 0) - h (1, 0)).natAbs = 1 :=
        isHeightFn_iff.mp h.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; decide))
      have hst := (isStraightLastCol_iff 0 h).mp hh.2
      change h (2, 0) - h (1, 0) = h (1, 0) - h (0, 0) at hst
      change decide (h (1, 0) = 1) = decide (h (2, 0) - h (1, 0) = 1)
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      omega
    · intro h₁ _ h₂ _ heq
      exact threeOneEquiv.injective heq
    · intro p hp
      rw [Finset.mem_filter] at hp
      refine ⟨threeOneEquiv.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        threeOneEquiv.apply_symm_apply p⟩
      rw [isStraightLastCol_iff]
      rcases p with ⟨b₁, b₂⟩
      cases b₁ <;> cases b₂ <;> simp_all [threeOneEquiv, threeOneOfBoolPair]
  rw [hbij]
  decide

/-- Base counts at `n = 1`: `B(1) = 2`. -/
theorem bentCountThree_one : bentCountThree 1 = 2 := by
  have htot : Fintype.card (RectGridHeightFn 3 1) = 4 := by
    rw [Fintype.card_congr threeOneEquiv]
    decide
  have hadd := card_rectGridHeightFn_three_succ 0
  change Fintype.card (RectGridHeightFn 3 1) = straightCountThree 1 + bentCountThree 1 at hadd
  rw [htot, straightCountThree_one] at hadd
  omega

private def colSlope₁ {n : ℕ} (h : RectGridHeightFn 3 (n + 1)) : Bool :=
  decide (h (1, ⟨n, Nat.lt_succ_self n⟩) - h (0, ⟨n, Nat.lt_succ_self n⟩) = 1)

private def colSlope₂ {n : ℕ} (h : RectGridHeightFn 3 (n + 1)) : Bool :=
  decide (h (2, ⟨n, Nat.lt_succ_self n⟩) - h (1, ⟨n, Nat.lt_succ_self n⟩) = 1)

private lemma isStraightLastCol_iff_slopes {n : ℕ} (h : RectGridHeightFn 3 (n + 1)) :
    isStraightLastCol n h ↔ colSlope₁ h = colSlope₂ h := by
  have ha1 : (h (1, ⟨n, Nat.lt_succ_self n⟩) - h (0, ⟨n, Nat.lt_succ_self n⟩)).natAbs = 1 :=
    isHeightFn_iff.mp h.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp))
  have ha2 : (h (2, ⟨n, Nat.lt_succ_self n⟩) - h (1, ⟨n, Nat.lt_succ_self n⟩)).natAbs = 1 :=
    isHeightFn_iff.mp h.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp))
  rw [isStraightLastCol_iff]
  dsimp only [colSlope₁, colSlope₂]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  omega

private def validColExt (e₁ e₂ s₀ s₁ s₂ : Bool) : Bool :=
  let d₁ : ℤ := if e₁ then 1 else -1
  let d₂ : ℤ := if e₂ then 1 else -1
  let δ₀ : ℤ := if s₀ then 1 else -1
  let δ₁ : ℤ := if s₁ then 1 else -1
  let δ₂ : ℤ := if s₂ then 1 else -1
  decide ((d₁ + (δ₁ - δ₀)).natAbs = 1 ∧ (d₂ + (δ₂ - δ₁)).natAbs = 1)

private def extIsStraight (e₁ e₂ s₀ s₁ s₂ : Bool) : Bool :=
  let d₁ : ℤ := if e₁ then 1 else -1
  let d₂ : ℤ := if e₂ then 1 else -1
  let δ₀ : ℤ := if s₀ then 1 else -1
  let δ₁ : ℤ := if s₁ then 1 else -1
  let δ₂ : ℤ := if s₂ then 1 else -1
  decide (d₂ + (δ₂ - δ₁) = d₁ + (δ₁ - δ₀))

private lemma card_validColExt_straight (e₁ e₂ : Bool) :
    Fintype.card {s : Bool × Bool × Bool //
      validColExt e₁ e₂ s.1 s.2.1 s.2.2 = true ∧
      extIsStraight e₁ e₂ s.1 s.2.1 s.2.2 = true} = 2 := by
  cases e₁ <;> cases e₂ <;> decide

private lemma card_validColExt_bent (e₁ e₂ : Bool) :
    Fintype.card {s : Bool × Bool × Bool //
      validColExt e₁ e₂ s.1 s.2.1 s.2.2 = true ∧
      extIsStraight e₁ e₂ s.1 s.2.1 s.2.2 = false} = if e₁ = e₂ then 2 else 3 := by
  cases e₁ <;> cases e₂ <;> decide

private def restrictLastCol {n : ℕ} (h : RectGridHeightFn 3 (n + 2)) :
    RectGridHeightFn 3 (n + 1) where
  toFun v := h (v.1, ⟨v.2.1, by omega⟩)
  isHeight' := by
    rw [isHeightFn_iff]
    intro u v huv
    have hadj : (rectGridGraph 3 (n + 2)).Adj
        (u.1, ⟨u.2.1, by omega⟩) (v.1, ⟨v.2.1, by omega⟩) := by
      rw [rectGridGraph_adj, rectGridDist_def] at huv ⊢
      exact huv
    exact isHeightFn_iff.mp h.isHeight hadj
  origin_zero' hm hn := h.origin_zero hm (by omega)

private def tripleDelta (s : Bool × Bool × Bool) (r : Fin 3) : ℤ :=
  if r = 0 then (if s.1 then 1 else -1)
  else if r = 1 then (if s.2.1 then 1 else -1)
  else (if s.2.2 then 1 else -1)

private lemma tripleDelta_zero (s : Bool × Bool × Bool) :
    tripleDelta s 0 = if s.1 then 1 else -1 := rfl

private lemma tripleDelta_one (s : Bool × Bool × Bool) :
    tripleDelta s 1 = if s.2.1 then 1 else -1 := by
  dsimp only [tripleDelta]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private lemma tripleDelta_two (s : Bool × Bool × Bool) :
    tripleDelta s 2 = if s.2.2 then 1 else -1 := by
  dsimp only [tripleDelta]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]

private lemma tripleDelta_natAbs (s : Bool × Bool × Bool) (r : Fin 3) :
    (tripleDelta s r).natAbs = 1 := by
  dsimp only [tripleDelta]
  split_ifs <;> decide

private def extendLastCol {n : ℕ} (h : RectGridHeightFn 3 (n + 1)) (s : Bool × Bool × Bool)
    (hs : validColExt (colSlope₁ h) (colSlope₂ h) s.1 s.2.1 s.2.2 = true) :
    RectGridHeightFn 3 (n + 2) where
  toFun v :=
    if hv : v.2.1 ≤ n then h (v.1, ⟨v.2.1, by omega⟩)
    else h (v.1, ⟨n, Nat.lt_succ_self n⟩) + tripleDelta s v.1
  isHeight' := by
    rw [isHeightFn_iff]
    intro u v huv
    have ha1 : (h (1, ⟨n, Nat.lt_succ_self n⟩) - h (0, ⟨n, Nat.lt_succ_self n⟩)).natAbs = 1 :=
      isHeightFn_iff.mp h.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp))
    have ha2 : (h (2, ⟨n, Nat.lt_succ_self n⟩) - h (1, ⟨n, Nat.lt_succ_self n⟩)).natAbs = 1 :=
      isHeightFn_iff.mp h.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp))
    dsimp only [validColExt, colSlope₁, colSlope₂] at hs
    rw [decide_eq_true_eq] at hs
    by_cases hu : u.2.1 ≤ n <;> by_cases hv : v.2.1 ≤ n
    · simp only [hu, hv, ↓reduceDIte]
      refine isHeightFn_iff.mp h.isHeight ?_
      rw [rectGridGraph_adj, rectGridDist_def] at huv ⊢
      exact huv
    · rw [rectGridGraph_adj_iff] at huv
      have hv_eq : v.2.1 = n + 1 := by have := v.2.isLt; omega
      simp only [hu, hv, ↓reduceDIte]
      rcases huv with ⟨h1, h2⟩ | ⟨h2, _⟩
      · have hu_eq : u.2.1 = n := by omega
        have hc : (⟨u.2.1, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hu_eq
        rw [h1, hc]
        have htr := tripleDelta_natAbs s v.1
        omega
      · exfalso
        have : u.2.1 = v.2.1 := congrArg Fin.val h2
        omega
    · rw [rectGridGraph_adj_iff] at huv
      have hu_eq : u.2.1 = n + 1 := by have := u.2.isLt; omega
      simp only [hu, hv, ↓reduceDIte]
      rcases huv with ⟨h1, h2⟩ | ⟨h2, _⟩
      · have hv_eq : v.2.1 = n := by omega
        have hc : (⟨v.2.1, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hv_eq
        rw [← h1, hc]
        have htr := tripleDelta_natAbs s u.1
        omega
      · exfalso
        have : u.2.1 = v.2.1 := congrArg Fin.val h2
        omega
    · rw [rectGridGraph_adj_iff] at huv
      have hu_eq : u.2.1 = n + 1 := by have := u.2.isLt; omega
      have hv_eq : v.2.1 = n + 1 := by have := v.2.isLt; omega
      simp only [hu, hv, ↓reduceDIte]
      rcases huv with ⟨_, h2⟩ | ⟨_, h1⟩
      · exfalso; omega
      · rcases u with ⟨ur, _⟩
        rcases v with ⟨vr, _⟩
        dsimp only at h1
        have hst :
            ((if h (1, ⟨n, Nat.lt_succ_self n⟩) - h (0, ⟨n, Nat.lt_succ_self n⟩) = 1 then
                (1 : ℤ) else -1) +
              ((if s.2.1 then (1 : ℤ) else -1) - (if s.1 then (1 : ℤ) else -1))).natAbs = 1 ∧
            ((if h (2, ⟨n, Nat.lt_succ_self n⟩) - h (1, ⟨n, Nat.lt_succ_self n⟩) = 1 then
                (1 : ℤ) else -1) +
              ((if s.2.2 then (1 : ℤ) else -1) -
                (if s.2.1 then (1 : ℤ) else -1))).natAbs = 1 := by
          simpa only [decide_eq_true_eq] using hs
        have hur : ur = 0 ∨ ur = 1 ∨ ur = 2 := by fin_cases ur <;> simp
        have hvr : vr = 0 ∨ vr = 1 ∨ vr = 2 := by fin_cases vr <;> simp
        rcases hur with rfl | rfl | rfl <;> rcases hvr with rfl | rfl | rfl <;>
          simp only [tripleDelta_zero, tripleDelta_one, tripleDelta_two] at h1 ⊢
        all_goals first
          | exact absurd h1 (by decide)
          | (rcases hst with ⟨hs1, hs2⟩; split_ifs at hs1 hs2 ⊢ <;> omega)
  origin_zero' hm _ := by
    dsimp only
    split_ifs with h0
    · exact h.origin_zero hm (Nat.zero_lt_succ n)
    · exact absurd (Nat.zero_le n) h0

private lemma isStraightLastCol_extendLastCol {n : ℕ} (h : RectGridHeightFn 3 (n + 1))
    (s : Bool × Bool × Bool)
    (hs : validColExt (colSlope₁ h) (colSlope₂ h) s.1 s.2.1 s.2.2 = true) :
    decide (isStraightLastCol (n + 1) (extendLastCol h s hs)) =
      extIsStraight (colSlope₁ h) (colSlope₂ h) s.1 s.2.1 s.2.2 := by
  have ha1 : (h (1, ⟨n, Nat.lt_succ_self n⟩) - h (0, ⟨n, Nat.lt_succ_self n⟩)).natAbs = 1 :=
    isHeightFn_iff.mp h.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp))
  have ha2 : (h (2, ⟨n, Nat.lt_succ_self n⟩) - h (1, ⟨n, Nat.lt_succ_self n⟩)).natAbs = 1 :=
    isHeightFn_iff.mp h.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp))
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, isStraightLastCol_iff]
  have hval : ∀ r : Fin 3,
      extendLastCol h s hs (r, ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) =
        h (r, ⟨n, Nat.lt_succ_self n⟩) + tripleDelta s r := fun r ↦ by
    change (if hv : n + 1 ≤ n then h (r, ⟨n + 1, by omega⟩)
      else h (r, ⟨n, Nat.lt_succ_self n⟩) + tripleDelta s r) = _
    rw [dite_eq_right_iff.mpr fun hle ↦ by omega]
  rw [hval 2, hval 1, hval 0]
  dsimp only [extIsStraight, colSlope₁, colSlope₂]
  rw [tripleDelta_zero, tripleDelta_one, tripleDelta_two, decide_eq_true_eq]
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

private def stepTriple {n : ℕ} (h' : RectGridHeightFn 3 (n + 2)) : Bool × Bool × Bool :=
  (decide (h' (0, ⟨n + 1, Nat.lt_succ_self _⟩) - h' (0, ⟨n, by omega⟩) = 1),
   decide (h' (1, ⟨n + 1, Nat.lt_succ_self _⟩) - h' (1, ⟨n, by omega⟩) = 1),
   decide (h' (2, ⟨n + 1, Nat.lt_succ_self _⟩) - h' (2, ⟨n, by omega⟩) = 1))

private lemma validColExt_stepTriple {n : ℕ} (h' : RectGridHeightFn 3 (n + 2)) :
    validColExt (colSlope₁ (restrictLastCol h')) (colSlope₂ (restrictLastCol h'))
      (stepTriple h').1 (stepTriple h').2.1 (stepTriple h').2.2 = true := by
  have ha0 : (h' (0, ⟨n + 1, Nat.lt_succ_self _⟩) - h' (0, ⟨n, by omega⟩)).natAbs = 1 :=
    isHeightFn_iff.mp h'.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp))
  have ha1 : (h' (1, ⟨n + 1, Nat.lt_succ_self _⟩) - h' (1, ⟨n, by omega⟩)).natAbs = 1 :=
    isHeightFn_iff.mp h'.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp))
  have ha2 : (h' (2, ⟨n + 1, Nat.lt_succ_self _⟩) - h' (2, ⟨n, by omega⟩)).natAbs = 1 :=
    isHeightFn_iff.mp h'.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp))
  have hb1 : (h' (1, ⟨n, by omega⟩) - h' (0, ⟨n, by omega⟩)).natAbs = 1 :=
    isHeightFn_iff.mp h'.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp))
  have hb2 : (h' (2, ⟨n, by omega⟩) - h' (1, ⟨n, by omega⟩)).natAbs = 1 :=
    isHeightFn_iff.mp h'.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp))
  have hc1 : (h' (1, ⟨n + 1, Nat.lt_succ_self _⟩) -
      h' (0, ⟨n + 1, Nat.lt_succ_self _⟩)).natAbs = 1 :=
    isHeightFn_iff.mp h'.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp))
  have hc2 : (h' (2, ⟨n + 1, Nat.lt_succ_self _⟩) -
      h' (1, ⟨n + 1, Nat.lt_succ_self _⟩)).natAbs = 1 :=
    isHeightFn_iff.mp h'.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp))
  dsimp only [validColExt, colSlope₁, colSlope₂, stepTriple]
  change decide (((if decide (restrictLastCol h' (1, ⟨n, Nat.lt_succ_self n⟩) -
        restrictLastCol h' (0, ⟨n, Nat.lt_succ_self n⟩) = 1) then (1 : ℤ) else -1) +
      ((if decide (h' (1, ⟨n + 1, Nat.lt_succ_self _⟩) - h' (1, ⟨n, by omega⟩) = 1) then
        (1 : ℤ) else -1) -
       (if decide (h' (0, ⟨n + 1, Nat.lt_succ_self _⟩) - h' (0, ⟨n, by omega⟩) = 1) then
        (1 : ℤ) else -1))).natAbs = 1 ∧
      ((if decide (restrictLastCol h' (2, ⟨n, Nat.lt_succ_self n⟩) -
        restrictLastCol h' (1, ⟨n, Nat.lt_succ_self n⟩) = 1) then (1 : ℤ) else -1) +
      ((if decide (h' (2, ⟨n + 1, Nat.lt_succ_self _⟩) - h' (2, ⟨n, by omega⟩) = 1) then
        (1 : ℤ) else -1) -
       (if decide (h' (1, ⟨n + 1, Nat.lt_succ_self _⟩) - h' (1, ⟨n, by omega⟩) = 1) then
        (1 : ℤ) else -1))).natAbs = 1) = true
  have hr0 : restrictLastCol h' (0, ⟨n, Nat.lt_succ_self n⟩) = h' (0, ⟨n, by omega⟩) := rfl
  have hr1 : restrictLastCol h' (1, ⟨n, Nat.lt_succ_self n⟩) = h' (1, ⟨n, by omega⟩) := rfl
  have hr2 : restrictLastCol h' (2, ⟨n, Nat.lt_succ_self n⟩) = h' (2, ⟨n, by omega⟩) := rfl
  rw [hr0, hr1, hr2, decide_eq_true_eq]
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

private lemma extendLastCol_restrictLastCol {n : ℕ} (h' : RectGridHeightFn 3 (n + 2)) :
    extendLastCol (restrictLastCol h') (stepTriple h') (validColExt_stepTriple h') = h' := by
  ext v
  rcases v with ⟨r, c⟩
  change (if hv : c.1 ≤ n then restrictLastCol h' (r, ⟨c.1, by omega⟩)
    else restrictLastCol h' (r, ⟨n, Nat.lt_succ_self n⟩) + tripleDelta (stepTriple h') r) =
    h' (r, c)
  split_ifs with hc
  · rfl
  · have hcn1 : c.1 = n + 1 := by have := c.isLt; omega
    have hceq : c = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext hcn1
    rw [hceq]
    have ha0 : (h' (0, ⟨n + 1, Nat.lt_succ_self _⟩) - h' (0, ⟨n, by omega⟩)).natAbs = 1 :=
      isHeightFn_iff.mp h'.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp))
    have ha1 : (h' (1, ⟨n + 1, Nat.lt_succ_self _⟩) - h' (1, ⟨n, by omega⟩)).natAbs = 1 :=
      isHeightFn_iff.mp h'.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp))
    have ha2 : (h' (2, ⟨n + 1, Nat.lt_succ_self _⟩) - h' (2, ⟨n, by omega⟩)).natAbs = 1 :=
      isHeightFn_iff.mp h'.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp))
    have hrest : ∀ k : Fin 3,
        restrictLastCol h' (k, ⟨n, Nat.lt_succ_self n⟩) = h' (k, ⟨n, by omega⟩) :=
      fun _ ↦ rfl
    rw [hrest r]
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
    rcases hr with rfl | rfl | rfl <;>
      simp only [tripleDelta_zero, tripleDelta_one, tripleDelta_two, stepTriple,
        decide_eq_true_eq] <;>
      split_ifs <;> omega

private def extFiberEquiv (n : ℕ) (b : Bool) :
    {h' : RectGridHeightFn 3 (n + 2) // decide (isStraightLastCol (n + 1) h') = b} ≃
      Σ h : RectGridHeightFn 3 (n + 1),
        {s : Bool × Bool × Bool //
          validColExt (colSlope₁ h) (colSlope₂ h) s.1 s.2.1 s.2.2 = true ∧
          extIsStraight (colSlope₁ h) (colSlope₂ h) s.1 s.2.1 s.2.2 = b} where
  toFun h' :=
    ⟨restrictLastCol h'.1,
      ⟨stepTriple h'.1, validColExt_stepTriple h'.1, by
        have heq := isStraightLastCol_extendLastCol (restrictLastCol h'.1) (stepTriple h'.1)
          (validColExt_stepTriple h'.1)
        rw [extendLastCol_restrictLastCol h'.1, h'.2] at heq
        exact heq.symm⟩⟩
  invFun p :=
    ⟨extendLastCol p.1 p.2.1 p.2.2.1,
      (isStraightLastCol_extendLastCol p.1 p.2.1 p.2.2.1).trans p.2.2.2⟩
  left_inv h' := Subtype.ext (extendLastCol_restrictLastCol h'.1)
  right_inv p := by
    rcases p with ⟨h, ⟨s, hs1, hs2⟩⟩
    have hrest : restrictLastCol (extendLastCol h s hs1) = h := by
      ext v
      have hv : v.2.1 ≤ n := Nat.lt_succ_iff.mp v.2.isLt
      change (if hv' : v.2.1 ≤ n then h (v.1, ⟨v.2.1, by omega⟩)
        else h (v.1, ⟨n, Nat.lt_succ_self n⟩) + tripleDelta s v.1) = h v
      rw [dite_eq_left_iff.mpr fun hnot ↦ absurd hv hnot]
    refine Sigma.ext hrest ?_
    refine (Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [hrest])).mpr ?_
    have hval : ∀ r : Fin 3,
        extendLastCol h s hs1 (r, ⟨n + 1, Nat.lt_succ_self _⟩) =
          h (r, ⟨n, Nat.lt_succ_self n⟩) + tripleDelta s r := fun r ↦ by
      change (if hv : n + 1 ≤ n then h (r, ⟨n + 1, by omega⟩)
        else h (r, ⟨n, Nat.lt_succ_self n⟩) + tripleDelta s r) = _
      rw [dite_eq_right_iff.mpr fun hle ↦ by omega]
    have hvaln : ∀ r : Fin 3,
        extendLastCol h s hs1 (r, ⟨n, by omega⟩) =
          h (r, ⟨n, Nat.lt_succ_self n⟩) := fun r ↦ by
      change (if hv : n ≤ n then h (r, ⟨n, by omega⟩)
        else h (r, ⟨n, Nat.lt_succ_self n⟩) + tripleDelta s r) = _
      rw [dite_eq_left_iff.mpr fun hnot ↦ absurd (le_refl n) hnot]
    dsimp only [stepTriple]
    rw [hval 0, hval 1, hval 2, hvaln 0, hvaln 1, hvaln 2]
    rcases s with ⟨s₀, s₁, s₂⟩
    rw [tripleDelta_zero, tripleDelta_one, tripleDelta_two]
    simp only [add_sub_cancel_left]
    cases s₀ <;> cases s₁ <;> cases s₂ <;> decide

/-- Recurrence for straight-last-column `3 × (n + 2)` height functions:
`A(n + 2) = 2 * A(n + 1) + 2 * B(n + 1)`. -/
theorem straightCountThree_add_two (n : ℕ) :
    straightCountThree (n + 2) =
      2 * straightCountThree (n + 1) + 2 * bentCountThree (n + 1) := by
  rw [straightCountThree_succ, ← Fintype.card_subtype]
  have hcongr : Fintype.card {h' : RectGridHeightFn 3 (n + 2) // isStraightLastCol (n + 1) h'} =
      Fintype.card {h' : RectGridHeightFn 3 (n + 2) //
        decide (isStraightLastCol (n + 1) h') = true} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ decide_eq_true_iff.symm)
  rw [hcongr, Fintype.card_congr (extFiberEquiv n true), Fintype.card_sigma]
  simp only [card_validColExt_straight, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [mul_comm, card_rectGridHeightFn_three_succ]
  ring

/-- Recurrence for bent-last-column `3 × (n + 2)` height functions:
`B(n + 2) = 2 * A(n + 1) + 3 * B(n + 1)`. -/
theorem bentCountThree_add_two (n : ℕ) :
    bentCountThree (n + 2) =
      2 * straightCountThree (n + 1) + 3 * bentCountThree (n + 1) := by
  rw [bentCountThree_succ, ← Fintype.card_subtype]
  have hcongr : Fintype.card {h' : RectGridHeightFn 3 (n + 2) // ¬ isStraightLastCol (n + 1) h'} =
      Fintype.card {h' : RectGridHeightFn 3 (n + 2) //
        decide (isStraightLastCol (n + 1) h') = false} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ decide_eq_false_iff_not.symm)
  rw [hcongr, Fintype.card_congr (extFiberEquiv n false), Fintype.card_sigma]
  have hsum : (∑ h : RectGridHeightFn 3 (n + 1),
      Fintype.card {s : Bool × Bool × Bool //
        validColExt (colSlope₁ h) (colSlope₂ h) s.1 s.2.1 s.2.2 = true ∧
        extIsStraight (colSlope₁ h) (colSlope₂ h) s.1 s.2.1 s.2.2 = false}) =
      ∑ h : RectGridHeightFn 3 (n + 1), if isStraightLastCol n h then 2 else 3 := by
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp only [card_validColExt_bent, isStraightLastCol_iff_slopes]
  rw [hsum, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
    ← straightCountThree_succ, ← bentCountThree_succ]
  ring

/-- **OEIS `A052913` linear recurrence (Remark 3.13)**: for every `1 ≤ n`,
`C(n + 2) + 2 * C(n) = 5 * C(n + 1)`, where `C(n) = Fintype.card (RectGridHeightFn 3 n)`. -/
theorem card_rectGridHeightFn_three_recurrence {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (RectGridHeightFn 3 (n + 2)) + 2 * Fintype.card (RectGridHeightFn 3 n) =
      5 * Fintype.card (RectGridHeightFn 3 (n + 1)) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
  rw [card_rectGridHeightFn_three_succ k, card_rectGridHeightFn_three_succ (k + 1),
    card_rectGridHeightFn_three_succ (k + 2),
    straightCountThree_add_two (k + 1), bentCountThree_add_two (k + 1),
    straightCountThree_add_two k, bentCountThree_add_two k]
  ring

/-- **Three-row vertex count (Remark 3.13, OEIS `A052913`)**: initial counts
`(4, 18, 82, 374, 1706)` for `n = 1, 2, 3, 4, 5` together with the linear recurrence
`a(n + 2) + 2 a(n) = 5 a(n + 1)` for all `1 ≤ n`. -/
theorem card_rectGridHeightFn_three :
    Fintype.card (RectGridHeightFn 3 1) = 4 ∧
      Fintype.card (RectGridHeightFn 3 2) = 18 ∧
      Fintype.card (RectGridHeightFn 3 3) = 82 ∧
      Fintype.card (RectGridHeightFn 3 4) = 374 ∧
      Fintype.card (RectGridHeightFn 3 5) = 1706 ∧
      ∀ {n : ℕ}, 1 ≤ n →
        Fintype.card (RectGridHeightFn 3 (n + 2)) + 2 * Fintype.card (RectGridHeightFn 3 n) =
          5 * Fintype.card (RectGridHeightFn 3 (n + 1)) := by
  have h1 : Fintype.card (RectGridHeightFn 3 1) = 4 := by
    rw [card_rectGridHeightFn_three_succ, straightCountThree_one, bentCountThree_one]
  have h2 : Fintype.card (RectGridHeightFn 3 2) = 18 := by
    rw [card_rectGridHeightFn_three_succ, straightCountThree_add_two, bentCountThree_add_two,
      straightCountThree_one, bentCountThree_one]
  have h3 : Fintype.card (RectGridHeightFn 3 3) = 82 := by
    have hr := card_rectGridHeightFn_three_recurrence (n := 1) le_rfl
    change Fintype.card (RectGridHeightFn 3 3) + 2 * Fintype.card (RectGridHeightFn 3 1) =
      5 * Fintype.card (RectGridHeightFn 3 2) at hr
    omega
  have h4 : Fintype.card (RectGridHeightFn 3 4) = 374 := by
    have hr := card_rectGridHeightFn_three_recurrence (n := 2) (by omega)
    change Fintype.card (RectGridHeightFn 3 4) + 2 * Fintype.card (RectGridHeightFn 3 2) =
      5 * Fintype.card (RectGridHeightFn 3 3) at hr
    omega
  have h5 : Fintype.card (RectGridHeightFn 3 5) = 1706 := by
    have hr := card_rectGridHeightFn_three_recurrence (n := 3) (by omega)
    change Fintype.card (RectGridHeightFn 3 5) + 2 * Fintype.card (RectGridHeightFn 3 3) =
      5 * Fintype.card (RectGridHeightFn 3 4) at hr
    omega
  exact ⟨h1, h2, h3, h4, h5, fun hn ↦ card_rectGridHeightFn_three_recurrence hn⟩

/-- Transfer of the `3`-row vertex count (`A052913`) to locally flat-foldable Miura-ori MV
assignments `OrigamiFlatFold.miuraOrigamiFlipGraph`. -/
theorem card_miuraOri_three {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) :
    Fintype.card {f : MVAssignment (StampCrease 3 1) //
        IsLocallyFlatFoldableMiuraOri α₁ α₂ f} = 4 ∧
      Fintype.card {f : MVAssignment (StampCrease 3 2) //
        IsLocallyFlatFoldableMiuraOri α₁ α₂ f} = 18 ∧
      Fintype.card {f : MVAssignment (StampCrease 3 3) //
        IsLocallyFlatFoldableMiuraOri α₁ α₂ f} = 82 ∧
      Fintype.card {f : MVAssignment (StampCrease 3 4) //
        IsLocallyFlatFoldableMiuraOri α₁ α₂ f} = 374 ∧
      Fintype.card {f : MVAssignment (StampCrease 3 5) //
        IsLocallyFlatFoldableMiuraOri α₁ α₂ f} = 1706 ∧
      ∀ {n : ℕ}, 1 ≤ n →
        Fintype.card {f : MVAssignment (StampCrease 3 (n + 2)) //
            IsLocallyFlatFoldableMiuraOri α₁ α₂ f} +
          2 * Fintype.card {f : MVAssignment (StampCrease 3 n) //
            IsLocallyFlatFoldableMiuraOri α₁ α₂ f} =
          5 * Fintype.card {f : MVAssignment (StampCrease 3 (n + 1)) //
            IsLocallyFlatFoldableMiuraOri α₁ α₂ f} := by
  have htr : ∀ k : ℕ, Fintype.card {f : MVAssignment (StampCrease 3 k) //
      IsLocallyFlatFoldableMiuraOri α₁ α₂ f} = Fintype.card (RectGridHeightFn 3 k) :=
    fun k ↦ Fintype.card_congr (miuraOriEquivHeightFn h1 h2 3 k)
  obtain ⟨c1, c2, c3, c4, c5, crec⟩ := card_rectGridHeightFn_three
  refine ⟨(htr 1).trans c1, (htr 2).trans c2, (htr 3).trans c3,
    (htr 4).trans c4, (htr 5).trans c5, fun {n} hn ↦ ?_⟩
  rw [htr (n + 2), htr n, htr (n + 1)]
  exact crec hn

end ThreeRowVertexCount

end Papers.arxiv_2606_22614
