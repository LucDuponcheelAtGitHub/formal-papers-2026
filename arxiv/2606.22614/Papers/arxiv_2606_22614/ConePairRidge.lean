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

public import Papers.arxiv_2606_22614.DegreeFourBoundaries

/-!
# Ridge Lemma and Central Diagonal Arm for Cone-Pair Envelopes

Formalization of the Ridge Lemma (Lemma 3.10) and the Central Diagonal Arm corollary
(Corollary 3.11) characterizing all strict local maxima of a cone-pair envelope
`conePairRaw` $p_1$ $p_2$ $\delta$ whose apexes differ in both coordinates.

## Main declarations

- **Qualifying off-ridge corners**: `Papers.«arxiv-2606.22614».IsQualifyingOffRidgeCorner`,
  `Papers.«arxiv-2606.22614».isQualifyingOffRidgeCorner_def`,
  `Papers.«arxiv-2606.22614».isQualifyingOffRidgeCorner_iff`.
- **Ridge Lemma**: `Papers.«arxiv-2606.22614».isStrictLocalMax_conePairRaw_iff`,
  `Papers.«arxiv-2606.22614».isStrictLocalMax_conePairHeightFn_iff_ridge`,
  `Papers.«arxiv-2606.22614».disjoint_ridgeAdmissible_qualifyingOffRidgeCorner`,
  `Papers.«arxiv-2606.22614».strictLocalMaxSet_conePairRaw_eq`.
- **Central Diagonal Arm**: `Papers.«arxiv-2606.22614».centralBlock`,
  `Papers.«arxiv-2606.22614».mem_centralBlock_iff`,
  `Papers.«arxiv-2606.22614».centralBlock_subset_interiorCells`,
  `Papers.«arxiv-2606.22614».disjoint_centralBlock_boundaryCells`,
  `Papers.«arxiv-2606.22614».onConePairRidge_centralBlock_iff_aligned`,
  `Papers.«arxiv-2606.22614».onConePairRidge_centralBlock_iff_antiAligned`,
  `Papers.«arxiv-2606.22614».card_strictLocalMaxSet_conePairRaw_eq_central_add_boundary`,
  `Papers.«arxiv-2606.22614».card_strictLocalExtremaSet_conePairHeightFn_eq_two_add`.

## Source correspondence

- `main.tex` (`arXiv:2606.22614v2`, Section 3):
  - Lemma 3.10: `IsQualifyingOffRidgeCorner`, `isStrictLocalMax_conePairRaw_iff`,
    `strictLocalMaxSet_conePairRaw_eq` (the characterization holds for all $\delta \in \mathbb{Z}$
    whenever $r_1 \ne r_2$ and $s_1 \ne s_2$).
  - Corollary 3.11: `centralBlock`, `onConePairRidge_centralBlock_iff_aligned`,
    `onConePairRidge_centralBlock_iff_antiAligned`,
    `card_strictLocalMaxSet_conePairRaw_eq_central_add_boundary`.
-/

public section

namespace Papers.arxiv_2606_22614

open Combinatorics.Grid

section RidgeLemma

/-- A grid corner $v$ is a *qualifying off-ridge corner* for $(p_1, p_2, \delta)$ if $v$ lies off
the ridge (`¬ OnConePairRidge p₁ p₂ δ v`) and the nearer apex at $v$ avoids both grid sides
incident to $v$. -/
def IsQualifyingOffRidgeCorner {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (δ : ℤ)
    (v : Fin m × Fin n) : Prop :=
  IsCornerCell v ∧ ¬ OnConePairRidge p₁ p₂ δ v ∧
    (if (rectGridDist p₁ v : ℤ) < δ + (rectGridDist p₂ v : ℤ)
      then p₁.1 ≠ v.1 ∧ p₁.2 ≠ v.2 else p₂.1 ≠ v.1 ∧ p₂.2 ≠ v.2)

/-- Definitional expansion of `IsQualifyingOffRidgeCorner`. -/
lemma isQualifyingOffRidgeCorner_def {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (δ : ℤ)
    (v : Fin m × Fin n) :
    IsQualifyingOffRidgeCorner p₁ p₂ δ v =
      (IsCornerCell v ∧ ¬ OnConePairRidge p₁ p₂ δ v ∧
        (if (rectGridDist p₁ v : ℤ) < δ + (rectGridDist p₂ v : ℤ)
          then p₁.1 ≠ v.1 ∧ p₁.2 ≠ v.2 else p₂.1 ≠ v.1 ∧ p₂.2 ≠ v.2)) := by rfl

/-- Characterization of `IsQualifyingOffRidgeCorner`. -/
@[simp] lemma isQualifyingOffRidgeCorner_iff {m n : ℕ} {p₁ p₂ : Fin m × Fin n} {δ : ℤ}
    {v : Fin m × Fin n} :
    IsQualifyingOffRidgeCorner p₁ p₂ δ v ↔
      IsCornerCell v ∧ ¬ OnConePairRidge p₁ p₂ δ v ∧
        (if (rectGridDist p₁ v : ℤ) < δ + (rectGridDist p₂ v : ℤ)
          then p₁.1 ≠ v.1 ∧ p₁.2 ≠ v.2 else p₂.1 ≠ v.1 ∧ p₂.2 ≠ v.2) := Iff.rfl

/-- Decidability of `IsQualifyingOffRidgeCorner`. -/
instance instDecidablePredIsQualifyingOffRidgeCorner {m n : ℕ} (p₁ p₂ : Fin m × Fin n)
    (δ : ℤ) : DecidablePred (IsQualifyingOffRidgeCorner p₁ p₂ δ) :=
  fun v ↦ decidable_of_iff
    (IsCornerCell v ∧ ¬ OnConePairRidge p₁ p₂ δ v ∧
      (if (rectGridDist p₁ v : ℤ) < δ + (rectGridDist p₂ v : ℤ)
        then p₁.1 ≠ v.1 ∧ p₁.2 ≠ v.2 else p₂.1 ≠ v.1 ∧ p₂.2 ≠ v.2))
    isQualifyingOffRidgeCorner_iff.symm

private lemma two_le_of_fin_ne {k : ℕ} {a b : Fin k} (hne : a ≠ b) : 2 ≤ k := by
  have ha := a.isLt
  have hb := b.isLt
  have hv : a.1 ≠ b.1 := Fin.val_ne_of_ne hne
  omega

private lemma forall_adj_dist_sub_one_iff_corner_ne {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (p v : Fin m × Fin n) :
    (∀ u : Fin m × Fin n, (rectGridGraph m n).Adj v u → rectGridDist p u + 1 = rectGridDist p v) ↔
      IsCornerCell v ∧ p.1 ≠ v.1 ∧ p.2 ≠ v.2 := by
  constructor
  · intro h
    have hv1_lt := v.1.isLt
    have hv2_lt := v.2.isLt
    have hrow : v.1.1 = 0 ∨ v.1.1 = m - 1 := by
      by_contra hnot
      push Not at hnot
      let uDown : Fin m × Fin n := (⟨v.1.1 + 1, by omega⟩, v.2)
      let uUp : Fin m × Fin n := (⟨v.1.1 - 1, by omega⟩, v.2)
      have hdDown := h uDown (rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩))
      have hdUp := h uUp (rectGridGraph_adj_iff.mpr
        (Or.inr ⟨rfl, Or.inr (by dsimp only [uUp]; omega)⟩))
      rw [rectGridDist_def, rectGridDist_def] at hdDown hdUp
      dsimp only [uDown, uUp] at hdDown hdUp
      omega
    have hcol : v.2.1 = 0 ∨ v.2.1 = n - 1 := by
      by_contra hnot
      push Not at hnot
      let uRight : Fin m × Fin n := (v.1, ⟨v.2.1 + 1, by omega⟩)
      let uLeft : Fin m × Fin n := (v.1, ⟨v.2.1 - 1, by omega⟩)
      have hdRight := h uRight (rectGridGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩))
      have hdLeft := h uLeft (rectGridGraph_adj_iff.mpr
        (Or.inl ⟨rfl, Or.inr (by dsimp only [uLeft]; omega)⟩))
      rw [rectGridDist_def, rectGridDist_def] at hdRight hdLeft
      dsimp only [uRight, uLeft] at hdRight hdLeft
      omega
    have hp1 : p.1 ≠ v.1 := by
      intro heq
      rcases hrow with h0 | hm1
      · let u : Fin m × Fin n := (⟨1, by omega⟩, v.2)
        have hd := h u (rectGridGraph_adj_iff.mpr
          (Or.inr ⟨rfl, Or.inl (by dsimp only [u]; omega)⟩))
        rw [rectGridDist_def, rectGridDist_def, heq] at hd
        dsimp only [u] at hd
        omega
      · let u : Fin m × Fin n := (⟨m - 2, by omega⟩, v.2)
        have hd := h u (rectGridGraph_adj_iff.mpr
          (Or.inr ⟨rfl, Or.inr (by dsimp only [u]; omega)⟩))
        rw [rectGridDist_def, rectGridDist_def, heq] at hd
        dsimp only [u] at hd
        omega
    have hp2 : p.2 ≠ v.2 := by
      intro heq
      rcases hcol with h0 | hn1
      · let u : Fin m × Fin n := (v.1, ⟨1, by omega⟩)
        have hd := h u (rectGridGraph_adj_iff.mpr
          (Or.inl ⟨rfl, Or.inl (by dsimp only [u]; omega)⟩))
        rw [rectGridDist_def, rectGridDist_def, heq] at hd
        dsimp only [u] at hd
        omega
      · let u : Fin m × Fin n := (v.1, ⟨n - 2, by omega⟩)
        have hd := h u (rectGridGraph_adj_iff.mpr
          (Or.inl ⟨rfl, Or.inr (by dsimp only [u]; omega)⟩))
        rw [rectGridDist_def, rectGridDist_def, heq] at hd
        dsimp only [u] at hd
        omega
    exact ⟨isCornerCell_iff.mpr ⟨hrow, hcol⟩, hp1, hp2⟩
  · rintro ⟨hc, hp1, hp2⟩ u hadj
    exact rectGridDist_adj_sub_one_of_corner_ne hc hp1 hp2 hadj

private lemma onConePairRidge_strictLocalMax_iff_doublyAdmissible {m n : ℕ}
    {p₁ p₂ : Fin m × Fin n} (hr : p₁.1 ≠ p₂.1) (hs : p₁.2 ≠ p₂.2) (δ : ℤ)
    {v : Fin m × Fin n} (hon : OnConePairRidge p₁ p₂ δ v) :
    IsStrictLocalMax (conePairRaw p₁ p₂ δ) v ↔ IsDoublyAdmissible p₁ p₂ v := by
  rw [onConePairRidge_iff] at hon
  have hstep_iff : ∀ u : Fin m × Fin n, (rectGridGraph m n).Adj v u →
      (conePairRaw p₁ p₂ δ u < conePairRaw p₁ p₂ δ v ↔
        rectGridDist p₁ u + 1 = rectGridDist p₁ v ∨
          rectGridDist p₂ u + 1 = rectGridDist p₂ v) := fun u hadj ↦ by
    have h1 := rectGridDist_adj_natAbs_eq_one p₁ hadj
    have h2 := rectGridDist_adj_natAbs_eq_one p₂ hadj
    simp only [conePairRaw_apply]
    omega
  rw [isStrictLocalMax_iff]
  have hr_val : p₁.1.1 ≠ p₂.1.1 := Fin.val_ne_of_ne hr
  have hs_val : p₁.2.1 ≠ p₂.2.1 := Fin.val_ne_of_ne hs
  have hp1_lt := p₁.1.isLt
  have hp2_lt := p₂.1.isLt
  have hq1_lt := p₁.2.isLt
  have hq2_lt := p₂.2.isLt
  have hv1_lt := v.1.isLt
  have hv2_lt := v.2.isLt
  constructor
  · intro hmax
    have hfor : ∀ u : Fin m × Fin n, (rectGridGraph m n).Adj v u →
        rectGridDist p₁ u + 1 = rectGridDist p₁ v ∨
          rectGridDist p₂ u + 1 = rectGridDist p₂ v := fun u hadj ↦
      (hstep_iff u hadj).mp (hmax u hadj)
    rw [isDoublyAdmissible_iff, isAdmissibleRow_iff, isAdmissibleCol_iff]
    refine ⟨?_, ?_⟩
    · by_cases hv0 : v.1.1 = 0
      · exact Or.inl hv0
      · by_cases hvm : v.1.1 = m - 1
        · exact Or.inr (Or.inl hvm)
        · refine Or.inr (Or.inr ⟨?_, ?_⟩)
          · let uUp : Fin m × Fin n := (⟨v.1.1 - 1, by omega⟩, v.2)
            have hup := hfor uUp (rectGridGraph_adj_iff.mpr
              (Or.inr ⟨rfl, Or.inr (by dsimp only [uUp]; omega)⟩))
            rw [rectGridDist_def, rectGridDist_def, rectGridDist_def, rectGridDist_def] at hup
            dsimp only [uUp] at hup
            omega
          · let uDown : Fin m × Fin n := (⟨v.1.1 + 1, by omega⟩, v.2)
            have hdown := hfor uDown (rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩))
            rw [rectGridDist_def, rectGridDist_def, rectGridDist_def, rectGridDist_def] at hdown
            dsimp only [uDown] at hdown
            omega
    · by_cases hv0 : v.2.1 = 0
      · exact Or.inl hv0
      · by_cases hvn : v.2.1 = n - 1
        · exact Or.inr (Or.inl hvn)
        · refine Or.inr (Or.inr ⟨?_, ?_⟩)
          · let uLeft : Fin m × Fin n := (v.1, ⟨v.2.1 - 1, by omega⟩)
            have hleft := hfor uLeft (rectGridGraph_adj_iff.mpr
              (Or.inl ⟨rfl, Or.inr (by dsimp only [uLeft]; omega)⟩))
            rw [rectGridDist_def, rectGridDist_def, rectGridDist_def, rectGridDist_def] at hleft
            dsimp only [uLeft] at hleft
            omega
          · let uRight : Fin m × Fin n := (v.1, ⟨v.2.1 + 1, by omega⟩)
            have hright := hfor uRight (rectGridGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩))
            rw [rectGridDist_def, rectGridDist_def, rectGridDist_def, rectGridDist_def] at hright
            dsimp only [uRight] at hright
            omega
  · intro hadm u hadj
    rw [hstep_iff u hadj]
    rw [isDoublyAdmissible_iff, isAdmissibleRow_iff, isAdmissibleCol_iff] at hadm
    rcases rectGridGraph_adj_iff_step.mp hadj with hup | hdown | hleft | hright
    · rw [isUpStep_iff] at hup
      have h2v : (u.2 : ℤ) = v.2 := congrArg (fun x : Fin n ↦ (x : ℤ)) hup.2
      rw [rectGridDist_def, rectGridDist_def, rectGridDist_def, rectGridDist_def, h2v]
      omega
    · rw [isDownStep_iff] at hdown
      have h2v : (u.2 : ℤ) = v.2 := congrArg (fun x : Fin n ↦ (x : ℤ)) hdown.2
      rw [rectGridDist_def, rectGridDist_def, rectGridDist_def, rectGridDist_def, h2v]
      omega
    · rw [isLeftStep_iff] at hleft
      have h1v : (u.1 : ℤ) = v.1 := congrArg (fun x : Fin m ↦ (x : ℤ)) hleft.1
      rw [rectGridDist_def, rectGridDist_def, rectGridDist_def, rectGridDist_def, h1v]
      omega
    · rw [isRightStep_iff] at hright
      have h1v : (u.1 : ℤ) = v.1 := congrArg (fun x : Fin m ↦ (x : ℤ)) hright.1
      rw [rectGridDist_def, rectGridDist_def, rectGridDist_def, rectGridDist_def, h1v]
      omega

/-- **Ridge Lemma**: when apexes $p_1, p_2$ differ in both coordinates ($r_1 \ne r_2$ and
$s_1 \ne s_2$), the strict local maxima of `conePairRaw` $p_1$ $p_2$ $\delta$ are precisely the
doubly admissible cells on the ridge together with the qualifying off-ridge corners. -/
theorem isStrictLocalMax_conePairRaw_iff {m n : ℕ} {p₁ p₂ : Fin m × Fin n}
    (hr : p₁.1 ≠ p₂.1) (hs : p₁.2 ≠ p₂.2) (δ : ℤ) (v : Fin m × Fin n) :
    IsStrictLocalMax (conePairRaw p₁ p₂ δ) v ↔
      (OnConePairRidge p₁ p₂ δ v ∧ IsDoublyAdmissible p₁ p₂ v) ∨
        IsQualifyingOffRidgeCorner p₁ p₂ δ v := by
  have hm2 : 2 ≤ m := two_le_of_fin_ne hr
  have hn2 : 2 ≤ n := two_le_of_fin_ne hs
  by_cases hon : OnConePairRidge p₁ p₂ δ v
  · have hoff : ¬ IsQualifyingOffRidgeCorner p₁ p₂ δ v := fun h ↦ h.2.1 hon
    simp only [hon, true_and, hoff, or_false]
    exact onConePairRidge_strictLocalMax_iff_doublyAdmissible hr hs δ hon
  · simp only [isQualifyingOffRidgeCorner_iff, hon, not_false_eq_true, true_and, false_and,
      false_or]
    rw [onConePairRidge_iff] at hon
    rcases lt_or_gt_of_ne hon with hlt | hgt
    · rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hlt)]
      have hiff : IsStrictLocalMax (conePairRaw p₁ p₂ δ) v ↔
          ∀ u : Fin m × Fin n, (rectGridGraph m n).Adj v u →
            rectGridDist p₁ u + 1 = rectGridDist p₁ v := by
        rw [isStrictLocalMax_iff]
        refine forall₂_congr fun u hu ↦ ?_
        have h1 := rectGridDist_adj_natAbs_eq_one p₁ hu
        have h2 := rectGridDist_adj_natAbs_eq_one p₂ hu
        simp only [conePairRaw_apply]
        omega
      exact hiff.trans (forall_adj_dist_sub_one_iff_corner_ne hm2 hn2 p₁ v)
    · rw [ite_eq_right_iff.mpr fun hnot ↦ absurd hnot (not_lt.mpr hgt.le)]
      have hiff : IsStrictLocalMax (conePairRaw p₁ p₂ δ) v ↔
          ∀ u : Fin m × Fin n, (rectGridGraph m n).Adj v u →
            rectGridDist p₂ u + 1 = rectGridDist p₂ v := by
        rw [isStrictLocalMax_iff]
        refine forall₂_congr fun u hu ↦ ?_
        have h1 := rectGridDist_adj_natAbs_eq_one p₁ hu
        have h2 := rectGridDist_adj_natAbs_eq_one p₂ hu
        simp only [conePairRaw_apply]
        omega
      exact hiff.trans (forall_adj_dist_sub_one_iff_corner_ne hm2 hn2 p₂ v)

/-- Ridge Lemma stated directly for the normalized height function `conePairHeightFn`. -/
theorem isStrictLocalMax_conePairHeightFn_iff_ridge {m n : ℕ} {p₁ p₂ : Fin m × Fin n}
    (hr : p₁.1 ≠ p₂.1) (hs : p₁.2 ≠ p₂.2) (δ : ℤ)
    (hpar : Even (δ - (rectGridDist p₁ p₂ : ℤ))) (v : Fin m × Fin n) :
    IsStrictLocalMax (conePairHeightFn p₁ p₂ δ hpar) v ↔
      (OnConePairRidge p₁ p₂ δ v ∧ IsDoublyAdmissible p₁ p₂ v) ∨
        IsQualifyingOffRidgeCorner p₁ p₂ δ v := by
  rw [isStrictLocalMax_conePairHeightFn_iff]
  exact isStrictLocalMax_conePairRaw_iff hr hs δ v

/-- The doubly admissible ridge cells and qualifying off-ridge corners are disjoint. -/
lemma disjoint_ridgeAdmissible_qualifyingOffRidgeCorner {m n : ℕ}
    (p₁ p₂ : Fin m × Fin n) (δ : ℤ) :
    Disjoint
      (Finset.univ.filter fun v : Fin m × Fin n ↦
        OnConePairRidge p₁ p₂ δ v ∧ IsDoublyAdmissible p₁ p₂ v)
      (Finset.univ.filter (IsQualifyingOffRidgeCorner p₁ p₂ δ)) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  rw [Finset.mem_filter] at h1 h2
  exact h2.2.2.1 h1.2.1

/-- Explicit disjoint-union decomposition of `strictLocalMaxSet` (`conePairRaw` $p_1$ $p_2$
$\delta$) into doubly admissible ridge cells and qualifying off-ridge corners. -/
theorem strictLocalMaxSet_conePairRaw_eq {m n : ℕ} {p₁ p₂ : Fin m × Fin n}
    (hr : p₁.1 ≠ p₂.1) (hs : p₁.2 ≠ p₂.2) (δ : ℤ) :
    strictLocalMaxSet (conePairRaw p₁ p₂ δ) =
      (Finset.univ.filter fun v ↦ OnConePairRidge p₁ p₂ δ v ∧ IsDoublyAdmissible p₁ p₂ v) ∪
        Finset.univ.filter (IsQualifyingOffRidgeCorner p₁ p₂ δ) := by
  ext v
  simp only [mem_strictLocalMaxSet_iff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact isStrictLocalMax_conePairRaw_iff hr hs δ v

end RidgeLemma

section CentralDiagonalArm

/-- The open central rectangle $(r_1, r_2) \times (\min(s_1, s_2), \max(s_1, s_2))$ strictly
between the row and column coordinates of $p_1$ and $p_2$. -/
def centralBlock {m n : ℕ} (p₁ p₂ : Fin m × Fin n) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun v ↦
    min p₁.1.1 p₂.1.1 < v.1.1 ∧ v.1.1 < max p₁.1.1 p₂.1.1 ∧
      min p₁.2.1 p₂.2.1 < v.2.1 ∧ v.2.1 < max p₁.2.1 p₂.2.1

/-- Definitional expansion of `centralBlock`. -/
lemma centralBlock_def {m n : ℕ} (p₁ p₂ : Fin m × Fin n) :
    centralBlock p₁ p₂ =
      Finset.univ.filter fun v ↦
        min p₁.1.1 p₂.1.1 < v.1.1 ∧ v.1.1 < max p₁.1.1 p₂.1.1 ∧
          min p₁.2.1 p₂.2.1 < v.2.1 ∧ v.2.1 < max p₁.2.1 p₂.2.1 := by rfl

/-- Membership characterization of `centralBlock`. -/
@[simp] lemma mem_centralBlock_iff {m n : ℕ} {p₁ p₂ v : Fin m × Fin n} :
    v ∈ centralBlock p₁ p₂ ↔
      min p₁.1.1 p₂.1.1 < v.1.1 ∧ v.1.1 < max p₁.1.1 p₂.1.1 ∧
        min p₁.2.1 p₂.2.1 < v.2.1 ∧ v.2.1 < max p₁.2.1 p₂.2.1 := by
  simp [centralBlock_def]

/-- Every cell of `centralBlock` $p_1$ $p_2$ is an interior cell. -/
lemma centralBlock_subset_interiorCells {m n : ℕ} (p₁ p₂ : Fin m × Fin n) :
    centralBlock p₁ p₂ ⊆ interiorCells m n := by
  intro v hv
  rw [mem_centralBlock_iff] at hv
  rw [mem_interiorCells_iff, isInteriorCell_iff]
  have hp11 := p₁.1.isLt
  have hp21 := p₂.1.isLt
  have hp12 := p₁.2.isLt
  have hp22 := p₂.2.isLt
  omega

/-- `centralBlock` $p_1$ $p_2$ is disjoint from `boundaryCells` $m$ $n$. -/
lemma disjoint_centralBlock_boundaryCells {m n : ℕ} (p₁ p₂ : Fin m × Fin n) :
    Disjoint (centralBlock p₁ p₂) (boundaryCells m n) :=
  Finset.disjoint_of_subset_left (centralBlock_subset_interiorCells p₁ p₂)
    (disjoint_boundaryCells_interiorCells m n).symm

/-- Every cell of `centralBlock` $p_1$ $p_2$ is doubly admissible. -/
lemma centralBlock_subset_doublyAdmissible {m n : ℕ} {p₁ p₂ v : Fin m × Fin n}
    (hv : v ∈ centralBlock p₁ p₂) :
    IsDoublyAdmissible p₁ p₂ v := by
  rw [mem_centralBlock_iff] at hv
  rw [isDoublyAdmissible_iff, isAdmissibleRow_iff, isAdmissibleCol_iff]
  exact ⟨Or.inr (Or.inr ⟨hv.1, hv.2.1⟩), Or.inr (Or.inr ⟨hv.2.2.1, hv.2.2.2⟩)⟩

/-- For aligned apexes ($r_1 < r_2$ and $s_1 < s_2$, or $r_2 < r_1$ and $s_2 < s_1$), the ridge
inside `centralBlock` $p_1$ $p_2$ is a single antidiagonal $i + j = \mathrm{const}$. -/
theorem onConePairRidge_centralBlock_iff_aligned {m n : ℕ} {p₁ p₂ v : Fin m × Fin n} (δ : ℤ)
    (hal : (p₁.1.1 < p₂.1.1 ∧ p₁.2.1 < p₂.2.1) ∨ (p₂.1.1 < p₁.1.1 ∧ p₂.2.1 < p₁.2.1))
    (hv : v ∈ centralBlock p₁ p₂) :
    OnConePairRidge p₁ p₂ δ v ↔
      2 * ((v.1 : ℤ) + v.2) =
        (p₁.1 : ℤ) + p₁.2 + p₂.1 + p₂.2 + (if p₁.1.1 < p₂.1.1 then δ else -δ) := by
  rw [mem_centralBlock_iff] at hv
  rw [onConePairRidge_iff, rectGridDist_def, rectGridDist_def]
  rcases hal with ⟨hr, hs⟩ | ⟨hr, hs⟩ <;> split_ifs <;> omega

/-- For anti-aligned apexes ($r_1 < r_2$ and $s_2 < s_1$, or $r_2 < r_1$ and $s_1 < s_2$), the
ridge inside `centralBlock` $p_1$ $p_2$ is a single main diagonal $i - j = \mathrm{const}$. -/
theorem onConePairRidge_centralBlock_iff_antiAligned {m n : ℕ} {p₁ p₂ v : Fin m × Fin n}
    (δ : ℤ)
    (haa : (p₁.1.1 < p₂.1.1 ∧ p₂.2.1 < p₁.2.1) ∨ (p₂.1.1 < p₁.1.1 ∧ p₁.2.1 < p₂.2.1))
    (hv : v ∈ centralBlock p₁ p₂) :
    OnConePairRidge p₁ p₂ δ v ↔
      2 * ((v.1 : ℤ) - v.2) =
        (p₁.1 : ℤ) - p₁.2 + p₂.1 - p₂.2 + (if p₁.1.1 < p₂.1.1 then δ else -δ) := by
  rw [mem_centralBlock_iff] at hv
  rw [onConePairRidge_iff, rectGridDist_def, rectGridDist_def]
  rcases haa with ⟨hr, hs⟩ | ⟨hr, hs⟩ <;> split_ifs <;> omega

/-- Inside `interiorCells`, the strict local maxima of `conePairRaw` $p_1$ $p_2$ $\delta$ coincide
with the ridge cells in `centralBlock` $p_1$ $p_2$. -/
theorem centralBlock_filter_onConePairRidge_eq_inter_interiorCells {m n : ℕ}
    {p₁ p₂ : Fin m × Fin n} (hr : p₁.1 ≠ p₂.1) (hs : p₁.2 ≠ p₂.2) (δ : ℤ) :
    (centralBlock p₁ p₂).filter (OnConePairRidge p₁ p₂ δ) =
      strictLocalMaxSet (conePairRaw p₁ p₂ δ) ∩ interiorCells m n := by
  ext v
  simp only [Finset.mem_filter, mem_centralBlock_iff, Finset.mem_inter, mem_strictLocalMaxSet_iff,
    mem_interiorCells_iff]
  rw [isStrictLocalMax_conePairRaw_iff hr hs δ v]
  constructor
  · rintro ⟨hmem, hon⟩
    have hcb : v ∈ centralBlock p₁ p₂ := mem_centralBlock_iff.mpr hmem
    have hint : v ∈ interiorCells m n := centralBlock_subset_interiorCells p₁ p₂ hcb
    exact ⟨Or.inl ⟨hon, centralBlock_subset_doublyAdmissible hcb⟩,
      mem_interiorCells_iff.mp hint⟩
  · rintro ⟨hmax, hint⟩
    have hnot_corner : ¬ IsCornerCell v := fun hc ↦
      (isInteriorCell_iff_not_isBoundaryCell v).mp hint hc.isBoundaryCell
    rcases hmax with ⟨hon, hadm⟩ | hcorner
    · rw [isInteriorCell_iff] at hint
      rw [isDoublyAdmissible_iff, isAdmissibleRow_iff, isAdmissibleCol_iff] at hadm
      have hrow : min p₁.1.1 p₂.1.1 < v.1.1 ∧ v.1.1 < max p₁.1.1 p₂.1.1 := by
        rcases hadm.1 with h0 | hm | hbet
        · omega
        · omega
        · exact hbet
      have hcol : min p₁.2.1 p₂.2.1 < v.2.1 ∧ v.2.1 < max p₁.2.1 p₂.2.1 := by
        rcases hadm.2 with h0 | hn | hbet
        · omega
        · omega
        · exact hbet
      exact ⟨⟨hrow.1, hrow.2, hcol.1, hcol.2⟩, hon⟩
    · exact absurd hcorner.1 hnot_corner

/-- **Central Diagonal Arm Partition Identity**: $M = L + B$, where $M$ is the total number of
strict local maxima of `conePairRaw` $p_1$ $p_2$ $\delta$, $L$ is the number of ridge cells in
`centralBlock` $p_1$ $p_2$, and $B$ is the number of strict local maxima on `boundaryCells`. -/
theorem card_strictLocalMaxSet_conePairRaw_eq_central_add_boundary {m n : ℕ}
    {p₁ p₂ : Fin m × Fin n} (hr : p₁.1 ≠ p₂.1) (hs : p₁.2 ≠ p₂.2) (δ : ℤ) :
    (strictLocalMaxSet (conePairRaw p₁ p₂ δ)).card =
      ((centralBlock p₁ p₂).filter (OnConePairRidge p₁ p₂ δ)).card +
        (strictLocalMaxSet (conePairRaw p₁ p₂ δ) ∩ boundaryCells m n).card := by
  have hunion :
      (strictLocalMaxSet (conePairRaw p₁ p₂ δ) ∩ interiorCells m n) ∪
        (strictLocalMaxSet (conePairRaw p₁ p₂ δ) ∩ boundaryCells m n) =
        strictLocalMaxSet (conePairRaw p₁ p₂ δ) := by
    rw [← Finset.inter_union_distrib_left, Finset.union_comm, boundaryCells_union_interiorCells,
      Finset.inter_univ]
  have hdisj :
      Disjoint
        (strictLocalMaxSet (conePairRaw p₁ p₂ δ) ∩ interiorCells m n)
        (strictLocalMaxSet (conePairRaw p₁ p₂ δ) ∩ boundaryCells m n) :=
    (disjoint_boundaryCells_interiorCells m n).symm.mono
      Finset.inter_subset_right Finset.inter_subset_right
  conv_lhs =>
    rw [← hunion, Finset.card_union_of_disjoint hdisj,
      ← centralBlock_filter_onConePairRidge_eq_inter_interiorCells hr hs δ]

/-- Central Diagonal Arm partition identity for the normalized `conePairHeightFn` together with
the exact strict local extrema count $2 + L + B$ when both apexes are active. -/
theorem card_strictLocalExtremaSet_conePairHeightFn_eq_two_add {m n : ℕ}
    {p₁ p₂ : Fin m × Fin n} (hr : p₁.1 ≠ p₂.1) (hs : p₁.2 ≠ p₂.2) {δ : ℤ}
    (hpar : Even (δ - (rectGridDist p₁ p₂ : ℤ)))
    (hlo : -(rectGridDist p₁ p₂ : ℤ) < δ) (hhi : δ < (rectGridDist p₁ p₂ : ℤ)) :
    (strictLocalExtremaSet (conePairHeightFn p₁ p₂ δ hpar)).card =
      ((centralBlock p₁ p₂).filter (OnConePairRidge p₁ p₂ δ)).card +
        (strictLocalMaxSet (conePairRaw p₁ p₂ δ) ∩ boundaryCells m n).card + 2 := by
  have hm2 : 2 ≤ m := two_le_of_fin_ne hr
  have hn2 : 2 ≤ n := two_le_of_fin_ne hs
  have hmn2 : 2 ≤ m * n := by nlinarith
  have hp_ne : p₁ ≠ p₂ := fun heq ↦ hr (congrArg Prod.fst heq)
  have hmin : strictLocalMinSet (conePairHeightFn p₁ p₂ δ hpar) = {p₁, p₂} :=
    (strictLocalMinSet_conePairHeightFn_eq_pair_iff hp_ne hpar).mpr ⟨hlo, hhi⟩
  rw [card_strictLocalExtremaSet_eq hmn2, strictLocalMaxSet_conePairHeightFn,
    card_strictLocalMaxSet_conePairRaw_eq_central_add_boundary hr hs δ, hmin,
    Finset.card_pair hp_ne]

end CentralDiagonalArm

end Papers.arxiv_2606_22614
