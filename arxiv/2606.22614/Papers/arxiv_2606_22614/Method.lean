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

public import Papers.arxiv_2606_22614.Defs
public import PaperLib.Combinatorics.OrigamiFlatFold.MiuraOri
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Height-Function Reduction: Isomorphism, Degree-Extrema, and Cones

Formalization of Section 2 of Chakshu Gupta, *Height functions on the
$m \times n$ Miura-ori flip graph: degree sequence and diameter* (`arXiv:2606.22614v2`).

## Main declarations

- **Isomorphism and color inversion (Equation (1))**:
  `Papers.«arxiv-2606.22614».miuraFlipIsoHeight`,
  `Papers.«arxiv-2606.22614».miuraFlipIsoHeightReal`,
  `Papers.«arxiv-2606.22614».miuraFlipIsoRecoloringQuotient`,
  `Papers.«arxiv-2606.22614».miuraFlipIsoRecoloringQuotientReal`,
  `Papers.«arxiv-2606.22614».heightFlipGraphNegIso`,
  `Papers.«arxiv-2606.22614».degree_heightFlipGraph_neg`.
- **Degree-extrema correspondence (Lemma 2.1)**:
  `Papers.«arxiv-2606.22614».flipAtVertex`,
  `Papers.«arxiv-2606.22614».adj_flipAtVertex`,
  `Papers.«arxiv-2606.22614».flipAtVertex_injOn`,
  `Papers.«arxiv-2606.22614».neighborFinset_heightFlipGraph_eq_image`,
  `Papers.«arxiv-2606.22614».degree_heightFlipGraph_eq_card_strictLocalExtremaSet`,
  `Papers.«arxiv-2606.22614».degree_miuraOrigamiFlipGraph_eq_card_strictLocalExtremaSet`,
  `Papers.«arxiv-2606.22614».degree_heightFlipGraph_one_two_standard`,
  `Papers.«arxiv-2606.22614».degree_miuraOrigamiFlipGraph_one_two_standard`,
  `Papers.«arxiv-2606.22614».degree_miuraOrigamiFlipGraph_one_three_ne_card_extrema`.
- **Cone lemma (Lemma 2.2)**:
  `Papers.«arxiv-2606.22614».eq_sub_rectGridDist_of_unique_max`,
  `Papers.«arxiv-2606.22614».eq_coneHeightFn_of_unique_max`,
  `Papers.«arxiv-2606.22614».eq_add_rectGridDist_of_unique_min`,
  `Papers.«arxiv-2606.22614».eq_antiConeHeightFn_of_unique_min`.
- **Cone classification (Corollary 2.3)**:
  `Papers.«arxiv-2606.22614».coneKappa`,
  `Papers.«arxiv-2606.22614».coneKappa_eq`,
  `Papers.«arxiv-2606.22614».degree_coneHeightFn`,
  `Papers.«arxiv-2606.22614».degree_antiConeHeightFn`,
  `Papers.«arxiv-2606.22614».degree_miuraOrigamiFlipGraph_coneHeightFn`,
  `Papers.«arxiv-2606.22614».degree_miuraOrigamiFlipGraph_antiConeHeightFn`.

## Source correspondence

- `main.tex` (`arXiv:2606.22614v2`, Section 2):
  Equation (1), Lemma 2.1, Lemma 2.2, Corollary 2.3.

## Formalization notes

- In `arXiv:2606.22614v2`, Lemma 2.1 states that for $mn \ge 3$ the
  degree of a vertex of $\mathrm{OFG}(M_{m,n})$ equals the number of strict local extrema of its
  height function. On the $1 \times 3$ strip ($mn = 3$), the Miura-ori flip graph is $K_4$
  (every vertex has degree $3$), whereas the standard height function $h(0,j) = j$ has only
  $2$ strict local extrema (and degree $2$ in the height-flip graph). The degree-extrema
  correspondence holds unconditionally on `Combinatorics.Grid.heightFlipGraph` for all
  $mn \ge 3$ and on `OrigamiFlatFold.miuraOrigamiFlipGraph` for all $m \ge 2$ and $n \ge 2$
  (see `degree_miuraOrigamiFlipGraph_one_three_ne_card_extrema`).

All results hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_22614

open Combinatorics.Grid OrigamiFlatFold

section FlipGraphIsomorphism

/-- Graph isomorphism between `OrigamiFlatFold.miuraOrigamiFlipGraph` and
`Combinatorics.Grid.heightFlipGraph` for `(2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2`. -/
def miuraFlipIsoHeight {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) (m n : ℕ)
    (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) :
    miuraOrigamiFlipGraph α₁ α₂ m n ≃g heightFlipGraph m n :=
  miuraOrigamiFlipGraphIsoHeightGraph h1 h2 m n hmn

/-- Definitional expansion of `miuraFlipIsoHeight`. -/
lemma miuraFlipIsoHeight_def {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) (m n : ℕ)
    (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) :
    (miuraFlipIsoHeight h1 h2 m n hmn).toEquiv = miuraOriEquivHeightFn h1 h2 m n :=
  miuraOrigamiFlipGraphIsoHeightGraph_def h1 h2 m n hmn

/-- Forward evaluation of `miuraFlipIsoHeight`. -/
@[simp] lemma miuraFlipIsoHeight_apply {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) (m n : ℕ)
    (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2)
    (f : {g : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ g}) :
    miuraFlipIsoHeight h1 h2 m n hmn f = miuraOriEquivHeightFn h1 h2 m n f :=
  miuraOrigamiFlipGraphIsoHeightGraph_apply h1 h2 m n hmn f

/-- Inverse evaluation of `miuraFlipIsoHeight`. -/
@[simp] lemma miuraFlipIsoHeight_symm_apply {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) (m n : ℕ)
    (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) (h : RectGridHeightFn m n) :
    (miuraFlipIsoHeight h1 h2 m n hmn).symm h = (miuraOriEquivHeightFn h1 h2 m n).symm h :=
  miuraOrigamiFlipGraphIsoHeightGraph_symm_apply h1 h2 m n hmn h

/-- Real-angle specialization of `miuraFlipIsoHeight` for `(θ, π - θ)` with `0 < θ < π / 2`. -/
noncomputable def miuraFlipIsoHeightReal {θ : ℝ} (hθ₁ : 0 < θ) (hθ₂ : θ < Real.pi / 2)
    (m n : ℕ) (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) :
    miuraOrigamiFlipGraph θ (Real.pi - θ) m n ≃g heightFlipGraph m n :=
  miuraFlipIsoHeight hθ₁ (by linarith) m n hmn

/-- Definitional expansion of `miuraFlipIsoHeightReal`. -/
lemma miuraFlipIsoHeightReal_def {θ : ℝ} (hθ₁ : 0 < θ) (hθ₂ : θ < Real.pi / 2)
    (m n : ℕ) (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) :
    miuraFlipIsoHeightReal hθ₁ hθ₂ m n hmn =
      miuraFlipIsoHeight hθ₁ (by linarith : θ < Real.pi - θ) m n hmn := by rfl

/-- Forward evaluation of `miuraFlipIsoHeightReal`. -/
@[simp] lemma miuraFlipIsoHeightReal_apply {θ : ℝ} (hθ₁ : 0 < θ) (hθ₂ : θ < Real.pi / 2)
    (m n : ℕ) (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2)
    (f : {g : MVAssignment (StampCrease m n) //
      IsLocallyFlatFoldableMiuraOri θ (Real.pi - θ) g}) :
    miuraFlipIsoHeightReal hθ₁ hθ₂ m n hmn f =
      miuraOriEquivHeightFn hθ₁ (by linarith : θ < Real.pi - θ) m n f := by
  rw [miuraFlipIsoHeightReal_def, miuraFlipIsoHeight_apply]

/-- Inverse evaluation of `miuraFlipIsoHeightReal`. -/
@[simp] lemma miuraFlipIsoHeightReal_symm_apply {θ : ℝ} (hθ₁ : 0 < θ) (hθ₂ : θ < Real.pi / 2)
    (m n : ℕ) (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) (h : RectGridHeightFn m n) :
    (miuraFlipIsoHeightReal hθ₁ hθ₂ m n hmn).symm h =
      (miuraOriEquivHeightFn hθ₁ (by linarith : θ < Real.pi - θ) m n).symm h := by
  rw [miuraFlipIsoHeightReal_def, miuraFlipIsoHeight_symm_apply]

/-- Graph isomorphism (Equation (1)) between `OrigamiFlatFold.miuraOrigamiFlipGraph` and
`Combinatorics.Grid.recoloringQuotientGraph` for `(2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2`. -/
def miuraFlipIsoRecoloringQuotient {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) (m n : ℕ)
    (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) :
    miuraOrigamiFlipGraph α₁ α₂ m n ≃g recoloringQuotientGraph m n :=
  miuraOrigamiFlipGraphIsoRecoloringQuotient h1 h2 m n hmn

/-- Definitional expansion of `miuraFlipIsoRecoloringQuotient`. -/
lemma miuraFlipIsoRecoloringQuotient_def {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) (m n : ℕ)
    (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) :
    miuraFlipIsoRecoloringQuotient h1 h2 m n hmn =
      miuraOrigamiFlipGraphIsoRecoloringQuotient h1 h2 m n hmn := by rfl

/-- Forward evaluation of `miuraFlipIsoRecoloringQuotient`. -/
@[simp] lemma miuraFlipIsoRecoloringQuotient_apply {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) (m n : ℕ)
    (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2)
    (f : {g : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ g}) :
    miuraFlipIsoRecoloringQuotient h1 h2 m n hmn f =
      (recoloringQuotientEquivHeightFn m n).symm (miuraOriToHeightFn h1 h2 f.2) :=
  miuraOrigamiFlipGraphIsoRecoloringQuotient_apply h1 h2 m n hmn f

/-- Inverse evaluation of `miuraFlipIsoRecoloringQuotient`. -/
@[simp] lemma miuraFlipIsoRecoloringQuotient_symm_apply {R : Type*} [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) (m n : ℕ)
    (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) (q : Quotient (colorShiftSetoid m n)) :
    (miuraFlipIsoRecoloringQuotient h1 h2 m n hmn).symm q =
      (miuraOriEquivHeightFn h1 h2 m n).symm (recoloringQuotientEquivHeightFn m n q) :=
  miuraOrigamiFlipGraphIsoRecoloringQuotient_symm_apply h1 h2 m n hmn q

/-- Real-angle specialization of `miuraFlipIsoRecoloringQuotient` for `(θ, π - θ)` with
`0 < θ < π / 2`. -/
noncomputable def miuraFlipIsoRecoloringQuotientReal {θ : ℝ} (hθ₁ : 0 < θ)
    (hθ₂ : θ < Real.pi / 2) (m n : ℕ) (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) :
    miuraOrigamiFlipGraph θ (Real.pi - θ) m n ≃g recoloringQuotientGraph m n :=
  miuraFlipIsoRecoloringQuotient hθ₁ (by linarith) m n hmn

/-- Definitional expansion of `miuraFlipIsoRecoloringQuotientReal`. -/
lemma miuraFlipIsoRecoloringQuotientReal_def {θ : ℝ} (hθ₁ : 0 < θ) (hθ₂ : θ < Real.pi / 2)
    (m n : ℕ) (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) :
    miuraFlipIsoRecoloringQuotientReal hθ₁ hθ₂ m n hmn =
      miuraFlipIsoRecoloringQuotient hθ₁ (by linarith : θ < Real.pi - θ) m n hmn := by rfl

/-- Forward evaluation of `miuraFlipIsoRecoloringQuotientReal`. -/
@[simp] lemma miuraFlipIsoRecoloringQuotientReal_apply {θ : ℝ} (hθ₁ : 0 < θ)
    (hθ₂ : θ < Real.pi / 2) (m n : ℕ) (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2)
    (f : {g : MVAssignment (StampCrease m n) //
      IsLocallyFlatFoldableMiuraOri θ (Real.pi - θ) g}) :
    miuraFlipIsoRecoloringQuotientReal hθ₁ hθ₂ m n hmn f =
      (recoloringQuotientEquivHeightFn m n).symm
        (miuraOriToHeightFn hθ₁ (by linarith : θ < Real.pi - θ) f.2) :=
  miuraFlipIsoRecoloringQuotient_apply hθ₁ (by linarith) m n hmn f

/-- Inverse evaluation of `miuraFlipIsoRecoloringQuotientReal`. -/
@[simp] lemma miuraFlipIsoRecoloringQuotientReal_symm_apply {θ : ℝ} (hθ₁ : 0 < θ)
    (hθ₂ : θ < Real.pi / 2) (m n : ℕ) (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2)
    (q : Quotient (colorShiftSetoid m n)) :
    (miuraFlipIsoRecoloringQuotientReal hθ₁ hθ₂ m n hmn).symm q =
      (miuraOriEquivHeightFn hθ₁ (by linarith : θ < Real.pi - θ) m n).symm
        (recoloringQuotientEquivHeightFn m n q) :=
  miuraFlipIsoRecoloringQuotient_symm_apply hθ₁ (by linarith) m n hmn q

/-- Transfer of vertex degrees between `OrigamiFlatFold.miuraOrigamiFlipGraph` and
`Combinatorics.Grid.heightFlipGraph` under `(2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2`. -/
theorem degree_miuraOrigamiFlipGraph_eq_heightFlipGraph {R : Type*} [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    {m n : ℕ} (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2)
    (f : {g : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ g}) :
    (miuraOrigamiFlipGraph α₁ α₂ m n).degree f =
      (heightFlipGraph m n).degree (miuraOriToHeightFn h1 h2 f.2) := by
  have hdeg := ((miuraFlipIsoHeight h1 h2 m n hmn).degree_eq f).symm
  rw [miuraFlipIsoHeight_apply, miuraOriEquivHeightFn_apply] at hdeg
  exact hdeg

/-- Color-inversion automorphism `h ↦ -h` on `Combinatorics.Grid.heightFlipGraph`. -/
def heightFlipGraphNegIso (m n : ℕ) : heightFlipGraph m n ≃g heightFlipGraph m n where
  toFun h := -h
  invFun h := -h
  left_inv := RectGridHeightFn.neg_neg
  right_inv := RectGridHeightFn.neg_neg
  map_rel_iff' {h₁ h₂} := by
    simp only [Equiv.coe_fn_mk, heightFlipGraph_adj, RectGridHeightFn.neg_apply]
    refine and_congr
      ⟨fun h heq ↦ h (congrArg Neg.neg heq),
       fun h heq ↦ h (by simpa using congrArg Neg.neg heq)⟩
      (exists_congr fun v ↦
        ⟨fun ⟨s, hs⟩ ↦ ⟨-s, fun w hw ↦ by have h := hs w hw; omega⟩,
         fun ⟨s, hs⟩ ↦ ⟨-s, fun w hw ↦ by have h := hs w hw; omega⟩⟩)

/-- Definitional expansion of `heightFlipGraphNegIso`. -/
lemma heightFlipGraphNegIso_def (m n : ℕ) :
    (heightFlipGraphNegIso m n : RectGridHeightFn m n → RectGridHeightFn m n) =
      fun h ↦ -h := by rfl

/-- Forward evaluation of `heightFlipGraphNegIso`. -/
@[simp] lemma heightFlipGraphNegIso_apply (m n : ℕ) (h : RectGridHeightFn m n) :
    heightFlipGraphNegIso m n h = -h := by rfl

/-- Inverse evaluation of `heightFlipGraphNegIso`. -/
@[simp] lemma heightFlipGraphNegIso_symm_apply (m n : ℕ) (h : RectGridHeightFn m n) :
    (heightFlipGraphNegIso m n).symm h = -h := by rfl

/-- Color inversion preserves degrees in `Combinatorics.Grid.heightFlipGraph`. -/
theorem degree_heightFlipGraph_neg (m n : ℕ) (h : RectGridHeightFn m n) :
    (heightFlipGraph m n).degree (-h) = (heightFlipGraph m n).degree h :=
  (heightFlipGraphNegIso m n).degree_eq h

end FlipGraphIsomorphism

section DegreeExtremaCorrespondence

private def flipDelta {m n : ℕ} (h : RectGridHeightFn m n) (v : Fin m × Fin n) : ℤ :=
  if IsStrictLocalMin h v then 2 else if IsStrictLocalMax h v then -2 else 0

private lemma flipDelta_eq_two_of_min {m n : ℕ} {h : RectGridHeightFn m n}
    {v : Fin m × Fin n} (hv : IsStrictLocalMin h v) :
    flipDelta h v = 2 := by
  simp [flipDelta, hv]

private lemma flipDelta_eq_neg_two_of_max {m n : ℕ} (hmn : 2 ≤ m * n)
    {h : RectGridHeightFn m n} {v : Fin m × Fin n} (hv : IsStrictLocalMax h v) :
    flipDelta h v = -2 := by
  have hnot : ¬ IsStrictLocalMin h v := fun hmin ↦
    Finset.disjoint_left.mp (disjoint_strictLocalMaxSet_strictLocalMinSet hmn h)
      (mem_strictLocalMaxSet_iff.mpr hv) (mem_strictLocalMinSet_iff.mpr hmin)
  simp [flipDelta, hv, hnot]

private lemma flipDelta_ne_zero {m n : ℕ} (hmn : 2 ≤ m * n)
    {h : RectGridHeightFn m n} {v : Fin m × Fin n} (hv : IsStrictLocalExtremum h v) :
    flipDelta h v = 2 ∨ flipDelta h v = -2 := by
  rcases isStrictLocalExtremum_iff.mp hv with hmax | hmin
  · exact Or.inr (flipDelta_eq_neg_two_of_max hmn hmax)
  · exact Or.inl (flipDelta_eq_two_of_min hmin)

private lemma isHeightFn_flipAtVertex_raw {m n : ℕ} (h : RectGridHeightFn m n)
    (v : Fin m × Fin n) :
    IsHeightFn (rectGridGraph m n)
      (fun w ↦ if w = v then h v + flipDelta h v else h w) := by
  rw [isHeightFn_iff]
  intro a b hab
  have hdiff : ∀ {x y : Fin m × Fin n}, (rectGridGraph m n).Adj x y →
      ((if x = v then h v + flipDelta h v else h x) - h y).natAbs = 1 := by
    intro x y hxy
    by_cases hx : x = v
    · subst hx
      simp only [↓reduceIte]
      have ha1 := isHeightFn_iff.mp h.isHeight hxy
      dsimp only [flipDelta]
      split_ifs with hmin hmax
      · have hy := isStrictLocalMin_rectGridHeightFn_iff.mp hmin y hxy
        omega
      · have hy := isStrictLocalMax_rectGridHeightFn_iff.mp hmax y hxy
        omega
      · simp; omega
    · simp only [hx, ↓reduceIte]
      exact isHeightFn_iff.mp h.isHeight hxy
  by_cases ha : a = v
  · have hb : b ≠ v := (ha ▸ hab).ne'
    simp only [hb, ↓reduceIte]
    exact hdiff hab
  · by_cases hb : b = v
    · have ha' : a ≠ v := ha
      simp only [ha', ↓reduceIte]
      rw [← Int.natAbs_neg, neg_sub]
      exact hdiff hab.symm
    · simp only [ha, hb, ↓reduceIte]
      exact isHeightFn_iff.mp h.isHeight hab

/-- Flipping a grid height function `h` at vertex `v`: if `v` is a strict local minimum (resp.
maximum), `h` is shifted by `+2` (resp. `-2`) at `v` and re-normalized so that `(0, 0)` remains
at height `0`. -/
def flipAtVertex {m n : ℕ} (h : RectGridHeightFn m n) (v : Fin m × Fin n) :
    RectGridHeightFn m n where
  toFun w :=
    (if w = v then h v + flipDelta h v else h w) -
      (if (⟨0, v.1.pos⟩, ⟨0, v.2.pos⟩) = v then h v + flipDelta h v else 0)
  isHeight' := by
    refine (isHeightFn_flipAtVertex_raw h v).sub_const _
  origin_zero' hm hn := by
    have ho : ((⟨0, hm⟩, ⟨0, hn⟩) : Fin m × Fin n) = (⟨0, v.1.pos⟩, ⟨0, v.2.pos⟩) := rfl
    rw [ho]
    by_cases hv : (⟨0, v.1.pos⟩, ⟨0, v.2.pos⟩) = v
    · simp [hv]
    · simp [hv, h.origin_zero v.1.pos v.2.pos]

/-- Definitional expansion of `flipAtVertex`. -/
lemma flipAtVertex_def {m n : ℕ} (h : RectGridHeightFn m n) (v : Fin m × Fin n) :
    (flipAtVertex h v : Fin m × Fin n → ℤ) =
      fun w ↦
        (if w = v then h v + (if IsStrictLocalMin h v then (2 : ℤ)
          else if IsStrictLocalMax h v then -2 else 0) else h w) -
        (if (⟨0, v.1.pos⟩, ⟨0, v.2.pos⟩) = v then
          h v + (if IsStrictLocalMin h v then (2 : ℤ)
            else if IsStrictLocalMax h v then -2 else 0) else 0) := by rfl

/-- Pointwise evaluation of `flipAtVertex`. -/
@[simp] lemma flipAtVertex_apply {m n : ℕ} (h : RectGridHeightFn m n) (v w : Fin m × Fin n) :
    flipAtVertex h v w =
      (if w = v then h v + (if IsStrictLocalMin h v then (2 : ℤ)
        else if IsStrictLocalMax h v then -2 else 0) else h w) -
      (if (⟨0, v.1.pos⟩, ⟨0, v.2.pos⟩) = v then
        h v + (if IsStrictLocalMin h v then (2 : ℤ)
          else if IsStrictLocalMax h v then -2 else 0) else 0) := by rfl

private lemma flipAtVertex_add_shift {m n : ℕ} (h : RectGridHeightFn m n) (v w : Fin m × Fin n) :
    flipAtVertex h v w +
        (if (⟨0, v.1.pos⟩, ⟨0, v.2.pos⟩) = v then h v + flipDelta h v else 0) =
      if w = v then h v + flipDelta h v else h w := by
  dsimp only [flipDelta]
  rw [flipAtVertex_apply]
  ring

/-- When `2 ≤ m * n`, flipping at any strict local extremum `v` produces a neighbor of `h` in
`Combinatorics.Grid.heightFlipGraph`. -/
theorem adj_flipAtVertex {m n : ℕ} (hmn : 2 ≤ m * n) (h : RectGridHeightFn m n)
    {v : Fin m × Fin n} (hv : IsStrictLocalExtremum h v) :
    (heightFlipGraph m n).Adj h (flipAtVertex h v) := by
  rw [heightFlipGraph_adj]
  let s : ℤ := if (⟨0, v.1.pos⟩, ⟨0, v.2.pos⟩) = v then h v + flipDelta h v else 0
  have hshift : ∀ w ≠ v, flipAtVertex h v w + s = h w := fun w hw ↦ by
    have h1 := flipAtVertex_add_shift h v w
    simp only [hw, ↓reduceIte] at h1
    exact h1
  have hne : h ≠ flipAtVertex h v := by
    intro heq
    obtain ⟨u, hu⟩ := exists_adj_rectGridGraph hmn v
    have hsu := hshift u hu.ne'
    have hsv := flipAtVertex_add_shift h v v
    simp only [↓reduceIte] at hsv
    rw [← heq] at hsu hsv
    have hd := flipDelta_ne_zero hmn hv
    omega
  exact ⟨hne, v, s, hshift⟩

/-- When `3 ≤ m * n`, distinct strict local extrema yield distinct flipped height functions. -/
theorem flipAtVertex_injOn {m n : ℕ} (hmn : 3 ≤ m * n) (h : RectGridHeightFn m n) :
    Set.InjOn (flipAtVertex h) (strictLocalExtremaSet h : Set (Fin m × Fin n)) := by
  intro v₁ hv₁ v₂ hv₂ heq
  rw [Finset.mem_coe, mem_strictLocalExtremaSet_iff] at hv₁ hv₂
  by_contra hne
  have hcard : ({v₁, v₂} : Finset (Fin m × Fin n)).card ≤ 2 := Finset.card_le_two
  have huniv : (Finset.univ \ ({v₁, v₂} : Finset (Fin m × Fin n))).Nonempty := by
    rw [← Finset.card_pos]
    have hsub := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m × Fin n))
      {v₁, v₂}
    have huniv_card : (Finset.univ : Finset (Fin m × Fin n)).card = m * n := by
      simp [Fintype.card_prod, Fintype.card_fin]
    have hinter : ((Finset.univ : Finset (Fin m × Fin n)) ∩ {v₁, v₂}).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans hcard
    omega
  obtain ⟨w₀, hw₀⟩ := huniv
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw₀
  have hw₀1 : w₀ ≠ v₁ := hw₀.2.1
  have hw₀2 : w₀ ≠ v₂ := hw₀.2.2
  have hs1 := flipAtVertex_add_shift h v₁ w₀
  have hs2 := flipAtVertex_add_shift h v₂ w₀
  simp only [hw₀1, hw₀2, ↓reduceIte] at hs1 hs2
  have hv11 := flipAtVertex_add_shift h v₁ v₁
  have hv12 := flipAtVertex_add_shift h v₂ v₁
  simp only [↓reduceIte, hne] at hv11 hv12
  have hw0eq : flipAtVertex h v₁ w₀ = flipAtVertex h v₂ w₀ :=
    congrFun (congrArg DFunLike.coe heq) w₀
  have hv1eq : flipAtVertex h v₁ v₁ = flipAtVertex h v₂ v₁ :=
    congrFun (congrArg DFunLike.coe heq) v₁
  have hd1 := flipDelta_ne_zero (by omega : 2 ≤ m * n) hv₁
  omega

/-- When `2 ≤ m * n`, the neighbors of `h` in `Combinatorics.Grid.heightFlipGraph` are
precisely the images of `strictLocalExtremaSet h` under `flipAtVertex h`. -/
theorem neighborFinset_heightFlipGraph_eq_image {m n : ℕ} (hmn : 2 ≤ m * n)
    (h : RectGridHeightFn m n) :
    (heightFlipGraph m n).neighborFinset h =
      (strictLocalExtremaSet h).image (flipAtVertex h) := by
  ext h'
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
  constructor
  · intro hadj
    obtain ⟨hne, v, s, hs⟩ := heightFlipGraph_adj.mp hadj
    obtain ⟨u₀, hu₀⟩ := exists_adj_rectGridGraph hmn v
    have hsu₀ := hs u₀ hu₀.ne'
    have hhv0 := isHeightFn_iff.mp h.isHeight hu₀
    have hhv0' := isHeightFn_iff.mp h'.isHeight hu₀
    have hne_v : h' v + s ≠ h v := by
      intro heq
      have hall : ∀ w : Fin m × Fin n, h' w + s = h w := fun w ↦
        if hw : w = v then hw ▸ heq else hs w hw
      have hs0 : s = 0 := by
        have h0 := hall (⟨0, v.1.pos⟩, ⟨0, v.2.pos⟩)
        rw [h.origin_zero v.1.pos v.2.pos, h'.origin_zero v.1.pos v.2.pos] at h0
        omega
      exact hne (RectGridHeightFn.ext fun w ↦ by have := hall w; omega)
    have h2 : h' v + s - h v = 2 ∨ h' v + s - h v = -2 := by omega
    rcases h2 with hpos | hneg
    · have hvmin : IsStrictLocalMin h v := by
        rw [isStrictLocalMin_rectGridHeightFn_iff]
        intro u hu
        have hsu := hs u hu.ne'
        have ha1 := isHeightFn_iff.mp h.isHeight hu
        have ha2 := isHeightFn_iff.mp h'.isHeight hu
        omega
      have hs_eq : s = if (⟨0, v.1.pos⟩, ⟨0, v.2.pos⟩) = v then h v + flipDelta h v else 0 := by
        split_ifs with ho
        · have ho0 := h.origin_zero v.1.pos v.2.pos
          have ho0' := h'.origin_zero v.1.pos v.2.pos
          have heq_v : h' v = 0 := ho ▸ ho0'
          have heqv : h v = 0 := ho ▸ ho0
          rw [flipDelta_eq_two_of_min hvmin]
          omega
        · have h0 := hs (⟨0, v.1.pos⟩, ⟨0, v.2.pos⟩) ho
          rw [h.origin_zero v.1.pos v.2.pos, h'.origin_zero v.1.pos v.2.pos] at h0
          omega
      refine ⟨v, mem_strictLocalExtremaSet_iff.mpr (isStrictLocalExtremum_iff.mpr (Or.inr hvmin)),
        ?_⟩
      ext w
      have hfw := flipAtVertex_add_shift h v w
      rw [← hs_eq] at hfw
      by_cases hw : w = v
      · subst hw
        simp only [↓reduceIte, flipDelta_eq_two_of_min hvmin] at hfw
        omega
      · have hsw := hs w hw
        simp only [hw, ↓reduceIte] at hfw
        omega
    · have hvmax : IsStrictLocalMax h v := by
        rw [isStrictLocalMax_rectGridHeightFn_iff]
        intro u hu
        have hsu := hs u hu.ne'
        have ha1 := isHeightFn_iff.mp h.isHeight hu
        have ha2 := isHeightFn_iff.mp h'.isHeight hu
        omega
      have hs_eq : s = if (⟨0, v.1.pos⟩, ⟨0, v.2.pos⟩) = v then h v + flipDelta h v else 0 := by
        split_ifs with ho
        · have ho0 := h.origin_zero v.1.pos v.2.pos
          have ho0' := h'.origin_zero v.1.pos v.2.pos
          have heq_v : h' v = 0 := ho ▸ ho0'
          have heqv : h v = 0 := ho ▸ ho0
          rw [flipDelta_eq_neg_two_of_max hmn hvmax]
          omega
        · have h0 := hs (⟨0, v.1.pos⟩, ⟨0, v.2.pos⟩) ho
          rw [h.origin_zero v.1.pos v.2.pos, h'.origin_zero v.1.pos v.2.pos] at h0
          omega
      refine ⟨v, mem_strictLocalExtremaSet_iff.mpr (isStrictLocalExtremum_iff.mpr (Or.inl hvmax)),
        ?_⟩
      ext w
      have hfw := flipAtVertex_add_shift h v w
      rw [← hs_eq] at hfw
      by_cases hw : w = v
      · subst hw
        simp only [↓reduceIte, flipDelta_eq_neg_two_of_max hmn hvmax] at hfw
        omega
      · have hsw := hs w hw
        simp only [hw, ↓reduceIte] at hfw
        omega
  · rintro ⟨v, hv, rfl⟩
    exact adj_flipAtVertex hmn h (mem_strictLocalExtremaSet_iff.mp hv)

/-- **Degree-Extrema Correspondence** (Lemma 2.1 on `heightFlipGraph`): for
`3 ≤ m * n`, the degree of `h` in `Combinatorics.Grid.heightFlipGraph` equals the number of
strict local extrema of `h`. -/
theorem degree_heightFlipGraph_eq_card_strictLocalExtremaSet {m n : ℕ} (hmn : 3 ≤ m * n)
    (h : RectGridHeightFn m n) :
    (heightFlipGraph m n).degree h = (strictLocalExtremaSet h).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_heightFlipGraph_eq_image (by omega) h]
  exact Finset.card_image_of_injOn (flipAtVertex_injOn hmn h)

/-- **Degree-Extrema Correspondence** (Lemma 2.1 on `miuraOrigamiFlipGraph`):
for `2 ≤ m` and `2 ≤ n`, the degree of `f` in `OrigamiFlatFold.miuraOrigamiFlipGraph` equals the
number of strict local extrema of its lifted height function. -/
theorem degree_miuraOrigamiFlipGraph_eq_card_strictLocalExtremaSet {R : Type*} [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    {m n : ℕ} (hmn : 2 ≤ m ∧ 2 ≤ n)
    (f : {g : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ g}) :
    (miuraOrigamiFlipGraph α₁ α₂ m n).degree f =
      (strictLocalExtremaSet (miuraOriToHeightFn h1 h2 f.2)).card := by
  rw [degree_miuraOrigamiFlipGraph_eq_heightFlipGraph h1 h2 (Or.inl hmn) f]
  have hmul : 3 ≤ m * n := by nlinarith
  exact degree_heightFlipGraph_eq_card_strictLocalExtremaSet hmul _

/-- On the `1 × 2` grid (`m * n = 2`), the standard height function has `2` strict local extrema.
-/
theorem card_strictLocalExtremaSet_standard_one_two :
    (strictLocalExtremaSet (RectGridHeightFn.standard 1 2)).card = 2 := by
  have heq : strictLocalExtremaSet (RectGridHeightFn.standard 1 2) = {(0, 0), (0, 1)} := by
    ext v
    rw [mem_strictLocalExtremaSet_iff, isStrictLocalExtremum_iff,
      isStrictLocalMax_rectGridHeightFn_iff, isStrictLocalMin_rectGridHeightFn_iff,
      Finset.mem_insert, Finset.mem_singleton]
    rcases v with ⟨r, c⟩
    fin_cases r; fin_cases c
    · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inr fun u hu ↦ ?_⟩
      fin_cases u
      · rw [rectGridGraph_adj, rectGridDist_def] at hu; simp at hu
      · simp
    · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ Or.inl fun u hu ↦ ?_⟩
      fin_cases u
      · simp
      · rw [rectGridGraph_adj, rectGridDist_def] at hu; simp at hu
  rw [heq, Finset.card_pair (by decide)]

/-- **Sharpness at `m * n = 2`** (`heightFlipGraph`): on the `1 × 2` grid, the standard height
function has degree `1` (whereas it has `2` strict local extrema). -/
theorem degree_heightFlipGraph_one_two_standard :
    (heightFlipGraph 1 2).degree (RectGridHeightFn.standard 1 2) = 1 := by
  have heq : (heightFlipGraph 1 2).neighborFinset (RectGridHeightFn.standard 1 2) =
      {-RectGridHeightFn.standard 1 2} := by
    ext h
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, heightFlipGraph_adj]
    constructor
    · rintro ⟨hne, -⟩
      have h0 : h (0, 0) = 0 := h.origin_zero (by omega) (by omega)
      have ha : (h (0, 1) - h (0, 0)).natAbs = 1 :=
        isHeightFn_iff.mp h.isHeight (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; simp))
      rcases (by omega : h (0, 1) = 1 ∨ h (0, 1) = -1) with h1 | hneg1
      · exfalso; apply hne; ext w; fin_cases w <;> simp [h0, h1]
      · ext w; fin_cases w <;> simp [h0, hneg1]
    · rintro rfl
      refine ⟨fun heq ↦ ?_, (0, 1), 0, fun w hw ↦ ?_⟩
      · have hv := congrFun (congrArg DFunLike.coe heq) (0, 1)
        change RectGridHeightFn.standard 1 2 (0, 1) = (-RectGridHeightFn.standard 1 2) (0, 1)
          at hv
        simp only [RectGridHeightFn.neg_apply, RectGridHeightFn.standard_apply] at hv
        omega
      · fin_cases w
        · simp
        · exact absurd rfl hw
  rw [← SimpleGraph.card_neighborFinset_eq_degree, heq, Finset.card_singleton]

/-- **Sharpness at `m * n = 2`** (`miuraOrigamiFlipGraph`): on the `1 × 2` grid, the assignment
corresponding to `RectGridHeightFn.standard 1 2` has degree `1`. -/
theorem degree_miuraOrigamiFlipGraph_one_two_standard {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) :
    (miuraOrigamiFlipGraph α₁ α₂ 1 2).degree
        ((miuraOriEquivHeightFn h1 h2 1 2).symm (RectGridHeightFn.standard 1 2)) = 1 := by
  rw [degree_miuraOrigamiFlipGraph_eq_heightFlipGraph h1 h2 (Or.inr (by omega))]
  rw [← miuraOriEquivHeightFn_apply, Equiv.apply_symm_apply,
    degree_heightFlipGraph_one_two_standard]

/-- On the `1 × 3` grid, `RectGridHeightFn.standard 1 3` has exactly `2` strict local extrema. -/
theorem card_strictLocalExtremaSet_standard_one_three :
    (strictLocalExtremaSet (RectGridHeightFn.standard 1 3)).card = 2 := by
  have heq : strictLocalExtremaSet (RectGridHeightFn.standard 1 3) = {(0, 0), (0, 2)} := by
    ext v
    rw [mem_strictLocalExtremaSet_iff, isStrictLocalExtremum_iff,
      isStrictLocalMax_rectGridHeightFn_iff, isStrictLocalMin_rectGridHeightFn_iff,
      Finset.mem_insert, Finset.mem_singleton]
    rcases v with ⟨r, c⟩
    fin_cases r; fin_cases c
    · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inr fun u hu ↦ ?_⟩
      fin_cases u
      · rw [rectGridGraph_adj, rectGridDist_def] at hu; simp at hu
      · simp
      · rw [rectGridGraph_adj, rectGridDist_def] at hu; simp at hu
    · constructor
      · rintro (hmax | hmin)
        · have hadj : (rectGridGraph 1 3).Adj (0, 1) (0, 2) := by
            rw [rectGridGraph_adj, rectGridDist_def]; decide
          have hv := hmax (0, 2) hadj
          simp at hv
        · have hadj : (rectGridGraph 1 3).Adj (0, 1) (0, 0) := by
            rw [rectGridGraph_adj, rectGridDist_def]; decide
          have hv := hmin (0, 0) hadj
          simp at hv
      · rintro (h | h) <;> cases h
    · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ Or.inl fun u hu ↦ ?_⟩
      fin_cases u
      · rw [rectGridGraph_adj, rectGridDist_def] at hu; simp at hu
      · simp
      · rw [rectGridGraph_adj, rectGridDist_def] at hu; simp at hu
  rw [heq, Finset.card_pair (by decide)]

/-- **Erratum witness at `(1, 3)`**: on the `1 × 3` strip (`m * n = 3`), the assignment
corresponding to `RectGridHeightFn.standard 1 3` has degree `3` in `miuraOrigamiFlipGraph`
whereas `RectGridHeightFn.standard 1 3` has only `2` strict local extrema. -/
theorem degree_miuraOrigamiFlipGraph_one_three_ne_card_extrema {R : Type*} [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) :
    (miuraOrigamiFlipGraph α₁ α₂ 1 3).degree
        ((miuraOriEquivHeightFn h1 h2 1 3).symm (RectGridHeightFn.standard 1 3)) = 3 ∧
      (strictLocalExtremaSet (RectGridHeightFn.standard 1 3)).card = 2 ∧
      (miuraOrigamiFlipGraph α₁ α₂ 1 3).degree
        ((miuraOriEquivHeightFn h1 h2 1 3).symm (RectGridHeightFn.standard 1 3)) ≠
        (strictLocalExtremaSet (RectGridHeightFn.standard 1 3)).card := by
  have hdeg := degree_miuraOrigamiFlipGraph_one_three α₁ α₂
    ((miuraOriEquivHeightFn h1 h2 1 3).symm (RectGridHeightFn.standard 1 3))
  have hcard := card_strictLocalExtremaSet_standard_one_three
  exact ⟨hdeg, hcard, by omega⟩

end DegreeExtremaCorrespondence

section ConeLemmaAndClassification

private lemma abs_val_le_dim_sum {m n : ℕ} (h : RectGridHeightFn m n) (v : Fin m × Fin n) :
    (h v).natAbs ≤ m + n := by
  have hle := h.isHeight.natAbs_sub_le_dist
    (reachable_rectGridGraph v (⟨0, v.1.pos⟩, ⟨0, v.2.pos⟩))
  rw [h.origin_zero v.1.pos v.2.pos, sub_zero, rectGridGraph_dist, rectGridDist_def] at hle
  simp only [Nat.cast_zero, sub_zero] at hle
  have h1 := v.1.isLt
  have h2 := v.2.isLt
  omega

private lemma exists_ascent_walk_of_unique_max {m n : ℕ} {h : RectGridHeightFn m n}
    {q : Fin m × Fin n} (hmax : strictLocalMaxSet h = {q}) :
    ∀ (k : ℕ) (v : Fin m × Fin n), ((m + n : ℤ) - h v).toNat ≤ k →
      ∃ w : (rectGridGraph m n).Walk v q, (w.length : ℤ) = h q - h v
  | 0, v, hk => by
    have hle := abs_val_le_dim_sum h v
    by_cases hv : v = q
    · subst hv; exact ⟨.nil, by simp⟩
    · have hnot : ¬ IsStrictLocalMax h v := by
        intro hvm
        have hmem : v ∈ strictLocalMaxSet h := mem_strictLocalMaxSet_iff.mpr hvm
        rw [hmax, Finset.mem_singleton] at hmem
        exact hv hmem
      rw [isStrictLocalMax_rectGridHeightFn_iff] at hnot
      push Not at hnot
      obtain ⟨u, hu, hne⟩ := hnot
      have ha := isHeightFn_iff.mp h.isHeight hu
      have hinc : h u = h v + 1 := by omega
      have hbu := abs_val_le_dim_sum h u
      omega
  | k + 1, v, hk => by
    by_cases hv : v = q
    · subst hv; exact ⟨.nil, by simp⟩
    · have hnot : ¬ IsStrictLocalMax h v := by
        intro hvm
        have hmem : v ∈ strictLocalMaxSet h := mem_strictLocalMaxSet_iff.mpr hvm
        rw [hmax, Finset.mem_singleton] at hmem
        exact hv hmem
      rw [isStrictLocalMax_rectGridHeightFn_iff] at hnot
      push Not at hnot
      obtain ⟨u, hu, hne⟩ := hnot
      have ha := isHeightFn_iff.mp h.isHeight hu
      have hinc : h u = h v + 1 := by omega
      have hbv := abs_val_le_dim_sum h v
      have hbu := abs_val_le_dim_sum h u
      have hku : ((m + n : ℤ) - h u).toNat ≤ k := by omega
      obtain ⟨w, hw⟩ := exists_ascent_walk_of_unique_max hmax k u hku
      refine ⟨.cons hu w, ?_⟩
      rw [SimpleGraph.Walk.length_cons]
      omega

/-- **Cone Lemma (height formula, Lemma 2.2)**: if `h` has a unique strict local
maximum `q`, then `h v = h q - rectGridDist q v` for every cell `v`. -/
theorem eq_sub_rectGridDist_of_unique_max {m n : ℕ} {h : RectGridHeightFn m n}
    {q : Fin m × Fin n} (hmax : strictLocalMaxSet h = {q}) (v : Fin m × Fin n) :
    h v = h q - (rectGridDist q v : ℤ) := by
  have hub := h.isHeight.natAbs_sub_le_dist (reachable_rectGridGraph q v)
  rw [rectGridGraph_dist] at hub
  obtain ⟨w, hw⟩ := exists_ascent_walk_of_unique_max hmax ((m + n : ℤ) - h v).toNat v le_rfl
  have hlb := rectGridDist_le_walk_length w
  rw [rectGridDist_comm] at hlb
  omega

/-- **Cone Lemma (Lemma 2.2, cone equality)**: if `h` has a unique strict local maximum
`q`, then `h = coneHeightFn q`. -/
theorem eq_coneHeightFn_of_unique_max {m n : ℕ} {h : RectGridHeightFn m n}
    {q : Fin m × Fin n} (hmax : strictLocalMaxSet h = {q}) :
    h = coneHeightFn q := by
  have hval := eq_sub_rectGridDist_of_unique_max hmax
  have h0 := hval (⟨0, q.1.pos⟩, ⟨0, q.2.pos⟩)
  rw [h.origin_zero q.1.pos q.2.pos] at h0
  ext v
  rw [coneHeightFn_apply, hval v]
  omega

/-- **Cone Lemma (dual height formula, Lemma 2.2)**: if `h` has a unique strict local
minimum `p`, then `h v = h p + rectGridDist p v` for every cell `v`. -/
theorem eq_add_rectGridDist_of_unique_min {m n : ℕ} {h : RectGridHeightFn m n}
    {p : Fin m × Fin n} (hmin : strictLocalMinSet h = {p}) (v : Fin m × Fin n) :
    h v = h p + (rectGridDist p v : ℤ) := by
  have hmax : strictLocalMaxSet (-h) = {p} := by rw [strictLocalMaxSet_neg, hmin]
  have hval := eq_sub_rectGridDist_of_unique_max hmax v
  simp only [RectGridHeightFn.neg_apply] at hval
  omega

/-- **Cone Lemma (Lemma 2.2, anti-cone equality)**: if `h` has a unique strict local
minimum `p`, then `h = antiConeHeightFn p`. -/
theorem eq_antiConeHeightFn_of_unique_min {m n : ℕ} {h : RectGridHeightFn m n}
    {p : Fin m × Fin n} (hmin : strictLocalMinSet h = {p}) :
    h = antiConeHeightFn p := by
  have hmax : strictLocalMaxSet (-h) = {p} := by rw [strictLocalMaxSet_neg, hmin]
  have hneg := eq_coneHeightFn_of_unique_max hmax
  rw [antiConeHeightFn_def, ← hneg, RectGridHeightFn.neg_neg]

/-- The strict local maximum set of `coneHeightFn q` is the singleton `{q}`. -/
@[simp] lemma strictLocalMaxSet_coneHeightFn {m n : ℕ} (q : Fin m × Fin n) :
    strictLocalMaxSet (coneHeightFn q) = {q} := by
  ext v
  rw [mem_strictLocalMaxSet_iff, Finset.mem_singleton, isStrictLocalMax_coneHeightFn_iff]

/-- The strict local minimum set of `antiConeHeightFn p` is the singleton `{p}`. -/
@[simp] lemma strictLocalMinSet_antiConeHeightFn {m n : ℕ} (p : Fin m × Fin n) :
    strictLocalMinSet (antiConeHeightFn p) = {p} := by
  rw [antiConeHeightFn_def, strictLocalMinSet_neg, strictLocalMaxSet_coneHeightFn]

/-- The strict local maximum set of `antiConeHeightFn p` equals the strict local minimum set of
`coneHeightFn p`. -/
@[simp] lemma strictLocalMaxSet_antiConeHeightFn {m n : ℕ} (p : Fin m × Fin n) :
    strictLocalMaxSet (antiConeHeightFn p) = strictLocalMinSet (coneHeightFn p) := by
  rw [antiConeHeightFn_def, strictLocalMaxSet_neg]

/-- The cone minimum count `κ(q)`, i.e., the number of strict local minima of `coneHeightFn q`
(equivalently, the number of strict local maxima of `d(q, ·)`). -/
def coneKappa {m n : ℕ} (q : Fin m × Fin n) : ℕ :=
  (strictLocalMinSet (coneHeightFn q)).card

/-- Definitional expansion of `coneKappa`. -/
lemma coneKappa_def {m n : ℕ} (q : Fin m × Fin n) :
    coneKappa q = (strictLocalMinSet (coneHeightFn q)).card := by rfl

/-- `strictLocalMinSet (coneHeightFn q)` coincides with the strict local maxima of `d(q, ·)`. -/
lemma strictLocalMinSet_coneHeightFn_eq_dist {m n : ℕ} (q : Fin m × Fin n) :
    strictLocalMinSet (coneHeightFn q) =
      strictLocalMaxSet (fun v : Fin m × Fin n ↦ (rectGridDist q v : ℤ)) := by
  ext v
  simp only [mem_strictLocalMinSet_iff, mem_strictLocalMaxSet_iff, isStrictLocalMin_iff,
    isStrictLocalMax_iff, coneHeightFn_apply]
  refine forall₂_congr fun u _ ↦ ?_
  omega

/-- `coneKappa q` equals the number of strict local maxima of `d(q, ·)`. -/
lemma coneKappa_eq_card_max_dist {m n : ℕ} (q : Fin m × Fin n) :
    coneKappa q = (strictLocalMaxSet (fun v : Fin m × Fin n ↦ (rectGridDist q v : ℤ))).card := by
  rw [coneKappa_def, strictLocalMinSet_coneHeightFn_eq_dist]

private lemma isStrictLocalMin_coneHeightFn_iff_sep {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (q v : Fin m × Fin n) :
    IsStrictLocalMin (coneHeightFn q) v ↔
      ((v.1.1 = 0 ∧ 0 < q.1.1) ∨ (v.1.1 = m - 1 ∧ q.1.1 < m - 1)) ∧
        ((v.2.1 = 0 ∧ 0 < q.2.1) ∨ (v.2.1 = n - 1 ∧ q.2.1 < n - 1)) := by
  rw [isStrictLocalMin_iff]
  constructor
  · intro hv
    have hrow : (v.1.1 = 0 ∧ 0 < q.1.1) ∨ (v.1.1 = m - 1 ∧ q.1.1 < m - 1) := by
      by_cases h0 : v.1.1 = 0
      · left
        refine ⟨h0, ?_⟩
        let u : Fin m × Fin n := (⟨1, by omega⟩, v.2)
        have hadj : (rectGridGraph m n).Adj v u :=
          rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inl (by dsimp [u]; omega)⟩)
        have hu := hv u hadj
        simp only [coneHeightFn_apply, rectGridDist_def, u] at hu
        omega
      · by_cases hm1 : v.1.1 = m - 1
        · right
          refine ⟨hm1, ?_⟩
          let u : Fin m × Fin n := (⟨m - 2, by omega⟩, v.2)
          have hadj : (rectGridGraph m n).Adj v u :=
            rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inr (by dsimp [u]; omega)⟩)
          have hu := hv u hadj
          simp only [coneHeightFn_apply, rectGridDist_def, u] at hu
          omega
        · exfalso
          let u₁ : Fin m × Fin n := (⟨v.1.1 - 1, by omega⟩, v.2)
          let u₂ : Fin m × Fin n := (⟨v.1.1 + 1, by omega⟩, v.2)
          have hadj1 : (rectGridGraph m n).Adj v u₁ :=
            rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inr (by dsimp [u₁]; omega)⟩)
          have hadj2 : (rectGridGraph m n).Adj v u₂ :=
            rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩)
          have hu1 := hv u₁ hadj1
          have hu2 := hv u₂ hadj2
          simp only [coneHeightFn_apply, rectGridDist_def, u₁, u₂] at hu1 hu2
          omega
    have hcol : (v.2.1 = 0 ∧ 0 < q.2.1) ∨ (v.2.1 = n - 1 ∧ q.2.1 < n - 1) := by
      by_cases h0 : v.2.1 = 0
      · left
        refine ⟨h0, ?_⟩
        let u : Fin m × Fin n := (v.1, ⟨1, by omega⟩)
        have hadj : (rectGridGraph m n).Adj v u :=
          rectGridGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inl (by dsimp [u]; omega)⟩)
        have hu := hv u hadj
        simp only [coneHeightFn_apply, rectGridDist_def, u] at hu
        omega
      · by_cases hn1 : v.2.1 = n - 1
        · right
          refine ⟨hn1, ?_⟩
          let u : Fin m × Fin n := (v.1, ⟨n - 2, by omega⟩)
          have hadj : (rectGridGraph m n).Adj v u :=
            rectGridGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inr (by dsimp [u]; omega)⟩)
          have hu := hv u hadj
          simp only [coneHeightFn_apply, rectGridDist_def, u] at hu
          omega
        · exfalso
          let u₁ : Fin m × Fin n := (v.1, ⟨v.2.1 - 1, by omega⟩)
          let u₂ : Fin m × Fin n := (v.1, ⟨v.2.1 + 1, by omega⟩)
          have hadj1 : (rectGridGraph m n).Adj v u₁ :=
            rectGridGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inr (by dsimp [u₁]; omega)⟩)
          have hadj2 : (rectGridGraph m n).Adj v u₂ :=
            rectGridGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
          have hu1 := hv u₁ hadj1
          have hu2 := hv u₂ hadj2
          simp only [coneHeightFn_apply, rectGridDist_def, u₁, u₂] at hu1 hu2
          omega
    exact ⟨hrow, hcol⟩
  · rintro ⟨hr, hc⟩ u huv
    rw [rectGridGraph_adj_iff] at huv
    simp only [coneHeightFn_apply, rectGridDist_def]
    rcases huv with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
    · have h1v : (u.1 : ℤ) = v.1 := congrArg (fun x : Fin m ↦ (x : ℤ)) h1.symm
      rw [h1v]
      rcases hc with ⟨hv0, hq⟩ | ⟨hvn, hq⟩ <;> omega
    · have h1v : (u.1 : ℤ) = v.1 := congrArg (fun x : Fin m ↦ (x : ℤ)) h1.symm
      rw [h1v]
      rcases hc with ⟨hv0, hq⟩ | ⟨hvn, hq⟩ <;> omega
    · have h2v : (u.2 : ℤ) = v.2 := congrArg (fun x : Fin n ↦ (x : ℤ)) h2.symm
      rw [h2v]
      rcases hr with ⟨hv0, hq⟩ | ⟨hvm, hq⟩ <;> omega
    · have h2v : (u.2 : ℤ) = v.2 := congrArg (fun x : Fin n ↦ (x : ℤ)) h2.symm
      rw [h2v]
      rcases hr with ⟨hv0, hq⟩ | ⟨hvm, hq⟩ <;> omega

/-- **Cone Classification (Corollary 2.3)**: for `m, n ≥ 2`, `coneKappa q` equals `1` at
a corner cell, `2` at a non-corner boundary edge cell, and `4` at an interior cell. -/
theorem coneKappa_eq {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (q : Fin m × Fin n) :
    coneKappa q =
      if IsCornerCell q then 1 else if IsNonCornerEdgeCell q then 2 else 4 := by
  let R : Finset (Fin m) :=
    Finset.univ.filter fun i : Fin m ↦
      (i.1 = 0 ∧ 0 < q.1.1) ∨ (i.1 = m - 1 ∧ q.1.1 < m - 1)
  let C : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n ↦
      (j.1 = 0 ∧ 0 < q.2.1) ∨ (j.1 = n - 1 ∧ q.2.1 < n - 1)
  have hprod : strictLocalMinSet (coneHeightFn q) = R ×ˢ C := by
    ext v
    simp only [mem_strictLocalMinSet_iff, isStrictLocalMin_coneHeightFn_iff_sep hm hn,
      Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, R, C]
  have hR : R.card = if q.1.1 = 0 ∨ q.1.1 = m - 1 then 1 else 2 := by
    by_cases h0 : q.1.1 = 0
    · have hset : R = {⟨m - 1, by omega⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, R]
        omega
      rw [hset, Finset.card_singleton, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl h0) h]
    · by_cases hm1 : q.1.1 = m - 1
      · have hset : R = {⟨0, by omega⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, R]
          omega
        rw [hset, Finset.card_singleton, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hm1) h]
      · have hset : R = {⟨0, by omega⟩, ⟨m - 1, by omega⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, R]
          have hq := q.1.isLt
          omega
        have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
          intro h
          have := congrArg Fin.val h
          simp at this
          omega
        rw [hset, Finset.card_pair hne, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hC : C.card = if q.2.1 = 0 ∨ q.2.1 = n - 1 then 1 else 2 := by
    by_cases h0 : q.2.1 = 0
    · have hset : C = {⟨n - 1, by omega⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, C]
        omega
      rw [hset, Finset.card_singleton, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl h0) h]
    · by_cases hn1 : q.2.1 = n - 1
      · have hset : C = {⟨0, by omega⟩} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, C]
          omega
        rw [hset, Finset.card_singleton, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hn1) h]
      · have hset : C = {⟨0, by omega⟩, ⟨n - 1, by omega⟩} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, C]
          have hq := q.2.isLt
          omega
        have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
          intro h
          have := congrArg Fin.val h
          simp at this
          omega
        rw [hset, Finset.card_pair hne, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  rw [coneKappa_def, hprod, Finset.card_product, hR, hC]
  simp only [isCornerCell_iff, isNonCornerEdgeCell_iff, isBoundaryCell_iff]
  by_cases hr : q.1.1 = 0 ∨ q.1.1 = m - 1 <;> by_cases hc : q.2.1 = 0 ∨ q.2.1 = n - 1 <;>
    simp [hr, hc]

/-- **Cone Classification (cone degree, Corollary 2.3)**: for `m, n ≥ 2`, the cone
`coneHeightFn q` has degree `1 + coneKappa q` in `Combinatorics.Grid.heightFlipGraph`. -/
theorem degree_coneHeightFn {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (q : Fin m × Fin n) :
    (heightFlipGraph m n).degree (coneHeightFn q) = 1 + coneKappa q := by
  have hmul : 3 ≤ m * n := by nlinarith
  rw [degree_heightFlipGraph_eq_card_strictLocalExtremaSet hmul,
    card_strictLocalExtremaSet_eq (by omega), strictLocalMaxSet_coneHeightFn,
    Finset.card_singleton, coneKappa_def]

/-- **Cone Classification (anti-cone degree, Corollary 2.3)**: for `m, n ≥ 2`, the
anti-cone `antiConeHeightFn p` has degree `1 + coneKappa p` in
`Combinatorics.Grid.heightFlipGraph`. -/
theorem degree_antiConeHeightFn {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (p : Fin m × Fin n) :
    (heightFlipGraph m n).degree (antiConeHeightFn p) = 1 + coneKappa p := by
  rw [antiConeHeightFn_def, degree_heightFlipGraph_neg, degree_coneHeightFn hm hn p]

/-- Cone degree formula on `OrigamiFlatFold.miuraOrigamiFlipGraph` for `m, n ≥ 2`. -/
theorem degree_miuraOrigamiFlipGraph_coneHeightFn {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (q : Fin m × Fin n) :
    (miuraOrigamiFlipGraph α₁ α₂ m n).degree
        ((miuraOriEquivHeightFn h1 h2 m n).symm (coneHeightFn q)) = 1 + coneKappa q := by
  rw [degree_miuraOrigamiFlipGraph_eq_heightFlipGraph h1 h2 (Or.inl ⟨hm, hn⟩),
    ← miuraOriEquivHeightFn_apply, Equiv.apply_symm_apply, degree_coneHeightFn hm hn q]

/-- Anti-cone degree formula on `OrigamiFlatFold.miuraOrigamiFlipGraph` for `m, n ≥ 2`. -/
theorem degree_miuraOrigamiFlipGraph_antiConeHeightFn {R : Type*} [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (p : Fin m × Fin n) :
    (miuraOrigamiFlipGraph α₁ α₂ m n).degree
        ((miuraOriEquivHeightFn h1 h2 m n).symm (antiConeHeightFn p)) = 1 + coneKappa p := by
  rw [degree_miuraOrigamiFlipGraph_eq_heightFlipGraph h1 h2 (Or.inl ⟨hm, hn⟩),
    ← miuraOriEquivHeightFn_apply, Equiv.apply_symm_apply, degree_antiConeHeightFn hm hn p]

end ConeLemmaAndClassification

end Papers.arxiv_2606_22614
