module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha, "On
   Affordable High-Order Entropy-Conservative/Stable and Well-Balanced Methods for
   Nonconservative Hyperbolic Systems", arXiv:2603.18978, https://arxiv.org/abs/2603.18978v3.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha,
"On Affordable High-Order Entropy-Conservative/Stable and Well-Balanced Methods for
Nonconservative Hyperbolic Systems", arXiv:2603.18978 (v3), https://arxiv.org/abs/2603.18978v3.
Original paper copyright (c) 2026 Marco Artiano, Hendrik Ranocha, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2603_18978.SBPCurvilinearEntropy

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 2D Tensor-Product GLL SBP Operators, Metric Bridge, and Curved-Mesh Witnesses

Construction of arbitrary-order (`P ≥ 1`) 2D tensor-product Gauss–Lobatto–Legendre (GLL)
summation-by-parts (SBP) operators on the reference square `[-1, 1]²` for Section 6 of
Artiano–Ranocha (`arXiv:2603.18978` v1) under standard Lean axioms, together with the logical
equivalence to `PaperLib.NumericalAnalysis.SummationByParts.SatisfiesMetricIdentities`, an
intended-domain curved-mesh entropy-conservation witness for the 2D coupled Burgers system, and a
metric-identity sharpness counterexample using `badMetric1D`.

## Main declarations

* `gll2DNodes`, `gll2DMassWeights`, `gll2DMassWeights_pos`, `gll2DDiff`, `gll2DDiff_comm`,
  `gll2DBndNode`, `gll2DBndWeights`, `gll2DBndWeights_nonneg`, `gll2DBndNormal`:
  flattened 2D tensor-product GLL operator components.
* `isMultidimSBPOperator_gll2D`: arbitrary-order (`P ≥ 1`) 2D tensor-product GLL SBP proof.
* `isDiscreteMetricIdentity_gll2D_iff_satisfiesMetricIdentities`: exact equivalence with
  `PaperLib.NumericalAnalysis.SummationByParts.SatisfiesMetricIdentities`.
* `sbpCurvilinear_gll2D_coupledBurgers_entropy_conservative`: curved 2D GLL entropy-conservation
  witness for arbitrary curved geometry `(X, Y)`.
* `sbpCurvilinearVol_const_ne_zero_of_badMetric1D`: sharpness counterexample showing free-stream
  preservation fails when discrete metric identities are violated.

## Source correspondence

* `6_sbp_curvilinear.tex` (Section 6, Theorem 6.1, lines 84–87) and
  `7_numerical_examples.tex` (DGSEM GLL operators, lines 5–8):
  `isMultidimSBPOperator_gll2D`, `isDiscreteMetricIdentity_gll2D_iff_satisfiesMetricIdentities`,
  `sbpCurvilinear_gll2D_coupledBurgers_entropy_conservative`,
  `sbpCurvilinearVol_const_ne_zero_of_badMetric1D`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_18978

open NumericalAnalysis.SummationByParts
open scoped Matrix

section GLL2DAndWitnesses

/-- Flattened 2D tensor-product GLL reference nodes on `[-1, 1]²` indexed by `finProdFinEquiv`. -/
@[expose] noncomputable def gll2DNodes (P : ℕ) (i : Fin ((P + 1) * (P + 1))) : Fin 2 → ℝ :=
  let p := finProdFinEquiv.symm i
  ![gllRefNodes P p.1, gllRefNodes P p.2]

theorem gll2DNodes_def (P : ℕ) :
    gll2DNodes P = fun i ↦ let p := finProdFinEquiv.symm i
      ![gllRefNodes P p.1, gllRefNodes P p.2] := rfl

@[simp, grind =]
theorem gll2DNodes_apply (P : ℕ) (i : Fin ((P + 1) * (P + 1))) :
    gll2DNodes P i = ![gllRefNodes P (finProdFinEquiv.symm i).1,
      gllRefNodes P (finProdFinEquiv.symm i).2] := rfl

/-- Flattened 2D tensor-product GLL quadrature mass weights `w_a * w_b`. -/
@[expose] noncomputable def gll2DMassWeights (P : ℕ) (i : Fin ((P + 1) * (P + 1))) : ℝ :=
  let p := finProdFinEquiv.symm i
  NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P p.1 *
    NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P p.2

theorem gll2DMassWeights_def (P : ℕ) :
    gll2DMassWeights P = fun i ↦ let p := finProdFinEquiv.symm i
      NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P p.1 *
        NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P p.2 := rfl

@[simp, grind =]
theorem gll2DMassWeights_apply (P : ℕ) (i : Fin ((P + 1) * (P + 1))) :
    gll2DMassWeights P i =
      NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P (finProdFinEquiv.symm i).1 *
        NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P (finProdFinEquiv.symm i).2 := rfl

/-- Positivity of 2D tensor-product GLL mass weights for every `P ≥ 1`. -/
theorem gll2DMassWeights_pos {P : ℕ} (hP : 1 ≤ P) (i : Fin ((P + 1) * (P + 1))) :
    0 < gll2DMassWeights P i :=
  mul_pos (NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights_pos hP _)
    (NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights_pos hP _)

/-- Flattened 2D tensor-product GLL differentiation matrices `D_ξ = D ⊗ I` (`j = 0`) and
`D_η = I ⊗ D` (`j = 1`). -/
@[expose] noncomputable def gll2DDiff (P : ℕ) (j : Fin 2) :
    Matrix (Fin ((P + 1) * (P + 1))) (Fin ((P + 1) * (P + 1))) ℝ :=
  Matrix.of fun i k ↦
    let pi := finProdFinEquiv.symm i
    let pk := finProdFinEquiv.symm k
    if j = 0 then
      if pi.2 = pk.2 then gllDiffMatrix P pi.1 pk.1 else 0
    else
      if pi.1 = pk.1 then gllDiffMatrix P pi.2 pk.2 else 0

theorem gll2DDiff_def (P : ℕ) (j : Fin 2) :
    gll2DDiff P j = Matrix.of fun i k ↦
      let pi := finProdFinEquiv.symm i
      let pk := finProdFinEquiv.symm k
      if j = 0 then
        if pi.2 = pk.2 then gllDiffMatrix P pi.1 pk.1 else 0
      else
        if pi.1 = pk.1 then gllDiffMatrix P pi.2 pk.2 else 0 := rfl

@[simp, grind =]
theorem gll2DDiff_apply (P : ℕ) (j : Fin 2) (i k : Fin ((P + 1) * (P + 1))) :
    gll2DDiff P j i k =
      if j = 0 then
        if (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm k).2 then
          gllDiffMatrix P (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm k).1
        else 0
      else
        if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm k).1 then
          gllDiffMatrix P (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm k).2
        else 0 := rfl

/-- The 2D tensor-product GLL differentiation matrices commute: `D_ξ D_η = D_η D_ξ`. -/
theorem gll2DDiff_comm (P : ℕ) : gll2DDiff P 0 * gll2DDiff P 1 = gll2DDiff P 1 * gll2DDiff P 0 := by
  ext i k
  simp only [Matrix.mul_apply, gll2DDiff_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
  have hL :
      ∑ r : Fin ((P + 1) * (P + 1)),
          (if (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm r).2 then
              gllDiffMatrix P (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm r).1 else 0) *
            (if (finProdFinEquiv.symm r).1 = (finProdFinEquiv.symm k).1 then
              gllDiffMatrix P (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm k).2 else 0) =
        gllDiffMatrix P (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm k).1 *
          gllDiffMatrix P (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm k).2 := by
    let r0 : Fin ((P + 1) * (P + 1)) :=
      finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm i).2)
    rw [Finset.sum_eq_single r0]
    · simp [r0]
    · intro r _ hr
      by_cases h1 : (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm r).2
      · by_cases h2 : (finProdFinEquiv.symm r).1 = (finProdFinEquiv.symm k).1
        · exfalso
          apply hr
          apply finProdFinEquiv.symm.injective
          exact Prod.ext
            (by simp only [r0, Equiv.symm_apply_apply]; exact h2)
            (by simp only [r0, Equiv.symm_apply_apply]; exact h1.symm)
        · simp only [h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ r0) h
  have hR :
      ∑ r : Fin ((P + 1) * (P + 1)),
          (if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm r).1 then
              gllDiffMatrix P (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm r).2 else 0) *
            (if (finProdFinEquiv.symm r).2 = (finProdFinEquiv.symm k).2 then
              gllDiffMatrix P (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm k).1 else 0) =
        gllDiffMatrix P (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm k).2 *
          gllDiffMatrix P (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm k).1 := by
    let r1 : Fin ((P + 1) * (P + 1)) :=
      finProdFinEquiv ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm k).2)
    rw [Finset.sum_eq_single r1]
    · simp [r1]
    · intro r _ hr
      by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm r).1
      · by_cases h2 : (finProdFinEquiv.symm r).2 = (finProdFinEquiv.symm k).2
        · exfalso
          apply hr
          apply finProdFinEquiv.symm.injective
          exact Prod.ext
            (by simp only [r1, Equiv.symm_apply_apply]; exact h1.symm)
            (by simp only [r1, Equiv.symm_apply_apply]; exact h2)
        · simp only [h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ r1) h
  rw [hL, hR, mul_comm]

/-- Boundary-node-to-volume-node map for the four edges of the reference square `[-1, 1]²`:
face `0` (`ξ = -1`), face `1` (`ξ = +1`), face `2` (`η = -1`), face `3` (`η = +1`). -/
@[expose] def gll2DBndNode (P : ℕ) (b : Fin (4 * (P + 1))) : Fin ((P + 1) * (P + 1)) :=
  let fb := finProdFinEquiv.symm b
  match fb.1 with
  | ⟨0, _⟩ => finProdFinEquiv (⟨0, Nat.succ_pos P⟩, fb.2)
  | ⟨1, _⟩ => finProdFinEquiv (⟨P, Nat.lt_succ_self P⟩, fb.2)
  | ⟨2, _⟩ => finProdFinEquiv (fb.2, ⟨0, Nat.succ_pos P⟩)
  | ⟨3, _⟩ => finProdFinEquiv (fb.2, ⟨P, Nat.lt_succ_self P⟩)

theorem gll2DBndNode_def (P : ℕ) (b : Fin (4 * (P + 1))) :
    gll2DBndNode P b =
      let fb := finProdFinEquiv.symm b
      match fb.1 with
      | ⟨0, _⟩ => finProdFinEquiv (⟨0, Nat.succ_pos P⟩, fb.2)
      | ⟨1, _⟩ => finProdFinEquiv (⟨P, Nat.lt_succ_self P⟩, fb.2)
      | ⟨2, _⟩ => finProdFinEquiv (fb.2, ⟨0, Nat.succ_pos P⟩)
      | ⟨3, _⟩ => finProdFinEquiv (fb.2, ⟨P, Nat.lt_succ_self P⟩) := rfl

/-- Boundary quadrature weights `bW` on the four faces of `[-1, 1]²` (1D GLL weights). -/
@[expose] noncomputable def gll2DBndWeights (P : ℕ) (b : Fin (4 * (P + 1))) : ℝ :=
  NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P (finProdFinEquiv.symm b).2

theorem gll2DBndWeights_def (P : ℕ) :
    gll2DBndWeights P = fun b ↦
      NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P (finProdFinEquiv.symm b).2 := rfl

@[simp, grind =]
theorem gll2DBndWeights_apply (P : ℕ) (b : Fin (4 * (P + 1))) :
    gll2DBndWeights P b =
      NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P (finProdFinEquiv.symm b).2 := rfl

/-- Nonnegativity of the 2D GLL face quadrature weights for `P ≥ 1`. -/
theorem gll2DBndWeights_nonneg {P : ℕ} (hP : 1 ≤ P) (b : Fin (4 * (P + 1))) :
    0 ≤ gll2DBndWeights P b :=
  (NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights_pos hP _).le

/-- Outward reference unit normals `n^{ref}_j` on the four faces of `[-1, 1]²`. -/
@[expose] def gll2DBndNormal (P : ℕ) (j : Fin 2) (b : Fin (4 * (P + 1))) : ℝ :=
  let face := (finProdFinEquiv.symm b).1
  if j = 0 then
    match face with
    | ⟨0, _⟩ => -1
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 0
  else
    match face with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => -1
    | ⟨3, _⟩ => 1

theorem gll2DBndNormal_def (P : ℕ) (j : Fin 2) (b : Fin (4 * (P + 1))) :
    gll2DBndNormal P j b =
      let face := (finProdFinEquiv.symm b).1
      if j = 0 then
        match face with
        | ⟨0, _⟩ => -1
        | ⟨1, _⟩ => 1
        | ⟨2, _⟩ => 0
        | ⟨3, _⟩ => 0
      else
        match face with
        | ⟨0, _⟩ => 0
        | ⟨1, _⟩ => 0
        | ⟨2, _⟩ => -1
        | ⟨3, _⟩ => 1 := rfl

private lemma sbpBoundaryOp_apply_diag (P : ℕ) (a a' : Fin (P + 1)) :
    sbpBoundaryOp (P + 1) a a' =
      if a = a' then
        (if a = ⟨P, Nat.lt_succ_self P⟩ then (1 : ℝ) else 0) -
          (if a = ⟨0, Nat.succ_pos P⟩ then (1 : ℝ) else 0)
      else 0 := by
  simp only [sbpBoundaryOp_def, Matrix.mul_assoc, boundaryMatrix_def,
    boundaryRestriction_eq_nodalBoundaryMatrix (Nat.succ_pos P)]
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    ext r s; simp [Matrix.one_apply, Matrix.diagonal_apply]
  have hmul : ∀ bnd : Fin 2 → Fin (P + 1),
      (nodalBoundaryMatrix bnd)ᵀ *
        (Matrix.diagonal (![-1, 1] : Fin 2 → ℝ) * nodalBoundaryMatrix bnd) =
      (nodalBoundaryMatrix bnd)ᵀ * Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) *
        Matrix.diagonal (![-1, 1] : Fin 2 → ℝ) * nodalBoundaryMatrix bnd := fun bnd ↦ by
    rw [← h1, Matrix.mul_one, Matrix.mul_assoc]
  rw [hmul, nodalBoundaryMatrix_transpose_mul_diagonal_mul, Matrix.diagonal_apply]
  by_cases ha : a = a'
  · subst ha
    have h0 : ∀ h, (⟨0, h⟩ : Fin (P + 1)) = 0 := fun _ ↦ rfl
    have hP : ∀ h, (⟨P.succ - 1, h⟩ : Fin (P + 1)) = ⟨P, Nat.lt_succ_self P⟩ :=
      fun _ ↦ Fin.ext (Nat.succ_sub_one P)
    simp only [↓reduceIte, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, h0, hP, eq_comm (a := a)]
    by_cases h0a : (0 : Fin (P + 1)) = a <;>
      by_cases hPa : (⟨P, Nat.lt_succ_self P⟩ : Fin (P + 1)) = a <;>
      simp [h0a, hPa]
  · simp [ha]

private lemma gll2D_boundaryOp_diag_0 (P : ℕ) (a b : Fin (P + 1)) :
    ((nodalBoundaryMatrix (gll2DBndNode P))ᵀ * Matrix.diagonal (gll2DBndWeights P) *
        Matrix.diagonal (gll2DBndNormal P 0) * nodalBoundaryMatrix (gll2DBndNode P))
        (finProdFinEquiv (a, b)) (finProdFinEquiv (a, b)) =
      NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P b *
        ((if a = ⟨P, Nat.lt_succ_self P⟩ then (1 : ℝ) else 0) -
          (if a = ⟨0, Nat.succ_pos P⟩ then (1 : ℝ) else 0)) := by
  rw [nodalBoundaryMatrix_boundaryOp_diag, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
    Fin.sum_univ_four]
  have hface : ∀ (f : Fin 4) (q : Fin (P + 1)),
      gll2DBndWeights P (finProdFinEquiv (f, q)) =
        NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P q := fun f q ↦ by
    simp [gll2DBndWeights_apply]
  simp only [hface, gll2DBndNode_def, gll2DBndNormal_def, Equiv.symm_apply_apply, ↓reduceIte,
    mul_zero, ite_self, Finset.sum_const_zero, add_zero, finProdFinEquiv.injective.eq_iff,
    Prod.mk.injEq, Fin.isValue]
  have h0 : ∑ q : Fin (P + 1),
      (if (⟨0, Nat.succ_pos P⟩ : Fin (P + 1)) = a ∧ q = b then
        NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P q * (-1 : ℝ) else 0) =
      if a = ⟨0, Nat.succ_pos P⟩ then
        -(NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P b) else 0 := by
    rw [Finset.sum_eq_single b]
    · simp only [eq_comm (a := (⟨0, Nat.succ_pos P⟩ : Fin (P + 1))), and_true, mul_neg, mul_one]
    · intro q _ hqb; simp [hqb]
    · intro h; exact absurd (Finset.mem_univ b) h
  have h1 : ∑ q : Fin (P + 1),
      (if (⟨P, Nat.lt_succ_self P⟩ : Fin (P + 1)) = a ∧ q = b then
        NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P q * (1 : ℝ) else 0) =
      if a = ⟨P, Nat.lt_succ_self P⟩ then
        NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P b else 0 := by
    rw [Finset.sum_eq_single b]
    · simp only [eq_comm (a := (⟨P, Nat.lt_succ_self P⟩ : Fin (P + 1))), and_true, mul_one]
    · intro q _ hqb; simp [hqb]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [h0, h1]
  split_ifs <;> ring

private lemma gll2D_boundaryOp_diag_1 (P : ℕ) (a b : Fin (P + 1)) :
    ((nodalBoundaryMatrix (gll2DBndNode P))ᵀ * Matrix.diagonal (gll2DBndWeights P) *
        Matrix.diagonal (gll2DBndNormal P 1) * nodalBoundaryMatrix (gll2DBndNode P))
        (finProdFinEquiv (a, b)) (finProdFinEquiv (a, b)) =
      NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P a *
        ((if b = ⟨P, Nat.lt_succ_self P⟩ then (1 : ℝ) else 0) -
          (if b = ⟨0, Nat.succ_pos P⟩ then (1 : ℝ) else 0)) := by
  rw [nodalBoundaryMatrix_boundaryOp_diag, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
    Fin.sum_univ_four]
  have hface : ∀ (f : Fin 4) (q : Fin (P + 1)),
      gll2DBndWeights P (finProdFinEquiv (f, q)) =
        NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P q := fun f q ↦ by
    simp [gll2DBndWeights_apply]
  simp only [hface, gll2DBndNode_def, gll2DBndNormal_def, Equiv.symm_apply_apply,
    Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, mul_zero, ite_self, Finset.sum_const_zero,
    zero_add, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, Fin.isValue]
  have h2 : ∑ q : Fin (P + 1),
      (if q = a ∧ (⟨0, Nat.succ_pos P⟩ : Fin (P + 1)) = b then
        NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P q * (-1 : ℝ) else 0) =
      if b = ⟨0, Nat.succ_pos P⟩ then
        -(NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P a) else 0 := by
    rw [Finset.sum_eq_single a]
    · simp only [eq_comm (a := (⟨0, Nat.succ_pos P⟩ : Fin (P + 1))), true_and, mul_neg, mul_one]
    · intro q _ hqa; simp [hqa]
    · intro h; exact absurd (Finset.mem_univ a) h
  have h3 : ∑ q : Fin (P + 1),
      (if q = a ∧ (⟨P, Nat.lt_succ_self P⟩ : Fin (P + 1)) = b then
        NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P q * (1 : ℝ) else 0) =
      if b = ⟨P, Nat.lt_succ_self P⟩ then
        NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P a else 0 := by
    rw [Finset.sum_eq_single a]
    · simp only [eq_comm (a := (⟨P, Nat.lt_succ_self P⟩ : Fin (P + 1))), true_and, mul_one]
    · intro q _ hqa; simp [hqa]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [h2, h3]
  split_ifs <;> ring

/-- Arbitrary-order (`P ≥ 1`) 2D tensor-product GLL operator satisfies `IsMultidimSBPOperator P` on
the reference square `[-1, 1]²`. -/
theorem isMultidimSBPOperator_gll2D {P : ℕ} (hP : 1 ≤ P) :
    IsMultidimSBPOperator P (gll2DDiff P) (Matrix.diagonal (gll2DMassWeights P))
      (nodalBoundaryMatrix (gll2DBndNode P)) (Matrix.diagonal (gll2DBndWeights P))
      (fun j ↦ Matrix.diagonal (gll2DBndNormal P j)) (gll2DNodes P) := by
  have h1D := gll_sbp_identity hP
  refine ⟨fun j ↦ ?_, fun j α hα i ↦ ?_⟩
  · ext i k
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨a', b'⟩, rfl⟩ := finProdFinEquiv.surjective k
    fin_cases j
    · simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply,
        gll2DMassWeights_apply, gll2DDiff_apply, Equiv.symm_apply_apply, Fin.zero_eta,
        ↓reduceIte, Fin.isValue]
      by_cases hbb : b = b'
      · subst hbb
        have hsbp := congr_fun (congr_fun h1D a) a'
        simp only [Matrix.add_apply, Matrix.transpose_apply, stiffnessMatrix_apply,
          sbpBoundaryOp_apply_diag] at hsbp
        by_cases haa : a = a'
        · subst haa
          rw [gll2D_boundaryOp_diag_0]
          simp only [↓reduceIte] at hsbp ⊢
          linear_combination NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P b * hsbp
        · have hne : finProdFinEquiv (a, b) ≠ finProdFinEquiv (a', b) := fun h ↦
            haa (congrArg Prod.fst (finProdFinEquiv.injective h))
          rw [nodalBoundaryMatrix_boundaryOp_offDiag _ _ _ hne]
          simp only [haa, ↓reduceIte] at hsbp ⊢
          linear_combination NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P b * hsbp
      · have hne : finProdFinEquiv (a, b) ≠ finProdFinEquiv (a', b') := fun h ↦
          hbb (congrArg Prod.snd (finProdFinEquiv.injective h))
        rw [nodalBoundaryMatrix_boundaryOp_offDiag _ _ _ hne]
        simp [hbb, Ne.symm hbb]
    · simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply,
        gll2DMassWeights_apply, gll2DDiff_apply, Equiv.symm_apply_apply, Fin.mk_one,
        Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, Fin.isValue]
      by_cases haa : a = a'
      · subst haa
        have hsbp := congr_fun (congr_fun h1D b) b'
        simp only [Matrix.add_apply, Matrix.transpose_apply, stiffnessMatrix_apply,
          sbpBoundaryOp_apply_diag] at hsbp
        by_cases hbb : b = b'
        · subst hbb
          rw [gll2D_boundaryOp_diag_1]
          simp only [↓reduceIte] at hsbp ⊢
          linear_combination NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P a * hsbp
        · have hne : finProdFinEquiv (a, b) ≠ finProdFinEquiv (a, b') := fun h ↦
            hbb (congrArg Prod.snd (finProdFinEquiv.injective h))
          rw [nodalBoundaryMatrix_boundaryOp_offDiag _ _ _ hne]
          simp only [hbb, ↓reduceIte] at hsbp ⊢
          linear_combination NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P a * hsbp
      · have hne : finProdFinEquiv (a, b) ≠ finProdFinEquiv (a', b') := fun h ↦
          haa (congrArg Prod.fst (finProdFinEquiv.injective h))
        rw [nodalBoundaryMatrix_boundaryOp_offDiag _ _ _ hne]
        simp [haa, Ne.symm haa]
  · obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
    have hsumα : α 0 + α 1 ≤ P := by simpa [Fin.sum_univ_two] using hα
    have hpoly : ∀ (m : ℕ), m ≤ P → ∀ q : Fin (P + 1),
        ∑ r : Fin (P + 1), gllDiffMatrix P q r * (gllRefNodes P r) ^ m =
          (m : ℝ) * (gllRefNodes P q) ^ (m - 1) := fun m hm q ↦ by
      have hp := congr_fun (gllDiffMatrix_mulVec_eval_poly (P := P) (p := Polynomial.X ^ m)
        (by simpa using hm)) q
      simpa [Matrix.mulVec, dotProduct, Polynomial.derivative_X_pow] using hp
    fin_cases j
    · have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp only [Fin.zero_eta, gll2DDiff_apply, gll2DNodes_apply, Equiv.symm_apply_apply,
        ↓reduceIte, Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        herase, Finset.prod_singleton]
      have hinner : ∀ r : Fin (P + 1),
          ∑ s : Fin (P + 1), (if b = s then gllDiffMatrix P a r else 0) *
              ((gllRefNodes P r) ^ α 0 * (gllRefNodes P s) ^ α 1) =
            (gllDiffMatrix P a r * (gllRefNodes P r) ^ α 0) * (gllRefNodes P b) ^ α 1 := fun r ↦ by
        rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte]; ring
        · intro s _ hsb; simp [Ne.symm hsb]
        · intro h; exact absurd (Finset.mem_univ b) h
      simp_rw [hinner, ← Finset.sum_mul, hpoly (α 0) (by omega) a]
    · have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp only [Fin.mk_one, gll2DDiff_apply, gll2DNodes_apply, Equiv.symm_apply_apply,
        Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, Fin.prod_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, herase, Finset.prod_singleton]
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte]
        have hfact : ∀ s : Fin (P + 1),
            gllDiffMatrix P b s * ((gllRefNodes P a) ^ α 0 * (gllRefNodes P s) ^ α 1) =
              (gllDiffMatrix P b s * (gllRefNodes P s) ^ α 1) * (gllRefNodes P a) ^ α 0 :=
          fun _ ↦ by ring
        simp_rw [hfact, ← Finset.sum_mul, hpoly (α 1) (by omega) b]
      · intro r _ hra; simp [Ne.symm hra]
      · intro h; exact absurd (Finset.mem_univ a) h

/-- Canonical bridge to `PaperLib.NumericalAnalysis.SummationByParts.SatisfiesMetricIdentities`:
on a 2D tensor-product GLL element of degree `P`, `IsDiscreteMetricIdentity (gll2DDiff P)` is
logically equivalent to `SatisfiesMetricIdentities (gllDiffMatrix P)` via `finProdFinEquiv`. -/
theorem isDiscreteMetricIdentity_gll2D_iff_satisfiesMetricIdentities (P : ℕ)
    (Ja : Fin 2 → Fin 2 → (Fin 2 → Fin (P + 1)) → ℝ) :
    IsDiscreteMetricIdentity (gll2DDiff P)
        (fun j l i ↦ Ja j l ![(finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2]) ↔
      SatisfiesMetricIdentities (gllDiffMatrix P) Ja := by
  rw [isDiscreteMetricIdentity_iff, satisfiesMetricIdentities_iff]
  have hdiff0 : ∀ (l : Fin 2) (a b : Fin (P + 1)),
      (gll2DDiff P 0 *ᵥ fun k ↦
        Ja 0 l ![(finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2])
        (finProdFinEquiv (a, b)) =
        tensorDiff (gllDiffMatrix P) 0 (Ja 0 l) ![a, b] := fun l a b ↦ by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
      tensorDiff_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · simp only [gll2DDiff_apply, Equiv.symm_apply_apply, ↓reduceIte, Fin.isValue,
        Matrix.cons_val_zero]
      congr 2; ext t; fin_cases t <;> simp
    · intro s _ hsb; simp [gll2DDiff_apply, Ne.symm hsb]
    · intro h; exact absurd (Finset.mem_univ b) h
  have hdiff1 : ∀ (l : Fin 2) (a b : Fin (P + 1)),
      (gll2DDiff P 1 *ᵥ fun k ↦
        Ja 1 l ![(finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2])
        (finProdFinEquiv (a, b)) =
        tensorDiff (gllDiffMatrix P) 1 (Ja 1 l) ![a, b] := fun l a b ↦ by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
      tensorDiff_apply]
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [gll2DDiff_apply, Equiv.symm_apply_apply, Fin.one_eq_zero_iff, Nat.succ_ne_self,
        ↓reduceIte, Fin.isValue, Matrix.cons_val_one]
      congr 2; ext t; fin_cases t <;> simp
    · intro r _ hra; simp [gll2DDiff_apply, Ne.symm hra]
    · intro h; exact absurd (Finset.mem_univ a) h
  constructor
  · intro h l idx
    have hidx : idx = ![idx 0, idx 1] := by ext t; fin_cases t <;> rfl
    rw [hidx, Fin.sum_univ_two, ← hdiff0 l (idx 0) (idx 1), ← hdiff1 l (idx 0) (idx 1)]
    simpa [Fin.sum_univ_two] using h l (finProdFinEquiv (idx 0, idx 1))
  · intro h l i
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
    rw [Fin.sum_univ_two, hdiff0, hdiff1]
    simpa [Fin.sum_univ_two] using h l ![a, b]

/-- Arbitrary-order (`P ≥ 1`) intended-domain non-vacuity witness on an arbitrary curved 2D GLL
element `(X, Y)`: the 2D coupled Burgers nonconservative system (`α = 2 / 3`) is semi-discretely
entropy-conservative on every curved geometry whose metric terms are differentiated via
`gll2DDiff P`. -/
theorem sbpCurvilinear_gll2D_coupledBurgers_entropy_conservative {P : ℕ} (hP : 1 ≤ P)
    (X Y : Fin ((P + 1) * (P + 1)) → ℝ)
    (u : Fin ((P + 1) * (P + 1)) → Fin 2 → ℝ) (uExt : Fin (4 * (P + 1)) → Fin 2 → ℝ) :
    let D := gll2DDiff P
    let metric := curvilinearMetric2D (D 0 *ᵥ X) (D 1 *ᵥ X) (D 0 *ᵥ Y) (D 1 *ᵥ Y)
    ∑ i : Fin ((P + 1) * (P + 1)), gll2DMassWeights P i *
        ((fun v (_ : Fin 2) ↦ v 0 + v 1) (u i) ⬝ᵥ
          sbpCurvilinearRHS (2 / 3) D (gll2DMassWeights P) (gll2DBndNode P) (gll2DBndWeights P)
            (gll2DBndNormal P) metric (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
            (fun _ v ↦ Matrix.diagonal v)
            (fun _ ↦ arithmeticMeanFlux fun v ↦ Matrix.diagonal v)
            (fun _ ↦ arithmeticMeanFlux fun v ↦ Matrix.diagonal v)
            (fun _ v _ ↦ v 0 + v 1) u uExt i) =
      -sbpCurvilinearEntropyFlux (2 / 3) (gll2DBndNode P) (gll2DBndWeights P) (gll2DBndNormal P)
        metric (fun v _ ↦ v 0 + v 1) (fun _ _ ↦ 0) (fun _ v ↦ (v 0 + v 1) ^ 3 / 3)
        (fun _ v ↦ Matrix.diagonal v) (fun _ v _ ↦ v 0 + v 1)
        (fun _ _ _ ↦ 0) (fun _ ↦ arithmeticMeanFlux fun v ↦ Matrix.diagonal v) u uExt :=
  sbpCurvilinear_entropy_conservative (2 / 3)
    (fun i ↦ (gll2DMassWeights_pos hP i).ne')
    (isMultidimSBPOperator_gll2D hP)
    (isDiscreteMetricIdentity_curvilinearMetric2D_of_comm (gll2DDiff_comm P) X Y)
    (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    (fun _ ↦ isSymmetricFlux_arithmeticMeanFlux Set.univ _)
    (fun _ ↦ coupledBurgers_isNCConvexEntropyConservative)
    (fun _ ↦ coupledBurgers_isNCConvexEntropyConservative)
    (fun _ ↦ trivial) (fun _ ↦ trivial)

/-- Sharpness counterexample for discrete metric identities: using `badMetric1D` (which violates
`SatisfiesMetricIdentities`) on the 1D GLL operator of degree `1`, the curvilinear volume term fails
free-stream preservation on every constant state `u₀` for the unit conservative flux `f ≡ 1`. -/
theorem sbpCurvilinearVol_const_ne_zero_of_badMetric1D (α : ℝ) (u₀ : Fin 1 → ℝ) :
    sbpCurvilinearVol α (fun _ : Fin 1 ↦ gllDiffMatrix 1)
      (fun j l i ↦ badMetric1D j l ![i])
      (fun _ _ _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ _ _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ _ _ ↦ (0 : ℝ))
      (fun _ ↦ u₀) ≠ 0 := by
  intro hzero
  have h0 := congr_fun (congr_fun hzero 0) 0
  have hD01_zero : gllDiffMatrix 1 0 1 = 0 := by
    simp only [sbpCurvilinearVol_apply, sbpCurvilinearVolTerm_apply, badMetric1D_def,
      scalarMean_apply, vecJump_self, Matrix.mulVec_zero, smul_zero, Finset.sum_const_zero,
      add_zero, Fin.sum_univ_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.cons_val_zero, Fin.isValue] at h0
    rw [Fin.sum_univ_two] at h0
    simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self] at h0
    linarith
  have hrow : gllDiffMatrix 1 0 0 + gllDiffMatrix 1 0 1 = 0 := by
    simpa [Fin.sum_univ_two] using sum_gllDiffMatrix_row 1 0
  have hD00_zero : gllDiffMatrix 1 0 0 = 0 := by linarith
  have hlin := congr_fun (gllDiffMatrix_mulVec_eval_poly (P := 1) (p := Polynomial.X) (by simp)) 0
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hD00_zero, hD01_zero] at hlin
  simp at hlin

end GLL2DAndWitnesses

end Papers.arxiv_2603_18978
