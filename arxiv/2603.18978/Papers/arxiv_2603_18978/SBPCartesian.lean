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

public import Papers.arxiv_2603_18978.SBPSplitForms

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multidimensional Cartesian SBP Semi-Discretizations and Entropy Stability

Formalization of Sections 5.3 and 5.4 of Artiano–Ranocha (`arXiv:2603.18978` v1) under standard
Lean axioms: nodal boundary restriction matrices, multidimensional Cartesian SBP volume and
surface operators for the `α`-linear-combination nonconservative scheme, exact degree-`0` recovery
of the finite-volume scheme, multidimensional entropy-conservation/stability definitions, the
semi-discrete entropy conservation and entropy stability theorems for general `α ∈ ℝ`, the
skew-symmetric modified derivative matrix remark, and an arbitrary-order GLL non-vacuity witness
for the coupled Burgers system.

## Main declarations

* **Nodal boundary restriction and oriented interface states**:
  `nodalBoundaryMatrix`, `nodalBoundaryMatrix_mulVec`, `nodalBoundaryMatrix_transpose_mulVec`,
  `nodalBoundaryMatrix_mulVec_one`, `nodalBoundaryMatrix_transpose_mul_diagonal_mul`,
  `boundaryRestriction_eq_nodalBoundaryMatrix`, `orientedLeft`, `orientedRight`,
  `sbpBoundaryFluxDir`, `sbpBoundary_node_entropy_residual_eq`.
* **Cartesian SBP volume, surface, and semi-discrete operators**:
  `sbpCartesianVolDir`, `sbpCartesianVol`, `sbpCartesianVolDir_eq_cons_add_forms`,
  `sbpCartesianVol_const_eq_zero`, `sbpCartesianVol_deg0_eq_zero`, `sbpCartesianMassSurf`,
  `sbpCartesianSurf`, `sbpCartesianRHS`, `sbpCartesianRHS_deg0_eq_fvNCConvexCellRHS`.
* **Multidimensional entropy conservation and stability**:
  `IsMultidimNCConvexEntropyStable`, `IsMultidimNCConvexEntropyConservative`,
  `IsMultidimNCConvexEntropyConservative.isMultidimNCConvexEntropyStable`,
  `sbp_weighted_symm_split`, `sbp_weighted_diag_vanish_split`,
  `sbpCartesianVolDir_entropy_eq`, `sbpCartesianVol_entropy_eq`, `sbpCartesianEntropyFlux`,
  `sbpCartesian_entropy_balance_eq`, `sbpCartesian_entropy_stable`,
  `sbpCartesian_entropy_conservative`.
* **Skew-symmetric modified derivative operator and GLL witness**:
  `sbpModifiedDiff`, `sbpModifiedDiff_skew`, `sbpModifiedDiff_diag_zero`,
  `sbpCartesianVolDir_sub_boundaryFlux_eq_modifiedDiff`,
  `sbpCartesian_gll_coupledBurgers_entropy_conservative`.

## Source correspondence

* `5_sbp_cartesian.tex`:
  - Section 5.3 (Eq. (208), Remark 5.6 L237–239):
    `sbpCartesianVolDir`, `sbpCartesianVol`, `sbpCartesianVol_deg0_eq_zero`, `sbpCartesianSurf`,
    `sbpCartesianRHS`, `sbpCartesianRHS_deg0_eq_fvNCConvexCellRHS`.
  - Section 5.4 (Definition 5.7 / Eq. (212),
    Theorem 5.8 L254–326, Remark 5.9 L328–334):
    `IsMultidimNCConvexEntropyStable`, `IsMultidimNCConvexEntropyConservative`,
    `sbpCartesianVolDir_entropy_eq`, `sbpCartesianVol_entropy_eq`, `sbpCartesianEntropyFlux`,
    `sbpCartesian_entropy_stable`, `sbpCartesian_entropy_conservative`, `sbpModifiedDiff`,
    `sbpModifiedDiff_skew`, `sbpModifiedDiff_diag_zero`,
    `sbpCartesianVolDir_sub_boundaryFlux_eq_modifiedDiff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_18978

open NumericalAnalysis.SummationByParts
open scoped Matrix

private lemma sum_sum_sum_comm {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (f : ι₁ → ι₂ → ι₃ → ℝ) :
    ∑ i : ι₁, ∑ k : ι₂, ∑ c : ι₃, f i k c = ∑ c : ι₃, ∑ i : ι₁, ∑ k : ι₂, f i k c := by
  calc
    ∑ i : ι₁, ∑ k : ι₂, ∑ c : ι₃, f i k c
      = ∑ i : ι₁, ∑ c : ι₃, ∑ k : ι₂, f i k c := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : ι₃, ∑ i : ι₁, ∑ k : ι₂, f i k c := Finset.sum_comm

/-! ### 1. Nodal Boundary Restriction and Oriented Interface Algebra -/

section NodalBoundaryAndInterface

variable {N Nb n m : ℕ}

/-- Nodal boundary restriction matrix `R` selecting volume node `bndNode b` at each boundary node
`b : Fin Nb`, so `(R *ᵥ v) b = v (bndNode b)`. Handles shared corner/edge nodes when `bndNode` is
not injective. -/
@[expose] def nodalBoundaryMatrix (bndNode : Fin Nb → Fin N) : Matrix (Fin Nb) (Fin N) ℝ :=
  Matrix.of fun b i ↦ if i = bndNode b then 1 else 0

theorem nodalBoundaryMatrix_def (bndNode : Fin Nb → Fin N) :
    nodalBoundaryMatrix bndNode = Matrix.of fun b i ↦ if i = bndNode b then 1 else 0 := rfl

@[simp, grind =]
theorem nodalBoundaryMatrix_apply (bndNode : Fin Nb → Fin N) (b : Fin Nb) (i : Fin N) :
    nodalBoundaryMatrix bndNode b i = if i = bndNode b then 1 else 0 := rfl

/-- Applying `nodalBoundaryMatrix bndNode` restricts a nodal vector to its boundary node values. -/
@[simp, grind =]
theorem nodalBoundaryMatrix_mulVec (bndNode : Fin Nb → Fin N) (v : Fin N → ℝ) (b : Fin Nb) :
    (nodalBoundaryMatrix bndNode *ᵥ v) b = v (bndNode b) := by
  simp [Matrix.mulVec, dotProduct]

/-- Applying `(nodalBoundaryMatrix bndNode)ᵀ` sums boundary contributions onto each volume node. -/
theorem nodalBoundaryMatrix_transpose_mulVec (bndNode : Fin Nb → Fin N) (w : Fin Nb → ℝ)
    (i : Fin N) :
    ((nodalBoundaryMatrix bndNode)ᵀ *ᵥ w) i =
      ∑ b : Fin Nb, if i = bndNode b then w b else 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- `nodalBoundaryMatrix` preserves the constant-ones vector: `R *ᵥ 1 = 1`. -/
@[simp, grind =]
theorem nodalBoundaryMatrix_mulVec_one (bndNode : Fin Nb → Fin N) :
    nodalBoundaryMatrix bndNode *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
  ext b; exact nodalBoundaryMatrix_mulVec bndNode (fun _ ↦ 1) b

/-- For any boundary weights `bW` and normal components `nBnd`, the induced boundary operator
`Rᵀ * diag(bW) * diag(nBnd) * R` is diagonal with `(i, i)` entry
`∑ b, if bndNode b = i then bW b * nBnd b else 0`. -/
theorem nodalBoundaryMatrix_transpose_mul_diagonal_mul (bndNode : Fin Nb → Fin N)
    (bW nBnd : Fin Nb → ℝ) :
    (nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal nBnd *
        nodalBoundaryMatrix bndNode =
      Matrix.diagonal (fun i : Fin N ↦ ∑ b : Fin Nb, if bndNode b = i then bW b * nBnd b else 0) :=
  by
  ext i k
  simp only [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, Matrix.mul_apply,
    Matrix.transpose_apply, nodalBoundaryMatrix_apply, Matrix.diagonal_apply]
  by_cases hik : i = k
  · subst hik; simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hbi : bndNode b = i
    · subst hbi; simp
    · simp [hbi, Ne.symm hbi]
  · simp only [hik, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hib : i = bndNode b
    · have hkb : k ≠ bndNode b := fun h ↦ hik (hib.trans h.symm)
      simp [hib, hkb]
    · simp [hib]

/-- Off-diagonal vanishing of `Rᵀ * diag(bW) * diag(nBnd) * R` for any nodal restriction `R`. -/
theorem nodalBoundaryMatrix_boundaryOp_offDiag (bndNode : Fin Nb → Fin N)
    (bW nBnd : Fin Nb → ℝ) {i k : Fin N} (hik : i ≠ k) :
    ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal nBnd *
        nodalBoundaryMatrix bndNode) i k = 0 := by
  rw [nodalBoundaryMatrix_transpose_mul_diagonal_mul, Matrix.diagonal_apply_ne _ hik]

/-- Diagonal entry of `Rᵀ * diag(bW) * diag(nBnd) * R` for any nodal restriction `R`. -/
theorem nodalBoundaryMatrix_boundaryOp_diag (bndNode : Fin Nb → Fin N)
    (bW nBnd : Fin Nb → ℝ) (i : Fin N) :
    ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal nBnd *
        nodalBoundaryMatrix bndNode) i i =
      ∑ b : Fin Nb, if bndNode b = i then bW b * nBnd b else 0 := by
  rw [nodalBoundaryMatrix_transpose_mul_diagonal_mul, Matrix.diagonal_apply_eq]

/-- Summing a nodal quantity weighted by the diagonal of `Rᵀ * diag(bW) * diag(nBnd) * R` equals
summing over boundary nodes `b` weighted by `bW b * nBnd b`. -/
theorem sum_nodalBoundaryOp_diag_mul (bndNode : Fin Nb → Fin N) (bW nBnd : Fin Nb → ℝ)
    (φ : Fin N → ℝ) :
    ∑ i : Fin N,
        ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal nBnd *
          nodalBoundaryMatrix bndNode) i i * φ i =
      ∑ b : Fin Nb, bW b * nBnd b * φ (bndNode b) := by
  simp_rw [nodalBoundaryMatrix_boundaryOp_diag, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ by simp

/-- Canonical 1D bridge: `boundaryRestriction N` coincides with `nodalBoundaryMatrix` on the
endpoint pair `![0, N - 1]` whenever `0 < N`. -/
theorem boundaryRestriction_eq_nodalBoundaryMatrix {N : ℕ} (hN : 0 < N) :
    boundaryRestriction N =
      nodalBoundaryMatrix (N := N) (Nb := 2) ![⟨0, hN⟩, ⟨N - 1, by omega⟩] := by
  ext b i
  fin_cases b <;> simp [boundaryRestriction_apply, nodalBoundaryMatrix_apply, Fin.ext_iff]

/-- Coordinate-oriented left interface state at a boundary node with normal component `s`:
`uInt` when `0 ≤ s` (outward-facing right boundary) and `uExt` when `s < 0` (left boundary). -/
@[expose] noncomputable def orientedLeft (s : ℝ) (uInt uExt : Fin n → ℝ) : Fin n → ℝ :=
  if 0 ≤ s then uInt else uExt

theorem orientedLeft_def (s : ℝ) (uInt uExt : Fin n → ℝ) :
    orientedLeft s uInt uExt = if 0 ≤ s then uInt else uExt := rfl

@[simp, grind =]
theorem orientedLeft_apply (s : ℝ) (uInt uExt : Fin n → ℝ) :
    orientedLeft s uInt uExt = if 0 ≤ s then uInt else uExt := rfl

/-- Coordinate-oriented right interface state at a boundary node with normal component `s`:
`uExt` when `0 ≤ s` (outward-facing right boundary) and `uInt` when `s < 0` (left boundary). -/
@[expose] noncomputable def orientedRight (s : ℝ) (uInt uExt : Fin n → ℝ) : Fin n → ℝ :=
  if 0 ≤ s then uExt else uInt

theorem orientedRight_def (s : ℝ) (uInt uExt : Fin n → ℝ) :
    orientedRight s uInt uExt = if 0 ≤ s then uExt else uInt := rfl

@[simp, grind =]
theorem orientedRight_apply (s : ℝ) (uInt uExt : Fin n → ℝ) :
    orientedRight s uInt uExt = if 0 ≤ s then uExt else uInt := rfl

/-- `orientedLeft s uInt uExt` belongs to `Y` whenever `uInt ∈ Y` and `uExt ∈ Y`. -/
theorem orientedLeft_mem {Y : Set (Fin n → ℝ)} {s : ℝ} {uInt uExt : Fin n → ℝ}
    (hInt : uInt ∈ Y) (hExt : uExt ∈ Y) : orientedLeft s uInt uExt ∈ Y := by
  unfold orientedLeft; split_ifs <;> assumption

/-- `orientedRight s uInt uExt` belongs to `Y` whenever `uInt ∈ Y` and `uExt ∈ Y`. -/
theorem orientedRight_mem {Y : Set (Fin n → ℝ)} {s : ℝ} {uInt uExt : Fin n → ℝ}
    (hInt : uInt ∈ Y) (hExt : uExt ∈ Y) : orientedRight s uInt uExt ∈ Y := by
  unfold orientedRight; split_ifs <;> assumption

/-- Directional surface numerical flux contribution at a boundary node with normal weight `s`,
interior trace `uInt`, and exterior trace `uExt`:
`s • fNum(uL, uR) + (α / 2) |s| • (HNum(uL, uR) *ᵥ ⟦g⟧_{uL, uR})
  + ((1 - α) / 2) |s| • (H(uInt) *ᵥ ⟦g⟧_{uL, uR})`. -/
@[expose] noncomputable def sbpBoundaryFluxDir (α s : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (uInt uExt : Fin n → ℝ) : Fin n → ℝ :=
  let uL := orientedLeft s uInt uExt
  let uR := orientedRight s uInt uExt
  s • fNum uL uR + ((α / 2) * |s|) • (HNum uL uR *ᵥ vecJump (g uL) (g uR)) +
    (((1 - α) / 2) * |s|) • (H uInt *ᵥ vecJump (g uL) (g uR))

theorem sbpBoundaryFluxDir_def (α s : ℝ) (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) :
    sbpBoundaryFluxDir α s fNum H HNum g = fun uInt uExt ↦
      s • fNum (orientedLeft s uInt uExt) (orientedRight s uInt uExt) +
        ((α / 2) * |s|) • (HNum (orientedLeft s uInt uExt) (orientedRight s uInt uExt) *ᵥ
          vecJump (g (orientedLeft s uInt uExt)) (g (orientedRight s uInt uExt))) +
        (((1 - α) / 2) * |s|) • (H uInt *ᵥ
          vecJump (g (orientedLeft s uInt uExt)) (g (orientedRight s uInt uExt))) := rfl

@[simp, grind =]
theorem sbpBoundaryFluxDir_apply (α s : ℝ) (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (uInt uExt : Fin n → ℝ) :
    sbpBoundaryFluxDir α s fNum H HNum g uInt uExt =
      s • fNum (orientedLeft s uInt uExt) (orientedRight s uInt uExt) +
        ((α / 2) * |s|) • (HNum (orientedLeft s uInt uExt) (orientedRight s uInt uExt) *ᵥ
          vecJump (g (orientedLeft s uInt uExt)) (g (orientedRight s uInt uExt))) +
        (((1 - α) / 2) * |s|) • (H uInt *ᵥ
          vecJump (g (orientedLeft s uInt uExt)) (g (orientedRight s uInt uExt))) := rfl

/-- Equivalent interior-to-exterior jump form of `sbpBoundaryFluxDir`: the nonconservative factors
satisfy `|s| • ⟦g⟧_{uL, uR} = s • (g(uExt) - g(uInt))` for every real normal weight `s`. -/
theorem sbpBoundaryFluxDir_eq_intExt_jump (α s : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (uInt uExt : Fin n → ℝ) :
    sbpBoundaryFluxDir α s fNum H HNum g uInt uExt =
      s • fNum (orientedLeft s uInt uExt) (orientedRight s uInt uExt) +
        ((α / 2) * s) • (HNum (orientedLeft s uInt uExt) (orientedRight s uInt uExt) *ᵥ
          vecJump (g uInt) (g uExt)) +
        (((1 - α) / 2) * s) • (H uInt *ᵥ vecJump (g uInt) (g uExt)) := by
  simp only [sbpBoundaryFluxDir_apply, orientedLeft_apply, orientedRight_apply]
  split_ifs with hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_neg (not_le.mp hs), vecJump_swap]
    ext c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_neg, Pi.neg_apply]
    ring

/-- Exact single-boundary-node entropy identity for arbitrary normal component `s ∈ ℝ` and split
parameter `α ∈ ℝ`: the surface entropy residual equals `(|s| / 2)` times the two-point Tadmor
nonconservative residual evaluated at `(orientedLeft s uInt uExt, orientedRight s uInt uExt)`. -/
theorem sbpBoundary_node_entropy_residual_eq (α s : ℝ)
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (uInt uExt : Fin n → ℝ) :
    let uL := orientedLeft s uInt uExt
    let uR := orientedRight s uInt uExt
    s * fluxPotential f F ω uInt -
        ω uInt ⬝ᵥ sbpBoundaryFluxDir α s fNum H HNum g uInt uExt +
        s * ncConvexNumericalEntropyFlux α ω f F H g fNum HNum uL uR =
      (|s| / 2) * (vecJump (ω uL) (ω uR) ⬝ᵥ fNum uL uR -
        α * (vecMean (ω uL) (ω uR) ⬝ᵥ (HNum uL uR *ᵥ vecJump (g uL) (g uR))) -
        (1 - α) * (vecMean ((H uL)ᵀ *ᵥ ω uL) ((H uR)ᵀ *ᵥ ω uR) ⬝ᵥ vecJump (g uL) (g uR)) -
        scalarJump (fluxPotential f F ω uL) (fluxPotential f F ω uR)) := by
  dsimp only
  have hdotH : ∀ (a : Fin n → ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (v : Fin m → ℝ),
      a ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ a) ⬝ᵥ v := fun a A v ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [sbpBoundaryFluxDir_apply, ncConvexNumericalEntropyFlux_apply, orientedLeft_apply,
    orientedRight_apply]
  split_ifs with hs
  · rw [abs_of_nonneg hs]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hdotH (ω uInt) (H uInt),
      vecJump_apply, vecMean_apply, scalarJump_apply, scalarMean_apply, fluxPotential_apply,
      sub_dotProduct, add_dotProduct, smul_dotProduct]
    ring
  · rw [abs_of_neg (not_le.mp hs)]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hdotH (ω uInt) (H uInt),
      vecJump_apply, vecMean_apply, scalarJump_apply, scalarMean_apply, fluxPotential_apply,
      sub_dotProduct, add_dotProduct, smul_dotProduct]
    ring

end NodalBoundaryAndInterface

/-! ### 2. Cartesian SBP Volume, Surface, and Semi-Discrete Operators -/

section CartesianSBPOperators

variable {d N Nb n m : ℕ}

/-- Directional Cartesian SBP volume term in coordinate direction `j`:
`∑ k, (2 D_{i,k}) • fVol(u_i, u_k) + α ∑ k, D_{i,k} • (HVol(u_i, u_k) *ᵥ ⟦g⟧_{u_i, u_k})
  + (1 - α) ∑ k, D_{i,k} • (H(u_i) *ᵥ ⟦g⟧_{u_i, u_k})`. -/
@[expose] def sbpCartesianVolDir (α : ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (fVol : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HVol : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin n → ℝ) (i : Fin N) : Fin n → ℝ :=
  (∑ k : Fin N, (2 * D i k) • fVol (u i) (u k)) +
    α • (∑ k : Fin N, D i k • (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k)))) +
    (1 - α) • (∑ k : Fin N, D i k • (H (u i) *ᵥ vecJump (g (u i)) (g (u k))))

theorem sbpCartesianVolDir_def (α : ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (fVol : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HVol : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin n → ℝ) :
    sbpCartesianVolDir α D fVol H HVol g u = fun i ↦
      (∑ k : Fin N, (2 * D i k) • fVol (u i) (u k)) +
        α • (∑ k : Fin N, D i k • (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k)))) +
        (1 - α) • (∑ k : Fin N, D i k • (H (u i) *ᵥ vecJump (g (u i)) (g (u k)))) := rfl

@[simp, grind =]
theorem sbpCartesianVolDir_apply (α : ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (fVol : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HVol : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin n → ℝ) (i : Fin N) :
    sbpCartesianVolDir α D fVol H HVol g u i =
      (∑ k : Fin N, (2 * D i k) • fVol (u i) (u k)) +
        α • (∑ k : Fin N, D i k • (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k)))) +
        (1 - α) • (∑ k : Fin N, D i k • (H (u i) *ᵥ vecJump (g (u i)) (g (u k)))) := rfl

/-- `sbpCartesianVolDir` expresses the nonconservative contribution as the `α`-affine combination
of `sbpNCVolForm3` and `sbpNCVolForm1`. -/
theorem sbpCartesianVolDir_eq_cons_add_forms (α : ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (fVol : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HVol : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin n → ℝ) (i : Fin N) :
    sbpCartesianVolDir α D fVol H HVol g u i =
      (∑ k : Fin N, (2 * D i k) • fVol (u i) (u k)) +
        α • sbpNCVolForm3 D HVol g u i + (1 - α) • sbpNCVolForm1 D H g u i := rfl

/-- Total `d`-dimensional Cartesian SBP volume term summed over coordinate directions `j`. -/
@[expose] def sbpCartesianVol (α : ℝ) (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (fVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin n → ℝ) (i : Fin N) : Fin n → ℝ :=
  ∑ j : Fin d, sbpCartesianVolDir α (D j) (fVol j) (H j) (HVol j) (g j) u i

theorem sbpCartesianVol_def (α : ℝ) (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (fVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin n → ℝ) :
    sbpCartesianVol α D fVol H HVol g u =
      fun i ↦ ∑ j : Fin d, sbpCartesianVolDir α (D j) (fVol j) (H j) (HVol j) (g j) u i := rfl

@[simp, grind =]
theorem sbpCartesianVol_apply (α : ℝ) (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (fVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin n → ℝ) (i : Fin N) :
    sbpCartesianVol α D fVol H HVol g u i =
      ∑ j : Fin d, sbpCartesianVolDir α (D j) (fVol j) (H j) (HVol j) (g j) u i := rfl

/-- Free-stream preservation in Cartesian coordinates: whenever every row sum of `D j` vanishes,
`sbpCartesianVol` vanishes identically on any constant nodal state `u ≡ u₀`. -/
theorem sbpCartesianVol_const_eq_zero (α : ℝ) {D : Fin d → Matrix (Fin N) (Fin N) ℝ}
    (hD : ∀ (j : Fin d) (i : Fin N), ∑ k : Fin N, D j i k = 0)
    (fVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)) (u₀ : Fin n → ℝ) :
    sbpCartesianVol α D fVol H HVol g (fun _ ↦ u₀) = 0 := by
  ext i c
  simp only [sbpCartesianVol_apply, sbpCartesianVolDir_apply, vecJump_self, Matrix.mulVec_zero,
    smul_zero, Finset.sum_const_zero, add_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  calc
    ∑ k : Fin N, 2 * D j i k * fVol j u₀ u₀ c
      = (2 * fVol j u₀ u₀ c) * ∑ k : Fin N, D j i k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = 0 := by rw [hD j i, mul_zero]

/-- Degree-`0` vanishing remark: on a single-node (`N = 1`) element with exact differentiation of
constants (`D j *ᵥ 1 = 0`), the volume term vanishes identically for every state `u`. -/
theorem sbpCartesianVol_deg0_eq_zero (α : ℝ) {D : Fin d → Matrix (Fin 1) (Fin 1) ℝ}
    (hD : ∀ (j : Fin d) (i : Fin 1), ∑ k : Fin 1, D j i k = 0)
    (fVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin 1 → Fin n → ℝ) :
    sbpCartesianVol α D fVol H HVol g u = 0 := by
  have hconst : u = fun _ ↦ u 0 := by ext i c; rw [Subsingleton.elim i 0]
  rw [hconst]
  exact sbpCartesianVol_const_eq_zero α hD fVol H HVol g (u 0)

/-- Mass-weighted Cartesian SBP surface term `M * SURF` at volume node `i`. -/
@[expose] noncomputable def sbpCartesianMassSurf (α : ℝ) (bndNode : Fin Nb → Fin N)
    (bW : Fin Nb → ℝ) (nBnd : Fin d → Fin Nb → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) (i : Fin N) : Fin n → ℝ :=
  (∑ b : Fin Nb, if bndNode b = i then
      bW b • ∑ j : Fin d, sbpBoundaryFluxDir α (nBnd j b) (fNum j) (H j) (HNum j) (g j)
        (u (bndNode b)) (uExt b)
    else 0) -
    ∑ j : Fin d,
      ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal (nBnd j) *
        nodalBoundaryMatrix bndNode) i i • f j (u i)

theorem sbpCartesianMassSurf_def (α : ℝ) (bndNode : Fin Nb → Fin N)
    (bW : Fin Nb → ℝ) (nBnd : Fin d → Fin Nb → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) :
    sbpCartesianMassSurf α bndNode bW nBnd f fNum H HNum g u uExt = fun i ↦
      (∑ b : Fin Nb, if bndNode b = i then
          bW b • ∑ j : Fin d, sbpBoundaryFluxDir α (nBnd j b) (fNum j) (H j) (HNum j) (g j)
            (u (bndNode b)) (uExt b)
        else 0) -
        ∑ j : Fin d,
          ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal (nBnd j) *
            nodalBoundaryMatrix bndNode) i i • f j (u i) := rfl

@[simp, grind =]
theorem sbpCartesianMassSurf_apply (α : ℝ) (bndNode : Fin Nb → Fin N)
    (bW : Fin Nb → ℝ) (nBnd : Fin d → Fin Nb → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) (i : Fin N) :
    sbpCartesianMassSurf α bndNode bW nBnd f fNum H HNum g u uExt i =
      (∑ b : Fin Nb, if bndNode b = i then
          bW b • ∑ j : Fin d, sbpBoundaryFluxDir α (nBnd j b) (fNum j) (H j) (HNum j) (g j)
            (u (bndNode b)) (uExt b)
        else 0) -
        ∑ j : Fin d,
          ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal (nBnd j) *
            nodalBoundaryMatrix bndNode) i i • f j (u i) := rfl

/-- Cartesian SBP surface term `SURF = M⁻¹ (M * SURF)` for diagonal mass weights `mW`. -/
@[expose] noncomputable def sbpCartesianSurf (α : ℝ) (mW : Fin N → ℝ) (bndNode : Fin Nb → Fin N)
    (bW : Fin Nb → ℝ) (nBnd : Fin d → Fin Nb → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) (i : Fin N) : Fin n → ℝ :=
  (mW i)⁻¹ • sbpCartesianMassSurf α bndNode bW nBnd f fNum H HNum g u uExt i

theorem sbpCartesianSurf_def (α : ℝ) (mW : Fin N → ℝ) (bndNode : Fin Nb → Fin N)
    (bW : Fin Nb → ℝ) (nBnd : Fin d → Fin Nb → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) :
    sbpCartesianSurf α mW bndNode bW nBnd f fNum H HNum g u uExt =
      fun i ↦ (mW i)⁻¹ • sbpCartesianMassSurf α bndNode bW nBnd f fNum H HNum g u uExt i := rfl

@[simp, grind =]
theorem sbpCartesianSurf_apply (α : ℝ) (mW : Fin N → ℝ) (bndNode : Fin Nb → Fin N)
    (bW : Fin Nb → ℝ) (nBnd : Fin d → Fin Nb → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) (i : Fin N) :
    sbpCartesianSurf α mW bndNode bW nBnd f fNum H HNum g u uExt i =
      (mW i)⁻¹ • sbpCartesianMassSurf α bndNode bW nBnd f fNum H HNum g u uExt i := rfl

/-- Full Cartesian SBP semi-discretization right-hand side `∂_t u_i = -VOL_i - SURF_i`. -/
@[expose] noncomputable def sbpCartesianRHS (α : ℝ) (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (mW : Fin N → ℝ) (bndNode : Fin Nb → Fin N) (bW : Fin Nb → ℝ) (nBnd : Fin d → Fin Nb → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fVol fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HVol HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) (i : Fin N) : Fin n → ℝ :=
  -sbpCartesianVol α D fVol H HVol g u i -
    sbpCartesianSurf α mW bndNode bW nBnd f fNum H HNum g u uExt i

theorem sbpCartesianRHS_def (α : ℝ) (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (mW : Fin N → ℝ) (bndNode : Fin Nb → Fin N) (bW : Fin Nb → ℝ) (nBnd : Fin d → Fin Nb → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fVol fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HVol HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) :
    sbpCartesianRHS α D mW bndNode bW nBnd f fVol fNum H HVol HNum g u uExt = fun i ↦
      -sbpCartesianVol α D fVol H HVol g u i -
        sbpCartesianSurf α mW bndNode bW nBnd f fNum H HNum g u uExt i := rfl

@[simp, grind =]
theorem sbpCartesianRHS_apply (α : ℝ) (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (mW : Fin N → ℝ) (bndNode : Fin Nb → Fin N) (bW : Fin Nb → ℝ) (nBnd : Fin d → Fin Nb → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fVol fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HVol HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) (i : Fin N) :
    sbpCartesianRHS α D mW bndNode bW nBnd f fVol fNum H HVol HNum g u uExt i =
      -sbpCartesianVol α D fVol H HVol g u i -
        sbpCartesianSurf α mW bndNode bW nBnd f fNum H HNum g u uExt i := rfl

/-- Degree-`0` (`N = 1`, `d = 1`) Cartesian SBP semi-discretization on a cell of width `Δx` with
boundary normals `![-1, 1]` and exterior states `![uMinus, uPlus]` recovers the three-point
finite-volume scheme `fvNCConvexCellRHS Δx α fNum H HNum g uMinus u0 uPlus` identically. -/
theorem sbpCartesianRHS_deg0_eq_fvNCConvexCellRHS (Δx α : ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ))
    (fVol fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HVol HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (uMinus u0 uPlus : Fin n → ℝ) :
    sbpCartesianRHS α (fun _ : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ : Fin 1 ↦ Δx) (fun _ : Fin 2 ↦ (0 : Fin 1)) (fun _ : Fin 2 ↦ (1 : ℝ))
      (fun _ : Fin 1 ↦ (![-1, 1] : Fin 2 → ℝ)) (fun _ ↦ f) (fun _ ↦ fVol) (fun _ ↦ fNum)
      (fun _ ↦ H) (fun _ ↦ HVol) (fun _ ↦ HNum) (fun _ ↦ g)
      (fun _ ↦ u0) ![uMinus, uPlus] 0 =
      fvNCConvexCellRHS Δx α fNum H HNum g uMinus u0 uPlus := by
  have hvol : sbpCartesianVol α (fun _ : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ ↦ fVol) (fun _ ↦ H) (fun _ ↦ HVol) (fun _ ↦ g) (fun _ ↦ u0) = 0 :=
    sbpCartesianVol_deg0_eq_zero α (fun _ _ ↦ by simp) _ _ _ _ _
  have hE : ((nodalBoundaryMatrix (fun _ : Fin 2 ↦ (0 : Fin 1)))ᵀ *
      Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) * Matrix.diagonal (![-1, 1] : Fin 2 → ℝ) *
      nodalBoundaryMatrix (fun _ : Fin 2 ↦ (0 : Fin 1))) 0 0 = 0 := by
    rw [nodalBoundaryMatrix_boundaryOp_diag]
    simp [Fin.sum_univ_two]
  have hneg : ¬ ((0 : ℝ) ≤ -1) := by norm_num
  have hpos : (0 : ℝ) ≤ 1 := by norm_num
  ext c
  simp only [sbpCartesianRHS_apply, hvol, Pi.zero_apply, neg_zero, zero_sub,
    sbpCartesianSurf_apply, sbpCartesianMassSurf_apply, hE, Fin.sum_univ_one, Fin.sum_univ_two,
    zero_smul, sub_zero, ↓reduceIte, one_smul, sbpBoundaryFluxDir_apply, orientedLeft_apply,
    orientedRight_apply, fvNCConvexCellRHS_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    hneg, hpos, abs_neg, abs_one, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

end CartesianSBPOperators

/-! ### 3. Multidimensional Entropy Conservation and Stability -/

section MultidimEntropy

variable {d N Nb n m : ℕ}

/-- Multidimensional two-point entropy-stability condition for nonconservative systems:
`IsNCConvexEntropyStable` holds in every direction `j : Fin d`. -/
@[expose] def IsMultidimNCConvexEntropyStable (Y : Set (Fin n → ℝ)) (α : ℝ)
    (ω : (Fin n → ℝ) → (Fin n → ℝ))
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)) (F : Fin d → (Fin n → ℝ) → ℝ)
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ j : Fin d, IsNCConvexEntropyStable Y α ω (f j) (F j) (H j) (g j) (fNum j) (HNum j)

theorem isMultidimNCConvexEntropyStable_def (Y : Set (Fin n → ℝ)) (α : ℝ)
    (ω : (Fin n → ℝ) → (Fin n → ℝ))
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)) (F : Fin d → (Fin n → ℝ) → ℝ)
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) :
    IsMultidimNCConvexEntropyStable Y α ω f F H g fNum HNum =
      ∀ j : Fin d, IsNCConvexEntropyStable Y α ω (f j) (F j) (H j) (g j) (fNum j) (HNum j) := rfl

@[simp, grind =]
theorem isMultidimNCConvexEntropyStable_iff (Y : Set (Fin n → ℝ)) (α : ℝ)
    (ω : (Fin n → ℝ) → (Fin n → ℝ))
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)) (F : Fin d → (Fin n → ℝ) → ℝ)
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) :
    IsMultidimNCConvexEntropyStable Y α ω f F H g fNum HNum ↔
      ∀ j : Fin d, IsNCConvexEntropyStable Y α ω (f j) (F j) (H j) (g j) (fNum j) (HNum j) :=
  Iff.rfl

/-- Multidimensional two-point entropy-conservation condition for nonconservative systems:
`IsNCConvexEntropyConservative` holds in every direction `j : Fin d`. -/
@[expose] def IsMultidimNCConvexEntropyConservative (Y : Set (Fin n → ℝ)) (α : ℝ)
    (ω : (Fin n → ℝ) → (Fin n → ℝ))
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)) (F : Fin d → (Fin n → ℝ) → ℝ)
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ j : Fin d, IsNCConvexEntropyConservative Y α ω (f j) (F j) (H j) (g j) (fNum j) (HNum j)

theorem isMultidimNCConvexEntropyConservative_def (Y : Set (Fin n → ℝ)) (α : ℝ)
    (ω : (Fin n → ℝ) → (Fin n → ℝ))
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)) (F : Fin d → (Fin n → ℝ) → ℝ)
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) :
    IsMultidimNCConvexEntropyConservative Y α ω f F H g fNum HNum =
      ∀ j : Fin d,
        IsNCConvexEntropyConservative Y α ω (f j) (F j) (H j) (g j) (fNum j) (HNum j) := rfl

@[simp, grind =]
theorem isMultidimNCConvexEntropyConservative_iff (Y : Set (Fin n → ℝ)) (α : ℝ)
    (ω : (Fin n → ℝ) → (Fin n → ℝ))
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)) (F : Fin d → (Fin n → ℝ) → ℝ)
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) :
    IsMultidimNCConvexEntropyConservative Y α ω f F H g fNum HNum ↔
      ∀ j : Fin d,
        IsNCConvexEntropyConservative Y α ω (f j) (F j) (H j) (g j) (fNum j) (HNum j) := Iff.rfl

/-- Every multidimensional entropy-conservative flux family is entropy-stable. -/
theorem IsMultidimNCConvexEntropyConservative.isMultidimNCConvexEntropyStable
    {Y : Set (Fin n → ℝ)} {α : ℝ} {ω : (Fin n → ℝ) → (Fin n → ℝ)}
    {f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)} {F : Fin d → (Fin n → ℝ) → ℝ}
    {H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (hEC : IsMultidimNCConvexEntropyConservative Y α ω f F H g fNum HNum) :
    IsMultidimNCConvexEntropyStable Y α ω f F H g fNum HNum :=
  fun j ↦ (hEC j).isNCConvexEntropyStable

/-- Weighted skew-split identity for any symmetric scalar kernel `a` and SBP pair
`Q_{i,k} + Q_{k,i} = E_{i,k}` with diagonal `E`. -/
theorem sbp_weighted_symm_split {N : ℕ} (Q E : Matrix (Fin N) (Fin N) ℝ)
    (hSBP : ∀ i k : Fin N, Q i k + Q k i = E i k)
    (hEdiag : ∀ i k : Fin N, i ≠ k → E i k = 0)
    (a : Fin N → Fin N → ℝ) (ha : ∀ i k : Fin N, a i k = a k i)
    (φ : Fin N → ℝ) :
    ∑ i : Fin N, ∑ k : Fin N, 2 * Q i k * a i k * φ i =
      (∑ i : Fin N, ∑ k : Fin N, Q i k * a i k * (φ i - φ k)) +
        ∑ k : Fin N, E k k * a k k * φ k := by
  have h1 : ∑ i : Fin N, ∑ k : Fin N, 2 * Q i k * a i k * φ i =
      (∑ i : Fin N, ∑ k : Fin N, (Q i k - Q k i) * a i k * φ i) +
        ∑ i : Fin N, ∑ k : Fin N, E i k * a i k * φ i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hSBP i k]; ring
  have hswap : ∑ i : Fin N, ∑ k : Fin N, Q k i * a i k * φ i =
      ∑ i : Fin N, ∑ k : Fin N, Q i k * a i k * φ k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ha k i]
  have hskew : ∑ i : Fin N, ∑ k : Fin N, (Q i k - Q k i) * a i k * φ i =
      ∑ i : Fin N, ∑ k : Fin N, Q i k * a i k * (φ i - φ k) := by
    have hexp : ∀ i k : Fin N, (Q i k - Q k i) * a i k * φ i =
        Q i k * a i k * φ i - Q k i * a i k * φ i := fun _ _ ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, hswap, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hdiag : ∑ i : Fin N, ∑ k : Fin N, E i k * a i k * φ i =
      ∑ k : Fin N, E k k * a k k * φ k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun i _ hik ↦ by rw [hEdiag i k hik, zero_mul, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ k) h)]
  rw [h1, hskew, hdiag]

/-- Diagonal-boundary-vanishing skew identity: if `Q + Qᵀ = E` with diagonal `E` and
`b(k, i) = -b(i, k)`, then
`∑ i, ∑ k, Q_{i,k} ψ(i) b(i, k) = ∑ i, ∑ k, Q_{i,k} ((ψ(i) + ψ(k)) / 2) b(i, k)`. -/
theorem sbp_weighted_diag_vanish_split {N : ℕ} (Q E : Matrix (Fin N) (Fin N) ℝ)
    (hSBP : ∀ i k : Fin N, Q i k + Q k i = E i k)
    (hEdiag : ∀ i k : Fin N, i ≠ k → E i k = 0)
    (ψ : Fin N → ℝ) (b : Fin N → Fin N → ℝ) (hb : ∀ i k : Fin N, b k i = -b i k) :
    ∑ i : Fin N, ∑ k : Fin N, Q i k * (ψ i * b i k) =
      ∑ i : Fin N, ∑ k : Fin N, Q i k * (((ψ i + ψ k) / 2) * b i k) := by
  have hbdiag : ∀ k : Fin N, b k k = 0 := fun k ↦ by linarith [hb k k]
  have hEzero : ∑ i : Fin N, ∑ k : Fin N, E i k * (ψ i * b i k) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i = k
    · subst hik; rw [hbdiag i, mul_zero, mul_zero]
    · rw [hEdiag i k hik, zero_mul]
  have h1 : ∑ i : Fin N, ∑ k : Fin N, Q i k * (ψ i * b i k) =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ k : Fin N, (Q i k - Q k i) * (ψ i * b i k) := by
    have hsplit : ∑ i : Fin N, ∑ k : Fin N, Q i k * (ψ i * b i k) =
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ k : Fin N, (Q i k - Q k i) * (ψ i * b i k) +
          (1 / 2 : ℝ) * ∑ i : Fin N, ∑ k : Fin N, E i k * (ψ i * b i k) := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hSBP i k]; ring
    rw [hsplit, hEzero, mul_zero, add_zero]
  have hswap : ∑ i : Fin N, ∑ k : Fin N, Q k i * (ψ i * b i k) =
      -(∑ i : Fin N, ∑ k : Fin N, Q i k * (ψ k * b i k)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hb i k]; ring
  have hexp : ∑ i : Fin N, ∑ k : Fin N, (Q i k - Q k i) * (ψ i * b i k) =
      (∑ i : Fin N, ∑ k : Fin N, Q i k * (ψ i * b i k)) -
        ∑ i : Fin N, ∑ k : Fin N, Q k i * (ψ i * b i k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, hexp, hswap, sub_neg_eq_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Directional volume entropy contraction identity for general `α ∈ ℝ`: given diagonal mass matrix
`M = diag(mW)`, SBP identity `M D + Dᵀ M = E` with diagonal `E`, constant exactness
`∑ k, D i k = 0`, consistent symmetric `fVol`, symmetric `HVol`, and
`IsNCConvexEntropyConservative`,
`∑ i, mW i * (ω(u_i) ⬝ᵥ VOL_i) = -∑ k, E_{k,k} ψ(u_k) + ∑ k, E_{k,k} (ω(u_k) ⬝ᵥ f(u_k))`. -/
theorem sbpCartesianVolDir_entropy_eq {Y : Set (Fin n → ℝ)} (α : ℝ)
    {D E : Matrix (Fin N) (Fin N) ℝ} {mW : Fin N → ℝ}
    (hSBP : Matrix.diagonal mW * D + Dᵀ * Matrix.diagonal mW = E)
    (hEdiag : ∀ i k : Fin N, i ≠ k → E i k = 0)
    (hDrow : ∀ i : Fin N, ∑ k : Fin N, D i k = 0)
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fVol : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HVol : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (hfcons : IsConsistentFlux Y f fVol) (hfsym : IsSymmetricFlux Y fVol)
    (hHsym : IsSymmetricFlux Y HVol)
    (hEC : IsNCConvexEntropyConservative Y α ω f F H g fVol HVol)
    {u : Fin N → Fin n → ℝ} (hu : ∀ i : Fin N, u i ∈ Y) :
    ∑ i : Fin N, mW i * (ω (u i) ⬝ᵥ sbpCartesianVolDir α D fVol H HVol g u i) =
      -(∑ k : Fin N, E k k * fluxPotential f F ω (u k)) +
        ∑ k : Fin N, E k k * (ω (u k) ⬝ᵥ f (u k)) := by
  let Q : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal mW * D
  have hQ_apply : ∀ i k : Fin N, Q i k = mW i * D i k := fun i k ↦ by
    simp [Q, Matrix.diagonal_mul]
  have hQSBP : ∀ i k : Fin N, Q i k + Q k i = E i k := fun i k ↦ by
    have h := congr_fun (congr_fun hSBP i) k
    simpa [Q, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.transpose_apply, mul_comm] using h
  have hdecomp :
      ∑ i : Fin N, mW i * (ω (u i) ⬝ᵥ sbpCartesianVolDir α D fVol H HVol g u i) =
        (∑ i : Fin N, ∑ k : Fin N, 2 * Q i k * (ω (u i) ⬝ᵥ fVol (u i) (u k))) +
          α * (∑ i : Fin N, ∑ k : Fin N,
            Q i k * (ω (u i) ⬝ᵥ (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k))))) +
          (1 - α) * (∑ i : Fin N, ∑ k : Fin N,
            Q i k * (((H (u i))ᵀ *ᵥ ω (u i)) ⬝ᵥ vecJump (g (u i)) (g (u k)))) := by
    have hterm : ∀ i : Fin N,
        mW i * (ω (u i) ⬝ᵥ sbpCartesianVolDir α D fVol H HVol g u i) =
          (∑ k : Fin N, 2 * Q i k * (ω (u i) ⬝ᵥ fVol (u i) (u k))) +
            α * (∑ k : Fin N,
              Q i k * (ω (u i) ⬝ᵥ (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k))))) +
            (1 - α) * (∑ k : Fin N,
              Q i k * (((H (u i))ᵀ *ᵥ ω (u i)) ⬝ᵥ vecJump (g (u i)) (g (u k)))) := fun i ↦ by
      simp only [sbpCartesianVolDir_apply, dotProduct_add, dotProduct_smul, smul_eq_mul,
        dotProduct_sum, mul_add, Finset.mul_sum, hQ_apply]
      congr 1
      · congr 1
        · exact Finset.sum_congr rfl fun k _ ↦ by ring
        · exact Finset.sum_congr rfl fun k _ ↦ by ring
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hconsPart :
      ∑ i : Fin N, ∑ k : Fin N, 2 * Q i k * (ω (u i) ⬝ᵥ fVol (u i) (u k)) =
        (∑ i : Fin N, ∑ k : Fin N, Q i k * ((ω (u i) - ω (u k)) ⬝ᵥ fVol (u i) (u k))) +
          ∑ k : Fin N, E k k * (ω (u k) ⬝ᵥ f (u k)) := by
    have hcomp : ∀ c : Fin n,
        ∑ i : Fin N, ∑ k : Fin N, 2 * Q i k * fVol (u i) (u k) c * ω (u i) c =
          (∑ i : Fin N, ∑ k : Fin N, Q i k * fVol (u i) (u k) c * (ω (u i) c - ω (u k) c)) +
            ∑ k : Fin N, E k k * fVol (u k) (u k) c * ω (u k) c := fun c ↦
      sbp_weighted_symm_split Q E hQSBP hEdiag
        (fun i k ↦ fVol (u i) (u k) c)
        (fun i k ↦ congr_fun (hfsym.apply (hu i) (hu k)) c) (fun i ↦ ω (u i) c)
    calc
      ∑ i : Fin N, ∑ k : Fin N, 2 * Q i k * (ω (u i) ⬝ᵥ fVol (u i) (u k))
        = ∑ c : Fin n, ∑ i : Fin N, ∑ k : Fin N, 2 * Q i k * fVol (u i) (u k) c * ω (u i) c := by
            simp_rw [dotProduct, Finset.mul_sum]
            rw [sum_sum_sum_comm]
            exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦
              Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ c : Fin n,
            ((∑ i : Fin N, ∑ k : Fin N, Q i k * fVol (u i) (u k) c * (ω (u i) c - ω (u k) c)) +
              ∑ k : Fin N, E k k * fVol (u k) (u k) c * ω (u k) c) :=
            Finset.sum_congr rfl fun c _ ↦ hcomp c
      _ = (∑ i : Fin N, ∑ k : Fin N, Q i k * ((ω (u i) - ω (u k)) ⬝ᵥ fVol (u i) (u k))) +
            ∑ k : Fin N, E k k * (ω (u k) ⬝ᵥ f (u k)) := by
            rw [Finset.sum_add_distrib]
            congr 1
            · simp_rw [dotProduct, Pi.sub_apply, Finset.mul_sum]
              conv_rhs => rw [sum_sum_sum_comm]
              exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦
                Finset.sum_congr rfl fun k _ ↦ by ring
            · simp_rw [dotProduct, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
              rw [congr_fun (hfcons.apply (hu k)) c]; ring
  have halphaPart :
      ∑ i : Fin N, ∑ k : Fin N,
          Q i k * (ω (u i) ⬝ᵥ (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k)))) =
        ∑ i : Fin N, ∑ k : Fin N,
          Q i k * (vecMean (ω (u i)) (ω (u k)) ⬝ᵥ
            (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k)))) := by
    have hcomp : ∀ c : Fin n,
        ∑ i : Fin N, ∑ k : Fin N,
            Q i k * (ω (u i) c * (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k))) c) =
          ∑ i : Fin N, ∑ k : Fin N,
            Q i k * (((ω (u i) c + ω (u k) c) / 2) *
              (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k))) c) := fun c ↦
      sbp_weighted_diag_vanish_split Q E hQSBP hEdiag (fun i ↦ ω (u i) c)
        (fun i k ↦ (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k))) c)
        (fun i k ↦ by
          rw [hHsym.apply (hu k) (hu i), vecJump_swap, Matrix.mulVec_neg, Pi.neg_apply])
    calc
      ∑ i : Fin N, ∑ k : Fin N,
          Q i k * (ω (u i) ⬝ᵥ (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k))))
        = ∑ c : Fin n, ∑ i : Fin N, ∑ k : Fin N,
            Q i k * (ω (u i) c * (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k))) c) := by
            simp_rw [dotProduct, Finset.mul_sum]
            rw [sum_sum_sum_comm]
      _ = ∑ c : Fin n, ∑ i : Fin N, ∑ k : Fin N,
            Q i k * (((ω (u i) c + ω (u k) c) / 2) *
              (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k))) c) :=
            Finset.sum_congr rfl fun c _ ↦ hcomp c
      _ = ∑ i : Fin N, ∑ k : Fin N,
            Q i k * (vecMean (ω (u i)) (ω (u k)) ⬝ᵥ
              (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k)))) := by
            simp_rw [dotProduct, vecMean_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
              Finset.mul_sum]
            conv_rhs => rw [sum_sum_sum_comm]
            exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦
              Finset.sum_congr rfl fun k _ ↦ by ring
  have h1alphaPart :
      ∑ i : Fin N, ∑ k : Fin N,
          Q i k * (((H (u i))ᵀ *ᵥ ω (u i)) ⬝ᵥ vecJump (g (u i)) (g (u k))) =
        ∑ i : Fin N, ∑ k : Fin N,
          Q i k * (vecMean ((H (u i))ᵀ *ᵥ ω (u i)) ((H (u k))ᵀ *ᵥ ω (u k)) ⬝ᵥ
            vecJump (g (u i)) (g (u k))) := by
    have hcomp : ∀ r : Fin m,
        ∑ i : Fin N, ∑ k : Fin N,
            Q i k * (((H (u i))ᵀ *ᵥ ω (u i)) r * vecJump (g (u i)) (g (u k)) r) =
          ∑ i : Fin N, ∑ k : Fin N,
            Q i k * (((((H (u i))ᵀ *ᵥ ω (u i)) r + ((H (u k))ᵀ *ᵥ ω (u k)) r) / 2) *
              vecJump (g (u i)) (g (u k)) r) := fun r ↦
      sbp_weighted_diag_vanish_split Q E hQSBP hEdiag
        (fun i ↦ ((H (u i))ᵀ *ᵥ ω (u i)) r)
        (fun i k ↦ vecJump (g (u i)) (g (u k)) r)
        (fun i k ↦ by rw [vecJump_swap, Pi.neg_apply])
    calc
      ∑ i : Fin N, ∑ k : Fin N,
          Q i k * (((H (u i))ᵀ *ᵥ ω (u i)) ⬝ᵥ vecJump (g (u i)) (g (u k)))
        = ∑ r : Fin m, ∑ i : Fin N, ∑ k : Fin N,
            Q i k * (((H (u i))ᵀ *ᵥ ω (u i)) r * vecJump (g (u i)) (g (u k)) r) := by
            simp_rw [dotProduct, Finset.mul_sum]
            rw [sum_sum_sum_comm]
      _ = ∑ r : Fin m, ∑ i : Fin N, ∑ k : Fin N,
            Q i k * (((((H (u i))ᵀ *ᵥ ω (u i)) r + ((H (u k))ᵀ *ᵥ ω (u k)) r) / 2) *
              vecJump (g (u i)) (g (u k)) r) :=
            Finset.sum_congr rfl fun r _ ↦ hcomp r
      _ = ∑ i : Fin N, ∑ k : Fin N,
            Q i k * (vecMean ((H (u i))ᵀ *ᵥ ω (u i)) ((H (u k))ᵀ *ᵥ ω (u k)) ⬝ᵥ
              vecJump (g (u i)) (g (u k))) := by
            simp_rw [dotProduct, vecMean_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
              Finset.mul_sum]
            conv_rhs => rw [sum_sum_sum_comm]
            exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦
              Finset.sum_congr rfl fun k _ ↦ by ring
  have hcomb :
      (∑ i : Fin N, ∑ k : Fin N, Q i k * ((ω (u i) - ω (u k)) ⬝ᵥ fVol (u i) (u k))) +
          α * (∑ i : Fin N, ∑ k : Fin N,
            Q i k * (vecMean (ω (u i)) (ω (u k)) ⬝ᵥ
              (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k))))) +
          (1 - α) * (∑ i : Fin N, ∑ k : Fin N,
            Q i k * (vecMean ((H (u i))ᵀ *ᵥ ω (u i)) ((H (u k))ᵀ *ᵥ ω (u k)) ⬝ᵥ
              vecJump (g (u i)) (g (u k)))) =
        ∑ i : Fin N, ∑ k : Fin N,
          Q i k * (fluxPotential f F ω (u i) - fluxPotential f F ω (u k)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hECik := hEC (u i) (hu i) (u k) (hu k)
    simp only [vecJump_apply, scalarJump_apply, sub_dotProduct] at hECik ⊢
    linear_combination -Q i k * hECik
  have hpsi :
      ∑ i : Fin N, ∑ k : Fin N,
          Q i k * (fluxPotential f F ω (u i) - fluxPotential f F ω (u k)) =
        -(∑ k : Fin N, E k k * fluxPotential f F ω (u k)) := by
    have h1 : ∑ i : Fin N, ∑ k : Fin N, Q i k * fluxPotential f F ω (u i) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      calc
        ∑ k : Fin N, Q i k * fluxPotential f F ω (u i)
          = (mW i * fluxPotential f F ω (u i)) * ∑ k : Fin N, D i k := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [hQ_apply]; ring
        _ = 0 := by rw [hDrow i, mul_zero]
    have h2 : ∑ i : Fin N, ∑ k : Fin N, Q i k * fluxPotential f F ω (u k) =
        ∑ k : Fin N, E k k * fluxPotential f F ω (u k) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsub : ∑ i : Fin N, Q i k * fluxPotential f F ω (u k) =
          (∑ i : Fin N, E i k * fluxPotential f F ω (u k)) -
            ∑ i : Fin N, Q k i * fluxPotential f F ω (u k) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hQSBP i k]; ring
      have hQki : ∑ i : Fin N, Q k i * fluxPotential f F ω (u k) = 0 := by
        calc
          ∑ i : Fin N, Q k i * fluxPotential f F ω (u k)
            = (mW k * fluxPotential f F ω (u k)) * ∑ i : Fin N, D k i := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ ↦ by rw [hQ_apply]; ring
          _ = 0 := by rw [hDrow k, mul_zero]
      rw [hsub, hQki, sub_zero,
        Finset.sum_eq_single k (fun i _ hik ↦ by rw [hEdiag i k hik, zero_mul])
          (fun h ↦ absurd (Finset.mem_univ k) h)]
    have hexp : ∀ i k : Fin N,
        Q i k * (fluxPotential f F ω (u i) - fluxPotential f F ω (u k)) =
          Q i k * fluxPotential f F ω (u i) - Q i k * fluxPotential f F ω (u k) :=
      fun _ _ ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, h1, zero_sub, h2]
  rw [hdecomp, hconsPart, halphaPart, h1alphaPart]
  linarith

/-- Total multidimensional Cartesian volume entropy contraction identity for any
`IsMultidimSBPOperator` with diagonal mass matrix `M = diag(mW)` and diagonal boundary matrices
`Rᵀ B N_op j R`. -/
theorem sbpCartesianVol_entropy_eq {p : ℕ} {Y : Set (Fin n → ℝ)} (α : ℝ)
    {D : Fin d → Matrix (Fin N) (Fin N) ℝ} {mW : Fin N → ℝ}
    {R : Matrix (Fin Nb) (Fin N) ℝ} {B : Matrix (Fin Nb) (Fin Nb) ℝ}
    {N_op : Fin d → Matrix (Fin Nb) (Fin Nb) ℝ} {nodes : Fin N → Fin d → ℝ}
    (hSBP : IsMultidimSBPOperator p D (Matrix.diagonal mW) R B N_op nodes)
    (hEdiag : ∀ (j : Fin d) (i k : Fin N), i ≠ k → (Rᵀ * B * N_op j * R) i k = 0)
    {ω : (Fin n → ℝ) → (Fin n → ℝ)}
    {f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)} {F : Fin d → (Fin n → ℝ) → ℝ}
    {H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)}
    {fVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (hfcons : ∀ j : Fin d, IsConsistentFlux Y (f j) (fVol j))
    (hfsym : ∀ j : Fin d, IsSymmetricFlux Y (fVol j))
    (hHsym : ∀ j : Fin d, IsSymmetricFlux Y (HVol j))
    (hEC : IsMultidimNCConvexEntropyConservative Y α ω f F H g fVol HVol)
    {u : Fin N → Fin n → ℝ} (hu : ∀ i : Fin N, u i ∈ Y) :
    ∑ i : Fin N, mW i * (ω (u i) ⬝ᵥ sbpCartesianVol α D fVol H HVol g u i) =
      ∑ j : Fin d,
        (-(∑ k : Fin N, (Rᵀ * B * N_op j * R) k k * fluxPotential (f j) (F j) ω (u k)) +
          ∑ k : Fin N, (Rᵀ * B * N_op j * R) k k * (ω (u k) ⬝ᵥ f j (u k))) := by
  simp_rw [sbpCartesianVol_apply, dotProduct_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦
    sbpCartesianVolDir_entropy_eq α (hSBP.sbp_eq j) (hEdiag j) (hSBP.row_sum_eq_zero j)
      (hfcons j) (hfsym j) (hHsym j) (hEC j) hu

/-- Total outward boundary numerical entropy flux `1ᵀ Rᵀ B F^{num}` across the boundary nodes
of a Cartesian SBP element. -/
@[expose] noncomputable def sbpCartesianEntropyFlux (α : ℝ) (bndNode : Fin Nb → Fin N)
    (bW : Fin Nb → ℝ) (nBnd : Fin d → Fin Nb → ℝ)
    (ω : (Fin n → ℝ) → (Fin n → ℝ))
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)) (F : Fin d → (Fin n → ℝ) → ℝ)
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) : ℝ :=
  ∑ b : Fin Nb, bW b * ∑ j : Fin d, nBnd j b *
    ncConvexNumericalEntropyFlux α ω (f j) (F j) (H j) (g j) (fNum j) (HNum j)
      (orientedLeft (nBnd j b) (u (bndNode b)) (uExt b))
      (orientedRight (nBnd j b) (u (bndNode b)) (uExt b))

theorem sbpCartesianEntropyFlux_def (α : ℝ) (bndNode : Fin Nb → Fin N)
    (bW : Fin Nb → ℝ) (nBnd : Fin d → Fin Nb → ℝ)
    (ω : (Fin n → ℝ) → (Fin n → ℝ))
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)) (F : Fin d → (Fin n → ℝ) → ℝ)
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) :
    sbpCartesianEntropyFlux α bndNode bW nBnd ω f F H g fNum HNum u uExt =
      ∑ b : Fin Nb, bW b * ∑ j : Fin d, nBnd j b *
        ncConvexNumericalEntropyFlux α ω (f j) (F j) (H j) (g j) (fNum j) (HNum j)
          (orientedLeft (nBnd j b) (u (bndNode b)) (uExt b))
          (orientedRight (nBnd j b) (u (bndNode b)) (uExt b)) := rfl

/-- Exact element-level semi-discrete entropy balance for the Cartesian SBP scheme:
`ω · M ∂_t u + 1ᵀ Rᵀ B F^{num}` equals the weighted boundary sum of Tadmor two-point residuals. -/
theorem sbpCartesian_entropy_balance_eq {p : ℕ} {Y : Set (Fin n → ℝ)} (α : ℝ)
    {D : Fin d → Matrix (Fin N) (Fin N) ℝ} {mW : Fin N → ℝ}
    {bndNode : Fin Nb → Fin N} {bW : Fin Nb → ℝ} {nBnd : Fin d → Fin Nb → ℝ}
    {nodes : Fin N → Fin d → ℝ}
    (hmW : ∀ i : Fin N, mW i ≠ 0)
    (hSBP : IsMultidimSBPOperator p D (Matrix.diagonal mW) (nodalBoundaryMatrix bndNode)
      (Matrix.diagonal bW) (fun j ↦ Matrix.diagonal (nBnd j)) nodes)
    {ω : (Fin n → ℝ) → (Fin n → ℝ)}
    {f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)} {F : Fin d → (Fin n → ℝ) → ℝ}
    {H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)}
    {fVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    {HVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (hfcons : ∀ j : Fin d, IsConsistentFlux Y (f j) (fVol j))
    (hfsym : ∀ j : Fin d, IsSymmetricFlux Y (fVol j))
    (hHsym : ∀ j : Fin d, IsSymmetricFlux Y (HVol j))
    (hVolEC : IsMultidimNCConvexEntropyConservative Y α ω f F H g fVol HVol)
    {u : Fin N → Fin n → ℝ} (uExt : Fin Nb → Fin n → ℝ)
    (hu : ∀ i : Fin N, u i ∈ Y) :
    (∑ i : Fin N, mW i *
        (ω (u i) ⬝ᵥ sbpCartesianRHS α D mW bndNode bW nBnd f fVol fNum H HVol HNum g u uExt i)) +
      sbpCartesianEntropyFlux α bndNode bW nBnd ω f F H g fNum HNum u uExt =
      ∑ b : Fin Nb, bW b * ∑ j : Fin d, (|nBnd j b| / 2) *
        (let uL := orientedLeft (nBnd j b) (u (bndNode b)) (uExt b)
         let uR := orientedRight (nBnd j b) (u (bndNode b)) (uExt b)
         vecJump (ω uL) (ω uR) ⬝ᵥ fNum j uL uR -
           α * (vecMean (ω uL) (ω uR) ⬝ᵥ (HNum j uL uR *ᵥ vecJump (g j uL) (g j uR))) -
           (1 - α) * (vecMean ((H j uL)ᵀ *ᵥ ω uL) ((H j uR)ᵀ *ᵥ ω uR) ⬝ᵥ
             vecJump (g j uL) (g j uR)) -
           scalarJump (fluxPotential (f j) (F j) ω uL) (fluxPotential (f j) (F j) ω uR)) := by
  have hvol := sbpCartesianVol_entropy_eq α hSBP
    (fun j _ _ hik ↦ nodalBoundaryMatrix_boundaryOp_offDiag bndNode bW (nBnd j) hik)
    hfcons hfsym hHsym hVolEC hu
  have hrhs :
      ∑ i : Fin N, mW i *
          (ω (u i) ⬝ᵥ sbpCartesianRHS α D mW bndNode bW nBnd f fVol fNum H HVol HNum g u uExt i) =
        -(∑ i : Fin N, mW i * (ω (u i) ⬝ᵥ sbpCartesianVol α D fVol H HVol g u i)) -
          ∑ i : Fin N, ω (u i) ⬝ᵥ
            sbpCartesianMassSurf α bndNode bW nBnd f fNum H HNum g u uExt i := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [sbpCartesianRHS_apply, sbpCartesianSurf_apply, dotProduct_sub, dotProduct_neg,
      dotProduct_smul, smul_eq_mul]
    have hmi : mW i * (mW i)⁻¹ = 1 := mul_inv_cancel₀ (hmW i)
    linear_combination -(ω (u i) ⬝ᵥ
      sbpCartesianMassSurf α bndNode bW nBnd f fNum H HNum g u uExt i) * hmi
  have hsurf :
      ∑ i : Fin N, ω (u i) ⬝ᵥ sbpCartesianMassSurf α bndNode bW nBnd f fNum H HNum g u uExt i =
        (∑ b : Fin Nb, bW b * ∑ j : Fin d,
            ω (u (bndNode b)) ⬝ᵥ
              sbpBoundaryFluxDir α (nBnd j b) (fNum j) (H j) (HNum j) (g j)
                (u (bndNode b)) (uExt b)) -
          ∑ j : Fin d, ∑ k : Fin N,
            ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal (nBnd j) *
              nodalBoundaryMatrix bndNode) k k * (ω (u k) ⬝ᵥ f j (u k)) := by
    simp only [sbpCartesianMassSurf_apply, dotProduct_sub, Finset.sum_sub_distrib]
    congr 1
    · simp_rw [dotProduct_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_eq_single (bndNode b)
        (fun i _ hi ↦ by simp [Ne.symm hi])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [dotProduct_smul, dotProduct_sum, smul_eq_mul]
    · simp_rw [dotProduct_sum, dotProduct_smul, smul_eq_mul]
      rw [Finset.sum_comm]
  have hpsi :
      ∑ j : Fin d, ∑ k : Fin N,
          ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal (nBnd j) *
            nodalBoundaryMatrix bndNode) k k * fluxPotential (f j) (F j) ω (u k) =
        ∑ b : Fin Nb, bW b * ∑ j : Fin d,
          nBnd j b * fluxPotential (f j) (F j) ω (u (bndNode b)) := by
    simp_rw [sum_nodalBoundaryOp_diag_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrhs, hvol, hsurf, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hcancel :
      -(-(∑ j : Fin d, ∑ k : Fin N,
            ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal (nBnd j) *
              nodalBoundaryMatrix bndNode) k k * fluxPotential (f j) (F j) ω (u k)) +
          ∑ j : Fin d, ∑ k : Fin N,
            ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal (nBnd j) *
              nodalBoundaryMatrix bndNode) k k * (ω (u k) ⬝ᵥ f j (u k))) -
        ((∑ b : Fin Nb, bW b * ∑ j : Fin d,
            ω (u (bndNode b)) ⬝ᵥ
              sbpBoundaryFluxDir α (nBnd j b) (fNum j) (H j) (HNum j) (g j)
                (u (bndNode b)) (uExt b)) -
          ∑ j : Fin d, ∑ k : Fin N,
            ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal (nBnd j) *
              nodalBoundaryMatrix bndNode) k k * (ω (u k) ⬝ᵥ f j (u k))) +
        sbpCartesianEntropyFlux α bndNode bW nBnd ω f F H g fNum HNum u uExt =
      (∑ b : Fin Nb, bW b * ∑ j : Fin d,
          nBnd j b * fluxPotential (f j) (F j) ω (u (bndNode b))) -
        (∑ b : Fin Nb, bW b * ∑ j : Fin d,
          ω (u (bndNode b)) ⬝ᵥ
            sbpBoundaryFluxDir α (nBnd j b) (fNum j) (H j) (HNum j) (g j)
              (u (bndNode b)) (uExt b)) +
        sbpCartesianEntropyFlux α bndNode bW nBnd ω f F H g fNum HNum u uExt := by
    rw [hpsi]; ring
  rw [hcancel, sbpCartesianEntropyFlux_def, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦
    sbpBoundary_node_entropy_residual_eq α (nBnd j b) ω (f j) (F j) (H j) (g j)
      (fNum j) (HNum j) (u (bndNode b)) (uExt b)

/-- Main Cartesian SBP entropy-stability theorem: for any multidimensional diagonal-norm SBP
operator with nodal boundary restriction `R`, nonnegative boundary weights `bW`, consistent
symmetric entropy-conservative volume fluxes `fVol`, `HVol`, and entropy-stable surface fluxes
`fNum`, `HNum`, the semi-discretization satisfies `ω · M ∂_t u ≤ -1ᵀ Rᵀ B F^{num}`. -/
theorem sbpCartesian_entropy_stable {p : ℕ} {Y : Set (Fin n → ℝ)} (α : ℝ)
    {D : Fin d → Matrix (Fin N) (Fin N) ℝ} {mW : Fin N → ℝ}
    {bndNode : Fin Nb → Fin N} {bW : Fin Nb → ℝ} {nBnd : Fin d → Fin Nb → ℝ}
    {nodes : Fin N → Fin d → ℝ}
    (hmW : ∀ i : Fin N, mW i ≠ 0) (hbW : ∀ b : Fin Nb, 0 ≤ bW b)
    (hSBP : IsMultidimSBPOperator p D (Matrix.diagonal mW) (nodalBoundaryMatrix bndNode)
      (Matrix.diagonal bW) (fun j ↦ Matrix.diagonal (nBnd j)) nodes)
    {ω : (Fin n → ℝ) → (Fin n → ℝ)}
    {f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)} {F : Fin d → (Fin n → ℝ) → ℝ}
    {H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)}
    {fVol fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HVol HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (hfcons : ∀ j : Fin d, IsConsistentFlux Y (f j) (fVol j))
    (hfsym : ∀ j : Fin d, IsSymmetricFlux Y (fVol j))
    (hHsym : ∀ j : Fin d, IsSymmetricFlux Y (HVol j))
    (hVolEC : IsMultidimNCConvexEntropyConservative Y α ω f F H g fVol HVol)
    (hSurfES : IsMultidimNCConvexEntropyStable Y α ω f F H g fNum HNum)
    {u : Fin N → Fin n → ℝ} {uExt : Fin Nb → Fin n → ℝ}
    (hu : ∀ i : Fin N, u i ∈ Y) (huExt : ∀ b : Fin Nb, uExt b ∈ Y) :
    ∑ i : Fin N, mW i *
        (ω (u i) ⬝ᵥ sbpCartesianRHS α D mW bndNode bW nBnd f fVol fNum H HVol HNum g u uExt i) ≤
      -sbpCartesianEntropyFlux α bndNode bW nBnd ω f F H g fNum HNum u uExt := by
  have hbal := sbpCartesian_entropy_balance_eq α hmW hSBP fNum HNum hfcons hfsym hHsym hVolEC
    uExt hu
  have hnonpos :
      ∑ b : Fin Nb, bW b * ∑ j : Fin d, (|nBnd j b| / 2) *
        (let uL := orientedLeft (nBnd j b) (u (bndNode b)) (uExt b)
         let uR := orientedRight (nBnd j b) (u (bndNode b)) (uExt b)
         vecJump (ω uL) (ω uR) ⬝ᵥ fNum j uL uR -
           α * (vecMean (ω uL) (ω uR) ⬝ᵥ (HNum j uL uR *ᵥ vecJump (g j uL) (g j uR))) -
           (1 - α) * (vecMean ((H j uL)ᵀ *ᵥ ω uL) ((H j uR)ᵀ *ᵥ ω uR) ⬝ᵥ
             vecJump (g j uL) (g j uR)) -
           scalarJump (fluxPotential (f j) (F j) ω uL) (fluxPotential (f j) (F j) ω uR)) ≤ 0 := by
    refine Finset.sum_nonpos fun b _ ↦ mul_nonpos_of_nonneg_of_nonpos (hbW b) ?_
    refine Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    exact sub_nonpos.mpr (hSurfES j
      (orientedLeft (nBnd j b) (u (bndNode b)) (uExt b))
      (orientedLeft_mem (hu (bndNode b)) (huExt b))
      (orientedRight (nBnd j b) (u (bndNode b)) (uExt b))
      (orientedRight_mem (hu (bndNode b)) (huExt b)))
  linarith

/-- Main Cartesian SBP entropy-conservation theorem: when the surface numerical fluxes `fNum`,
`HNum` are entropy-conservative, the semi-discretization satisfies the exact balance
`ω · M ∂_t u = -1ᵀ Rᵀ B F^{num}`. -/
theorem sbpCartesian_entropy_conservative {p : ℕ} {Y : Set (Fin n → ℝ)} (α : ℝ)
    {D : Fin d → Matrix (Fin N) (Fin N) ℝ} {mW : Fin N → ℝ}
    {bndNode : Fin Nb → Fin N} {bW : Fin Nb → ℝ} {nBnd : Fin d → Fin Nb → ℝ}
    {nodes : Fin N → Fin d → ℝ}
    (hmW : ∀ i : Fin N, mW i ≠ 0)
    (hSBP : IsMultidimSBPOperator p D (Matrix.diagonal mW) (nodalBoundaryMatrix bndNode)
      (Matrix.diagonal bW) (fun j ↦ Matrix.diagonal (nBnd j)) nodes)
    {ω : (Fin n → ℝ) → (Fin n → ℝ)}
    {f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)} {F : Fin d → (Fin n → ℝ) → ℝ}
    {H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)}
    {fVol fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HVol HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (hfcons : ∀ j : Fin d, IsConsistentFlux Y (f j) (fVol j))
    (hfsym : ∀ j : Fin d, IsSymmetricFlux Y (fVol j))
    (hHsym : ∀ j : Fin d, IsSymmetricFlux Y (HVol j))
    (hVolEC : IsMultidimNCConvexEntropyConservative Y α ω f F H g fVol HVol)
    (hSurfEC : IsMultidimNCConvexEntropyConservative Y α ω f F H g fNum HNum)
    {u : Fin N → Fin n → ℝ} {uExt : Fin Nb → Fin n → ℝ}
    (hu : ∀ i : Fin N, u i ∈ Y) (huExt : ∀ b : Fin Nb, uExt b ∈ Y) :
    ∑ i : Fin N, mW i *
        (ω (u i) ⬝ᵥ sbpCartesianRHS α D mW bndNode bW nBnd f fVol fNum H HVol HNum g u uExt i) =
      -sbpCartesianEntropyFlux α bndNode bW nBnd ω f F H g fNum HNum u uExt := by
  have hbal := sbpCartesian_entropy_balance_eq α hmW hSBP fNum HNum hfcons hfsym hHsym hVolEC
    uExt hu
  have hzero :
      ∑ b : Fin Nb, bW b * ∑ j : Fin d, (|nBnd j b| / 2) *
        (let uL := orientedLeft (nBnd j b) (u (bndNode b)) (uExt b)
         let uR := orientedRight (nBnd j b) (u (bndNode b)) (uExt b)
         vecJump (ω uL) (ω uR) ⬝ᵥ fNum j uL uR -
           α * (vecMean (ω uL) (ω uR) ⬝ᵥ (HNum j uL uR *ᵥ vecJump (g j uL) (g j uR))) -
           (1 - α) * (vecMean ((H j uL)ᵀ *ᵥ ω uL) ((H j uR)ᵀ *ᵥ ω uR) ⬝ᵥ
             vecJump (g j uL) (g j uR)) -
           scalarJump (fluxPotential (f j) (F j) ω uL) (fluxPotential (f j) (F j) ω uR)) = 0 := by
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [Finset.sum_eq_zero fun j _ ↦ ?_, mul_zero]
    rw [sub_eq_zero.mpr (hSurfEC j
      (orientedLeft (nBnd j b) (u (bndNode b)) (uExt b))
      (orientedLeft_mem (hu (bndNode b)) (huExt b))
      (orientedRight (nBnd j b) (u (bndNode b)) (uExt b))
      (orientedRight_mem (hu (bndNode b)) (huExt b))), mul_zero]
  linarith

end MultidimEntropy

/-! ### 4. Skew-Symmetric Modified Derivative Operator and GLL Witness -/

section ModifiedDiffAndWitness

variable {N n m : ℕ}

/-- Modified SBP derivative operator `D̃ = 2 D - M⁻¹ E` absorbing the boundary flux term
`-M⁻¹ Rᵀ B N^j R f^j` into the volume operator. -/
@[expose] noncomputable def sbpModifiedDiff (mW : Fin N → ℝ) (D E : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (2 : ℝ) • D - Matrix.diagonal (fun i ↦ (mW i)⁻¹) * E

theorem sbpModifiedDiff_def (mW : Fin N → ℝ) (D E : Matrix (Fin N) (Fin N) ℝ) :
    sbpModifiedDiff mW D E = (2 : ℝ) • D - Matrix.diagonal (fun i ↦ (mW i)⁻¹) * E := rfl

@[simp, grind =]
theorem sbpModifiedDiff_apply (mW : Fin N → ℝ) (D E : Matrix (Fin N) (Fin N) ℝ) (i k : Fin N) :
    sbpModifiedDiff mW D E i k = 2 * D i k - (mW i)⁻¹ * E i k := by
  simp [sbpModifiedDiff, Matrix.diagonal_mul]

/-- The mass-weighted modified derivative matrix `M * D̃ = M D - Dᵀ M` is skew-symmetric whenever
`M D + Dᵀ M = E` and `mW i ≠ 0` at every node. -/
theorem sbpModifiedDiff_skew {mW : Fin N → ℝ} {D E : Matrix (Fin N) (Fin N) ℝ}
    (hmW : ∀ i : Fin N, mW i ≠ 0)
    (hSBP : Matrix.diagonal mW * D + Dᵀ * Matrix.diagonal mW = E) :
    Matrix.diagonal mW * sbpModifiedDiff mW D E +
        (Matrix.diagonal mW * sbpModifiedDiff mW D E)ᵀ = 0 := by
  ext i k
  have hS := congr_fun (congr_fun hSBP i) k
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.zero_apply, sbpModifiedDiff_apply] at hS ⊢
  have hmi : mW i * (mW i)⁻¹ = 1 := mul_inv_cancel₀ (hmW i)
  have hmk : mW k * (mW k)⁻¹ = 1 := mul_inv_cancel₀ (hmW k)
  have hEsym : E k i = E i k := by
    have hS' := congr_fun (congr_fun hSBP k) i
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal] at hS'
    linarith
  calc
    mW i * (2 * D i k - (mW i)⁻¹ * E i k) + mW k * (2 * D k i - (mW k)⁻¹ * E k i)
      = 2 * (mW i * D i k + D k i * mW k) - (mW i * (mW i)⁻¹) * E i k -
          (mW k * (mW k)⁻¹) * E k i := by ring
    _ = 2 * E i k - 1 * E i k - 1 * E i k := by rw [hS, hmi, hmk, hEsym]
    _ = 0 := by ring

/-- Every diagonal entry of `sbpModifiedDiff mW D E` vanishes under the SBP identity whenever
`mW i ≠ 0`. -/
theorem sbpModifiedDiff_diag_zero {mW : Fin N → ℝ} {D E : Matrix (Fin N) (Fin N) ℝ}
    (hmW : ∀ i : Fin N, mW i ≠ 0)
    (hSBP : Matrix.diagonal mW * D + Dᵀ * Matrix.diagonal mW = E) (i : Fin N) :
    sbpModifiedDiff mW D E i i = 0 := by
  have h := congr_fun (congr_fun (sbpModifiedDiff_skew hmW hSBP) i) i
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.diagonal_mul,
    Matrix.zero_apply] at h
  have hprod : mW i * sbpModifiedDiff mW D E i i = 0 := by linarith
  exact (mul_eq_zero.mp hprod).resolve_left (hmW i)

/-- Absorbing `-M⁻¹ E f` into the directional volume term equals evaluating the conservative term
with `D̃ = sbpModifiedDiff mW D E` and the nonconservative terms with `(1 / 2) • D̃`, because the
diagonal boundary matrix `E` vanishes against the antisymmetric jumps `⟦g⟧`. -/
theorem sbpCartesianVolDir_sub_boundaryFlux_eq_modifiedDiff {Y : Set (Fin n → ℝ)} (α : ℝ)
    {mW : Fin N → ℝ} {D E : Matrix (Fin N) (Fin N) ℝ}
    (hEdiag : ∀ i k : Fin N, i ≠ k → E i k = 0)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {fVol : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {HVol : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {g : (Fin n → ℝ) → (Fin m → ℝ)}
    (hfcons : IsConsistentFlux Y f fVol)
    {u : Fin N → Fin n → ℝ} (hu : ∀ i : Fin N, u i ∈ Y) (i : Fin N) :
    sbpCartesianVolDir α D fVol H HVol g u i - ((mW i)⁻¹ * E i i) • f (u i) =
      (∑ k : Fin N, sbpModifiedDiff mW D E i k • fVol (u i) (u k)) +
        α • (∑ k : Fin N, ((1 / 2 : ℝ) * sbpModifiedDiff mW D E i k) •
          (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k)))) +
        (1 - α) • (∑ k : Fin N, ((1 / 2 : ℝ) * sbpModifiedDiff mW D E i k) •
          (H (u i) *ᵥ vecJump (g (u i)) (g (u k)))) := by
  ext c
  have hcons :
      (∑ k : Fin N, 2 * D i k * fVol (u i) (u k) c) - (mW i)⁻¹ * E i i * f (u i) c =
        ∑ k : Fin N, sbpModifiedDiff mW D E i k * fVol (u i) (u k) c := by
    have hdiag : ∑ k : Fin N, (mW i)⁻¹ * E i k * fVol (u i) (u k) c =
        (mW i)⁻¹ * E i i * f (u i) c := by
      rw [Finset.sum_eq_single i
          (fun k _ hki ↦ by rw [hEdiag i k (Ne.symm hki), mul_zero, zero_mul])
          (fun h ↦ absurd (Finset.mem_univ i) h), congr_fun (hfcons.apply (hu i)) c]
    rw [← hdiag, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sbpModifiedDiff_apply]; ring
  have hnc1 :
      ∑ k : Fin N, D i k * (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k))) c =
        ∑ k : Fin N, ((1 / 2 : ℝ) * sbpModifiedDiff mW D E i k) *
          (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k))) c := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sbpModifiedDiff_apply]
    by_cases hik : i = k
    · subst hik; simp
    · rw [hEdiag i k hik]; ring
  have hnc2 :
      ∑ k : Fin N, D i k * (H (u i) *ᵥ vecJump (g (u i)) (g (u k))) c =
        ∑ k : Fin N, ((1 / 2 : ℝ) * sbpModifiedDiff mW D E i k) *
          (H (u i) *ᵥ vecJump (g (u i)) (g (u k))) c := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sbpModifiedDiff_apply]
    by_cases hik : i = k
    · subst hik; simp
    · rw [hEdiag i k hik]; ring
  simp only [sbpCartesianVolDir_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]
  rw [hnc1, hnc2, ← hcons]
  ring

/-- Arbitrary-order (`P ≥ 1`) intended-domain non-vacuity witness for
`sbpCartesian_entropy_conservative`: on a 1D Gauss–Lobatto–Legendre (GLL) SBP element of degree
`P`, the coupled Burgers nonconservative system (`α = 2 / 3`, arithmetic-mean matrix flux) is
semi-discretely entropy-conservative for all nodal and exterior states. -/
theorem sbpCartesian_gll_coupledBurgers_entropy_conservative {P : ℕ} (hP : 1 ≤ P)
    (u : Fin (P + 1) → Fin 2 → ℝ) (uExt : Fin 2 → Fin 2 → ℝ) :
    let mW := NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P
    let bndNode : Fin 2 → Fin (P + 1) := ![⟨0, Nat.succ_pos P⟩, ⟨P, Nat.lt_succ_self P⟩]
    ∑ i : Fin (P + 1), mW i *
        ((fun v (_ : Fin 2) ↦ v 0 + v 1) (u i) ⬝ᵥ
          sbpCartesianRHS (2 / 3) (fun _ : Fin 1 ↦ gllDiffMatrix P) mW bndNode
            (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (![-1, 1] : Fin 2 → ℝ))
            (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
            (fun _ v ↦ Matrix.diagonal v)
            (fun _ ↦ arithmeticMeanFlux fun v ↦ Matrix.diagonal v)
            (fun _ ↦ arithmeticMeanFlux fun v ↦ Matrix.diagonal v)
            (fun _ v _ ↦ v 0 + v 1) u uExt i) =
      -sbpCartesianEntropyFlux (2 / 3) bndNode (fun _ : Fin 2 ↦ (1 : ℝ))
        (fun _ : Fin 1 ↦ (![-1, 1] : Fin 2 → ℝ)) (fun v _ ↦ v 0 + v 1)
        (fun _ _ ↦ 0) (fun _ v ↦ (v 0 + v 1) ^ 3 / 3)
        (fun _ v ↦ Matrix.diagonal v) (fun _ v _ ↦ v 0 + v 1)
        (fun _ _ _ ↦ 0) (fun _ ↦ arithmeticMeanFlux fun v ↦ Matrix.diagonal v) u uExt := by
  dsimp only
  have hSBP0 := isMultidimSBPOperator_gll hP
  have hR : boundaryRestriction (P + 1) =
      nodalBoundaryMatrix (N := P + 1) (Nb := 2) ![⟨0, Nat.succ_pos P⟩, ⟨P, Nat.lt_succ_self P⟩] :=
    boundaryRestriction_eq_nodalBoundaryMatrix (Nat.succ_pos P)
  have hB : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  have hNop : (fun _ : Fin 1 ↦ boundaryMatrix) =
      (fun _ : Fin 1 ↦ Matrix.diagonal (![-1, 1] : Fin 2 → ℝ)) := by
    funext _; exact boundaryMatrix_def
  rw [hR, hB, hNop] at hSBP0
  exact sbpCartesian_entropy_conservative (2 / 3)
    (fun i ↦ (NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights_pos hP i).ne')
    hSBP0 (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    (fun _ ↦ isSymmetricFlux_arithmeticMeanFlux Set.univ _)
    (fun _ ↦ coupledBurgers_isNCConvexEntropyConservative)
    (fun _ ↦ coupledBurgers_isNCConvexEntropyConservative)
    (fun _ ↦ trivial) (fun _ ↦ trivial)

end ModifiedDiffAndWitness

end Papers.arxiv_2603_18978
