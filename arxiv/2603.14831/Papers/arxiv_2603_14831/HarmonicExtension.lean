module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Bosca, Robert Ghrist, "Neural
   Networks as Local-to-Global Computations", arXiv:2603.14831,
   https://arxiv.org/abs/2603.14831v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Cellular.SheafDiffusion
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2603_14831.Defs
public import TauCeti.LinearAlgebra.Matrix.LDU

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Unitriangular Factorization, Schur Complement, and Forward-Pass Harmonic Extension

Formalizes Section 3.2 of `arXiv:2603.14831`: continuous `[0,1]^K` gate-parameterized neural
cellular sheaves, block lower-unitriangular factorization (`det = 1`) of the full and reduced
restricted coboundary operators, positive definiteness of the restricted Laplacians, the output
Schur-complement reduction, and identification of the frozen forward pass with the unique
subspace-harmonic extension (and self-consistent global section of `stateNeuralSheaf`).

## Main declarations

- `Papers.arxiv_2603_14831.castEuclid`: dimension-cast isomorphism on
  `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2603_14831.GatePattern`, `IsGateInIcc`, `boolToGatePattern`,
  `gateDiagMatrix`, `gateLinear`, `gateNeuralSheaf`: continuous `[0,1]^K` gate-parameterized
  neural cellular sheaves generalizing `neuralSheaf`.
- `Papers.arxiv_2603_14831.fullGateCoboundary`, `fullGateCoboundaryMatrix`,
  `fullGateCoboundaryMatrix_blockUnitriangular`, `det_fullGateCoboundaryMatrix`,
  `fullRestrictedLaplacianMatrix`, `posDef_fullRestrictedLaplacianMatrix`,
  `subspaceRelativeCohomologyZero_gateNeuralSheaf`, `subspaceRelativeCohomologyZero_neuralSheaf`:
  unitriangular factorization, unit determinant, positive definiteness, and `H⁰(G, Ωᗮ; F_s) = 0`.
- `Papers.arxiv_2603_14831.redGateCoboundary`, `redGateCoboundaryMatrix`,
  `redRestrictedLaplacianMatrix`, `fullRestrictedLaplacianMatrix_schur_complement`,
  `det_redGateCoboundaryMatrix`, `det_redRestrictedLaplacianMatrix`,
  `posDef_redRestrictedLaplacianMatrix`: reduced coboundary and output Schur complement.
- `Papers.arxiv_2603_14831.ReLUNetwork.frozenForwardFreeCoords`,
  `isSubspaceHarmonicExtension_frozenForwardFreeCoords`, `tendsto_restrictedFlow_frozenForward`,
  `embedState_mem_stateNeuralSheaf_globalSections_iff`,
  `frozenForwardFreeCoords_update_eq_of_preAct_eq_zero`: forward-pass harmonic extension and
  zero-preactivation invariance.

## Source correspondence

- `main.tex` (`arXiv:2603.14831`):
  - `\label{lemma:det1}`: `fullGateCoboundaryMatrix_blockUnitriangular`,
    `det_fullGateCoboundaryMatrix`, `det_fullRestrictedLaplacianMatrix`,
    `posDef_fullRestrictedLaplacianMatrix`, `subspaceRelativeCohomologyZero_neuralSheaf`.
  - `\label{rem:reduced-system}`: `redGateCoboundary`, `redRestrictedLaplacianMatrix`,
    `fullRestrictedLaplacianMatrix_schur_complement`, `det_redRestrictedLaplacianMatrix`,
    `posDef_redRestrictedLaplacianMatrix`.
  - `\label{prop:forward-pass}`, `\label{rem:zero-preactivation}`:
    `ReLUNetwork.frozenForwardFreeCoords`,
    `isSubspaceHarmonicExtension_frozenForwardFreeCoords`, `tendsto_restrictedFlow_frozenForward`,
    `embedState_mem_stateNeuralSheaf_globalSections_iff`,
    `frozenForwardFreeCoords_update_eq_of_preAct_eq_zero`.

## Formalization Notes

None.
-/

public section

open CellularSheaf Filter Matrix OrderDual Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2603_14831

private lemma sum_neuralEdge' {k : ℕ} {M : Type*} [AddCommMonoid M] (f : NeuralEdge k → M) :
    ∑ e : NeuralEdge k, f e =
      (∑ ℓ : Fin (k + 1), f (.ew ℓ)) + (∑ ℓ : Fin k, f (.ea ℓ)) + f .ey := by
  let e : NeuralEdge k ≃ Fin (k + 1) ⊕ Fin k ⊕ Unit :=
    { toFun := fun | .ew ℓ => .inl ℓ | .ea ℓ => .inr (.inl ℓ) | .ey => .inr (.inr ())
      invFun := fun | .inl ℓ => .ew ℓ | .inr (.inl ℓ) => .ea ℓ | .inr (.inr ()) => .ey
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun s ↦ by rcases s with ℓ | ℓ | ⟨⟩ <;> rfl }
  rw [Fintype.sum_equiv e f (fun s ↦ f (e.symm s)) (fun x ↦ congrArg f (e.left_inv x).symm)]
  simp [e, add_assoc]

private lemma sum_reducedEdge' {k : ℕ} {M : Type*} [AddCommMonoid M] (f : ReducedEdge k → M) :
    ∑ e : ReducedEdge k, f e = (∑ ℓ : Fin (k + 1), f (.rw ℓ)) + ∑ ℓ : Fin k, f (.ra ℓ) := by
  let e : ReducedEdge k ≃ Fin (k + 1) ⊕ Fin k :=
    { toFun := fun | .rw ℓ => .inl ℓ | .ra ℓ => .inr ℓ
      invFun := fun | .inl ℓ => .rw ℓ | .inr ℓ => .ra ℓ
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun s ↦ by rcases s with ℓ | ℓ <;> rfl }
  rw [Fintype.sum_equiv e f (fun s ↦ f (e.symm s)) (fun x ↦ congrArg f (e.left_inv x).symm)]
  simp [e]

private lemma reducedFreeSubspace_mem_eq_include {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : reducedFreeSubspace widths) :
    (x : ZeroCochain (vertexStalk widths)) =
      reducedFreeInclude widths (extractReducedFreeCoords widths (x : ZeroCochain _)) := by
  have hx := (mem_reducedFreeSubspace_iff (x : ZeroCochain (vertexStalk widths))).mp x.2
  ext v : 1; cases v with
  | vx => rw [hx.1, reducedFreeInclude_vx]
  | vz ℓ => rw [reducedFreeInclude_vz, extractReducedFreeCoords_rw]
  | va ℓ =>
      rw [reducedFreeInclude_va]; refine PiLp.ext fun | .inl _ => ?_ | .inr j => ?_
      · rw [extVec_inl, extractReducedFreeCoords_ra, projFirstLinear_apply]
      · rw [hx.2.1 ℓ j, extVec_inr, PiLp.zero_apply]
  | vy => rw [hx.2.2, reducedFreeInclude_vy]

private lemma freeSubspace_mem_eq_include {k : ℕ} {widths : Fin (k + 2) → ℕ}
    {x : ZeroCochain (vertexStalk widths)} (hx : x ∈ freeSubspace widths) :
    x = freeInclude widths (extractFreeCoords widths x) := by
  rw [mem_freeSubspace_iff] at hx; ext v : 1; cases v with
  | vx => rw [hx.1, freeInclude_vx]
  | vz ℓ => rw [freeInclude_vz, extractFreeCoords_ew]
  | va ℓ =>
      rw [freeInclude_va]; refine PiLp.ext fun | .inl _ => ?_ | .inr j => ?_
      · rw [extVec_inl, extractFreeCoords_ea, projFirstLinear_apply]
      · rw [hx.2 ℓ j, extVec_inr, PiLp.zero_apply]
  | vy => rw [freeInclude_vy, extractFreeCoords_ey]

private lemma toEuclideanLin_symm_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (r : κ) (c : ι) :
    (Matrix.toEuclideanLin.symm f) r c = (f (EuclideanSpace.single c (1 : ℝ))).ofLp r := by
  have h := congrArg (fun v : EuclideanSpace ℝ κ ↦ v.ofLp r)
    (congrFun (congrArg DFunLike.coe (Matrix.toEuclideanLin.apply_symm_apply f))
      (EuclideanSpace.single c (1 : ℝ)))
  rw [← h, Matrix.toLpLin_apply]; simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]

/-- Reindex a `EuclideanSpace ℝ (Fin m)` along an equality `m = n`. -/
noncomputable def castEuclid {m n : ℕ} (h : m = n) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ v.ofLp (Fin.cast h.symm i))

theorem castEuclid_def {m n : ℕ} (h : m = n) (v : EuclideanSpace ℝ (Fin m)) :
    castEuclid h v = WithLp.toLp 2 (fun i ↦ v.ofLp (Fin.cast h.symm i)) := by rfl

@[simp] theorem castEuclid_ofLp {m n : ℕ} (h : m = n) (v : EuclideanSpace ℝ (Fin m))
    (i : Fin n) : (castEuclid h v).ofLp i = v.ofLp (Fin.cast h.symm i) := by rfl
@[simp] theorem castEuclid_rfl {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    castEuclid rfl v = v := by ext i; simp
@[simp] theorem castEuclid_sub {m n : ℕ} (h : m = n) (u v : EuclideanSpace ℝ (Fin m)) :
    castEuclid h (u - v) = castEuclid h u - castEuclid h v := by ext i; simp
@[simp] theorem castEuclid_add {m n : ℕ} (h : m = n) (u v : EuclideanSpace ℝ (Fin m)) :
    castEuclid h (u + v) = castEuclid h u + castEuclid h v := by ext i; simp
@[simp] theorem castEuclid_smul {m n : ℕ} (h : m = n) (r : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    castEuclid h (r • v) = r • castEuclid h v := by ext i; simp
@[simp] theorem castEuclid_zero {m n : ℕ} (h : m = n) :
    castEuclid h (0 : EuclideanSpace ℝ (Fin m)) = 0 := by ext i; simp

/-! ## 1. Continuous Gate Matrices and Gate-Parameterized Neural Sheaf -/

section GateParameterizedSheaf

/-- Continuous gate vector `s ∈ ℝ^K` across all `k` hidden layers `1 .. k`. -/
abbrev GatePattern {k : ℕ} (widths : Fin (k + 2) → ℕ) : Type :=
  ∀ ℓ : Fin k, Fin (widths ℓ.castSucc.succ) → ℝ

/-- Membership of a gate pattern `s` in the unit hypercube `[0, 1]^K`. -/
def IsGateInIcc {k : ℕ} {widths : Fin (k + 2) → ℕ} (s : GatePattern widths) : Prop :=
  ∀ (ℓ : Fin k) (j : Fin (widths ℓ.castSucc.succ)), s ℓ j ∈ Set.Icc (0 : ℝ) 1

theorem isGateInIcc_def {k : ℕ} {widths : Fin (k + 2) → ℕ} (s : GatePattern widths) :
    IsGateInIcc s ↔ ∀ (ℓ : Fin k) (j : Fin (widths ℓ.castSucc.succ)), s ℓ j ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- Embed a Boolean activation pattern `σ` as a `{0, 1}` corner of `GatePattern widths`. -/
def boolToGatePattern {k : ℕ} {widths : Fin (k + 2) → ℕ} (σ : ActPattern widths) :
    GatePattern widths := fun ℓ j ↦ if σ ℓ j then 1 else 0

@[simp, grind =] theorem boolToGatePattern_apply {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (σ : ActPattern widths) (ℓ : Fin k) (j : Fin (widths ℓ.castSucc.succ)) :
    boolToGatePattern σ ℓ j = if σ ℓ j then 1 else 0 := by rfl

theorem isGateInIcc_boolToGatePattern {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (σ : ActPattern widths) : IsGateInIcc (boolToGatePattern σ) := fun ℓ j ↦ by
  cases h : σ ℓ j <;> simp [h]

/-- Diagonal gate matrix `diag(s)` for `s : Fin m → ℝ`. -/
noncomputable def gateDiagMatrix {m : ℕ} (s : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal s

theorem gateDiagMatrix_def {m : ℕ} (s : Fin m → ℝ) : gateDiagMatrix s = Matrix.diagonal s := by rfl

@[simp] theorem gateDiagMatrix_transpose {m : ℕ} (s : Fin m → ℝ) :
    (gateDiagMatrix s)ᵀ = gateDiagMatrix s := by rw [gateDiagMatrix_def, Matrix.diagonal_transpose]

@[simp] theorem gateDiagMatrix_boolToGatePattern {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (σ : ActPattern widths) (ℓ : Fin k) :
    gateDiagMatrix (boolToGatePattern σ ℓ) = reluDiagMatrix (σ ℓ) := by
  rw [gateDiagMatrix_def, reluDiagMatrix_def]; rfl

/-- Linear gate operator `diag(s) : ℝ^m → ℝ^m` on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def gateLinear {m : ℕ} (s : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
  toEuclideanLinear (gateDiagMatrix s)

theorem gateLinear_def {m : ℕ} (s : Fin m → ℝ) :
    gateLinear s = toEuclideanLinear (gateDiagMatrix s) := by rfl

@[simp, grind =] theorem gateLinear_apply {m : ℕ} (s : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (gateLinear s z).ofLp i = s i * z.ofLp i := by
  rw [gateLinear_def, toEuclideanLinear_apply, gateDiagMatrix_def, Matrix.mulVec_diagonal]

@[simp] theorem gateLinear_adjoint {m : ℕ} (s : Fin m → ℝ) :
    (gateLinear s).toContinuousLinearMap.adjoint = (gateLinear s).toContinuousLinearMap := by
  rw [gateLinear_def, toEuclideanLinear_adjoint, gateDiagMatrix_transpose]

@[simp] theorem gateLinear_boolToGatePattern {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (σ : ActPattern widths) (ℓ : Fin k) :
    gateLinear (boolToGatePattern σ ℓ) = reluLinear (σ ℓ) := by
  ext z i; cases h : σ ℓ i <;> simp [h]

/-- Gate-parameterized neural cellular sheaf `F_s` with `gateLinear (s ℓ)` on `.ea ℓ`. -/
noncomputable def gateNeuralSheaf {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths)
    (φOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1))))) :
    Sheaf (neuralGraph k) (vertexStalk N.widths) (edgeStalk N.widths) where
  srcMap
    | .ew ℓ =>
        Fin.cases (motive := fun ℓ : Fin (k + 1) ↦
          vertexStalk N.widths ((neuralGraph k).src (.ew ℓ)) →ₗ[ℝ] edgeStalk N.widths (.ew ℓ))
          (extWeightLinear (N.weights 0) (N.biases 0))
          (fun j ↦ extWeightLinear (N.weights j.succ) (N.biases j.succ)) ℓ
    | .ea ℓ => gateLinear (s ℓ)
    | .ey => φOut
  tgtMap | .ew _ => LinearMap.id | .ea _ => projFirstLinear | .ey => LinearMap.id

section GateSheafSimp
variable {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths)
variable (φOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →ₗ[ℝ]
  EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))

@[simp] theorem gateNeuralSheaf_ew_zero_srcMap :
    (gateNeuralSheaf N s φOut).srcMap (.ew 0) =
      extWeightLinear (N.weights 0) (N.biases 0) := by rfl
@[simp] theorem gateNeuralSheaf_ew_succ_srcMap (j : Fin k) :
    (gateNeuralSheaf N s φOut).srcMap (.ew j.succ) =
      extWeightLinear (N.weights j.succ) (N.biases j.succ) := by rfl
@[simp] theorem gateNeuralSheaf_ew_tgtMap (ℓ : Fin (k + 1)) :
    (gateNeuralSheaf N s φOut).tgtMap (.ew ℓ) = LinearMap.id := by rfl
@[simp] theorem gateNeuralSheaf_ea_srcMap (ℓ : Fin k) :
    (gateNeuralSheaf N s φOut).srcMap (.ea ℓ) = gateLinear (s ℓ) := by rfl
@[simp] theorem gateNeuralSheaf_ea_tgtMap (ℓ : Fin k) :
    (gateNeuralSheaf N s φOut).tgtMap (.ea ℓ) = projFirstLinear := by rfl
@[simp] theorem gateNeuralSheaf_ey_srcMap : (gateNeuralSheaf N s φOut).srcMap .ey = φOut := by rfl
@[simp] theorem gateNeuralSheaf_ey_tgtMap :
    (gateNeuralSheaf N s φOut).tgtMap .ey = LinearMap.id := by rfl

@[simp] theorem gateNeuralSheaf_boolToGatePattern (σ : ActPattern N.widths) :
    gateNeuralSheaf N (boolToGatePattern σ) φOut = neuralSheaf N σ φOut := by
  refine Sheaf.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_)
  · cases e with
    | ew ℓ => induction ℓ using Fin.cases with
      | zero => rw [gateNeuralSheaf_ew_zero_srcMap, neuralSheaf_ew_zero_srcMap]
      | succ j => rw [gateNeuralSheaf_ew_succ_srcMap, neuralSheaf_ew_succ_srcMap]
    | ea ℓ => rw [gateNeuralSheaf_ea_srcMap, neuralSheaf_ea_srcMap, gateLinear_boolToGatePattern]
    | ey => rw [gateNeuralSheaf_ey_srcMap, neuralSheaf_ey_srcMap]
  · cases e with
    | ew ℓ => rw [gateNeuralSheaf_ew_tgtMap, neuralSheaf_ew_tgtMap]
    | ea ℓ => rw [gateNeuralSheaf_ea_tgtMap, neuralSheaf_ea_tgtMap]
    | ey => rw [gateNeuralSheaf_ey_tgtMap, neuralSheaf_ey_tgtMap]

theorem coboundary_gateNeuralSheaf_ew_zero (x : ZeroCochain (vertexStalk N.widths)) :
    ((gateNeuralSheaf N s φOut).coboundary x) (.ew 0) =
      x (.vz 0) - extWeightLinear (N.weights 0) (N.biases 0) (x .vx) := by
  rw [Sheaf.coboundary_apply]; rfl
theorem coboundary_gateNeuralSheaf_ew_succ (x : ZeroCochain (vertexStalk N.widths)) (j : Fin k) :
    ((gateNeuralSheaf N s φOut).coboundary x) (.ew j.succ) =
      x (.vz j.succ) - extWeightLinear (N.weights j.succ) (N.biases j.succ) (x (.va j)) := by
  rw [Sheaf.coboundary_apply]; rfl
theorem coboundary_gateNeuralSheaf_ea (x : ZeroCochain (vertexStalk N.widths)) (ℓ : Fin k) :
    ((gateNeuralSheaf N s φOut).coboundary x) (.ea ℓ) =
      projFirstLinear (x (.va ℓ)) - gateLinear (s ℓ) (x (.vz ℓ.castSucc)) := by
  rw [Sheaf.coboundary_apply]; rfl
theorem coboundary_gateNeuralSheaf_ey (x : ZeroCochain (vertexStalk N.widths)) :
    ((gateNeuralSheaf N s φOut).coboundary x) .ey = x .vy - φOut (x (.vz (Fin.last k))) := by
  rw [Sheaf.coboundary_apply]; rfl

theorem coboundary_gateNeuralSheaf_embedState_ew_zero
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ω : FreeCoords N.widths) :
    ((gateNeuralSheaf N s φOut).coboundary (embedState N.widths xIn ω)) (.ew 0) =
      ω (.ew 0) - (WithLp.toLp 2 (N.weights 0 *ᵥ xIn.ofLp) + N.biases 0) := by
  rw [coboundary_gateNeuralSheaf_ew_zero, embedState_vz]
  exact congrArg (ω (.ew 0) - ·) ((congrArg (extWeightLinear (N.weights 0) (N.biases 0))
    (embedState_vx N.widths xIn ω)).trans (extWeightLinear_extVec_ones _ _ xIn))
theorem coboundary_gateNeuralSheaf_embedState_ew_succ
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ω : FreeCoords N.widths) (j : Fin k) :
    ((gateNeuralSheaf N s φOut).coboundary (embedState N.widths xIn ω)) (.ew j.succ) =
      ω (.ew j.succ) -
        (WithLp.toLp 2 (N.weights j.succ *ᵥ (ω (.ea j)).ofLp) + N.biases j.succ) := by
  rw [coboundary_gateNeuralSheaf_ew_succ, embedState_vz, embedState_va, extWeightLinear_extVec_ones]
theorem coboundary_gateNeuralSheaf_embedState_ea
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ω : FreeCoords N.widths) (ℓ : Fin k) :
    ((gateNeuralSheaf N s φOut).coboundary (embedState N.widths xIn ω)) (.ea ℓ) =
      ω (.ea ℓ) - gateLinear (s ℓ) (ω (.ew ℓ.castSucc)) := by
  rw [coboundary_gateNeuralSheaf_ea, embedState_va, embedState_vz, projFirstLinear_extVec]
theorem coboundary_gateNeuralSheaf_embedState_ey
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ω : FreeCoords N.widths) :
    ((gateNeuralSheaf N s φOut).coboundary (embedState N.widths xIn ω)) .ey =
      ω .ey - φOut (ω (.ew (Fin.last k))) := by
  rw [coboundary_gateNeuralSheaf_ey, embedState_vy, embedState_vz]

end GateSheafSimp
end GateParameterizedSheaf

/-! ## 2. Lemma 3.2 (`lemma:det1`): Unitriangular Factorization of Full Coboundary -/

section FullCoboundaryAndDet1

/-- Path block order along edges `ew 0, ea 0, ew 1, ..., ew k, ey`. -/
def NeuralEdge.edgeOrder {k : ℕ} : NeuralEdge k → ℕ
  | .ew ℓ => 2 * ℓ.val | .ea ℓ => 2 * ℓ.val + 1 | .ey => 2 * k + 2

@[simp] theorem NeuralEdge.edgeOrder_ew {k : ℕ} (ℓ : Fin (k + 1)) :
    (NeuralEdge.ew ℓ).edgeOrder = 2 * ℓ.val := by rfl
@[simp] theorem NeuralEdge.edgeOrder_ea {k : ℕ} (ℓ : Fin k) :
    (NeuralEdge.ea ℓ).edgeOrder = 2 * ℓ.val + 1 := by rfl
@[simp] theorem NeuralEdge.edgeOrder_ey {k : ℕ} :
    (NeuralEdge.ey (k := k)).edgeOrder = 2 * k + 2 := by rfl

/-- Flattened index type `Σ e : NeuralEdge k, EdgeStalkIdx widths e` for `FreeCoords`. -/
abbrev FullEdgeIdx {k : ℕ} (widths : Fin (k + 2) → ℕ) : Type :=
  Σ e : NeuralEdge k, EdgeStalkIdx widths e

/-- Block key assigning each flattened edge coordinate its path block rank. -/
def fullBlockKey {k : ℕ} {widths : Fin (k + 2) → ℕ} (i : FullEdgeIdx widths) : ℕ := i.1.edgeOrder

@[simp] theorem fullBlockKey_apply {k : ℕ} {widths : Fin (k + 2) → ℕ} (i : FullEdgeIdx widths) :
    fullBlockKey i = i.1.edgeOrder := by rfl

/-- Linear isometric equivalence identifying `FreeCoords widths` with Euclidean space on
`FullEdgeIdx widths`. -/
noncomputable def freeCoordsToEuclidean {k : ℕ} (widths : Fin (k + 2) → ℕ) :
    FreeCoords widths ≃ₗᵢ[ℝ] EuclideanSpace ℝ (FullEdgeIdx widths) where
  toFun ω := WithLp.toLp 2 fun i ↦ (ω i.1).ofLp i.2
  invFun v := WithLp.toLp 2 fun e ↦ WithLp.toLp 2 fun j ↦ v.ofLp ⟨e, j⟩
  left_inv _ := by ext _ _; rfl
  right_inv _ := by ext ⟨_, _⟩; rfl
  map_add' _ _ := by ext ⟨_, _⟩; rfl
  map_smul' _ _ := by ext ⟨_, _⟩; rfl
  norm_map' ω := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [EuclideanSpace.norm_sq_eq, OneCochain.norm_sq_eq_sum, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun e _ ↦ (EuclideanSpace.norm_sq_eq (ω e)).symm)

@[simp] theorem freeCoordsToEuclidean_apply {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (ω : FreeCoords widths) (e : NeuralEdge k) (j : EdgeStalkIdx widths e) :
    (freeCoordsToEuclidean widths ω).ofLp ⟨e, j⟩ = (ω e).ofLp j := by rfl
@[simp] theorem freeCoordsToEuclidean_symm_apply {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (v : EuclideanSpace ℝ (FullEdgeIdx widths)) (e : NeuralEdge k) (j : EdgeStalkIdx widths e) :
    ((freeCoordsToEuclidean widths).symm v e).ofLp j = v.ofLp ⟨e, j⟩ := by rfl

private noncomputable def fullBasis {k : ℕ} {widths : Fin (k + 2) → ℕ} (e : NeuralEdge k)
    (i : EdgeStalkIdx widths e) : FreeCoords widths :=
  (freeCoordsToEuclidean widths).symm (EuclideanSpace.single ⟨e, i⟩ (1 : ℝ))

private lemma fullBasis_ne {k : ℕ} {widths : Fin (k + 2) → ℕ} {e₁ e₂ : NeuralEdge k}
    (hne : e₁ ≠ e₂) (i₂ : EdgeStalkIdx widths e₂) : fullBasis e₂ i₂ e₁ = 0 := by
  ext j; simp [fullBasis, EuclideanSpace.single, hne.symm]

private lemma fullBasis_same_ofLp {k : ℕ} {widths : Fin (k + 2) → ℕ} (e : NeuralEdge k)
    (j i : EdgeStalkIdx widths e) : (fullBasis e i e).ofLp j = if j = i then 1 else 0 := by
  simp [fullBasis, EuclideanSpace.single]

/-- Restricted coboundary operator `δ_Ω : FreeCoords N.widths →L[ℝ] FreeCoords N.widths` for
`gateNeuralSheaf N s LinearMap.id`. -/
noncomputable def fullGateCoboundary {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) : FreeCoords N.widths →L[ℝ] FreeCoords N.widths :=
  ((gateNeuralSheaf N s LinearMap.id).restrictedCoboundary (freeSubspace N.widths)).comp
    (freeCoordsEquiv N.widths).toContinuousLinearEquiv.toContinuousLinearMap

theorem fullGateCoboundary_def {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths) :
    fullGateCoboundary N s =
      ((gateNeuralSheaf N s LinearMap.id).restrictedCoboundary (freeSubspace N.widths)).comp
        (freeCoordsEquiv N.widths).toContinuousLinearEquiv.toContinuousLinearMap := by rfl

theorem fullGateCoboundary_apply {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths)
    (ω : FreeCoords N.widths) :
    fullGateCoboundary N s ω =
      (gateNeuralSheaf N s LinearMap.id).coboundary (freeInclude N.widths ω) := by
  rw [fullGateCoboundary_def, ContinuousLinearMap.comp_apply, Sheaf.restrictedCoboundary_apply]
  change (gateNeuralSheaf N s LinearMap.id).coboundary
    ((freeCoordsEquiv N.widths ω : freeSubspace N.widths) : ZeroCochain _) = _
  rw [coe_freeCoordsEquiv]

@[simp] theorem fullGateCoboundary_ew_zero {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths)
    (ω : FreeCoords N.widths) : fullGateCoboundary N s ω (.ew 0) = ω (.ew 0) := by
  rw [fullGateCoboundary_apply, coboundary_gateNeuralSheaf_ew_zero, freeInclude_vz, freeInclude_vx]
  change ω (.ew 0) - extWeightLinear (N.weights 0) (N.biases 0) 0 = ω (.ew 0)
  rw [map_zero, sub_zero]

@[simp] theorem fullGateCoboundary_ew_succ {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths)
    (ω : FreeCoords N.widths) (j : Fin k) :
    fullGateCoboundary N s ω (.ew j.succ) =
      ω (.ew j.succ) - WithLp.toLp 2 (N.weights j.succ *ᵥ (ω (.ea j)).ofLp) := by
  rw [fullGateCoboundary_apply, coboundary_gateNeuralSheaf_ew_succ, freeInclude_vz, freeInclude_va,
    extWeightLinear_extVec_zero]

@[simp] theorem fullGateCoboundary_ea {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths)
    (ω : FreeCoords N.widths) (ℓ : Fin k) :
    fullGateCoboundary N s ω (.ea ℓ) = ω (.ea ℓ) - gateLinear (s ℓ) (ω (.ew ℓ.castSucc)) := by
  rw [fullGateCoboundary_apply, coboundary_gateNeuralSheaf_ea, freeInclude_va, freeInclude_vz,
    projFirstLinear_extVec]

theorem fullGateCoboundary_ey {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths)
    (ω : FreeCoords N.widths) :
    fullGateCoboundary N s ω .ey =
      ω .ey - castEuclid (congrArg N.widths (Fin.succ_last k)) (ω (.ew (Fin.last k))) := by
  rw [fullGateCoboundary_apply, coboundary_gateNeuralSheaf_ey, freeInclude_vy, freeInclude_vz,
    LinearMap.id_apply]
  ext i; simp

/-- Square matrix representation of `fullGateCoboundary N s` in the path block order. -/
noncomputable def fullGateCoboundaryMatrix {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) : Matrix (FullEdgeIdx N.widths) (FullEdgeIdx N.widths) ℝ :=
  (Matrix.toEuclideanLin (𝕜 := ℝ) (m := FullEdgeIdx N.widths) (n := FullEdgeIdx N.widths)).symm
    ((freeCoordsToEuclidean N.widths).toLinearEquiv.toLinearMap.comp
      ((fullGateCoboundary N s : FreeCoords N.widths →ₗ[ℝ] FreeCoords N.widths).comp
        (freeCoordsToEuclidean N.widths).symm.toLinearEquiv.toLinearMap))

theorem fullGateCoboundaryMatrix_toEuclideanLin {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) (ω : FreeCoords N.widths) :
    Matrix.toEuclideanLin (fullGateCoboundaryMatrix N s) (freeCoordsToEuclidean N.widths ω) =
      freeCoordsToEuclidean N.widths (fullGateCoboundary N s ω) := by
  rw [fullGateCoboundaryMatrix, LinearEquiv.apply_symm_apply]; rfl

private lemma fullGateCoboundaryMatrix_apply {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) (r c : FullEdgeIdx N.widths) :
    fullGateCoboundaryMatrix N s r c =
      (fullGateCoboundary N s (fullBasis c.1 c.2) r.1).ofLp r.2 :=
  toEuclideanLin_symm_apply _ r c

/-- `fullGateCoboundaryMatrix N s` is block lower unitriangular for `fullBlockKey`. -/
theorem fullGateCoboundaryMatrix_blockUnitriangular {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) :
    (fullGateCoboundaryMatrix N s).BlockUnitriangular (toDual ∘ fullBlockKey) := by
  refine blockUnitriangular_of_apply_eq_one_apply_of_not_lt fun ⟨e₁, i₁⟩ ⟨e₂, i₂⟩ hnot ↦ ?_
  have hle : e₁.edgeOrder ≤ e₂.edgeOrder := by simpa [toDual_lt_toDual] using hnot
  rw [fullGateCoboundaryMatrix_apply]
  have hdiag : ∀ (e : NeuralEdge k) (j₁ : EdgeStalkIdx N.widths e),
      (fullBasis e₂ i₂ e).ofLp j₁ =
        (1 : Matrix (FullEdgeIdx N.widths) (FullEdgeIdx N.widths) ℝ) ⟨e, j₁⟩ ⟨e₂, i₂⟩ := by
    intro e j₁; by_cases he : e = e₂
    · subst he; rw [fullBasis_same_ofLp]; split_ifs with hj
      · subst hj; simp
      · rw [Matrix.one_apply_ne (fun h' ↦ hj (by cases h'; rfl))]
    · rw [fullBasis_ne he, PiLp.zero_apply, Matrix.one_apply_ne (fun h' ↦ he (by cases h'; rfl))]
  cases e₁ with
  | ew ℓ₁ =>
      induction ℓ₁ using Fin.cases with
      | zero => rw [fullGateCoboundary_ew_zero]; exact hdiag (.ew 0) i₁
      | succ j =>
          have hnea : e₂ ≠ .ea j := fun h ↦ by
            subst h; simp only [NeuralEdge.edgeOrder_ew, NeuralEdge.edgeOrder_ea,
              Fin.val_succ] at hle; omega
          rw [fullGateCoboundary_ew_succ, fullBasis_ne hnea.symm]
          change (fullBasis e₂ i₂ (.ew j.succ) - WithLp.toLp 2 (N.weights j.succ *ᵥ 0)).ofLp i₁ = _
          rw [Matrix.mulVec_zero, WithLp.toLp_zero, sub_zero]; exact hdiag (.ew j.succ) i₁
  | ea ℓ₁ =>
      have hnew : e₂ ≠ .ew ℓ₁.castSucc := fun h ↦ by
        subst h; simp only [NeuralEdge.edgeOrder_ea, NeuralEdge.edgeOrder_ew,
          Fin.val_castSucc] at hle; omega
      rw [fullGateCoboundary_ea, fullBasis_ne hnew.symm, map_zero, sub_zero]
      exact hdiag (.ea ℓ₁) i₁
  | ey =>
      have hnew : e₂ ≠ .ew (Fin.last k) := fun h ↦ by
        subst h; simp only [NeuralEdge.edgeOrder_ey, NeuralEdge.edgeOrder_ew,
          Fin.val_last] at hle; omega
      rw [fullGateCoboundary_ey, fullBasis_ne hnew.symm, castEuclid_zero, sub_zero]
      exact hdiag .ey i₁

/-- **Unit determinant of `δ_Ω`**: `det (fullGateCoboundaryMatrix N s) = 1`. -/
@[simp] theorem det_fullGateCoboundaryMatrix {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) : (fullGateCoboundaryMatrix N s).det = 1 :=
  (fullGateCoboundaryMatrix_blockUnitriangular N s).det_eq_one

@[simp] theorem det_fullGateCoboundary {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths) :
    (fullGateCoboundary N s : FreeCoords N.widths →ₗ[ℝ] FreeCoords N.widths).det = 1 := by
  let U := (freeCoordsToEuclidean N.widths).toLinearEquiv
  have hconj : (fullGateCoboundary N s : FreeCoords N.widths →ₗ[ℝ] FreeCoords N.widths) =
      U.symm.toLinearMap.comp
        ((Matrix.toEuclideanLin (fullGateCoboundaryMatrix N s)).comp U.toLinearMap) := by
    ext ω; simp [U, fullGateCoboundaryMatrix_toEuclideanLin]
  rw [hconj]
  exact (LinearMap.det_conj (Matrix.toEuclideanLin (fullGateCoboundaryMatrix N s))
    U.symm).trans (by rw [LinearMap.det_toLpLin, det_fullGateCoboundaryMatrix])

theorem fullGateCoboundaryMatrix_mulVec_injective {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) : Function.Injective (fullGateCoboundaryMatrix N s).mulVec :=
  Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (fullGateCoboundaryMatrix_blockUnitriangular N s).isUnit_det)

theorem fullGateCoboundary_bijective {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths) :
    Function.Bijective (fullGateCoboundary N s) := by
  have hinj : Function.Injective (fullGateCoboundary N s :
      FreeCoords N.widths →ₗ[ℝ] FreeCoords N.widths) := fun ω₁ ω₂ h ↦ by
    have h1 := congrArg (freeCoordsToEuclidean N.widths) h
    change freeCoordsToEuclidean N.widths (fullGateCoboundary N s ω₁) =
      freeCoordsToEuclidean N.widths (fullGateCoboundary N s ω₂) at h1
    rw [← fullGateCoboundaryMatrix_toEuclideanLin,
      ← fullGateCoboundaryMatrix_toEuclideanLin] at h1
    exact (freeCoordsToEuclidean N.widths).injective (PiLp.ext (congrFun
      (fullGateCoboundaryMatrix_mulVec_injective N s (congrArg WithLp.ofLp h1))))
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Invertible continuous linear equivalence `δ_Ω : FreeCoords ≃L[ℝ] FreeCoords`. -/
noncomputable def fullGateCoboundaryEquiv {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) : FreeCoords N.widths ≃L[ℝ] FreeCoords N.widths :=
  (LinearEquiv.ofBijective
    (fullGateCoboundary N s : FreeCoords N.widths →ₗ[ℝ] FreeCoords N.widths)
    (fullGateCoboundary_bijective N s)).toContinuousLinearEquiv

@[simp] theorem fullGateCoboundaryEquiv_apply {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) (ω : FreeCoords N.widths) :
    fullGateCoboundaryEquiv N s ω = fullGateCoboundary N s ω := by rfl

/-- Restricted Laplacian matrix `L_{F_s}[Ω, Ω] = δ_Ωᵀ δ_Ω` on `FullEdgeIdx N.widths`. -/
noncomputable def fullRestrictedLaplacianMatrix {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) : Matrix (FullEdgeIdx N.widths) (FullEdgeIdx N.widths) ℝ :=
  (fullGateCoboundaryMatrix N s)ᵀ * (fullGateCoboundaryMatrix N s)

theorem fullRestrictedLaplacianMatrix_def {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths) :
    fullRestrictedLaplacianMatrix N s =
      (fullGateCoboundaryMatrix N s)ᵀ * (fullGateCoboundaryMatrix N s) := by rfl

/-- Unit determinant of the full restricted Laplacian: `det (L_{F_s}[Ω, Ω]) = 1`. -/
@[simp] theorem det_fullRestrictedLaplacianMatrix {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) : (fullRestrictedLaplacianMatrix N s).det = 1 := by
  rw [fullRestrictedLaplacianMatrix_def, Matrix.det_mul, Matrix.det_transpose,
    det_fullGateCoboundaryMatrix, mul_one]

/-- Positive definiteness of the full restricted Laplacian `L_{F_s}[Ω, Ω]` for any gate `s`. -/
theorem posDef_fullRestrictedLaplacianMatrix {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) : (fullRestrictedLaplacianMatrix N s).PosDef := by
  open scoped ComplexOrder in
  rw [fullRestrictedLaplacianMatrix_def]
  exact Matrix.PosDef.conjTranspose_mul_self (fullGateCoboundaryMatrix N s)
    (fullGateCoboundaryMatrix_mulVec_injective N s)

/-- Conjugation linking `fullRestrictedLaplacianMatrix N s` to `restrictedLaplacianOp`. -/
theorem fullRestrictedLaplacianMatrix_toEuclideanLin {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) (ω : FreeCoords N.widths) :
    Matrix.toEuclideanLin (fullRestrictedLaplacianMatrix N s) (freeCoordsToEuclidean N.widths ω) =
      freeCoordsToEuclidean N.widths
        ((freeCoordsEquiv N.widths).symm
          ((gateNeuralSheaf N s LinearMap.id).restrictedLaplacianOp (freeSubspace N.widths)
            (freeCoordsEquiv N.widths ω))) := by
  refine ext_inner_left ℝ fun v ↦ ?_
  let x := (freeCoordsToEuclidean N.widths).symm v
  have hv : v = freeCoordsToEuclidean N.widths x := by simp [x]
  have hx1 : inner ℝ (freeCoordsToEuclidean N.widths x)
      (Matrix.toEuclideanLin (fullRestrictedLaplacianMatrix N s)
        (freeCoordsToEuclidean N.widths ω)) =
      inner ℝ (fullGateCoboundary N s x) (fullGateCoboundary N s ω) := by
    rw [fullRestrictedLaplacianMatrix_def, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      fullGateCoboundaryMatrix_toEuclideanLin, fullGateCoboundaryMatrix_toEuclideanLin,
      (freeCoordsToEuclidean N.widths).inner_map_map]
  have hx2 : inner ℝ (freeCoordsToEuclidean N.widths x)
      (freeCoordsToEuclidean N.widths ((freeCoordsEquiv N.widths).symm
        ((gateNeuralSheaf N s LinearMap.id).restrictedLaplacianOp (freeSubspace N.widths)
          (freeCoordsEquiv N.widths ω)))) =
      inner ℝ (fullGateCoboundary N s x) (fullGateCoboundary N s ω) := by
    rw [(freeCoordsToEuclidean N.widths).inner_map_map]
    let y := (gateNeuralSheaf N s LinearMap.id).restrictedLaplacianOp (freeSubspace N.widths)
      (freeCoordsEquiv N.widths ω)
    have hiso : inner ℝ x ((freeCoordsEquiv N.widths).symm y) =
        inner ℝ (freeCoordsEquiv N.widths x) y := by
      have hy : freeCoordsEquiv N.widths ((freeCoordsEquiv N.widths).symm y) = y :=
        (freeCoordsEquiv N.widths).apply_symm_apply y
      conv_rhs => rw [← hy]
      exact ((freeCoordsEquiv N.widths).inner_map_map x ((freeCoordsEquiv N.widths).symm y)).symm
    rw [hiso]
    simp only [y, Sheaf.restrictedLaplacianOp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, Sheaf.restrictedCoboundary_apply,
      coe_freeCoordsEquiv, ← fullGateCoboundary_apply]
  rw [hv, hx1, hx2]

/-- Vanishing relative zeroth cohomology `H⁰(G, Ωᗮ; F_s) = 0` for every gate pattern `s`. -/
theorem subspaceRelativeCohomologyZero_gateNeuralSheaf {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) :
    (gateNeuralSheaf N s LinearMap.id).SubspaceRelativeCohomologyZero (freeSubspace N.widths) := by
  rw [Sheaf.subspaceRelativeCohomologyZero_iff]; intro x hx hδ
  have hx_eq := freeSubspace_mem_eq_include hx
  have h0 : fullGateCoboundary N s (extractFreeCoords N.widths x) = 0 := by
    rwa [fullGateCoboundary_apply, ← hx_eq]
  rw [hx_eq, (fullGateCoboundary_bijective N s).1 (h0.trans (map_zero _).symm), map_zero]

/-- Vanishing relative zeroth cohomology `H⁰(G, Ωᗮ; F_σ) = 0` for any Boolean `σ`. -/
theorem subspaceRelativeCohomologyZero_neuralSheaf {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths) :
    (neuralSheaf N σ LinearMap.id).SubspaceRelativeCohomologyZero (freeSubspace N.widths) := by
  rw [← gateNeuralSheaf_boolToGatePattern N LinearMap.id σ]
  exact subspaceRelativeCohomologyZero_gateNeuralSheaf N (boolToGatePattern σ)

end FullCoboundaryAndDet1

/-! ## 3. Remark 3.3 (`rem:reduced-system`): Schur Complement and Reduced System -/

section ReducedCoboundaryAndSchur

/-- Path block order along reduced edges `rw 0, ra 0, rw 1, ..., rw k`. -/
def ReducedEdge.edgeOrder {k : ℕ} : ReducedEdge k → ℕ
  | .rw ℓ => 2 * ℓ.val | .ra ℓ => 2 * ℓ.val + 1

@[simp] theorem ReducedEdge.edgeOrder_rw {k : ℕ} (ℓ : Fin (k + 1)) :
    (ReducedEdge.rw ℓ).edgeOrder = 2 * ℓ.val := by rfl
@[simp] theorem ReducedEdge.edgeOrder_ra {k : ℕ} (ℓ : Fin k) :
    (ReducedEdge.ra ℓ).edgeOrder = 2 * ℓ.val + 1 := by rfl

/-- Flattened index type `Σ e : ReducedEdge k, EdgeStalkIdx widths e.toNeuralEdge`. -/
abbrev RedEdgeIdx {k : ℕ} (widths : Fin (k + 2) → ℕ) : Type :=
  Σ e : ReducedEdge k, EdgeStalkIdx widths e.toNeuralEdge

/-- Block key assigning each flattened reduced-edge coordinate its path block rank. -/
def redBlockKey {k : ℕ} {widths : Fin (k + 2) → ℕ} (i : RedEdgeIdx widths) : ℕ := i.1.edgeOrder

@[simp] theorem redBlockKey_apply {k : ℕ} {widths : Fin (k + 2) → ℕ} (i : RedEdgeIdx widths) :
    redBlockKey i = i.1.edgeOrder := by rfl

/-- Linear isometric equivalence identifying `ReducedFreeCoords widths` with Euclidean space on
`RedEdgeIdx widths`. -/
noncomputable def redCoordsToEuclidean {k : ℕ} (widths : Fin (k + 2) → ℕ) :
    ReducedFreeCoords widths ≃ₗᵢ[ℝ] EuclideanSpace ℝ (RedEdgeIdx widths) where
  toFun ω := WithLp.toLp 2 fun i ↦ (ω i.1).ofLp i.2
  invFun v := WithLp.toLp 2 fun e ↦ WithLp.toLp 2 fun j ↦ v.ofLp ⟨e, j⟩
  left_inv _ := by ext _ _; rfl
  right_inv _ := by ext ⟨_, _⟩; rfl
  map_add' _ _ := by ext ⟨_, _⟩; rfl
  map_smul' _ _ := by ext ⟨_, _⟩; rfl
  norm_map' ω := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [EuclideanSpace.norm_sq_eq, PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun e _ ↦ (EuclideanSpace.norm_sq_eq (ω e)).symm)

@[simp] theorem redCoordsToEuclidean_apply {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (ω : ReducedFreeCoords widths) (e : ReducedEdge k) (j : EdgeStalkIdx widths e.toNeuralEdge) :
    (redCoordsToEuclidean widths ω).ofLp ⟨e, j⟩ = (ω e).ofLp j := by rfl
@[simp] theorem redCoordsToEuclidean_symm_apply {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (v : EuclideanSpace ℝ (RedEdgeIdx widths)) (e : ReducedEdge k)
    (j : EdgeStalkIdx widths e.toNeuralEdge) :
    ((redCoordsToEuclidean widths).symm v e).ofLp j = v.ofLp ⟨e, j⟩ := by rfl

private noncomputable def redBasis {k : ℕ} {widths : Fin (k + 2) → ℕ} (e : ReducedEdge k)
    (i : EdgeStalkIdx widths e.toNeuralEdge) : ReducedFreeCoords widths :=
  (redCoordsToEuclidean widths).symm (EuclideanSpace.single ⟨e, i⟩ (1 : ℝ))

private lemma redBasis_ne {k : ℕ} {widths : Fin (k + 2) → ℕ} {e₁ e₂ : ReducedEdge k}
    (hne : e₁ ≠ e₂) (i₂ : EdgeStalkIdx widths e₂.toNeuralEdge) : redBasis e₂ i₂ e₁ = 0 := by
  ext j; simp [redBasis, EuclideanSpace.single, hne.symm]

private lemma redBasis_same_ofLp {k : ℕ} {widths : Fin (k + 2) → ℕ} (e : ReducedEdge k)
    (j i : EdgeStalkIdx widths e.toNeuralEdge) :
    (redBasis e i e).ofLp j = if j = i then 1 else 0 := by
  simp [redBasis, EuclideanSpace.single]

/-- Equivalence splitting `FullEdgeIdx widths` into
`RedEdgeIdx widths ⊕ Fin (widths (Fin.last (k + 1)))`. -/
def fullSplitEquiv {k : ℕ} (widths : Fin (k + 2) → ℕ) :
    FullEdgeIdx widths ≃ RedEdgeIdx widths ⊕ Fin (widths (Fin.last (k + 1))) where
  toFun
    | ⟨.ew ℓ, i⟩ => Sum.inl ⟨.rw ℓ, i⟩ | ⟨.ea ℓ, i⟩ => Sum.inl ⟨.ra ℓ, i⟩ | ⟨.ey, i⟩ => Sum.inr i
  invFun
    | Sum.inl ⟨.rw ℓ, i⟩ => ⟨.ew ℓ, i⟩ | Sum.inl ⟨.ra ℓ, i⟩ => ⟨.ea ℓ, i⟩ | Sum.inr i => ⟨.ey, i⟩
  left_inv x := by rcases x with ⟨e, i⟩; cases e <;> rfl
  right_inv y := by rcases y with (⟨e, i⟩ | i) <;> [cases e <;> rfl; rfl]

/-- Reduced coboundary operator `δ_{Ω,red} : ReducedFreeCoords →L[ℝ] ReducedFreeCoords`
matching `gateNeuralSheaf N s 0` on non-`.ey` edges. -/
noncomputable def redGateCoboundary {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) : ReducedFreeCoords N.widths →L[ℝ] ReducedFreeCoords N.widths :=
  (reducedPartCLM N.widths).comp
    ((gateNeuralSheaf N s 0).coboundary.comp (reducedFreeInclude N.widths).toContinuousLinearMap)

theorem redGateCoboundary_def {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths) :
    redGateCoboundary N s = (reducedPartCLM N.widths).comp
      ((gateNeuralSheaf N s 0).coboundary.comp
        (reducedFreeInclude N.widths).toContinuousLinearMap) := by rfl

private theorem redGateCoboundary_apply_edge {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) (ω : ReducedFreeCoords N.widths) (e : ReducedEdge k) :
    redGateCoboundary N s ω e =
      ((gateNeuralSheaf N s 0).coboundary (reducedFreeInclude N.widths ω)) e.toNeuralEdge := by
  rw [redGateCoboundary_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  cases e with | rw ℓ => rw [reducedPartCLM_rw]; rfl | ra ℓ => rw [reducedPartCLM_ra]; rfl

@[simp] theorem redGateCoboundary_rw_zero {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths)
    (ω : ReducedFreeCoords N.widths) : redGateCoboundary N s ω (.rw 0) = ω (.rw 0) := by
  rw [redGateCoboundary_apply_edge, coboundary_gateNeuralSheaf_ew_zero, reducedFreeInclude_vz,
    reducedFreeInclude_vx]
  change ω (.rw 0) - extWeightLinear (N.weights 0) (N.biases 0) 0 = ω (.rw 0)
  rw [map_zero, sub_zero]

@[simp] theorem redGateCoboundary_rw_succ {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths)
    (ω : ReducedFreeCoords N.widths) (j : Fin k) :
    redGateCoboundary N s ω (.rw j.succ) =
      ω (.rw j.succ) - WithLp.toLp 2 (N.weights j.succ *ᵥ (ω (.ra j)).ofLp) := by
  rw [redGateCoboundary_apply_edge, coboundary_gateNeuralSheaf_ew_succ, reducedFreeInclude_vz,
    reducedFreeInclude_va, extWeightLinear_extVec_zero]

@[simp] theorem redGateCoboundary_ra {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths)
    (ω : ReducedFreeCoords N.widths) (ℓ : Fin k) :
    redGateCoboundary N s ω (.ra ℓ) = ω (.ra ℓ) - gateLinear (s ℓ) (ω (.rw ℓ.castSucc)) := by
  rw [redGateCoboundary_apply_edge, coboundary_gateNeuralSheaf_ea, reducedFreeInclude_va,
    reducedFreeInclude_vz, projFirstLinear_extVec]

theorem coboundary_gateNeuralSheaf_zero_reducedFreeInclude_ey {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) (ω : ReducedFreeCoords N.widths) :
    ((gateNeuralSheaf N s 0).coboundary (reducedFreeInclude N.widths ω)) .ey = 0 := by
  rw [coboundary_gateNeuralSheaf_ey, reducedFreeInclude_vy, LinearMap.zero_apply, sub_zero]

private lemma inner_redGateCoboundary_eq_coboundary_zero {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) (η ω : ReducedFreeCoords N.widths) :
    inner ℝ (redGateCoboundary N s η) (redGateCoboundary N s ω) =
      inner ℝ ((gateNeuralSheaf N s 0).coboundary (reducedFreeInclude N.widths η))
        ((gateNeuralSheaf N s 0).coboundary (reducedFreeInclude N.widths ω)) := by
  rw [PiLp.inner_apply, OneCochain.inner_eq_sum, sum_reducedEdge', sum_neuralEdge',
    coboundary_gateNeuralSheaf_zero_reducedFreeInclude_ey, inner_zero_left, add_zero]
  simp_rw [redGateCoboundary_apply_edge]

/-- On `reducedFreeSubspace` with `φOut = 0`, `‖δ x‖² = ‖redGateCoboundary N s ω‖²`. -/
theorem discord_gateNeuralSheaf_zero_reducedFreeInclude {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) (ω : ReducedFreeCoords N.widths) :
    (gateNeuralSheaf N s 0).discord (reducedFreeInclude N.widths ω) =
      ‖redGateCoboundary N s ω‖ ^ 2 := by
  rw [Sheaf.discord_def, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_redGateCoboundary_eq_coboundary_zero]

/-- Membership of `reducedFreeInclude widths ω` in `reducedFreeSubspace widths`. -/
theorem reducedFreeInclude_mem_subspace {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (ω : ReducedFreeCoords widths) : reducedFreeInclude widths ω ∈ reducedFreeSubspace widths :=
  (mem_reducedFreeSubspace_iff _).mpr ⟨by simp, fun _ _ ↦ by simp, by simp⟩

/-- `(redGateCoboundary N s).adjoint ∘ (redGateCoboundary N s)` matches the reduced sheaf
Laplacian `(gateNeuralSheaf N s 0).restrictedLaplacianOp (reducedFreeSubspace N.widths)`. -/
theorem redGateCoboundary_adjoint_comp_self {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) (ω : ReducedFreeCoords N.widths) :
    (redGateCoboundary N s).adjoint (redGateCoboundary N s ω) =
      extractReducedFreeCoords N.widths
        (((gateNeuralSheaf N s 0).restrictedLaplacianOp (reducedFreeSubspace N.widths)
          ⟨reducedFreeInclude N.widths ω, reducedFreeInclude_mem_subspace N.widths ω⟩ :
            reducedFreeSubspace N.widths) : ZeroCochain (vertexStalk N.widths)) := by
  refine ext_inner_left ℝ fun η ↦ ?_
  let η' : reducedFreeSubspace N.widths :=
    ⟨reducedFreeInclude N.widths η, reducedFreeInclude_mem_subspace N.widths η⟩
  let ω' : reducedFreeSubspace N.widths :=
    ⟨reducedFreeInclude N.widths ω, reducedFreeInclude_mem_subspace N.widths ω⟩
  have hr := reducedFreeSubspace_mem_eq_include
    ((gateNeuralSheaf N s 0).restrictedLaplacianOp (reducedFreeSubspace N.widths) ω')
  have hinner_eq : inner ℝ η (extractReducedFreeCoords N.widths
        (((gateNeuralSheaf N s 0).restrictedLaplacianOp (reducedFreeSubspace N.widths) ω' :
          reducedFreeSubspace N.widths) : ZeroCochain (vertexStalk N.widths))) =
      inner ℝ η'
        ((gateNeuralSheaf N s 0).restrictedLaplacianOp (reducedFreeSubspace N.widths) ω') := by
    change _ = inner ℝ (reducedFreeInclude N.widths η)
      (((gateNeuralSheaf N s 0).restrictedLaplacianOp (reducedFreeSubspace N.widths) ω' :
        reducedFreeSubspace N.widths) : ZeroCochain (vertexStalk N.widths))
    conv_rhs => rw [hr, (reducedFreeInclude N.widths).inner_map_map]
  rw [ContinuousLinearMap.adjoint_inner_right, hinner_eq, Sheaf.restrictedLaplacianOp_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    Sheaf.restrictedCoboundary_apply, Sheaf.restrictedCoboundary_apply]
  exact inner_redGateCoboundary_eq_coboundary_zero N s η ω

/-- Square matrix representation of `redGateCoboundary N s` in the reduced path block order. -/
noncomputable def redGateCoboundaryMatrix {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) : Matrix (RedEdgeIdx N.widths) (RedEdgeIdx N.widths) ℝ :=
  (Matrix.toEuclideanLin (𝕜 := ℝ) (m := RedEdgeIdx N.widths) (n := RedEdgeIdx N.widths)).symm
    ((redCoordsToEuclidean N.widths).toLinearEquiv.toLinearMap.comp
      ((redGateCoboundary N s : ReducedFreeCoords N.widths →ₗ[ℝ] ReducedFreeCoords N.widths).comp
        (redCoordsToEuclidean N.widths).symm.toLinearEquiv.toLinearMap))

theorem redGateCoboundaryMatrix_toEuclideanLin {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) (ω : ReducedFreeCoords N.widths) :
    Matrix.toEuclideanLin (redGateCoboundaryMatrix N s) (redCoordsToEuclidean N.widths ω) =
      redCoordsToEuclidean N.widths (redGateCoboundary N s ω) := by
  rw [redGateCoboundaryMatrix, LinearEquiv.apply_symm_apply]; rfl

private lemma redGateCoboundaryMatrix_apply {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) (r c : RedEdgeIdx N.widths) :
    redGateCoboundaryMatrix N s r c =
      (redGateCoboundary N s (redBasis c.1 c.2) r.1).ofLp r.2 :=
  toEuclideanLin_symm_apply _ r c

/-- Output-edge coupling block `C_out` mapping `ω_red` to `-z^{(k+1)}`. -/
def outputCouplingMatrix {k : ℕ} (widths : Fin (k + 2) → ℕ) :
    Matrix (Fin (widths (Fin.last (k + 1)))) (RedEdgeIdx widths) ℝ :=
  Matrix.of fun i₁ c ↦ match c with
    | ⟨.rw ℓ₂, i₂⟩ => if ℓ₂ = Fin.last k ∧ i₁.val = i₂.val then -1 else 0
    | ⟨.ra _, _⟩ => 0

theorem fullGateCoboundaryMatrix_reindex_fullSplitEquiv {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) :
    (fullGateCoboundaryMatrix N s).reindex (fullSplitEquiv N.widths) (fullSplitEquiv N.widths) =
      Matrix.fromBlocks (redGateCoboundaryMatrix N s) 0 (outputCouplingMatrix N.widths) 1 := by
  have hmatch : ∀ (e₂ : ReducedEdge k) (i₂ : EdgeStalkIdx N.widths e₂.toNeuralEdge)
      (e : ReducedEdge k), fullBasis e₂.toNeuralEdge i₂ e.toNeuralEdge = redBasis e₂ i₂ e := by
    intro e₂ i₂ e; by_cases he : e = e₂
    · subst he; ext j; rw [fullBasis_same_ofLp, redBasis_same_ofLp]
    · have hne : e.toNeuralEdge ≠ e₂.toNeuralEdge := fun h ↦
        he (by cases e <;> cases e₂ <;> simp_all)
      rw [fullBasis_ne hne, redBasis_ne he]
  have hcomp : ∀ (e₂ : ReducedEdge k) (i₂ : EdgeStalkIdx N.widths e₂.toNeuralEdge)
      (e : ReducedEdge k),
      fullGateCoboundary N s (fullBasis e₂.toNeuralEdge i₂) e.toNeuralEdge =
        redGateCoboundary N s (redBasis e₂ i₂) e := fun e₂ i₂ e ↦ by
    cases e with
    | rw ℓ =>
        induction ℓ using Fin.cases with
        | zero => rw [fullGateCoboundary_ew_zero, redGateCoboundary_rw_zero, hmatch _ _ (.rw 0)]
        | succ j =>
            rw [fullGateCoboundary_ew_succ, redGateCoboundary_rw_succ,
              hmatch _ _ (.rw j.succ), hmatch _ _ (.ra j)]
    | ra ℓ =>
        rw [fullGateCoboundary_ea, redGateCoboundary_ra, hmatch _ _ (.ra ℓ),
          hmatch _ _ (.rw ℓ.castSucc)]
  have h0_ey : ∀ (i₂ : Fin (N.widths (Fin.last (k + 1)))) (e : ReducedEdge k),
      fullBasis .ey i₂ e.toNeuralEdge = 0 := fun i₂ e ↦ by
    cases e
    · exact fullBasis_ne (e₁ := .ew _) (e₂ := .ey) (fun h ↦ by cases h) i₂
    · exact fullBasis_ne (e₁ := .ea _) (e₂ := .ey) (fun h ↦ by cases h) i₂
  have he0_ey : ∀ (i₂ : Fin (N.widths (Fin.last (k + 1)))) (e : ReducedEdge k),
      fullGateCoboundary N s (fullBasis .ey i₂) e.toNeuralEdge = 0 := fun i₂ e ↦ by
    cases e with
    | rw ℓ =>
        induction ℓ using Fin.cases with
        | zero => rw [fullGateCoboundary_ew_zero, h0_ey i₂ (.rw 0)]
        | succ j =>
            rw [fullGateCoboundary_ew_succ, h0_ey i₂ (.rw j.succ), h0_ey i₂ (.ra j)]
            change 0 - WithLp.toLp 2 (N.weights j.succ *ᵥ 0) = 0
            rw [Matrix.mulVec_zero, WithLp.toLp_zero, sub_zero]
    | ra ℓ =>
        rw [fullGateCoboundary_ea, h0_ey i₂ (.ra ℓ), h0_ey i₂ (.rw ℓ.castSucc), map_zero, sub_zero]
  have hL : ∀ (e₁' : ReducedEdge k) (i₁' : EdgeStalkIdx N.widths e₁'.toNeuralEdge)
      (x : FreeCoords N.widths),
      (x ((fullSplitEquiv N.widths).symm (Sum.inl ⟨e₁', i₁'⟩)).1).ofLp
        ((fullSplitEquiv N.widths).symm (Sum.inl ⟨e₁', i₁'⟩)).2 =
      (x e₁'.toNeuralEdge).ofLp i₁' := fun e₁' _ _ ↦ by cases e₁' <;> rfl
  have hR : ∀ (e₂' : ReducedEdge k) (i₂' : EdgeStalkIdx N.widths e₂'.toNeuralEdge),
      fullBasis ((fullSplitEquiv N.widths).symm (Sum.inl ⟨e₂', i₂'⟩)).1
        ((fullSplitEquiv N.widths).symm (Sum.inl ⟨e₂', i₂'⟩)).2 =
      fullBasis e₂'.toNeuralEdge i₂' := fun e₂' _ ↦ by cases e₂' <;> rfl
  ext (⟨e₁, i₁⟩ | i₁) (⟨e₂, i₂⟩ | i₂)
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
      fullGateCoboundaryMatrix_apply, redGateCoboundaryMatrix_apply, hL e₁ i₁, hR e₂ i₂,
      hcomp e₂ i₂ e₁]
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
      fullGateCoboundaryMatrix_apply, hL e₁ i₁]
    exact congrArg (fun x ↦ x.ofLp i₁) (he0_ey i₂ e₁)
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
      fullGateCoboundaryMatrix_apply]
    change ((fullGateCoboundary N s
      (fullBasis ((fullSplitEquiv N.widths).symm (Sum.inl ⟨e₂, i₂⟩)).1
        ((fullSplitEquiv N.widths).symm (Sum.inl ⟨e₂, i₂⟩)).2)) .ey).ofLp i₁ =
      outputCouplingMatrix N.widths i₁ ⟨e₂, i₂⟩
    rw [hR e₂ i₂]
    have hey0 : fullBasis e₂.toNeuralEdge i₂ .ey = 0 := by
      cases e₂ <;> exact fullBasis_ne (fun h ↦ by cases h) _
    rw [fullGateCoboundary_ey, hey0, zero_sub, PiLp.neg_apply, castEuclid_ofLp]
    cases e₂ with
    | rw ℓ₂ =>
        by_cases hℓ : ℓ₂ = Fin.last k
        · subst hℓ; rw [fullBasis_same_ofLp (.ew (Fin.last k))]
          by_cases hi : i₁.val = i₂.val
          · have hcast : Fin.cast (congrArg N.widths (Fin.succ_last k)).symm i₁ = i₂ :=
              Fin.ext (by simp [hi])
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcast h)]; simp [outputCouplingMatrix, hi]
          · have hcast : Fin.cast (congrArg N.widths (Fin.succ_last k)).symm i₁ ≠ i₂ :=
              fun h ↦ hi (by simpa [Fin.ext_iff] using h)
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcast)]; simp [outputCouplingMatrix, hi]
        · have hw0 : fullBasis (.ew ℓ₂) i₂ (.ew (Fin.last k)) = 0 :=
            fullBasis_ne (fun h ↦ hℓ (by cases h; rfl)) _
          simp [outputCouplingMatrix, hℓ, hw0]
    | ra ℓ₂ =>
        have hw0 : fullBasis (.ea ℓ₂) i₂ (.ew (Fin.last k)) = 0 :=
          fullBasis_ne (fun h ↦ by cases h) _
        simp [outputCouplingMatrix, hw0]
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
      fullGateCoboundaryMatrix_apply]
    have hw0 : fullBasis .ey i₂ (.ew (Fin.last k)) = 0 :=
      fullBasis_ne (e₁ := .ew (Fin.last k)) (e₂ := .ey) (fun h ↦ by cases h) i₂
    change ((fullGateCoboundary N s (fullBasis .ey i₂)) .ey).ofLp i₁ = (1 : Matrix _ _ ℝ) i₁ i₂
    rw [fullGateCoboundary_ey, hw0, castEuclid_zero, sub_zero, fullBasis_same_ofLp .ey]
    simp [Matrix.one_apply]

/-- `redGateCoboundaryMatrix N s` is block lower unitriangular for `redBlockKey`. -/
theorem redGateCoboundaryMatrix_blockUnitriangular {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) :
    (redGateCoboundaryMatrix N s).BlockUnitriangular (toDual ∘ redBlockKey) := by
  have hsub : redGateCoboundaryMatrix N s =
      ((fullGateCoboundaryMatrix N s).reindex (fullSplitEquiv N.widths)
        (fullSplitEquiv N.widths)).submatrix Sum.inl Sum.inl := by
    rw [fullGateCoboundaryMatrix_reindex_fullSplitEquiv]; rfl
  rw [hsub]
  have hfull : ((fullGateCoboundaryMatrix N s).reindex (fullSplitEquiv N.widths)
      (fullSplitEquiv N.widths)).BlockUnitriangular
        ((toDual ∘ fullBlockKey) ∘ (fullSplitEquiv N.widths).symm) := by
    have hbt := (Matrix.blockUnitriangular_iff).mp (fullGateCoboundaryMatrix_blockUnitriangular N s)
    refine blockUnitriangular_of_apply_eq_one_apply_of_not_lt fun i j hij ↦ ?_
    change (fullGateCoboundaryMatrix N s) ((fullSplitEquiv N.widths).symm i)
      ((fullSplitEquiv N.widths).symm j) = (1 : Matrix _ _ ℝ) i j
    rcases lt_or_eq_of_le (le_of_not_gt hij) with hlt | heq
    · have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hlt
      rw [hbt.1 hlt, Matrix.one_apply_ne hne]
    · by_cases hij' : i = j
      · subst hij'; simp [hbt.2 heq.symm]
      · rw [hbt.2 heq.symm, Matrix.one_apply_ne hij',
          Matrix.one_apply_ne (fun h ↦ hij' ((fullSplitEquiv N.widths).symm.injective h))]
  have hcomp : ((toDual ∘ fullBlockKey) ∘ (fullSplitEquiv N.widths).symm) ∘ Sum.inl =
      toDual ∘ redBlockKey := by ext ⟨e, i⟩; cases e <;> rfl
  rw [← hcomp]; exact hfull.submatrix Sum.inl_injective

@[simp] theorem det_redGateCoboundaryMatrix {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) : (redGateCoboundaryMatrix N s).det = 1 :=
  (redGateCoboundaryMatrix_blockUnitriangular N s).det_eq_one

@[simp] theorem det_redGateCoboundary {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths) :
    (redGateCoboundary N s :
      ReducedFreeCoords N.widths →ₗ[ℝ] ReducedFreeCoords N.widths).det = 1 := by
  let U := (redCoordsToEuclidean N.widths).toLinearEquiv
  have hconj : (redGateCoboundary N s :
      ReducedFreeCoords N.widths →ₗ[ℝ] ReducedFreeCoords N.widths) =
      U.symm.toLinearMap.comp
        ((Matrix.toEuclideanLin (redGateCoboundaryMatrix N s)).comp U.toLinearMap) := by
    ext ω; simp [U, redGateCoboundaryMatrix_toEuclideanLin]
  rw [hconj]
  exact (LinearMap.det_conj (Matrix.toEuclideanLin (redGateCoboundaryMatrix N s))
    U.symm).trans (by rw [LinearMap.det_toLpLin, det_redGateCoboundaryMatrix])

theorem redGateCoboundaryMatrix_mulVec_injective {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) : Function.Injective (redGateCoboundaryMatrix N s).mulVec :=
  Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (redGateCoboundaryMatrix_blockUnitriangular N s).isUnit_det)

theorem redGateCoboundary_bijective {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths) :
    Function.Bijective (redGateCoboundary N s) := by
  have hinj : Function.Injective (redGateCoboundary N s :
      ReducedFreeCoords N.widths →ₗ[ℝ] ReducedFreeCoords N.widths) := fun ω₁ ω₂ h ↦ by
    have h1 := congrArg (redCoordsToEuclidean N.widths) h
    change redCoordsToEuclidean N.widths (redGateCoboundary N s ω₁) =
      redCoordsToEuclidean N.widths (redGateCoboundary N s ω₂) at h1
    rw [← redGateCoboundaryMatrix_toEuclideanLin, ← redGateCoboundaryMatrix_toEuclideanLin] at h1
    exact (redCoordsToEuclidean N.widths).injective (PiLp.ext (congrFun
      (redGateCoboundaryMatrix_mulVec_injective N s (congrArg WithLp.ofLp h1))))
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Invertible continuous linear equivalence
`δ_{Ω,red} : ReducedFreeCoords ≃L[ℝ] ReducedFreeCoords`. -/
noncomputable def redGateCoboundaryEquiv {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) : ReducedFreeCoords N.widths ≃L[ℝ] ReducedFreeCoords N.widths :=
  (LinearEquiv.ofBijective (redGateCoboundary N s :
      ReducedFreeCoords N.widths →ₗ[ℝ] ReducedFreeCoords N.widths)
    (redGateCoboundary_bijective N s)).toContinuousLinearEquiv

@[simp] theorem redGateCoboundaryEquiv_apply {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) (ω : ReducedFreeCoords N.widths) :
    redGateCoboundaryEquiv N s ω = redGateCoboundary N s ω := by rfl

/-- Reduced restricted Laplacian matrix `L_red = δ_{Ω,red}ᵀ δ_{Ω,red}` on `RedEdgeIdx N.widths`.
-/
noncomputable def redRestrictedLaplacianMatrix {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) : Matrix (RedEdgeIdx N.widths) (RedEdgeIdx N.widths) ℝ :=
  (redGateCoboundaryMatrix N s)ᵀ * (redGateCoboundaryMatrix N s)

theorem redRestrictedLaplacianMatrix_def {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths) :
    redRestrictedLaplacianMatrix N s =
      (redGateCoboundaryMatrix N s)ᵀ * (redGateCoboundaryMatrix N s) := by rfl

/-- Block decomposition of `L_{F_s}[Ω, Ω]` with `(2,2)` block `I_{n_{k+1}}`. -/
theorem fullRestrictedLaplacianMatrix_reindex_fullSplitEquiv {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) :
    (fullRestrictedLaplacianMatrix N s).reindex
        (fullSplitEquiv N.widths) (fullSplitEquiv N.widths) =
      Matrix.fromBlocks
        (redRestrictedLaplacianMatrix N s +
          (outputCouplingMatrix N.widths)ᵀ * outputCouplingMatrix N.widths)
        (outputCouplingMatrix N.widths)ᵀ (outputCouplingMatrix N.widths) 1 := by
  rw [fullRestrictedLaplacianMatrix_def, Matrix.reindex_apply, Matrix.submatrix_mul
    (he₂ := (fullSplitEquiv N.widths).symm.bijective), ← Matrix.transpose_submatrix,
    show (fullGateCoboundaryMatrix N s).submatrix (fullSplitEquiv N.widths).symm
      (fullSplitEquiv N.widths).symm = (fullGateCoboundaryMatrix N s).reindex
        (fullSplitEquiv N.widths) (fullSplitEquiv N.widths) from rfl,
    fullGateCoboundaryMatrix_reindex_fullSplitEquiv, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply]
  simp [redRestrictedLaplacianMatrix_def]

/-- **Schur complement identity**: eliminating `yHat` from `L_{F_s}[Ω, Ω]` recovers
`redRestrictedLaplacianMatrix N s` exactly. -/
theorem fullRestrictedLaplacianMatrix_schur_complement {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) :
    let L := (fullRestrictedLaplacianMatrix N s).reindex
      (fullSplitEquiv N.widths) (fullSplitEquiv N.widths)
    L.toBlocks₁₁ - L.toBlocks₁₂ * L.toBlocks₂₂⁻¹ * L.toBlocks₂₁ =
      redRestrictedLaplacianMatrix N s := by
  rw [fullRestrictedLaplacianMatrix_reindex_fullSplitEquiv]; simp

/-- Unit determinant of the reduced restricted Laplacian: `det L_red = 1`. -/
@[simp] theorem det_redRestrictedLaplacianMatrix {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) : (redRestrictedLaplacianMatrix N s).det = 1 := by
  rw [redRestrictedLaplacianMatrix_def, Matrix.det_mul, Matrix.det_transpose,
    det_redGateCoboundaryMatrix, mul_one]

/-- Positive definiteness of the reduced restricted Laplacian `L_red` for any gate `s`. -/
theorem posDef_redRestrictedLaplacianMatrix {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) : (redRestrictedLaplacianMatrix N s).PosDef := by
  open scoped ComplexOrder in
  rw [redRestrictedLaplacianMatrix_def]
  exact Matrix.PosDef.conjTranspose_mul_self (redGateCoboundaryMatrix N s)
    (redGateCoboundaryMatrix_mulVec_injective N s)

theorem redRestrictedLaplacianMatrix_toEuclideanLin {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) (ω : ReducedFreeCoords N.widths) :
    Matrix.toEuclideanLin (redRestrictedLaplacianMatrix N s) (redCoordsToEuclidean N.widths ω) =
      redCoordsToEuclidean N.widths
        ((redGateCoboundary N s).adjoint (redGateCoboundary N s ω)) := by
  refine ext_inner_left ℝ fun v ↦ ?_
  let x := (redCoordsToEuclidean N.widths).symm v
  have hv : v = redCoordsToEuclidean N.widths x := by simp [x]
  rw [hv, redRestrictedLaplacianMatrix_def, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    redGateCoboundaryMatrix_toEuclideanLin, redGateCoboundaryMatrix_toEuclideanLin,
    (redCoordsToEuclidean N.widths).inner_map_map,
    (redCoordsToEuclidean N.widths).inner_map_map, ContinuousLinearMap.adjoint_inner_right]

theorem subspaceRelativeCohomologyZero_gateNeuralSheaf_reduced {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) :
    (gateNeuralSheaf N s 0).SubspaceRelativeCohomologyZero (reducedFreeSubspace N.widths) := by
  rw [Sheaf.subspaceRelativeCohomologyZero_iff]; intro x hx hδ
  have hx_eq := reducedFreeSubspace_mem_eq_include ⟨x, hx⟩
  change x = _ at hx_eq
  have h0 : redGateCoboundary N s (extractReducedFreeCoords N.widths x) = 0 := by
    ext e : 1; rw [PiLp.zero_apply, redGateCoboundary_apply_edge, ← hx_eq]
    exact congrArg (fun c : OneCochain (edgeStalk N.widths) ↦ c e.toNeuralEdge) hδ
  rw [hx_eq, (redGateCoboundary_bijective N s).1 (h0.trans (map_zero _).symm), map_zero]

end ReducedCoboundaryAndSchur

/-! ## 4. Proposition 3.4 & Remark 3.5: Forward Pass as Harmonic Extension -/

section ForwardPassHarmonicExtension
namespace ReLUNetwork

/-- Frozen forward-pass coordinates `ω_σ*` computed with fixed affine pattern `σ`. -/
noncomputable def frozenForwardFreeCoords {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths) (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) :
    FreeCoords N.widths :=
  mkFreeCoords (fun ℓ ↦ N.affineLayerPreAct σ ℓ xIn)
    (fun ℓ ↦ N.affineLayerPostAct σ ℓ.succ xIn) (N.affineForwardPreOut σ xIn)

theorem frozenForwardFreeCoords_def {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths) (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) :
    N.frozenForwardFreeCoords σ xIn =
      mkFreeCoords (fun ℓ ↦ N.affineLayerPreAct σ ℓ xIn)
        (fun ℓ ↦ N.affineLayerPostAct σ ℓ.succ xIn) (N.affineForwardPreOut σ xIn) := by rfl

@[simp] theorem frozenForwardFreeCoords_ew {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths) (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ℓ : Fin (k + 1)) :
    N.frozenForwardFreeCoords σ xIn (.ew ℓ) = N.affineLayerPreAct σ ℓ xIn := by
  rw [frozenForwardFreeCoords_def, mkFreeCoords_ew]

@[simp] theorem frozenForwardFreeCoords_ea {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths) (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ℓ : Fin k) :
    N.frozenForwardFreeCoords σ xIn (.ea ℓ) = N.affineLayerPostAct σ ℓ.succ xIn := by
  rw [frozenForwardFreeCoords_def, mkFreeCoords_ea]

@[simp] theorem frozenForwardFreeCoords_ey {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths) (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) :
    N.frozenForwardFreeCoords σ xIn .ey = N.affineForwardPreOut σ xIn := by
  rw [frozenForwardFreeCoords_def, mkFreeCoords_ey]

/-- The embedded frozen forward-pass cochain is a global section of `neuralSheaf N σ id`. -/
theorem coboundary_neuralSheaf_frozenForwardFreeCoords_eq_zero {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths) (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) :
    (neuralSheaf N σ LinearMap.id).coboundary
      (embedState N.widths xIn (N.frozenForwardFreeCoords σ xIn)) = 0 := by
  ext e : 1; rw [PiLp.zero_apply]; cases e with
  | ew ℓ =>
      induction ℓ using Fin.cases with
      | zero =>
          rw [coboundary_neuralSheaf_embedState_ew_zero, frozenForwardFreeCoords_ew,
            affineLayerPreAct_apply, affineLayerPostAct_zero]
          change WithLp.toLp 2 (N.weights 0 *ᵥ
            ((ContinuousAffineMap.id ℝ _) xIn).ofLp) + N.biases 0 - _ = 0
          rw [ContinuousAffineMap.coe_id, id_eq, sub_self]
      | succ j =>
          rw [coboundary_neuralSheaf_embedState_ew_succ, frozenForwardFreeCoords_ew,
            frozenForwardFreeCoords_ea, affineLayerPreAct_apply, sub_self]
  | ea ℓ =>
      rw [coboundary_neuralSheaf_embedState_ea, frozenForwardFreeCoords_ea,
        frozenForwardFreeCoords_ew, affineLayerPostAct_succ]; simp
  | ey =>
      rw [coboundary_neuralSheaf_embedState_ey, frozenForwardFreeCoords_ey,
        frozenForwardFreeCoords_ew, affineForwardPreOut_eq, LinearMap.id_apply, sub_self]

/-- `embedState xIn (frozenForwardFreeCoords σ xIn)` is the unique `freeSubspace`-harmonic
extension of `boundaryCochain xIn` for `neuralSheaf N σ LinearMap.id`. -/
theorem isSubspaceHarmonicExtension_frozenForwardFreeCoords {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths) (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) :
    (neuralSheaf N σ LinearMap.id).IsSubspaceHarmonicExtension (freeSubspace N.widths)
      (boundaryCochain N.widths xIn)
      (embedState N.widths xIn (N.frozenForwardFreeCoords σ xIn)) := by
  rw [Sheaf.isSubspaceHarmonicExtension_def]
  refine ⟨(mem_freeSubspace_iff _).mpr ⟨by simp, fun ℓ j ↦ by simp⟩, ?_⟩
  simp [((neuralSheaf N σ LinearMap.id).laplacian_eq_zero_iff _).mpr
    (N.coboundary_neuralSheaf_frozenForwardFreeCoords_eq_zero σ xIn)]

theorem subspaceHarmonicExtension_neuralSheaf_eq {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths) (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) :
    (neuralSheaf N σ LinearMap.id).subspaceHarmonicExtension (freeSubspace N.widths)
      (boundaryCochain N.widths xIn) =
      embedState N.widths xIn (N.frozenForwardFreeCoords σ xIn) :=
  ((neuralSheaf N σ LinearMap.id).unique_isSubspaceHarmonicExtension (freeSubspace N.widths)
    (subspaceRelativeCohomologyZero_neuralSheaf N σ)
    (N.isSubspaceHarmonicExtension_frozenForwardFreeCoords σ xIn)).symm

theorem unique_isSubspaceHarmonicExtension_neuralSheaf {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths) (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))
    {x : ZeroCochain (vertexStalk N.widths)}
    (hx : (neuralSheaf N σ LinearMap.id).IsSubspaceHarmonicExtension (freeSubspace N.widths)
      (boundaryCochain N.widths xIn) x) :
    x = embedState N.widths xIn (N.frozenForwardFreeCoords σ xIn) :=
  ((neuralSheaf N σ LinearMap.id).unique_isSubspaceHarmonicExtension (freeSubspace N.widths)
    (subspaceRelativeCohomologyZero_neuralSheaf N σ) hx).trans
    (N.subspaceHarmonicExtension_neuralSheaf_eq σ xIn)

/-- The restricted heat flow for `neuralSheaf N σ LinearMap.id` converges exponentially to the
embedded frozen forward-pass cochain. -/
theorem tendsto_restrictedFlow_frozenForward {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths) {α : ℝ} (hα : 0 < α)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ω₀ : freeSubspace N.widths) :
    Tendsto (fun t ↦ boundaryCochain N.widths xIn +
        ((neuralSheaf N σ LinearMap.id).restrictedFlow (freeSubspace N.widths) α t
          (boundaryCochain N.widths xIn) ω₀ : ZeroCochain (vertexStalk N.widths)))
      atTop (𝓝 (embedState N.widths xIn (N.frozenForwardFreeCoords σ xIn))) := by
  rw [← N.subspaceHarmonicExtension_neuralSheaf_eq σ xIn]
  exact (neuralSheaf N σ LinearMap.id).tendsto_restrictedFlow_subspaceHarmonicExtension
    (freeSubspace N.widths) (subspaceRelativeCohomologyZero_neuralSheaf N σ) hα
    (boundaryCochain N.widths xIn) ω₀

/-- **Forward-pass self-consistency**: `embedState xIn ω` is a global section of the
state-dependent neural sheaf `stateNeuralSheaf` iff `ω = forwardPassFreeCoords N xIn`. -/
theorem embedState_mem_stateNeuralSheaf_globalSections_iff {k : ℕ} (N : ReLUNetwork k)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ω : FreeCoords N.widths) :
    embedState N.widths xIn ω ∈
        (stateNeuralSheaf N (embedState N.widths xIn ω) LinearMap.id).globalSections ↔
      ω = forwardPassFreeCoords N xIn := by
  rw [Sheaf.mem_globalSections_iff]
  refine ⟨eq_forwardPassFreeCoords_of_coboundary_stateNeuralSheaf_eq_zero N xIn ω, fun h ↦ ?_⟩
  subst h; ext e : 1; rw [PiLp.zero_apply]; cases e with
  | ew ℓ =>
      refine Fin.cases ?_ (fun j ↦ ?_) ℓ
      · rw [stateNeuralSheaf_def, coboundary_neuralSheaf_embedState_ew_zero,
          forwardPassFreeCoords_ew, ReLUNetwork.layerPreAct_eq, ReLUNetwork.layerPostAct_zero,
          sub_self]
      · rw [stateNeuralSheaf_def, coboundary_neuralSheaf_embedState_ew_succ,
          forwardPassFreeCoords_ew, forwardPassFreeCoords_ea, ReLUNetwork.layerPreAct_eq, sub_self]
  | ea ℓ =>
      rw [coboundary_stateNeuralSheaf_embedState_ea, forwardPassFreeCoords_ea,
        forwardPassFreeCoords_ew, ReLUNetwork.layerPostAct_succ, sub_self]
  | ey =>
      rw [stateNeuralSheaf_def, coboundary_neuralSheaf_embedState_ey,
        forwardPassFreeCoords_ey, forwardPassFreeCoords_ew, LinearMap.id_apply,
        ReLUNetwork.forwardPreOut_eq, sub_self]

/-- `frozenForwardFreeCoords N σ xIn` agrees with `forwardPassFreeCoords N xIn` iff `xIn` lies
in `closedActivationRegion N σ`. -/
theorem frozenForwardFreeCoords_eq_forwardPassFreeCoords_iff {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths) (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) :
    N.frozenForwardFreeCoords σ xIn = forwardPassFreeCoords N xIn ↔
      xIn ∈ N.closedActivationRegion σ := by
  rw [mem_closedActivationRegion_iff]; constructor
  · intro h ℓ j
    have hpre : N.layerPreAct xIn ℓ.castSucc = N.affineLayerPreAct σ ℓ.castSucc xIn := by
      simpa using (congrArg (fun ω : FreeCoords N.widths ↦ ω (.ew ℓ.castSucc)) h).symm
    have hpost : N.layerPostAct xIn ℓ.succ = N.affineLayerPostAct σ ℓ.succ xIn := by
      simpa using (congrArg (fun ω : FreeCoords N.widths ↦ ω (.ea ℓ)) h).symm
    rw [layerPostAct_succ, affineLayerPostAct_succ, hpre] at hpost
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin (N.widths ℓ.castSucc.succ)) ↦ v.ofLp j)
      hpost
    simp only [ContinuousAffineMap.comp_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
      LinearMap.coe_toContinuousLinearMap', reluVec_apply, reluLinear_apply, reluScalar_def] at hj
    rw [hpre]; cases hs : σ ℓ j <;> simp only [hs, ↓reduceIte] at hj ⊢
    · exact max_eq_right_iff.mp hj
    · exact max_eq_left_iff.mp hj
  · intro hx
    have hpost : ∀ ℓ : Fin (k + 1), N.affineLayerPostAct σ ℓ xIn = N.layerPostAct xIn ℓ := by
      intro ℓ; induction ℓ using Fin.induction with
      | zero => rw [affineLayerPostAct_zero, layerPostAct_zero]; rfl
      | succ j ih =>
          have hpre : N.affineLayerPreAct σ j.castSucc xIn = N.layerPreAct xIn j.castSucc := by
            rw [affineLayerPreAct_apply, layerPreAct_eq, ih]
          rw [affineLayerPostAct_succ, ContinuousAffineMap.comp_apply,
            ContinuousLinearMap.coe_toContinuousAffineMap, LinearMap.coe_toContinuousLinearMap',
            hpre, layerPostAct_succ]
          exact reluLinear_eq_reluVec_of_sign (σ j) (N.layerPreAct xIn j.castSucc) (hx j)
    ext e : 1; cases e with
    | ew ℓ =>
        rw [frozenForwardFreeCoords_ew, forwardPassFreeCoords_ew, affineLayerPreAct_apply,
          layerPreAct_eq, hpost ℓ]
    | ea ℓ => rw [frozenForwardFreeCoords_ea, forwardPassFreeCoords_ea, hpost ℓ.succ]
    | ey =>
        rw [frozenForwardFreeCoords_ey, forwardPassFreeCoords_ey, affineForwardPreOut_eq,
          forwardPreOut_eq, affineLayerPreAct_apply, layerPreAct_eq, hpost (Fin.last k)]

/-- **Zero pre-activation invariance**: when `(N.layerPreAct xIn ℓ₀.castSucc).ofLp j₀ = 0`,
flipping `σ ℓ₀ j₀` to any `b : Bool` leaves `N.frozenForwardFreeCoords` unchanged whenever
`xIn ∈ N.closedActivationRegion σ`. -/
theorem frozenForwardFreeCoords_update_eq_of_preAct_eq_zero {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths) {xIn : EuclideanSpace ℝ (Fin (N.widths 0))}
    (hx : xIn ∈ N.closedActivationRegion σ) (ℓ₀ : Fin k)
    (j₀ : Fin (N.widths ℓ₀.castSucc.succ))
    (hzero : (N.layerPreAct xIn ℓ₀.castSucc).ofLp j₀ = 0) (b : Bool) :
    let σ' : ActPattern N.widths :=
      fun ℓ j ↦ if h : ℓ = ℓ₀ then (if h ▸ j = j₀ then b else σ ℓ j) else σ ℓ j
    N.frozenForwardFreeCoords σ' xIn = N.frozenForwardFreeCoords σ xIn := by
  intro σ'
  have hx' : xIn ∈ N.closedActivationRegion σ' := by
    rw [mem_closedActivationRegion_iff]; intro ℓ j; by_cases hℓ : ℓ = ℓ₀
    · subst hℓ; by_cases hj : j = j₀
      · subst hj; simp only [σ', ↓reduceDIte, ↓reduceIte]; cases b <;> simp [hzero]
      · simpa [σ', hj] using (mem_closedActivationRegion_iff N σ xIn).mp hx ℓ j
    · simpa [σ', hℓ] using (mem_closedActivationRegion_iff N σ xIn).mp hx ℓ j
  rw [(N.frozenForwardFreeCoords_eq_forwardPassFreeCoords_iff σ' xIn).mpr hx',
    (N.frozenForwardFreeCoords_eq_forwardPassFreeCoords_iff σ xIn).mpr hx]

end ReLUNetwork
end ForwardPassHarmonicExtension

end Papers.arxiv_2603_14831
