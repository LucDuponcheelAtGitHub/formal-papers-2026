module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Local
   Second-Order Limit Dynamics of the Alternating Direction Method of Multipliers for
   Semidefinite Programming", arXiv:2602.20103 (v3), https://arxiv.org/abs/2602.20103. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20103.FirstOrderCone

/-!
# Local Second-Order Limit Map $\Psi$ and Limit Dynamics

Formalizes Section 4.4 (`sections/second_order_analysis.tex`, lines 557–1125) of Kang & Yang
(`arXiv:2602.20103v3`) under standard Lean axioms:

1. Coordinate-free second-order decomposition operators `upsilon` ($\Upsilon$), `calE`
   ($\mathcal{E}$), `calEP` ($\mathcal{E}^\perp$), `thetaPos` ($\Theta$), and `thetaNeg`
   ($\Theta^\perp$) (`eq:soa:Upsilon`, `eq:soa:tW`, `eq:soa:Theta`, `eq:soa:calE`,
   `eq:soa:relation-Theta-calE`), together with orthogonal equivariance, diagonal block formulas,
   and scaling laws.
2. Simplified local second-order dynamics (`eq:soa:deltasecond-simplified`,
   `eq:soa:sod-simplified`), firm nonexpansiveness of $\mathcal{P}_{\mathcal{A}^\perp}\Theta +
   \mathcal{P}_{\mathcal{A}}\Theta^\perp$ (**Lemma 3**, `lem:soa:sod-firmly-nonexp`), the
   displacement cone $\mathcal{K}$ and its polar cone $\mathcal{K}^\circ$ (`eq:soa:calK`,
   `eq:soa:polar-calK`), the local second-order limit map $\Psi$ and limit dynamics
   (**Definition 2**, `def:soa:mdvZ-dynamics`, `eq:soa:mdvZ-def`, `eq:soa:limiting-dynamics-def`),
   asymptotic convergence of second-order increments (**Theorem 5**, `thm:soa:mdvZ`, `eq:soa:mdvZ`),
   positive 2-homogeneity of $\Psi$ (**Proposition 4**, `prop:soa:mdvZ-2-homogeneity`), and
   orthogonal equivariance.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_20103

open Filter Topology
open Matrix (SymmFrobenius orthogonalGroup)
open scoped Matrix

/-! ### 1. Coordinate-free second-order shift operator $\Upsilon$ -/

section UpsilonOperator
variable {n : Type*} [Fintype n]

private lemma isSymm_upsilon_matrix [DecidableEq n] (Zbar H : SymmFrobenius n) :
    let P₀ := spectralFun (fun x : ℝ ↦ if x = 0 then 1 else 0) Zbar
    let Zdag := spectralFun (fun x : ℝ ↦ x⁻¹) Zbar
    ((2 : ℝ) • (P₀.toMatrix * H.toMatrix * Zdag.toMatrix * H.toMatrix * P₀.toMatrix)).IsSymm := by
  dsimp only
  set P₀ := spectralFun (fun x : ℝ ↦ if x = 0 then 1 else 0) Zbar
  set Zdag := spectralFun (fun x : ℝ ↦ x⁻¹) Zbar
  rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, P₀.transpose_toMatrix, H.transpose_toMatrix,
    Zdag.transpose_toMatrix, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Coordinate-free second-order shift matrix $\Upsilon(\bar{Z}, H) = 2 P_0 H \bar{Z}^\dagger H P_0$
(`eq:soa:Upsilon`). -/
noncomputable def upsilon (Zbar H : SymmFrobenius n) : SymmFrobenius n := by
  classical
  let P₀ := spectralFun (fun x : ℝ ↦ if x = 0 then 1 else 0) Zbar
  let Zdag := spectralFun (fun x : ℝ ↦ x⁻¹) Zbar
  exact SymmFrobenius.ofIsSymm
    ((2 : ℝ) • (P₀.toMatrix * H.toMatrix * Zdag.toMatrix * H.toMatrix * P₀.toMatrix))
    (isSymm_upsilon_matrix Zbar H)

lemma upsilon_def [DecidableEq n] (Zbar H : SymmFrobenius n) :
    let P₀ := spectralFun (fun x : ℝ ↦ if x = 0 then 1 else 0) Zbar
    let Zdag := spectralFun (fun x : ℝ ↦ x⁻¹) Zbar
    (upsilon Zbar H).toMatrix =
      (2 : ℝ) • (P₀.toMatrix * H.toMatrix * Zdag.toMatrix * H.toMatrix * P₀.toMatrix) := by
  dsimp only [upsilon]; rw [SymmFrobenius.toMatrix_ofIsSymm]; congr!

/-- Orthogonal equivariance of `upsilon`. -/
theorem upsilon_conjOrth [DecidableEq n] (Q : orthogonalGroup n ℝ) (Zbar H : SymmFrobenius n) :
    upsilon (conjOrth Q Zbar) (conjOrth Q H) = conjOrth Q (upsilon Zbar H) := by
  apply SymmFrobenius.toMatrix_injective
  simp only [conjOrth_toMatrix, upsilon_def, spectralFun_conjOrth]
  set P₀ := spectralFun (fun x : ℝ ↦ if x = 0 then 1 else 0) Zbar
  set Zdag := spectralFun (fun x : ℝ ↦ x⁻¹) Zbar
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Q.1ᵀ Q.1, orth_transpose_mul, Matrix.one_mul]

/-- Positive and signed 2-homogeneity of `upsilon` in `H`. -/
theorem upsilon_smul (Zbar H : SymmFrobenius n) (t : ℝ) :
    upsilon Zbar (t • H) = t ^ 2 • upsilon Zbar H := by
  classical
  apply SymmFrobenius.toMatrix_injective
  simp only [map_smul, upsilon_def]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1; ring

/-- Diagonal-coordinate entry formula for `upsilon` (`eq:soa:Upsilon`). -/
theorem toMatrix_upsilon_diag [DecidableEq n] (d : n → ℝ) (H : SymmFrobenius n) (i j : n) :
    (upsilon (diagSymm d) H).toMatrix i j =
      if d i = 0 ∧ d j = 0 then
        2 * ∑ k ∈ Finset.univ.filter (fun k ↦ d k ≠ 0),
          (1 / d k) * H.toMatrix i k * H.toMatrix k j
      else 0 := by
  rw [upsilon_def, spectralFun_diag, spectralFun_diag, toMatrix_diagSymm, toMatrix_diagSymm,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Function.comp_apply]
  by_cases hi : d i = 0
  · by_cases hj : d j = 0
    · simp only [hi, hj, and_self, ↓reduceIte, one_mul, mul_one, Finset.sum_filter]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : d k = 0
      · simp [hk]
      · simp only [hk, ne_eq, not_false_eq_true, ↓reduceIte, one_div, mul_assoc]; ring
    · simp [hi, hj]
  · simp [hi]

/-- `upsilon (diagSymm d) H` cancels the Schur complement in `schurZeroBlock`. -/
@[simp] theorem schurZeroBlock_upsilon [DecidableEq n] (d : n → ℝ) (H : SymmFrobenius n) :
    schurZeroBlock d H (upsilon (diagSymm d) H) = 0 := by
  ext i j
  rw [toMatrix_schurZeroBlock_apply, toMatrix_upsilon_diag, map_zero, Matrix.zero_apply]
  simp only [i.2, j.2, and_self, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hdk : d k ≠ 0 := (Finset.mem_filter.mp hk).2
  field_simp [hdk]; ring

/-- Adding `upsilon (diagSymm d) H` reduces `schurZeroBlock d H` to the `(0, 0)` block of `W`. -/
@[simp] theorem schurZeroBlock_add_upsilon [DecidableEq n] (d : n → ℝ) (H W : SymmFrobenius n) :
    schurZeroBlock d H (W + upsilon (diagSymm d) H) = principalSubmatrix (fun k ↦ d k = 0) W := by
  ext i j
  rw [toMatrix_schurZeroBlock_apply, map_add, Matrix.add_apply, toMatrix_principalSubmatrix_apply]
  have h0 := congrArg (fun X ↦ X.toMatrix i j) (schurZeroBlock_upsilon d H)
  rw [toMatrix_schurZeroBlock_apply, map_zero, Matrix.zero_apply] at h0
  linarith

end UpsilonOperator

/-! ### 2. Decomposition operators $\mathcal{E}$, $\mathcal{E}^\perp$, $\Theta$, $\Theta^\perp$ -/

section SecondOrderDecomposition
variable {n : Type*} [Fintype n]

/-- Constant drift part $\mathcal{E}(\bar{Z}, H) = \Pi_+''(\bar{Z}; H, \Upsilon(\bar{Z}, H))$
(`eq:soa:calE`). -/
noncomputable def calE (Zbar H : SymmFrobenius n) : SymmFrobenius n :=
  secondDirDeriv SymmFrobenius.posPart Zbar H (upsilon Zbar H)

lemma calE_def (Zbar H : SymmFrobenius n) :
    calE Zbar H = secondDirDeriv SymmFrobenius.posPart Zbar H (upsilon Zbar H) := by rfl

/-- Complementary constant drift part
$\mathcal{E}^\perp(\bar{Z}, H) = \Pi_-''(\bar{Z}; H, \Upsilon(\bar{Z}, H))$ (`eq:soa:calE`). -/
noncomputable def calEP (Zbar H : SymmFrobenius n) : SymmFrobenius n :=
  secondDirDeriv SymmFrobenius.negPart Zbar H (upsilon Zbar H)

lemma calEP_def (Zbar H : SymmFrobenius n) :
    calEP Zbar H = secondDirDeriv SymmFrobenius.negPart Zbar H (upsilon Zbar H) := by rfl

/-- Shifted homogeneous second-order operator $\Theta(\bar{Z}, H; W)$ (`eq:soa:Theta`). -/
noncomputable def thetaPos (Zbar H W : SymmFrobenius n) : SymmFrobenius n :=
  secondDirDeriv SymmFrobenius.posPart Zbar H (W + upsilon Zbar H) - calE Zbar H

lemma thetaPos_def (Zbar H W : SymmFrobenius n) :
    thetaPos Zbar H W =
      secondDirDeriv SymmFrobenius.posPart Zbar H (W + upsilon Zbar H) - calE Zbar H := by rfl

/-- Complementary shifted homogeneous second-order operator $\Theta^\perp(\bar{Z}, H; W)$
(`eq:soa:Theta`). -/
noncomputable def thetaNeg (Zbar H W : SymmFrobenius n) : SymmFrobenius n :=
  secondDirDeriv SymmFrobenius.negPart Zbar H (W + upsilon Zbar H) - calEP Zbar H

lemma thetaNeg_def (Zbar H W : SymmFrobenius n) :
    thetaNeg Zbar H W =
      secondDirDeriv SymmFrobenius.negPart Zbar H (W + upsilon Zbar H) - calEP Zbar H := by rfl

/-- First identity of `eq:soa:relation-Theta-calE`:
$\Pi_+''(\bar{Z}; H, W) = \Theta(\bar{Z}, H; W - \Upsilon) + \mathcal{E}(\bar{Z}, H)$. -/
theorem secondDirDeriv_posPart_eq_thetaPos_add_calE (Zbar H W : SymmFrobenius n) :
    secondDirDeriv SymmFrobenius.posPart Zbar H W =
      thetaPos Zbar H (W - upsilon Zbar H) + calE Zbar H := by
  rw [thetaPos_def, sub_add_cancel, sub_add_cancel]

/-- Second identity of `eq:soa:relation-Theta-calE`:
$\Pi_-''(\bar{Z}; H, W) = \Theta^\perp(\bar{Z}, H; W - \Upsilon) + \mathcal{E}^\perp(\bar{Z}, H)$.
-/
theorem secondDirDeriv_negPart_eq_thetaNeg_add_calEP (Zbar H W : SymmFrobenius n) :
    secondDirDeriv SymmFrobenius.negPart Zbar H W =
      thetaNeg Zbar H (W - upsilon Zbar H) + calEP Zbar H := by
  rw [thetaNeg_def, sub_add_cancel, sub_add_cancel]

/-- Fourth identity of `eq:soa:relation-Theta-calE`: $\mathcal{E} + \mathcal{E}^\perp = \Upsilon$.
-/
theorem calE_add_calEP (Zbar H : SymmFrobenius n) :
    calE Zbar H + calEP Zbar H = upsilon Zbar H := by
  rw [calE_def, calEP_def, secondDirDeriv_posPart_add_negPart]

/-- Third identity of `eq:soa:relation-Theta-calE`: $\Theta(W) + \Theta^\perp(W) = W$. -/
theorem thetaPos_add_thetaNeg (Zbar H W : SymmFrobenius n) :
    thetaPos Zbar H W + thetaNeg Zbar H W = W := by
  rw [thetaPos_def, thetaNeg_def]
  have h1 := secondDirDeriv_posPart_add_negPart Zbar H (W + upsilon Zbar H)
  have h2 := calE_add_calEP Zbar H
  calc secondDirDeriv SymmFrobenius.posPart Zbar H (W + upsilon Zbar H) - calE Zbar H +
        (secondDirDeriv SymmFrobenius.negPart Zbar H (W + upsilon Zbar H) - calEP Zbar H)
      = (secondDirDeriv SymmFrobenius.posPart Zbar H (W + upsilon Zbar H) +
          secondDirDeriv SymmFrobenius.negPart Zbar H (W + upsilon Zbar H)) -
        (calE Zbar H + calEP Zbar H) := by abel
    _ = W + upsilon Zbar H - upsilon Zbar H := by rw [h1, h2]
    _ = W := add_sub_cancel_right W (upsilon Zbar H)

@[simp] theorem thetaPos_zero (Zbar H : SymmFrobenius n) : thetaPos Zbar H 0 = 0 := by
  rw [thetaPos_def, zero_add, ← calE_def, sub_self]

@[simp] theorem thetaNeg_zero (Zbar H : SymmFrobenius n) : thetaNeg Zbar H 0 = 0 := by
  rw [thetaNeg_def, zero_add, ← calEP_def, sub_self]

/-- Orthogonal equivariance of `calE`. -/
theorem calE_conjOrth [DecidableEq n] (Q : orthogonalGroup n ℝ) (Zbar H : SymmFrobenius n) :
    calE (conjOrth Q Zbar) (conjOrth Q H) = conjOrth Q (calE Zbar H) := by
  rw [calE_def, calE_def, upsilon_conjOrth, secondDirDeriv_posPart_conjOrth,
    conjOrth_inv_conjOrth, conjOrth_inv_conjOrth]

/-- Orthogonal equivariance of `calEP`. -/
theorem calEP_conjOrth [DecidableEq n] (Q : orthogonalGroup n ℝ) (Zbar H : SymmFrobenius n) :
    calEP (conjOrth Q Zbar) (conjOrth Q H) = conjOrth Q (calEP Zbar H) := by
  rw [calEP_def, calEP_def, upsilon_conjOrth, secondDirDeriv_negPart_conjOrth,
    conjOrth_inv_conjOrth, conjOrth_inv_conjOrth]

/-- Orthogonal equivariance of `thetaPos`. -/
theorem thetaPos_conjOrth [DecidableEq n] (Q : orthogonalGroup n ℝ) (Zbar H W : SymmFrobenius n) :
    thetaPos (conjOrth Q Zbar) (conjOrth Q H) (conjOrth Q W) =
      conjOrth Q (thetaPos Zbar H W) := by
  rw [thetaPos_def, thetaPos_def, upsilon_conjOrth, ← conjOrth_add,
    secondDirDeriv_posPart_conjOrth, conjOrth_inv_conjOrth, conjOrth_inv_conjOrth,
    calE_conjOrth, conjOrth_sub]

/-- Orthogonal equivariance of `thetaNeg`. -/
theorem thetaNeg_conjOrth [DecidableEq n] (Q : orthogonalGroup n ℝ) (Zbar H W : SymmFrobenius n) :
    thetaNeg (conjOrth Q Zbar) (conjOrth Q H) (conjOrth Q W) =
      conjOrth Q (thetaNeg Zbar H W) := by
  rw [thetaNeg_def, thetaNeg_def, upsilon_conjOrth, ← conjOrth_add,
    secondDirDeriv_negPart_conjOrth, conjOrth_inv_conjOrth, conjOrth_inv_conjOrth,
    calEP_conjOrth, conjOrth_sub]

/-! #### Diagonal block formulas for `thetaPos` and `thetaNeg` (`eq:soa:Theta`) -/

@[simp] theorem toMatrix_thetaPos_diag_pos_pos [DecidableEq n] (d : n → ℝ)
    (H W : SymmFrobenius n) {i j : n} (hi : 0 < d i) (hj : 0 < d j) :
    (thetaPos (diagSymm d) H W).toMatrix i j = W.toMatrix i j := by
  rw [thetaPos_def, calE_def, map_sub, Matrix.sub_apply, secondDirDeriv_posPart_diag,
    secondDirDeriv_posPart_diag, toMatrix_posPartSecondDerivDiag_pos_pos d H _ hi hj,
    toMatrix_posPartSecondDerivDiag_pos_pos d H _ hi hj, map_add, Matrix.add_apply]; ring

@[simp] theorem toMatrix_thetaPos_diag_pos_zero [DecidableEq n] (d : n → ℝ)
    (H W : SymmFrobenius n) {i j : n} (hi : 0 < d i) (hj : d j = 0) :
    (thetaPos (diagSymm d) H W).toMatrix i j = W.toMatrix i j := by
  rw [thetaPos_def, calE_def, map_sub, Matrix.sub_apply, secondDirDeriv_posPart_diag,
    secondDirDeriv_posPart_diag, toMatrix_posPartSecondDerivDiag_pos_zero d H _ hi hj,
    toMatrix_posPartSecondDerivDiag_pos_zero d H _ hi hj, map_add, Matrix.add_apply]; ring

@[simp] theorem toMatrix_thetaPos_diag_zero_pos [DecidableEq n] (d : n → ℝ)
    (H W : SymmFrobenius n) {i j : n} (hi : d i = 0) (hj : 0 < d j) :
    (thetaPos (diagSymm d) H W).toMatrix i j = W.toMatrix i j := by
  rw [thetaPos_def, calE_def, map_sub, Matrix.sub_apply, secondDirDeriv_posPart_diag,
    secondDirDeriv_posPart_diag, toMatrix_posPartSecondDerivDiag_zero_pos d H _ hi hj,
    toMatrix_posPartSecondDerivDiag_zero_pos d H _ hi hj, map_add, Matrix.add_apply]; ring

@[simp] theorem toMatrix_thetaPos_diag_pos_neg [DecidableEq n] (d : n → ℝ)
    (H W : SymmFrobenius n) {i j : n} (hi : 0 < d i) (hj : d j < 0) :
    (thetaPos (diagSymm d) H W).toMatrix i j = (d i / (d i - d j)) * W.toMatrix i j := by
  rw [thetaPos_def, calE_def, map_sub, Matrix.sub_apply, secondDirDeriv_posPart_diag,
    secondDirDeriv_posPart_diag, toMatrix_posPartSecondDerivDiag_pos_neg d H _ hi hj,
    toMatrix_posPartSecondDerivDiag_pos_neg d H _ hi hj, map_add, Matrix.add_apply]; ring

@[simp] theorem toMatrix_thetaPos_diag_neg_pos [DecidableEq n] (d : n → ℝ)
    (H W : SymmFrobenius n) {i j : n} (hi : d i < 0) (hj : 0 < d j) :
    (thetaPos (diagSymm d) H W).toMatrix i j = (d j / (d j - d i)) * W.toMatrix i j := by
  rw [thetaPos_def, calE_def, map_sub, Matrix.sub_apply, secondDirDeriv_posPart_diag,
    secondDirDeriv_posPart_diag, toMatrix_posPartSecondDerivDiag_neg_pos d H _ hi hj,
    toMatrix_posPartSecondDerivDiag_neg_pos d H _ hi hj, map_add, Matrix.add_apply]; ring

@[simp] theorem toMatrix_thetaPos_diag_zero_zero [DecidableEq n] (d : n → ℝ)
    (H W : SymmFrobenius n) {i j : n} (hi : d i = 0) (hj : d j = 0) :
    (thetaPos (diagSymm d) H W).toMatrix i j =
      (firstDirDeriv SymmFrobenius.posPart (principalSubmatrix (fun m ↦ d m = 0) H)
        (principalSubmatrix (fun m ↦ d m = 0) W)).toMatrix ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [thetaPos_def, calE_def, map_sub, Matrix.sub_apply, secondDirDeriv_posPart_diag,
    secondDirDeriv_posPart_diag, toMatrix_posPartSecondDerivDiag_zero_zero d H _ hi hj,
    toMatrix_posPartSecondDerivDiag_zero_zero d H _ hi hj, schurZeroBlock_add_upsilon,
    schurZeroBlock_upsilon, firstDirDeriv_posPart_zero_dir, map_zero, Matrix.zero_apply]; ring

@[simp] theorem toMatrix_thetaPos_diag_zero_neg [DecidableEq n] (d : n → ℝ)
    (H W : SymmFrobenius n) {i j : n} (hi : d i = 0) (hj : d j < 0) :
    (thetaPos (diagSymm d) H W).toMatrix i j = 0 := by
  rw [thetaPos_def, calE_def, map_sub, Matrix.sub_apply, secondDirDeriv_posPart_diag,
    secondDirDeriv_posPart_diag, toMatrix_posPartSecondDerivDiag_zero_neg d H _ hi hj,
    toMatrix_posPartSecondDerivDiag_zero_neg d H _ hi hj, sub_self]

@[simp] theorem toMatrix_thetaPos_diag_neg_zero [DecidableEq n] (d : n → ℝ)
    (H W : SymmFrobenius n) {i j : n} (hi : d i < 0) (hj : d j = 0) :
    (thetaPos (diagSymm d) H W).toMatrix i j = 0 := by
  rw [thetaPos_def, calE_def, map_sub, Matrix.sub_apply, secondDirDeriv_posPart_diag,
    secondDirDeriv_posPart_diag, toMatrix_posPartSecondDerivDiag_neg_zero d H _ hi hj,
    toMatrix_posPartSecondDerivDiag_neg_zero d H _ hi hj, sub_self]

@[simp] theorem toMatrix_thetaPos_diag_neg_neg [DecidableEq n] (d : n → ℝ)
    (H W : SymmFrobenius n) {i j : n} (hi : d i < 0) (hj : d j < 0) :
    (thetaPos (diagSymm d) H W).toMatrix i j = 0 := by
  rw [thetaPos_def, calE_def, map_sub, Matrix.sub_apply, secondDirDeriv_posPart_diag,
    secondDirDeriv_posPart_diag, toMatrix_posPartSecondDerivDiag_neg_neg d H _ hi hj,
    toMatrix_posPartSecondDerivDiag_neg_neg d H _ hi hj, sub_self]

private lemma toMatrix_thetaNeg_eq_sub (Zbar H W : SymmFrobenius n) (i j : n) :
    (thetaNeg Zbar H W).toMatrix i j = W.toMatrix i j - (thetaPos Zbar H W).toMatrix i j := by
  have h := congrArg (fun X ↦ X.toMatrix i j) (thetaPos_add_thetaNeg Zbar H W)
  rw [map_add, Matrix.add_apply] at h; linarith

@[simp] theorem toMatrix_thetaNeg_diag_pos_pos [DecidableEq n] (d : n → ℝ)
    (H W : SymmFrobenius n) {i j : n} (hi : 0 < d i) (hj : 0 < d j) :
    (thetaNeg (diagSymm d) H W).toMatrix i j = 0 := by
  rw [toMatrix_thetaNeg_eq_sub, toMatrix_thetaPos_diag_pos_pos d H W hi hj, sub_self]

@[simp] theorem toMatrix_thetaNeg_diag_pos_zero [DecidableEq n] (d : n → ℝ)
    (H W : SymmFrobenius n) {i j : n} (hi : 0 < d i) (hj : d j = 0) :
    (thetaNeg (diagSymm d) H W).toMatrix i j = 0 := by
  rw [toMatrix_thetaNeg_eq_sub, toMatrix_thetaPos_diag_pos_zero d H W hi hj, sub_self]

@[simp] theorem toMatrix_thetaNeg_diag_zero_pos [DecidableEq n] (d : n → ℝ)
    (H W : SymmFrobenius n) {i j : n} (hi : d i = 0) (hj : 0 < d j) :
    (thetaNeg (diagSymm d) H W).toMatrix i j = 0 := by
  rw [toMatrix_thetaNeg_eq_sub, toMatrix_thetaPos_diag_zero_pos d H W hi hj, sub_self]

@[simp] theorem toMatrix_thetaNeg_diag_pos_neg [DecidableEq n] (d : n → ℝ)
    (H W : SymmFrobenius n) {i j : n} (hi : 0 < d i) (hj : d j < 0) :
    (thetaNeg (diagSymm d) H W).toMatrix i j = (-d j / (d i - d j)) * W.toMatrix i j := by
  rw [toMatrix_thetaNeg_eq_sub, toMatrix_thetaPos_diag_pos_neg d H W hi hj]
  field_simp [show d i - d j ≠ 0 by linarith]; ring

@[simp] theorem toMatrix_thetaNeg_diag_neg_pos [DecidableEq n] (d : n → ℝ)
    (H W : SymmFrobenius n) {i j : n} (hi : d i < 0) (hj : 0 < d j) :
    (thetaNeg (diagSymm d) H W).toMatrix i j = (-d i / (d j - d i)) * W.toMatrix i j := by
  rw [toMatrix_thetaNeg_eq_sub, toMatrix_thetaPos_diag_neg_pos d H W hi hj]
  field_simp [show d j - d i ≠ 0 by linarith]; ring

@[simp] theorem toMatrix_thetaNeg_diag_zero_zero [DecidableEq n] (d : n → ℝ)
    (H W : SymmFrobenius n) {i j : n} (hi : d i = 0) (hj : d j = 0) :
    (thetaNeg (diagSymm d) H W).toMatrix i j =
      (firstDirDeriv SymmFrobenius.negPart (principalSubmatrix (fun m ↦ d m = 0) H)
        (principalSubmatrix (fun m ↦ d m = 0) W)).toMatrix ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [toMatrix_thetaNeg_eq_sub, toMatrix_thetaPos_diag_zero_zero d H W hi hj]
  have h := congrArg (fun X ↦ X.toMatrix ⟨i, hi⟩ ⟨j, hj⟩)
    (firstDirDeriv_posPart_add_negPart (principalSubmatrix (fun m ↦ d m = 0) H)
      (principalSubmatrix (fun m ↦ d m = 0) W))
  rw [map_add, Matrix.add_apply, toMatrix_principalSubmatrix_apply] at h; linarith

@[simp] theorem toMatrix_thetaNeg_diag_zero_neg [DecidableEq n] (d : n → ℝ)
    (H W : SymmFrobenius n) {i j : n} (hi : d i = 0) (hj : d j < 0) :
    (thetaNeg (diagSymm d) H W).toMatrix i j = W.toMatrix i j := by
  rw [toMatrix_thetaNeg_eq_sub, toMatrix_thetaPos_diag_zero_neg d H W hi hj, sub_zero]

@[simp] theorem toMatrix_thetaNeg_diag_neg_zero [DecidableEq n] (d : n → ℝ)
    (H W : SymmFrobenius n) {i j : n} (hi : d i < 0) (hj : d j = 0) :
    (thetaNeg (diagSymm d) H W).toMatrix i j = W.toMatrix i j := by
  rw [toMatrix_thetaNeg_eq_sub, toMatrix_thetaPos_diag_neg_zero d H W hi hj, sub_zero]

@[simp] theorem toMatrix_thetaNeg_diag_neg_neg [DecidableEq n] (d : n → ℝ)
    (H W : SymmFrobenius n) {i j : n} (hi : d i < 0) (hj : d j < 0) :
    (thetaNeg (diagSymm d) H W).toMatrix i j = W.toMatrix i j := by
  rw [toMatrix_thetaNeg_eq_sub, toMatrix_thetaPos_diag_neg_neg d H W hi hj, sub_zero]

/-! #### Diagonal block formulas for `calE` and `calEP` under $H_{+-} = 0$ (`eq:soa:calE`) -/

private lemma sum_filter_mul_H_zero (H : SymmFrobenius n)
    (p : n → Prop) [DecidablePred p] (c : n → ℝ) (i j : n)
    (hz : ∀ k, p k → H.toMatrix i k = 0 ∨ H.toMatrix k j = 0) :
    ∑ k ∈ Finset.univ.filter p, c k * H.toMatrix i k * H.toMatrix k j = 0 :=
  Finset.sum_eq_zero fun k hk ↦ by
    rcases hz k (Finset.mem_filter.mp hk).2 with h | h <;> simp [h]

theorem toMatrix_calE_diag_pos_pos [DecidableEq n] (d : n → ℝ) {H : SymmFrobenius n}
    (hpn : ∀ i j, (0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j) → H.toMatrix i j = 0)
    {i j : n} (hi : 0 < d i) (hj : 0 < d j) : (calE (diagSymm d) H).toMatrix i j = 0 := by
  rw [calE_def, secondDirDeriv_posPart_diag, toMatrix_posPartSecondDerivDiag_pos_pos d H _ hi hj,
    toMatrix_upsilon_diag, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hi.ne'),
    sum_filter_mul_H_zero H _ _ i j fun k hk ↦ Or.inl (hpn i k (Or.inl ⟨hi, hk⟩)), mul_zero,
    add_zero]

theorem toMatrix_calE_diag_pos_zero [DecidableEq n] (d : n → ℝ) {H : SymmFrobenius n}
    (hpn : ∀ i j, (0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j) → H.toMatrix i j = 0)
    {i j : n} (hi : 0 < d i) (hj : d j = 0) :
    (calE (diagSymm d) H).toMatrix i j = -(2 / d i) * ∑ k : {k : n // d k = 0},
      H.toMatrix i k.1 * (-principalSubmatrix (fun m ↦ d m = 0) H).posPart.toMatrix k ⟨j, hj⟩ := by
  rw [calE_def, secondDirDeriv_posPart_diag, toMatrix_posPartSecondDerivDiag_pos_zero d H _ hi hj,
    toMatrix_upsilon_diag, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hi.ne'),
    sum_filter_mul_H_zero H _ _ i j fun k hk ↦ Or.inl (hpn i k (Or.inl ⟨hi, hk⟩))]; ring

theorem toMatrix_calE_diag_zero_pos [DecidableEq n] (d : n → ℝ) {H : SymmFrobenius n}
    (hpn : ∀ i j, (0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j) → H.toMatrix i j = 0)
    {i j : n} (hi : d i = 0) (hj : 0 < d j) :
    (calE (diagSymm d) H).toMatrix i j = -(2 / d j) * ∑ k : {k : n // d k = 0},
      (-principalSubmatrix (fun m ↦ d m = 0) H).posPart.toMatrix ⟨i, hi⟩ k * H.toMatrix k.1 j := by
  rw [calE_def, secondDirDeriv_posPart_diag, toMatrix_posPartSecondDerivDiag_zero_pos d H _ hi hj,
    toMatrix_upsilon_diag, ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hj.ne'),
    sum_filter_mul_H_zero H _ _ i j fun k hk ↦ Or.inr (hpn k j (Or.inr ⟨hk, hj⟩))]; ring

theorem toMatrix_calE_diag_pos_neg [DecidableEq n] (d : n → ℝ) {H : SymmFrobenius n}
    (hpn : ∀ i j, (0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j) → H.toMatrix i j = 0)
    {i j : n} (hi : 0 < d i) (hj : d j < 0) :
    (calE (diagSymm d) H).toMatrix i j = 2 * ∑ k ∈ Finset.univ.filter (fun k : n ↦ d k = 0),
      (1 / (d i - d j)) * H.toMatrix i k * H.toMatrix k j := by
  rw [calE_def, secondDirDeriv_posPart_diag, toMatrix_posPartSecondDerivDiag_pos_neg d H _ hi hj,
    toMatrix_upsilon_diag, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hi.ne'),
    sum_filter_mul_H_zero H (fun k ↦ 0 < d k) _ i j fun k hk ↦ Or.inr (hpn k j (Or.inl ⟨hk, hj⟩)),
    sum_filter_mul_H_zero H (fun k ↦ d k < 0) _ i j fun k hk ↦ Or.inl (hpn i k (Or.inl ⟨hi, hk⟩))]
  ring

theorem toMatrix_calE_diag_neg_pos [DecidableEq n] (d : n → ℝ) {H : SymmFrobenius n}
    (hpn : ∀ i j, (0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j) → H.toMatrix i j = 0)
    {i j : n} (hi : d i < 0) (hj : 0 < d j) :
    (calE (diagSymm d) H).toMatrix i j = 2 * ∑ k ∈ Finset.univ.filter (fun k : n ↦ d k = 0),
      (1 / (d j - d i)) * H.toMatrix i k * H.toMatrix k j := by
  rw [calE_def, secondDirDeriv_posPart_diag, toMatrix_posPartSecondDerivDiag_neg_pos d H _ hi hj,
    toMatrix_upsilon_diag, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hi.ne),
    sum_filter_mul_H_zero H (fun k ↦ 0 < d k) _ i j fun k hk ↦ Or.inl (hpn i k (Or.inr ⟨hi, hk⟩)),
    sum_filter_mul_H_zero H (fun k ↦ d k < 0) _ i j fun k hk ↦ Or.inr (hpn k j (Or.inr ⟨hk, hj⟩))]
  ring

theorem toMatrix_calE_diag_zero_zero [DecidableEq n] (d : n → ℝ) (H : SymmFrobenius n)
    {i j : n} (hi : d i = 0) (hj : d j = 0) :
    (calE (diagSymm d) H).toMatrix i j = 2 * ∑ k ∈ Finset.univ.filter (fun k : n ↦ 0 < d k),
      (1 / d k) * H.toMatrix i k * H.toMatrix k j := by
  rw [calE_def, secondDirDeriv_posPart_diag, toMatrix_posPartSecondDerivDiag_zero_zero d H _ hi hj,
    schurZeroBlock_upsilon, firstDirDeriv_posPart_zero_dir, map_zero, Matrix.zero_apply, add_zero]

theorem toMatrix_calE_diag_zero_neg [DecidableEq n] (d : n → ℝ) {H : SymmFrobenius n}
    (hpn : ∀ i j, (0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j) → H.toMatrix i j = 0)
    {i j : n} (hi : d i = 0) (hj : d j < 0) :
    (calE (diagSymm d) H).toMatrix i j = (2 / (-d j)) * ∑ k : {k : n // d k = 0},
      (principalSubmatrix (fun m ↦ d m = 0) H).posPart.toMatrix ⟨i, hi⟩ k * H.toMatrix k.1 j := by
  rw [calE_def, secondDirDeriv_posPart_diag, toMatrix_posPartSecondDerivDiag_zero_neg d H _ hi hj,
    sum_filter_mul_H_zero H _ _ i j fun k hk ↦ Or.inr (hpn k j (Or.inl ⟨hk, hj⟩)), mul_zero,
    zero_add]

theorem toMatrix_calE_diag_neg_zero [DecidableEq n] (d : n → ℝ) {H : SymmFrobenius n}
    (hpn : ∀ i j, (0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j) → H.toMatrix i j = 0)
    {i j : n} (hi : d i < 0) (hj : d j = 0) :
    (calE (diagSymm d) H).toMatrix i j = (2 / (-d i)) * ∑ k : {k : n // d k = 0},
      H.toMatrix i k.1 * (principalSubmatrix (fun m ↦ d m = 0) H).posPart.toMatrix k ⟨j, hj⟩ := by
  rw [calE_def, secondDirDeriv_posPart_diag, toMatrix_posPartSecondDerivDiag_neg_zero d H _ hi hj,
    sum_filter_mul_H_zero H _ _ i j fun k hk ↦ Or.inl (hpn i k (Or.inr ⟨hi, hk⟩)), mul_zero,
    zero_add]

theorem toMatrix_calE_diag_neg_neg [DecidableEq n] (d : n → ℝ) {H : SymmFrobenius n}
    (hpn : ∀ i j, (0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j) → H.toMatrix i j = 0)
    {i j : n} (hi : d i < 0) (hj : d j < 0) : (calE (diagSymm d) H).toMatrix i j = 0 := by
  rw [calE_def, secondDirDeriv_posPart_diag, toMatrix_posPartSecondDerivDiag_neg_neg d H _ hi hj,
    sum_filter_mul_H_zero H _ _ i j fun k hk ↦ Or.inl (hpn i k (Or.inr ⟨hi, hk⟩)), mul_zero]

theorem toMatrix_calEP_diag_pos_pos [DecidableEq n] (d : n → ℝ) {H : SymmFrobenius n}
    (hpn : ∀ i j, (0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j) → H.toMatrix i j = 0)
    {i j : n} (hi : 0 < d i) (hj : 0 < d j) : (calEP (diagSymm d) H).toMatrix i j = 0 := by
  rw [calEP_def, secondDirDeriv_negPart_diag, toMatrix_negPartSecondDerivDiag_pos_pos d H _ hi hj,
    sum_filter_mul_H_zero H _ _ i j fun k hk ↦ Or.inl (hpn i k (Or.inl ⟨hi, hk⟩)), mul_zero]

theorem toMatrix_calEP_diag_pos_zero [DecidableEq n] (d : n → ℝ) {H : SymmFrobenius n}
    (hpn : ∀ i j, (0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j) → H.toMatrix i j = 0)
    {i j : n} (hi : 0 < d i) (hj : d j = 0) :
    (calEP (diagSymm d) H).toMatrix i j = (2 / (-d i)) * ∑ k : {k : n // d k = 0},
      H.toMatrix i k.1 * (principalSubmatrix (fun m ↦ d m = 0) H).negPart.toMatrix k ⟨j, hj⟩ := by
  rw [calEP_def, secondDirDeriv_negPart_diag, toMatrix_negPartSecondDerivDiag_pos_zero d H _ hi hj,
    sum_filter_mul_H_zero H _ _ i j fun k hk ↦ Or.inl (hpn i k (Or.inl ⟨hi, hk⟩)), mul_zero,
    zero_add]

theorem toMatrix_calEP_diag_zero_pos [DecidableEq n] (d : n → ℝ) {H : SymmFrobenius n}
    (hpn : ∀ i j, (0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j) → H.toMatrix i j = 0)
    {i j : n} (hi : d i = 0) (hj : 0 < d j) :
    (calEP (diagSymm d) H).toMatrix i j = (2 / (-d j)) * ∑ k : {k : n // d k = 0},
      (principalSubmatrix (fun m ↦ d m = 0) H).negPart.toMatrix ⟨i, hi⟩ k * H.toMatrix k.1 j := by
  rw [calEP_def, secondDirDeriv_negPart_diag, toMatrix_negPartSecondDerivDiag_zero_pos d H _ hi hj,
    sum_filter_mul_H_zero H _ _ i j fun k hk ↦ Or.inr (hpn k j (Or.inr ⟨hk, hj⟩)), mul_zero,
    zero_add]

theorem toMatrix_calEP_diag_pos_neg [DecidableEq n] (d : n → ℝ) {H : SymmFrobenius n}
    (hpn : ∀ i j, (0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j) → H.toMatrix i j = 0)
    {i j : n} (hi : 0 < d i) (hj : d j < 0) :
    (calEP (diagSymm d) H).toMatrix i j = 2 * ∑ k ∈ Finset.univ.filter (fun k : n ↦ d k = 0),
      (1 / (d j - d i)) * H.toMatrix i k * H.toMatrix k j := by
  rw [calEP_def, secondDirDeriv_negPart_diag, toMatrix_negPartSecondDerivDiag_pos_neg d H _ hi hj,
    toMatrix_upsilon_diag, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hi.ne'),
    sum_filter_mul_H_zero H (fun k ↦ 0 < d k) _ i j fun k hk ↦ Or.inr (hpn k j (Or.inl ⟨hk, hj⟩)),
    sum_filter_mul_H_zero H (fun k ↦ d k < 0) _ i j fun k hk ↦ Or.inl (hpn i k (Or.inl ⟨hi, hk⟩))]
  ring

theorem toMatrix_calEP_diag_neg_pos [DecidableEq n] (d : n → ℝ) {H : SymmFrobenius n}
    (hpn : ∀ i j, (0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j) → H.toMatrix i j = 0)
    {i j : n} (hi : d i < 0) (hj : 0 < d j) :
    (calEP (diagSymm d) H).toMatrix i j = 2 * ∑ k ∈ Finset.univ.filter (fun k : n ↦ d k = 0),
      (1 / (d i - d j)) * H.toMatrix i k * H.toMatrix k j := by
  rw [calEP_def, secondDirDeriv_negPart_diag, toMatrix_negPartSecondDerivDiag_neg_pos d H _ hi hj,
    toMatrix_upsilon_diag, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hi.ne),
    sum_filter_mul_H_zero H (fun k ↦ 0 < d k) _ i j fun k hk ↦ Or.inl (hpn i k (Or.inr ⟨hi, hk⟩)),
    sum_filter_mul_H_zero H (fun k ↦ d k < 0) _ i j fun k hk ↦ Or.inr (hpn k j (Or.inr ⟨hk, hj⟩))]
  ring

theorem toMatrix_calEP_diag_zero_zero [DecidableEq n] (d : n → ℝ) (H : SymmFrobenius n)
    {i j : n} (hi : d i = 0) (hj : d j = 0) :
    (calEP (diagSymm d) H).toMatrix i j = 2 * ∑ k ∈ Finset.univ.filter (fun k : n ↦ d k < 0),
      (1 / d k) * H.toMatrix i k * H.toMatrix k j := by
  rw [calEP_def, secondDirDeriv_negPart_diag, toMatrix_negPartSecondDerivDiag_zero_zero d H _ hi hj,
    schurZeroBlock_upsilon, firstDirDeriv_negPart_zero_dir, map_zero, Matrix.zero_apply, add_zero]

theorem toMatrix_calEP_diag_zero_neg [DecidableEq n] (d : n → ℝ) {H : SymmFrobenius n}
    (hpn : ∀ i j, (0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j) → H.toMatrix i j = 0)
    {i j : n} (hi : d i = 0) (hj : d j < 0) :
    (calEP (diagSymm d) H).toMatrix i j = -(2 / d j) * ∑ k : {k : n // d k = 0},
      (-principalSubmatrix (fun m ↦ d m = 0) H).negPart.toMatrix ⟨i, hi⟩ k * H.toMatrix k.1 j := by
  rw [calEP_def, secondDirDeriv_negPart_diag, toMatrix_negPartSecondDerivDiag_zero_neg d H _ hi hj,
    toMatrix_upsilon_diag, ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hj.ne),
    sum_filter_mul_H_zero H _ _ i j fun k hk ↦ Or.inr (hpn k j (Or.inl ⟨hk, hj⟩))]; ring

theorem toMatrix_calEP_diag_neg_zero [DecidableEq n] (d : n → ℝ) {H : SymmFrobenius n}
    (hpn : ∀ i j, (0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j) → H.toMatrix i j = 0)
    {i j : n} (hi : d i < 0) (hj : d j = 0) :
    (calEP (diagSymm d) H).toMatrix i j = -(2 / d i) * ∑ k : {k : n // d k = 0},
      H.toMatrix i k.1 * (-principalSubmatrix (fun m ↦ d m = 0) H).negPart.toMatrix k ⟨j, hj⟩ := by
  rw [calEP_def, secondDirDeriv_negPart_diag, toMatrix_negPartSecondDerivDiag_neg_zero d H _ hi hj,
    toMatrix_upsilon_diag, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hi.ne),
    sum_filter_mul_H_zero H _ _ i j fun k hk ↦ Or.inl (hpn i k (Or.inr ⟨hi, hk⟩))]; ring

theorem toMatrix_calEP_diag_neg_neg [DecidableEq n] (d : n → ℝ) {H : SymmFrobenius n}
    (hpn : ∀ i j, (0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j) → H.toMatrix i j = 0)
    {i j : n} (hi : d i < 0) (hj : d j < 0) : (calEP (diagSymm d) H).toMatrix i j = 0 := by
  rw [calEP_def, secondDirDeriv_negPart_diag, toMatrix_negPartSecondDerivDiag_neg_neg d H _ hi hj,
    toMatrix_upsilon_diag, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hi.ne),
    sum_filter_mul_H_zero H _ _ i j fun k hk ↦ Or.inl (hpn i k (Or.inr ⟨hi, hk⟩)), mul_zero,
    add_zero]

/-! #### Scaling and homogeneity properties -/

private lemma hasSecondDirDeriv_smul_pos {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G} {z h w : E} {d₁ d₂ : G} {c : ℝ}
    (hc : 0 < c) (hF : HasSecondDirDeriv F z h w d₁ d₂) :
    HasSecondDirDeriv F z (c • h) (c ^ 2 • w) (c • d₁) (c ^ 2 • d₂) := by
  refine ⟨hF.1.smul_dir hc.le, ?_⟩
  have hmul : Tendsto (fun t : ℝ ↦ t * c) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const c).mono_left nhdsWithin_le_nhds,
      Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ mul_pos ht hc⟩
  refine ((hF.2.comp hmul).const_smul (c ^ 2)).congr' <|
    Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_
  simp only [Function.comp_apply, smul_smul]
  rw [show c ^ 2 * ((2⁻¹ : ℝ) * (t * c) ^ 2)⁻¹ = ((2⁻¹ : ℝ) * t ^ 2)⁻¹ by
      field_simp [ht.ne', hc.ne'],
    show t * c = c * t from mul_comm t c,
    show (2⁻¹ : ℝ) * (c * t) ^ 2 = ((2⁻¹ : ℝ) * t ^ 2) * c ^ 2 by ring,
    mul_comm c t, mul_smul, mul_smul, mul_smul]

/-- Scale invariance of `thetaPos` under positive scaling of the first-order direction `H`. -/
theorem thetaPos_smul_dir (Zbar H W : SymmFrobenius n) {t : ℝ} (ht : 0 < t) :
    thetaPos Zbar (t • H) W = thetaPos Zbar H W := by
  classical
  obtain ⟨Q, d, rfl⟩ := exists_conjOrth_eq_diagSymm Zbar
  rw [← conjOrth_conjOrth_inv Q H, ← conjOrth_conjOrth_inv Q W, ← conjOrth_smul,
    thetaPos_conjOrth, thetaPos_conjOrth]
  congr 1; set H' := conjOrth Q⁻¹ H; set W' := conjOrth Q⁻¹ W
  ext i j
  rcases lt_trichotomy (d i) 0 with hi | hi | hi <;>
    rcases lt_trichotomy (d j) 0 with hj | hj | hj
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]
  · rw [toMatrix_thetaPos_diag_zero_zero d _ W' hi hj,
      toMatrix_thetaPos_diag_zero_zero d H' W' hi hj,
      show principalSubmatrix (fun m ↦ d m = 0) (t • H') =
        t • principalSubmatrix (fun m ↦ d m = 0) H' by ext a b; simp,
      firstDirDeriv_posPart_smul_pos _ _ ht]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

/-- Scale invariance of `thetaNeg` under positive scaling of the first-order direction `H`. -/
theorem thetaNeg_smul_dir (Zbar H W : SymmFrobenius n) {t : ℝ} (ht : 0 < t) :
    thetaNeg Zbar (t • H) W = thetaNeg Zbar H W := by
  have h1 := thetaPos_add_thetaNeg Zbar (t • H) W
  rw [thetaPos_smul_dir Zbar H W ht] at h1
  exact add_left_cancel (h1.trans (thetaPos_add_thetaNeg Zbar H W).symm)

/-- Positive 1-homogeneity of `thetaPos` in `W`. -/
theorem thetaPos_smul_arg (Zbar H W : SymmFrobenius n) {s : ℝ} (hs : 0 ≤ s) :
    thetaPos Zbar H (s • W) = s • thetaPos Zbar H W := by
  classical
  obtain ⟨Q, d, rfl⟩ := exists_conjOrth_eq_diagSymm Zbar
  rw [← conjOrth_conjOrth_inv Q H, ← conjOrth_conjOrth_inv Q W, ← conjOrth_smul Q,
    thetaPos_conjOrth, thetaPos_conjOrth, ← conjOrth_smul Q]
  congr 1; set H' := conjOrth Q⁻¹ H; set W' := conjOrth Q⁻¹ W
  ext i j; rw [map_smul, Matrix.smul_apply, smul_eq_mul]
  rcases lt_trichotomy (d i) 0 with hi | hi | hi <;>
    rcases lt_trichotomy (d j) 0 with hj | hj | hj
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]; ring
  · simp [hi, hj]
  · rw [toMatrix_thetaPos_diag_zero_zero d H' _ hi hj,
      toMatrix_thetaPos_diag_zero_zero d H' W' hi hj,
      show principalSubmatrix (fun m ↦ d m = 0) (s • W') =
        s • principalSubmatrix (fun m ↦ d m = 0) W' by ext a b; simp,
      firstDirDeriv_posPart_smul_dir _ _ hs, map_smul, Matrix.smul_apply, smul_eq_mul]
  · simp [hi, hj]
  · simp [hi, hj]; ring
  · simp [hi, hj]
  · simp [hi, hj]

/-- Positive 1-homogeneity of `thetaNeg` in `W`. -/
theorem thetaNeg_smul_arg (Zbar H W : SymmFrobenius n) {s : ℝ} (hs : 0 ≤ s) :
    thetaNeg Zbar H (s • W) = s • thetaNeg Zbar H W := by
  have h1 := thetaPos_add_thetaNeg Zbar H (s • W)
  rw [thetaPos_smul_arg Zbar H W hs] at h1
  have h2 := congrArg (s • ·) (thetaPos_add_thetaNeg Zbar H W)
  rw [smul_add] at h2
  exact add_left_cancel (h1.trans h2.symm)

/-- Positive 2-homogeneity of `calE` in `H`. -/
theorem calE_smul_pos (Zbar H : SymmFrobenius n) {t : ℝ} (ht : 0 < t) :
    calE Zbar (t • H) = t ^ 2 • calE Zbar H := by
  rw [calE_def, calE_def, upsilon_smul]
  exact (hasSecondDirDeriv_smul_pos ht
    (hasSecondDirDeriv_posPart Zbar H (upsilon Zbar H))).secondDirDeriv_eq

/-- Positive 2-homogeneity of `calEP` in `H`. -/
theorem calEP_smul_pos (Zbar H : SymmFrobenius n) {t : ℝ} (ht : 0 < t) :
    calEP Zbar (t • H) = t ^ 2 • calEP Zbar H := by
  rw [calEP_def, calEP_def, upsilon_smul]
  exact (hasSecondDirDeriv_smul_pos ht
    (hasSecondDirDeriv_negPart Zbar H (upsilon Zbar H))).secondDirDeriv_eq

end SecondOrderDecomposition

/-! ### 3. Simplified second-order dynamics, Lemma 3, Theorem 5, Proposition 4, Definition 2 -/

section SecondOrderLimitMap
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Constant drift vector $\Psi_{\text{const}} = -\mathcal{P}_{\mathcal{A}}\mathcal{E} -
\mathcal{P}_{\mathcal{A}^\perp}\mathcal{E}^\perp$ in the simplified second-order dynamics
(`eq:soa:sod-simplified`). -/
noncomputable def StandardSdp.opeP (P : StandardSdp n m) (Zbar H : SymmFrobenius n) :
    SymmFrobenius n :=
  -P.projA (calE Zbar H) - P.projAPerp (calEP Zbar H)

lemma StandardSdp.opeP_def (P : StandardSdp n m) (Zbar H : SymmFrobenius n) :
    P.opeP Zbar H = -P.projA (calE Zbar H) - P.projAPerp (calEP Zbar H) := by rfl

/-- Homogeneous firmly nonexpansive operator
$\mathcal{T}(W) = \mathcal{P}_{\mathcal{A}^\perp}\Theta(W) +
\mathcal{P}_{\mathcal{A}}\Theta^\perp(W)$ (`eq:soa:sod-simplified`). -/
noncomputable def StandardSdp.thetaOp (P : StandardSdp n m) (Zbar H W : SymmFrobenius n) :
    SymmFrobenius n :=
  P.projAPerp (thetaPos Zbar H W) + P.projA (thetaNeg Zbar H W)

lemma StandardSdp.thetaOp_def (P : StandardSdp n m) (Zbar H W : SymmFrobenius n) :
    P.thetaOp Zbar H W = P.projAPerp (thetaPos Zbar H W) + P.projA (thetaNeg Zbar H W) := by rfl

/-- Displacement identity $W - \mathcal{T}(W) = \mathcal{P}_{\mathcal{A}}\Theta(W) +
\mathcal{P}_{\mathcal{A}^\perp}\Theta^\perp(W)$. -/
theorem StandardSdp.sub_thetaOp (P : StandardSdp n m) (Zbar H W : SymmFrobenius n) :
    W - P.thetaOp Zbar H W = P.projA (thetaPos Zbar H W) + P.projAPerp (thetaNeg Zbar H W) := by
  rw [thetaOp_def, P.projAPerp_apply, P.projAPerp_apply]
  have h := thetaPos_add_thetaNeg Zbar H W
  set U := thetaPos Zbar H W; set V := thetaNeg Zbar H W; rw [← h]; abel

/-- Simplified formula for $\delta''(\bar{Z}; H, W)$ (`eq:soa:deltasecond-simplified`). -/
theorem StandardSdp.deltaSecond_eq_theta_sub (P : StandardSdp n m) (Zbar H W : SymmFrobenius n) :
    P.deltaSecond Zbar H W = -P.projA (thetaPos Zbar H (W - upsilon Zbar H)) -
      P.projAPerp (thetaNeg Zbar H (W - upsilon Zbar H)) + P.opeP Zbar H := by
  rw [deltaSecond_def, secondDirDeriv_posPart_eq_thetaPos_add_calE,
    secondDirDeriv_negPart_eq_thetaNeg_add_calEP, opeP_def, map_add, map_add]
  abel

/-- Shifted second-order step identity $\tilde{W}^{(k+1)} = \mathcal{T}(\tilde{W}^{(k)}) + \opeP$
(`eq:soa:sod-simplified`). -/
theorem StandardSdp.secondOrderStep_sub_upsilon (P : StandardSdp n m) (Zbar H W : SymmFrobenius n) :
    P.secondOrderStep Zbar H W - upsilon Zbar H =
      P.thetaOp Zbar H (W - upsilon Zbar H) + P.opeP Zbar H := by
  rw [secondOrderStep_def, deltaSecond_eq_theta_sub]
  have h := P.sub_thetaOp Zbar H (W - upsilon Zbar H)
  set U := thetaPos Zbar H (W - upsilon Zbar H)
  set V := thetaNeg Zbar H (W - upsilon Zbar H)
  have hW : W - upsilon Zbar H = P.thetaOp Zbar H (W - upsilon Zbar H) +
      (P.projA U + P.projAPerp V) := eq_add_of_sub_eq' h
  calc W + (-P.projA U - P.projAPerp V + P.opeP Zbar H) - upsilon Zbar H
      = (W - upsilon Zbar H) + (-P.projA U - P.projAPerp V + P.opeP Zbar H) := by abel
    _ = P.thetaOp Zbar H (W - upsilon Zbar H) + P.opeP Zbar H := by
        conv_lhs => arg 1; rw [hW]
        abel

/-- Cross inner-product monotonicity of `thetaPos` and `thetaNeg` (core estimate of **Lemma 3**,
`lem:soa:sod-firmly-nonexp`). -/
theorem inner_thetaPos_thetaNeg_sub_nonneg (Zbar H U V : SymmFrobenius n) :
    0 ≤ inner ℝ (thetaPos Zbar H U - thetaPos Zbar H V)
      (thetaNeg Zbar H U - thetaNeg Zbar H V) := by
  classical
  obtain ⟨Q, d, rfl⟩ := exists_conjOrth_eq_diagSymm Zbar
  rw [← conjOrth_conjOrth_inv Q H, ← conjOrth_conjOrth_inv Q U, ← conjOrth_conjOrth_inv Q V,
    thetaPos_conjOrth, thetaPos_conjOrth, thetaNeg_conjOrth, thetaNeg_conjOrth,
    ← conjOrth_sub, ← conjOrth_sub, inner_conjOrth]
  set H' := conjOrth Q⁻¹ H; set U' := conjOrth Q⁻¹ U; set V' := conjOrth Q⁻¹ V
  set H0 := principalSubmatrix (fun k ↦ d k = 0) H'
  set U0 := principalSubmatrix (fun k ↦ d k = 0) U'
  set V0 := principalSubmatrix (fun k ↦ d k = 0) V'
  let f : n → n → ℝ := fun i j ↦
    ((thetaPos (diagSymm d) H' U').toMatrix i j - (thetaPos (diagSymm d) H' V').toMatrix i j) *
      ((thetaNeg (diagSymm d) H' U').toMatrix i j - (thetaNeg (diagSymm d) H' V').toMatrix i j)
  have hsplit : inner ℝ (thetaPos (diagSymm d) H' U' - thetaPos (diagSymm d) H' V')
      (thetaNeg (diagSymm d) H' U' - thetaNeg (diagSymm d) H' V') =
      (∑ i : n, ∑ j : n, if d i = 0 ∧ d j = 0 then f i j else 0) +
        (∑ i : n, ∑ j : n, if ¬(d i = 0 ∧ d j = 0) then f i j else 0) := by
    rw [SymmFrobenius.inner_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [map_sub, Matrix.sub_apply, f]; split_ifs <;> ring
  have hzero : ∑ i : n, ∑ j : n, (if d i = 0 ∧ d j = 0 then f i j else 0) =
      inner ℝ (firstDirDeriv SymmFrobenius.posPart H0 U0 -
          firstDirDeriv SymmFrobenius.posPart H0 V0)
        (firstDirDeriv SymmFrobenius.negPart H0 U0 -
          firstDirDeriv SymmFrobenius.negPart H0 V0) := by
    have hrow : ∀ i : n, (∑ j : n, if d i = 0 ∧ d j = 0 then f i j else 0) =
        if d i = 0 then ∑ j : {k : n // d k = 0}, f i j.1 else 0 := fun i ↦ by
      by_cases hi : d i = 0
      · simp only [hi, true_and, ↓reduceIte, ← Finset.sum_filter]
        exact Finset.sum_subtype _ (p := fun k ↦ d k = 0) (by simp) _
      · simp [hi]
    simp_rw [hrow, ← Finset.sum_filter]
    rw [Finset.sum_subtype _ (p := fun k ↦ d k = 0) (by simp) _, SymmFrobenius.inner_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [f, i.2, j.2, H0, U0, V0]
  have hcross : ∀ a b x y : ℝ, 0 < a → b < 0 →
      0 ≤ (a / (a - b) * x - a / (a - b) * y) * (-b / (a - b) * x - -b / (a - b) * y) :=
    fun a b x y ha hb ↦ by
      have hbn : 0 < -b := neg_pos.mpr hb
      rw [show (a / (a - b) * x - a / (a - b) * y) * (-b / (a - b) * x - -b / (a - b) * y) =
          (a * (-b) / (a - b) ^ 2) * (x - y) ^ 2 by
        field_simp [show a - b ≠ 0 by linarith]; ring]; positivity
  have hoff_nonneg : 0 ≤ ∑ i : n, ∑ j : n, if ¬(d i = 0 ∧ d j = 0) then f i j else 0 := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    by_cases h0 : d i = 0 ∧ d j = 0
    · simp [h0]
    · simp only [h0, not_false_eq_true, ↓reduceIte]
      rcases lt_trichotomy (d i) 0 with hi | hi | hi <;>
        rcases lt_trichotomy (d j) 0 with hj | hj | hj
      · simp [f, toMatrix_thetaPos_diag_neg_neg _ _ _ hi hj,
          toMatrix_thetaNeg_diag_neg_neg _ _ _ hi hj]
      · simp [f, toMatrix_thetaPos_diag_neg_zero _ _ _ hi hj,
          toMatrix_thetaNeg_diag_neg_zero _ _ _ hi hj]
      · simpa [f, toMatrix_thetaPos_diag_neg_pos _ _ _ hi hj,
          toMatrix_thetaNeg_diag_neg_pos _ _ _ hi hj] using
          hcross (d j) (d i) (U'.toMatrix i j) (V'.toMatrix i j) hj hi
      · simp [f, toMatrix_thetaPos_diag_zero_neg _ _ _ hi hj,
          toMatrix_thetaNeg_diag_zero_neg _ _ _ hi hj]
      · exact absurd ⟨hi, hj⟩ h0
      · simp [f, toMatrix_thetaPos_diag_zero_pos _ _ _ hi hj,
          toMatrix_thetaNeg_diag_zero_pos _ _ _ hi hj]
      · simpa [f, toMatrix_thetaPos_diag_pos_neg _ _ _ hi hj,
          toMatrix_thetaNeg_diag_pos_neg _ _ _ hi hj] using
          hcross (d i) (d j) (U'.toMatrix i j) (V'.toMatrix i j) hi hj
      · simp [f, toMatrix_thetaPos_diag_pos_zero _ _ _ hi hj,
          toMatrix_thetaNeg_diag_pos_zero _ _ _ hi hj]
      · simp [f, toMatrix_thetaPos_diag_pos_pos _ _ _ hi hj,
          toMatrix_thetaNeg_diag_pos_pos _ _ _ hi hj]
  linarith [hsplit, hzero, inner_firstDirDeriv_posPart_negPart_sub_nonneg H0 U0 V0, hoff_nonneg]

/-- **Lemma 3 (`lem:soa:sod-firmly-nonexp`)**: `P.thetaOp Zbar H` is firmly nonexpansive on
`SymmFrobenius n`. -/
theorem StandardSdp.isFirmlyNonexpansive_thetaOp (P : StandardSdp n m)
    (Zbar H : SymmFrobenius n) :
    ∀ U V : SymmFrobenius n,
      ‖P.thetaOp Zbar H U - P.thetaOp Zbar H V‖ ^ 2 +
        ‖(U - P.thetaOp Zbar H U) - (V - P.thetaOp Zbar H V)‖ ^ 2 ≤
        ‖U - V‖ ^ 2 := by
  intro U V
  set A := thetaPos Zbar H U - thetaPos Zbar H V
  set B := thetaNeg Zbar H U - thetaNeg Zbar H V
  have hAB : A + B = U - V := by
    rw [← thetaPos_add_thetaNeg Zbar H U, ← thetaPos_add_thetaNeg Zbar H V]
    dsimp only [A, B]; abel
  have hT : P.thetaOp Zbar H U - P.thetaOp Zbar H V = P.projAPerp A + P.projA B := by
    simp only [thetaOp_def, A, B, map_sub]; abel
  have hI : (U - P.thetaOp Zbar H U) - (V - P.thetaOp Zbar H V) = P.projA A + P.projAPerp B := by
    simp only [sub_thetaOp, A, B, map_sub]; abel
  have hn1 : ‖P.projAPerp A + P.projA B‖ ^ 2 = ‖P.projAPerp A‖ ^ 2 + ‖P.projA B‖ ^ 2 := by
    rw [norm_add_sq_real, P.inner_projAPerp_projA, mul_zero, add_zero]
  have hn2 : ‖P.projA A + P.projAPerp B‖ ^ 2 = ‖P.projA A‖ ^ 2 + ‖P.projAPerp B‖ ^ 2 := by
    rw [norm_add_sq_real, P.inner_projA_projAPerp, mul_zero, add_zero]
  linarith [hT ▸ hn1, hI ▸ hn2, show ‖U - V‖ ^ 2 = ‖A‖ ^ 2 + 2 * inner ℝ A B + ‖B‖ ^ 2 by
    rw [← hAB, norm_add_sq_real], P.norm_sq_eq_projA_add_projAPerp A,
    P.norm_sq_eq_projA_add_projAPerp B, inner_thetaPos_thetaNeg_sub_nonneg Zbar H U V]

/-- Positive 1-homogeneity of `StandardSdp.thetaOp` in `W`. -/
theorem StandardSdp.thetaOp_smul_nonneg (P : StandardSdp n m) (Zbar H W : SymmFrobenius n)
    {s : ℝ} (hs : 0 ≤ s) : P.thetaOp Zbar H (s • W) = s • P.thetaOp Zbar H W := by
  rw [thetaOp_def, thetaOp_def, thetaPos_smul_arg Zbar H W hs, thetaNeg_smul_arg Zbar H W hs,
    map_smul, map_smul, smul_add]

@[simp] theorem StandardSdp.thetaOp_zero (P : StandardSdp n m) (Zbar H : SymmFrobenius n) :
    P.thetaOp Zbar H 0 = 0 := by
  rw [thetaOp_def, thetaPos_zero, thetaNeg_zero, map_zero, map_zero, add_zero]

/-- Closed convex cone $\mathcal{K}(\bar{Z}, H) = \overline{\mathrm{range}(I - \mathcal{T})}$
(`eq:soa:calK`). -/
noncomputable def StandardSdp.coneK (P : StandardSdp n m) (Zbar H : SymmFrobenius n) :
    ProperCone ℝ (SymmFrobenius n) :=
  MonotoneOperator.closureRangeSubCone (P.isFirmlyNonexpansive_thetaOp Zbar H)
    (fun _ hs W ↦ P.thetaOp_smul_nonneg Zbar H W hs)

lemma StandardSdp.coneK_def (P : StandardSdp n m) (Zbar H : SymmFrobenius n) :
    (P.coneK Zbar H : Set (SymmFrobenius n)) =
      closure (Set.range fun W ↦ W - P.thetaOp Zbar H W) := by rfl

/-- Explicit range characterization of $\mathcal{K}$ (`eq:soa:calK`). -/
theorem StandardSdp.coneK_coe (P : StandardSdp n m) (Zbar H : SymmFrobenius n) :
    (P.coneK Zbar H : Set (SymmFrobenius n)) =
      closure (Set.range fun W ↦ P.projA (thetaPos Zbar H W) + P.projAPerp (thetaNeg Zbar H W)) :=
  by rw [coneK_def]; simp_rw [P.sub_thetaOp Zbar H]

/-- Polar cone $\mathcal{K}^\circ(\bar{Z}, H)$ (`eq:soa:polar-calK`). -/
noncomputable def StandardSdp.coneKP (P : StandardSdp n m) (Zbar H : SymmFrobenius n) :
    ProperCone ℝ (SymmFrobenius n) :=
  (P.coneK Zbar H).polar

lemma StandardSdp.coneKP_def (P : StandardSdp n m) (Zbar H : SymmFrobenius n) :
    P.coneKP Zbar H = (P.coneK Zbar H).polar := by rfl

/-- Characterization of $\mathcal{K}^\circ$ (`eq:soa:polar-calK`). -/
theorem StandardSdp.mem_coneKP_iff (P : StandardSdp n m) (Zbar H Y : SymmFrobenius n) :
    Y ∈ P.coneKP Zbar H ↔
      ∀ W : SymmFrobenius n,
        inner ℝ (P.projA (thetaPos Zbar H W) + P.projAPerp (thetaNeg Zbar H W)) Y ≤ 0 := by
  change Y ∈ (MonotoneOperator.closureRangeSubCone _ _).polar ↔ _
  rw [MonotoneOperator.mem_polar_closureRangeSubCone_iff]
  simp_rw [P.sub_thetaOp Zbar H]

/-- **Definition 2 (`def:soa:mdvZ-dynamics`, `eq:soa:mdvZ-def`)**: Local second-order limit map
$\Psi(\bar{Z}; H) = \Pi_{\mathcal{K}^\circ}(\opeP)$. -/
noncomputable def StandardSdp.mdvZ (P : StandardSdp n m) (Zbar H : SymmFrobenius n) :
    SymmFrobenius n :=
  (P.coneKP Zbar H).proj (P.opeP Zbar H)

lemma StandardSdp.mdvZ_def (P : StandardSdp n m) (Zbar H : SymmFrobenius n) :
    P.mdvZ Zbar H = (P.coneKP Zbar H).proj (P.opeP Zbar H) := by rfl

/-- Moreau-complement formula $\Psi(\bar{Z}; H) = \opeP - \Pi_{\mathcal{K}}(\opeP)$
(`eq:soa:mdvZ`, `eq:soa:mdvZ-def`). -/
theorem StandardSdp.mdvZ_eq_sub_proj_coneK (P : StandardSdp n m) (Zbar H : SymmFrobenius n) :
    P.mdvZ Zbar H = P.opeP Zbar H - (P.coneK Zbar H).proj (P.opeP Zbar H) := by
  rw [mdvZ_def, coneKP_def]
  exact eq_sub_of_add_eq' ((P.coneK Zbar H).add_polar_proj_eq_self (P.opeP Zbar H))

/-- **Definition 2 (`def:soa:mdvZ-dynamics`, `eq:soa:limiting-dynamics-def`)**: One step of the
local second-order limit dynamics $Z \mapsto Z + \frac{1}{2}\Psi(\bar{Z}; Z - \bar{Z})$. -/
noncomputable def StandardSdp.limitDynamicsStep (P : StandardSdp n m) (Zbar Z : SymmFrobenius n) :
    SymmFrobenius n :=
  Z + (1 / 2 : ℝ) • P.mdvZ Zbar (Z - Zbar)

lemma StandardSdp.limitDynamicsStep_def (P : StandardSdp n m) (Zbar Z : SymmFrobenius n) :
    P.limitDynamicsStep Zbar Z = Z + (1 / 2 : ℝ) • P.mdvZ Zbar (Z - Zbar) := by rfl

/-- **Theorem 5 (`thm:soa:mdvZ`, `eq:soa:mdvZ`)** (shifted form): Increments of the shifted
second-order dynamics $\tilde{W}^{(k+1)} = \mathcal{T}(\tilde{W}^{(k)}) + \opeP$ converge to
`P.mdvZ Zbar H`. -/
theorem StandardSdp.tendsto_shifted_secondOrderStep_sub (P : StandardSdp n m)
    (Zbar H W₀ : SymmFrobenius n) :
    let S := fun W ↦ P.thetaOp Zbar H W + P.opeP Zbar H
    Tendsto (fun k ↦ S^[k + 1] W₀ - S^[k] W₀) atTop (𝓝 (P.mdvZ Zbar H)) := by
  dsimp only
  have hS := MonotoneOperator.isFirmlyNonexpansive_add_const
    (P.isFirmlyNonexpansive_thetaOp Zbar H) (P.opeP Zbar H)
  have hlim := MonotoneOperator.tendsto_iterate_succ_sub_neg_minimalDisplacement hS W₀
  have heq := MonotoneOperator.neg_minimalDisplacement_add_const_eq_polar_proj
    (P.isFirmlyNonexpansive_thetaOp Zbar H) (fun _ hs W ↦ P.thetaOp_smul_nonneg Zbar H W hs)
    (P.opeP Zbar H)
  rwa [heq] at hlim

/-- **Theorem 5 (`thm:soa:mdvZ`, `eq:soa:mdvZ`)**: Increments $W^{(k+1)} - W^{(k)}$ of the local
second-order dynamics converge to `P.mdvZ Zbar H` for every initialization `W₀`. -/
theorem StandardSdp.tendsto_secondOrderStep_sub (P : StandardSdp n m)
    (Zbar H W₀ : SymmFrobenius n) :
    Tendsto (fun k ↦ (P.secondOrderStep Zbar H)^[k + 1] W₀ - (P.secondOrderStep Zbar H)^[k] W₀)
      atTop (𝓝 (P.mdvZ Zbar H)) := by
  let S := fun W ↦ P.thetaOp Zbar H W + P.opeP Zbar H
  have hshift : ∀ k : ℕ, (P.secondOrderStep Zbar H)^[k] W₀ - upsilon Zbar H =
      S^[k] (W₀ - upsilon Zbar H) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        P.secondOrderStep_sub_upsilon, ih]
  refine (P.tendsto_shifted_secondOrderStep_sub Zbar H (W₀ - upsilon Zbar H)).congr fun k ↦ ?_
  rw [← hshift (k + 1), ← hshift k]; abel

/-- Positive 2-homogeneity of `StandardSdp.opeP` in `H`. -/
theorem StandardSdp.opeP_smul_pos (P : StandardSdp n m) (Zbar H : SymmFrobenius n) {t : ℝ}
    (ht : 0 < t) : P.opeP Zbar (t • H) = t ^ 2 • P.opeP Zbar H := by
  rw [opeP_def, opeP_def, calE_smul_pos Zbar H ht, calEP_smul_pos Zbar H ht,
    map_smul, map_smul, smul_sub, smul_neg]

/-- Scale invariance of `StandardSdp.thetaOp` under positive scaling of `H`. -/
theorem StandardSdp.thetaOp_smul_dir (P : StandardSdp n m) (Zbar H W : SymmFrobenius n) {t : ℝ}
    (ht : 0 < t) : P.thetaOp Zbar (t • H) W = P.thetaOp Zbar H W := by
  rw [thetaOp_def, thetaOp_def, thetaPos_smul_dir Zbar H W ht, thetaNeg_smul_dir Zbar H W ht]

/-- **Proposition 4 (`prop:soa:mdvZ-2-homogeneity`)**, cone invariance: $\mathcal{K}(\bar{Z}, t H) =
\mathcal{K}(\bar{Z}, H)$ for $t > 0$. -/
theorem StandardSdp.coneK_smul_pos (P : StandardSdp n m) (Zbar H : SymmFrobenius n) {t : ℝ}
    (ht : 0 < t) : P.coneK Zbar (t • H) = P.coneK Zbar H := by
  apply SetLike.coe_injective
  rw [coneK_def, coneK_def]
  simp_rw [P.thetaOp_smul_dir Zbar H _ ht]

/-- **Proposition 4 (`prop:soa:mdvZ-2-homogeneity`)**, polar cone invariance:
$\mathcal{K}^\circ(\bar{Z}, t H) = \mathcal{K}^\circ(\bar{Z}, H)$ for $t > 0$. -/
theorem StandardSdp.coneKP_smul_pos (P : StandardSdp n m) (Zbar H : SymmFrobenius n) {t : ℝ}
    (ht : 0 < t) : P.coneKP Zbar (t • H) = P.coneKP Zbar H := by
  rw [coneKP_def, coneKP_def, P.coneK_smul_pos Zbar H ht]

/-- **Proposition 4 (`prop:soa:mdvZ-2-homogeneity`)**: Positive 2-homogeneity of the local
second-order limit map, $\Psi(\bar{Z}; t H) = t^2 \Psi(\bar{Z}; H)$ for $t > 0$. -/
theorem StandardSdp.mdvZ_smul_pos (P : StandardSdp n m) (Zbar H : SymmFrobenius n) {t : ℝ}
    (ht : 0 < t) : P.mdvZ Zbar (t • H) = t ^ 2 • P.mdvZ Zbar H := by
  rw [mdvZ_def, mdvZ_def, P.coneKP_smul_pos Zbar H ht, P.opeP_smul_pos Zbar H ht,
    ProperCone.proj_smul_of_nonneg (sq_nonneg t)]

/-! #### Orthogonal equivariance -/

/-- Orthogonal equivariance of `StandardSdp.opeP`. -/
theorem StandardSdp.opeP_conjOrth [DecidableEq n] (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) (Zbar H : SymmFrobenius n) :
    (P.conjOrth Q).opeP (arxiv_2602_20103.conjOrth Q⁻¹ Zbar)
      (arxiv_2602_20103.conjOrth Q⁻¹ H) =
      arxiv_2602_20103.conjOrth Q⁻¹ (P.opeP Zbar H) := by
  rw [opeP_def, opeP_def, calE_conjOrth, calEP_conjOrth, conjOrth_projA, conjOrth_projAPerp,
    conjOrth_conjOrth_inv, conjOrth_conjOrth_inv, ← conjOrthLinearIsometryEquiv_apply,
    ← conjOrthLinearIsometryEquiv_apply, ← conjOrthLinearIsometryEquiv_apply, ← map_neg, ← map_sub]

/-- Orthogonal equivariance of `StandardSdp.thetaOp`. -/
theorem StandardSdp.thetaOp_conjOrth [DecidableEq n] (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) (Zbar H W : SymmFrobenius n) :
    (P.conjOrth Q).thetaOp (arxiv_2602_20103.conjOrth Q⁻¹ Zbar)
      (arxiv_2602_20103.conjOrth Q⁻¹ H) (arxiv_2602_20103.conjOrth Q⁻¹ W) =
      arxiv_2602_20103.conjOrth Q⁻¹ (P.thetaOp Zbar H W) := by
  rw [thetaOp_def, thetaOp_def, thetaPos_conjOrth, thetaNeg_conjOrth, conjOrth_projAPerp,
    conjOrth_projA, conjOrth_conjOrth_inv, conjOrth_conjOrth_inv, conjOrth_add]

/-- Orthogonal equivariance of `StandardSdp.coneK`. -/
theorem StandardSdp.coneK_conjOrth [DecidableEq n] (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) (Zbar H : SymmFrobenius n) :
    ((P.conjOrth Q).coneK (arxiv_2602_20103.conjOrth Q⁻¹ Zbar)
      (arxiv_2602_20103.conjOrth Q⁻¹ H) : Set (SymmFrobenius n)) =
      arxiv_2602_20103.conjOrth Q⁻¹ '' (P.coneK Zbar H : Set (SymmFrobenius n)) := by
  rw [coneK_def, coneK_def]
  let e : SymmFrobenius n ≃ₜ SymmFrobenius n := (conjOrthLinearIsometryEquiv Q⁻¹).toHomeomorph
  change closure _ = e '' closure _
  rw [e.image_closure]; congr 1; ext Y
  simp only [Set.mem_range, Set.mem_image, e, LinearIsometryEquiv.coe_toHomeomorph,
    conjOrthLinearIsometryEquiv_apply]
  refine ⟨fun ⟨W, hW⟩ ↦ ⟨arxiv_2602_20103.conjOrth Q W - P.thetaOp Zbar H
      (arxiv_2602_20103.conjOrth Q W), ⟨arxiv_2602_20103.conjOrth Q W, rfl⟩, ?_⟩,
    fun ⟨_, ⟨W, rfl⟩, hY⟩ ↦ ⟨arxiv_2602_20103.conjOrth Q⁻¹ W, ?_⟩⟩
  · rw [conjOrth_sub, conjOrth_inv_conjOrth, ← P.thetaOp_conjOrth Q, conjOrth_inv_conjOrth, hW]
  · rw [P.thetaOp_conjOrth, ← conjOrth_sub, hY]

@[simp] theorem StandardSdp.mem_coneK_conjOrth_iff [DecidableEq n] (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) (Zbar H Y : SymmFrobenius n) :
    Y ∈ (P.conjOrth Q).coneK (arxiv_2602_20103.conjOrth Q⁻¹ Zbar)
      (arxiv_2602_20103.conjOrth Q⁻¹ H) ↔
      arxiv_2602_20103.conjOrth Q Y ∈ P.coneK Zbar H := by
  rw [← SetLike.mem_coe, P.coneK_conjOrth Q Zbar H, Set.mem_image]
  exact ⟨fun ⟨X, hX, hXY⟩ ↦ by rwa [← hXY, conjOrth_conjOrth_inv],
    fun h ↦ ⟨arxiv_2602_20103.conjOrth Q Y, h, conjOrth_inv_conjOrth Q Y⟩⟩

@[simp] theorem StandardSdp.mem_coneKP_conjOrth_iff [DecidableEq n] (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) (Zbar H Y : SymmFrobenius n) :
    Y ∈ (P.conjOrth Q).coneKP (arxiv_2602_20103.conjOrth Q⁻¹ Zbar)
      (arxiv_2602_20103.conjOrth Q⁻¹ H) ↔
      arxiv_2602_20103.conjOrth Q Y ∈ P.coneKP Zbar H := by
  rw [coneKP_def, coneKP_def, ProperCone.mem_polar_iff, ProperCone.mem_polar_iff]
  refine ⟨fun h X hX ↦ ?_, fun h X hX ↦ ?_⟩
  · have h' := h (arxiv_2602_20103.conjOrth Q⁻¹ X)
      ((P.mem_coneK_conjOrth_iff Q Zbar H _).mpr (by rwa [conjOrth_conjOrth_inv]))
    rwa [← inner_conjOrth Q, conjOrth_conjOrth_inv] at h'
  · have h' := h (arxiv_2602_20103.conjOrth Q X) ((P.mem_coneK_conjOrth_iff Q Zbar H X).mp hX)
    rwa [inner_conjOrth] at h'

/-- Orthogonal equivariance of `StandardSdp.coneKP`. -/
theorem StandardSdp.coneKP_conjOrth [DecidableEq n] (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) (Zbar H : SymmFrobenius n) :
    ((P.conjOrth Q).coneKP (arxiv_2602_20103.conjOrth Q⁻¹ Zbar)
      (arxiv_2602_20103.conjOrth Q⁻¹ H) : Set (SymmFrobenius n)) =
      arxiv_2602_20103.conjOrth Q⁻¹ '' (P.coneKP Zbar H : Set (SymmFrobenius n)) := by
  ext Y; simp only [SetLike.mem_coe, mem_coneKP_conjOrth_iff, Set.mem_image]
  exact ⟨fun h ↦ ⟨arxiv_2602_20103.conjOrth Q Y, h, conjOrth_inv_conjOrth Q Y⟩,
    fun ⟨X, hX, hXY⟩ ↦ by rwa [← hXY, conjOrth_conjOrth_inv]⟩

/-- Orthogonal equivariance of `StandardSdp.mdvZ`. -/
theorem StandardSdp.mdvZ_conjOrth [DecidableEq n] (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) (Zbar H : SymmFrobenius n) :
    (P.conjOrth Q).mdvZ (arxiv_2602_20103.conjOrth Q⁻¹ Zbar)
      (arxiv_2602_20103.conjOrth Q⁻¹ H) =
      arxiv_2602_20103.conjOrth Q⁻¹ (P.mdvZ Zbar H) := by
  rw [mdvZ_def, P.opeP_conjOrth Q Zbar H, eq_comm, ProperCone.eq_proj_iff]
  set p := P.mdvZ Zbar H
  have hp_mem : p ∈ P.coneKP Zbar H := (P.coneKP Zbar H).proj_mem (P.opeP Zbar H)
  have hp_orth : inner ℝ (P.opeP Zbar H - p) p = 0 :=
    (P.coneKP Zbar H).inner_sub_proj_self (P.opeP Zbar H)
  have hp_pol : P.opeP Zbar H - p ∈ (P.coneKP Zbar H).polar :=
    (P.coneKP Zbar H).sub_proj_mem_polar (P.opeP Zbar H)
  refine ⟨(P.mem_coneKP_conjOrth_iff Q Zbar H _).mpr (by rwa [conjOrth_conjOrth_inv]),
    by rw [← conjOrth_sub, inner_conjOrth, hp_orth], ?_⟩
  rw [ProperCone.mem_polar_iff]; intro X hX
  rw [← conjOrth_sub, ← inner_conjOrth Q, conjOrth_conjOrth_inv]
  exact ProperCone.mem_polar_iff.mp hp_pol _ ((P.mem_coneKP_conjOrth_iff Q Zbar H X).mp hX)

/-- Orthogonal equivariance of `StandardSdp.limitDynamicsStep`. -/
theorem StandardSdp.limitDynamicsStep_conjOrth [DecidableEq n] (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) (Zbar Z : SymmFrobenius n) :
    (P.conjOrth Q).limitDynamicsStep (arxiv_2602_20103.conjOrth Q⁻¹ Zbar)
      (arxiv_2602_20103.conjOrth Q⁻¹ Z) =
      arxiv_2602_20103.conjOrth Q⁻¹ (P.limitDynamicsStep Zbar Z) := by
  rw [limitDynamicsStep_def, limitDynamicsStep_def, ← conjOrth_sub, P.mdvZ_conjOrth,
    ← conjOrth_smul, ← conjOrth_add]

end SecondOrderLimitMap

end Papers.arxiv_2602_20103
