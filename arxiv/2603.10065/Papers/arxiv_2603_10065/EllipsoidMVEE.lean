module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Moriba Kemessia Jah, "The Epistemic Support-Point Filter: Jaynesian Maximum Entropy Meets
Popperian Falsification — A Possibilistic Minimax-Entropy Optimality Proof",
arXiv:2603.10065 (v1, 2026), https://arxiv.org/abs/2603.10065v2.
Original paper copyright (c) 2026 Moriba Kemessia Jah, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Matrix.UnitarySVD
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Genuine Ellipsoids, Lebesgue Volume, and Minimum-Volume Enclosing Ellipsoids (MVEE)

This module establishes the genuine Euclidean geometry underlying Section 2
and Section 5 of Moriba Kemessia Jah, *The Epistemic Support-Point
Filter: Jaynesian Maximum Entropy Meets Popperian Falsification* (`arXiv:2603.10065v2`):

1. **Ellipsoid sets and exact Lebesgue volume**:
   `ellipsoidSet`, `scaledEllipsoidSet`, `espfUnitBallVolumeConst`
   ($c_n = \pi^{n/2}/\Gamma(n/2+1)$), `espfKappaConst` ($\kappa_n = \log c_n$),
   `ellipsoidVolumeOfShape` ($c_n \sqrt{\det \Pi}$), and the exact Lebesgue-measure theorem
   `volume_scaledEllipsoidSet` proving that
   $\mathrm{Vol}(\{x : (x - c)^\top \Pi^{-1}(x - c) \le r^2\}) = c_n r^n (\det \Pi)^{1/2}$.
2. **Hadamard's inequality, Löwner determinant monotonicity, and VFI spectral bounds**:
   `posDef_det_le_prod_diag` (proved from `TauCeti.Analysis.InnerProductSpace.Gram.Hadamard` and
   orthogonal diagonalization), `posDef_det_le_det_add_posSemidef` and
   `posDef_det_lt_det_add_posSemidef` ($\det A \le \det(A + B)$ with strict inequality for
   $B \ne 0$), and `HasVFISpectralBounds` together with its determinant consequence
   `HasVFISpectralBounds.det_mem_Icc` ($\varepsilon^n \le \det \Pi \le \Lambda^n$).
3. **Genuine Minimum-Volume Enclosing Ellipsoid (MVEE) functionals**:
   `IsEnclosingEllipsoid`, `IsMVEE`, `mveeDet`, and `mveeVolume`, with automatic monotonicity
   `mveeDet_mono` / `mveeVolume_mono` (no by-fiat assignment structure), exact 1D interval MVEE
   computation `isMVEE_oneDim_interval`, and exact $n$D cross-polytope MVEE computation
   `isMVEE_crossPolytope`.
4. **Block-diagonal determinant and log-volume additivity** (Remark 2.4):
   `log_det_fromBlocks_zero_eq_add`, `half_log_det_fromBlocks_zero_eq_add`, and
   `log_ellipsoidVolume_fromBlocks_eq_add`.
-/

public section

noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators Pointwise

namespace Papers.arxiv_2603_10065

/-! ### 1. Unit-ball volume constant, ellipsoid sets, and exact Lebesgue volume -/

section EllipsoidGeometry

/-- The Euclidean unit-ball volume constant $c_n = \pi^{n/2} / \Gamma(n/2 + 1)$. -/
def espfUnitBallVolumeConst (n : ℕ) : ℝ :=
  Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1)

/-- Definitional unfolding of `espfUnitBallVolumeConst`. -/
theorem espfUnitBallVolumeConst_def (n : ℕ) :
    espfUnitBallVolumeConst n = Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) := by
  rw [espfUnitBallVolumeConst]

/-- The unit-ball volume constant $c_n = \pi^{n/2} / \Gamma(n/2 + 1)$ is strictly positive for
every dimension $n \in \mathbb{N}$. -/
theorem espfUnitBallVolumeConst_pos (n : ℕ) : 0 < espfUnitBallVolumeConst n := by
  rw [espfUnitBallVolumeConst_def]
  have hpi : 0 < Real.pi ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have harg : 0 < (n : ℝ) / 2 + 1 := by positivity
  exact div_pos hpi (Real.Gamma_pos_of_pos harg)

/-- The unit-ball volume constant in dimension $1$ equals $2$. -/
theorem espfUnitBallVolumeConst_one : espfUnitBallVolumeConst 1 = 2 := by
  rw [espfUnitBallVolumeConst_def]
  have hhalf : ((1 : ℕ) : ℝ) / 2 + 1 = (1 / 2 : ℝ) + 1 := by norm_num
  rw [hhalf, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hsqrt : Real.pi ^ (((1 : ℕ) : ℝ) / 2) = Real.sqrt Real.pi := by
    rw [Nat.cast_one, Real.sqrt_eq_rpow]
  rw [hsqrt]
  have hpos : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpos]

/-- The logarithmic dimensional volume constant $\kappa_n = \log c_n$. -/
def espfKappaConst (n : ℕ) : ℝ :=
  Real.log (espfUnitBallVolumeConst n)

/-- Definitional unfolding of `espfKappaConst`. -/
theorem espfKappaConst_def (n : ℕ) :
    espfKappaConst n = Real.log (espfUnitBallVolumeConst n) := by
  rw [espfKappaConst]

/-- Exponential identity $\exp(\kappa_n) = c_n$. -/
@[simp]
theorem exp_espfKappaConst (n : ℕ) :
    Real.exp (espfKappaConst n) = espfUnitBallVolumeConst n :=
  Real.exp_log (espfUnitBallVolumeConst_pos n)

/-- In dimension $1$, $\kappa_1 = \log 2 \ne 0$. -/
theorem espfKappaConst_one_ne_zero : espfKappaConst 1 ≠ 0 := by
  rw [espfKappaConst_def, espfUnitBallVolumeConst_one]
  exact (Real.log_pos (by norm_num)).ne'

/-- Volume $V(\Pi) = c_n (\det \Pi)^{1/2}$ of an $n$-dimensional ellipsoid with shape matrix
$\Pi \in \mathrm{Matrix}\ (\mathrm{Fin}\ n)\ (\mathrm{Fin}\ n)\ \mathbb{R}$. -/
def ellipsoidVolumeOfShape {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  espfUnitBallVolumeConst n * Real.sqrt P.det

/-- Definitional unfolding of `ellipsoidVolumeOfShape`. -/
theorem ellipsoidVolumeOfShape_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    ellipsoidVolumeOfShape P = espfUnitBallVolumeConst n * Real.sqrt P.det := by
  rw [ellipsoidVolumeOfShape]

/-- For a positive-definite shape matrix $\Pi \succ 0$, the ellipsoid volume
$V(\Pi) = c_n (\det \Pi)^{1/2}$ is strictly positive. -/
theorem ellipsoidVolumeOfShape_pos {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    0 < ellipsoidVolumeOfShape P := by
  rw [ellipsoidVolumeOfShape_def]
  exact mul_pos (espfUnitBallVolumeConst_pos n) (Real.sqrt_pos.mpr hP.det_pos)

/-- For a positive-definite shape matrix $\Pi \succ 0$, the log-volume decomposes as
$\log V(\Pi) = \frac{1}{2} \log \det \Pi + \kappa_n$. -/
theorem log_ellipsoidVolumeOfShape_eq {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    Real.log (ellipsoidVolumeOfShape P) =
      (1 / 2 : ℝ) * Real.log P.det + espfKappaConst n := by
  rw [ellipsoidVolumeOfShape_def,
    Real.log_mul (espfUnitBallVolumeConst_pos n).ne' (Real.sqrt_pos.mpr hP.det_pos).ne',
    Real.log_sqrt hP.det_pos.le, ← espfKappaConst_def]
  ring

/-- Monotonicity of `ellipsoidVolumeOfShape` with respect to $\det \Pi$ for nonnegative
determinant. -/
theorem ellipsoidVolumeOfShape_le_iff_det_le {n : ℕ}
    {P₁ P₂ : Matrix (Fin n) (Fin n) ℝ} (h₂ : 0 ≤ P₂.det) :
    ellipsoidVolumeOfShape P₁ ≤ ellipsoidVolumeOfShape P₂ ↔ P₁.det ≤ P₂.det := by
  rw [ellipsoidVolumeOfShape_def, ellipsoidVolumeOfShape_def,
    mul_le_mul_iff_right₀ (espfUnitBallVolumeConst_pos n), Real.sqrt_le_sqrt_iff h₂]

/-- Strict monotonicity of `ellipsoidVolumeOfShape` with respect to $\det \Pi$. -/
theorem ellipsoidVolumeOfShape_lt_iff_det_lt {n : ℕ}
    {P₁ P₂ : Matrix (Fin n) (Fin n) ℝ} (h₁ : 0 ≤ P₁.det) :
    ellipsoidVolumeOfShape P₁ < ellipsoidVolumeOfShape P₂ ↔ P₁.det < P₂.det := by
  rw [ellipsoidVolumeOfShape_def, ellipsoidVolumeOfShape_def,
    mul_lt_mul_iff_right₀ (espfUnitBallVolumeConst_pos n), Real.sqrt_lt_sqrt_iff h₁]

/-- Scaled closed ellipsoid in $\mathbb{R}^n$ with center $c$, shape matrix $P$, and radius $r$:
$\{x \in \mathbb{R}^n \mid (x - c)^\top P^{-1} (x - c) \le r^2\}$. -/
def scaledEllipsoidSet {n : ℕ} (c : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    Set (Fin n → ℝ) :=
  {x | (x - c) ⬝ᵥ (P⁻¹ *ᵥ (x - c)) ≤ r ^ 2}

/-- Definitional unfolding of `scaledEllipsoidSet`. -/
theorem scaledEllipsoidSet_def {n : ℕ} (c : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    scaledEllipsoidSet c P r = {x | (x - c) ⬝ᵥ (P⁻¹ *ᵥ (x - c)) ≤ r ^ 2} := by
  rw [scaledEllipsoidSet]

/-- Membership characterization for `scaledEllipsoidSet`. -/
@[simp]
theorem mem_scaledEllipsoidSet_iff {n : ℕ} {c : Fin n → ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {r : ℝ} {x : Fin n → ℝ} :
    x ∈ scaledEllipsoidSet c P r ↔ (x - c) ⬝ᵥ (P⁻¹ *ᵥ (x - c)) ≤ r ^ 2 := by
  rw [scaledEllipsoidSet_def, mem_ofPred_eq]

/-- Unit closed ellipsoid in $\mathbb{R}^n$ with center $c$ and shape matrix $P$:
$\{x \in \mathbb{R}^n \mid (x - c)^\top P^{-1} (x - c) \le 1\}$. -/
def ellipsoidSet {n : ℕ} (c : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℝ) :=
  scaledEllipsoidSet c P 1

/-- Definitional unfolding of `ellipsoidSet`. -/
theorem ellipsoidSet_def {n : ℕ} (c : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    ellipsoidSet c P = {x | (x - c) ⬝ᵥ (P⁻¹ *ᵥ (x - c)) ≤ 1} := by
  simp [ellipsoidSet, scaledEllipsoidSet_def]

/-- Membership characterization for `ellipsoidSet`. -/
@[simp]
theorem mem_ellipsoidSet_iff {n : ℕ} {c : Fin n → ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} :
    x ∈ ellipsoidSet c P ↔ (x - c) ⬝ᵥ (P⁻¹ *ᵥ (x - c)) ≤ 1 := by
  simp [ellipsoidSet, scaledEllipsoidSet_def]

private lemma volume_euclideanClosedBall_pi {n : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    volume {u : Fin n → ℝ | u ⬝ᵥ u ≤ r ^ 2} =
      ENNReal.ofReal (espfUnitBallVolumeConst n * r ^ n) := by
  rcases n with _ | m
  · have huniv : {u : Fin 0 → ℝ | u ⬝ᵥ u ≤ r ^ 2} = Set.univ := by
      ext u
      simp [dotProduct, sq_nonneg]
    have hconst : espfUnitBallVolumeConst 0 = 1 := by
      rw [espfUnitBallVolumeConst_def]
      simp [Real.Gamma_one]
    rw [huniv, hconst, pow_zero, mul_one, ENNReal.ofReal_one, volume_pi, Measure.pi_univ]
    simp
  · have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)) volume volume := by
      simpa [MeasurableEquiv.coe_toLp] using PiLp.volume_preserving_toLp (Fin (m + 1))
    have hpre :
        {u : Fin (m + 1) → ℝ | u ⬝ᵥ u ≤ r ^ 2} =
          (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)) ⁻¹'
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r := by
      ext u
      simp only [mem_ofPred_eq, mem_preimage, Metric.mem_closedBall, dist_zero_right]
      rw [EuclideanSpace.norm_eq]
      have hsum :
          ∑ i : Fin (m + 1), ‖(MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ) u) i‖ ^ 2 = u ⬝ᵥ u := by
        simp [dotProduct, sq, MeasurableEquiv.toLp_apply]
      rw [hsum, Real.sqrt_le_iff]
      exact ⟨fun h ↦ ⟨hr, h⟩, fun h ↦ h.2⟩
    rw [hpre, hmp.measure_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).measurableEmbedding,
      EuclideanSpace.volume_closedBall, Fintype.card_fin]
    have hsqrt_pow : (Real.sqrt Real.pi) ^ (m + 1) = Real.pi ^ (((m + 1 : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
      congr 1
      ring
    rw [hsqrt_pow, ← espfUnitBallVolumeConst_def, ← ENNReal.ofReal_pow hr,
      ← ENNReal.ofReal_mul (pow_nonneg hr (m + 1)), mul_comm]

/-- Exact Lebesgue volume of a scaled closed ellipsoid in $\mathbb{R}^n$:
for any $P \succ 0$, $c \in \mathbb{R}^n$, and $r \ge 0$,
$$\mathrm{Vol}\bigl(\{x : (x - c)^\top P^{-1} (x - c) \le r^2\}\bigr) =
  c_n \, r^n \, (\det P)^{1/2}.$$ -/
theorem volume_scaledEllipsoidSet {n : ℕ} (c : Fin n → ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {r : ℝ} (hr : 0 ≤ r) :
    volume (scaledEllipsoidSet c P r) =
      ENNReal.ofReal (espfUnitBallVolumeConst n * r ^ n * Real.sqrt P.det) := by
  obtain ⟨Q, d, hd_pos, hP_eq⟩ := hP.exists_orthogonal_mul_diagonal_mul_transpose
  have hQ_orth : (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Q.2
  have hQ_orth' : (Q : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp Q.2
  let A : Matrix (Fin n) (Fin n) ℝ :=
    (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal (fun i ↦ Real.sqrt (d i))
  let B : Matrix (Fin n) (Fin n) ℝ :=
    diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ
  have hBA : B * A = 1 := by
    simp only [B, A, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ, hQ_orth, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : Fin n ↦ (Real.sqrt (d i))⁻¹ * Real.sqrt (d i)) = fun _ ↦ 1 := by
      ext i
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd_pos i)).ne'
    rw [h1, Matrix.diagonal_one]
  have hAB : A * B = 1 := by
    simp only [A, B, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagonal _), Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : Fin n ↦ Real.sqrt (d i) * (Real.sqrt (d i))⁻¹) = fun _ ↦ 1 := by
      ext i
      exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd_pos i)).ne'
    rw [h1, Matrix.diagonal_one, Matrix.one_mul, hQ_orth']
  have hPinv : P⁻¹ = Bᵀ * B := by
    rw [hP_eq, Matrix.inv_orthogonal_mul_diagonal_mul_transpose Q (fun i ↦ (hd_pos i).ne')]
    simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
    have hdiag :
        diagonal (fun i ↦ (d i)⁻¹) =
          diagonal (fun i ↦ (Real.sqrt (d i))⁻¹ * (Real.sqrt (d i))⁻¹) := by
      congr 1
      funext i
      rw [← mul_inv, Real.mul_self_sqrt (hd_pos i).le]
    rw [← Matrix.mul_assoc (diagonal _), Matrix.diagonal_mul_diagonal, hdiag]
  have hPdet : P.det = ∏ i : Fin n, d i := by
    rw [hP_eq, Matrix.det_orthogonal_mul_diagonal_mul_transpose]
  have hAdet_abs : |A.det| = Real.sqrt P.det := by
    have hQdet : |(Q : Matrix (Fin n) (Fin n) ℝ).det| = 1 := by
      have hsq : (Q : Matrix (Fin n) (Fin n) ℝ).det ^ 2 = 1 := by
        calc
          (Q : Matrix (Fin n) (Fin n) ℝ).det ^ 2 =
              ((Q : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ).det := by
            rw [Matrix.det_mul, Matrix.det_transpose, sq]
          _ = 1 := by rw [hQ_orth', Matrix.det_one]
      exact sq_eq_one_iff.mp (by simpa [sq_abs] using hsq) |>.elim id (fun h ↦ by
        linarith [abs_nonneg (Q : Matrix (Fin n) (Fin n) ℝ).det])
    have hdiag_nonneg : 0 ≤ ∏ i : Fin n, Real.sqrt (d i) :=
      Finset.prod_nonneg fun i _ ↦ Real.sqrt_nonneg _
    rw [Matrix.det_mul, Matrix.det_diagonal, abs_mul, hQdet, one_mul, abs_of_nonneg hdiag_nonneg,
      hPdet, ← Real.sqrt_prod _ (fun i _ ↦ (hd_pos i).le)]
  have hset :
      scaledEllipsoidSet c P r =
        (fun x : Fin n → ℝ ↦ c + x) '' ((A.toLin') '' {u : Fin n → ℝ | u ⬝ᵥ u ≤ r ^ 2}) := by
    ext x
    simp only [mem_scaledEllipsoidSet_iff, mem_image, mem_ofPred_eq, Matrix.toLin'_apply]
    have hquad : ∀ v : Fin n → ℝ,
        v ⬝ᵥ (P⁻¹ *ᵥ v) = (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
      intro v
      calc
        v ⬝ᵥ (P⁻¹ *ᵥ v) = v ⬝ᵥ ((Bᵀ * B) *ᵥ v) := by rw [hPinv]
        _ = v ⬝ᵥ (Bᵀ *ᵥ (B *ᵥ v)) := by
          rw [← Matrix.mulVec_mulVec (M := Bᵀ) (N := B)]
        _ = (v ᵥ* Bᵀ) ⬝ᵥ (B *ᵥ v) := Matrix.dotProduct_mulVec v Bᵀ (B *ᵥ v)
        _ = (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by rw [Matrix.vecMul_transpose]
    constructor
    · intro hx
      refine ⟨x - c, ⟨B *ᵥ (x - c), ?_, ?_⟩, by abel⟩
      · rwa [← hquad]
      · rw [Matrix.mulVec_mulVec (M := A) (N := B), hAB, Matrix.one_mulVec]
    · rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩
      have hsub : c + A *ᵥ u - c = A *ᵥ u := by abel
      rw [hsub, hquad, Matrix.mulVec_mulVec (M := B) (N := A), hBA, Matrix.one_mulVec]
      exact hu
  rw [hset]
  have hvadd : (fun x : Fin n → ℝ ↦ c + x) '' ((A.toLin') '' {u : Fin n → ℝ | u ⬝ᵥ u ≤ r ^ 2}) =
      c +ᵥ ((A.toLin') '' {u : Fin n → ℝ | u ⬝ᵥ u ≤ r ^ 2}) := rfl
  rw [hvadd, MeasureTheory.measure_vadd,
    MeasureTheory.Measure.addHaar_image_linearMap volume A.toLin',
    LinearMap.det_toLin', hAdet_abs, volume_euclideanClosedBall_pi hr,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  ring

/-- Exact Lebesgue volume of the unit ellipsoid $\{x : (x - c)^\top P^{-1}(x - c) \le 1\}$:
equals `ENNReal.ofReal (ellipsoidVolumeOfShape P)` for every positive-definite $P \succ 0$. -/
theorem volume_ellipsoidSet {n : ℕ} (c : Fin n → ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    volume (ellipsoidSet c P) = ENNReal.ofReal (ellipsoidVolumeOfShape P) := by
  simpa [ellipsoidSet, ellipsoidVolumeOfShape_def] using
    volume_scaledEllipsoidSet c hP zero_le_one

end EllipsoidGeometry

/-! ### 2. Hadamard's inequality, Löwner determinant monotonicity, and VFI spectral bounds -/

section HadamardAndVFI

/-- Hadamard's inequality for real positive-definite matrices:
for any $A \succ 0$, $\det A \le \prod_i A_{ii}$. -/
theorem posDef_det_le_prod_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    A.det ≤ ∏ i : Fin n, A i i := by
  obtain ⟨Q, d, hd_pos, hA_eq⟩ := hA.exists_orthogonal_mul_diagonal_mul_transpose
  let B : Matrix (Fin n) (Fin n) ℝ :=
    diagonal (fun i ↦ Real.sqrt (d i)) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ
  have hBTB : Bᵀ * B = A := by
    rw [hA_eq]
    simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
    have hdiag :
        diagonal (fun i ↦ Real.sqrt (d i) * Real.sqrt (d i)) = diagonal d := by
      congr 1
      funext i
      exact Real.mul_self_sqrt (hd_pos i).le
    rw [← Matrix.mul_assoc (diagonal _), Matrix.diagonal_mul_diagonal, hdiag]
  let v : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ WithLp.toLp 2 (fun i ↦ B i j)
  have hgram : Matrix.gram ℝ v = A := by
    ext i j
    rw [← hBTB, Matrix.gram_apply, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [v, Matrix.transpose_apply, dotProduct, star_trivial]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hnorm : ∀ j : Fin n, ‖v j‖ ^ 2 = A j j := by
    intro j
    have hinner : @inner ℝ _ _ (v j) (v j) = A j j := by
      have := congrFun (congrFun hgram j) j
      simpa [Matrix.gram_apply] using this
    rw [real_inner_self_eq_norm_sq] at hinner
    exact hinner
  have hhad := Matrix.det_gram_le_prod_norm_sq (𝕜 := ℝ) v
  rw [hgram] at hhad
  simpa [hnorm] using hhad

/-- Löwner determinant monotonicity: for any positive-definite $A \succ 0$ and
positive-semidefinite $B \succeq 0$, $\det A \le \det (A + B)$. -/
theorem posDef_det_le_det_add_posSemidef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    A.det ≤ (A + B).det :=
  hA.posSemidef.det_le_det_add hB

/-- Strict Löwner determinant monotonicity: for any positive-definite $A \succ 0$ and
nonzero positive-semidefinite $B \succeq 0$, $\det A < \det (A + B)$. -/
theorem posDef_det_lt_det_add_posSemidef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) (hB0 : B ≠ 0) :
    A.det < (A + B).det := by
  obtain ⟨Q, d, hd_pos, hA_eq⟩ := hA.exists_orthogonal_mul_diagonal_mul_transpose
  have hQ_orth : (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Q.2
  have hQ_orth' : (Q : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp Q.2
  let S : Matrix (Fin n) (Fin n) ℝ :=
    diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ
  let Sinv : Matrix (Fin n) (Fin n) ℝ :=
    (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal (fun i ↦ Real.sqrt (d i))
  have hS_Sinv : S * Sinv = 1 := by
    simp only [S, Sinv, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ, hQ_orth, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : Fin n ↦ (Real.sqrt (d i))⁻¹ * Real.sqrt (d i)) = fun _ ↦ 1 := by
      funext i
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd_pos i)).ne'
    rw [h1, Matrix.diagonal_one]
  have hSinv_S : Sinv * S = 1 := by
    simp only [Sinv, S, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagonal _), Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : Fin n ↦ Real.sqrt (d i) * (Real.sqrt (d i))⁻¹) = fun _ ↦ 1 := by
      funext i
      exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd_pos i)).ne'
    rw [h1, Matrix.diagonal_one, Matrix.one_mul, hQ_orth']
  have hA_fac : A = Sinv * Sinvᵀ := by
    rw [hA_eq]
    simp only [Sinv, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    have hdiag :
        diagonal (fun i ↦ Real.sqrt (d i) * Real.sqrt (d i)) = diagonal d := by
      congr 1
      funext i
      exact Real.mul_self_sqrt (hd_pos i).le
    rw [← Matrix.mul_assoc (diagonal _), Matrix.diagonal_mul_diagonal, hdiag]
  have hSAS : S * A * Sᵀ = 1 := by
    calc
      S * A * Sᵀ = S * (Sinv * Sinvᵀ) * Sᵀ := by rw [hA_fac]
      _ = (S * Sinv) * (Sinvᵀ * Sᵀ) := by
        rw [← Matrix.mul_assoc S Sinv Sinvᵀ, Matrix.mul_assoc (S * Sinv) Sinvᵀ Sᵀ]
      _ = (S * Sinv) * (S * Sinv)ᵀ := by rw [Matrix.transpose_mul S Sinv]
      _ = 1 := by rw [hS_Sinv, Matrix.transpose_one, Matrix.mul_one]
  let C : Matrix (Fin n) (Fin n) ℝ := S * B * Sᵀ
  have hC : C.PosSemidef := by
    have h1 := hB.conjTranspose_mul_mul_same Sᵀ
    have hct : (Sᵀ)ᴴ = S := by
      ext i j
      simp [Matrix.conjTranspose]
    simpa [C, hct] using h1
  have hC0 : C ≠ 0 := by
    intro hzero
    apply hB0
    calc
      B = (Sinv * S) * B * (Sinv * S)ᵀ := by
        rw [hSinv_S, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = Sinv * C * Sinvᵀ := by
        simp only [C, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
  let hCh := hC.isHermitian
  let U : unitaryGroup (Fin n) ℝ := hCh.eigenvectorUnitary
  let ev : Fin n → ℝ := hCh.eigenvalues
  have hspec : C = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal ev *
      (star (U : Matrix (Fin n) (Fin n) ℝ)) := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply] using hCh.spectral_theorem
  have hU_mul : (U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have h1C_det : (1 + C).det = ∏ i : Fin n, (1 + ev i) := by
    have h1C : 1 + C = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal (fun i ↦ 1 + ev i) *
        star (U : Matrix (Fin n) (Fin n) ℝ) := by
      have hdiag : (1 : Matrix (Fin n) (Fin n) ℝ) + diagonal ev =
          diagonal (fun i ↦ 1 + ev i) := by
        rw [← Matrix.diagonal_one, Matrix.diagonal_add]
      calc
        1 + C = (U : Matrix (Fin n) (Fin n) ℝ) * 1 * star (U : Matrix (Fin n) (Fin n) ℝ) +
            (U : Matrix (Fin n) (Fin n) ℝ) * diagonal ev *
              star (U : Matrix (Fin n) (Fin n) ℝ) := by
          rw [Matrix.mul_one, hU_mul, hspec]
        _ = (U : Matrix (Fin n) (Fin n) ℝ) * ((1 : Matrix (Fin n) (Fin n) ℝ) + diagonal ev) *
            star (U : Matrix (Fin n) (Fin n) ℝ) := by
          rw [Matrix.mul_add, Matrix.add_mul]
        _ = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal (fun i ↦ 1 + ev i) *
            star (U : Matrix (Fin n) (Fin n) ℝ) := by
          rw [hdiag]
    rw [h1C, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU_mul,
      Matrix.det_one, one_mul, Matrix.det_diagonal]
  have hex : ∃ i₀ : Fin n, 0 < ev i₀ := by
    by_contra hall
    push Not at hall
    have hev0 : ev = 0 := by
      funext i
      exact le_antisymm (hall i) (hC.eigenvalues_nonneg i)
    apply hC0
    have hdiag0 : diagonal (0 : Fin n → ℝ) = 0 := by
      ext i j
      simp [Matrix.diagonal]
    rw [hspec, hev0, hdiag0, Matrix.mul_zero, Matrix.zero_mul]
  rcases hex with ⟨i₀, hi₀⟩
  have h1C_gt : 1 < (1 + C).det := by
    rw [h1C_det, ← Finset.mul_prod_erase Finset.univ (fun i ↦ 1 + ev i) (Finset.mem_univ i₀)]
    have hrest : (1 : ℝ) ≤ ∏ i ∈ Finset.univ.erase i₀, (1 + ev i) := by
      simpa using Finset.prod_le_prod₀ (s := Finset.univ.erase i₀)
        (f := fun _ ↦ (1 : ℝ)) (g := fun i ↦ 1 + ev i)
        (fun _ _ ↦ zero_le_one) (fun i _ ↦ by linarith [hC.eigenvalues_nonneg i])
    nlinarith
  have hSdet_pos : 0 < S.det ^ 2 := by
    have hne : S.det ≠ 0 := by
      intro h0
      have h1 : (S * Sinv).det = 1 := by rw [hS_Sinv, Matrix.det_one]
      rw [Matrix.det_mul S Sinv, h0, zero_mul] at h1
      exact zero_ne_one h1
    exact sq_pos_of_ne_zero hne
  have hdetA : S.det ^ 2 * A.det = 1 := by
    calc
      S.det ^ 2 * A.det = (S * A * Sᵀ).det := by
        rw [Matrix.det_mul (S * A) Sᵀ, Matrix.det_mul S A, Matrix.det_transpose]
        ring
      _ = 1 := by rw [hSAS, Matrix.det_one]
  have hdetAB : S.det ^ 2 * (A + B).det = (1 + C).det := by
    calc
      S.det ^ 2 * (A + B).det = (S * (A + B) * Sᵀ).det := by
        rw [Matrix.det_mul (S * (A + B)) Sᵀ, Matrix.det_mul S (A + B), Matrix.det_transpose]
        ring
      _ = (S * A * Sᵀ + S * B * Sᵀ).det := by
        rw [Matrix.mul_add, Matrix.add_mul]
      _ = (1 + C).det := by rw [hSAS]
  nlinarith

/-- Geometric non-degeneracy / Volume Floor Invariant (VFI) condition (Definition 2.7(iii)):
the shape matrix $\Pi$ is positive definite and its Rayleigh quotients lie in
$[\varepsilon, \Lambda]$ with $0 < \varepsilon \le \Lambda$. -/
def HasVFISpectralBounds {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (ε Λ : ℝ) : Prop :=
  0 < ε ∧ ε ≤ Λ ∧ P.PosDef ∧
    (∀ v : Fin n → ℝ, ε * (v ⬝ᵥ v) ≤ v ⬝ᵥ (P *ᵥ v)) ∧
    (∀ v : Fin n → ℝ, v ⬝ᵥ (P *ᵥ v) ≤ Λ * (v ⬝ᵥ v))

/-- Definitional unfolding of `HasVFISpectralBounds`. -/
theorem hasVFISpectralBounds_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (ε Λ : ℝ) :
    HasVFISpectralBounds P ε Λ =
      (0 < ε ∧ ε ≤ Λ ∧ P.PosDef ∧
        (∀ v : Fin n → ℝ, ε * (v ⬝ᵥ v) ≤ v ⬝ᵥ (P *ᵥ v)) ∧
        (∀ v : Fin n → ℝ, v ⬝ᵥ (P *ᵥ v) ≤ Λ * (v ⬝ᵥ v))) := by
  rw [HasVFISpectralBounds]

/-- Any positive scalar matrix $c \cdot I_n$ with $\varepsilon \le c \le \Lambda$ and
$\varepsilon > 0$ satisfies the VFI spectral bounds. -/
theorem hasVFISpectralBounds_scalar {n : ℕ}
    {c ε Λ : ℝ} (hε : 0 < ε) (hc₁ : ε ≤ c) (hc₂ : c ≤ Λ) :
    HasVFISpectralBounds (c • (1 : Matrix (Fin n) (Fin n) ℝ)) ε Λ := by
  have hvv : ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ v := fun v ↦
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  refine ⟨hε, hc₁.trans hc₂, (Matrix.PosDef.one (n := Fin n) (R := ℝ)).smul (hε.trans_le hc₁),
    fun v ↦ ?_, fun v ↦ ?_⟩
  · simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc₁ (hvv v)
  · simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc₂ (hvv v)

/-- Determinant bounds from VFI spectral bounds:
if `HasVFISpectralBounds P ε Λ`, then $\varepsilon^n \le \det P \le \Lambda^n$. -/
theorem HasVFISpectralBounds.det_mem_Icc {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {ε Λ : ℝ}
    (hVFI : HasVFISpectralBounds P ε Λ) :
    P.det ∈ Icc (ε ^ n) (Λ ^ n) := by
  rcases hVFI with ⟨hε, hεΛ, hP, hlow, hhigh⟩
  obtain ⟨Q, d, hd_pos, hP_eq⟩ := hP.exists_orthogonal_mul_diagonal_mul_transpose
  have hQ_orth : (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Q.2
  have hd_bounds : ∀ i : Fin n, ε ≤ d i ∧ d i ≤ Λ := by
    intro i
    let q : Fin n → ℝ := fun k ↦ (Q : Matrix (Fin n) (Fin n) ℝ) k i
    have hqq : q ⬝ᵥ q = 1 := by
      have h1 := congrFun (congrFun hQ_orth i) i
      simpa [q, Matrix.mul_apply, dotProduct, Matrix.transpose_apply] using h1
    have hqPq : q ⬝ᵥ (P *ᵥ q) = d i := by
      have hQte : (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ q = Pi.single i 1 := by
        ext j
        have h1 := congrFun (congrFun hQ_orth j) i
        simpa [q, Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.transpose_apply,
          Matrix.one_apply, Pi.single_apply, eq_comm] using h1
      rw [hP_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQte]
      have hdiag : diagonal d *ᵥ Pi.single i (1 : ℝ) = d i • Pi.single i 1 := by
        ext j
        simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases h : j = i <;> simp [h]
      rw [hdiag, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQte]
      simp [dotProduct, Pi.single_apply]
    have h1 := hlow q
    have h2 := hhigh q
    rw [hqq, mul_one, hqPq] at h1 h2
    exact ⟨h1, h2⟩
  have hdet : P.det = ∏ i : Fin n, d i := by
    rw [hP_eq, Matrix.det_orthogonal_mul_diagonal_mul_transpose]
  rw [mem_Icc, hdet]
  constructor
  · calc
      ε ^ n = ∏ _i : Fin n, ε := by simp
      _ ≤ ∏ i : Fin n, d i :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hε.le) (fun i _ ↦ (hd_bounds i).1)
  · calc
      ∏ i : Fin n, d i ≤ ∏ _i : Fin n, Λ :=
        Finset.prod_le_prod₀ (fun i _ ↦ (hd_pos i).le) (fun i _ ↦ (hd_bounds i).2)
      _ = Λ ^ n := by simp

end HadamardAndVFI

/-! ### 3. Genuine Minimum-Volume Enclosing Ellipsoids (MVEE) -/

section GenuineMVEE

/-- An ellipsoid in $\mathbb{R}^n$ with center $c$ and shape matrix $P$ encloses a point subset
$S \subseteq \mathrm{Fin}\ M$ of a point cloud $\chi : \mathrm{Fin}\ M \to \mathbb{R}^n$ if $P$
is positive definite and $(\chi^{(i)} - c)^\top P^{-1} (\chi^{(i)} - c) \le 1$ for all
$i \in S$. -/
def IsEnclosingEllipsoid {n M : ℕ}
    (χ : Fin M → (Fin n → ℝ)) (S : Finset (Fin M))
    (c : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P.PosDef ∧ ∀ i ∈ S, χ i ∈ ellipsoidSet c P

/-- Definitional unfolding of `IsEnclosingEllipsoid`. -/
theorem isEnclosingEllipsoid_def {n M : ℕ}
    (χ : Fin M → (Fin n → ℝ)) (S : Finset (Fin M))
    (c : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    IsEnclosingEllipsoid χ S c P =
      (P.PosDef ∧ ∀ i ∈ S, (χ i - c) ⬝ᵥ (P⁻¹ *ᵥ (χ i - c)) ≤ 1) := by
  simp [IsEnclosingEllipsoid]

/-- Characterization of `IsEnclosingEllipsoid`. -/
@[simp]
theorem isEnclosingEllipsoid_iff {n M : ℕ}
    {χ : Fin M → (Fin n → ℝ)} {S : Finset (Fin M)}
    {c : Fin n → ℝ} {P : Matrix (Fin n) (Fin n) ℝ} :
    IsEnclosingEllipsoid χ S c P ↔
      P.PosDef ∧ ∀ i ∈ S, (χ i - c) ⬝ᵥ (P⁻¹ *ᵥ (χ i - c)) ≤ 1 := by
  simp [isEnclosingEllipsoid_def]

/-- An ellipsoid enclosing a point set $T$ also encloses any subset $S \subseteq T$. -/
theorem IsEnclosingEllipsoid.mono {n M : ℕ}
    {χ : Fin M → (Fin n → ℝ)} {S T : Finset (Fin M)} {c : Fin n → ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hST : S ⊆ T) (hT : IsEnclosingEllipsoid χ T c P) :
    IsEnclosingEllipsoid χ S c P :=
  ⟨hT.1, fun i hi ↦ hT.2 i (hST hi)⟩

/-- Genuine Minimum-Volume Enclosing Ellipsoid (MVEE) predicate:
$(c, P)$ is an MVEE of $\{\chi^{(i)} : i \in S\}$ if it encloses $S$ and minimizes $\det P$
(equivalently, Lebesgue volume $c_n (\det P)^{1/2}$) among all enclosing ellipsoids of $S$. -/
def IsMVEE {n M : ℕ}
    (χ : Fin M → (Fin n → ℝ)) (S : Finset (Fin M))
    (c : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsEnclosingEllipsoid χ S c P ∧
    ∀ (c' : Fin n → ℝ) (P' : Matrix (Fin n) (Fin n) ℝ),
      IsEnclosingEllipsoid χ S c' P' → P.det ≤ P'.det

/-- Definitional unfolding of `IsMVEE`. -/
theorem isMVEE_def {n M : ℕ}
    (χ : Fin M → (Fin n → ℝ)) (S : Finset (Fin M))
    (c : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    IsMVEE χ S c P =
      (IsEnclosingEllipsoid χ S c P ∧
        ∀ (c' : Fin n → ℝ) (P' : Matrix (Fin n) (Fin n) ℝ),
          IsEnclosingEllipsoid χ S c' P' → P.det ≤ P'.det) := by
  rw [IsMVEE]

/-- The set of determinants of all positive-definite enclosing ellipsoids of
$\{\chi^{(i)} : i \in S\}$. -/
def enclosingDetSet {n M : ℕ} (χ : Fin M → (Fin n → ℝ)) (S : Finset (Fin M)) : Set ℝ :=
  {d : ℝ | ∃ (c : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ),
    IsEnclosingEllipsoid χ S c P ∧ P.det = d}

/-- Every finite point subset $S$ has a nonempty set of enclosing ellipsoid determinants. -/
theorem enclosingDetSet_nonempty {n M : ℕ} (χ : Fin M → (Fin n → ℝ)) (S : Finset (Fin M)) :
    (enclosingDetSet χ S).Nonempty := by
  let R : ℝ := 1 + ∑ i ∈ S, (χ i ⬝ᵥ χ i)
  have hR : 0 < R := by
    have hsum : 0 ≤ ∑ i ∈ S, (χ i ⬝ᵥ χ i) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
    linarith
  let P : Matrix (Fin n) (Fin n) ℝ := R • (1 : Matrix (Fin n) (Fin n) ℝ)
  refine ⟨P.det, 0, P, ?_, rfl⟩
  rw [isEnclosingEllipsoid_iff]
  refine ⟨(Matrix.PosDef.one (n := Fin n) (R := ℝ)).smul hR, fun i hi ↦ ?_⟩
  have hinv : P⁻¹ = R⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    apply Matrix.inv_eq_right_inv
    simp only [P, Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  rw [sub_zero, hinv, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have hle : χ i ⬝ᵥ χ i ≤ R := by
    have hmem : χ i ⬝ᵥ χ i ≤ ∑ j ∈ S, (χ j ⬝ᵥ χ j) :=
      Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _) hi
    linarith
  calc
    R⁻¹ * (χ i ⬝ᵥ χ i) ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hR.le)
    _ = 1 := inv_mul_cancel₀ hR.ne'

/-- Every enclosing ellipsoid determinant is strictly positive, so `enclosingDetSet` is bounded
below by $0$. -/
theorem enclosingDetSet_bddBelow {n M : ℕ} (χ : Fin M → (Fin n → ℝ)) (S : Finset (Fin M)) :
    BddBelow (enclosingDetSet χ S) := by
  refine ⟨0, ?_⟩
  rintro d ⟨c, P, hEnc, rfl⟩
  exact hEnc.1.det_pos.le

/-- The genuine MVEE determinant functional:
$\det \Pi_{\mathrm{MVEE}}(\{\chi^{(i)} : i \in S\}) =
  \inf \{ \det P \mid \exists c,\; \mathrm{IsEnclosingEllipsoid}\ \chi\ S\ c\ P \}$. -/
def mveeDet {n M : ℕ} (χ : Fin M → (Fin n → ℝ)) (S : Finset (Fin M)) : ℝ :=
  sInf (enclosingDetSet χ S)

/-- Definitional unfolding of `mveeDet`. -/
theorem mveeDet_def {n M : ℕ} (χ : Fin M → (Fin n → ℝ)) (S : Finset (Fin M)) :
    mveeDet χ S = sInf (enclosingDetSet χ S) := by
  rw [mveeDet]

/-- The MVEE determinant is always nonnegative. -/
theorem mveeDet_nonneg {n M : ℕ} (χ : Fin M → (Fin n → ℝ)) (S : Finset (Fin M)) :
    0 ≤ mveeDet χ S := by
  rw [mveeDet_def]
  exact Real.sInf_nonneg fun d ⟨_, _, hEnc, hd⟩ ↦ hd ▸ hEnc.1.det_pos.le

/-- Automatic monotonicity of the genuine MVEE determinant under subset inclusion
($S \subseteq T \implies \det \Pi_{\mathrm{MVEE}}(S) \le \det \Pi_{\mathrm{MVEE}}(T)$). -/
theorem mveeDet_mono {n M : ℕ} (χ : Fin M → (Fin n → ℝ))
    {S T : Finset (Fin M)} (hST : S ⊆ T) :
    mveeDet χ S ≤ mveeDet χ T := by
  rw [mveeDet_def, mveeDet_def]
  refine csInf_le_csInf (enclosingDetSet_bddBelow χ S) (enclosingDetSet_nonempty χ T) ?_
  rintro d ⟨c, P, hEnc, rfl⟩
  exact ⟨c, P, hEnc.mono hST, rfl⟩

/-- Every enclosing ellipsoid determinant upper-bounds `mveeDet`. -/
theorem mveeDet_le_of_isEnclosing {n M : ℕ} {χ : Fin M → (Fin n → ℝ)} {S : Finset (Fin M)}
    {c : Fin n → ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hEnc : IsEnclosingEllipsoid χ S c P) :
    mveeDet χ S ≤ P.det :=
  csInf_le (enclosingDetSet_bddBelow χ S) ⟨c, P, hEnc, rfl⟩

/-- If $(c, P)$ is a genuine MVEE of $S$, then `mveeDet χ S = P.det`. -/
theorem IsMVEE.mveeDet_eq {n M : ℕ} {χ : Fin M → (Fin n → ℝ)} {S : Finset (Fin M)}
    {c : Fin n → ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hM : IsMVEE χ S c P) :
    mveeDet χ S = P.det := by
  apply le_antisymm
  · exact mveeDet_le_of_isEnclosing hM.1
  · exact le_csInf (enclosingDetSet_nonempty χ S) fun d ⟨c', P', hEnc', hd⟩ ↦
      hd ▸ hM.2 c' P' hEnc'

/-- If $(c, P)$ is a genuine MVEE of $S$, then `mveeDet χ S > 0`. -/
theorem IsMVEE.mveeDet_pos {n M : ℕ} {χ : Fin M → (Fin n → ℝ)} {S : Finset (Fin M)}
    {c : Fin n → ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hM : IsMVEE χ S c P) :
    0 < mveeDet χ S :=
  hM.mveeDet_eq ▸ hM.1.1.det_pos

/-- The genuine MVEE volume functional:
$\mathrm{Vol}(\mathrm{MVEE}(\{\chi^{(i)} : i \in S\})) = c_n (\det \Pi_{\mathrm{MVEE}}(S))^{1/2}$.
-/
def mveeVolume {n M : ℕ} (χ : Fin M → (Fin n → ℝ)) (S : Finset (Fin M)) : ℝ :=
  espfUnitBallVolumeConst n * Real.sqrt (mveeDet χ S)

/-- Definitional unfolding of `mveeVolume`. -/
theorem mveeVolume_def {n M : ℕ} (χ : Fin M → (Fin n → ℝ)) (S : Finset (Fin M)) :
    mveeVolume χ S = espfUnitBallVolumeConst n * Real.sqrt (mveeDet χ S) := by
  rw [mveeVolume]

/-- Nonnegativity of `mveeVolume`. -/
theorem mveeVolume_nonneg {n M : ℕ} (χ : Fin M → (Fin n → ℝ)) (S : Finset (Fin M)) :
    0 ≤ mveeVolume χ S :=
  mul_nonneg (espfUnitBallVolumeConst_pos n).le (Real.sqrt_nonneg _)

/-- Strict positivity of `mveeVolume` whenever `0 < mveeDet χ S`. -/
theorem mveeVolume_pos_of_det_pos {n M : ℕ} {χ : Fin M → (Fin n → ℝ)} {S : Finset (Fin M)}
    (hpos : 0 < mveeDet χ S) :
    0 < mveeVolume χ S :=
  mul_pos (espfUnitBallVolumeConst_pos n) (Real.sqrt_pos.mpr hpos)

/-- Automatic monotonicity of the genuine MVEE volume under subset inclusion. -/
theorem mveeVolume_mono {n M : ℕ} (χ : Fin M → (Fin n → ℝ))
    {S T : Finset (Fin M)} (hST : S ⊆ T) :
    mveeVolume χ S ≤ mveeVolume χ T :=
  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mveeDet_mono χ hST))
    (espfUnitBallVolumeConst_pos n).le

/-- Log-volume decomposition for `mveeVolume` when `0 < mveeDet χ S`. -/
theorem log_mveeVolume_eq {n M : ℕ} {χ : Fin M → (Fin n → ℝ)} {S : Finset (Fin M)}
    (hpos : 0 < mveeDet χ S) :
    Real.log (mveeVolume χ S) = (1 / 2 : ℝ) * Real.log (mveeDet χ S) + espfKappaConst n := by
  rw [mveeVolume_def,
    Real.log_mul (espfUnitBallVolumeConst_pos n).ne' (Real.sqrt_pos.mpr hpos).ne',
    Real.log_sqrt hpos.le, ← espfKappaConst_def]
  ring

/-- If $(c, P)$ is a genuine MVEE of $S$, then `mveeVolume χ S = ellipsoidVolumeOfShape P`. -/
theorem IsMVEE.mveeVolume_eq {n M : ℕ} {χ : Fin M → (Fin n → ℝ)} {S : Finset (Fin M)}
    {c : Fin n → ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hM : IsMVEE χ S c P) :
    mveeVolume χ S = ellipsoidVolumeOfShape P := by
  rw [mveeVolume_def, ellipsoidVolumeOfShape_def, hM.mveeDet_eq]

/-- Exact 1D MVEE theorem: if a finite subset $S \subset \mathbb{R}^1$ lies in $[a, b]$ ($a < b$)
and attains both endpoints $a$ and $b$, then its exact MVEE is the interval $[a, b]$ with center
$(a + b)/2$ and shape matrix $[((b - a)/2)^2]$. -/
theorem isMVEE_oneDim_interval {M : ℕ} {χ : Fin M → (Fin 1 → ℝ)} {S : Finset (Fin M)}
    {a b : ℝ} (hab : a < b)
    (hin : ∀ i ∈ S, a ≤ χ i 0 ∧ χ i 0 ≤ b)
    (ha : ∃ i ∈ S, χ i 0 = a) (hb : ∃ j ∈ S, χ j 0 = b) :
    IsMVEE χ S (fun _ ↦ (a + b) / 2)
      ((((b - a) / 2) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  let r : ℝ := (b - a) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  refine ⟨?_, ?_⟩
  · rw [isEnclosingEllipsoid_iff]
    refine ⟨(Matrix.PosDef.one (n := Fin 1) (R := ℝ)).smul hr2, fun i hi ↦ ?_⟩
    have hinv : ((r ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
        ((r ^ 2)⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext u v; fin_cases u; fin_cases v; simp
    rw [hinv]
    simp only [smul_mulVec, one_mulVec, dotProduct, Fin.sum_univ_one, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    have h1 := (hin i hi).1
    have h2 := (hin i hi).2
    have hsq : (χ i 0 - (a + b) / 2) ^ 2 ≤ r ^ 2 := by
      dsimp [r]; nlinarith
    have hmul : (χ i 0 - (a + b) / 2) * ((r ^ 2)⁻¹ * (χ i 0 - (a + b) / 2)) =
        (χ i 0 - (a + b) / 2) ^ 2 * (r ^ 2)⁻¹ := by ring
    rw [hmul]
    calc
      (χ i 0 - (a + b) / 2) ^ 2 * (r ^ 2)⁻¹ ≤ r ^ 2 * (r ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hr2.le)
      _ = 1 := mul_inv_cancel₀ hr2.ne'
  · intro c' P' hEnc'
    have hP'det : P'.det = P' 0 0 := by simp
    have hP'pos : 0 < P' 0 0 := by rw [← hP'det]; exact hEnc'.1.det_pos
    have hinv' : P'⁻¹ 0 0 = (P' 0 0)⁻¹ := by
      have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv P'
        (isUnit_iff_ne_zero.mpr hEnc'.1.det_pos.ne')) 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at hmul
      exact eq_inv_of_mul_eq_one_right hmul
    rcases ha with ⟨ia, hia, hχa⟩
    rcases hb with ⟨ib, hib, hχb⟩
    have ha_ineq := (isEnclosingEllipsoid_iff.mp hEnc').2 ia hia
    have hb_ineq := (isEnclosingEllipsoid_iff.mp hEnc').2 ib hib
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.sub_apply, hinv',
      hχa, hχb] at ha_ineq hb_ineq
    have ha_sq : (a - c' 0) ^ 2 ≤ P' 0 0 := by
      have hle := mul_le_mul_of_nonneg_right ha_ineq hP'pos.le
      have hsimp : (a - c' 0) * ((P' 0 0)⁻¹ * (a - c' 0)) * P' 0 0 = (a - c' 0) ^ 2 := by
        field_simp [hP'pos.ne']
      linarith
    have hb_sq : (b - c' 0) ^ 2 ≤ P' 0 0 := by
      have hle := mul_le_mul_of_nonneg_right hb_ineq hP'pos.le
      have hsimp : (b - c' 0) * ((P' 0 0)⁻¹ * (b - c' 0)) * P' 0 0 = (b - c' 0) ^ 2 := by
        field_simp [hP'pos.ne']
      linarith
    have hdet_lhs : (((r ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).det = r ^ 2 := by
      simp
    rw [hdet_lhs, hP'det]
    dsimp [r]
    nlinarith [sq_nonneg (c' 0 - (a + b) / 2)]

/-- Exact $n$-dimensional cross-polytope MVEE theorem:
if a finite subset $S \subset \mathbb{R}^n$ is contained in the ball of radius $r > 0$ centered at
$0$ and contains all $2n$ antipodal axis points $\pm r e_k$ ($k \in \mathrm{Fin}\ n$), then its
exact MVEE is the ball of radius $r$ (center $0$, shape matrix $r^2 I_n$). -/
theorem isMVEE_crossPolytope {n M : ℕ} {χ : Fin M → (Fin n → ℝ)} {S : Finset (Fin M)}
    {r : ℝ} (hr : 0 < r)
    (hin : ∀ i ∈ S, χ i ⬝ᵥ χ i ≤ r ^ 2)
    (hpos : ∀ k : Fin n, ∃ i ∈ S, χ i = Pi.single k r)
    (hneg : ∀ k : Fin n, ∃ i ∈ S, χ i = Pi.single k (-r)) :
    IsMVEE χ S 0 ((r ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  refine ⟨?_, ?_⟩
  · rw [isEnclosingEllipsoid_iff]
    refine ⟨(Matrix.PosDef.one (n := Fin n) (R := ℝ)).smul hr2, fun i hi ↦ ?_⟩
    have hinv : ((r ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
        ((r ^ 2)⁻¹ : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      apply Matrix.inv_eq_right_inv
      simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hr2.ne', one_smul]
    rw [sub_zero, hinv, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    calc
      (r ^ 2)⁻¹ * (χ i ⬝ᵥ χ i) ≤ (r ^ 2)⁻¹ * r ^ 2 :=
        mul_le_mul_of_nonneg_left (hin i hi) (inv_nonneg.mpr hr2.le)
      _ = 1 := inv_mul_cancel₀ hr2.ne'
  · intro c' P' hEnc'
    have hP'inv_pos : P'⁻¹.PosDef := hEnc'.1.inv
    have hdiag_le : ∀ k : Fin n, P'⁻¹ k k ≤ (r ^ 2)⁻¹ := by
      intro k
      rcases hpos k with ⟨ip, hip, hχp⟩
      rcases hneg k with ⟨im, him, hχm⟩
      have hp := (isEnclosingEllipsoid_iff.mp hEnc').2 ip hip
      have hm := (isEnclosingEllipsoid_iff.mp hEnc').2 im him
      rw [hχp] at hp
      rw [hχm] at hm
      let e : Fin n → ℝ := Pi.single k r
      have hneg_e : Pi.single k (-r) = -e := by
        ext j
        simp [e, Pi.single_apply]
        split_ifs <;> ring
      rw [hneg_e] at hm
      have hsymm : P'⁻¹.IsHermitian := hP'inv_pos.isHermitian
      have hsymm_t : P'⁻¹ᵀ = P'⁻¹ := by
        ext i j
        have h := congrFun (congrFun hsymm.eq i) j
        simpa [Matrix.conjTranspose] using h
      have hcross : e ⬝ᵥ (P'⁻¹ *ᵥ c') = c' ⬝ᵥ (P'⁻¹ *ᵥ e) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm_t, dotProduct_comm]
      have hpar : (e - c') ⬝ᵥ (P'⁻¹ *ᵥ (e - c')) + (-e - c') ⬝ᵥ (P'⁻¹ *ᵥ (-e - c')) =
          2 * (e ⬝ᵥ (P'⁻¹ *ᵥ e)) + 2 * (c' ⬝ᵥ (P'⁻¹ *ᵥ c')) := by
        simp only [Matrix.mulVec_sub, Matrix.mulVec_neg, sub_dotProduct, dotProduct_sub,
          neg_dotProduct, dotProduct_neg, hcross]
        ring
      have hc_nn : 0 ≤ c' ⬝ᵥ (P'⁻¹ *ᵥ c') := hP'inv_pos.posSemidef.dotProduct_mulVec_nonneg c'
      have he_quad : e ⬝ᵥ (P'⁻¹ *ᵥ e) = r ^ 2 * P'⁻¹ k k := by
        simp only [e, dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero]
        ring
      have hle1 : r ^ 2 * P'⁻¹ k k ≤ 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hr2.le)
      rw [← mul_assoc, inv_mul_cancel₀ hr2.ne', one_mul, mul_one] at hmul
      exact hmul
    have hhad := posDef_det_le_prod_diag hP'inv_pos
    have hprod_le : ∏ k : Fin n, P'⁻¹ k k ≤ ((r ^ 2)⁻¹) ^ n := by
      calc
        ∏ k : Fin n, P'⁻¹ k k ≤ ∏ _k : Fin n, (r ^ 2)⁻¹ :=
          Finset.prod_le_prod₀ (fun k _ ↦ by
            have := hP'inv_pos.posSemidef.dotProduct_mulVec_nonneg (Pi.single k 1)
            simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this)
            (fun k _ ↦ hdiag_le k)
        _ = ((r ^ 2)⁻¹) ^ n := by simp
    have hinv_det : P'⁻¹.det ≤ ((r ^ 2)⁻¹) ^ n := hhad.trans hprod_le
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', inv_pow] at hinv_det
    have hdet_le : (r ^ 2) ^ n ≤ P'.det := by
      have h1 := (inv_le_inv₀ hEnc'.1.det_pos (pow_pos hr2 n)).mp hinv_det
      exact h1
    simpa [Matrix.det_smul, Fintype.card_fin] using hdet_le

private lemma mem_closedBall_euclideanSpace_iff {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↔ u.ofLp ⬝ᵥ u.ofLp ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_one_iff₀ (norm_nonneg u),
    EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

private lemma exists_orthogonal_sqrt_factorization {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ,
      B * A = 1 ∧ A * B = 1 ∧ ∀ v : Fin n → ℝ, v ⬝ᵥ (P⁻¹ *ᵥ v) = (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
  obtain ⟨Q, d, hd_pos, hP_eq⟩ := hP.exists_orthogonal_mul_diagonal_mul_transpose
  have hQ_orth : (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Q.2
  have hQ_orth' : (Q : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp Q.2
  let A : Matrix (Fin n) (Fin n) ℝ :=
    (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal (fun i ↦ Real.sqrt (d i))
  let B : Matrix (Fin n) (Fin n) ℝ :=
    diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ
  have hBA : B * A = 1 := by
    simp only [B, A, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ, hQ_orth, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : Fin n ↦ (Real.sqrt (d i))⁻¹ * Real.sqrt (d i)) = fun _ ↦ 1 := by
      ext i; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd_pos i)).ne'
    rw [h1, Matrix.diagonal_one]
  have hAB : A * B = 1 := by
    simp only [A, B, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagonal _), Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : Fin n ↦ Real.sqrt (d i) * (Real.sqrt (d i))⁻¹) = fun _ ↦ 1 := by
      ext i; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd_pos i)).ne'
    rw [h1, Matrix.diagonal_one, Matrix.one_mul, hQ_orth']
  have hPinv : P⁻¹ = Bᵀ * B := by
    rw [hP_eq, Matrix.inv_orthogonal_mul_diagonal_mul_transpose Q (fun i ↦ (hd_pos i).ne')]
    simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
    have hdiag :
        diagonal (fun i ↦ (d i)⁻¹) =
          diagonal (fun i ↦ (Real.sqrt (d i))⁻¹ * (Real.sqrt (d i))⁻¹) := by
      congr 1; funext i; rw [← mul_inv, Real.mul_self_sqrt (hd_pos i).le]
    rw [← Matrix.mul_assoc (diagonal _), Matrix.diagonal_mul_diagonal, hdiag]
  refine ⟨A, B, hBA, hAB, fun v ↦ ?_⟩
  calc
    v ⬝ᵥ (P⁻¹ *ᵥ v) = v ⬝ᵥ ((Bᵀ * B) *ᵥ v) := by rw [hPinv]
    _ = v ⬝ᵥ (Bᵀ *ᵥ (B *ᵥ v)) := by rw [← Matrix.mulVec_mulVec (M := Bᵀ) (N := B)]
    _ = (v ᵥ* Bᵀ) ⬝ᵥ (B *ᵥ v) := Matrix.dotProduct_mulVec v Bᵀ (B *ᵥ v)
    _ = (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by rw [Matrix.vecMul_transpose]

private lemma ellipsoidSet_toLp_image_eq_affineEquiv_closedBall {n : ℕ} (c : Fin n → ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    ∃ e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' ellipsoidSet c P =
        e '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  obtain ⟨A, B, hBA, hAB, hquad⟩ := exists_orthogonal_sqrt_factorization hP
  let φ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) :=
    WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun u ↦ φ.symm (A *ᵥ φ u)
      map_add' := fun u v ↦ by simp [Matrix.mulVec_add]
      map_smul' := fun r u ↦ by simp [Matrix.mulVec_smul]
      invFun := fun u ↦ φ.symm (B *ᵥ φ u)
      left_inv := fun u ↦ by
        simp [Matrix.mulVec_mulVec (M := B) (N := A), hBA]
      right_inv := fun u ↦ by
        simp [Matrix.mulVec_mulVec (M := A) (N := B), hAB] }
  let e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
    AffineEquiv.ofLinearEquiv T 0 (φ.symm c)
  have he_apply : ∀ u : EuclideanSpace ℝ (Fin n), e u = T u + φ.symm c := by
    intro u
    simp [e, AffineEquiv.ofLinearEquiv_apply, vadd_eq_add, vsub_eq_sub]
  refine ⟨e, ?_⟩
  ext y
  simp only [mem_image, mem_closedBall_euclideanSpace_iff, mem_ellipsoidSet_iff]
  have hφ_ofLp : ∀ u : EuclideanSpace ℝ (Fin n), u.ofLp = φ u := fun _ ↦ rfl
  constructor
  · rintro ⟨x, hx, hx_eq⟩
    refine ⟨φ.symm (B *ᵥ (x - c)), ?_, ?_⟩
    · rw [hφ_ofLp, φ.apply_symm_apply, ← hquad]
      exact hx
    · rw [← hx_eq, he_apply]
      change φ.symm (A *ᵥ φ (φ.symm (B *ᵥ (x - c)))) + φ.symm c = φ.symm x
      rw [φ.apply_symm_apply, Matrix.mulVec_mulVec (M := A) (N := B), hAB, Matrix.one_mulVec,
        ← map_add, sub_add_cancel]
  · rintro ⟨u, hu, hu_eq⟩
    refine ⟨A *ᵥ φ u + c, ?_, ?_⟩
    · have hsub : A *ᵥ φ u + c - c = A *ᵥ φ u := by abel
      rw [hsub, hquad, Matrix.mulVec_mulVec (M := B) (N := A), hBA, Matrix.one_mulVec, ← hφ_ofLp]
      exact hu
    · rw [← hu_eq, he_apply]
      change φ.symm (A *ᵥ φ u + c) = φ.symm (A *ᵥ φ u) + φ.symm c
      exact map_add φ.symm (A *ᵥ φ u) c

private lemma posDef_mul_transpose_of_right_inv {n : ℕ}
    {M Minv : Matrix (Fin n) (Fin n) ℝ} (hMinv : M * Minv = 1) :
    (M * Mᵀ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext i j
    simp [Matrix.mul_apply, mul_comm]
  · have hvm : v ᵥ* M = Mᵀ *ᵥ v := (Matrix.mulVec_transpose M v).symm
    have hquad : star v ⬝ᵥ ((M * Mᵀ) *ᵥ v) = (Mᵀ *ᵥ v) ⬝ᵥ (Mᵀ *ᵥ v) := by
      calc
        star v ⬝ᵥ ((M * Mᵀ) *ᵥ v) = v ⬝ᵥ (M *ᵥ (Mᵀ *ᵥ v)) := by
          rw [star_trivial, ← Matrix.mulVec_mulVec (M := M) (N := Mᵀ)]
        _ = (v ᵥ* M) ⬝ᵥ (Mᵀ *ᵥ v) := Matrix.dotProduct_mulVec v M (Mᵀ *ᵥ v)
        _ = (Mᵀ *ᵥ v) ⬝ᵥ (Mᵀ *ᵥ v) := by rw [hvm]
    rw [hquad]
    have hw : Mᵀ *ᵥ v ≠ 0 := by
      intro h0
      apply hv
      calc
        v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
        _ = (M * Minv)ᵀ *ᵥ v := by rw [hMinv, Matrix.transpose_one]
        _ = (Minvᵀ * Mᵀ) *ᵥ v := by rw [Matrix.transpose_mul]
        _ = Minvᵀ *ᵥ (Mᵀ *ᵥ v) := (Matrix.mulVec_mulVec (M := Minvᵀ) (N := Mᵀ) v).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
    have hpos : 0 < (Mᵀ *ᵥ v) i₀ * (Mᵀ *ᵥ v) i₀ := mul_self_pos.mpr hi₀
    exact lt_of_lt_of_le hpos (Finset.single_le_sum
      (fun i _ ↦ mul_self_nonneg ((Mᵀ *ᵥ v) i)) (Finset.mem_univ i₀))

private lemma exists_posDef_ellipsoidSet_of_affineEquiv {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ (c₀ : Fin n → ℝ) (P' : Matrix (Fin n) (Fin n) ℝ),
      P'.PosDef ∧
        e '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =
          (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' ellipsoidSet c₀ P' := by
  let T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := e.linear
  let c' : EuclideanSpace ℝ (Fin n) := e 0
  have he_eq : ∀ u : EuclideanSpace ℝ (Fin n), e u = T u + c' := by
    intro u
    simpa [T, c', vadd_eq_add] using e.map_vadd 0 u
  let φ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) :=
    WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := φ.symm.trans (T.trans φ)
  let M' : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  let Minv : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix' (L.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  have hMMinv : M' * Minv = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).comp
        (L.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = LinearMap.id := by
      ext x
      simp
    rw [hcomp, LinearMap.toMatrix'_id]
  have hMinvM : Minv * M' = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : (L.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).comp
        (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = LinearMap.id := by
      ext x
      simp
    rw [hcomp, LinearMap.toMatrix'_id]
  let P' : Matrix (Fin n) (Fin n) ℝ := M' * M'ᵀ
  have hP' : P'.PosDef := posDef_mul_transpose_of_right_inv hMMinv
  have hP'inv : P'⁻¹ = Minvᵀ * Minv := by
    apply Matrix.inv_eq_right_inv
    calc
      (M' * M'ᵀ) * (Minvᵀ * Minv) = M' * (M'ᵀ * Minvᵀ) * Minv := by
        simp only [Matrix.mul_assoc]
      _ = M' * (Minv * M')ᵀ * Minv := by rw [Matrix.transpose_mul]
      _ = M' * Minv := by rw [hMinvM, Matrix.transpose_one, Matrix.mul_one]
      _ = 1 := hMMinv
  refine ⟨φ c', P', hP', ?_⟩
  ext y
  simp only [mem_image, mem_closedBall_euclideanSpace_iff, mem_ellipsoidSet_iff]
  have hφ_ofLp : ∀ u : EuclideanSpace ℝ (Fin n), u.ofLp = φ u := fun _ ↦ rfl
  have hquad : ∀ v : Fin n → ℝ, v ⬝ᵥ (P'⁻¹ *ᵥ v) = (L.symm v) ⬝ᵥ (L.symm v) := by
    intro v
    have hMinv_v : Minv *ᵥ v = L.symm v := LinearMap.toMatrix'_mulVec _ v
    calc
      v ⬝ᵥ (P'⁻¹ *ᵥ v) = v ⬝ᵥ ((Minvᵀ * Minv) *ᵥ v) := by rw [hP'inv]
      _ = v ⬝ᵥ (Minvᵀ *ᵥ (Minv *ᵥ v)) := by rw [← Matrix.mulVec_mulVec (M := Minvᵀ) (N := Minv)]
      _ = (v ᵥ* Minvᵀ) ⬝ᵥ (Minv *ᵥ v) := Matrix.dotProduct_mulVec v Minvᵀ (Minv *ᵥ v)
      _ = (Minv *ᵥ v) ⬝ᵥ (Minv *ᵥ v) := by rw [Matrix.vecMul_transpose]
      _ = (L.symm v) ⬝ᵥ (L.symm v) := by rw [hMinv_v]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨φ (e u), ?_, φ.symm_apply_apply (e u)⟩
    have hsub : φ (e u) - φ c' = L (φ u) := by
      rw [he_eq u, map_add, add_sub_cancel_right]
      exact (congrArg (fun z ↦ φ (T z)) (φ.symm_apply_apply u)).symm
    rw [hsub, hquad, L.symm_apply_apply, ← hφ_ofLp]
    exact hu
  · rintro ⟨x, hx, rfl⟩
    refine ⟨φ.symm (L.symm (x - φ c')), ?_, ?_⟩
    · rw [hφ_ofLp, φ.apply_symm_apply, ← hquad]
      exact hx
    · apply φ.injective
      have hL : φ (T (φ.symm (L.symm (x - φ c')))) = x - φ c' := by
        change L (L.symm (x - φ c')) = x - φ c'
        exact L.apply_symm_apply (x - φ c')
      rw [he_eq]
      change φ (T (φ.symm (L.symm (x - φ c'))) + c') = φ (φ.symm x)
      rw [map_add, hL, φ.apply_symm_apply, sub_add_cancel]

private lemma volumeReal_toLp_image_ellipsoidSet {n : ℕ} (c : Fin n → ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    volume.real ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' ellipsoidSet c P) =
      ellipsoidVolumeOfShape P := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)) volume volume := by
    simpa [MeasurableEquiv.coe_toLp] using PiLp.volume_preserving_toLp (Fin n)
  have hvol :
      volume ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' ellipsoidSet c P) =
        volume (ellipsoidSet c P) := by
    change volume (MeasurableEquiv.toLp 2 (Fin n → ℝ) '' ellipsoidSet c P) =
      volume (ellipsoidSet c P)
    rw [← hmp.map_eq, (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding.map_apply,
      Set.preimage_image_eq (ellipsoidSet c P) (MeasurableEquiv.toLp 2 (Fin n → ℝ)).injective]
  rw [measureReal_def, hvol, volume_ellipsoidSet c hP,
    ENNReal.toReal_ofReal (ellipsoidVolumeOfShape_pos hP).le]

private lemma image_subset_image_ellipsoidSet_iff {n M : ℕ}
    {χ : Fin M → (Fin n → ℝ)} {S : Finset (Fin M)}
    {c : Fin n → ℝ} {P : Matrix (Fin n) (Fin n) ℝ} :
    ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' (χ '' (S : Set (Fin M)))) ⊆
        ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' ellipsoidSet c P) ↔
      ∀ i ∈ S, χ i ∈ ellipsoidSet c P := by
  have hinj : Function.Injective (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (WithLp.equiv 2 (Fin n → ℝ)).symm.injective
  constructor
  · intro hsub i hi
    obtain ⟨y, hy, hy_eq⟩ := hsub ⟨χ i, ⟨i, hi, rfl⟩, rfl⟩
    rwa [← hinj hy_eq]
  · rintro hmem _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨χ i, hmem i hi, rfl⟩

/-- Equivalence between `IsMVEE` on $\mathbb{R}^n$ and minimum Lebesgue volume among all
affine-equiv images of the Euclidean unit ball in `EuclideanSpace ℝ (Fin n)`. -/
theorem isMVEE_iff_minimal_volume_affineBall {n M : ℕ} {χ : Fin M → (Fin n → ℝ)}
    {S : Finset (Fin M)} {c : Fin n → ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    IsMVEE χ S c P ↔
      (∀ i ∈ S, χ i ∈ ellipsoidSet c P) ∧
        ∀ e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
          ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ''
              (χ '' (S : Set (Fin M)))) ⊆
            e '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
          volume.real
              ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' ellipsoidSet c P) ≤
            volume.real (e '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  constructor
  · rintro ⟨⟨_, hEnc⟩, hMin⟩
    refine ⟨hEnc, fun e hsub ↦ ?_⟩
    obtain ⟨c', P', hP', heq⟩ := exists_posDef_ellipsoidSet_of_affineEquiv e
    rw [heq] at hsub ⊢
    have hEnc' : IsEnclosingEllipsoid χ S c' P' :=
      ⟨hP', image_subset_image_ellipsoidSet_iff.mp hsub⟩
    have hdet : P.det ≤ P'.det := hMin c' P' hEnc'
    rw [volumeReal_toLp_image_ellipsoidSet c hP, volumeReal_toLp_image_ellipsoidSet c' hP',
      ellipsoidVolumeOfShape_le_iff_det_le hP'.det_pos.le]
    exact hdet
  · rintro ⟨hEnc, hVolMin⟩
    refine ⟨⟨hP, hEnc⟩, fun c' P' ⟨hP', hEnc'⟩ ↦ ?_⟩
    obtain ⟨e, heq⟩ := ellipsoidSet_toLp_image_eq_affineEquiv_closedBall c' hP'
    have hsub :
        ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ''
            (χ '' (S : Set (Fin M)))) ⊆
          e '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [← heq]
      exact image_subset_image_ellipsoidSet_iff.mpr hEnc'
    have hVol := hVolMin e hsub
    rw [← heq, volumeReal_toLp_image_ellipsoidSet c hP, volumeReal_toLp_image_ellipsoidSet c' hP',
      ellipsoidVolumeOfShape_le_iff_det_le hP'.det_pos.le] at hVol
    exact hVol

/-- Forward bridge from `IsMVEE` to minimal Lebesgue volume among affine-equiv images of the
unit ball in `EuclideanSpace ℝ (Fin n)`. -/
theorem IsMVEE.minimal_volume_affineBall {n M : ℕ} {χ : Fin M → (Fin n → ℝ)}
    {S : Finset (Fin M)} {c : Fin n → ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsMVEE χ S c P) :
    (∀ i ∈ S, χ i ∈ ellipsoidSet c P) ∧
      ∀ e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
        ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ''
            (χ '' (S : Set (Fin M)))) ⊆
          e '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
        volume.real
            ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' ellipsoidSet c P) ≤
          volume.real (e '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (isMVEE_iff_minimal_volume_affineBall hM.1.1).mp hM

end GenuineMVEE

/-! ### 4. Remark 2.4: Block-diagonal determinant and log-volume additivity -/

section BlockDiagonalAdditivity

/-- Additivity of log-determinant across independent block-diagonal state subspaces:
for positive-definite block-diagonal shape matrix $\Pi = \mathrm{fromBlocks}\ \Pi_1\ 0\ 0\ \Pi_2$,
$\log \det \Pi = \log \det \Pi_1 + \log \det \Pi_2$. -/
theorem log_det_fromBlocks_zero_eq_add {n₁ n₂ : ℕ}
    {P₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {P₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (h₁ : 0 < P₁.det) (h₂ : 0 < P₂.det) :
    Real.log (Matrix.fromBlocks P₁ 0 0 P₂).det = Real.log P₁.det + Real.log P₂.det := by
  rw [Matrix.det_fromBlocks_zero₂₁, Real.log_mul h₁.ne' h₂.ne']

/-- Additivity of half-log-determinant across independent block-diagonal state subspaces. -/
theorem half_log_det_fromBlocks_zero_eq_add {n₁ n₂ : ℕ}
    {P₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {P₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (h₁ : P₁.PosDef) (h₂ : P₂.PosDef) :
    (1 / 2 : ℝ) * Real.log (Matrix.fromBlocks P₁ 0 0 P₂).det =
      (1 / 2 : ℝ) * Real.log P₁.det + (1 / 2 : ℝ) * Real.log P₂.det := by
  rw [log_det_fromBlocks_zero_eq_add h₁.det_pos h₂.det_pos, mul_add]

/-- Exact log-volume splitting for a block-diagonal ellipsoid in dimension $n_1 + n_2$
(Remark 2.4): differs from the sum of marginal ellipsoid log-volumes by the purely dimensional
constant offset $\kappa_{n_1 + n_2} - \kappa_{n_1} - \kappa_{n_2}$. -/
theorem log_ellipsoidVolume_fromBlocks_eq_add {n₁ n₂ : ℕ}
    {P₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {P₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (h₁ : P₁.PosDef) (h₂ : P₂.PosDef) :
    Real.log (espfUnitBallVolumeConst (n₁ + n₂) *
        Real.sqrt (Matrix.fromBlocks P₁ 0 0 P₂).det) =
      Real.log (ellipsoidVolumeOfShape P₁) + Real.log (ellipsoidVolumeOfShape P₂) +
        (espfKappaConst (n₁ + n₂) - espfKappaConst n₁ - espfKappaConst n₂) := by
  have hdet : 0 < (Matrix.fromBlocks P₁ 0 0 P₂).det := by
    rw [Matrix.det_fromBlocks_zero₂₁]
    exact mul_pos h₁.det_pos h₂.det_pos
  rw [Real.log_mul (espfUnitBallVolumeConst_pos _).ne' (Real.sqrt_pos.mpr hdet).ne',
    Real.log_sqrt hdet.le, log_det_fromBlocks_zero_eq_add h₁.det_pos h₂.det_pos,
    ← espfKappaConst_def, log_ellipsoidVolumeOfShape_eq h₁, log_ellipsoidVolumeOfShape_eq h₂]
  ring

end BlockDiagonalAdditivity

end Papers.arxiv_2603_10065
