module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinshi Fu, Li Gao, Sang-Jun Park, "A
   solution to 2-copy distillability of Werner states", arXiv:2607.21367 (v3),
   https://arxiv.org/abs/2607.21367. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.List.Pairwise
public import Papers.arxiv_2607_21367.Defs

import Mathlib.Data.Matrix.Basis

/-!
# Endpoint Block-Operator Reduction for 2-Copy Distillability of Werner States

This module formalizes Section 3.1 of *A solution to 2-copy distillability of Werner states*
(`arXiv:2607.21367v3`) by Jinshi Fu, Li Gao, and Sang-Jun Park:
* The Hilbert space $\mathcal{K} = M_d(\mathbb{C}) \oplus M_d(\mathbb{C})$ represented by
  `MatPair d`, equipped with the Hilbert–Schmidt inner product `innerK`, squared norm `normSqK`,
  Cauchy–Schwarz inequality `complex_normSq_innerK_le`, and Hilbert–Schmidt orthonormal pairs
  `IsOrthonormalMatPair`.
* The linear operators `sOp` ($S_V$), `sAdjointOp` ($S_V^*$), `projVPerp` ($P_{V^\perp}$), and
  `kOp` ($K_V$), together with the scalar quantity `hVal` ($h_V$), transverse vector `gVec`
  ($g_V$), and quadratic form `kOpApply`.
* Maximally entangled contraction identities on vectorized matrix pairs, the two-term orthonormal
  Schmidt parametrization on `TwoCopyH d`, the four-way equivalence `endpoint_reduction_tfae`
  characterizing 2-copy undistillability of `wernerState d (-1 / 2)` for $d \ge 2$, and the
  Schur-complement sufficiency corollary `isTwoCopyUndistillable_wernerState_neg_half_of_schur`.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2607_21367

open scoped ComplexOrder InnerProductSpace Kronecker Matrix TensorProduct

/-! ### 1. The Matrix-Pair Space `MatPair d` and Hilbert–Schmidt Inner Product -/

/-- Pair of $d \times d$ complex matrices representing $\mathcal{K} = M_d(\mathbb{C}) \oplus
M_d(\mathbb{C})$. -/
abbrev MatPair (d : ℕ) := Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ

/-- Hilbert–Schmidt inner product $\langle V, W \rangle_{\mathcal{K}} = \mathrm{Tr}(V_1^* W_1) +
\mathrm{Tr}(V_2^* W_2)$ on `MatPair d`, conjugate-linear in `V` and $\mathbb{C}$-linear in `W`. -/
def innerK {d : ℕ} (V W : MatPair d) : ℂ := (V.1ᴴ * W.1).trace + (V.2ᴴ * W.2).trace

theorem innerK_def {d : ℕ} (V W : MatPair d) :
    innerK V W = (V.1ᴴ * W.1).trace + (V.2ᴴ * W.2).trace := rfl

/-- Squared Hilbert–Schmidt norm $\|V\|_{\mathcal{K}}^2 = \mathrm{Re}\langle V, V
\rangle_{\mathcal{K}}$ on `MatPair d`. -/
def normSqK {d : ℕ} (V : MatPair d) : ℝ := (innerK V V).re

theorem normSqK_def {d : ℕ} (V : MatPair d) : normSqK V = (innerK V V).re := rfl

private lemma star_trace_conjTranspose_mul {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    star (Xᴴ * Y).trace = (Yᴴ * X).trace := by
  rw [← inner_vecKet_eq_trace, ← inner_vecKet_eq_trace]
  exact inner_conj_symm (vecKet Y) (vecKet X)

private lemma trace_conjTranspose_mul_self_eq_ofReal {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    (Xᴴ * X).trace = (((Xᴴ * X).trace).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp
    (by simpa [Complex.star_def] using star_trace_conjTranspose_mul X X)).symm

theorem innerK_eq_inner_vecKet {d : ℕ} (V W : MatPair d) :
    innerK V W = ⟪vecKet V.1, vecKet W.1⟫_ℂ + ⟪vecKet V.2, vecKet W.2⟫_ℂ := by
  rw [innerK_def, inner_vecKet_eq_trace, inner_vecKet_eq_trace]

@[simp] theorem innerK_conj_symm {d : ℕ} (V W : MatPair d) :
    star (innerK V W) = innerK W V := by
  rw [innerK_def, innerK_def, star_add, star_trace_conjTranspose_mul, star_trace_conjTranspose_mul]

theorem innerK_add_left {d : ℕ} (V₁ V₂ W : MatPair d) :
    innerK (V₁ + V₂) W = innerK V₁ W + innerK V₂ W := by
  simp only [innerK_def, Prod.fst_add, Prod.snd_add, Matrix.conjTranspose_add, add_mul,
    Matrix.trace_add]; ring

theorem innerK_add_right {d : ℕ} (V W₁ W₂ : MatPair d) :
    innerK V (W₁ + W₂) = innerK V W₁ + innerK V W₂ := by
  simp only [innerK_def, Prod.fst_add, Prod.snd_add, mul_add, Matrix.trace_add]; ring

theorem innerK_smul_left {d : ℕ} (c : ℂ) (V W : MatPair d) :
    innerK (c • V) W = star c * innerK V W := by
  simp only [innerK_def, Prod.smul_fst, Prod.smul_snd, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring

theorem innerK_smul_right {d : ℕ} (c : ℂ) (V W : MatPair d) :
    innerK V (c • W) = c * innerK V W := by
  simp only [innerK_def, Prod.smul_fst, Prod.smul_snd, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]; ring

@[simp] theorem innerK_zero_left {d : ℕ} (W : MatPair d) : innerK 0 W = 0 := by simp [innerK_def]
@[simp] theorem innerK_zero_right {d : ℕ} (V : MatPair d) : innerK V 0 = 0 := by simp [innerK_def]

theorem innerK_neg_left {d : ℕ} (V W : MatPair d) : innerK (-V) W = -innerK V W := by
  simpa using innerK_smul_left (-1 : ℂ) V W

theorem innerK_neg_right {d : ℕ} (V W : MatPair d) : innerK V (-W) = -innerK V W := by
  simpa using innerK_smul_right (-1 : ℂ) V W

theorem innerK_sub_left {d : ℕ} (V₁ V₂ W : MatPair d) :
    innerK (V₁ - V₂) W = innerK V₁ W - innerK V₂ W := by
  rw [sub_eq_add_neg, innerK_add_left, innerK_neg_left, sub_eq_add_neg]

theorem innerK_sub_right {d : ℕ} (V W₁ W₂ : MatPair d) :
    innerK V (W₁ - W₂) = innerK V W₁ - innerK V W₂ := by
  rw [sub_eq_add_neg, innerK_add_right, innerK_neg_right, sub_eq_add_neg]

theorem normSqK_eq_norm_vecKet_sq_add {d : ℕ} (V : MatPair d) :
    normSqK V = ‖vecKet V.1‖ ^ 2 + ‖vecKet V.2‖ ^ 2 := by
  rw [normSqK_def, innerK_def, Complex.add_re, norm_vecKet_sq, norm_vecKet_sq]

theorem innerK_self_eq_ofReal_normSqK {d : ℕ} (V : MatPair d) :
    innerK V V = (normSqK V : ℂ) := by
  rw [normSqK_def, innerK_def, Complex.add_re, Complex.ofReal_add,
    ← trace_conjTranspose_mul_self_eq_ofReal, ← trace_conjTranspose_mul_self_eq_ofReal]

@[simp] theorem normSqK_zero {d : ℕ} : normSqK (0 : MatPair d) = 0 := by simp [normSqK_def]

theorem normSqK_nonneg {d : ℕ} (V : MatPair d) : 0 ≤ normSqK V := by
  rw [normSqK_eq_norm_vecKet_sq_add]; positivity

@[simp] theorem normSqK_eq_zero_iff {d : ℕ} {V : MatPair d} : normSqK V = 0 ↔ V = 0 := by
  rw [normSqK_eq_norm_vecKet_sq_add]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h1 : ‖vecKet V.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖vecKet V.1‖, sq_nonneg ‖vecKet V.2‖]
  have h2 : ‖vecKet V.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖vecKet V.1‖, sq_nonneg ‖vecKet V.2‖]
  ext : 1
  · exact (vecKetEquiv d).injective (by simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp h1))
  · exact (vecKetEquiv d).injective (by simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp h2))

theorem normSqK_smul {d : ℕ} (c : ℂ) (V : MatPair d) :
    normSqK (c • V) = Complex.normSq c * normSqK V := by
  rw [normSqK_def, innerK_smul_left, innerK_smul_right, innerK_self_eq_ofReal_normSqK,
    ← mul_assoc, Complex.star_def, mul_comm ((starRingEnd ℂ) c) c, Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_re]

@[simp] theorem normSqK_neg {d : ℕ} (V : MatPair d) : normSqK (-V) = normSqK V := by
  simpa using normSqK_smul (-1 : ℂ) V

theorem normSqK_add {d : ℕ} (V W : MatPair d) :
    normSqK (V + W) = normSqK V + 2 * (innerK V W).re + normSqK W := by
  have hre : (innerK W V).re = (innerK V W).re := by
    rw [← innerK_conj_symm, Complex.star_def, Complex.conj_re]
  rw [normSqK_def, innerK_add_left, innerK_add_right, innerK_add_right]
  simp only [Complex.add_re, hre, ← normSqK_def]; ring

theorem normSqK_sub {d : ℕ} (V W : MatPair d) :
    normSqK (V - W) = normSqK V - 2 * (innerK V W).re + normSqK W := by
  rw [sub_eq_add_neg, normSqK_add, innerK_neg_right, Complex.neg_re, normSqK_neg]; ring

/-- Cauchy–Schwarz inequality $|\langle V, W \rangle_{\mathcal{K}}|^2 \le \|V\|_{\mathcal{K}}^2
\|W\|_{\mathcal{K}}^2$ on `MatPair d`. -/
theorem complex_normSq_innerK_le {d : ℕ} (V W : MatPair d) :
    Complex.normSq (innerK V W) ≤ normSqK V * normSqK W := by
  by_cases hV : normSqK V = 0
  · rw [normSqK_eq_zero_iff.mp hV, innerK_zero_left, normSqK_zero, Complex.normSq_zero, zero_mul]
  · have hVpos : 0 < normSqK V := lt_of_le_of_ne (normSqK_nonneg V) (Ne.symm hV)
    have hZ : 0 ≤ normSqK ((normSqK V : ℂ) • W - innerK V W • V) := normSqK_nonneg _
    rw [normSqK_sub, normSqK_smul, normSqK_smul, innerK_smul_left, innerK_smul_right] at hZ
    have hcross : (star (normSqK V : ℂ) * (innerK V W * innerK W V)).re =
        normSqK V * Complex.normSq (innerK V W) := by
      rw [← innerK_conj_symm V W, Complex.star_def, Complex.conj_ofReal, Complex.mul_conj,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hcross, Complex.normSq_ofReal] at hZ
    have hprod : 0 ≤ normSqK V * (normSqK V * normSqK W - Complex.normSq (innerK V W)) := by
      linarith
    linarith [nonneg_of_mul_nonneg_right hprod hVpos]

/-- Hilbert–Schmidt orthonormality $\mathrm{Tr}(V_i^* V_j) = \delta_{ij}$ for a matrix pair
$V = (V_1, V_2)$. -/
def IsOrthonormalMatPair {d : ℕ} (V : MatPair d) : Prop :=
  (V.1ᴴ * V.1).trace = 1 ∧ (V.1ᴴ * V.2).trace = 0 ∧
    (V.2ᴴ * V.1).trace = 0 ∧ (V.2ᴴ * V.2).trace = 1

theorem isOrthonormalMatPair_iff {d : ℕ} {V : MatPair d} :
    IsOrthonormalMatPair V ↔
      (V.1ᴴ * V.1).trace = 1 ∧ (V.1ᴴ * V.2).trace = 0 ∧
        (V.2ᴴ * V.1).trace = 0 ∧ (V.2ᴴ * V.2).trace = 1 := Iff.rfl

theorem IsOrthonormalMatPair.innerK_self {d : ℕ} {V : MatPair d} (hV : IsOrthonormalMatPair V) :
    innerK V V = 2 := by rw [innerK_def, hV.1, hV.2.2.2]; norm_num

theorem IsOrthonormalMatPair.normSqK_eq_two {d : ℕ} {V : MatPair d} (hV : IsOrthonormalMatPair V) :
    normSqK V = 2 := by rw [normSqK_def, hV.innerK_self]; norm_num

private lemma trace_conjTranspose_mul_single_diag {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (i : Fin d) : (Aᴴ * Matrix.single i i (1 : ℂ)).trace = star (A i i) := by
  rw [Matrix.trace_mul_comm, Matrix.trace, Finset.sum_eq_single i]
  · simp [Matrix.diag_apply, Matrix.single_mul_apply_same]
  · intro k _ hki; simp [Matrix.diag_apply, Matrix.mul_apply, hki.symm]
  · simp

/-- Existence of a Hilbert–Schmidt orthonormal matrix pair whenever $d \ge 2$. -/
theorem exists_isOrthonormalMatPair_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ V : MatPair d, IsOrthonormalMatPair V := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congr_arg Fin.val h
  refine ⟨(Matrix.single i₀ i₀ 1, Matrix.single i₁ i₁ 1), ?_, ?_, ?_, ?_⟩
  · rw [trace_conjTranspose_mul_single_diag]; simp
  · rw [trace_conjTranspose_mul_single_diag]; simp [h01]
  · rw [trace_conjTranspose_mul_single_diag]; simp [h01.symm]
  · rw [trace_conjTranspose_mul_single_diag]; simp

/-! ### 2. Block-Operator Quantities $S_V, S_V^*, h_V, g_V, P_{V^\perp}, K_V$ -/

/-- The $\mathbb{C}$-linear operator $S_V : \mathcal{K} \to \mathcal{K}$ sending $W = (W_1, W_2)$
to $(V_1^* W_1 + V_2^* W_2, W_1 V_1^* + W_2 V_2^*)$. -/
def sOp {d : ℕ} (V : MatPair d) : MatPair d →ₗ[ℂ] MatPair d where
  toFun W := (V.1ᴴ * W.1 + V.2ᴴ * W.2, W.1 * V.1ᴴ + W.2 * V.2ᴴ)
  map_add' W₁ W₂ := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, mul_add, add_mul, Matrix.add_apply] <;> ring
  map_smul' c W := by ext <;> simp

@[simp, grind =] theorem sOp_apply {d : ℕ} (V W : MatPair d) :
    sOp V W = (V.1ᴴ * W.1 + V.2ᴴ * W.2, W.1 * V.1ᴴ + W.2 * V.2ᴴ) := rfl
@[simp] theorem sOp_fst {d : ℕ} (V W : MatPair d) : (sOp V W).1 = V.1ᴴ * W.1 + V.2ᴴ * W.2 := rfl
@[simp] theorem sOp_snd {d : ℕ} (V W : MatPair d) : (sOp V W).2 = W.1 * V.1ᴴ + W.2 * V.2ᴴ := rfl
theorem sOp_zero_left {d : ℕ} (W : MatPair d) : sOp 0 W = 0 := by ext <;> simp

theorem sOp_add_left {d : ℕ} (V₁ V₂ W : MatPair d) :
    sOp (V₁ + V₂) W = sOp V₁ W + sOp V₂ W := by
  ext <;> simp only [sOp_fst, sOp_snd, Prod.fst_add, Prod.snd_add, Matrix.conjTranspose_add,
    add_mul, mul_add, Matrix.add_apply] <;> ring

theorem sOp_smul_left {d : ℕ} (c : ℂ) (V W : MatPair d) :
    sOp (c • V) W = star c • sOp V W := by
  ext <;> simp [Matrix.conjTranspose_smul]

theorem sOp_sub_left {d : ℕ} (V₁ V₂ W : MatPair d) :
    sOp (V₁ - V₂) W = sOp V₁ W - sOp V₂ W := by
  rw [sub_eq_add_neg, sOp_add_left, show -V₂ = (-1 : ℂ) • V₂ by simp, sOp_smul_left]
  simp [sub_eq_add_neg]

/-- Symmetry $\langle S_{V'} V, S_V W \rangle_{\mathcal{K}} = \langle S_W V, S_V V'
\rangle_{\mathcal{K}}$ by cyclicity of the matrix trace. -/
theorem innerK_sOp_swap {d : ℕ} (V V' W : MatPair d) :
    innerK (sOp V' V) (sOp V W) = innerK (sOp W V) (sOp V V') := by
  simp only [innerK_def, sOp_fst, sOp_snd, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, add_mul, mul_add, Matrix.trace_add]
  rw [Matrix.trace_mul_comm (V.1ᴴ * V'.1) (V.1ᴴ * W.1),
    Matrix.trace_mul_comm (V.1ᴴ * V'.1) (V.2ᴴ * W.2),
    Matrix.trace_mul_comm (V.2ᴴ * V'.2) (V.1ᴴ * W.1),
    Matrix.trace_mul_comm (V.2ᴴ * V'.2) (V.2ᴴ * W.2),
    Matrix.trace_mul_comm (V'.1 * V.1ᴴ) (W.1 * V.1ᴴ),
    Matrix.trace_mul_comm (V'.1 * V.1ᴴ) (W.2 * V.2ᴴ),
    Matrix.trace_mul_comm (V'.2 * V.2ᴴ) (W.1 * V.1ᴴ),
    Matrix.trace_mul_comm (V'.2 * V.2ᴴ) (W.2 * V.2ᴴ)]
  ring

/-- The Hilbert–Schmidt adjoint $S_V^* : \mathcal{K} \to \mathcal{K}$ sending $Z = (Z_1, Z_2)$ to
$(V_1 Z_1 + Z_2 V_1, V_2 Z_1 + Z_2 V_2)$. -/
def sAdjointOp {d : ℕ} (V : MatPair d) : MatPair d →ₗ[ℂ] MatPair d where
  toFun Z := (V.1 * Z.1 + Z.2 * V.1, V.2 * Z.1 + Z.2 * V.2)
  map_add' Z₁ Z₂ := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, mul_add, add_mul, Matrix.add_apply] <;> ring
  map_smul' c Z := by ext <;> simp

@[simp, grind =] theorem sAdjointOp_apply {d : ℕ} (V Z : MatPair d) :
    sAdjointOp V Z = (V.1 * Z.1 + Z.2 * V.1, V.2 * Z.1 + Z.2 * V.2) := rfl
@[simp] theorem sAdjointOp_fst {d : ℕ} (V Z : MatPair d) :
    (sAdjointOp V Z).1 = V.1 * Z.1 + Z.2 * V.1 := rfl
@[simp] theorem sAdjointOp_snd {d : ℕ} (V Z : MatPair d) :
    (sAdjointOp V Z).2 = V.2 * Z.1 + Z.2 * V.2 := rfl

/-- Adjointness $\langle S_V W, Z \rangle_{\mathcal{K}} = \langle W, S_V^* Z
\rangle_{\mathcal{K}}$ on `MatPair d`. -/
theorem innerK_sOp_eq_innerK_sAdjointOp {d : ℕ} (V W Z : MatPair d) :
    innerK (sOp V W) Z = innerK W (sAdjointOp V Z) := by
  simp only [innerK_def, sOp_fst, sOp_snd, sAdjointOp_fst, sAdjointOp_snd,
    Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    add_mul, mul_add, Matrix.trace_add, mul_assoc]
  rw [Matrix.trace_mul_comm V.1 (W.1ᴴ * Z.2), Matrix.trace_mul_comm V.2 (W.2ᴴ * Z.2)]
  simp only [mul_assoc]; ring

theorem innerK_sAdjointOp_left {d : ℕ} (V Z W : MatPair d) :
    innerK (sAdjointOp V Z) W = innerK Z (sOp V W) := by
  rw [← innerK_conj_symm W (sAdjointOp V Z), ← innerK_sOp_eq_innerK_sAdjointOp, innerK_conj_symm]

theorem innerK_sAdjointOp_sOp_self {d : ℕ} (V W : MatPair d) :
    innerK W (sAdjointOp V (sOp V W)) = (normSqK (sOp V W) : ℂ) := by
  rw [← innerK_sOp_eq_innerK_sAdjointOp, innerK_self_eq_ofReal_normSqK]

/-- The diagonal block scalar $h_V = \frac{1}{2} \|S_V V\|_{\mathcal{K}}^2$. -/
noncomputable def hVal {d : ℕ} (V : MatPair d) : ℝ := (1 / 2 : ℝ) * normSqK (sOp V V)

theorem hVal_def {d : ℕ} (V : MatPair d) : hVal V = (1 / 2 : ℝ) * normSqK (sOp V V) := rfl

theorem hVal_nonneg {d : ℕ} (V : MatPair d) : 0 ≤ hVal V :=
  mul_nonneg (by norm_num) (normSqK_nonneg _)

theorem innerK_self_sAdjointOp_sOp {d : ℕ} (V : MatPair d) :
    innerK V (sAdjointOp V (sOp V V)) = (2 * hVal V : ℂ) := by
  rw [innerK_sAdjointOp_sOp_self, hVal_def]; push_cast; ring

/-- The off-diagonal vector $g_V = \frac{1}{\sqrt{2}}(S_V^* S_V V - h_V V) \in V^\perp$. -/
noncomputable def gVec {d : ℕ} (V : MatPair d) : MatPair d :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (sAdjointOp V (sOp V V) - (hVal V : ℂ) • V)

theorem gVec_def {d : ℕ} (V : MatPair d) :
    gVec V = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (sAdjointOp V (sOp V V) - (hVal V : ℂ) • V) := rfl

theorem IsOrthonormalMatPair.innerK_self_gVec {d : ℕ} {V : MatPair d}
    (hV : IsOrthonormalMatPair V) : innerK V (gVec V) = 0 := by
  rw [gVec_def, innerK_smul_right, innerK_sub_right, innerK_smul_right,
    innerK_self_sAdjointOp_sOp, hV.innerK_self]; push_cast; ring

theorem innerK_gVec_of_innerK_eq_zero {d : ℕ} {V W : MatPair d} (hVW : innerK V W = 0) :
    innerK (gVec V) W = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * innerK (sOp V V) (sOp V W) := by
  rw [gVec_def, innerK_smul_left, innerK_sub_left, innerK_smul_left, hVW, mul_zero, sub_zero,
    innerK_sAdjointOp_left, Complex.star_def, Complex.conj_ofReal]

/-- Orthogonal projection $P_{V^\perp} W = W - \frac{1}{2} \langle V, W \rangle_{\mathcal{K}} V$
onto $V^\perp$ when $\|V\|_{\mathcal{K}}^2 = 2$. -/
noncomputable def projVPerp {d : ℕ} (V : MatPair d) : MatPair d →ₗ[ℂ] MatPair d where
  toFun W := W - ((1 / 2 : ℂ) * innerK V W) • V
  map_add' W₁ W₂ := by rw [innerK_add_right, mul_add, add_smul]; abel
  map_smul' c W := by
    rw [innerK_smul_right, RingHom.id_apply, smul_sub, ← mul_assoc, mul_comm (1 / 2 : ℂ) c,
      mul_assoc, mul_smul]

@[simp, grind =] theorem projVPerp_apply {d : ℕ} (V W : MatPair d) :
    projVPerp V W = W - ((1 / 2 : ℂ) * innerK V W) • V := rfl

theorem projVPerp_eq_self_of_innerK_eq_zero {d : ℕ} {V W : MatPair d} (hVW : innerK V W = 0) :
    projVPerp V W = W := by simp [hVW]

theorem IsOrthonormalMatPair.innerK_self_projVPerp {d : ℕ} {V : MatPair d}
    (hV : IsOrthonormalMatPair V) (W : MatPair d) : innerK V (projVPerp V W) = 0 := by
  rw [projVPerp_apply, innerK_sub_right, innerK_smul_right, hV.innerK_self]; ring

theorem IsOrthonormalMatPair.projVPerp_self {d : ℕ} {V : MatPair d}
    (hV : IsOrthonormalMatPair V) : projVPerp V V = 0 := by
  rw [projVPerp_apply, hV.innerK_self]; norm_num

theorem gVec_eq_smul_projVPerp {d : ℕ} (V : MatPair d) :
    gVec V = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • projVPerp V (sAdjointOp V (sOp V V)) := by
  rw [gVec_def, projVPerp_apply, innerK_self_sAdjointOp_sOp]
  congr 2
  have h : (1 / 2 : ℂ) * (2 * (hVal V : ℂ)) = (hVal V : ℂ) := by ring
  rw [h]

/-- Compressed transverse operator $K_V = P_{V^\perp} S_V^* S_V P_{V^\perp}$ on `MatPair d`. -/
noncomputable def kOp {d : ℕ} (V : MatPair d) : MatPair d →ₗ[ℂ] MatPair d :=
  projVPerp V ∘ₗ sAdjointOp V ∘ₗ sOp V ∘ₗ projVPerp V

theorem kOp_def {d : ℕ} (V : MatPair d) :
    kOp V = projVPerp V ∘ₗ sAdjointOp V ∘ₗ sOp V ∘ₗ projVPerp V := rfl

@[simp] theorem kOp_apply {d : ℕ} (V W : MatPair d) :
    kOp V W = projVPerp V (sAdjointOp V (sOp V (projVPerp V W))) := rfl

/-- The quadratic form $\|S_V W\|_{\mathcal{K}}^2$ associated to $K_V$ on $V^\perp$. -/
noncomputable def kOpApply {d : ℕ} (V W : MatPair d) : ℝ := normSqK (sOp V W)

theorem kOpApply_def {d : ℕ} (V W : MatPair d) : kOpApply V W = normSqK (sOp V W) := rfl
theorem kOpApply_nonneg {d : ℕ} (V W : MatPair d) : 0 ≤ kOpApply V W := normSqK_nonneg (sOp V W)

theorem innerK_kOp_eq_of_innerK_eq_zero {d : ℕ} {V W : MatPair d} (hVW : innerK V W = 0) :
    innerK W (kOp V W) = (kOpApply V W : ℂ) := by
  have hWV : innerK W V = 0 := by rw [← innerK_conj_symm, hVW, star_zero]
  rw [kOp_apply, projVPerp_eq_self_of_innerK_eq_zero hVW, projVPerp_apply, innerK_sub_right,
    innerK_smul_right, hWV, mul_zero, sub_zero, innerK_sAdjointOp_sOp_self, kOpApply_def]

theorem re_innerK_kOp_eq_kOpApply {d : ℕ} {V W : MatPair d} (hVW : innerK V W = 0) :
    (innerK W (kOp V W)).re = kOpApply V W := by
  rw [innerK_kOp_eq_of_innerK_eq_zero hVW, Complex.ofReal_re]

/-! ### 3. Maximally Entangled Contractions and Orthonormal Schmidt Parametrization -/

private lemma twoCopy13_24_vecKet_map_star_apply {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ)
    (p : (Fin d × Fin d) × (Fin d × Fin d)) :
    twoCopyToEuclidean13_24 d (vecKet X ⊗ₜ[ℂ] vecKet (Y.map star)) p =
      X p.1.1 p.2.1 * star (Y p.1.2 p.2.2) := by
  rw [twoCopyToEuclidean13_24_tmul, bipartiteEquiv_vecKet_apply, bipartiteEquiv_vecKet_apply,
    Matrix.map_apply]

private lemma sum_omegaProjMatrix_mul {d : ℕ} (f : Fin d × Fin d → ℂ) (p : Fin d × Fin d) :
    (∑ q : Fin d × Fin d, omegaProjMatrix d p q * f q) =
      if p.1 = p.2 then ∑ j : Fin d, f (j, j) else 0 := by
  rcases p with ⟨i, k⟩
  by_cases hik : i = k
  · subst hik
    simp only [omegaProjMatrix_apply, true_and, ite_mul, one_mul, zero_mul, ite_true]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; simp [hlj.symm]
    · simp
  · simp [omegaProjMatrix_apply, hik]

private lemma sum_one_matrix_mul {d : ℕ} (f : Fin d × Fin d → ℂ) (p : Fin d × Fin d) :
    (∑ q : Fin d × Fin d, (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) p q * f q) = f p := by
  simp [Matrix.one_apply]

private lemma sum_prod_ite_eq {d : ℕ} (f : Fin d × Fin d → ℂ) :
    (∑ p : Fin d × Fin d, (if p.1 = p.2 then f p else 0)) = ∑ i : Fin d, f (i, i) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [hki.symm]
  · simp

private lemma inner_kronecker_toEuclideanLin_eq_sum {d : ℕ}
    (A B : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (x₁ x₂ : EuclideanSpace ℂ ((Fin d × Fin d) × (Fin d × Fin d))) :
    ⟪x₁, (A ⊗ₖ B).toEuclideanLin x₂⟫_ℂ =
      ∑ p₁ : Fin d × Fin d, ∑ p₂ : Fin d × Fin d, star (x₁ (p₁, p₂)) *
        ∑ q₁ : Fin d × Fin d, A p₁ q₁ * ∑ q₂ : Fin d × Fin d, B p₂ q₂ * x₂ (q₁, q₂) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
  simp only [RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [← Complex.star_def, mul_comm, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q₂ _ ↦ by rw [Matrix.kroneckerMap_apply]; ring

/-- Contraction of $|\mathrm{vec}\, X_1\rangle \otimes |\mathrm{vec}\, \overline{Y_1}\rangle$ and
$|\mathrm{vec}\, X_2\rangle \otimes |\mathrm{vec}\, \overline{Y_2}\rangle$ against
$P_\Omega^{(13)} \otimes P_\Omega^{(24)}$. -/
theorem inner_omegaProj_kronecker_omegaProj_vecKet_map_star {d : ℕ}
    (X₁ X₂ Y₁ Y₂ : Matrix (Fin d) (Fin d) ℂ) :
    ⟪twoCopyToEuclidean13_24 d (vecKet X₁ ⊗ₜ[ℂ] vecKet (Y₁.map star)),
      ((omegaProjMatrix d) ⊗ₖ (omegaProjMatrix d)).toEuclideanLin
        (twoCopyToEuclidean13_24 d (vecKet X₂ ⊗ₜ[ℂ] vecKet (Y₂.map star)))⟫_ℂ =
      (X₁ᴴ * Y₁).trace * star (X₂ᴴ * Y₂).trace := by
  rw [inner_kronecker_toEuclideanLin_eq_sum]
  simp only [twoCopy13_24_vecKet_map_star_apply, sum_omegaProjMatrix_mul]
  have hstep1 : ∀ p₁ : Fin d × Fin d,
      (∑ p₂ : Fin d × Fin d, star (X₁ p₁.1 p₂.1 * star (Y₁ p₁.2 p₂.2)) *
        (if p₁.1 = p₁.2 then ∑ j₁ : Fin d,
          (if p₂.1 = p₂.2 then ∑ j₂ : Fin d, X₂ j₁ j₂ * star (Y₂ j₁ j₂) else 0) else 0)) =
      if p₁.1 = p₁.2 then
        (∑ i₂ : Fin d, star (X₁ p₁.1 i₂) * Y₁ p₁.2 i₂) *
          (∑ j₁ : Fin d, ∑ j₂ : Fin d, X₂ j₁ j₂ * star (Y₂ j₁ j₂))
      else 0 := fun p₁ ↦ by
    by_cases hp₁ : p₁.1 = p₁.2
    · simp only [hp₁, ite_true]
      have hp₂ : ∀ p₂ : Fin d × Fin d,
          star (X₁ p₁.2 p₂.1 * star (Y₁ p₁.2 p₂.2)) *
            (∑ j₁ : Fin d, if p₂.1 = p₂.2 then ∑ j₂ : Fin d, X₂ j₁ j₂ * star (Y₂ j₁ j₂) else 0) =
          if p₂.1 = p₂.2 then (star (X₁ p₁.2 p₂.1) * Y₁ p₁.2 p₂.2) *
            (∑ j₁ : Fin d, ∑ j₂ : Fin d, X₂ j₁ j₂ * star (Y₂ j₁ j₂)) else 0 := fun p₂ ↦ by
        by_cases h : p₂.1 = p₂.2 <;> simp [h, mul_comm]
      simp_rw [hp₂, sum_prod_ite_eq, ← Finset.sum_mul]
    · simp [hp₁]
  simp_rw [hstep1, sum_prod_ite_eq, ← Finset.sum_mul]
  congr 1
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_sum, star_mul', star_star]
    rw [Finset.sum_comm]

/-- Contraction of $|\mathrm{vec}\, X_1\rangle \otimes |\mathrm{vec}\, \overline{Y_1}\rangle$ and
$|\mathrm{vec}\, X_2\rangle \otimes |\mathrm{vec}\, \overline{Y_2}\rangle$ against
$P_\Omega^{(13)} \otimes I_{24}$. -/
theorem inner_omegaProj_kronecker_one_vecKet_map_star {d : ℕ}
    (X₁ X₂ Y₁ Y₂ : Matrix (Fin d) (Fin d) ℂ) :
    ⟪twoCopyToEuclidean13_24 d (vecKet X₁ ⊗ₜ[ℂ] vecKet (Y₁.map star)),
      ((omegaProjMatrix d) ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).toEuclideanLin
        (twoCopyToEuclidean13_24 d (vecKet X₂ ⊗ₜ[ℂ] vecKet (Y₂.map star)))⟫_ℂ =
      ((X₂ᴴ * Y₂)ᴴ * (X₁ᴴ * Y₁)).trace := by
  rw [inner_kronecker_toEuclideanLin_eq_sum]
  simp only [twoCopy13_24_vecKet_map_star_apply, sum_one_matrix_mul, sum_omegaProjMatrix_mul]
  have hstep : ∀ p₁ : Fin d × Fin d,
      (∑ p₂ : Fin d × Fin d, star (X₁ p₁.1 p₂.1 * star (Y₁ p₁.2 p₂.2)) *
        (if p₁.1 = p₁.2 then ∑ j₁ : Fin d, X₂ j₁ p₂.1 * star (Y₂ j₁ p₂.2) else 0)) =
      if p₁.1 = p₁.2 then
        ∑ i₂ : Fin d, ∑ i₄ : Fin d,
          (star (X₁ p₁.1 i₂) * Y₁ p₁.2 i₄) * (∑ j₁ : Fin d, X₂ j₁ i₂ * star (Y₂ j₁ i₄))
      else 0 := fun p₁ ↦ by
    by_cases hp₁ : p₁.1 = p₁.2
    · simp only [hp₁, ite_true, Fintype.sum_prod_type, star_mul', star_star]
    · simp [hp₁]
  simp_rw [hstep, sum_prod_ite_eq]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i₄ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [← Finset.sum_mul, mul_comm]

/-- Contraction of $|\mathrm{vec}\, X_1\rangle \otimes |\mathrm{vec}\, \overline{Y_1}\rangle$ and
$|\mathrm{vec}\, X_2\rangle \otimes |\mathrm{vec}\, \overline{Y_2}\rangle$ against
$I_{13} \otimes P_\Omega^{(24)}$. -/
theorem inner_one_kronecker_omegaProj_vecKet_map_star {d : ℕ}
    (X₁ X₂ Y₁ Y₂ : Matrix (Fin d) (Fin d) ℂ) :
    ⟪twoCopyToEuclidean13_24 d (vecKet X₁ ⊗ₜ[ℂ] vecKet (Y₁.map star)),
      ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ (omegaProjMatrix d)).toEuclideanLin
        (twoCopyToEuclidean13_24 d (vecKet X₂ ⊗ₜ[ℂ] vecKet (Y₂.map star)))⟫_ℂ =
      ((Y₂ * X₂ᴴ)ᴴ * (Y₁ * X₁ᴴ)).trace := by
  rw [inner_kronecker_toEuclideanLin_eq_sum]
  simp only [twoCopy13_24_vecKet_map_star_apply, sum_omegaProjMatrix_mul, sum_one_matrix_mul]
  have hstep : ∀ p₁ : Fin d × Fin d,
      (∑ p₂ : Fin d × Fin d, star (X₁ p₁.1 p₂.1 * star (Y₁ p₁.2 p₂.2)) *
        (if p₂.1 = p₂.2 then ∑ j₂ : Fin d, X₂ p₁.1 j₂ * star (Y₂ p₁.2 j₂) else 0)) =
      (∑ i₂ : Fin d, star (X₁ p₁.1 i₂) * Y₁ p₁.2 i₂) *
        (∑ j₂ : Fin d, X₂ p₁.1 j₂ * star (Y₂ p₁.2 j₂)) := fun p₁ ↦ by
    have hp₂ : ∀ p₂ : Fin d × Fin d,
        star (X₁ p₁.1 p₂.1 * star (Y₁ p₁.2 p₂.2)) *
          (if p₂.1 = p₂.2 then ∑ j₂ : Fin d, X₂ p₁.1 j₂ * star (Y₂ p₁.2 j₂) else 0) =
        if p₂.1 = p₂.2 then (star (X₁ p₁.1 p₂.1) * Y₁ p₁.2 p₂.2) *
          (∑ j₂ : Fin d, X₂ p₁.1 j₂ * star (Y₂ p₁.2 j₂)) else 0 := fun p₂ ↦ by
      by_cases h : p₂.1 = p₂.2 <;> simp [h, mul_comm]
    simp_rw [hp₂, sum_prod_ite_eq, ← Finset.sum_mul]
  simp_rw [hstep, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₃ _ ↦ ?_
  rw [mul_comm]
  congr 1
  · exact Finset.sum_congr rfl fun j₂ _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun i₂ _ ↦ mul_comm _ _

/-- Two-term bipartite test vector $|\psi_{V,W}\rangle = \sum_{i=1}^2 |\mathrm{vec}\, V_i\rangle
\otimes |\mathrm{vec}\, \overline{W_i}\rangle \in \mathrm{TwoCopyH}\, d$. -/
noncomputable def bipartitePsi {d : ℕ} (V W : MatPair d) : TwoCopyH d :=
  vecKet V.1 ⊗ₜ[ℂ] vecKet (W.1.map star) + vecKet V.2 ⊗ₜ[ℂ] vecKet (W.2.map star)
theorem bipartitePsi_def {d : ℕ} (V W : MatPair d) :
    bipartitePsi V W =
      vecKet V.1 ⊗ₜ[ℂ] vecKet (W.1.map star) + vecKet V.2 ⊗ₜ[ℂ] vecKet (W.2.map star) := rfl
theorem hasSchmidtRankAtMost_two_bipartitePsi {d : ℕ} (V W : MatPair d) :
    HasSchmidtRankAtMost 2 (bipartitePsi V W) := hasSchmidtRankAtMost_two_add_tmul _ _ _ _

private lemma trace_conjTranspose_map_star_mul_self {d : ℕ} (Y : Matrix (Fin d) (Fin d) ℂ) :
    ((Y.map star)ᴴ * Y.map star).trace = (Yᴴ * Y).trace := by
  have hstar : ((Y.map star)ᴴ * Y.map star).trace = star (Yᴴ * Y).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.map_apply, star_sum, star_mul', star_star]
  rw [hstar, star_trace_conjTranspose_mul]

theorem IsOrthonormalMatPair.inner_bipartitePsi_self {d : ℕ} {V : MatPair d}
    (hV : IsOrthonormalMatPair V) (W : MatPair d) :
    ⟪bipartitePsi V W, bipartitePsi V W⟫_ℂ = (normSqK W : ℂ) := by
  have hadd1 (a b c : TwoCopyH d) : ⟪a + b, c⟫_ℂ = ⟪a, c⟫_ℂ + ⟪b, c⟫_ℂ := inner_add_left a b c
  have hadd2 (a b c : TwoCopyH d) : ⟪a, b + c⟫_ℂ = ⟪a, b⟫_ℂ + ⟪a, c⟫_ℂ := inner_add_right a b c
  rw [bipartitePsi_def, hadd1, hadd2, hadd2]
  simp only [TensorProduct.inner_tmul, inner_vecKet_eq_trace, hV.1, hV.2.1, hV.2.2.1, hV.2.2.2,
    one_mul, zero_mul, add_zero, zero_add, trace_conjTranspose_map_star_mul_self]
  rw [← innerK_def, innerK_self_eq_ofReal_normSqK]

theorem IsOrthonormalMatPair.norm_bipartitePsi_sq {d : ℕ} {V : MatPair d}
    (hV : IsOrthonormalMatPair V) (W : MatPair d) :
    ‖bipartitePsi V W‖ ^ 2 = normSqK W := by
  have hsq : RCLike.re ⟪bipartitePsi V W, bipartitePsi V W⟫_ℂ = ‖bipartitePsi V W‖ ^ 2 :=
    inner_self_eq_norm_sq (bipartitePsi V W)
  rw [← hsq, hV.inner_bipartitePsi_self]; simp

theorem inner_omegaProj_kronecker_omegaProj_bipartitePsi {d : ℕ} (V W : MatPair d) :
    ⟪twoCopyToEuclidean13_24 d (bipartitePsi V W),
      ((omegaProjMatrix d) ⊗ₖ (omegaProjMatrix d)).toEuclideanLin
        (twoCopyToEuclidean13_24 d (bipartitePsi V W))⟫_ℂ =
      (Complex.normSq (innerK V W) : ℂ) := by
  simp only [bipartitePsi_def, map_add, inner_add_left, inner_add_right,
    inner_omegaProj_kronecker_omegaProj_vecKet_map_star]
  rw [← Complex.mul_conj, ← Complex.star_def, innerK_def, star_add]; ring

theorem inner_omegaProj_kronecker_one_add_one_kronecker_omegaProj_bipartitePsi {d : ℕ}
    (V W : MatPair d) :
    ⟪twoCopyToEuclidean13_24 d (bipartitePsi V W),
      ((omegaProjMatrix d) ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).toEuclideanLin
        (twoCopyToEuclidean13_24 d (bipartitePsi V W))⟫_ℂ +
    ⟪twoCopyToEuclidean13_24 d (bipartitePsi V W),
      ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ (omegaProjMatrix d)).toEuclideanLin
        (twoCopyToEuclidean13_24 d (bipartitePsi V W))⟫_ℂ =
      (normSqK (sOp V W) : ℂ) := by
  simp only [bipartitePsi_def, map_add, inner_add_left, inner_add_right,
    inner_omegaProj_kronecker_one_vecKet_map_star,
    inner_one_kronecker_omegaProj_vecKet_map_star,
    ← innerK_self_eq_ofReal_normSqK, innerK_def, sOp_fst, sOp_snd,
    Matrix.conjTranspose_add, add_mul, mul_add, Matrix.trace_add]; ring

private lemma exists_unit_orthog_matrix {d : ℕ} (hd : 2 ≤ d) (A : Matrix (Fin d) (Fin d) ℂ) :
    ∃ B : Matrix (Fin d) (Fin d) ℂ, (Bᴴ * B).trace = 1 ∧ (Aᴴ * B).trace = 0 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congr_arg Fin.val h
  let E₀ : Matrix (Fin d) (Fin d) ℂ := Matrix.single i₀ i₀ 1
  let E₁ : Matrix (Fin d) (Fin d) ℂ := Matrix.single i₁ i₁ 1
  have hE₀₀ : (E₀ᴴ * E₀).trace = 1 := by rw [trace_conjTranspose_mul_single_diag]; simp [E₀]
  have hE₀₁ : (E₀ᴴ * E₁).trace = 0 := by rw [trace_conjTranspose_mul_single_diag]; simp [E₀, h01]
  have hE₁₀ : (E₁ᴴ * E₀).trace = 0 := by
    rw [trace_conjTranspose_mul_single_diag]; simp [E₁, h01.symm]
  have hE₁₁ : (E₁ᴴ * E₁).trace = 1 := by rw [trace_conjTranspose_mul_single_diag]; simp [E₁]
  set a₀ : ℂ := (Aᴴ * E₀).trace
  set a₁ : ℂ := (Aᴴ * E₁).trace
  by_cases ha₀ : a₀ = 0
  · exact ⟨E₀, hE₀₀, ha₀⟩
  · let B' : Matrix (Fin d) (Fin d) ℂ := a₁ • E₀ - a₀ • E₁
    have hAB' : (Aᴴ * B').trace = 0 := by
      simp only [B', mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
        a₀, a₁]; ring
    have hB'norm : (B'ᴴ * B').trace = (Complex.normSq a₁ + Complex.normSq a₀ : ℂ) := by
      simp only [B', Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, sub_mul, mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, hE₀₀, hE₀₁, hE₁₀,
        hE₁₁, smul_eq_mul, mul_one, mul_zero, sub_zero, zero_sub, sub_neg_eq_add]
      rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj]
    have hr_pos : 0 < Complex.normSq a₁ + Complex.normSq a₀ :=
      add_pos_of_nonneg_of_pos (Complex.normSq_nonneg a₁) (Complex.normSq_pos.mpr ha₀)
    let c : ℝ := (Real.sqrt (Complex.normSq a₁ + Complex.normSq a₀))⁻¹
    refine ⟨(c : ℂ) • B', ?_, ?_⟩
    · simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        hB'norm, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      have hsq : c * (c * (Complex.normSq a₁ + Complex.normSq a₀)) = 1 := by
        dsimp only [c]
        rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hr_pos.le, inv_mul_cancel₀ hr_pos.ne']
      exact_mod_cast hsq
    · simp [Matrix.trace_smul, hAB']

private lemma exists_unit_smul_matrix {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ≠ 0) :
    ∃ (r : ℝ) (V : Matrix (Fin d) (Fin d) ℂ),
      0 < r ∧ (Vᴴ * V).trace = 1 ∧ U = (r : ℂ) • V ∧ V = ((r⁻¹ : ℝ) : ℂ) • U := by
  have hv : vecKet U ≠ 0 := fun h ↦ hU ((vecKetEquiv d).injective (by simpa using h))
  have hr : 0 < ‖vecKet U‖ := norm_pos_iff.mpr hv
  let V : Matrix (Fin d) (Fin d) ℂ := ((‖vecKet U‖⁻¹ : ℝ) : ℂ) • U
  refine ⟨‖vecKet U‖, V, hr, ?_, ?_, rfl⟩
  · simp only [V, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    rw [trace_conjTranspose_mul_self_eq_ofReal, ← norm_vecKet_sq]
    have h1 : (‖vecKet U‖⁻¹ : ℝ) * ((‖vecKet U‖⁻¹ : ℝ) * ‖vecKet U‖ ^ 2) = 1 := by
      field_simp [hr.ne']
    exact_mod_cast h1
  · simp only [V, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne',
      Complex.ofReal_one, one_smul]

private lemma map_star_ofReal_smul {d : ℕ} (r : ℝ) (Y : Matrix (Fin d) (Fin d) ℂ) :
    ((r : ℂ) • Y).map star = (r : ℂ) • Y.map star := by
  ext i j
  change star ((r : ℂ) * Y i j) = (r : ℂ) * star (Y i j)
  rw [star_mul', Complex.star_def, Complex.conj_ofReal]

private lemma exists_orthonormal_pair_of_ne_zero {d : ℕ} (hd : 2 ≤ d)
    {U₁ : Matrix (Fin d) (Fin d) ℂ} (hU₁ : U₁ ≠ 0) (U₂ Z₁ Z₂ : Matrix (Fin d) (Fin d) ℂ) :
    ∃ V W : MatPair d, IsOrthonormalMatPair V ∧
      vecKet U₁ ⊗ₜ[ℂ] vecKet (Z₁.map star) + vecKet U₂ ⊗ₜ[ℂ] vecKet (Z₂.map star) =
        bipartitePsi V W := by
  obtain ⟨r₁, V₁, _, hV₁_norm, hU₁_eq, _⟩ := exists_unit_smul_matrix hU₁
  let c : ℂ := (V₁ᴴ * U₂).trace
  let U₂' : Matrix (Fin d) (Fin d) ℂ := U₂ - c • V₁
  have hV₁U₂' : (V₁ᴴ * U₂').trace = 0 := by
    simp only [U₂', mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, hV₁_norm,
      smul_eq_mul, mul_one, c, sub_self]
  let W₁ : Matrix (Fin d) (Fin d) ℂ := (r₁ : ℂ) • Z₁ + star c • Z₂
  have hdecomp : vecKet U₁ ⊗ₜ[ℂ] vecKet (Z₁.map star) + vecKet U₂ ⊗ₜ[ℂ] vecKet (Z₂.map star) =
      vecKet V₁ ⊗ₜ[ℂ] vecKet (W₁.map star) + vecKet U₂' ⊗ₜ[ℂ] vecKet (Z₂.map star) := by
    have hU₂_eq : U₂ = c • V₁ + U₂' := by simp [U₂']
    have hW₁_map : W₁.map star = (r₁ : ℂ) • Z₁.map star + c • Z₂.map star := by
      ext i j
      change star ((r₁ : ℂ) * Z₁ i j + star c * Z₂ i j) =
        (r₁ : ℂ) * star (Z₁ i j) + c * star (Z₂ i j)
      rw [star_add, star_mul', star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
    rw [hU₁_eq, hU₂_eq, hW₁_map, vecKet_smul, vecKet_add, vecKet_smul, vecKet_add, vecKet_smul,
      vecKet_smul, TensorProduct.smul_tmul, TensorProduct.add_tmul, TensorProduct.smul_tmul,
      TensorProduct.tmul_add]
    abel
  by_cases hU₂' : U₂' = 0
  · obtain ⟨V₂, hV₂_norm, hV₁V₂⟩ := exists_unit_orthog_matrix hd V₁
    have hV₂V₁ : (V₂ᴴ * V₁).trace = 0 := by rw [← star_trace_conjTranspose_mul, hV₁V₂, star_zero]
    refine ⟨(V₁, V₂), (W₁, 0), ⟨hV₁_norm, hV₁V₂, hV₂V₁, hV₂_norm⟩, ?_⟩
    rw [hdecomp, hU₂', bipartitePsi_def]; simp
  · obtain ⟨r₂, V₂, _, hV₂_norm, hU₂'_eq, hV₂_def⟩ := exists_unit_smul_matrix hU₂'
    have hV₁V₂ : (V₁ᴴ * V₂).trace = 0 := by
      rw [hV₂_def, Matrix.mul_smul, Matrix.trace_smul, hV₁U₂', smul_zero]
    have hV₂V₁ : (V₂ᴴ * V₁).trace = 0 := by rw [← star_trace_conjTranspose_mul, hV₁V₂, star_zero]
    let W₂ : Matrix (Fin d) (Fin d) ℂ := (r₂ : ℂ) • Z₂
    refine ⟨(V₁, V₂), (W₁, W₂), ⟨hV₁_norm, hV₁V₂, hV₂V₁, hV₂_norm⟩, ?_⟩
    have hW₂_map : W₂.map star = (r₂ : ℂ) • Z₂.map star := map_star_ofReal_smul r₂ Z₂
    rw [hdecomp, bipartitePsi_def, hU₂'_eq, hW₂_map, vecKet_smul, vecKet_smul,
      TensorProduct.smul_tmul]

/-- Every vector $\psi \in \mathrm{TwoCopyH}\, d$ of Schmidt rank $\le 2$ ($d \ge 2$) admits an
orthonormal parametrization $\psi = |\psi_{V,W}\rangle$ with `IsOrthonormalMatPair V`. -/
theorem exists_isOrthonormalMatPair_bipartitePsi_eq {d : ℕ} (hd : 2 ≤ d) {ψ : TwoCopyH d}
    (hψ : HasSchmidtRankAtMost 2 ψ) :
    ∃ V W : MatPair d, IsOrthonormalMatPair V ∧ ψ = bipartitePsi V W := by
  rw [hasSchmidtRankAtMost_def] at hψ
  rcases hψ with ⟨u, w, rfl⟩
  rw [Fin.sum_univ_two]
  let U₁ : Matrix (Fin d) (Fin d) ℂ := (vecKetEquiv d).symm (u 0)
  let U₂ : Matrix (Fin d) (Fin d) ℂ := (vecKetEquiv d).symm (u 1)
  let Z₁ : Matrix (Fin d) (Fin d) ℂ := ((vecKetEquiv d).symm (w 0)).map star
  let Z₂ : Matrix (Fin d) (Fin d) ℂ := ((vecKetEquiv d).symm (w 1)).map star
  have hu0 : u 0 = vecKet U₁ := ((vecKetEquiv d).apply_symm_apply (u 0)).symm
  have hu1 : u 1 = vecKet U₂ := ((vecKetEquiv d).apply_symm_apply (u 1)).symm
  have hw0 : w 0 = vecKet (Z₁.map star) := by
    have hmap : Z₁.map star = (vecKetEquiv d).symm (w 0) := by ext; simp [Z₁]
    rw [hmap]; exact ((vecKetEquiv d).apply_symm_apply (w 0)).symm
  have hw1 : w 1 = vecKet (Z₂.map star) := by
    have hmap : Z₂.map star = (vecKetEquiv d).symm (w 1) := by ext; simp [Z₂]
    rw [hmap]; exact ((vecKetEquiv d).apply_symm_apply (w 1)).symm
  rw [hu0, hu1, hw0, hw1]
  by_cases hU₁ : U₁ = 0
  · by_cases hU₂ : U₂ = 0
    · obtain ⟨V, hV⟩ := exists_isOrthonormalMatPair_of_two_le hd
      exact ⟨V, (0, 0), hV, by simp [hU₁, hU₂, bipartitePsi_def]⟩
    · obtain ⟨V, W, hV, hEq⟩ := exists_orthonormal_pair_of_ne_zero hd hU₂ 0 Z₂ 0
      exact ⟨V, W, hV, by simpa [hU₁] using hEq⟩
  · exact exists_orthonormal_pair_of_ne_zero hd hU₁ U₂ Z₁ Z₂

/-! ### 4. Endpoint Reduction Equivalence (`endpoint_reduction_tfae`) -/

private lemma partialTranspose_wernerState_neg_half_kronecker (d : ℕ) :
    let den : ℝ := (d : ℝ) ^ 2 + (-1 / 2 : ℝ) * d
    partialTranspose (wernerState d (-1 / 2)) ⊗ₖ partialTranspose (wernerState d (-1 / 2)) =
      (((den⁻¹ * den⁻¹ / 2 : ℝ) : ℂ)) •
        ((2 : ℂ) • (1 : Matrix ((Fin d × Fin d) × (Fin d × Fin d))
            ((Fin d × Fin d) × (Fin d × Fin d)) ℂ) -
          (omegaProjMatrix d ⊗ₖ 1 + 1 ⊗ₖ omegaProjMatrix d) +
          (1 / 2 : ℂ) • (omegaProjMatrix d ⊗ₖ omegaProjMatrix d)) := by
  rw [partialTranspose_wernerState]
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.one_apply, omegaProjMatrix_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases h1 : p₁ = q₁ <;> by_cases h2 : p₂ = q₂ <;>
    simp only [h1, h2, and_self, and_false, false_and, ite_true, ite_false] <;>
    split_ifs <;> push_cast <;> ring

private lemma re_kronecker_wernerState_neg_half_bipartitePsi {d : ℕ} {V : MatPair d}
    (hV : IsOrthonormalMatPair V) (W : MatPair d) :
    let den : ℝ := (d : ℝ) ^ 2 + (-1 / 2 : ℝ) * d
    (⟪twoCopyToEuclidean13_24 d (bipartitePsi V W),
      ((partialTranspose (wernerState d (-1 / 2))) ⊗ₖ
        (partialTranspose (wernerState d (-1 / 2)))).toEuclideanLin
          (twoCopyToEuclidean13_24 d (bipartitePsi V W))⟫_ℂ).re =
      (den⁻¹ * den⁻¹ / 2) *
        (2 * normSqK W + (1 / 2 : ℝ) * Complex.normSq (innerK V W) - normSqK (sOp V W)) := by
  intro den
  set x := twoCopyToEuclidean13_24 d (bipartitePsi V W)
  have hx_self : ⟪x, x⟫_ℂ = (normSqK W : ℂ) := by
    have hmap : ⟪x, x⟫_ℂ = ⟪bipartitePsi V W, bipartitePsi V W⟫_ℂ :=
      (twoCopyToEuclidean13_24 d).inner_map_map _ _
    rw [hmap, hV.inner_bipartitePsi_self]
  rw [partialTranspose_wernerState_neg_half_kronecker d]
  simp only [map_smul, map_add, map_sub, Matrix.toLpLin_one, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply, inner_smul_right,
    inner_add_right, inner_sub_right]
  rw [hx_self, inner_omegaProj_kronecker_one_add_one_kronecker_omegaProj_bipartitePsi,
    inner_omegaProj_kronecker_omegaProj_bipartitePsi]
  have hval : ((den⁻¹ * den⁻¹ / 2 : ℝ) : ℂ) *
      ((2 : ℂ) * (normSqK W : ℂ) - (normSqK (sOp V W) : ℂ) +
        (1 / 2 : ℂ) * (Complex.normSq (innerK V W) : ℂ)) =
      (((den⁻¹ * den⁻¹ / 2) *
        (2 * normSqK W + (1 / 2 : ℝ) * Complex.normSq (innerK V W) -
          normSqK (sOp V W)) : ℝ) : ℂ) := by push_cast; ring
  rw [hval, Complex.ofReal_re]

private lemma endpoint_iff_one_two {d : ℕ} (hd : 2 ≤ d) :
    IsRCopyUndistillable 2 (wernerState d (-1 / 2)) ↔
      ∀ V : MatPair d, IsOrthonormalMatPair V → ∀ W : MatPair d,
        normSqK (sOp V W) ≤ 2 * normSqK W + (1 / 2 : ℝ) * Complex.normSq (innerK V W) := by
  rw [isTwoCopyUndistillable_iff_kronecker_forall]
  have hden : 0 < (d : ℝ) ^ 2 + (-1 / 2 : ℝ) * d :=
    wernerDenom_pos hd ⟨by norm_num, by norm_num⟩
  have hscale : 0 < ((d : ℝ) ^ 2 + (-1 / 2 : ℝ) * d)⁻¹ *
      ((d : ℝ) ^ 2 + (-1 / 2 : ℝ) * d)⁻¹ / 2 := by positivity
  refine ⟨fun h V hV W ↦ ?_, fun h ψ hsr ↦ ?_⟩
  · have h0 := h (bipartitePsi V W) (hasSchmidtRankAtMost_two_bipartitePsi V W)
    rw [re_kronecker_wernerState_neg_half_bipartitePsi hV W] at h0
    linarith [nonneg_of_mul_nonneg_right h0 hscale]
  · obtain ⟨V, W, hV, rfl⟩ := exists_isOrthonormalMatPair_bipartitePsi_eq hd hsr
    rw [re_kronecker_wernerState_neg_half_bipartitePsi hV W]
    exact mul_nonneg hscale.le (by linarith [h V hV W])

private lemma endpoint_iff_two_three {d : ℕ} :
    (∀ V : MatPair d, IsOrthonormalMatPair V → ∀ W : MatPair d,
      normSqK (sOp V W) ≤ 2 * normSqK W + (1 / 2 : ℝ) * Complex.normSq (innerK V W)) ↔
    (∀ V : MatPair d, IsOrthonormalMatPair V → ∀ W : MatPair d,
      (innerK W (sAdjointOp V (sOp V W))).re ≤
        (innerK W ((2 : ℂ) • W + ((1 / 2 : ℂ) * innerK V W) • V)).re) := by
  refine forall_congr' fun V ↦ imp_congr_right fun _ ↦ forall_congr' fun W ↦ ?_
  have hlhs : (innerK W (sAdjointOp V (sOp V W))).re = normSqK (sOp V W) := by
    rw [innerK_sAdjointOp_sOp_self, Complex.ofReal_re]
  have hrhs : (innerK W ((2 : ℂ) • W + ((1 / 2 : ℂ) * innerK V W) • V)).re =
      2 * normSqK W + (1 / 2 : ℝ) * Complex.normSq (innerK V W) := by
    rw [innerK_add_right, innerK_smul_right, innerK_smul_right, innerK_self_eq_ofReal_normSqK,
      ← innerK_conj_symm V W, mul_assoc, Complex.star_def, Complex.mul_conj]
    have h : (2 : ℂ) * (normSqK W : ℂ) + (1 / 2 : ℂ) * (Complex.normSq (innerK V W) : ℂ) =
        ((2 * normSqK W + (1 / 2 : ℝ) * Complex.normSq (innerK V W) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h, Complex.ofReal_re]
  rw [hlhs, hrhs]

private lemma block_quadratic_identity {d : ℕ} {V W : MatPair d} (hV : IsOrthonormalMatPair V)
    (hVW : innerK V W = 0) (α : ℂ) :
    let uV : MatPair d := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • V
    2 * normSqK (α • uV + W) + (1 / 2 : ℝ) * Complex.normSq (innerK V (α • uV + W)) -
        normSqK (sOp V (α • uV + W)) =
      (3 - hVal V) * Complex.normSq α - 2 * (star α * innerK (gVec V) W).re +
        (2 * normSqK W - kOpApply V W) := by
  intro uV
  have hsqrt2_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have huV_norm : normSqK uV = 1 := by
    rw [normSqK_smul, hV.normSqK_eq_two, Complex.normSq_ofReal, hsqrt2_sq]; norm_num
  have huVW : innerK uV W = 0 := by rw [innerK_smul_left, hVW, mul_zero]
  have hnormZ : normSqK (α • uV + W) = Complex.normSq α + normSqK W := by
    rw [normSqK_add, normSqK_smul, huV_norm, mul_one, innerK_smul_left, huVW, mul_zero,
      Complex.zero_re, mul_zero, add_zero]
  have hinnerVZ : Complex.normSq (innerK V (α • uV + W)) = 2 * Complex.normSq α := by
    rw [innerK_add_right, hVW, add_zero, innerK_smul_right, innerK_smul_right, hV.innerK_self,
      map_mul, map_mul, Complex.normSq_ofReal, hsqrt2_sq,
      show Complex.normSq (2 : ℂ) = 4 by norm_num]; ring
  have hsOp_uV : normSqK (sOp V uV) = hVal V := by
    rw [map_smul, normSqK_smul, Complex.normSq_ofReal, hsqrt2_sq, hVal_def]
  have hsOp_cross : innerK (sOp V (α • uV)) (sOp V W) = star α * innerK (gVec V) W := by
    rw [map_smul, map_smul, innerK_smul_left, innerK_smul_left, Complex.star_def,
      Complex.conj_ofReal, ← innerK_gVec_of_innerK_eq_zero hVW]
  have hnorm_sOp : normSqK (sOp V (α • uV + W)) =
      Complex.normSq α * hVal V + 2 * (star α * innerK (gVec V) W).re + kOpApply V W := by
    rw [map_add, normSqK_add, hsOp_cross, map_smul, normSqK_smul, hsOp_uV, kOpApply_def]
  rw [hnormZ, hinnerVZ, hnorm_sOp]; ring

private lemma re_star_ofReal_mul_self (s : ℝ) (z : ℂ) :
    (star ((s : ℂ) * z) * z).re = s * Complex.normSq z := by
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

private lemma schur_scalar_quad_nonneg {a b : ℝ} {z : ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : Complex.normSq z ≤ a * b) (α : ℂ) :
    0 ≤ a * Complex.normSq α - 2 * (star α * z).re + b := by
  by_cases ha0 : a = 0
  · subst ha0
    have hz0 : Complex.normSq z = 0 := le_antisymm (by simpa using hz) (Complex.normSq_nonneg z)
    rw [Complex.normSq_eq_zero.mp hz0]; simpa using hb
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hmul : a * (a * Complex.normSq α - 2 * (star α * z).re + b) =
        Complex.normSq ((a : ℂ) * α - z) + (a * b - Complex.normSq z) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im]; ring
    have hnonneg : 0 ≤ a * (a * Complex.normSq α - 2 * (star α * z).re + b) := by
      rw [hmul]; linarith [Complex.normSq_nonneg ((a : ℂ) * α - z)]
    exact nonneg_of_mul_nonneg_right hnonneg hapos

private lemma endpoint_iff_two_four {d : ℕ} :
    (∀ V : MatPair d, IsOrthonormalMatPair V → ∀ W : MatPair d,
      normSqK (sOp V W) ≤ 2 * normSqK W + (1 / 2 : ℝ) * Complex.normSq (innerK V W)) ↔
    (∀ V : MatPair d, IsOrthonormalMatPair V →
      hVal V ≤ 3 ∧
        (∀ W : MatPair d, innerK V W = 0 → kOpApply V W ≤ 2 * normSqK W) ∧
        (∀ W : MatPair d, innerK V W = 0 →
          Complex.normSq (innerK (gVec V) W) ≤
            (3 - hVal V) * (2 * normSqK W - kOpApply V W))) := by
  refine forall_congr' fun V ↦ imp_congr_right fun hV ↦ ⟨fun h ↦ ?_, fun ⟨ha, hb, hc⟩ Z ↦ ?_⟩
  · let uV : MatPair d := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • V
    have hquad : ∀ (W : MatPair d), innerK V W = 0 → ∀ α : ℂ,
        0 ≤ (3 - hVal V) * Complex.normSq α - 2 * (star α * innerK (gVec V) W).re +
          (2 * normSqK W - kOpApply V W) := fun W hVW α ↦ by
      linarith [h (α • uV + W), block_quadratic_identity hV hVW α]
    have ha : hVal V ≤ 3 := by
      have h1 := hquad 0 (innerK_zero_right V) 1
      simp only [innerK_zero_right, mul_zero, Complex.zero_re, normSqK_zero, kOpApply_def,
        map_zero, sub_zero, Complex.normSq_one, mul_one, add_zero] at h1
      linarith
    have hb : ∀ W : MatPair d, innerK V W = 0 → kOpApply V W ≤ 2 * normSqK W := fun W hVW ↦ by
      have h0 := hquad W hVW 0
      simp only [Complex.normSq_zero, mul_zero, star_zero, zero_mul, Complex.zero_re, sub_zero,
        zero_add] at h0
      linarith
    refine ⟨ha, hb, fun W hVW ↦ ?_⟩
    let a : ℝ := 3 - hVal V
    let b : ℝ := 2 * normSqK W - kOpApply V W
    let z : ℂ := innerK (gVec V) W
    have ha_nonneg : 0 ≤ a := by dsimp only [a]; linarith
    have hb_nonneg : 0 ≤ b := by dsimp only [b]; linarith [hb W hVW]
    change Complex.normSq z ≤ a * b
    by_cases ha0 : a = 0
    · rw [ha0, zero_mul]
      by_contra hz_pos
      push Not at hz_pos
      let t : ℝ := (b + 1) / Complex.normSq z
      have ht : 0 ≤ a * Complex.normSq ((t : ℂ) * z) - 2 * (star ((t : ℂ) * z) * z).re + b :=
        hquad W hVW ((t : ℂ) * z)
      rw [ha0, zero_mul, re_star_ofReal_mul_self,
        show t * Complex.normSq z = b + 1 from div_mul_cancel₀ (b + 1) hz_pos.ne'] at ht
      linarith
    · have hapos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm ha0)
      have ht : 0 ≤ a * Complex.normSq (((a⁻¹ : ℝ) : ℂ) * z) -
          2 * (star (((a⁻¹ : ℝ) : ℂ) * z) * z).re + b :=
        hquad W hVW (((a⁻¹ : ℝ) : ℂ) * z)
      have hnorm : a * Complex.normSq (((a⁻¹ : ℝ) : ℂ) * z) = a⁻¹ * Complex.normSq z := by
        rw [map_mul, Complex.normSq_ofReal]; field_simp [hapos.ne']
      rw [hnorm, re_star_ofReal_mul_self] at ht
      have hle : a⁻¹ * Complex.normSq z ≤ b := by linarith
      have hmul := mul_le_mul_of_nonneg_left hle hapos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hapos.ne', one_mul] at hmul
  · let uV : MatPair d := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • V
    let W : MatPair d := projVPerp V Z
    let α : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * innerK V Z
    have hVW : innerK V W = 0 := hV.innerK_self_projVPerp Z
    have hZ_eq : Z = α • uV + W := by
      have hhalf : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hsmul : α • uV = ((1 / 2 : ℂ) * innerK V Z) • V := by
        dsimp only [α, uV]; rw [smul_smul, mul_right_comm, hhalf]
      simp [W, hsmul]
    have hquad := schur_scalar_quad_nonneg (a := 3 - hVal V) (b := 2 * normSqK W - kOpApply V W)
      (z := innerK (gVec V) W) (by linarith) (by linarith [hb W hVW]) (hc W hVW) α
    rw [hZ_eq]
    linarith [block_quadratic_identity hV hVW α]

/-- Endpoint block-operator and Schur-complement equivalences for 2-copy undistillability of
`wernerState d (-1 / 2)` when $d \ge 2$. -/
theorem endpoint_reduction_tfae {d : ℕ} (hd : 2 ≤ d) :
    List.TFAE
      [IsRCopyUndistillable 2 (wernerState d (-1 / 2)),
       ∀ V : MatPair d, IsOrthonormalMatPair V → ∀ W : MatPair d,
         normSqK (sOp V W) ≤ 2 * normSqK W + (1 / 2 : ℝ) * Complex.normSq (innerK V W),
       ∀ V : MatPair d, IsOrthonormalMatPair V → ∀ W : MatPair d,
         (innerK W (sAdjointOp V (sOp V W))).re ≤
           (innerK W ((2 : ℂ) • W + ((1 / 2 : ℂ) * innerK V W) • V)).re,
       ∀ V : MatPair d, IsOrthonormalMatPair V →
         hVal V ≤ 3 ∧
           (∀ W : MatPair d, innerK V W = 0 → kOpApply V W ≤ 2 * normSqK W) ∧
           (∀ W : MatPair d, innerK V W = 0 →
             Complex.normSq (innerK (gVec V) W) ≤
               (3 - hVal V) * (2 * normSqK W - kOpApply V W))] := by
  rw [List.tfae_cons_cons, List.tfae_cons_cons, List.tfae_cons_cons]
  exact ⟨endpoint_iff_one_two hd, endpoint_iff_two_three,
    endpoint_iff_two_three.symm.trans endpoint_iff_two_four, List.tfae_singleton _⟩

/-- Direct sufficiency of the Schur-complement conditions for 2-copy undistillability of the
endpoint Werner state `wernerState d (-1 / 2)` ($d \ge 2$). -/
theorem isTwoCopyUndistillable_wernerState_neg_half_of_schur {d : ℕ} (hd : 2 ≤ d)
    (h : ∀ V : MatPair d, IsOrthonormalMatPair V →
      hVal V ≤ 3 ∧
        (∀ W : MatPair d, innerK V W = 0 → kOpApply V W ≤ 2 * normSqK W) ∧
        (∀ W : MatPair d, innerK V W = 0 →
          Complex.normSq (innerK (gVec V) W) ≤
            (3 - hVal V) * (2 * normSqK W - kOpApply V W))) :
    IsRCopyUndistillable 2 (wernerState d (-1 / 2)) :=
  (endpoint_iff_one_two hd).mpr (endpoint_iff_two_four.mpr h)

end Papers.arxiv_2607_21367
