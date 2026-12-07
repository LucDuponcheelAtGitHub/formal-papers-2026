module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keith Rush,
   "Global Convergence of Multiplicative Updates for the Matrix Mechanism:
   A Collaborative Proof with Gemini 3", arXiv:2603.19465 (v2),
   https://arxiv.org/abs/2603.19465. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2603_19465.Defs

import PaperLib.Analysis.Matrix.NuclearNorm
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Scalar Polynomial Factorization, MM Surrogate Properties, and Monotonic Ascent

Scalar ascent factorization, Majorization-Minimization (MM) surrogate minorizer properties (lower
bound, value match, gradient tangency, and unique surrogate maximization), and strict monotonic
ascent of the potential `potentialJ` along both `phiMap` and `psiMap` from Sections 2.2, 2.3, and
2.4 of Keith Rush, *"Global Convergence of Multiplicative Updates for the Matrix Mechanism: A
Collaborative Proof with Gemini 3"* (`arXiv:2603.19465v2`).

## Source correspondence

- `main.tex`:
  - Section 2.2: `scalar_ascent_poly_factor`,
    `scalar_ascent_poly_nonneg`, `scalar_ascent_poly_pos`, `scalar_ascent_poly_eq_zero_iff`,
    `scalar_potential_ascent_eq`, `scalar_potential_ascent_nonneg`,
    `scalar_potential_ascent_eq_zero_iff`, `phiMap_fin_one`, `potentialJ_fin_one`.
  - Section 2.3 Step 1: `surrogateG_le_potentialJ`,
    `surrogateG_self_eq_potentialJ`, `hasFDerivAt_surrogateG`, `hasFDerivAt_surrogateG_self`.
  - Section 2.3 Step 2:
    `phiMap_eq_surrogateCoeff_mul_sqrt`, `surrogateCoeff_pos`, `scalar_surrogate_ascent_eq`,
    `scalar_surrogate_ascent_nonneg`, `scalar_surrogate_ascent_pos`,
    `surrogateG_le_surrogateG_phiMap`, `surrogateG_lt_surrogateG_phiMap_of_ne`,
    `ascent_chain_phiMap`, `potentialJ_le_potentialJ_phiMap`,
    `potentialJ_lt_potentialJ_phiMap_of_ne`, `monotone_potentialJ_phiIter`.
  - Section 2.4: `psiMap_eq_surrogateCoeff_sq`,
    `surrogateG_psiMap_sub_surrogateG`, `isMaxOn_surrogateG_psiMap`,
    `eq_psiMap_of_isMaxOn_surrogateG`, `existsUnique_isMaxOn_surrogateG`,
    `psiMap_eq_self_iff_phiMap_eq_self`, `ascent_chain_psiMap`,
    `potentialJ_le_potentialJ_psiMap`, `potentialJ_lt_potentialJ_psiMap_of_ne`,
    `monotone_potentialJ_psiIter`.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix
open scoped MatrixOrder ComplexOrder

namespace Papers.arxiv_2603_19465

section ScalarCase

/-- **Scalar ascent polynomial factorization**:
`z ^ 4 - 3 * z ^ 2 + 2 * z = z * (z - 1) ^ 2 * (z + 2)`. -/
theorem scalar_ascent_poly_factor (z : ℝ) :
    z ^ 4 - 3 * z ^ 2 + 2 * z = z * (z - 1) ^ 2 * (z + 2) := by
  ring

/-- Nonnegativity of `z ^ 4 - 3 * z ^ 2 + 2 * z` for `z > 0`. -/
theorem scalar_ascent_poly_nonneg {z : ℝ} (hz : 0 < z) :
    0 ≤ z ^ 4 - 3 * z ^ 2 + 2 * z := by
  rw [scalar_ascent_poly_factor]
  have h2 : 0 < z + 2 := by linarith
  positivity

/-- Strict positivity of `z ^ 4 - 3 * z ^ 2 + 2 * z` for `z > 0` with `z ≠ 1`. -/
theorem scalar_ascent_poly_pos {z : ℝ} (hz : 0 < z) (hne : z ≠ 1) :
    0 < z ^ 4 - 3 * z ^ 2 + 2 * z := by
  rw [scalar_ascent_poly_factor]
  have h1 : z - 1 ≠ 0 := sub_ne_zero.mpr hne
  have h2 : 0 < z + 2 := by linarith
  positivity

/-- Characterization of zeros of `z ^ 4 - 3 * z ^ 2 + 2 * z` on `(0, ∞)`. -/
theorem scalar_ascent_poly_eq_zero_iff {z : ℝ} (hz : 0 < z) :
    z ^ 4 - 3 * z ^ 2 + 2 * z = 0 ↔ z = 1 := by
  constructor
  · intro h0
    by_contra hne
    exact (scalar_ascent_poly_pos hz hne).ne' h0
  · rintro rfl
    ring

/-- **Generalized 1D surrogate ascent identity**: for `c > 0`, `v > 0`, and `v_new = c * √v`,
setting `z = √(√v / c)` gives
`(2 * c * √v_new - v_new) - (2 * c * √v - v) = c ^ 2 * z * (z - 1) ^ 2 * (z + 2)`. -/
theorem scalar_surrogate_ascent_eq {c v : ℝ} (hc : 0 < c) (hv : 0 < v) :
    (2 * c * Real.sqrt (c * Real.sqrt v) - c * Real.sqrt v) - (2 * c * Real.sqrt v - v) =
      c ^ 2 * (let z := Real.sqrt (Real.sqrt v / c); z * (z - 1) ^ 2 * (z + 2)) := by
  dsimp only
  set z : ℝ := Real.sqrt (Real.sqrt v / c)
  have hrv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hz_pos : 0 < z := Real.sqrt_pos.mpr (div_pos hrv hc)
  have hz_sq : z ^ 2 = Real.sqrt v / c := Real.sq_sqrt (div_nonneg hrv.le hc.le)
  have hrv_eq : Real.sqrt v = c * z ^ 2 := by
    rw [hz_sq, mul_div_cancel₀ _ hc.ne']
  have hv_eq : v = c ^ 2 * z ^ 4 := by
    calc v = Real.sqrt v ^ 2 := (Real.sq_sqrt hv.le).symm
      _ = (c * z ^ 2) ^ 2 := by rw [hrv_eq]
      _ = c ^ 2 * z ^ 4 := by ring
  have hsqrt_new : Real.sqrt (c * Real.sqrt v) = c * z := by
    rw [hrv_eq, show c * (c * z ^ 2) = (c * z) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg hc.le hz_pos.le)]
  rw [hsqrt_new, hrv_eq, hv_eq]
  ring

/-- Nonnegativity of the 1D surrogate step `(2 * c * √(c * √v) - c * √v) - (2 * c * √v - v)` for
`c > 0` and `v > 0`. -/
theorem scalar_surrogate_ascent_nonneg {c v : ℝ} (hc : 0 < c) (hv : 0 < v) :
    0 ≤ (2 * c * Real.sqrt (c * Real.sqrt v) - c * Real.sqrt v) - (2 * c * Real.sqrt v - v) := by
  rw [scalar_surrogate_ascent_eq hc hv]
  dsimp only
  have hz : 0 < Real.sqrt (Real.sqrt v / c) :=
    Real.sqrt_pos.mpr (div_pos (Real.sqrt_pos.mpr hv) hc)
  rw [← scalar_ascent_poly_factor]
  exact mul_nonneg (sq_nonneg c) (scalar_ascent_poly_nonneg hz)

/-- Strict positivity of the 1D surrogate step whenever `c * √v ≠ v`. -/
theorem scalar_surrogate_ascent_pos {c v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (hne : c * Real.sqrt v ≠ v) :
    0 < (2 * c * Real.sqrt (c * Real.sqrt v) - c * Real.sqrt v) - (2 * c * Real.sqrt v - v) := by
  rw [scalar_surrogate_ascent_eq hc hv]
  dsimp only
  set z : ℝ := Real.sqrt (Real.sqrt v / c)
  have hrv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hz : 0 < z := Real.sqrt_pos.mpr (div_pos hrv hc)
  have hz_ne : z ≠ 1 := by
    intro hz1
    have hsq : z ^ 2 = Real.sqrt v / c := Real.sq_sqrt (div_nonneg hrv.le hc.le)
    rw [hz1, one_pow] at hsq
    have hce : c = Real.sqrt v := ((div_eq_one_iff_eq hc.ne').mp hsq.symm).symm
    exact hne (by rw [hce, Real.mul_self_sqrt hv.le])
  rw [← scalar_ascent_poly_factor]
  exact mul_pos (sq_pos_of_pos hc) (scalar_ascent_poly_pos hz hz_ne)

/-- **Scalar potential ascent (`\label{eq:scalar_ascent}`, `N = 1`, `M = 1`)**: for `x > 0` and
`z = √(√x)`, `(2 * √(√x) - √x) - (2 * √x - x) = z * (z - 1) ^ 2 * (z + 2)`. -/
theorem scalar_potential_ascent_eq {x : ℝ} (hx : 0 < x) :
    (2 * Real.sqrt (Real.sqrt x) - Real.sqrt x) - (2 * Real.sqrt x - x) =
      (let z := Real.sqrt (Real.sqrt x); z * (z - 1) ^ 2 * (z + 2)) := by
  simpa using scalar_surrogate_ascent_eq zero_lt_one hx

/-- Nonnegativity of the 1D potential ascent `(2 * √(√x) - √x) - (2 * √x - x)` for `x > 0`. -/
theorem scalar_potential_ascent_nonneg {x : ℝ} (hx : 0 < x) :
    0 ≤ (2 * Real.sqrt (Real.sqrt x) - Real.sqrt x) - (2 * Real.sqrt x - x) := by
  simpa using scalar_surrogate_ascent_nonneg zero_lt_one hx

/-- Characterization of zeros of the 1D potential ascent `(2 * √(√x) - √x) - (2 * √x - x)` on
`(0, ∞)`: equality holds if and only if `x = 1`. -/
theorem scalar_potential_ascent_eq_zero_iff {x : ℝ} (hx : 0 < x) :
    (2 * Real.sqrt (Real.sqrt x) - Real.sqrt x) - (2 * Real.sqrt x - x) = 0 ↔ x = 1 := by
  rw [scalar_potential_ascent_eq hx]
  dsimp only
  set z : ℝ := Real.sqrt (Real.sqrt x) with hz_def
  have hrx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hz : 0 < z := Real.sqrt_pos.mpr hrx
  rw [← scalar_ascent_poly_factor, scalar_ascent_poly_eq_zero_iff hz]
  constructor
  · intro hz1
    have hsq1 : Real.sqrt x = 1 := by
      have h := Real.sq_sqrt hrx.le
      rw [← hz_def, hz1, one_pow] at h
      exact h.symm
    have hsq2 := Real.sq_sqrt hx.le
    rw [hsq1, one_pow] at hsq2
    exact hsq2.symm
  · rintro rfl
    simp [z]

/-- On `Fin 1` with `M = 1`, `phiMap 1 (fun _ ↦ x)` evaluates to `fun _ ↦ √x`. -/
theorem phiMap_fin_one (x : ℝ) :
    phiMap (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ x) = fun _ ↦ Real.sqrt x := by
  ext i
  fin_cases i
  rw [phiMap_apply, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
    cfc_sqrt_diagonal (fun _ ↦ mul_self_nonneg (Real.sqrt x))]
  simp [Real.sqrt_mul_self (Real.sqrt_nonneg x)]

/-- On `Fin 1` with `M = 1`, `potentialJ 1 (fun _ ↦ x)` reduces to `2 * √x - x`. -/
theorem potentialJ_fin_one (x : ℝ) :
    potentialJ (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ x) = 2 * Real.sqrt x - x := by
  rw [potentialJ_def, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
    cfc_sqrt_diagonal (fun _ ↦ mul_self_nonneg (Real.sqrt x))]
  simp [Matrix.trace, Real.sqrt_mul_self (Real.sqrt_nonneg x)]

end ScalarCase

section SurrogateProperties

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Surrogate lower bound (Property 1 of Step 1)**: for `M ≽ 0` and any `v₀, v : ι → ℝ`,
`G(v; v₀) ≤ J(v)`. -/
theorem surrogateG_le_potentialJ {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (v₀ v : ι → ℝ) :
    surrogateG M v₀ v ≤ potentialJ M v := by
  open scoped Matrix.Norms.L2Operator in
  rw [surrogateG_def, potentialJ_eq_two_mul_nuclearNorm_sub_sum hM v, Matrix.mul_assoc]
  set A₀ : Matrix ι ι ℝ := CFC.sqrt M * Matrix.diagonal (fun j ↦ Real.sqrt (v₀ j))
  set A : Matrix ι ι ℝ := CFC.sqrt M * Matrix.diagonal (fun j ↦ Real.sqrt (v j))
  have htr : (A₀.polarFactorᵀ * A).trace ≤ A.nuclearNorm := by
    calc (A₀.polarFactorᵀ * A).trace
        ≤ |(A₀.polarFactorᵀ * A).trace| := le_abs_self _
      _ ≤ ‖A₀.polarFactor‖ * A.nuclearNorm :=
          Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm A₀.polarFactor A
      _ ≤ 1 * A.nuclearNorm :=
          mul_le_mul_of_nonneg_right (PaperLib.Matrix.l2_opNorm_polarFactor_le_one A₀)
            (Matrix.nuclearNorm_nonneg A)
      _ = A.nuclearNorm := one_mul _
  linarith

/-- **Surrogate tightness / value match (Property 2 of Step 1)**: for `M ≽ 0` and any `v₀ : ι → ℝ`,
`G(v₀; v₀) = J(v₀)`. -/
theorem surrogateG_self_eq_potentialJ {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (v₀ : ι → ℝ) :
    surrogateG M v₀ v₀ = potentialJ M v₀ := by
  rw [surrogateG_def, potentialJ_eq_two_mul_nuclearNorm_sub_sum hM v₀, Matrix.mul_assoc,
    trace_polarFactor_transpose_mul]

/-- **Explicit update formula**: for `M ≽ 0` and any `v₀ : ι → ℝ`,
`φ(v₀)_i = c_i * √(v₀)_i` where `c_i = surrogateCoeff M v₀ i`. -/
theorem phiMap_eq_surrogateCoeff_mul_sqrt {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (v₀ : ι → ℝ) (i : ι) :
    phiMap M v₀ i = surrogateCoeff M v₀ i * Real.sqrt (v₀ i) := by
  set S : Matrix ι ι ℝ := CFC.sqrt M
  set D₀ : Matrix ι ι ℝ := Matrix.diagonal (fun j ↦ Real.sqrt (v₀ j))
  set A₀ : Matrix ι ι ℝ := S * D₀
  have hSt : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  have hAA : A₀ᵀ * A₀ = D₀ * M * D₀ := by
    dsimp only [A₀]
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, hSt, Matrix.mul_assoc,
      ← Matrix.mul_assoc S S D₀, CFC.sqrt_mul_sqrt_self M hM.nonneg, ← Matrix.mul_assoc]
  have hpolar : A₀.polarFactorᵀ * A₀ = CFC.sqrt (D₀ * M * D₀) := by
    rw [← hAA]
    exact PaperLib.Matrix.transpose_polarFactor_mul_self_eq_sqrt A₀
  have hentry := congrFun (congrFun hpolar i) i
  rw [phiMap_apply, ← hentry]
  dsimp only [A₀]
  rw [← Matrix.mul_assoc, Matrix.mul_diagonal, surrogateCoeff_apply]

/-- For `M ≻ 0` and `v₀ ∈ ℝ_{++}^ι`, every surrogate coefficient `c_i = surrogateCoeff M v₀ i` is
strictly positive. -/
theorem surrogateCoeff_pos {M : Matrix ι ι ℝ} (hM : M.PosDef) {v₀ : ι → ℝ}
    (hv₀ : ∀ i, 0 < v₀ i) (i : ι) :
    0 < surrogateCoeff M v₀ i := by
  have hphi : 0 < phiMap M v₀ i := phiMap_pos hM hv₀ i
  rw [phiMap_eq_surrogateCoeff_mul_sqrt hM.posSemidef v₀ i] at hphi
  exact pos_of_mul_pos_left hphi (Real.sqrt_nonneg (v₀ i))

/-- **Fréchet gradient of the separable surrogate**: at any `v ∈ ℝ_{++}^ι`,
`v ↦ G(v; v₀)` is Fréchet differentiable with derivative `h ↦ ∑ i, (c_i / √(v i) - 1) * h i`. -/
theorem hasFDerivAt_surrogateG (M : Matrix ι ι ℝ) (v₀ : ι → ℝ) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) :
    HasFDerivAt (surrogateG M v₀)
      (∑ i : ι, (surrogateCoeff M v₀ i / Real.sqrt (v i) - 1) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) v := by
  have hfun : surrogateG M v₀ =
      fun w : ι → ℝ ↦ ∑ i : ι, (2 * surrogateCoeff M v₀ i * Real.sqrt (w i) - w i) :=
    funext (surrogateG_eq_sum M v₀)
  rw [hfun]
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have hproj : HasFDerivAt (fun w : ι → ℝ ↦ w i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) v :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt
  have hsqrt : HasFDerivAt (fun w : ι → ℝ ↦ Real.sqrt (w i))
      ((1 / (2 * Real.sqrt (v i))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) v :=
    (Real.hasDerivAt_sqrt (hv i).ne').comp_hasFDerivAt v hproj
  have hterm := (hsqrt.const_mul (2 * surrogateCoeff M v₀ i)).sub hproj
  refine hterm.congr_fderiv ?_
  ext h
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hcoeff : (2 * surrogateCoeff M v₀ i) * ((1 / (2 * Real.sqrt (v i))) * h i) =
      (surrogateCoeff M v₀ i / Real.sqrt (v i)) * h i := by
    have hrv : Real.sqrt (v i) ≠ 0 := (Real.sqrt_pos.mpr (hv i)).ne'
    field_simp [hrv]
  rw [hcoeff]
  ring

/-- **Tangency / gradient match at `v₀` (Property 3 of Step 1)**: at `v₀ ∈ ℝ_{++}^ι`, `G(·; v₀)`
has the exact same Fréchet derivative as `potentialJ M`. -/
theorem hasFDerivAt_surrogateG_self {M : Matrix ι ι ℝ} (hM : M.PosDef) {v₀ : ι → ℝ}
    (hv₀ : ∀ i, 0 < v₀ i) :
    HasFDerivAt (surrogateG M v₀)
      (∑ i : ι, (phiMap M v₀ i / v₀ i - 1) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) v₀ := by
  refine (hasFDerivAt_surrogateG M v₀ hv₀).congr_fderiv ?_
  ext h
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  rw [phiMap_eq_surrogateCoeff_mul_sqrt hM.posSemidef v₀ i]
  have hsq : Real.sqrt (v₀ i) * Real.sqrt (v₀ i) = v₀ i := Real.mul_self_sqrt (hv₀ i).le
  have hrv : Real.sqrt (v₀ i) ≠ 0 := (Real.sqrt_pos.mpr (hv₀ i)).ne'
  calc surrogateCoeff M v₀ i / Real.sqrt (v₀ i)
      = (surrogateCoeff M v₀ i * Real.sqrt (v₀ i)) / (Real.sqrt (v₀ i) * Real.sqrt (v₀ i)) := by
          field_simp [hrv]
    _ = (surrogateCoeff M v₀ i * Real.sqrt (v₀ i)) / v₀ i := by rw [hsq]

end SurrogateProperties

section MonotonicAscent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Surrogate increase under `φ`**: for `M ≻ 0` and `v ∈ ℝ_{++}^ι`,
`G(v; v) ≤ G(φ(v); v)`. -/
theorem surrogateG_le_surrogateG_phiMap {M : Matrix ι ι ℝ} (hM : M.PosDef) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) :
    surrogateG M v v ≤ surrogateG M v (phiMap M v) := by
  rw [surrogateG_eq_sum, surrogateG_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hc := surrogateCoeff_pos hM hv i
  rw [phiMap_eq_surrogateCoeff_mul_sqrt hM.posSemidef v i]
  exact sub_nonneg.mp (scalar_surrogate_ascent_nonneg hc (hv i))

/-- **Strict surrogate increase under `φ` away from fixed points**: if `φ(v) ≠ v`, then
`G(v; v) < G(φ(v); v)`. -/
theorem surrogateG_lt_surrogateG_phiMap_of_ne {M : Matrix ι ι ℝ} (hM : M.PosDef) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hne : phiMap M v ≠ v) :
    surrogateG M v v < surrogateG M v (phiMap M v) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  rw [surrogateG_eq_sum, surrogateG_eq_sum]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hc := surrogateCoeff_pos hM hv i
    rw [phiMap_eq_surrogateCoeff_mul_sqrt hM.posSemidef v i]
    exact sub_nonneg.mp (scalar_surrogate_ascent_nonneg hc (hv i))
  · have hc := surrogateCoeff_pos hM hv i₀
    have hphi := phiMap_eq_surrogateCoeff_mul_sqrt hM.posSemidef v i₀
    have hne' : surrogateCoeff M v i₀ * Real.sqrt (v i₀) ≠ v i₀ := by rwa [← hphi]
    rw [hphi]
    exact sub_pos.mp (scalar_surrogate_ascent_pos hc (hv i₀) hne')

/-- **MM ascent inequality chain for `φ` (Step 2 of Theorem 1)**:
`J(v) = G(v; v) ≤ G(φ(v); v) ≤ J(φ(v))`. -/
theorem ascent_chain_phiMap {M : Matrix ι ι ℝ} (hM : M.PosDef) {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    potentialJ M v = surrogateG M v v ∧
      surrogateG M v v ≤ surrogateG M v (phiMap M v) ∧
      surrogateG M v (phiMap M v) ≤ potentialJ M (phiMap M v) :=
  ⟨(surrogateG_self_eq_potentialJ hM.posSemidef v).symm,
    surrogateG_le_surrogateG_phiMap hM hv,
    surrogateG_le_potentialJ hM.posSemidef v (phiMap M v)⟩

/-- **Monotonic ascent of `J` under `φ`**: for `M ≻ 0` and `v ∈ ℝ_{++}^ι`,
`J(v) ≤ J(φ(v))`. -/
theorem potentialJ_le_potentialJ_phiMap {M : Matrix ι ι ℝ} (hM : M.PosDef) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) :
    potentialJ M v ≤ potentialJ M (phiMap M v) := by
  obtain ⟨h1, h2, h3⟩ := ascent_chain_phiMap hM hv
  linarith

/-- **Strict monotonic ascent of `J` under `φ`**: for `M ≻ 0` and `v ∈ ℝ_{++}^ι` with `φ(v) ≠ v`,
`J(v) < J(φ(v))`. -/
theorem potentialJ_lt_potentialJ_phiMap_of_ne {M : Matrix ι ι ℝ} (hM : M.PosDef) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hne : phiMap M v ≠ v) :
    potentialJ M v < potentialJ M (phiMap M v) := by
  have h1 := surrogateG_self_eq_potentialJ hM.posSemidef v
  have h2 := surrogateG_lt_surrogateG_phiMap_of_ne hM hv hne
  have h3 := surrogateG_le_potentialJ hM.posSemidef v (phiMap M v)
  linarith

/-- Monotonicity of `k ↦ J(phiIter M v₀ k)` along the entire trajectory initialized at
`v₀ ∈ ℝ_{++}^ι`. -/
theorem monotone_potentialJ_phiIter {M : Matrix ι ι ℝ} (hM : M.PosDef) {v₀ : ι → ℝ}
    (hv₀ : ∀ i, 0 < v₀ i) :
    Monotone (fun k ↦ potentialJ M (phiIter M v₀ k)) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [phiIter_succ]
    exact potentialJ_le_potentialJ_phiMap hM (phiIter_pos hM hv₀ k)

/-- **Surrogate maximizer representation**: for `M ≽ 0` and
`v ∈ ℝ_{++}^ι`, `ψ(v)_i = c_i ^ 2` where `c_i = surrogateCoeff M v i`. -/
theorem psiMap_eq_surrogateCoeff_sq {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (i : ι) :
    psiMap M v i = surrogateCoeff M v i ^ 2 := by
  rw [psiMap_apply, phiMap_eq_surrogateCoeff_mul_sqrt hM v i, mul_pow,
    Real.sq_sqrt (hv i).le, mul_div_cancel_right₀ _ (hv i).ne']

/-- Exact quadratic excess of `G(ψ(v); v)` over `G(w; v)` on the nonnegative orthant `ℝ_+^ι`:
`G(ψ(v); v) - G(w; v) = ∑ i, (c_i - √(w_i)) ^ 2`. -/
theorem surrogateG_psiMap_sub_surrogateG {M : Matrix ι ι ℝ} (hM : M.PosDef) {v w : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 ≤ w i) :
    surrogateG M v (psiMap M v) - surrogateG M v w =
      ∑ i : ι, (surrogateCoeff M v i - Real.sqrt (w i)) ^ 2 := by
  rw [surrogateG_eq_sum, surrogateG_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc := surrogateCoeff_pos hM hv i
  rw [psiMap_eq_surrogateCoeff_sq hM.posSemidef hv i, Real.sqrt_sq hc.le]
  have hwi : Real.sqrt (w i) ^ 2 = w i := Real.sq_sqrt (hw i)
  calc (2 * surrogateCoeff M v i * surrogateCoeff M v i - surrogateCoeff M v i ^ 2) -
        (2 * surrogateCoeff M v i * Real.sqrt (w i) - w i)
      = surrogateCoeff M v i ^ 2 - 2 * surrogateCoeff M v i * Real.sqrt (w i) +
          Real.sqrt (w i) ^ 2 := by rw [hwi]; ring
    _ = (surrogateCoeff M v i - Real.sqrt (w i)) ^ 2 := by ring

/-- **Global maximization of the MM surrogate**: for `M ≻ 0` and
`v ∈ ℝ_{++}^ι`, `ψ(v)` maximizes `G(·; v)` over the nonnegative orthant `ℝ_+^ι`. -/
theorem isMaxOn_surrogateG_psiMap {M : Matrix ι ι ℝ} (hM : M.PosDef) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) :
    IsMaxOn (surrogateG M v) {w : ι → ℝ | ∀ i, 0 ≤ w i} (psiMap M v) := by
  intro w hw
  have hdiff := surrogateG_psiMap_sub_surrogateG hM hv hw
  have hnonneg : 0 ≤ ∑ i : ι, (surrogateCoeff M v i - Real.sqrt (w i)) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  exact sub_nonneg.mp (hdiff ▸ hnonneg)

/-- **Uniqueness of the surrogate maximizer**: for `M ≻ 0` and
`v ∈ ℝ_{++}^ι`, any maximizer `w ∈ ℝ_+^ι` of `G(·; v)` over `ℝ_+^ι` equals `ψ(v)`. -/
theorem eq_psiMap_of_isMaxOn_surrogateG {M : Matrix ι ι ℝ} (hM : M.PosDef) {v w : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 ≤ w i)
    (hmax : IsMaxOn (surrogateG M v) {u : ι → ℝ | ∀ i, 0 ≤ u i} w) :
    w = psiMap M v := by
  have hge : surrogateG M v (psiMap M v) ≤ surrogateG M v w :=
    hmax (fun i ↦ (psiMap_pos hM hv i).le)
  have hsum : ∑ i : ι, (surrogateCoeff M v i - Real.sqrt (w i)) ^ 2 = 0 := by
    have hdiff := surrogateG_psiMap_sub_surrogateG hM hv hw
    have hnonneg : 0 ≤ ∑ i : ι, (surrogateCoeff M v i - Real.sqrt (w i)) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)] at hsum
  ext i
  have hi : Real.sqrt (w i) = surrogateCoeff M v i :=
    (sub_eq_zero.mp (sq_eq_zero_iff.mp (hsum i (Finset.mem_univ i)))).symm
  rw [psiMap_eq_surrogateCoeff_sq hM.posSemidef hv i, ← hi, Real.sq_sqrt (hw i)]

/-- **Existence and uniqueness of the global surrogate maximizer**:
for `M ≻ 0` and `v ∈ ℝ_{++}^ι`, `G(·; v)` admits a unique maximizer on `ℝ_+^ι` (namely `ψ(v)`). -/
theorem existsUnique_isMaxOn_surrogateG {M : Matrix ι ι ℝ} (hM : M.PosDef) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) :
    ∃! w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ IsMaxOn (surrogateG M v) {u : ι → ℝ | ∀ i, 0 ≤ u i} w :=
  ⟨psiMap M v, ⟨fun i ↦ (psiMap_pos hM hv i).le, isMaxOn_surrogateG_psiMap hM hv⟩,
    fun _ ⟨hw, hmax⟩ ↦ eq_psiMap_of_isMaxOn_surrogateG hM hv hw hmax⟩

/-- Fixed points of `ψ` on `ℝ_{++}^ι` coincide with fixed points of `φ`. -/
theorem psiMap_eq_self_iff_phiMap_eq_self {M : Matrix ι ι ℝ} (hM : M.PosDef) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) :
    psiMap M v = v ↔ phiMap M v = v := by
  constructor
  · intro hpsi
    ext i
    have hi := congrFun hpsi i
    rw [psiMap_apply, div_eq_iff (hv i).ne', ← sq] at hi
    have hphi_pos : 0 < phiMap M v i := phiMap_pos hM hv i
    exact (sq_eq_sq₀ hphi_pos.le (hv i).le).mp hi
  · intro hphi
    ext i
    rw [psiMap_apply, congrFun hphi i, sq, mul_div_cancel_right₀ _ (hv i).ne']

/-- **MM ascent inequality chain for `ψ`**: `J(v) = G(v; v) ≤ G(ψ(v); v) ≤ J(ψ(v))`. -/
theorem ascent_chain_psiMap {M : Matrix ι ι ℝ} (hM : M.PosDef) {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    potentialJ M v = surrogateG M v v ∧
      surrogateG M v v ≤ surrogateG M v (psiMap M v) ∧
      surrogateG M v (psiMap M v) ≤ potentialJ M (psiMap M v) :=
  ⟨(surrogateG_self_eq_potentialJ hM.posSemidef v).symm,
    isMaxOn_surrogateG_psiMap hM hv (fun i ↦ (hv i).le),
    surrogateG_le_potentialJ hM.posSemidef v (psiMap M v)⟩

/-- **Monotonic ascent of `J` under `ψ`**: for `M ≻ 0` and `v ∈ ℝ_{++}^ι`,
`J(v) ≤ J(ψ(v))`. -/
theorem potentialJ_le_potentialJ_psiMap {M : Matrix ι ι ℝ} (hM : M.PosDef) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) :
    potentialJ M v ≤ potentialJ M (psiMap M v) := by
  obtain ⟨h1, h2, h3⟩ := ascent_chain_psiMap hM hv
  linarith

/-- **Strict monotonic ascent of `J` under `ψ`**: for `M ≻ 0` and `v ∈ ℝ_{++}^ι` with `ψ(v) ≠ v`,
`J(v) < J(ψ(v))`. -/
theorem potentialJ_lt_potentialJ_psiMap_of_ne {M : Matrix ι ι ℝ} (hM : M.PosDef) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hne : psiMap M v ≠ v) :
    potentialJ M v < potentialJ M (psiMap M v) := by
  have h1 := surrogateG_self_eq_potentialJ hM.posSemidef v
  have hdiff := surrogateG_psiMap_sub_surrogateG hM hv (fun i ↦ (hv i).le)
  have hphi_ne : phiMap M v ≠ v := fun h ↦ hne ((psiMap_eq_self_iff_phiMap_eq_self hM hv).mpr h)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hphi_ne
  have hne_sq : (surrogateCoeff M v i₀ - Real.sqrt (v i₀)) ^ 2 > 0 := by
    refine sq_pos_of_ne_zero fun hzero ↦ hi₀ ?_
    have hc : surrogateCoeff M v i₀ = Real.sqrt (v i₀) := sub_eq_zero.mp hzero
    rw [phiMap_eq_surrogateCoeff_mul_sqrt hM.posSemidef v i₀, hc, Real.mul_self_sqrt (hv i₀).le]
  have hsum_pos : 0 < ∑ i : ι, (surrogateCoeff M v i - Real.sqrt (v i)) ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, hne_sq⟩
  have h2 : surrogateG M v v < surrogateG M v (psiMap M v) := by linarith
  have h3 := surrogateG_le_potentialJ hM.posSemidef v (psiMap M v)
  linarith

/-- Monotonicity of `k ↦ J(psiIter M v₀ k)` along the entire trajectory initialized at
`v₀ ∈ ℝ_{++}^ι`. -/
theorem monotone_potentialJ_psiIter {M : Matrix ι ι ℝ} (hM : M.PosDef) {v₀ : ι → ℝ}
    (hv₀ : ∀ i, 0 < v₀ i) :
    Monotone (fun k ↦ potentialJ M (psiIter M v₀ k)) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [psiIter_succ]
    exact potentialJ_le_potentialJ_psiMap hM (psiIter_pos hM hv₀ k)

end MonotonicAscent

end Papers.arxiv_2603_19465

end
