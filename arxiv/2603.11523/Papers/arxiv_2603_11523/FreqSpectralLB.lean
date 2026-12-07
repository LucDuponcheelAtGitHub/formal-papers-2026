module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingen Pan, "Strict Optimality of Frequency
   and Distribution Estimation Under Local Differential Privacy", arXiv:2603.11523 (v2),
   https://arxiv.org/abs/2603.11523v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11523.ConstantSupportOptimality
public import Papers.arxiv_2603_11523.Extremalization

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spectral Frequency $L_1$ Lower Bound Under Pure LDP (`arXiv:2603.11523v2`)

Uniform-prior Fisher bound: $\sqrt{d n_0 \mathcal{L}_2^*} \le \sum_x \sqrt{(A^{-1})_{x,x} - 1/d}$
and $\sqrt{d n_0 \mathcal{L}_{2,k=1}^{\mathrm{freq}}} \le \sum_x \sqrt{(A^{-1})_{x,x} - 1/d}$
when $d \le e^\varepsilon + 1$.

## Main declarations
- `extremalize_fisherUnconstrained_props`: `PosDef`, uniform eigenvectors, diagonal nonnegativity.
- `sum_sqrt_fisherInv_sub_inv_d_ge`: universal spectral sum-of-roots lower bound. -/

public section

open scoped BigOperators Matrix
open InformationTheory

namespace Papers.arxiv_2603_11523

open scoped Papers.arxiv_2603_11523

variable {d m m' n₀ : ℕ}

private lemma single_sub_uniform_quad (hd : 2 ≤ d) (B : Matrix (Fin d) (Fin d) ℝ)
    (hBs : B.IsSymm) (c : ℝ) (hB1 : B *ᵥ allOnesVec d = c • allOnesVec d) (x : Fin d) :
    let u : Fin d → ℝ := Pi.single x 1 - (1 / (d : ℝ)) • allOnesVec d
    u ≠ 0 ∧ u ⬝ᵥ u = 1 - 1 / (d : ℝ) ∧ u ⬝ᵥ (B *ᵥ u) = B x x - c / (d : ℝ) := by
  dsimp only; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have h11 : allOnesVec d ⬝ᵥ allOnesVec d = (d : ℝ) := (by simp [dotProduct, allOnesVec_apply])
  have hx1 : (B *ᵥ allOnesVec d) x = c := (by simpa [allOnesVec_apply] using congr_fun hB1 x)
  have h1B1 : allOnesVec d ⬝ᵥ (B *ᵥ Pi.single x 1) = c := by
    rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
    have hrow : (Bᵀ *ᵥ allOnesVec d) x = c := by rw [hBs.eq, hx1]
    rw [Matrix.mulVec_apply_eq_sum] at hrow
    simpa [dotProduct, Matrix.transpose_apply, allOnesVec_apply] using hrow
  have hBs1 : Pi.single x (1 : ℝ) ⬝ᵥ (B *ᵥ Pi.single x 1) = B x x := by
    rw [single_dotProduct, one_mul, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col_apply]
  refine ⟨fun h0 ↦ ?_, ?_, ?_⟩
  · let y : Fin d := ⟨if x.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
    have hyx : y ≠ x := Fin.ne_of_val_ne (by dsimp only [y]; split_ifs <;> omega)
    exact absurd (neg_eq_zero.mp (show -(1 / (d : ℝ)) = 0 by
      simpa [Pi.single_eq_of_ne hyx, allOnesVec_apply] using congr_fun h0 y)) (by positivity)
  · rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, show Pi.single x (1 : ℝ) ⬝ᵥ Pi.single x 1 = 1 by simp,
      show Pi.single x (1 : ℝ) ⬝ᵥ allOnesVec d = 1 by simp [single_dotProduct, allOnesVec_apply],
      show allOnesVec d ⬝ᵥ Pi.single x 1 = 1 by simp [dotProduct_single, allOnesVec_apply], h11]
    simp only [smul_eq_mul]; field_simp [hd_pos.ne']; ring
  · simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hBs1, h1B1, single_dotProduct, one_mul, hx1,
      show allOnesVec d ⬝ᵥ (B *ᵥ allOnesVec d) = c * d by
        rw [hB1, dotProduct_smul, smul_eq_mul, h11]]; field_simp [hd_pos.ne']; ring

private lemma fisher_uniform_basic {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (hInj : Function.Injective P.mulVec)
    (hd_pos : (0 : ℝ) < d) :
    let A := fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))
    A.PosDef ∧ A *ᵥ allOnesVec d = (d : ℝ) • allOnesVec d ∧
      A⁻¹ *ᵥ allOnesVec d = (1 / (d : ℝ)) • allOnesVec d := by
  intro A
  have hInj' : Function.Injective (perturbMatrix (kernelOfMatrix P)).mulVec := (by
    simpa [perturbMatrix_kernelOfMatrix] using hInj)
  have hvec : (fun _ : Fin d ↦ 1 / (d : ℝ)) = (1 / (d : ℝ)) • allOnesVec d :=
    funext fun _ ↦ by simp [allOnesVec_apply]
  have hθ : ∀ _ : Fin d, 0 < 1 / (d : ℝ) := fun _ ↦ by positivity
  refine ⟨by simpa [A, perturbMatrix_kernelOfMatrix] using
    fisherUnconstrained_posDef hP hInj' hθ, ?_, ?_⟩
  · have hmul := fisherUnconstrained_mulVec_theta hP hθ
    rw [perturbMatrix_kernelOfMatrix] at hmul
    have hmul1 : A *ᵥ ((1 / (d : ℝ)) • allOnesVec d) = allOnesVec d := by rw [← hvec]; exact hmul
    rw [Matrix.mulVec_smul] at hmul1; have hmul' := congrArg ((d : ℝ) • ·) hmul1
    rwa [smul_smul, mul_one_div_cancel hd_pos.ne', one_smul] at hmul'
  · have hmul := fisherUnconstrained_inv_mulVec_allOnes hP hInj' hθ
    rw [perturbMatrix_kernelOfMatrix] at hmul; rw [hmul, hvec]

private lemma fisherUnconstrained_uniform_diag (P : Matrix (Fin m') (Fin d) ℝ) (x : Fin d) :
    fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) x x =
      ∑ o : Fin m', (P o x) ^ 2 * (avgRowVec P o)⁻¹ := by
  rw [fisherUnconstrained_uniform_eq, Matrix.mul_apply]; refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply, invDiag_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

private lemma fisher_diag_ub_ldp {P : Matrix (Fin m') (Fin d) ℝ} (hd : 2 ≤ d) {ε : ℝ}
    (hP_ldp : IsLDPMechanism (kernelOfMatrix P) ε) (x : Fin d) :
    let w := Real.exp ε; let A := fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))
    A x x - 1 ≤ ((d : ℝ) - 1) * (w - 1) / (w + (d : ℝ) - 1) ∧ A x x - 1 < (d : ℝ) - 1 := by
  intro w A
  have hd_cast : (2 : ℝ) ≤ d := (by exact_mod_cast hd)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); have hw_pos : 0 < w := Real.exp_pos ε
  have hden_pos : 0 < w + (d : ℝ) - 1 := by linarith
  obtain ⟨hP, hldp⟩ := isLDPMechanism_iff.mp hP_ldp
  have hP_col : ∑ o : Fin m', P o x = 1 := (by simpa [kernelOfMatrix_apply] using hP.sum_eq_one x)
  have hterm (o : Fin m') :
      (P o x) ^ 2 * (avgRowVec P o)⁻¹ ≤ P o x * ((d : ℝ) * w / (w + (d : ℝ) - 1)) := by
    by_cases h0 : P o x = 0
    · simp [h0]
    · have hpos : 0 < P o x := lt_of_le_of_ne (by simpa using hP.nonneg x o) (Ne.symm h0)
      have hsum_ge : P o x * (w + (d : ℝ) - 1) ≤ w * ∑ y : Fin d, P o y := by
        rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
        have her : ((d : ℝ) - 1) * P o x ≤ ∑ y ∈ Finset.univ.erase x, w * P o y := calc
          ((d : ℝ) - 1) * P o x = ∑ _y ∈ Finset.univ.erase x, P o x := by
              simp [Finset.card_erase_of_mem (Finset.mem_univ x), Nat.cast_sub (by omega : 1 ≤ d)]
          _ ≤ ∑ y ∈ Finset.univ.erase x, w * P o y :=
              Finset.sum_le_sum fun y _ ↦ by simpa [kernelOfMatrix_apply] using hldp x y o
        linarith
      rw [avgRowVec_apply, inv_div, ← mul_div_assoc, ← mul_div_assoc,
        div_le_div_iff₀ (by nlinarith : 0 < ∑ y : Fin d, P o y) hden_pos]
      nlinarith [mul_le_mul_of_nonneg_left hsum_ge (mul_nonneg hpos.le hd_pos.le)]
  have hle : A x x ≤ (d : ℝ) * w / (w + (d : ℝ) - 1) := by
    dsimp only [A]; rw [fisherUnconstrained_uniform_diag]
    exact (Finset.sum_le_sum fun o _ ↦ hterm o).trans_eq (by rw [← Finset.sum_mul, hP_col, one_mul])
  have hub : (d : ℝ) * w / (w + (d : ℝ) - 1) - 1 = ((d : ℝ) - 1) * (w - 1) / (w + (d : ℝ) - 1) :=
    by field_simp [hden_pos.ne']; ring
  exact ⟨by linarith, by linarith [(div_lt_iff₀ hden_pos).mpr (mul_lt_mul_of_pos_left
    (by linarith : w - 1 < w + (d : ℝ) - 1) (by linarith : (0 : ℝ) < (d : ℝ) - 1))]⟩

private lemma fisher_diag_inv_sub_inv_d_lb {P : Matrix (Fin m') (Fin d) ℝ} (hd : 2 ≤ d) {ε : ℝ}
    (hP_ldp : IsLDPMechanism (kernelOfMatrix P) ε) (hInj : Function.Injective P.mulVec)
    (x : Fin d) :
    let A := fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)); let b := A x x - 1
    0 < b ∧ b < (d : ℝ) - 1 ∧ 0 < A⁻¹ x x - 1 / (d : ℝ) ∧
      (√((d : ℝ) - 1) / (d : ℝ)) * √(((d : ℝ) - 1) / b - 1) ≤ √(A⁻¹ x x - 1 / (d : ℝ)) := by
  intro A b
  have hd_cast : (2 : ℝ) ≤ d := (by exact_mod_cast hd)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  obtain ⟨hA_pd, hA1, hAinv1⟩ := fisher_uniform_basic (isLDPMechanism_iff.mp hP_ldp).1 hInj hd_pos
  let u : Fin d → ℝ := Pi.single x 1 - (1 / (d : ℝ)) • allOnesVec d
  obtain ⟨hu_ne, hu_sq, hA_quad⟩ := single_sub_uniform_quad hd A hA_pd.1.isSymm (d : ℝ) hA1 x
  have hAinv_quad :=
    (single_sub_uniform_quad hd A⁻¹ hA_pd.1.isSymm.inv (1 / (d : ℝ)) hAinv1 x).2.2
  have hA_q : u ⬝ᵥ (A *ᵥ u) = b := by dsimp only [u, b]; rw [hA_quad]; field_simp [hd_pos.ne']
  have hAinv_q : u ⬝ᵥ (A⁻¹ *ᵥ u) = A⁻¹ x x - 1 / (d : ℝ) ^ 2 := by
    dsimp only [u]; rw [hAinv_quad]; field_simp [hd_pos.ne']
  have hb_pos : 0 < b := by
    dsimp only [u, A] at hA_q; rw [← hA_q]; exact hA_pd.dotProduct_mulVec_pos hu_ne
  let _ := hA_pd.isUnit.invertible; let v := A⁻¹ *ᵥ u; let t := (u ⬝ᵥ u) / (u ⬝ᵥ (A *ᵥ u))
  have hAv : A *ᵥ v = u := by
    dsimp only [v]; rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hvAu : v ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA_pd.1.isSymm.eq, hAv]
  have hnn : 0 ≤ (t • u - v) ⬝ᵥ (A *ᵥ (t • u - v)) := hA_pd.posSemidef.dotProduct_mulVec_nonneg _
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, hAv, dotProduct_sub, sub_dotProduct,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hvAu, dotProduct_comm v u] at hnn
  have hcs : (u ⬝ᵥ u) ^ 2 / (u ⬝ᵥ (A *ᵥ u)) ≤ u ⬝ᵥ (A⁻¹ *ᵥ u) := sub_nonneg.mp (by
    have hp : 0 < u ⬝ᵥ (A *ᵥ u) := by dsimp only [u, A] at hA_q; rwa [hA_q]
    dsimp only [t] at hnn; field_simp [hp.ne'] at hnn ⊢; linarith)
  dsimp only [u, A] at hA_q hAinv_q; rw [hA_q] at hcs; rw [hAinv_q, hu_sq] at hcs
  have hb_lt : b < (d : ℝ) - 1 := (fisher_diag_ub_ldp hd hP_ldp x).2
  have hdiff_pos : 0 < ((d : ℝ) - 1) / b - 1 := sub_pos.mpr ((one_lt_div hb_pos).mpr hb_lt)
  have hlb : (((d : ℝ) - 1) / (d : ℝ) ^ 2) * (((d : ℝ) - 1) / b - 1) ≤ A⁻¹ x x - 1 / (d : ℝ) := by
    linarith [show ((1 - 1 / (d : ℝ)) ^ 2) / b - (1 / (d : ℝ) - 1 / (d : ℝ) ^ 2) =
      (((d : ℝ) - 1) / (d : ℝ) ^ 2) * (((d : ℝ) - 1) / b - 1) by
        field_simp [hd_pos.ne', hb_pos.ne']]
  have hrew : √((((d : ℝ) - 1) / (d : ℝ) ^ 2) * (((d : ℝ) - 1) / b - 1)) =
      (√((d : ℝ) - 1) / (d : ℝ)) * √(((d : ℝ) - 1) / b - 1) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div hd1_pos.le, Real.sqrt_sq hd_pos.le]
  exact ⟨hb_pos, hb_lt, lt_of_lt_of_le (by positivity) hlb, hrew ▸ Real.sqrt_le_sqrt hlb⟩

/-- Positive definiteness, uniform eigenvector identities, and diagonal nonnegativity
$0 \le (\mathscr{I}_U^{-1})_{x,x} - 1/d$ for `extremalizePerturb`. -/
theorem extremalize_fisherUnconstrained_props (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {M : Fin d → Fin m → ℝ} (hM : IsLDPMechanism M ε)
    (hInj_ext : Function.Injective (perturbMatrix
      (kernelOfMatrix (extremalizePerturb (by omega : 1 ≤ d) M ε))).mulVec) :
    let Pext := extremalizePerturb (by omega : 1 ≤ d) M ε
    let A := fisherUnconstrained Pext (fun _ ↦ 1 / (d : ℝ))
    A.PosDef ∧ A *ᵥ allOnesVec d = (d : ℝ) • allOnesVec d ∧
      A⁻¹ *ᵥ allOnesVec d = (1 / (d : ℝ)) • allOnesVec d ∧
      ∀ x : Fin d, 0 ≤ A⁻¹ x x - 1 / (d : ℝ) := by
  intro Pext A
  have hPext_ldp := (extremalization_exists (by omega : 1 ≤ d) hM hε.le).2.1
  have hInj_P : Function.Injective Pext.mulVec := (by
    simpa [perturbMatrix_kernelOfMatrix] using hInj_ext)
  obtain ⟨hA_pd, hA1, hAinv1⟩ :=
    fisher_uniform_basic (isLDPMechanism_iff.mp hPext_ldp).1 hInj_P (by positivity)
  exact ⟨hA_pd, hA1, hAinv1,
    fun x ↦ (fisher_diag_inv_sub_inv_d_lb hd hPext_ldp hInj_P x).2.2.1.le⟩

private lemma sum_sqrt_inv_sub_one_ge_of_sum_le (hd : 2 ≤ d) (b : Fin d → ℝ) (b₀ : ℝ)
    (hb : ∀ x : Fin d, 0 < b x) (hb_le : ∀ x : Fin d, b x ≤ 3 / 4 * ((d : ℝ) - 1))
    (hb₀ : 0 < b₀) (hb₀_le : b₀ ≤ 3 / 4 * ((d : ℝ) - 1)) (hsum : ∑ x : Fin d, b x ≤ (d : ℝ) * b₀) :
    (d : ℝ) * √(((d : ℝ) - 1) / b₀ - 1) ≤ ∑ x : Fin d, √(((d : ℝ) - 1) / b x - 1) := by
  have hd_cast : (2 : ℝ) ≤ d := (by exact_mod_cast hd)
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  let u₀ : ℝ := √(((d : ℝ) - 1) / b₀ - 1)
  let c : ℝ := (u₀ ^ 2 + 1) ^ 2 / (2 * ((d : ℝ) - 1) * u₀)
  have hb₀_ge : 4 / 3 ≤ ((d : ℝ) - 1) / b₀ := (le_div_iff₀ hb₀).mpr (by linarith)
  have hu₀2 : u₀ ^ 2 = ((d : ℝ) - 1) / b₀ - 1 := Real.sq_sqrt (by linarith)
  have hu₀_pos : 0 < u₀ := Real.sqrt_pos.mpr (by linarith)
  have h1 : (d : ℝ) * u₀ ≤ ∑ x : Fin d, (u₀ - c * (b x - b₀)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    nlinarith [mul_nonneg (by dsimp only [c]; positivity : 0 ≤ c) (sub_nonneg.mpr hsum)]
  refine h1.trans (Finset.sum_le_sum fun x _ ↦ ?_)
  let u : ℝ := √(((d : ℝ) - 1) / b x - 1)
  have hb_ge : 4 / 3 ≤ ((d : ℝ) - 1) / b x := (le_div_iff₀ (hb x)).mpr (by linarith [hb_le x])
  have hu2 : u ^ 2 = ((d : ℝ) - 1) / b x - 1 := Real.sq_sqrt (by linarith)
  have huu₀_ge : 1 / 3 ≤ u * u₀ := by
    nlinarith [sq_nonneg (u * u₀ - 1 / 3), show 0 ≤ u * u₀ by positivity,
      show (1 / 3 : ℝ) ^ 2 ≤ (u * u₀) ^ 2 by rw [mul_pow]; nlinarith]
  have hid : u - u₀ + c * (b x - b₀) =
      ((u - u₀) ^ 2 * (2 * u₀ * u + u₀ ^ 2 - 1)) / (2 * u₀ * (u ^ 2 + 1)) := by
    dsimp only [c]
    rw [show b x = ((d : ℝ) - 1) / (u ^ 2 + 1) by
        rw [show u ^ 2 + 1 = ((d : ℝ) - 1) / b x by linarith]; field_simp [(hb x).ne'],
      show b₀ = ((d : ℝ) - 1) / (u₀ ^ 2 + 1) by
        rw [show u₀ ^ 2 + 1 = ((d : ℝ) - 1) / b₀ by linarith]; field_simp [hb₀.ne']]
    field_simp [hd1_pos.ne', hu₀_pos.ne', (show u ^ 2 + 1 ≠ 0 by positivity),
      (show u₀ ^ 2 + 1 ≠ 0 by positivity)]; ring
  linarith [show 0 ≤ ((u - u₀) ^ 2 * (2 * u₀ * u + u₀ ^ 2 - 1)) / (2 * u₀ * (u ^ 2 + 1)) from
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)]

private lemma high_privacy_dim2 (hn₀ : 1 ≤ n₀) {ε : ℝ} (hε : 0 < ε)
    {P : Matrix (Fin m') (Fin 2) ℝ} (E : ExtremalMechanism P ε)
    (hP_ldp : IsLDPMechanism (kernelOfMatrix P) ε) (hInj : Function.Injective P.mulVec) :
    let A := fisherUnconstrained P (fun _ ↦ 1 / (2 : ℝ))
    √((2 : ℝ) * ((n₀ : ℝ) * optimalFreqL2KOne 2 n₀ ε)) ≤
      ∑ x : Fin 2, √(A⁻¹ x x - 1 / (2 : ℝ)) := by
  intro A; have hP := (isLDPMechanism_iff.mp hP_ldp).1
  obtain ⟨hA_pd, hA1, hAinv1⟩ := fisher_uniform_basic hP hInj (by norm_num)
  have hrow (i : Fin 2) : A⁻¹ i 0 + A⁻¹ i 1 = 1 / 2 := by
    simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, allOnesVec_apply, Pi.smul_apply,
      smul_eq_mul] using congr_fun hAinv1 i
  have hsym : A⁻¹ 0 1 = A⁻¹ 1 0 := by
    simpa [A, Matrix.transpose_apply] using congr_fun (congr_fun hA_pd.1.isSymm.inv.eq 1) 0
  have h00_11 : A⁻¹ 1 1 = A⁻¹ 0 0 := by linarith [hrow 0, hrow 1]
  have hsum_eq : ∑ x : Fin 2, √(A⁻¹ x x - 1 / (2 : ℝ)) = √(2 * (Matrix.trace A⁻¹ - 1)) := by
    have htr : Matrix.trace A⁻¹ - 1 = 2 * (A⁻¹ 0 0 - 1 / 2) := by
      rw [Matrix.trace, Fin.sum_univ_two]; simp only [Matrix.diag_apply]; linarith
    rw [Fin.sum_univ_two, h00_11, ← two_mul, htr,
      show (2 : ℝ) * (2 * (A⁻¹ 0 0 - 1 / 2)) = 2 ^ 2 * (A⁻¹ 0 0 - 1 / 2) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have htrA_le := trace_fisherUnconstrained_extremal_le_kOne E hP (by omega : 2 ≤ 2) hε
    (by norm_num; linarith)
  obtain ⟨htr_pos, htr_inv⟩ := trace_inv_ge_of_posDef_mulVec_allOnes (by omega : 2 ≤ 2) hA_pd hA1
  dsimp only [A] at htrA_le htr_pos htr_inv hsum_eq; norm_num at htrA_le htr_pos htr_inv
  have hu : Real.exp ε + 1 ≠ 0 := by positivity
  have hn_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr (by omega)
  have htr2 : A.trace - 2 ≤ 2 * (Real.exp ε - 1) ^ 2 / (Real.exp ε + 1) ^ 2 := by
    dsimp only [A]; linarith [htrA_le, show 4 * (Real.exp ε ^ 2 + 2 - 1) /
      (Real.exp ε + 2 - 1) ^ 2 - 2 = 2 * (Real.exp ε - 1) ^ 2 / (Real.exp ε + 1) ^ 2 by
        field_simp [hu, show Real.exp ε + 2 - 1 ≠ 0 by linarith]; ring]
  have hdiv := div_le_div_of_nonneg_left zero_le_one (by dsimp only [A]; linarith) htr2
  have hid : (1 : ℝ) / 2 + 1 / (2 * (Real.exp ε - 1) ^ 2 / (Real.exp ε + 1) ^ 2) - 1 =
      (n₀ : ℝ) * optimalFreqL2KOne 2 n₀ ε := by
    rw [optimalFreqL2KOne_def]; field_simp [hn_pos.ne', hexp_pos.ne', hu]; ring
  simp only [one_div] at hdiv hid; rw [hsum_eq]
  exact Real.sqrt_le_sqrt (by dsimp only [A] at hdiv ⊢; linarith)

private noncomputable def deltaIn (d : ℕ) (w k : ℝ) : ℝ := -((d : ℝ) * w * (k - 1) *
  (w - 1) ^ 2 * (w + (d : ℝ) - k)) / ((w + (d : ℝ) - 1) ^ 2 * (k * (w - 1) + (d : ℝ)))

private noncomputable def deltaOut (d : ℕ) (w k : ℝ) : ℝ := (d : ℝ) * (k - 1) * (w - 1) ^ 2 *
  (k * w + (d : ℝ) - 1) / ((w + (d : ℝ) - 1) ^ 2 * (k * (w - 1) + (d : ℝ)))

private lemma extremal_b_sub_bStar_le {P : Matrix (Fin m') (Fin d) ℝ} (hd : 3 ≤ d) {ε : ℝ}
    (hε : 0 < ε) (hw_gt : 3 * (d : ℝ) + 1 < Real.exp ε) (E : ExtremalMechanism P ε)
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (x : Fin d) :
    let w := Real.exp ε; let bStar := ((d : ℝ) - 1) * (w - 1) ^ 2 / (w + (d : ℝ) - 1) ^ 2
    let S := ∑ y : Fin d, (bStar - (fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) y y - 1))
    fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) x x - 1 - bStar ≤ (4 / (3 * w)) * S := by
  intro w bStar S
  have hd_cast : (3 : ℝ) ≤ d := (by exact_mod_cast hd)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); have hw_pos : 0 < w := Real.exp_pos ε
  have hw1_pos : 0 < w - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hD1_pos : 0 < w + (d : ℝ) - 1 := by linarith
  let R : ℝ → ℝ := fun k ↦ k * deltaIn d w k + ((d : ℝ) - k) * deltaOut d w k
  have heq (y : Fin d) : fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) y y - 1 - bStar =
      ∑ o : Fin m', E.baseProb o * (if E.supportMat o y = 1
        then deltaIn d w (E.supportSize o) else deltaOut d w (E.supportSize o)) := by
    have hP_col : ∑ o : Fin m', P o y = 1 := (by simpa [kernelOfMatrix_apply] using hP.sum_eq_one y)
    have hzero : ∑ o : Fin m', E.baseProb o * ((d : ℝ) * E.supportMat o y - E.supportSize o) =
        0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, show ∑ o : Fin m', E.baseProb o *
          ((d : ℝ) * E.supportMat o y) = (d : ℝ) * ∑ o : Fin m', E.supportMat o y * E.baseProb o
        by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun o _ ↦ by ring,
        E.sum_support_mul_baseProb hP hε.ne' y]
      rw [show ∑ o : Fin m', E.baseProb o * E.supportSize o =
          (d : ℝ) * ((1 - ∑ o : Fin m', E.baseProb o) / (w - 1)) by
        dsimp only [w]; simp_rw [E.supportSize_def, Finset.mul_sum]; rw [Finset.sum_comm]
        simp_rw [mul_comm (E.baseProb _) (E.supportMat _ _), E.sum_support_mul_baseProb hP hε.ne',
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul], sub_self]
    have hterm (o : Fin m') : (P o y) ^ 2 * (avgRowVec P o)⁻¹ - (1 + bStar) * P o y =
        E.baseProb o * (if E.supportMat o y = 1 then deltaIn d w (E.supportSize o)
          else deltaOut d w (E.supportSize o)) + ((d : ℝ) * w * (w - 1) / (w + (d : ℝ) - 1) ^ 2) *
            (E.baseProb o * ((d : ℝ) * E.supportMat o y - E.supportSize o)) := by
      have hk_nn := E.supportSize_nonneg o
      have hD_pos : 0 < E.supportSize o * (w - 1) + (d : ℝ) := by positivity
      by_cases hp0 : E.baseProb o = 0
      · simp [E.entry_eq o y, hp0]
      · have havg : avgRowVec P o =
            E.baseProb o * (E.supportSize o * (w - 1) + (d : ℝ)) / (d : ℝ) := by
          rw [avgRowVec_apply, E.supportSize_def]; simp_rw [E.entry_eq o, ← Finset.mul_sum,
            Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul, mul_one]; ring
        rw [E.entry_eq o y, havg]; rcases E.supportMat_binary o y with h0 | h1 <;>
          [simp only [h0, zero_ne_one, ↓reduceIte, mul_zero, zero_add, mul_one, deltaOut, bStar];
           simp only [h1, ↓reduceIte, mul_one, deltaIn, bStar]] <;>
          (field_simp [hp0, hd_pos.ne', hD_pos.ne', hD1_pos.ne']; ring)
    rw [show fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) y y - 1 - bStar =
        ∑ o : Fin m', ((P o y) ^ 2 * (avgRowVec P o)⁻¹ - (1 + bStar) * P o y) by
      rw [fisherUnconstrained_uniform_diag, Finset.sum_sub_distrib, ← Finset.mul_sum, hP_col,
        mul_one]; ring, Finset.sum_congr rfl fun o _ ↦ hterm o, Finset.sum_add_distrib,
      ← Finset.mul_sum, hzero, mul_zero, add_zero]
  have hS_eq : S = - ∑ o : Fin m', E.baseProb o * R (E.supportSize o) := by
    rw [show S = - ∑ y : Fin d, (fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) y y - 1 - bStar) by
        dsimp only [S]; rw [← Finset.sum_neg_distrib]; simp_rw [neg_sub],
      Finset.sum_congr rfl fun y _ ↦ heq y, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun o _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
    simp_rw [show ∀ y : Fin d, (if E.supportMat o y = 1 then deltaIn d w (E.supportSize o)
        else deltaOut d w (E.supportSize o)) = E.supportMat o y * deltaIn d w (E.supportSize o) +
          (1 - E.supportMat o y) * deltaOut d w (E.supportSize o) from fun y ↦ by
      rcases E.supportMat_binary o y with hy | hy <;> simp [hy], Finset.sum_add_distrib,
      ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one, ← E.supportSize_def]; rfl
  have hterm_le (o : Fin m') : (if E.supportMat o x = 1 then deltaIn d w (E.supportSize o)
       else deltaOut d w (E.supportSize o)) + (4 / (3 * w)) * R (E.supportSize o) ≤ 0 := by
    obtain ⟨k, hkd, hk_eq⟩ := E.supportSize_eq_natCast o
    have hR_le {j : ℕ} (hj1 : 1 ≤ j) (hjd : j ≤ d) : R (j : ℝ) ≤ 0 := by
      have hj1' : (1 : ℝ) ≤ j := (by exact_mod_cast hj1)
      have hjd' : (j : ℝ) ≤ d := (by exact_mod_cast hjd)
      have hk1_nn : 0 ≤ (j : ℝ) - 1 := by linarith
      have hDj : 0 < (j : ℝ) * (w - 1) + (d : ℝ) := by positivity
      rw [show R (j : ℝ) = (d : ℝ) * ((j : ℝ) - 1) * (w - 1) ^ 2 * (-(j : ℝ) * w ^ 2 +
          ((d : ℝ) - j) * ((d : ℝ) - 1)) / ((w + (d : ℝ) - 1) ^ 2 * ((j : ℝ) * (w - 1) + d)) by
        dsimp only [R, deltaIn, deltaOut]; field_simp [hD1_pos.ne', hDj.ne']; ring]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (by nlinarith [show ((d : ℝ) - j) * ((d : ℝ) - 1) ≤ ((d : ℝ) - 1) ^ 2 by nlinarith,
          show ((d : ℝ) - 1) ^ 2 ≤ w ^ 2 by nlinarith, sq_nonneg w])) (by positivity)
    have hcomb (k : ℝ) (hk : 0 ≤ k) : deltaOut d w k + (4 / (3 * w)) * R k = (d : ℝ) * (k - 1) *
        (w - 1) ^ 2 * (-k * w ^ 2 + 3 * w * ((d : ℝ) - 1) + 4 * ((d : ℝ) - k) * ((d : ℝ) - 1)) /
          (3 * w * (w + (d : ℝ) - 1) ^ 2 * (k * (w - 1) + (d : ℝ))) := by
      have hD : 0 < k * (w - 1) + (d : ℝ) := by positivity
      dsimp only [R, deltaIn, deltaOut]; field_simp [hw_pos.ne', hD1_pos.ne', hD.ne']; ring
    rw [hk_eq]; rcases E.supportMat_binary o x with hx0 | hx1
    · have hk_lt : k < d := by
        have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ.erase x) ↦ (by
          rcases E.supportMat_binary o y with h0 | h1 <;> linarith : E.supportMat o y ≤ 1)
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin,
          nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hsum
        exact_mod_cast (by linarith [E.supportSize_def o,
          Finset.add_sum_erase Finset.univ (E.supportMat o) (Finset.mem_univ x), hx0] : (k : ℝ) < d)
      simp only [hx0, zero_ne_one, ↓reduceIte]; rcases k with _ | _ | k
      · simp only [Nat.cast_zero]; rw [hcomb 0 le_rfl]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (by nlinarith [sq_nonneg (w - 1)]) (by nlinarith)) (by positivity)
      · dsimp only [R, deltaIn, deltaOut]; simp
      · have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := (by norm_cast; omega)
        have hk_d1 : ((k + 2 : ℕ) : ℝ) ≤ (d : ℝ) - 1 := (by
          linarith [show ((k + 2 : ℕ) : ℝ) + 1 ≤ d by exact_mod_cast (by omega : k + 3 ≤ d)])
        rw [hcomb _ (Nat.cast_nonneg _)]
        have h3 : 0 < 2 * w ^ 2 - 3 * w * ((d : ℝ) - 1) - 4 * ((d : ℝ) - 2) * ((d : ℝ) - 1) := by
          rw [show 2 * w ^ 2 - 3 * w * ((d : ℝ) - 1) - 4 * ((d : ℝ) - 2) * ((d : ℝ) - 1) =
            2 * (w - (3 * (d : ℝ) + 1)) ^ 2 + (9 * (d : ℝ) + 7) * (w - (3 * (d : ℝ) + 1)) +
              5 * (d : ℝ) ^ 2 + 30 * (d : ℝ) - 3 by ring]; nlinarith
        have : 0 ≤ ((k + 2 : ℕ) : ℝ) - 1 := by linarith
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (by nlinarith [sq_nonneg w, show 4 * ((d : ℝ) - ((k + 2 : ℕ) : ℝ)) * ((d : ℝ) - 1) ≤
            4 * ((d : ℝ) - 2) * ((d : ℝ) - 1) by nlinarith])) (by positivity)
    · have hk1 : 1 ≤ k := by exact_mod_cast (show (1 : ℝ) ≤ (k : ℝ) by
        rw [← hk_eq, E.supportSize_def, ← hx1]; exact Finset.single_le_sum (fun y _ ↦ by
          rcases E.supportMat_binary o y with h0 | h1 <;> linarith) (Finset.mem_univ x))
      simp only [hx1, ↓reduceIte]; dsimp only [deltaIn]
      have : 0 ≤ (k : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk1]
      have : 0 ≤ w + (d : ℝ) - k := by linarith [show (k : ℝ) ≤ d by exact_mod_cast hkd]
      exact add_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
        (by positivity)) (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hR_le hk1 hkd))
  rw [← sub_nonpos, heq x, hS_eq, mul_neg, sub_neg_eq_add, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_nonpos fun o _ ↦ ?_; rw [mul_left_comm (4 / (3 * w)), ← mul_add]
  exact mul_nonpos_of_nonneg_of_nonpos (E.baseProb_nonneg o) (hterm_le o)

private lemma high_privacy_dim_ge3 {P : Matrix (Fin m') (Fin d) ℝ} (hd : 3 ≤ d) {ε : ℝ}
    (hε : 0 < ε) (hw_gt : 3 * (d : ℝ) + 1 < Real.exp ε) (E : ExtremalMechanism P ε)
    (hP_ldp : IsLDPMechanism (kernelOfMatrix P) ε) (hInj : Function.Injective P.mulVec) :
    let A := fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)); let w := Real.exp ε
    let bStar := ((d : ℝ) - 1) * (w - 1) ^ 2 / (w + (d : ℝ) - 1) ^ 2
    (d : ℝ) * √(((d : ℝ) - 1) / bStar - 1) ≤
      ∑ x : Fin d, √(((d : ℝ) - 1) / (A x x - 1) - 1) := by
  intro A w bStar
  have hd_cast : (3 : ℝ) ≤ d := (by exact_mod_cast hd)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); have hw_pos : 0 < w := Real.exp_pos ε
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hw1_pos : 0 < w - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hD1_pos : 0 < w + (d : ℝ) - 1 := by linarith
  have hP := (isLDPMechanism_iff.mp hP_ldp).1
  let b : Fin d → ℝ := fun x ↦ A x x - 1
  let u : Fin d → ℝ := fun x ↦ √(((d : ℝ) - 1) / b x - 1)
  let uStar : ℝ := √(((d : ℝ) - 1) / bStar - 1)
  have hdiag := fun x ↦ fisher_diag_inv_sub_inv_d_lb (by omega : 2 ≤ d) hP_ldp hInj x
  have hux_sq (x : Fin d) : u x ^ 2 + 1 = ((d : ℝ) - 1) / b x := by
    dsimp only [u]
    rw [Real.sq_sqrt (sub_nonneg.mpr ((one_le_div (hdiag x).1).mpr (hdiag x).2.1.le))]; ring
  have huStar_sq : uStar ^ 2 + 1 = (w + (d : ℝ) - 1) ^ 2 / (w - 1) ^ 2 := by
    dsimp only [uStar, bStar]
    rw [Real.sq_sqrt (sub_nonneg.mpr ((one_le_div (by positivity)).mpr
      (by rw [div_le_iff₀ (sq_pos_of_pos hD1_pos)]
          nlinarith [show (w - 1) ^ 2 ≤ (w + (d : ℝ) - 1) ^ 2 by nlinarith])))]
    field_simp [hd1_pos.ne', hw1_pos.ne', hD1_pos.ne']; ring
  have huStar_lt16 : uStar ^ 2 + 1 < 16 / 9 := by
    rw [huStar_sq, div_lt_div_iff₀ (sq_pos_of_pos hw1_pos) (by norm_num)]
    nlinarith [show 0 < w - (3 * (d : ℝ) + 1) by linarith]
  have huStar_gt : √((d : ℝ) / w) < uStar := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ uStar)]; refine Real.sqrt_lt_sqrt (by positivity) ?_
    have h1 : (d : ℝ) / w + 1 < uStar ^ 2 + 1 := by
      rw [huStar_sq, div_add_one hw_pos.ne', div_lt_div_iff₀ hw_pos (sq_pos_of_pos hw1_pos)]
      nlinarith [mul_pos hd_pos (by nlinarith : 0 < w ^ 2 + (d : ℝ) * w - 1)]
    linarith
  have hu_gt (x : Fin d) : √((d : ℝ) / w) < u x := by
    have hm := mul_le_mul_of_nonneg_left
      (fisher_diag_ub_ldp (by omega : 2 ≤ d) hP_ldp x).1 hD1_pos.le
    rw [mul_div_cancel₀ _ hD1_pos.ne'] at hm
    have hdiv : (w + (d : ℝ) - 1) / (w - 1) ≤ ((d : ℝ) - 1) / b x :=
      (div_le_div_iff₀ hw1_pos (hdiag x).1).mpr (by linarith)
    rw [← Real.sqrt_sq (by positivity : 0 ≤ u x)]
    exact Real.sqrt_lt_sqrt (by positivity) (lt_of_lt_of_le
      (div_lt_div_of_pos_left hd_pos hw1_pos (by linarith)) (by
        linarith [hux_sq x, show (w + (d : ℝ) - 1) / (w - 1) - 1 = (d : ℝ) / (w - 1) by
          field_simp [hw1_pos.ne']; ring]))
  have hu_diff_id (x : Fin d) : ((d : ℝ) - 1) * ((u x - uStar) * (u x + uStar)) =
      (u x ^ 2 + 1) * (uStar ^ 2 + 1) * (bStar - b x) := by
    have hbx_ne : b x ≠ 0 := (hdiag x).1.ne'
    rw [show (u x - uStar) * (u x + uStar) = (u x ^ 2 + 1) - (uStar ^ 2 + 1) by ring,
      hux_sq x, huStar_sq]
    dsimp only [bStar]; field_simp [hbx_ne, hw1_pos.ne', hD1_pos.ne']
  let c₁ : ℝ := 3 / (2 * ((d : ℝ) - 1))
  let c₂ : ℝ := (128 / (81 * ((d : ℝ) - 1))) * √(w / (d : ℝ))
  have hslope_le (x : Fin d) (hx : b x ≤ bStar) : c₁ * (bStar - b x) ≤ u x - uStar := by
    have hsum_pos : 0 < u x + uStar := add_pos (lt_trans (by positivity) (hu_gt x))
      (lt_trans (by positivity) huStar_gt)
    have h2 : (3 / 2) * (u x + uStar) ≤ (u x ^ 2 + 1) * (uStar ^ 2 + 1) := by
      let s := u x + uStar; let p := u x * uStar
      rw [show (u x ^ 2 + 1) * (uStar ^ 2 + 1) = (p - 1) ^ 2 + s ^ 2 by dsimp only [s, p]; ring]
      by_cases hs : 2 ≤ s
      · linarith [show (3 / 2) * s ≤ s ^ 2 by nlinarith, sq_nonneg (p - 1)]
      · have hp : p ≤ s ^ 2 / 4 := (by dsimp only [s, p]; linarith [sq_nonneg (u x - uStar)])
        have hs0 : 0 ≤ s := hsum_pos.le; have hs2 : s < 2 := lt_of_not_ge hs
        have hsq : (1 - s ^ 2 / 4) ^ 2 ≤ (p - 1) ^ 2 := by
          rw [show (p - 1) ^ 2 = (1 - p) ^ 2 by ring]
          exact pow_le_pow_left₀ (by nlinarith) (by linarith) 2
        linarith [show 0 ≤ ((s ^ 2 - 2) ^ 2 + 12 * (s - 1) ^ 2) / 16 by positivity, show
          (1 - s ^ 2 / 4) ^ 2 + s ^ 2 - (3 / 2) * s = ((s ^ 2 - 2) ^ 2 + 12 * (s - 1) ^ 2) / 16
            by ring]
    have hle2 := le_of_mul_le_mul_right (calc 3 / 2 * (bStar - b x) * (u x + uStar)
        = 3 / 2 * (u x + uStar) * (bStar - b x) := by ring
      _ ≤ (u x ^ 2 + 1) * (uStar ^ 2 + 1) * (bStar - b x) :=
          mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hx)
      _ = ((d : ℝ) - 1) * (u x - uStar) * (u x + uStar) := by rw [← hu_diff_id x]; ring) hsum_pos
    dsimp only [c₁]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  have hslope_gt (x : Fin d) (hx : bStar < b x) : -c₂ * (b x - bStar) ≤ u x - uStar := by
    have huStar_eq : uStar ^ 2 + 1 = ((d : ℝ) - 1) / bStar := by
      rw [huStar_sq]; dsimp only [bStar]; field_simp [hd1_pos.ne', hw1_pos.ne', hD1_pos.ne']
    have hux_16 : u x ^ 2 + 1 < 16 / 9 := lt_trans (by
      rw [hux_sq x, huStar_eq]
      exact div_lt_div_of_pos_left hd1_pos (by dsimp only [bStar]; positivity) hx) huStar_lt16
    have hsum_gt : 2 * √((d : ℝ) / w) < u x + uStar := by linarith [hu_gt x, huStar_gt]
    have hsqrt : √(w / (d : ℝ)) * √((d : ℝ) / w) = 1 := by
      rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hd_pos.ne', div_self hw_pos.ne',
        Real.sqrt_one]
    have hle2 := le_of_mul_le_mul_right (calc ((d : ℝ) - 1) * (uStar - u x) * (u x + uStar)
        = -(((d : ℝ) - 1) * ((u x - uStar) * (u x + uStar))) := by ring
      _ = (u x ^ 2 + 1) * (uStar ^ 2 + 1) * (b x - bStar) := by rw [hu_diff_id x]; ring
      _ ≤ 256 / 81 * (b x - bStar) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (sub_pos.mpr hx).le
      _ = (128 / 81 * √(w / (d : ℝ)) * (b x - bStar)) * (2 * √((d : ℝ) / w)) := by
          rw [show (128 / 81 * √(w / (d : ℝ)) * (b x - bStar)) * (2 * √((d : ℝ) / w)) =
            256 / 81 * (b x - bStar) * (√(w / (d : ℝ)) * √((d : ℝ) / w)) by ring, hsqrt, mul_one]
      _ ≤ (128 / 81 * √(w / (d : ℝ)) * (b x - bStar)) * (u x + uStar) :=
          mul_le_mul_of_nonneg_left hsum_gt.le (by positivity)) (lt_trans (by positivity) hsum_gt)
    have hle3 : uStar - u x ≤ c₂ * (b x - bStar) := le_of_mul_le_mul_left (hle2.trans_eq (by
      dsimp only [c₂]; field_simp [hd1_pos.ne'])) hd1_pos
    linarith
  let S : ℝ := ∑ y : Fin d, (bStar - b y)
  have hS_nn : 0 ≤ S := by
    have hS_tr : S = (d : ℝ) * bStar + (d : ℝ) - Matrix.trace A := by
      dsimp only [S, b]; simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, mul_one, Matrix.trace, Matrix.diag_apply]; ring
    linarith [trace_fisherUnconstrained_extremal_le_kOne E hP (by omega : 2 ≤ d) hε
        (by linarith : (d : ℝ) ≤ w + 1), show (d : ℝ) * bStar = (d : ℝ) ^ 2 *
      (w ^ 2 + (d : ℝ) - 1) / (w + (d : ℝ) - 1) ^ 2 - (d : ℝ) by
      dsimp only [bStar]; field_simp [hD1_pos.ne']; ring]
  let Dp : ℝ := ∑ x : Fin d, if bStar < b x then b x - bStar else 0
  let Dm : ℝ := ∑ x : Fin d, if b x ≤ bStar then bStar - b x else 0
  have hDm_sub_Dp : Dm - Dp = S := by
    dsimp only [Dm, Dp, S]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by
      by_cases hx : b x ≤ bStar <;> simp [hx, not_lt.mpr, lt_of_not_ge]
  have hDp_nn : 0 ≤ Dp := Finset.sum_nonneg fun x _ ↦ by split_ifs <;> linarith
  have hDp_le : Dp ≤ ((d : ℝ) - 1) * (4 / (3 * w)) * S := by
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin d, b x₀ ≤ bStar := by
      by_contra! hall
      have hlt := Finset.sum_lt_sum (fun x _ ↦ (sub_neg.mpr (hall x)).le)
        ⟨⟨0, by omega⟩, Finset.mem_univ _, sub_neg.mpr (hall ⟨0, by omega⟩)⟩
      linarith [show S < 0 by dsimp only [S]; simpa using hlt]
    dsimp only [Dp]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx₀), zero_add]
    refine (Finset.sum_le_sum fun x _ ↦ ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, mul_assoc])
    split_ifs <;> [exact extremal_b_sub_bStar_le hd hε hw_gt E hP x; positivity]
  have hsum_diff : c₁ * Dm - c₂ * Dp ≤ ∑ x : Fin d, (u x - uStar) := by
    dsimp only [Dm, Dp]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hx : b x ≤ bStar
    · simp only [hx, ↓reduceIte, not_lt.mpr hx, mul_zero, sub_zero]; exact hslope_le x hx
    · have hgt := lt_of_not_ge hx
      simp only [hx, ↓reduceIte, hgt, mul_zero, zero_sub]; linarith [hslope_gt x hgt]
  have hcoef_pos : 0 ≤ 3 / 2 - (512 / 243) * √(w / (d : ℝ)) * (((d : ℝ) - 1) / w) := by
    have h13 : (√(w / (d : ℝ)) * (((d : ℝ) - 1) / w)) ^ 2 ≤ 1 / 3 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, show w / (d : ℝ) * (((d : ℝ) - 1) ^ 2 /
          w ^ 2) = ((d : ℝ) - 1) ^ 2 / ((d : ℝ) * w) by field_simp [hd_pos.ne', hw_pos.ne'],
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show 0 < w - 3 * (d : ℝ) by linarith]
    have hsq : ((512 / 243 : ℝ) * √(w / (d : ℝ)) * (((d : ℝ) - 1) / w)) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      rw [mul_assoc, mul_pow]; nlinarith
    have : 0 ≤ (512 / 243 : ℝ) * √(w / (d : ℝ)) * (((d : ℝ) - 1) / w) := by positivity
    exact sub_nonneg.mpr (by by_contra! h; nlinarith)
  have hmain_pos : 0 ≤ c₁ * Dm - c₂ * Dp := by
    have hrew : c₁ * S - c₂ * (((d : ℝ) - 1) * (4 / (3 * w)) * S) = (S / ((d : ℝ) - 1)) *
        (3 / 2 - (512 / 243) * √(w / (d : ℝ)) * (((d : ℝ) - 1) / w)) := by
      dsimp only [c₁, c₂]; field_simp [hd1_pos.ne', hw_pos.ne']; ring
    have hc1 : 0 ≤ c₁ := by dsimp only [c₁]; positivity
    have hc2 : 0 ≤ c₂ := by dsimp only [c₂]; positivity
    linarith [mul_le_mul_of_nonneg_left (by linarith : S ≤ Dm) hc1,
      mul_le_mul_of_nonneg_left hDp_le hc2, mul_nonneg (div_nonneg hS_nn hd1_pos.le) hcoef_pos]
  have hsum_nn := le_trans hmain_pos hsum_diff
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_nn; linarith

private lemma sum_sqrt_fisherInv_sub_inv_d_ge_of_extremal (hd : 2 ≤ d) (hn₀ : 1 ≤ n₀) {ε : ℝ}
    (hε : 0 < ε) {P : Matrix (Fin m') (Fin d) ℝ} (E : ExtremalMechanism P ε)
    (hP_ldp : IsLDPMechanism (kernelOfMatrix P) ε) (hInj : Function.Injective P.mulVec) :
    let A := fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))
    √((d : ℝ) * ((n₀ : ℝ) * optimalFreqL2Star d n₀ ε)) ≤
        ∑ x : Fin d, √(A⁻¹ x x - 1 / (d : ℝ)) ∧
      ((d : ℝ) ≤ Real.exp ε + 1 →
        √((d : ℝ) * ((n₀ : ℝ) * optimalFreqL2KOne d n₀ ε)) ≤
          ∑ x : Fin d, √(A⁻¹ x x - 1 / (d : ℝ))) := by
  intro A
  have hd_cast : (2 : ℝ) ≤ d := (by exact_mod_cast hd)
  have hd_pos : (0 : ℝ) < d := (by linarith); have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hn_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr (by omega)
  let w : ℝ := Real.exp ε; have hw_pos : 0 < w := Real.exp_pos ε
  have hw1_pos : 0 < w - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hP := (isLDPMechanism_iff.mp hP_ldp).1
  let b : Fin d → ℝ := fun x ↦ A x x - 1
  have hb_props := fun x ↦ fisher_diag_inv_sub_inv_d_lb hd hP_ldp hInj x
  have hsum_b : ∑ x : Fin d, b x = Matrix.trace A - (d : ℝ) := by
    simp [b, Finset.sum_sub_distrib, Matrix.trace, Matrix.diag_apply]
  have hbridge {b₀ r : ℝ}
      (hid : ((d : ℝ) - 1) * (((d : ℝ) - 1) / b₀ - 1) = (d : ℝ) * ((n₀ : ℝ) * r))
      (hu : (d : ℝ) * √(((d : ℝ) - 1) / b₀ - 1) ≤ ∑ x : Fin d, √(((d : ℝ) - 1) / b x - 1)) :
      √((d : ℝ) * ((n₀ : ℝ) * r)) ≤ ∑ x : Fin d, √(A⁻¹ x x - 1 / (d : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ √((d : ℝ) - 1) / (d : ℝ))
    rw [show (√((d : ℝ) - 1) / (d : ℝ)) * ((d : ℝ) * √(((d : ℝ) - 1) / b₀ - 1)) =
        √((d : ℝ) - 1) * √(((d : ℝ) - 1) / b₀ - 1) by field_simp [hd_pos.ne'],
      ← Real.sqrt_mul hd1_pos.le, hid, Finset.mul_sum] at hmul
    exact hmul.trans (Finset.sum_le_sum fun x _ ↦ (hb_props x).2.2.2)
  have htan (b₀ r : ℝ) (hb0p : 0 < b₀) (hb0l : b₀ ≤ 3 / 4 * ((d : ℝ) - 1))
      (hw : w ≤ 3 * (d : ℝ) + 1) (hsum : ∑ x : Fin d, b x ≤ (d : ℝ) * b₀)
      (hid : ((d : ℝ) - 1) * (((d : ℝ) - 1) / b₀ - 1) = (d : ℝ) * ((n₀ : ℝ) * r)) :
      √((d : ℝ) * ((n₀ : ℝ) * r)) ≤ ∑ x : Fin d, √(A⁻¹ x x - 1 / (d : ℝ)) :=
    hbridge hid (sum_sqrt_inv_sub_one_ge_of_sum_le hd b b₀ (fun x ↦ (hb_props x).1)
      (fun x ↦ (fisher_diag_ub_ldp hd hP_ldp x).1.trans
        (by rw [div_le_iff₀ (by linarith : 0 < w + (d : ℝ) - 1)]; nlinarith)) hb0p hb0l hsum)
  have hkOne_id (hD1 : 0 < w + (d : ℝ) - 1) : ((d : ℝ) - 1) * (((d : ℝ) - 1) /
      (((d : ℝ) - 1) * (w - 1) ^ 2 / (w + (d : ℝ) - 1) ^ 2) - 1) =
        (d : ℝ) * ((n₀ : ℝ) * optimalFreqL2KOne d n₀ ε) := by
    rw [optimalFreqL2KOne_def]; dsimp only [w] at hw1_pos hD1 ⊢
    field_simp [hd1_pos.ne', hn_pos.ne', hw1_pos.ne', hD1.ne']; ring
  have hkOne_bound (hd_le : (d : ℝ) ≤ w + 1) :
      √((d : ℝ) * ((n₀ : ℝ) * optimalFreqL2KOne d n₀ ε)) ≤
        ∑ x : Fin d, √(A⁻¹ x x - 1 / (d : ℝ)) := by
    by_cases hw_le : w ≤ 3 * (d : ℝ) + 1
    · have hD1_pos : 0 < w + (d : ℝ) - 1 := by linarith
      let b₀ := ((d : ℝ) - 1) * (w - 1) ^ 2 / (w + (d : ℝ) - 1) ^ 2
      have hb₀_le : b₀ ≤ 3 / 4 * ((d : ℝ) - 1) := by
        dsimp only [b₀]; rw [div_le_iff₀ (sq_pos_of_pos hD1_pos)]
        nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 4 * (w - 1))
          (by linarith : 4 * (w - 1) ≤ 3 * (w + (d : ℝ) - 1)) 2]
      exact htan b₀ _ (by dsimp only [b₀]; positivity) hb₀_le hw_le (by
        linarith [trace_fisherUnconstrained_extremal_le_kOne E hP hd hε hd_le,
          show (d : ℝ) * b₀ = (d : ℝ) ^ 2 * (w ^ 2 + (d : ℝ) - 1) / (w + (d : ℝ) - 1) ^ 2 -
            (d : ℝ) by dsimp only [b₀]; field_simp [hD1_pos.ne']; ring]) (hkOne_id hD1_pos)
    · rcases Nat.eq_or_lt_of_le hd with rfl | hd3
      · dsimp only [A]; simpa using high_privacy_dim2 hn₀ hε E hP_ldp hInj
      · exact hbridge (hkOne_id (by linarith))
          (high_privacy_dim_ge3 hd3 hε (lt_of_not_ge hw_le) E hP_ldp hInj)
  refine ⟨?_, hkOne_bound⟩
  by_cases hd_le : (d : ℝ) ≤ w + 1
  · have hdiff : optimalFreqL2KOne d n₀ ε - optimalFreqL2Star d n₀ ε = (((d : ℝ) - 1) *
        (w + 1 - (d : ℝ)) ^ 2) / ((n₀ : ℝ) * (d : ℝ) * (w - 1) ^ 2) := by
      rw [optimalFreqL2KOne_def, optimalFreqL2Star_def]; dsimp only [w] at hw1_pos ⊢
      field_simp [hd_pos.ne', hn_pos.ne', hw1_pos.ne']; ring
    exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sub_nonneg.mp (by rw [hdiff]; positivity)) hn_pos.le) hd_pos.le)).trans (hkOne_bound hd_le)
  · let b₀ : ℝ := (w - 1) ^ 2 / (4 * w)
    refine htan b₀ _ (by dsimp only [b₀]; positivity)
      (by dsimp only [b₀]; rw [div_le_iff₀ (by positivity)]; nlinarith) (by linarith) (by
        linarith [trace_fisherUnconstrained_extremal_le E hP (by omega : 1 ≤ d) hε,
          show (d : ℝ) * b₀ = (d : ℝ) * (w + 1) ^ 2 / (4 * w) - (d : ℝ) by
            dsimp only [b₀]; field_simp [hw_pos.ne']; ring]) ?_
    rw [optimalFreqL2Star_def]; dsimp only [b₀, w] at hw_pos hw1_pos ⊢
    field_simp [hd_pos.ne', hn_pos.ne', hw_pos.ne', hw1_pos.ne']; ring

/-- Universal spectral sum-of-roots lower bound on the uniform-prior Fisher inverse diagonal:
$\sqrt{d n_0 \mathcal{L}_2^*(d, n_0, \varepsilon)} \le \sum_x \sqrt{(A^{-1})_{x,x} - 1/d}$, and
$\sqrt{d n_0 \mathcal{L}_{2, k=1}^{\mathrm{freq}}(d, n_0, \varepsilon)} \le
\sum_x \sqrt{(A^{-1})_{x,x} - 1/d}$ whenever $d \le e^\varepsilon + 1$. -/
theorem sum_sqrt_fisherInv_sub_inv_d_ge (hd : 2 ≤ d) (hn₀ : 1 ≤ n₀) {ε : ℝ} (hε : 0 < ε)
    {M : Fin d → Fin m → ℝ} (hM : IsLDPMechanism M ε)
    (hInj_ext : Function.Injective (perturbMatrix
      (kernelOfMatrix (extremalizePerturb (by omega : 1 ≤ d) M ε))).mulVec) :
    let Pext := extremalizePerturb (by omega : 1 ≤ d) M ε
    let A := fisherUnconstrained Pext (fun _ ↦ 1 / (d : ℝ))
    √((d : ℝ) * ((n₀ : ℝ) * optimalFreqL2Star d n₀ ε)) ≤
        ∑ x : Fin d, √(A⁻¹ x x - 1 / (d : ℝ)) ∧
      ((d : ℝ) ≤ Real.exp ε + 1 →
        √((d : ℝ) * ((n₀ : ℝ) * optimalFreqL2KOne d n₀ ε)) ≤
          ∑ x : Fin d, √(A⁻¹ x x - 1 / (d : ℝ))) := by
  have hex := extremalization_exists (by omega : 1 ≤ d) hM hε.le
  exact sum_sqrt_fisherInv_sub_inv_d_ge_of_extremal hd hn₀ hε (Classical.choice hex.1) hex.2.1
    (by simpa [perturbMatrix_kernelOfMatrix] using hInj_ext)

end Papers.arxiv_2603_11523
