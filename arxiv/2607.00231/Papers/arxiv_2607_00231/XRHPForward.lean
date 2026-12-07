module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roozbeh Gharakhloo, Nicholas S. Witte, "The
   $2j-k$ and $j-2k$ Bi-orthogonal Polynomials on the Unit Circle: Further Properties and
   Riemann-Hilbert Characterizations", arXiv:2607.00231, https://arxiv.org/abs/2607.00231.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00231.AssocHCauchy
public import Papers.arxiv_2607_00231.BiOrthogonalExistence
public import Papers.arxiv_2607_00231.RHPDefs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Forward $j-2k$ Riemann--Hilbert Characterization

Invertibility of `matrixB`, exact $O(z^{-2})$ infinity matrix `matrixX2Exact` and refined
third-column expansion `phiCol3Vec`, the three rank-$3$ nondegeneracy conditions, and the proof
that `matrixX` solves `IsXRHPSolution` (Theorem 5), building on `AssocHCauchy` and
following Gharakhloo and Witte (`arXiv:2607.00231v1`). All results are proved under standard Lean
axioms.

## Main declarations

* `normG_two_mul_sub_two_ne_zero`, `normG_two_mul_sub_one_ne_zero`, `isUnit_matrixB_det`,
  `matrixB_mul_inv_eq_one`, `inv_mul_matrixB_eq_one`: nonvanishing of $g_{2m-2}^{(s)}$,
  $g_{2m-1}^{(s)}$ and invertibility of $\boldsymbol{B}_m(s)$.
* `matrixPhi2Exact`, `matrixX2Exact`, `phiCol3Vec`, `matrixPhi_asymptotic_with_Phi2`,
  `matrixX_asymptotic_with_X2`, `matrixX_col2_refined`: exact $O(z^{-2})$ expansion at infinity
  and refined $O(z^{-4})$ third-column expansion.
* `matrixX_v0_e3_phi_rank`, `matrixX_v0_v1_e3_rank`, `matrixX_v0_v1_v2_rank`,
  `matrixX_differentiableOn`, `matrixX_isXRHPSolution`: rank-$3$ nondegeneracy and verification
  of **RH-X1**--**RH-X3**.

## Source correspondence

* Section 1 Theorem 5, Eqs. (42)--(44),
  Section 7.1 `GW2.tex:3076--3093` and Eqs. (251)--(254),
  Section 7.2.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_00231

open Asymptotics Bornology Filter MeasureTheory Metric Set Topology

/-! ### Elementary Circle-Integrability and Cobounded Asymptotic Helpers -/

section Helpers

private lemma circleIntegrable_of_holder {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α) :
    CircleIntegrable w 0 1 := by
  have hH0 : 0 ≤ H := by
    have h := hwH 1 (by simp) (-1) (by simp)
    have hn : (0 : ℝ) < ‖(1 : ℂ) - (-1)‖ ^ α := by
      rw [show (1 : ℂ) - (-1) = 2 by ring, Complex.norm_ofNat]; positivity
    nlinarith [norm_nonneg (w 1 - w (-1))]
  have hc : ContinuousOn w (sphere (0 : ℂ) 1) := by
    rw [Metric.continuousOn_iff]; intro η hη ε hε
    refine ⟨(ε / (H + 1)) ^ (1 / α), Real.rpow_pos_of_pos (by positivity) _, fun ζ hζ hd ↦ ?_⟩
    rw [dist_eq_norm] at hd ⊢
    calc ‖w ζ - w η‖ ≤ (H + 1) * ‖ζ - η‖ ^ α := (hwH ζ hζ η hη).trans (by gcongr; linarith)
      _ < (H + 1) * ((ε / (H + 1)) ^ (1 / α)) ^ α :=
          mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (norm_nonneg _) hd hα) (by linarith)
      _ = ε := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
          field_simp [(by linarith : (0 : ℝ) < H + 1).ne']
  exact hc.circleIntegrable (by norm_num)

private lemma eventually_norm_gt_cobounded (R : ℝ) :
    ∀ᶠ z : ℂ in cobounded ℂ, R < ‖z‖ := by
  filter_upwards [isBounded_def.mp
    (isBounded_closedBall : Bornology.IsBounded (closedBall (0 : ℂ) R))] with z hz
  simpa [mem_compl_iff, mem_closedBall_zero_iff, not_le] using hz

private lemma eventually_ne_zero_cobounded : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := by
  filter_upwards [eventually_norm_gt_cobounded 1] with z hz
  exact norm_pos_iff.mp (zero_lt_one.trans hz)

private lemma isBigO_const_mul_zpow_cobounded (c : ℂ) {a b : ℤ} (hab : a ≤ b) :
    (fun z : ℂ ↦ c * z ^ a) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ b) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨‖c‖, ?_⟩
  filter_upwards [eventually_norm_gt_cobounded 1] with z hz
  rw [norm_mul, norm_zpow, norm_zpow]
  exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hz.le hab) (norm_nonneg c)

private lemma isBigO_sum_cobounded {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ i ∈ s, (f i) =O[cobounded ℂ] g) :
    (fun z ↦ ∑ i ∈ s, f i z) =O[cobounded ℂ] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Asymptotics.isBigO_zero g (cobounded ℂ))
  | insert a s ha ih =>
    have hsum : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end Helpers

/-! ### Invertibility of `matrixB`, Exact Infinity Expansion, and Rank-3 Conditions -/

section MatrixBAndX2

/-- Nonvanishing of `normG w s (2 * m - 2)` from `detE w s (2 * m - 1) ≠ 0` and
`detE w s (2 * m - 2) ≠ 0` for `1 ≤ m`. -/
theorem normG_two_mul_sub_two_ne_zero {K : Type*} [Field K] {w : ℤ → K} {s : ℤ} {m : ℕ}
    (hm : 1 ≤ m) (hE1 : detE w s (2 * m - 1) ≠ 0) (hE2 : detE w s (2 * m - 2) ≠ 0) :
    normG w s (2 * m - 2) ≠ 0 := by
  rw [normG_def, show 2 * m - 2 + 1 = 2 * m - 1 by omega]
  exact div_ne_zero hE1 hE2

/-- Nonvanishing of `normG w s (2 * m - 1)` from `detE w s (2 * m) ≠ 0` and
`detE w s (2 * m - 1) ≠ 0` for `1 ≤ m`. -/
theorem normG_two_mul_sub_one_ne_zero {K : Type*} [Field K] {w : ℤ → K} {s : ℤ} {m : ℕ}
    (hm : 1 ≤ m) (hE0 : detE w s (2 * m) ≠ 0) (hE1 : detE w s (2 * m - 1) ≠ 0) :
    normG w s (2 * m - 1) ≠ 0 := by
  rw [normG_def, show 2 * m - 1 + 1 = 2 * m by omega]
  exact div_ne_zero hE0 hE1

/-- Invertibility of `matrixB w s m` under the nonvanishing hypotheses of Theorem 5. -/
theorem isUnit_matrixB_det {K : Type*} [Field K] [CharZero K] {w : ℤ → K} {s : ℤ} {m : ℕ}
    (hm : 1 ≤ m) (hE0 : detE w s (2 * m) ≠ 0) (hE1 : detE w s (2 * m - 1) ≠ 0)
    (hE2 : detE w s (2 * m - 2) ≠ 0) (hgen : genericWeightDet w s m ≠ 0) :
    IsUnit (matrixB w s m).det := by
  rw [matrixB_det_eq_genericWeightDet hm hE0 hE1]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero)
    (normG_two_mul_sub_two_ne_zero hm hE1 hE2)) hgen)

/-- Right inverse identity `matrixB w s m * (matrixB w s m)⁻¹ = 1`. -/
theorem matrixB_mul_inv_eq_one {K : Type*} [Field K] [CharZero K] {w : ℤ → K} {s : ℤ} {m : ℕ}
    (hm : 1 ≤ m) (hE0 : detE w s (2 * m) ≠ 0) (hE1 : detE w s (2 * m - 1) ≠ 0)
    (hE2 : detE w s (2 * m - 2) ≠ 0) (hgen : genericWeightDet w s m ≠ 0) :
    matrixB w s m * (matrixB w s m)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_matrixB_det hm hE0 hE1 hE2 hgen)

/-- Left inverse identity `(matrixB w s m)⁻¹ * matrixB w s m = 1`. -/
theorem inv_mul_matrixB_eq_one {K : Type*} [Field K] [CharZero K] {w : ℤ → K} {s : ℤ} {m : ℕ}
    (hm : 1 ≤ m) (hE0 : detE w s (2 * m) ≠ 0) (hE1 : detE w s (2 * m - 1) ≠ 0)
    (hE2 : detE w s (2 * m - 2) ≠ 0) (hgen : genericWeightDet w s m ≠ 0) :
    (matrixB w s m)⁻¹ * matrixB w s m = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_matrixB_det hm hE0 hE1 hE2 hgen)

private noncomputable def phiCol0Poly (w : ℂ → ℂ) (s : ℤ) (m t : ℕ) : Polynomial ℂ :=
  Polynomial.X ^ t * recipPoly (2 * m - t) (polyS (circleMoment w) s (2 * m - t))

private lemma phiCol0Poly_natDegree_le {w : ℂ → ℂ} {s : ℤ} {m t : ℕ} (hm : 1 ≤ m) (ht : t ≤ 2) :
    (phiCol0Poly w s m t).natDegree ≤ 2 * m := by
  have hrec : (recipPoly (2 * m - t) (polyS (circleMoment w) s (2 * m - t))).natDegree ≤
      2 * m - t :=
    natDegree_recipPoly_le (polyS_natDegree_le _ _ _)
  exact Polynomial.natDegree_mul_le.trans
    ((add_le_add (Polynomial.natDegree_X_pow_le (R := ℂ) (n := t)) hrec).trans (by omega))

private lemma phiCol0Poly_coeff_sub {w : ℂ → ℂ} {s : ℤ} {m t j : ℕ} (hm : 1 ≤ m) (ht : t ≤ 2)
    (hj : j ≤ 2 * m) :
    (phiCol0Poly w s m t).coeff (2 * m - j) = (polyS (circleMoment w) s (2 * m - t)).coeff j := by
  rw [phiCol0Poly, Polynomial.coeff_X_pow_mul']
  split_ifs with hle
  · rw [coeff_recipPoly, Polynomial.revAt_le (by omega), show 2 * m - t - (2 * m - j - t) = j
      by omega]
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt
      ((polyS_natDegree_le _ _ _).trans_lt (by omega))).symm

private lemma phiCol0Poly_coeff_lt {w : ℂ → ℂ} {s : ℤ} {m t j : ℕ} (hj : j < t) :
    (phiCol0Poly w s m t).coeff j = 0 := by
  rw [phiCol0Poly, Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]

private lemma phiCol0Poly_coeff_self {w : ℂ → ℂ} {s : ℤ} {m t : ℕ}
    (hE : detE (circleMoment w) s (2 * m - t) ≠ 0) :
    (phiCol0Poly w s m t).coeff t = 1 := by
  rw [phiCol0Poly, Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
    Nat.sub_self, coeff_recipPoly, Polynomial.revAt_zero, polyS_coeff_self hE]

private lemma matrixPhi_eq_phiCol0Poly (w : ℂ → ℂ) (s : ℤ) (m : ℕ) (z : ℂ) :
    matrixPhi w s m z 0 0 = (phiCol0Poly w s m 0).eval z ∧
    matrixPhi w s m z 1 0 = (phiCol0Poly w s m 1).eval z ∧
    matrixPhi w s m z 2 0 = (phiCol0Poly w s m 2).eval z ∧
    matrixPhi w s m z 0 1 = (oddPartQuot (phiCol0Poly w s m 0)).eval z ∧
    matrixPhi w s m z 1 1 = (oddPartQuot (phiCol0Poly w s m 1)).eval z ∧
    matrixPhi w s m z 2 1 = (oddPartQuot (phiCol0Poly w s m 2)).eval z := by
  simp [matrixPhi_apply, phiCol0Poly]

/-- Unnormalized subleading $O(z^{-2})$ coefficient matrix in the large-$z$ expansion of
`matrixPhi w s m z * (matrixLambda m z)⁻¹`. -/
noncomputable def matrixPhi2Exact (w : ℂ → ℂ) (s : ℤ) (m : ℕ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => (polyS (circleMoment w) s (2 * m)).coeff 2
    | 0, 1 => (polyS (circleMoment w) s (2 * m)).coeff 3
    | 0, 2 => 0
    | 1, 0 => (polyS (circleMoment w) s (2 * m - 1)).coeff 2
    | 1, 1 => (polyS (circleMoment w) s (2 * m - 1)).coeff 3
    | 1, 2 => -2 * normG (circleMoment w) s (2 * m - 1)
    | 2, 0 => (polyS (circleMoment w) s (2 * m - 2)).coeff 2
    | 2, 1 => (polyS (circleMoment w) s (2 * m - 2)).coeff 3
    | 2, 2 => uCoeff w s (2 * m - 2)

/-- Definitional formula for `matrixPhi2Exact`. -/
theorem matrixPhi2Exact_def (w : ℂ → ℂ) (s : ℤ) (m : ℕ) :
    matrixPhi2Exact w s m = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => (polyS (circleMoment w) s (2 * m)).coeff 2
      | 0, 1 => (polyS (circleMoment w) s (2 * m)).coeff 3
      | 0, 2 => 0
      | 1, 0 => (polyS (circleMoment w) s (2 * m - 1)).coeff 2
      | 1, 1 => (polyS (circleMoment w) s (2 * m - 1)).coeff 3
      | 1, 2 => -2 * normG (circleMoment w) s (2 * m - 1)
      | 2, 0 => (polyS (circleMoment w) s (2 * m - 2)).coeff 2
      | 2, 1 => (polyS (circleMoment w) s (2 * m - 2)).coeff 3
      | 2, 2 => uCoeff w s (2 * m - 2) := by
  unfold matrixPhi2Exact; rfl

/-- Entrywise evaluation of `matrixPhi2Exact`. -/
@[simp, grind =] theorem matrixPhi2Exact_apply (w : ℂ → ℂ) (s : ℤ) (m : ℕ) (i j : Fin 3) :
    matrixPhi2Exact w s m i j =
      match i, j with
      | 0, 0 => (polyS (circleMoment w) s (2 * m)).coeff 2
      | 0, 1 => (polyS (circleMoment w) s (2 * m)).coeff 3
      | 0, 2 => 0
      | 1, 0 => (polyS (circleMoment w) s (2 * m - 1)).coeff 2
      | 1, 1 => (polyS (circleMoment w) s (2 * m - 1)).coeff 3
      | 1, 2 => -2 * normG (circleMoment w) s (2 * m - 1)
      | 2, 0 => (polyS (circleMoment w) s (2 * m - 2)).coeff 2
      | 2, 1 => (polyS (circleMoment w) s (2 * m - 2)).coeff 3
      | 2, 2 => uCoeff w s (2 * m - 2) := by
  unfold matrixPhi2Exact; rfl

/-- Exact subleading $O(z^{-2})$ coefficient matrix $\overset{\infty}{\boldsymbol{X}}_2(m, s)$ in
the large-$z$ expansion of $\boldsymbol{X}_m(z; s) \boldsymbol{\Lambda}_m(z)^{-1}$. -/
noncomputable def matrixX2Exact (w : ℂ → ℂ) (s : ℤ) (m : ℕ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (matrixB (circleMoment w) s m)⁻¹ * matrixPhi2Exact w s m

/-- Definitional formula for `matrixX2Exact`. -/
theorem matrixX2Exact_def (w : ℂ → ℂ) (s : ℤ) (m : ℕ) :
    matrixX2Exact w s m = (matrixB (circleMoment w) s m)⁻¹ * matrixPhi2Exact w s m := by
  unfold matrixX2Exact; rfl

/-- Entrywise evaluation of `matrixX2Exact`. -/
@[simp, grind =] theorem matrixX2Exact_apply (w : ℂ → ℂ) (s : ℤ) (m : ℕ) (i j : Fin 3) :
    matrixX2Exact w s m i j =
      ((matrixB (circleMoment w) s m)⁻¹ * matrixPhi2Exact w s m) i j := by
  unfold matrixX2Exact; rfl

/-- The subleading third-column vector $\boldsymbol{\phi} = \boldsymbol{B}_m(s)^{-1}
(0, -2g_{2m-1}^{(s)}, \mathfrak{u}_{2m-2}^{(s)})^T$. -/
noncomputable def phiCol3Vec (w : ℂ → ℂ) (s : ℤ) (m : ℕ) (i : Fin 3) : ℂ :=
  matrixX2Exact w s m i 2

/-- Definitional formula for `phiCol3Vec`. -/
theorem phiCol3Vec_def (w : ℂ → ℂ) (s : ℤ) (m : ℕ) :
    phiCol3Vec w s m = fun i ↦ matrixX2Exact w s m i 2 := by
  unfold phiCol3Vec; rfl

@[simp, grind =] theorem phiCol3Vec_apply (w : ℂ → ℂ) (s : ℤ) (m : ℕ) (i : Fin 3) :
    phiCol3Vec w s m i = matrixX2Exact w s m i 2 := by
  unfold phiCol3Vec; rfl

private lemma poly_eval_eq_sum_range_of_le {P : Polynomial ℂ} {n : ℕ} (hdeg : P.natDegree ≤ n)
    (z : ℂ) : P.eval z = ∑ j ∈ Finset.range (n + 1), P.coeff j * z ^ j := by
  rw [Polynomial.eval_eq_sum_range]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) fun j _ hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

private lemma isBigO_zpow_poly_cobounded {P : Polynomial ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hdeg : P.natDegree ≤ 2 * m) :
    (fun z : ℂ ↦ z ^ (-2 * (m : ℤ)) * P.eval z -
        (P.coeff (2 * m) + P.coeff (2 * m - 1) * z⁻¹ + P.coeff (2 * m - 2) * z ^ (-2 : ℤ)))
      =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-3 : ℤ)) := by
  have hsum := isBigO_sum_cobounded (Finset.range (2 * m - 2)) (f := fun j z ↦
    P.coeff j * z ^ ((j : ℤ) - 2 * (m : ℤ))) (g := fun z ↦ z ^ (-3 : ℤ)) fun j hj ↦
      isBigO_const_mul_zpow_cobounded (P.coeff j) (by have := Finset.mem_range.mp hj; omega)
  refine hsum.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ne_zero_cobounded] with z hz0
  rw [poly_eval_eq_sum_range_of_le hdeg z, show 2 * m + 1 = (2 * m - 2) + 3 by omega,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    show 2 * m - 2 + 1 = 2 * m - 1 by omega, show 2 * m - 2 + 2 = 2 * m by omega,
    mul_add, mul_add, mul_add, Finset.mul_sum]
  have hp : ∀ (k : ℕ) (e : ℤ), e = (k : ℤ) - 2 * (m : ℤ) →
      z ^ (-2 * (m : ℤ)) * (P.coeff k * z ^ k) = P.coeff k * z ^ e := fun k e he ↦ by
    rw [mul_left_comm, ← zpow_natCast z k, ← zpow_add₀ hz0, he]; congr 2; ring
  rw [hp (2 * m) 0 (by omega), zpow_zero, mul_one, hp (2 * m - 1) (-1) (by omega), zpow_neg_one,
    hp (2 * m - 2) (-2) (by omega), Finset.sum_congr rfl fun j _ ↦ hp j _ rfl]; ring

private lemma isBigO_zpow_oddPartQuot_cobounded {P : Polynomial ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hdeg : P.natDegree ≤ 2 * m) :
    (fun z : ℂ ↦ z ^ (-2 * (m : ℤ) + 2) * (oddPartQuot P).eval z -
        (P.coeff (2 * m - 1) + (if 2 ≤ m then P.coeff (2 * m - 3) else 0) * z ^ (-2 : ℤ)))
      =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-3 : ℤ)) := by
  have hQdeg : (oddPartQuot P).natDegree ≤ 2 * m - 1 :=
    (natDegree_oddPartQuot_le P).trans (by omega)
  by_cases hm1 : m = 1
  · subst hm1
    have heq : ∀ z : ℂ, z ^ (-2 * ((1 : ℕ) : ℤ) + 2) * (oddPartQuot P).eval z -
        (P.coeff 1 + (if (2 : ℕ) ≤ 1 then P.coeff (2 * 1 - 3) else 0) * z ^ (-2 : ℤ)) = 0 :=
      fun z ↦ by
        rw [poly_eval_eq_sum_range_of_le hQdeg z, Finset.sum_range_succ, Finset.sum_range_one]
        simp [coeff_oddPartQuot]
    simp_rw [heq]; exact Asymptotics.isBigO_zero _ _
  · have hm2 : 2 ≤ m := by omega
    have hsum := isBigO_sum_cobounded (Finset.range (2 * m - 4)) (f := fun j z ↦
      (oddPartQuot P).coeff j * z ^ ((j : ℤ) - (2 * (m : ℤ) - 2)))
      (g := fun z ↦ z ^ (-3 : ℤ)) fun j hj ↦
        isBigO_const_mul_zpow_cobounded ((oddPartQuot P).coeff j)
          (by have := Finset.mem_range.mp hj; omega)
    refine hsum.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ne_zero_cobounded] with z hz0
    rw [poly_eval_eq_sum_range_of_le hQdeg z, show 2 * m - 1 + 1 = (2 * m - 4) + 4 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      show 2 * m - 4 + 1 = 2 * m - 3 by omega, show 2 * m - 4 + 2 = 2 * m - 2 by omega,
      show 2 * m - 4 + 3 = 2 * m - 1 by omega, mul_add, mul_add, mul_add, mul_add, Finset.mul_sum]
    have hodd1 : (oddPartQuot P).coeff (2 * m - 1) = 0 := by
      rw [coeff_oddPartQuot, ite_eq_right_iff.mpr (fun ⟨k, hk⟩ ↦ by omega)]
    have hodd3 : (oddPartQuot P).coeff (2 * m - 3) = 0 := by
      rw [coeff_oddPartQuot, ite_eq_right_iff.mpr (fun ⟨k, hk⟩ ↦ by omega)]
    have hev2 : (oddPartQuot P).coeff (2 * m - 2) = P.coeff (2 * m - 1) := by
      rw [coeff_oddPartQuot, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m - 1, by omega⟩ h),
        show 2 * m - 2 + 1 = 2 * m - 1 by omega]
    have hev4 : (oddPartQuot P).coeff (2 * m - 4) = P.coeff (2 * m - 3) := by
      rw [coeff_oddPartQuot, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m - 2, by omega⟩ h),
        show 2 * m - 4 + 1 = 2 * m - 3 by omega]
    have hp : ∀ (k : ℕ) (e : ℤ), e = (k : ℤ) - (2 * (m : ℤ) - 2) →
        z ^ (-2 * (m : ℤ) + 2) * ((oddPartQuot P).coeff k * z ^ k) =
          (oddPartQuot P).coeff k * z ^ e := fun k e he ↦ by
      rw [mul_left_comm, ← zpow_natCast z k, ← zpow_add₀ hz0, he]; congr 2; ring
    rw [hp (2 * m - 2) 0 (by omega), zpow_zero, mul_one, hp (2 * m - 4) (-2) (by omega),
      Finset.sum_congr rfl fun j _ ↦ hp j ((j : ℤ) - (2 * (m : ℤ) - 2)) rfl,
      hodd1, hodd3, hev2, hev4, ite_eq_left_iff.mpr (fun h ↦ absurd hm2 h)]
    ring

private lemma isBigO_zpow_mul_assocH_cobounded {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    {s : ℤ} (n : ℕ) (hEn : detE (circleMoment w) s n ≠ 0) (c0 c1 : ℂ) (k : ℤ)
    (hk0 : k + (-2 * (n : ℤ) - 2) = 0 ∧ c0 = -2 * normG (circleMoment w) s n ∧
      c1 = uCoeff w s n ∨
      k + (-2 * (n : ℤ) - 2) = -2 ∧ c0 = 0 ∧ c1 = -2 * normG (circleMoment w) s n ∨
      k + (-2 * (n : ℤ) - 2) ≤ -4 ∧ c0 = 0 ∧ c1 = 0) :
    (fun z : ℂ ↦ z ^ k * assocH w s n z - (c0 + c1 * z ^ (-2 : ℤ)))
      =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 : ℤ)) := by
  have hbase := (Asymptotics.isBigO_refl (fun z : ℂ ↦ z ^ k) (cobounded ℂ)).mul
    (assocH_isBigO_cobounded hw hEn)
  have hremO : k + (-2 * (n : ℤ) - 6) ≤ -4 →
      (fun z : ℂ ↦ z ^ k * z ^ (-2 * (n : ℤ) - 6)) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 : ℤ)) :=
    fun hk6 ↦ by
      have hcongr : (fun z : ℂ ↦ z ^ k * z ^ (-2 * (n : ℤ) - 6)) =ᶠ[cobounded ℂ]
          (fun z : ℂ ↦ (1 : ℂ) * z ^ (k + (-2 * (n : ℤ) - 6))) := by
        filter_upwards [eventually_ne_zero_cobounded] with z hz0
        rw [one_mul, ← zpow_add₀ hz0]
      exact (isBigO_const_mul_zpow_cobounded 1 hk6).congr'
        hcongr.symm (Filter.Eventually.of_forall fun _ ↦ rfl)
  rcases hk0 with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
  · have hcongr : (fun z : ℂ ↦ z ^ k * (assocH w s n z - (-2 * normG (circleMoment w) s n *
        z ^ (-2 * (n : ℤ) - 2) + uCoeff w s n * z ^ (-2 * (n : ℤ) - 4)))) =ᶠ[cobounded ℂ]
        (fun z : ℂ ↦ z ^ k * assocH w s n z -
          (-2 * normG (circleMoment w) s n + uCoeff w s n * z ^ (-2 : ℤ))) := by
      filter_upwards [eventually_ne_zero_cobounded] with z hz0
      have ha : z ^ k * z ^ (-2 * (n : ℤ) - 2) = 1 := by
        rw [← zpow_add₀ hz0, hk, zpow_zero]
      have hb : z ^ k * z ^ (-2 * (n : ℤ) - 4) = z ^ (-2 : ℤ) := by
        rw [← zpow_add₀ hz0, show k + (-2 * (n : ℤ) - 4) = -2 by omega]
      linear_combination -(-2 * normG (circleMoment w) s n) * ha - uCoeff w s n * hb
    exact (hbase.congr' hcongr (Filter.Eventually.of_forall fun _ ↦ rfl)).trans
      (hremO (by omega))
  · have hcongr : (fun z : ℂ ↦ z ^ k * (assocH w s n z - (-2 * normG (circleMoment w) s n *
        z ^ (-2 * (n : ℤ) - 2) + uCoeff w s n * z ^ (-2 * (n : ℤ) - 4)))) =ᶠ[cobounded ℂ]
        (fun z : ℂ ↦ z ^ k * assocH w s n z -
          (0 + -2 * normG (circleMoment w) s n * z ^ (-2 : ℤ)) -
          uCoeff w s n * z ^ (-4 : ℤ)) := by
      filter_upwards [eventually_ne_zero_cobounded] with z hz0
      have ha : z ^ k * z ^ (-2 * (n : ℤ) - 2) = z ^ (-2 : ℤ) := by rw [← zpow_add₀ hz0, hk]
      have hb : z ^ k * z ^ (-2 * (n : ℤ) - 4) = z ^ (-4 : ℤ) := by
        rw [← zpow_add₀ hz0, show k + (-2 * (n : ℤ) - 4) = -4 by omega]
      linear_combination -(-2 * normG (circleMoment w) s n) * ha - uCoeff w s n * hb
    have h1 := (hbase.congr' hcongr (Filter.Eventually.of_forall fun _ ↦ rfl)).trans
      (hremO (by omega))
    have h2 : (fun z : ℂ ↦ uCoeff w s n * z ^ (-4 : ℤ)) =O[cobounded ℂ]
        (fun z : ℂ ↦ z ^ (-4 : ℤ)) :=
      isBigO_const_mul_zpow_cobounded (uCoeff w s n) le_rfl
    simpa [sub_add_cancel] using h1.add h2
  · have hcongr : (fun z : ℂ ↦ z ^ k * (assocH w s n z - (-2 * normG (circleMoment w) s n *
        z ^ (-2 * (n : ℤ) - 2) + uCoeff w s n * z ^ (-2 * (n : ℤ) - 4)))) =ᶠ[cobounded ℂ]
        (fun z : ℂ ↦ z ^ k * assocH w s n z - (0 + 0 * z ^ (-2 : ℤ)) -
          (-2 * normG (circleMoment w) s n * z ^ (k + (-2 * (n : ℤ) - 2)) +
            uCoeff w s n * z ^ (k + (-2 * (n : ℤ) - 4)))) := by
      filter_upwards [eventually_ne_zero_cobounded] with z hz0
      have ha : z ^ k * z ^ (-2 * (n : ℤ) - 2) = z ^ (k + (-2 * (n : ℤ) - 2)) := by
        rw [zpow_add₀ hz0]
      have hb : z ^ k * z ^ (-2 * (n : ℤ) - 4) = z ^ (k + (-2 * (n : ℤ) - 4)) := by
        rw [zpow_add₀ hz0]
      linear_combination -(-2 * normG (circleMoment w) s n) * ha - uCoeff w s n * hb
    have h1 := (hbase.congr' hcongr (Filter.Eventually.of_forall fun _ ↦ rfl)).trans
      (hremO (by omega))
    have h2 := (isBigO_const_mul_zpow_cobounded (-2 * normG (circleMoment w) s n) hk).add
      (isBigO_const_mul_zpow_cobounded (uCoeff w s n) (by omega : k + (-2 * (n : ℤ) - 4) ≤ -4))
    simpa [sub_add_cancel] using h1.add h2

private lemma isBigO_zpow_neg_four_cobounded :
    (fun z : ℂ ↦ z ^ (-4 : ℤ)) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-3 : ℤ)) :=
  (isBigO_const_mul_zpow_cobounded 1 (by norm_num : (-4 : ℤ) ≤ -3)).congr'
    (Filter.Eventually.of_forall fun z ↦ one_mul _) (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma polyS_coeff_zero_eq (w : ℤ → ℂ) (s : ℤ) (k : ℕ) :
    (polyS w s k).coeff 0 = (polyS w s k).eval 0 :=
  Polynomial.coeff_zero_eq_eval_zero _

private lemma polyS_coeff_one_eq (w : ℤ → ℂ) (s : ℤ) (k : ℕ) :
    (polyS w s k).coeff 1 = (polyS w s k).derivative.eval 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp

/-- Large-`z` $O(z^{-3})$ asymptotic expansion of `matrixPhi w s m z * (matrixLambda m z)⁻¹`
with explicit `matrixPhi2Exact w s m`. -/
theorem matrixPhi_asymptotic_with_Phi2 {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) {s : ℤ} {m : ℕ}
    (hm : 1 ≤ m) (hE0 : detE (circleMoment w) s (2 * m) ≠ 0)
    (hE1 : detE (circleMoment w) s (2 * m - 1) ≠ 0)
    (hE2 : detE (circleMoment w) s (2 * m - 2) ≠ 0) :
    ∀ i j : Fin 3,
      (fun z : ℂ ↦ (matrixPhi w s m z * (matrixLambda m z)⁻¹ -
        (matrixB (circleMoment w) s m + z⁻¹ • (matrixB (circleMoment w) s m * matrixX1Inf) +
          z ^ (-2 : ℤ) • matrixPhi2Exact w s m)) i j)
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-3 : ℤ)) := by
  have hdeg : ∀ t ≤ 2, (phiCol0Poly w s m t).natDegree ≤ 2 * m :=
    fun t ht ↦ phiCol0Poly_natDegree_le hm ht
  have hc0 : ∀ t ≤ 2, (phiCol0Poly w s m t).coeff (2 * m) =
      (polyS (circleMoment w) s (2 * m - t)).eval 0 := fun t ht ↦ by
    simpa using (phiCol0Poly_coeff_sub (w := w) (s := s) hm ht (Nat.zero_le _)).trans
      (polyS_coeff_zero_eq _ s _)
  have hc1 : ∀ t ≤ 2, (phiCol0Poly w s m t).coeff (2 * m - 1) =
      (polyS (circleMoment w) s (2 * m - t)).derivative.eval 0 := fun t ht ↦
    (phiCol0Poly_coeff_sub (w := w) (s := s) hm ht (by omega)).trans (polyS_coeff_one_eq _ s _)
  have hc2 : ∀ t ≤ 2, (phiCol0Poly w s m t).coeff (2 * m - 2) =
      (polyS (circleMoment w) s (2 * m - t)).coeff 2 := fun t ht ↦
    phiCol0Poly_coeff_sub (w := w) (s := s) hm ht (by omega)
  have hc3 : ∀ t ≤ 2, (if 2 ≤ m then (phiCol0Poly w s m t).coeff (2 * m - 3) else 0) =
      (polyS (circleMoment w) s (2 * m - t)).coeff 3 := fun t ht ↦ by
    split_ifs with hm2
    · exact phiCol0Poly_coeff_sub (w := w) (s := s) hm ht (by omega)
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt
        ((polyS_natDegree_le _ _ _).trans_lt (by omega))).symm
  have hsub : ∀ f g : ℂ → ℂ, f =ᶠ[cobounded ℂ] g →
      g =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-3 : ℤ)) →
      f =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-3 : ℤ)) := fun f g hfg hgO ↦
    hgO.congr' hfg.symm (Filter.Eventually.of_forall fun _ ↦ rfl)
  intro i j; fin_cases i <;> fin_cases j
  · refine hsub _ _ ?_ (by simpa [hc0 0 (by omega), hc1 0 (by omega), hc2 0 (by omega)] using
      isBigO_zpow_poly_cobounded hm (hdeg 0 (by omega)))
    filter_upwards [eventually_ne_zero_cobounded] with z hz0
    simp [matrixLambda_inv m hz0, Matrix.mul_apply, Fin.sum_univ_three, phiCol0Poly]; ring
  · refine hsub _ _ ?_ (by simpa [hc1 0 (by omega), hc3 0 (by omega)] using
      isBigO_zpow_oddPartQuot_cobounded hm (hdeg 0 (by omega)))
    filter_upwards [eventually_ne_zero_cobounded] with z hz0
    simp [matrixLambda_inv m hz0, Matrix.mul_apply, Fin.sum_univ_three, phiCol0Poly]; ring
  · refine (hsub _ _ ?_ ((isBigO_zpow_mul_assocH_cobounded hw (2 * m) hE0 0 0 (4 * (m : ℤ) - 2)
        (Or.inr (Or.inr ⟨by omega, rfl, rfl⟩))).trans isBigO_zpow_neg_four_cobounded))
    filter_upwards [eventually_ne_zero_cobounded] with z hz0
    simp [matrixLambda_inv m hz0, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · refine hsub _ _ ?_ (by simpa [hc0 1 (by omega), hc1 1 (by omega), hc2 1 (by omega)] using
      isBigO_zpow_poly_cobounded hm (hdeg 1 (by omega)))
    filter_upwards [eventually_ne_zero_cobounded] with z hz0
    simp [matrixLambda_inv m hz0, Matrix.mul_apply, Fin.sum_univ_three, phiCol0Poly]; ring
  · refine hsub _ _ ?_ (by simpa [hc1 1 (by omega), hc3 1 (by omega)] using
      isBigO_zpow_oddPartQuot_cobounded hm (hdeg 1 (by omega)))
    filter_upwards [eventually_ne_zero_cobounded] with z hz0
    simp [matrixLambda_inv m hz0, Matrix.mul_apply, Fin.sum_univ_three, phiCol0Poly]; ring
  · refine (hsub _ _ ?_ ((isBigO_zpow_mul_assocH_cobounded hw (2 * m - 1) hE1 0
        (-2 * normG (circleMoment w) s (2 * m - 1)) (4 * (m : ℤ) - 2)
        (Or.inr (Or.inl ⟨by omega, rfl, rfl⟩))).trans isBigO_zpow_neg_four_cobounded))
    filter_upwards [eventually_ne_zero_cobounded] with z hz0
    simp [matrixLambda_inv m hz0, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · refine hsub _ _ ?_ (by simpa [hc0 2 (by omega), hc1 2 (by omega), hc2 2 (by omega)] using
      isBigO_zpow_poly_cobounded hm (hdeg 2 (by omega)))
    filter_upwards [eventually_ne_zero_cobounded] with z hz0
    simp [matrixLambda_inv m hz0, Matrix.mul_apply, Fin.sum_univ_three, phiCol0Poly]; ring
  · refine hsub _ _ ?_ (by simpa [hc1 2 (by omega), hc3 2 (by omega)] using
      isBigO_zpow_oddPartQuot_cobounded hm (hdeg 2 (by omega)))
    filter_upwards [eventually_ne_zero_cobounded] with z hz0
    simp [matrixLambda_inv m hz0, Matrix.mul_apply, Fin.sum_univ_three, phiCol0Poly]; ring
  · refine (hsub _ _ ?_ ((isBigO_zpow_mul_assocH_cobounded hw (2 * m - 2) hE2
        (-2 * normG (circleMoment w) s (2 * m - 2)) (uCoeff w s (2 * m - 2)) (4 * (m : ℤ) - 2)
        (Or.inl ⟨by omega, rfl, rfl⟩)).trans isBigO_zpow_neg_four_cobounded))
    filter_upwards [eventually_ne_zero_cobounded] with z hz0
    simp [matrixLambda_inv m hz0, Matrix.mul_apply, Fin.sum_univ_three]; ring

/-- Full large-`z` $O(z^{-3})$ asymptotic expansion of `matrixX w s m z * (matrixLambda m z)⁻¹`
with explicit `matrixX2Exact w s m`. -/
theorem matrixX_asymptotic_with_X2 {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) {s : ℤ} {m : ℕ}
    (hm : 1 ≤ m) (hE0 : detE (circleMoment w) s (2 * m) ≠ 0)
    (hE1 : detE (circleMoment w) s (2 * m - 1) ≠ 0)
    (hE2 : detE (circleMoment w) s (2 * m - 2) ≠ 0)
    (hgen : genericWeightDet (circleMoment w) s m ≠ 0) :
    ∀ i j : Fin 3,
      (fun z : ℂ ↦ (matrixX w s m z * (matrixLambda m z)⁻¹ -
        (1 + z⁻¹ • matrixX1Inf + z ^ (-2 : ℤ) • matrixX2Exact w s m)) i j)
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-3 : ℤ)) := by
  let B := matrixB (circleMoment w) s m
  let Binv := B⁻¹
  have hPhi_O := matrixPhi_asymptotic_with_Phi2 hw hm hE0 hE1 hE2
  have hI : (1 : Matrix (Fin 3) (Fin 3) ℂ) = Binv * B :=
    (inv_mul_matrixB_eq_one hm hE0 hE1 hE2 hgen).symm
  intro i j
  have hmul : ∀ z : ℂ, (matrixX w s m z * (matrixLambda m z)⁻¹ -
      (1 + z⁻¹ • matrixX1Inf + z ^ (-2 : ℤ) • matrixX2Exact w s m)) i j =
      ∑ k : Fin 3, Binv i k *
        (matrixPhi w s m z * (matrixLambda m z)⁻¹ -
          (B + z⁻¹ • (B * matrixX1Inf) + z ^ (-2 : ℤ) • matrixPhi2Exact w s m)) k j := fun z ↦ by
    have hfactor : matrixX w s m z * (matrixLambda m z)⁻¹ -
        (1 + z⁻¹ • matrixX1Inf + z ^ (-2 : ℤ) • matrixX2Exact w s m) =
        Binv * (matrixPhi w s m z * (matrixLambda m z)⁻¹ -
          (B + z⁻¹ • (B * matrixX1Inf) + z ^ (-2 : ℤ) • matrixPhi2Exact w s m)) := by
      rw [matrixX_def, matrixX2Exact_def, mul_sub, Matrix.mul_assoc, mul_add, mul_add, ← hI,
        Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc Binv B, ← hI, Matrix.one_mul]
    rw [hfactor, Matrix.mul_apply]
  simp_rw [hmul]
  exact isBigO_sum_cobounded Finset.univ fun k _ ↦ (hPhi_O k j).const_mul_left (Binv i k)

/-- Refined $O(z^{-4})$ expansion of the third column of `matrixX w s m z`. -/
theorem matrixX_col2_refined {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) {s : ℤ} {m : ℕ}
    (hm : 1 ≤ m) (hE0 : detE (circleMoment w) s (2 * m) ≠ 0)
    (hE1 : detE (circleMoment w) s (2 * m - 1) ≠ 0)
    (hE2 : detE (circleMoment w) s (2 * m - 2) ≠ 0)
    (hgen : genericWeightDet (circleMoment w) s m ≠ 0) :
    ∀ i : Fin 3,
      (fun z : ℂ ↦ z ^ (4 * (m : ℤ) - 2) * matrixX w s m z i 2 -
        (if i = 2 then (1 : ℂ) else 0) - phiCol3Vec w s m i * z ^ (-2 : ℤ))
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 : ℤ)) := by
  let B := matrixB (circleMoment w) s m
  let Binv := B⁻¹
  have hI : Binv * B = 1 := inv_mul_matrixB_eq_one hm hE0 hE1 hE2 hgen
  have hPhi_col : ∀ k : Fin 3,
      (fun z : ℂ ↦ z ^ (4 * (m : ℤ) - 2) * matrixPhi w s m z k 2 -
        (B k 2 + matrixPhi2Exact w s m k 2 * z ^ (-2 : ℤ)))
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 : ℤ)) := by
    intro k; fin_cases k
    · simpa [B, matrixPhi_apply] using isBigO_zpow_mul_assocH_cobounded hw (2 * m) hE0 0 0
        (4 * (m : ℤ) - 2) (Or.inr (Or.inr ⟨by omega, rfl, rfl⟩))
    · simpa [B, matrixPhi_apply] using isBigO_zpow_mul_assocH_cobounded hw (2 * m - 1) hE1 0
        (-2 * normG (circleMoment w) s (2 * m - 1)) (4 * (m : ℤ) - 2)
        (Or.inr (Or.inl ⟨by omega, rfl, rfl⟩))
    · simpa [B, matrixPhi_apply] using isBigO_zpow_mul_assocH_cobounded hw (2 * m - 2) hE2
        (-2 * normG (circleMoment w) s (2 * m - 2)) (uCoeff w s (2 * m - 2)) (4 * (m : ℤ) - 2)
        (Or.inl ⟨by omega, rfl, rfl⟩)
  intro i
  have he3 : ∑ k : Fin 3, Binv i k * B k 2 = if i = 2 then (1 : ℂ) else 0 := by
    have h := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M i 2) hI
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hphi : ∑ k : Fin 3, Binv i k * matrixPhi2Exact w s m k 2 = phiCol3Vec w s m i := by
    simp [phiCol3Vec_apply, matrixX2Exact_apply, Matrix.mul_apply, Binv, B]
  have hsum : ∀ z : ℂ, z ^ (4 * (m : ℤ) - 2) * matrixX w s m z i 2 -
      (if i = 2 then (1 : ℂ) else 0) - phiCol3Vec w s m i * z ^ (-2 : ℤ) =
      ∑ k : Fin 3, Binv i k * (z ^ (4 * (m : ℤ) - 2) * matrixPhi w s m z k 2 -
        (B k 2 + matrixPhi2Exact w s m k 2 * z ^ (-2 : ℤ))) := fun z ↦ by
    have hX : matrixX w s m z i 2 = ∑ k : Fin 3, Binv i k * matrixPhi w s m z k 2 := by
      simp [matrixX_def, Matrix.mul_apply, Binv, B]
    rw [hX, Finset.mul_sum, ← he3, ← hphi, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hsum]
  exact isBigO_sum_cobounded Finset.univ fun k _ ↦ (hPhi_col k).const_mul_left (Binv i k)

private noncomputable def col3Matrix (c0 c1 c2 : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ match j with | 0 => c0 i | 1 => c1 i | 2 => c2 i

private lemma matrix_mul_col3Matrix (A : Matrix (Fin 3) (Fin 3) ℂ) (c0 c1 c2 : Fin 3 → ℂ) :
    A * col3Matrix c0 c1 c2 = col3Matrix (A.mulVec c0) (A.mulVec c1) (A.mulVec c2) := by
  ext i j; fin_cases j <;> simp [col3Matrix, Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma matrixB_mulVec_vVec {w : ℂ → ℂ} {s : ℤ} {m : ℕ}
    (hm : 1 ≤ m) (hE0 : detE (circleMoment w) s (2 * m) ≠ 0)
    (hE1 : detE (circleMoment w) s (2 * m - 1) ≠ 0)
    (hE2 : detE (circleMoment w) s (2 * m - 2) ≠ 0)
    (hgen : genericWeightDet (circleMoment w) s m ≠ 0) (j : ℕ) :
    (matrixB (circleMoment w) s m).mulVec
      (fun i ↦ (Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j (fun z ↦ matrixX w s m z i 0) 0) =
      fun k ↦ match k with
        | 0 => (phiCol0Poly w s m 0).coeff j
        | 1 => (phiCol0Poly w s m 1).coeff j
        | 2 => (phiCol0Poly w s m 2).coeff j := by
  let B := matrixB (circleMoment w) s m
  let Binv := B⁻¹
  let rhs : Fin 3 → ℂ := fun k ↦ match k with
    | 0 => (phiCol0Poly w s m 0).coeff j
    | 1 => (phiCol0Poly w s m 1).coeff j
    | 2 => (phiCol0Poly w s m 2).coeff j
  have hv_eq : (fun i ↦ (Nat.factorial j : ℂ)⁻¹ *
      iteratedDeriv j (fun z ↦ matrixX w s m z i 0) 0) = Binv.mulVec rhs := by
    ext i
    let Q : Polynomial ℂ := ∑ k : Fin 3, Polynomial.C (Binv i k) * phiCol0Poly w s m k
    have hfun : (fun z ↦ matrixX w s m z i 0) = fun z ↦ Q.eval z := by
      ext z
      have h0 := (matrixPhi_eq_phiCol0Poly w s m z).1
      have h1 := (matrixPhi_eq_phiCol0Poly w s m z).2.1
      have h2 := (matrixPhi_eq_phiCol0Poly w s m z).2.2.1
      simp only [matrixX_def, Matrix.mul_apply, Fin.sum_univ_three, h0, h1, h2, Q,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Binv, B]
      rfl
    have hfac : (Nat.factorial j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [hfun, Polynomial.iteratedDeriv_eval_zero, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
    simp only [Q, Fin.sum_univ_three, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Matrix.mulVec, dotProduct, rhs]
    rfl
  rw [hv_eq, Matrix.mulVec_mulVec, matrixB_mul_inv_eq_one hm hE0 hE1 hE2 hgen, Matrix.one_mulVec]

private lemma matrixB_mulVec_e3 (w : ℂ → ℂ) (s : ℤ) (m : ℕ) :
    (matrixB (circleMoment w) s m).mulVec (fun i ↦ if i = 2 then (1 : ℂ) else 0) =
      fun i ↦ match i with
        | 0 => 0
        | 1 => 0
        | 2 => -2 * normG (circleMoment w) s (2 * m - 2) := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

private lemma matrixB_mulVec_phiCol3Vec {w : ℂ → ℂ} {s : ℤ} {m : ℕ}
    (hm : 1 ≤ m) (hE0 : detE (circleMoment w) s (2 * m) ≠ 0)
    (hE1 : detE (circleMoment w) s (2 * m - 1) ≠ 0)
    (hE2 : detE (circleMoment w) s (2 * m - 2) ≠ 0)
    (hgen : genericWeightDet (circleMoment w) s m ≠ 0) :
    (matrixB (circleMoment w) s m).mulVec (phiCol3Vec w s m) =
      fun i ↦ match i with
        | 0 => 0
        | 1 => -2 * normG (circleMoment w) s (2 * m - 1)
        | 2 => uCoeff w s (2 * m - 2) := by
  have hphi : phiCol3Vec w s m = (matrixB (circleMoment w) s m)⁻¹.mulVec (fun i ↦ match i with
      | 0 => 0
      | 1 => -2 * normG (circleMoment w) s (2 * m - 1)
      | 2 => uCoeff w s (2 * m - 2)) := by
    ext i; fin_cases i <;>
      simp [phiCol3Vec_apply, matrixX2Exact_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  rw [hphi, Matrix.mulVec_mulVec, matrixB_mul_inv_eq_one hm hE0 hE1 hE2 hgen, Matrix.one_mulVec]

private lemma rank_three_of_matrixB_mul_det_ne_zero {w : ℂ → ℂ} {s : ℤ} {m : ℕ}
    (hm : 1 ≤ m) (hE0 : detE (circleMoment w) s (2 * m) ≠ 0)
    (hE1 : detE (circleMoment w) s (2 * m - 1) ≠ 0)
    (hE2 : detE (circleMoment w) s (2 * m - 2) ≠ 0)
    (hgen : genericWeightDet (circleMoment w) s m ≠ 0)
    {M : Matrix (Fin 3) (Fin 3) ℂ} (hdet : (matrixB (circleMoment w) s m * M).det ≠ 0) :
    M.rank = 3 := by
  have hB : (matrixB (circleMoment w) s m).det ≠ 0 :=
    (isUnit_matrixB_det hm hE0 hE1 hE2 hgen).ne_zero
  rw [← Matrix.rank_mul_eq_right_of_det_ne_zero _ M hB]
  simpa using Matrix.rank_of_det_ne_zero hdet

/-- First rank-3 nondegeneracy condition Eq. (253):
$\mathrm{rank}(\boldsymbol{v}_0, \boldsymbol{e}_3, \boldsymbol{\phi}) = 3$. -/
theorem matrixX_v0_e3_phi_rank {w : ℂ → ℂ} {s : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hE0 : detE (circleMoment w) s (2 * m) ≠ 0)
    (hE1 : detE (circleMoment w) s (2 * m - 1) ≠ 0)
    (hE2 : detE (circleMoment w) s (2 * m - 2) ≠ 0)
    (hgen : genericWeightDet (circleMoment w) s m ≠ 0) :
    let v : ℕ → Fin 3 → ℂ :=
      fun j i ↦ (Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j (fun z ↦ matrixX w s m z i 0) 0
    let e3 : Fin 3 → ℂ := fun i ↦ if i = 2 then 1 else 0
    let cols : (Fin 3 → ℂ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ :=
      fun c0 c1 c2 ↦ Matrix.of fun i j ↦ match j with | 0 => c0 i | 1 => c1 i | 2 => c2 i
    (cols (v 0) e3 (phiCol3Vec w s m)).rank = 3 := by
  intro v e3 cols
  change (col3Matrix (v 0) e3 (phiCol3Vec w s m)).rank = 3
  refine rank_three_of_matrixB_mul_det_ne_zero hm hE0 hE1 hE2 hgen ?_
  rw [matrix_mul_col3Matrix, matrixB_mulVec_vVec hm hE0 hE1 hE2 hgen 0,
    matrixB_mulVec_e3, matrixB_mulVec_phiCol3Vec hm hE0 hE1 hE2 hgen]
  have hc00 : (phiCol0Poly w s m 0).coeff 0 = 1 := phiCol0Poly_coeff_self hE0
  have hc10 : (phiCol0Poly w s m 1).coeff 0 = 0 := phiCol0Poly_coeff_lt (by omega)
  have hc20 : (phiCol0Poly w s m 2).coeff 0 = 0 := phiCol0Poly_coeff_lt (by omega)
  rw [Matrix.det_fin_three]
  simp only [col3Matrix, Matrix.of_apply, hc00, hc10, hc20]
  have hne : -4 * normG (circleMoment w) s (2 * m - 1) * normG (circleMoment w) s (2 * m - 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (normG_two_mul_sub_one_ne_zero hm hE0 hE1))
      (normG_two_mul_sub_two_ne_zero hm hE1 hE2)
  exact fun hzero ↦ hne (by linear_combination hzero)

/-- Second rank-3 nondegeneracy condition Eq. (254):
$\mathrm{rank}(\boldsymbol{v}_0, \boldsymbol{v}_1, \boldsymbol{e}_3) = 3$. -/
theorem matrixX_v0_v1_e3_rank {w : ℂ → ℂ} {s : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hE0 : detE (circleMoment w) s (2 * m) ≠ 0)
    (hE1 : detE (circleMoment w) s (2 * m - 1) ≠ 0)
    (hE2 : detE (circleMoment w) s (2 * m - 2) ≠ 0)
    (hgen : genericWeightDet (circleMoment w) s m ≠ 0) :
    let v : ℕ → Fin 3 → ℂ :=
      fun j i ↦ (Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j (fun z ↦ matrixX w s m z i 0) 0
    let e3 : Fin 3 → ℂ := fun i ↦ if i = 2 then 1 else 0
    let cols : (Fin 3 → ℂ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ :=
      fun c0 c1 c2 ↦ Matrix.of fun i j ↦ match j with | 0 => c0 i | 1 => c1 i | 2 => c2 i
    (cols (v 0) (v 1) e3).rank = 3 := by
  intro v e3 cols
  change (col3Matrix (v 0) (v 1) e3).rank = 3
  refine rank_three_of_matrixB_mul_det_ne_zero hm hE0 hE1 hE2 hgen ?_
  rw [matrix_mul_col3Matrix, matrixB_mulVec_vVec hm hE0 hE1 hE2 hgen 0,
    matrixB_mulVec_vVec hm hE0 hE1 hE2 hgen 1, matrixB_mulVec_e3]
  have hc00 : (phiCol0Poly w s m 0).coeff 0 = 1 := phiCol0Poly_coeff_self hE0
  have hc10 : (phiCol0Poly w s m 1).coeff 0 = 0 := phiCol0Poly_coeff_lt (by omega)
  have hc20 : (phiCol0Poly w s m 2).coeff 0 = 0 := phiCol0Poly_coeff_lt (by omega)
  have hc11 : (phiCol0Poly w s m 1).coeff 1 = 1 := phiCol0Poly_coeff_self hE1
  have hc21 : (phiCol0Poly w s m 2).coeff 1 = 0 := phiCol0Poly_coeff_lt (by omega)
  rw [Matrix.det_fin_three]
  simp only [col3Matrix, Matrix.of_apply, hc00, hc10, hc20, hc11, hc21]
  simpa [mul_zero, zero_mul, sub_zero, add_zero] using
    mul_ne_zero (neg_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0))
      (normG_two_mul_sub_two_ne_zero hm hE1 hE2)

/-- Third rank-3 nondegeneracy condition Eq. (251):
$\mathrm{rank}(\boldsymbol{v}_0, \boldsymbol{v}_1, \boldsymbol{v}_2) = 3$. -/
theorem matrixX_v0_v1_v2_rank {w : ℂ → ℂ} {s : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hE0 : detE (circleMoment w) s (2 * m) ≠ 0)
    (hE1 : detE (circleMoment w) s (2 * m - 1) ≠ 0)
    (hE2 : detE (circleMoment w) s (2 * m - 2) ≠ 0)
    (hgen : genericWeightDet (circleMoment w) s m ≠ 0) :
    let v : ℕ → Fin 3 → ℂ :=
      fun j i ↦ (Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j (fun z ↦ matrixX w s m z i 0) 0
    let cols : (Fin 3 → ℂ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ :=
      fun c0 c1 c2 ↦ Matrix.of fun i j ↦ match j with | 0 => c0 i | 1 => c1 i | 2 => c2 i
    (cols (v 0) (v 1) (v 2)).rank = 3 := by
  intro v cols
  change (col3Matrix (v 0) (v 1) (v 2)).rank = 3
  refine rank_three_of_matrixB_mul_det_ne_zero hm hE0 hE1 hE2 hgen ?_
  rw [matrix_mul_col3Matrix, matrixB_mulVec_vVec hm hE0 hE1 hE2 hgen 0,
    matrixB_mulVec_vVec hm hE0 hE1 hE2 hgen 1, matrixB_mulVec_vVec hm hE0 hE1 hE2 hgen 2]
  have hc00 : (phiCol0Poly w s m 0).coeff 0 = 1 := phiCol0Poly_coeff_self hE0
  have hc10 : (phiCol0Poly w s m 1).coeff 0 = 0 := phiCol0Poly_coeff_lt (by omega)
  have hc20 : (phiCol0Poly w s m 2).coeff 0 = 0 := phiCol0Poly_coeff_lt (by omega)
  have hc11 : (phiCol0Poly w s m 1).coeff 1 = 1 := phiCol0Poly_coeff_self hE1
  have hc21 : (phiCol0Poly w s m 2).coeff 1 = 0 := phiCol0Poly_coeff_lt (by omega)
  have hc22 : (phiCol0Poly w s m 2).coeff 2 = 1 := phiCol0Poly_coeff_self hE2
  rw [Matrix.det_fin_three]
  simp only [col3Matrix, Matrix.of_apply, hc00, hc10, hc20, hc11, hc21, hc22]
  norm_num

end MatrixBAndX2

/-! ### Forward Verification of Theorem 5 (`matrixX_isXRHPSolution`) -/

section ForwardTheorem

private noncomputable def matrixPhiExt (w : ℂ → ℂ) (s : ℤ) (m : ℕ) (H : ℕ → ℂ → ℂ) (z : ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => (phiCol0Poly w s m 0).eval z
    | 0, 1 => (oddPartQuot (phiCol0Poly w s m 0)).eval z
    | 0, 2 => H (2 * m) z
    | 1, 0 => (phiCol0Poly w s m 1).eval z
    | 1, 1 => (oddPartQuot (phiCol0Poly w s m 1)).eval z
    | 1, 2 => H (2 * m - 1) z
    | 2, 0 => (phiCol0Poly w s m 2).eval z
    | 2, 1 => (oddPartQuot (phiCol0Poly w s m 2)).eval z
    | 2, 2 => H (2 * m - 2) z

private lemma continuousOn_matrixPhiExt {w : ℂ → ℂ} {s : ℤ} {m : ℕ} {H : ℕ → ℂ → ℂ}
    {U : Set ℂ} (hH0 : ContinuousOn (H (2 * m)) U) (hH1 : ContinuousOn (H (2 * m - 1)) U)
    (hH2 : ContinuousOn (H (2 * m - 2)) U) (i j : Fin 3) :
    ContinuousOn (fun z ↦ matrixPhiExt w s m H z i j) U := by
  fin_cases i <;> fin_cases j <;> simp only [matrixPhiExt, Matrix.of_apply]
  · exact (phiCol0Poly w s m 0).differentiable.continuous.continuousOn
  · exact (oddPartQuot (phiCol0Poly w s m 0)).differentiable.continuous.continuousOn
  · exact hH0
  · exact (phiCol0Poly w s m 1).differentiable.continuous.continuousOn
  · exact (oddPartQuot (phiCol0Poly w s m 1)).differentiable.continuous.continuousOn
  · exact hH1
  · exact (phiCol0Poly w s m 2).differentiable.continuous.continuousOn
  · exact (oddPartQuot (phiCol0Poly w s m 2)).differentiable.continuous.continuousOn
  · exact hH2

private lemma eqOn_matrixPhiExt {w : ℂ → ℂ} {s : ℤ} {m : ℕ} {H : ℕ → ℂ → ℂ} {U : Set ℂ}
    (hH0 : Set.EqOn (H (2 * m)) (assocH w s (2 * m)) U)
    (hH1 : Set.EqOn (H (2 * m - 1)) (assocH w s (2 * m - 1)) U)
    (hH2 : Set.EqOn (H (2 * m - 2)) (assocH w s (2 * m - 2)) U) {z : ℂ} (hz : z ∈ U) :
    matrixPhiExt w s m H z = matrixPhi w s m z := by
  have heq := matrixPhi_eq_phiCol0Poly w s m z
  ext i j; fin_cases i <;> fin_cases j <;> simp only [matrixPhiExt, Matrix.of_apply]
  · exact heq.1.symm
  · exact heq.2.2.2.1.symm
  · rw [hH0 hz, matrixPhi_apply]
  · exact heq.2.1.symm
  · exact heq.2.2.2.2.1.symm
  · rw [hH1 hz, matrixPhi_apply]
  · exact heq.2.2.1.symm
  · exact heq.2.2.2.2.2.symm
  · rw [hH2 hz, matrixPhi_apply]

private lemma matrixPhiPlus_eq_matrixPhiMinus_mul_jump {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α)
    (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    {s : ℤ} {m : ℕ} (hm : 1 ≤ m) {η : ℂ} (hη : η ∈ sphere (0 : ℂ) 1) :
    matrixPhiExt w s m (assocHPlus w s) η =
      matrixPhiExt w s m (assocHMinus w s) η * jumpMatrixX w m s η := by
  have hη0 : η ≠ 0 := by
    rw [mem_sphere_zero_iff_norm] at hη
    exact norm_pos_iff.mp (by rw [hη]; exact zero_lt_one)
  have hrow : ∀ t : ℕ, t ≤ 2 →
      assocHPlus w s (2 * m - t) η =
        (phiCol0Poly w s m t).eval η * jumpK1 w m s η +
          (oddPartQuot (phiCol0Poly w s m t)).eval η * jumpK2 w m s η +
          assocHMinus w s (2 * m - t) η := fun t ht ↦ by
    have hH := assocHPlus_sub_assocHMinus hα hα1 hwH s (2 * m - t) hη
    have hD := oddPartQuot_eval_eq_sub_div (phiCol0Poly w s m t) hη0
    have hrec1 : (phiCol0Poly w s m t).eval η =
        η ^ (2 * m) * (polyS (circleMoment w) s (2 * m - t)).eval η⁻¹ := by
      rw [phiCol0Poly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        eval_recipPoly_eq_pow_mul_eval_inv (polyS_natDegree_le _ _ _) hη0, ← mul_assoc, ← pow_add,
        show t + (2 * m - t) = 2 * m by omega]
    have hrec2 : (phiCol0Poly w s m t).eval (-η) =
        η ^ (2 * m) * (polyS (circleMoment w) s (2 * m - t)).eval (-η)⁻¹ := by
      rw [phiCol0Poly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        eval_recipPoly_eq_pow_mul_eval_inv (polyS_natDegree_le _ _ _) (neg_ne_zero.mpr hη0),
        ← mul_assoc, ← pow_add, show t + (2 * m - t) = 2 * m by omega,
        show (-η) ^ (2 * m) = η ^ (2 * m) by rw [pow_mul, neg_sq, ← pow_mul]]
    have hexp1 : η ^ (-s - 2) = η ^ (-2 * (m : ℤ) - s - 2) * η ^ (2 * m) := by
      rw [← zpow_natCast η (2 * m), ← zpow_add₀ hη0]; congr 1; push_cast; ring
    have hexp2 : η ^ (-2 * (m : ℤ) - s - 1) * η⁻¹ = η ^ (-2 * (m : ℤ) - s - 2) := by
      rw [← zpow_neg_one, ← zpow_add₀ hη0]; congr 1; ring
    have hpows : (-1 : ℂ) ^ (s + 1) = -((-1 : ℂ) ^ s) := by
      rw [zpow_add₀ (by norm_num), zpow_one]; ring
    have hdiff : assocHPlus w s (2 * m - t) η - assocHMinus w s (2 * m - t) η =
        (phiCol0Poly w s m t).eval η * jumpK1 w m s η +
          (oddPartQuot (phiCol0Poly w s m t)).eval η * jumpK2 w m s η := by
      rw [hH, hD, jumpK1_def, jumpK2_def, hexp1,
        show ((phiCol0Poly w s m t).eval η - (phiCol0Poly w s m t).eval (-η)) / (2 * η) *
          (2 * (-1 : ℂ) ^ (s + 1) * η ^ (-2 * (m : ℤ) - s - 1) * w (-η)) =
          ((phiCol0Poly w s m t).eval η - (phiCol0Poly w s m t).eval (-η)) *
            (-1 : ℂ) ^ (s + 1) * (η ^ (-2 * (m : ℤ) - s - 1) * η⁻¹) * w (-η) by
          field_simp [hη0], hexp2, hpows, hrec1, hrec2]
      ring
    linear_combination hdiff
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [matrixPhiExt, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      jumpMatrixX_apply]
  · ring
  · ring
  · linear_combination hrow 0 (by omega)
  · ring
  · ring
  · linear_combination hrow 1 (by omega)
  · ring
  · ring
  · linear_combination hrow 2 (by omega)

/-- **RH-X1**: Holomorphicity of `matrixPhi w s m` and `matrixX w s m` on
`(Metric.sphere 0 1)ᶜ`. -/
theorem matrixX_differentiableOn {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) (s : ℤ) (m : ℕ) :
    ∀ i j : Fin 3,
      DifferentiableOn ℂ (fun z ↦ matrixX w s m z i j) (sphere (0 : ℂ) 1)ᶜ := by
  have hPhi : ∀ i j : Fin 3,
      DifferentiableOn ℂ (fun z ↦ matrixPhi w s m z i j) (sphere (0 : ℂ) 1)ᶜ := by
    intro i j; fin_cases i <;> fin_cases j <;> simp only [matrixPhi_apply]
    · exact (recipPoly (2 * m) (polyS (circleMoment w) s (2 * m))).differentiableOn
    · exact (oddPartQuot (recipPoly (2 * m) (polyS (circleMoment w) s (2 * m)))).differentiableOn
    · exact differentiableOn_assocH hw s (2 * m)
    · exact differentiable_id.differentiableOn.mul
        (recipPoly (2 * m - 1) (polyS (circleMoment w) s (2 * m - 1))).differentiableOn
    · exact (oddPartQuot (Polynomial.X *
        recipPoly (2 * m - 1) (polyS (circleMoment w) s (2 * m - 1)))).differentiableOn
    · exact differentiableOn_assocH hw s (2 * m - 1)
    · exact (differentiable_pow 2).differentiableOn.mul
        (recipPoly (2 * m - 2) (polyS (circleMoment w) s (2 * m - 2))).differentiableOn
    · exact (oddPartQuot (Polynomial.X ^ 2 *
        recipPoly (2 * m - 2) (polyS (circleMoment w) s (2 * m - 2)))).differentiableOn
    · exact differentiableOn_assocH hw s (2 * m - 2)
  intro i j
  have hfun : (fun z ↦ matrixX w s m z i j) =
      fun z ↦ ∑ k : Fin 3, (matrixB (circleMoment w) s m)⁻¹ i k * matrixPhi w s m z k j := by
    ext z; simp [matrixX_def, Matrix.mul_apply]
  rw [hfun]
  exact DifferentiableOn.fun_sum fun k _ ↦ (differentiableOn_const _).mul (hPhi k j)

/-- Theorem 5: when the generic nonvanishing condition `genericWeightDet ≠ 0` and
the three moment determinants `detE ... (2 * m)`, `detE ... (2 * m - 1)`, and
`detE ... (2 * m - 2)` are nonzero for an `α`-Hölder weight `w` with `α ∈ (0, 1)` and `1 ≤ m`,
`matrixX w s m` satisfies `IsXRHPSolution w m s`. -/
theorem matrixX_isXRHPSolution {w : ℂ → ℂ} {s : ℤ} {m : ℕ} (hm : 1 ≤ m) {α H : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (hE0 : detE (circleMoment w) s (2 * m) ≠ 0)
    (hE1 : detE (circleMoment w) s (2 * m - 1) ≠ 0)
    (hE2 : detE (circleMoment w) s (2 * m - 2) ≠ 0)
    (hgen : genericWeightDet (circleMoment w) s m ≠ 0) :
    IsXRHPSolution w m s (matrixX w s m) := by
  have hw := circleIntegrable_of_holder hα hwH
  rw [IsXRHPSolution_def]
  refine ⟨hm, matrixX_differentiableOn hw s m, ?_,
    ⟨matrixX2Exact w s m, matrixX_asymptotic_with_X2 hw hm hE0 hE1 hE2 hgen⟩,
    ⟨phiCol3Vec w s m, matrixX_col2_refined hw hm hE0 hE1 hE2 hgen, ?_⟩⟩
  · let Binv := (matrixB (circleMoment w) s m)⁻¹
    have hcont_mul : ∀ {U : Set ℂ} {M : ℂ → Matrix (Fin 3) (Fin 3) ℂ},
        (∀ i j : Fin 3, ContinuousOn (fun z ↦ M z i j) U) →
        ContinuousOn (fun z ↦ Binv * M z) U := fun {U M} hM ↦ by
      refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
      simp_rw [Matrix.mul_apply]
      exact continuousOn_finsetSum Finset.univ fun k _ ↦ continuousOn_const.mul (hM k j)
    refine ⟨fun z ↦ Binv * matrixPhiExt w s m (assocHPlus w s) z,
      fun z ↦ Binv * matrixPhiExt w s m (assocHMinus w s) z, ?_, ?_, ?_, ?_, ?_⟩
    · exact hcont_mul (continuousOn_matrixPhiExt
        (continuousOn_assocHPlus hα hα1 hwH s (2 * m))
        (continuousOn_assocHPlus hα hα1 hwH s (2 * m - 1))
        (continuousOn_assocHPlus hα hα1 hwH s (2 * m - 2)))
    · intro z hz; dsimp only
      rw [matrixX_def, eqOn_matrixPhiExt (eqOn_assocHPlus hα hwH s (2 * m))
        (eqOn_assocHPlus hα hwH s (2 * m - 1)) (eqOn_assocHPlus hα hwH s (2 * m - 2)) hz]
    · exact hcont_mul (continuousOn_matrixPhiExt
        (continuousOn_assocHMinus hα hα1 hwH s (2 * m))
        (continuousOn_assocHMinus hα hα1 hwH s (2 * m - 1))
        (continuousOn_assocHMinus hα hα1 hwH s (2 * m - 2)))
    · intro z hz; dsimp only
      rw [matrixX_def, eqOn_matrixPhiExt (eqOn_assocHMinus hα hwH s (2 * m))
        (eqOn_assocHMinus hα hwH s (2 * m - 1)) (eqOn_assocHMinus hα hwH s (2 * m - 2)) hz]
    · intro η hη
      rw [Matrix.mul_assoc, ← matrixPhiPlus_eq_matrixPhiMinus_mul_jump hα hα1 hwH hm hη]
  · exact ⟨matrixX_v0_e3_phi_rank hm hE0 hE1 hE2 hgen,
      matrixX_v0_v1_e3_rank hm hE0 hE1 hE2 hgen,
      matrixX_v0_v1_v2_rank hm hE0 hE1 hE2 hgen⟩

end ForwardTheorem

end Papers.arxiv_2607_00231
