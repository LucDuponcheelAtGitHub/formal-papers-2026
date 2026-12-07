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

public import Papers.arxiv_2607_00231.XRHPRowReconstruction

import PaperLib.Analysis.Complex.CircleCauchyTransform
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Converse $j-2k$ Riemann--Hilbert Characterization

Generalized polynomial-Cauchy matrix families `phiGen` and `bGen`, verification of the core
Riemann--Hilbert conditions without presupposing determinant nonvanishing, and the full converse
theorem (`thm:X converse`) proving nonvanishing of $E_{2m}^{(s)}$, $E_{2m-1}^{(s)}$,
$E_{2m-2}^{(s)}$, the generic-weight determinant, invertibility of $\boldsymbol{B}_m(s)$, and
identification $\boldsymbol{B}_m(s) \boldsymbol{X}_m(z; s) = \boldsymbol{\Phi}_m(z; s)$
($\boldsymbol{X}_m = \mathrm{matrixX}$), following Gharakhloo and Witte (`arXiv:2607.00231v1`).
All results are proved under standard Lean axioms.

## Main declarations

* `phiGen`, `bGen`, `phiGen_isBigO_bGen_cobounded`, `phiGen_tendsto_bGen_cobounded`,
  `phiGen_isXRHPSolutionCore`: generalized $j-2k$ matrix families and core RHP verification
  without assuming $E_n^{(s)} \neq 0$.
* `xConverse_detE_ne_zero`, `xConverse_genericWeightDet_ne_zero`,
  `xConverse_isUnit_matrixB_det`, `xConverse_matrixB_mul_eq_matrixPhi`, `xConverse_eq_matrixX`,
  `x_converse`: Theorem 6.

## Source correspondence

* Section 1 Theorem 6 and Section 7.2 Lemma 14--
  the proof of Theorem 6.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_00231

open Asymptotics Bornology Filter Matrix MeasureTheory Metric Set Topology

/-! ### Elementary Helpers for Cobounded Decay, Polynomials, and Matrix Invertibility -/

section Helpers

private lemma continuousOn_of_holder_sphere' {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α) :
    ContinuousOn w (sphere (0 : ℂ) 1) := by
  have hH0 : 0 ≤ H := by
    have h := hwH 1 (by simp) (-1) (by simp)
    have hn : (0 : ℝ) < ‖(1 : ℂ) - (-1)‖ ^ α := by
      rw [show (1 : ℂ) - (-1) = 2 by ring, Complex.norm_ofNat]; positivity
    nlinarith [norm_nonneg (w 1 - w (-1))]
  rw [Metric.continuousOn_iff]; intro η hη ε hε
  refine ⟨(ε / (H + 1)) ^ (1 / α), Real.rpow_pos_of_pos (by positivity) _, fun ζ hζ hd ↦ ?_⟩
  rw [dist_eq_norm] at hd ⊢
  calc ‖w ζ - w η‖ ≤ (H + 1) * ‖ζ - η‖ ^ α := (hwH ζ hζ η hη).trans (by gcongr; linarith)
    _ < (H + 1) * ((ε / (H + 1)) ^ (1 / α)) ^ α :=
        mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (norm_nonneg _) hd hα) (by linarith)
    _ = ε := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
        field_simp [(by linarith : (0 : ℝ) < H + 1).ne']

private lemma circleIntegrable_of_holder_sphere' {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α) :
    CircleIntegrable w 0 1 :=
  (continuousOn_of_holder_sphere' hα hwH).circleIntegrable (by norm_num)

private lemma eventually_norm_gt_cobounded' (R : ℝ) :
    ∀ᶠ z : ℂ in cobounded ℂ, R < ‖z‖ := by
  filter_upwards [isBounded_def.mp
    (isBounded_closedBall : Bornology.IsBounded (closedBall (0 : ℂ) R))] with z hz
  simpa [mem_compl_iff, mem_closedBall_zero_iff, not_le] using hz

private lemma eventually_ne_zero_cobounded' : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := by
  filter_upwards [eventually_norm_gt_cobounded' 1] with z hz
  exact norm_pos_iff.mp (zero_lt_one.trans hz)

private lemma eventually_notMem_sphere_cobounded' :
    ∀ᶠ z : ℂ in cobounded ℂ, z ∉ sphere (0 : ℂ) 1 := by
  filter_upwards [eventually_norm_gt_cobounded' 1] with z hz
  simp [hz.ne']

private lemma tendsto_zpow_neg_cobounded' {k : ℤ} (hk : k < 0) :
    Tendsto (fun z : ℂ ↦ z ^ k) (cobounded ℂ) (nhds 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  have hR : 1 ≤ max (1 : ℝ) (N : ℝ) := le_max_left _ _
  filter_upwards [eventually_norm_gt_cobounded' (max 1 (N : ℝ))] with z hz
  have hz1 : 1 < ‖z‖ := lt_of_le_of_lt hR hz
  rw [dist_zero_right, norm_zpow]
  have hle1 : ‖z‖ ^ k ≤ ‖z‖ ^ (-1 : ℤ) := zpow_le_zpow_right₀ hz1.le (by omega)
  rw [_root_.zpow_neg_one] at hle1
  have hltN : (N : ℝ) < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hz
  have hNpos : (0 : ℝ) < N := lt_trans (inv_pos.mpr hε) hN
  exact hle1.trans_lt ((inv_strictAnti₀ hNpos hltN).trans ((inv_lt_comm₀ hε hNpos).mp hN))

private lemma tendsto_zero_of_isBigO_zpow' {f : ℂ → ℂ} {k : ℤ} (hk : k < 0)
    (hf : f =O[cobounded ℂ] (fun z : ℂ ↦ z ^ k)) :
    Tendsto f (cobounded ℂ) (nhds 0) := by
  rw [← Asymptotics.isLittleO_one_iff ℂ]
  have hk0 : (fun z : ℂ ↦ z ^ k) =o[cobounded ℂ] (fun _ : ℂ ↦ (1 : ℂ)) := by
    rw [Asymptotics.isLittleO_one_iff]; exact tendsto_zpow_neg_cobounded' hk
  exact hf.trans_isLittleO hk0

private lemma isBigO_const_mul_zpow_cobounded' (c : ℂ) {a b : ℤ} (hab : a ≤ b) :
    (fun z : ℂ ↦ c * z ^ a) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ b) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨‖c‖, ?_⟩
  filter_upwards [eventually_norm_gt_cobounded' 1] with z hz
  rw [norm_mul, norm_zpow, norm_zpow]
  exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hz.le hab) (norm_nonneg c)

private lemma isBigO_zpow_mul_of_isBigO {f : ℂ → ℂ} {a b k : ℤ}
    (hf : f =O[cobounded ℂ] (fun z ↦ z ^ a)) (hk : k + a ≤ b) :
    (fun z : ℂ ↦ z ^ k * f z) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ b) := by
  have h1 := (Asymptotics.isBigO_refl (fun z : ℂ ↦ z ^ k) (cobounded ℂ)).mul hf
  refine h1.trans ?_
  rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [eventually_norm_gt_cobounded' 1] with z hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  rw [one_mul, ← zpow_add₀ hz0, norm_zpow, norm_zpow]
  exact zpow_le_zpow_right₀ hz.le hk

private lemma infinite_inv_nat_add_two :
    Set.Infinite {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ z ≠ 0} := by
  let f : ℕ → ℂ := fun n ↦ ((n + 2 : ℂ))⁻¹
  have hinj : Function.Injective f := fun a b hab ↦ by
    have h := congrArg (fun z : ℂ ↦ z⁻¹) hab
    simp only [f, inv_inv] at h
    have h' := congrArg Complex.re h
    rw [show (a : ℂ) + 2 = ((a + 2 : ℝ) : ℂ) by push_cast; ring,
      show (b : ℂ) + 2 = ((b + 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re, Complex.ofReal_re] at h'
    exact Nat.cast_injective (R := ℝ) (add_right_cancel h')
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro z ⟨n, rfl⟩
  have hnorm : ‖((n + 2 : ℂ))‖ = (n : ℝ) + 2 := by
    rw [show (n + 2 : ℂ) = ((n + 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  refine ⟨?_, inv_ne_zero (by norm_cast)⟩
  rw [mem_ball_zero_iff, norm_inv, hnorm, inv_lt_one_iff₀]
  right; linarith

private lemma eq_of_eqOn_compl_sphere {P Q : Polynomial ℂ}
    (h : ∀ z ∉ sphere (0 : ℂ) 1, P.eval z = Q.eval z) : P = Q := by
  refine Polynomial.eq_of_infinite_eval_eq P Q (infinite_inv_nat_add_two.mono fun z hz ↦ ?_)
  exact h z (by simp [mem_ball_zero_iff.mp hz.1 |>.ne])

private lemma exists_nonzero_mulVec_of_not_isUnit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ¬ IsUnit A) : ∃ δ : Fin n → ℂ, δ ≠ 0 ∧ A.mulVec δ = 0 := by
  have hni : ¬ Function.Injective A.mulVec := by rwa [Matrix.mulVec_injective_iff_isUnit]
  unfold Function.Injective at hni; push Not at hni
  rcases hni with ⟨u, v, huv, hne⟩
  refine ⟨u - v, sub_ne_zero.mpr hne, ?_⟩
  rw [Matrix.mulVec_sub, huv, sub_self]

end Helpers

/-! ### Generalized Polynomial-Cauchy Matrices `phiGen` and `bGen` -/

section GeneralizedMatrices

/-- Generalized unnormalized $3\times 3$ matrix built from an arbitrary polynomial triple
`(S0, S1, S2)` without dividing by moment determinants `detE`. -/
noncomputable def phiGen (w : ℂ → ℂ) (s : ℤ) (m : ℕ) (S0 S1 S2 : Polynomial ℂ) (z : ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => (recipPoly (2 * m) S0).eval z
    | 0, 1 => (oddPartQuot (recipPoly (2 * m) S0)).eval z
    | 0, 2 => assocHGen w s S0 z
    | 1, 0 => z * (recipPoly (2 * m - 1) S1).eval z
    | 1, 1 => (oddPartQuot (Polynomial.X * recipPoly (2 * m - 1) S1)).eval z
    | 1, 2 => assocHGen w s S1 z
    | 2, 0 => z ^ 2 * (recipPoly (2 * m - 2) S2).eval z
    | 2, 1 => (oddPartQuot (Polynomial.X ^ 2 * recipPoly (2 * m - 2) S2)).eval z
    | 2, 2 => assocHGen w s S2 z

/-- Definitional formula for `phiGen`. -/
theorem phiGen_def (w : ℂ → ℂ) (s : ℤ) (m : ℕ) (S0 S1 S2 : Polynomial ℂ) (z : ℂ) :
    phiGen w s m S0 S1 S2 z = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => (recipPoly (2 * m) S0).eval z
      | 0, 1 => (oddPartQuot (recipPoly (2 * m) S0)).eval z
      | 0, 2 => assocHGen w s S0 z
      | 1, 0 => z * (recipPoly (2 * m - 1) S1).eval z
      | 1, 1 => (oddPartQuot (Polynomial.X * recipPoly (2 * m - 1) S1)).eval z
      | 1, 2 => assocHGen w s S1 z
      | 2, 0 => z ^ 2 * (recipPoly (2 * m - 2) S2).eval z
      | 2, 1 => (oddPartQuot (Polynomial.X ^ 2 * recipPoly (2 * m - 2) S2)).eval z
      | 2, 2 => assocHGen w s S2 z := by
  unfold phiGen; rfl

/-- Entrywise evaluation of `phiGen`. -/
@[simp, grind =] theorem phiGen_apply (w : ℂ → ℂ) (s : ℤ) (m : ℕ) (S0 S1 S2 : Polynomial ℂ)
    (z : ℂ) (i j : Fin 3) :
    phiGen w s m S0 S1 S2 z i j =
      match i, j with
      | 0, 0 => (recipPoly (2 * m) S0).eval z
      | 0, 1 => (oddPartQuot (recipPoly (2 * m) S0)).eval z
      | 0, 2 => assocHGen w s S0 z
      | 1, 0 => z * (recipPoly (2 * m - 1) S1).eval z
      | 1, 1 => (oddPartQuot (Polynomial.X * recipPoly (2 * m - 1) S1)).eval z
      | 1, 2 => assocHGen w s S1 z
      | 2, 0 => z ^ 2 * (recipPoly (2 * m - 2) S2).eval z
      | 2, 1 => (oddPartQuot (Polynomial.X ^ 2 * recipPoly (2 * m - 2) S2)).eval z
      | 2, 2 => assocHGen w s S2 z := by
  unfold phiGen; rfl

/-- Identification `phiGen ... = matrixPhi w s m z` off `Metric.sphere 0 1` when specialized
to `polyS (circleMoment w) s`. -/
theorem phiGen_eq_matrixPhi {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) (s : ℤ) (m : ℕ) {z : ℂ}
    (hz : z ∉ sphere (0 : ℂ) 1) :
    phiGen w s m (polyS (circleMoment w) s (2 * m)) (polyS (circleMoment w) s (2 * m - 1))
      (polyS (circleMoment w) s (2 * m - 2)) z = matrixPhi w s m z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [phiGen_apply, matrixPhi_apply] <;>
    exact assocHGen_eq_assocH hw s _ hz

/-- Generalized normalization matrix `bGen` built from an arbitrary polynomial triple
`(S0, S1, S2)` without dividing by `detE`. -/
noncomputable def bGen (w : ℂ → ℂ) (s : ℤ) (m : ℕ) (S0 S1 S2 : Polynomial ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => S0.eval 0
    | 0, 1 => S0.derivative.eval 0
    | 0, 2 => 0
    | 1, 0 => S1.eval 0
    | 1, 1 => S1.derivative.eval 0
    | 1, 2 => 0
    | 2, 0 => S2.eval 0
    | 2, 1 => S2.derivative.eval 0
    | 2, 2 => -2 * circleSlantedPairingRS w s (Polynomial.X ^ (2 * m - 2)) S2

/-- Definitional formula for `bGen`. -/
theorem bGen_def (w : ℂ → ℂ) (s : ℤ) (m : ℕ) (S0 S1 S2 : Polynomial ℂ) :
    bGen w s m S0 S1 S2 = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => S0.eval 0
      | 0, 1 => S0.derivative.eval 0
      | 0, 2 => 0
      | 1, 0 => S1.eval 0
      | 1, 1 => S1.derivative.eval 0
      | 1, 2 => 0
      | 2, 0 => S2.eval 0
      | 2, 1 => S2.derivative.eval 0
      | 2, 2 => -2 * circleSlantedPairingRS w s (Polynomial.X ^ (2 * m - 2)) S2 := by
  unfold bGen; rfl

/-- Entrywise evaluation of `bGen`. -/
@[simp, grind =] theorem bGen_apply (w : ℂ → ℂ) (s : ℤ) (m : ℕ) (S0 S1 S2 : Polynomial ℂ)
    (i j : Fin 3) :
    bGen w s m S0 S1 S2 i j =
      match i, j with
      | 0, 0 => S0.eval 0
      | 0, 1 => S0.derivative.eval 0
      | 0, 2 => 0
      | 1, 0 => S1.eval 0
      | 1, 1 => S1.derivative.eval 0
      | 1, 2 => 0
      | 2, 0 => S2.eval 0
      | 2, 1 => S2.derivative.eval 0
      | 2, 2 => -2 * circleSlantedPairingRS w s (Polynomial.X ^ (2 * m - 2)) S2 := by
  unfold bGen; rfl

/-- Determinant of `bGen`. -/
theorem bGen_det (w : ℂ → ℂ) (s : ℤ) (m : ℕ) (S0 S1 S2 : Polynomial ℂ) :
    (bGen w s m S0 S1 S2).det =
      -2 * circleSlantedPairingRS w s (Polynomial.X ^ (2 * m - 2)) S2 *
        (S0.eval 0 * S1.derivative.eval 0 - S1.eval 0 * S0.derivative.eval 0) := by
  simp [bGen_def, Matrix.det_fin_three]; ring

/-- Identification `bGen ... = matrixB (circleMoment w) s m` when `detE (circleMoment w) s
(2 * m - 2) ≠ 0`. -/
theorem bGen_eq_matrixB {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) {s : ℤ} {m : ℕ}
    (hE2 : detE (circleMoment w) s (2 * m - 2) ≠ 0) :
    bGen w s m (polyS (circleMoment w) s (2 * m)) (polyS (circleMoment w) s (2 * m - 1))
      (polyS (circleMoment w) s (2 * m - 2)) = matrixB (circleMoment w) s m := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [bGen_apply, matrixB_apply, circleSlantedPairingRS_X_pow_polyS hw hE2 le_rfl]

private lemma poly_eval_eq_sum_range_of_le' {P : Polynomial ℂ} {n : ℕ} (hdeg : P.natDegree ≤ n)
    (z : ℂ) : P.eval z = ∑ j ∈ Finset.range (n + 1), P.coeff j * z ^ j := by
  rw [Polynomial.eval_eq_sum_range]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) fun j _ hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

private lemma isBigO_zpow_poly_cobounded' {P : Polynomial ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hdeg : P.natDegree ≤ 2 * m) :
    (fun z : ℂ ↦ z ^ (-2 * (m : ℤ)) * P.eval z -
        (P.coeff (2 * m) + P.coeff (2 * m - 1) * z⁻¹))
      =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ)) := by
  have hsum : (fun z : ℂ ↦ ∑ j ∈ Finset.range (2 * m - 1),
      P.coeff j * z ^ ((j : ℤ) - 2 * (m : ℤ))) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ)) := by
    have h1 := Asymptotics.IsBigO.sum (s := Finset.range (2 * m - 1))
      fun j hj ↦ isBigO_const_mul_zpow_cobounded' (P.coeff j)
        (a := (j : ℤ) - 2 * (m : ℤ)) (b := (-2 : ℤ))
        (by have := Finset.mem_range.mp hj; omega)
    exact h1.congr' (Eventually.of_forall fun z ↦ Finset.sum_apply z _ _)
      (Eventually.of_forall fun _ ↦ rfl)
  refine hsum.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ne_zero_cobounded'] with z hz0
  rw [poly_eval_eq_sum_range_of_le' hdeg z, show 2 * m + 1 = (2 * m - 1) + 2 by omega,
    Finset.sum_range_succ, Finset.sum_range_succ, show 2 * m - 1 + 1 = 2 * m by omega,
    mul_add, mul_add, Finset.mul_sum]
  have hp : ∀ (k : ℕ) (e : ℤ), e = (k : ℤ) - 2 * (m : ℤ) →
      z ^ (-2 * (m : ℤ)) * (P.coeff k * z ^ k) = P.coeff k * z ^ e := fun k e he ↦ by
    rw [mul_left_comm, ← zpow_natCast z k, ← zpow_add₀ hz0, he]; congr 2; ring
  rw [hp (2 * m) 0 (by omega), zpow_zero, mul_one, hp (2 * m - 1) (-1) (by omega),
    _root_.zpow_neg_one, Finset.sum_congr rfl fun j _ ↦ hp j _ rfl]
  ring

private lemma isBigO_zpow_oddPartQuot_cobounded' {P : Polynomial ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hdeg : P.natDegree ≤ 2 * m) :
    (fun z : ℂ ↦ z ^ (-2 * (m : ℤ) + 2) * (oddPartQuot P).eval z - P.coeff (2 * m - 1))
      =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ)) := by
  have hQdeg : (oddPartQuot P).natDegree ≤ 2 * m - 1 :=
    (natDegree_oddPartQuot_le P).trans (by omega)
  by_cases hm1 : m = 1
  · subst hm1
    have heq : ∀ z : ℂ, z ^ (-2 * ((1 : ℕ) : ℤ) + 2) * (oddPartQuot P).eval z -
        P.coeff (2 * 1 - 1) = 0 := fun z ↦ by
      rw [poly_eval_eq_sum_range_of_le' hQdeg z, Finset.sum_range_succ, Finset.sum_range_one]
      simp [coeff_oddPartQuot]
    simp_rw [heq]; exact Asymptotics.isBigO_zero _ _
  · have hm2 : 2 ≤ m := by omega
    have hsum : (fun z : ℂ ↦ ∑ j ∈ Finset.range (2 * m - 3),
        (oddPartQuot P).coeff j * z ^ ((j : ℤ) - (2 * (m : ℤ) - 2)))
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ)) := by
      have h1 := Asymptotics.IsBigO.sum (s := Finset.range (2 * m - 3))
        fun j hj ↦ isBigO_const_mul_zpow_cobounded' ((oddPartQuot P).coeff j)
          (a := (j : ℤ) - (2 * (m : ℤ) - 2)) (b := (-2 : ℤ))
          (by have := Finset.mem_range.mp hj; omega)
      exact h1.congr' (Eventually.of_forall fun z ↦ Finset.sum_apply z _ _)
        (Eventually.of_forall fun _ ↦ rfl)
    refine hsum.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ne_zero_cobounded'] with z hz0
    rw [poly_eval_eq_sum_range_of_le' hQdeg z, show 2 * m - 1 + 1 = (2 * m - 3) + 3 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      show 2 * m - 3 + 1 = 2 * m - 2 by omega, show 2 * m - 3 + 2 = 2 * m - 1 by omega,
      mul_add, mul_add, mul_add, Finset.mul_sum]
    have hodd1 : (oddPartQuot P).coeff (2 * m - 1) = 0 := by
      rw [coeff_oddPartQuot, ite_eq_right_iff.mpr (fun ⟨k, hk⟩ ↦ by omega)]
    have hev2 : (oddPartQuot P).coeff (2 * m - 2) = P.coeff (2 * m - 1) := by
      rw [coeff_oddPartQuot, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m - 1, by omega⟩ h),
        show 2 * m - 2 + 1 = 2 * m - 1 by omega]
    have hodd3 : (oddPartQuot P).coeff (2 * m - 3) = 0 := by
      rw [coeff_oddPartQuot, ite_eq_right_iff.mpr (fun ⟨k, hk⟩ ↦ by omega)]
    have hp : ∀ (k : ℕ) (e : ℤ), e = (k : ℤ) - (2 * (m : ℤ) - 2) →
        z ^ (-2 * (m : ℤ) + 2) * ((oddPartQuot P).coeff k * z ^ k) =
          (oddPartQuot P).coeff k * z ^ e := fun k e he ↦ by
      rw [mul_left_comm, ← zpow_natCast z k, ← zpow_add₀ hz0, he]; congr 2; ring
    rw [hp (2 * m - 1) 1 (by omega), hp (2 * m - 2) 0 (by omega), hp (2 * m - 3) (-1) (by omega),
      zpow_zero, mul_one, Finset.sum_congr rfl fun j _ ↦ hp j _ rfl, hodd1, hev2, hodd3]
    ring

private lemma genCol0Poly_props {m t : ℕ} (hm : 1 ≤ m) (ht : t ≤ 2) (S : Polynomial ℂ)
    (hS : S.natDegree ≤ 2 * m - t) :
    let P := Polynomial.X ^ t * recipPoly (2 * m - t) S
    P.natDegree ≤ 2 * m ∧ P.coeff (2 * m) = S.eval 0 ∧
      P.coeff (2 * m - 1) = S.derivative.eval 0 := by
  intro P
  have hdeg : P.natDegree ≤ 2 * m := Polynomial.natDegree_mul_le.trans
    ((add_le_add (Polynomial.natDegree_X_pow_le (R := ℂ) (n := t))
      (natDegree_recipPoly_le hS)).trans (by omega))
  have hc0 : P.coeff (2 * m) = S.eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    simp only [P, Polynomial.coeff_X_pow_mul']
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), coeff_recipPoly,
      Polynomial.revAt_le (by omega), show 2 * m - t - (2 * m - t) = 0 by omega]
  have hc1 : P.coeff (2 * m - 1) = S.derivative.eval 0 := by
    simp only [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
      zero_add, Nat.cast_zero, mul_one]
    simp only [P, Polynomial.coeff_X_pow_mul']
    split_ifs with hle
    · rw [coeff_recipPoly, Polynomial.revAt_le (by omega),
        show 2 * m - t - (2 * m - 1 - t) = 1 by omega]
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (hS.trans_lt (by omega))).symm
  exact ⟨hdeg, hc0, hc1⟩

private lemma phiGen_mul_lambda_inv_sub_bGen (w : ℂ → ℂ) (s : ℤ) (m : ℕ) (hm : 1 ≤ m)
    (S0 S1 S2 : Polynomial ℂ) {z : ℂ} (hz : z ≠ 0) :
    let B := bGen w s m S0 S1 S2
    let M := phiGen w s m S0 S1 S2 z * (matrixLambda m z)⁻¹ - (B + z⁻¹ • (B * matrixX1Inf))
    M 0 0 = z ^ (-2 * (m : ℤ)) * (recipPoly (2 * m) S0).eval z -
        (S0.eval 0 + S0.derivative.eval 0 * z⁻¹) ∧
    M 0 1 = z ^ (-2 * (m : ℤ) + 2) * (oddPartQuot (recipPoly (2 * m) S0)).eval z -
        S0.derivative.eval 0 ∧
    M 0 2 = z ^ (4 * (m : ℤ) - 2) * assocHGen w s S0 z ∧
    M 1 0 = z ^ (-2 * (m : ℤ)) * (Polynomial.X * recipPoly (2 * m - 1) S1).eval z -
        (S1.eval 0 + S1.derivative.eval 0 * z⁻¹) ∧
    M 1 1 = z ^ (-2 * (m : ℤ) + 2) *
        (oddPartQuot (Polynomial.X * recipPoly (2 * m - 1) S1)).eval z -
        S1.derivative.eval 0 ∧
    M 1 2 = z ^ (4 * (m : ℤ) - 2) * assocHGen w s S1 z ∧
    M 2 0 = z ^ (-2 * (m : ℤ)) * (Polynomial.X ^ 2 * recipPoly (2 * m - 2) S2).eval z -
        (S2.eval 0 + S2.derivative.eval 0 * z⁻¹) ∧
    M 2 1 = z ^ (-2 * (m : ℤ) + 2) *
        (oddPartQuot (Polynomial.X ^ 2 * recipPoly (2 * m - 2) S2)).eval z -
        S2.derivative.eval 0 ∧
    M 2 2 = z ^ (4 * (m : ℤ) - 2) * (assocHGen w s S2 z -
        (-2 * circleSlantedPairingRS w s (Polynomial.X ^ (2 * m - 2)) S2) *
          z ^ (-2 * ((2 * m - 2 : ℕ) : ℤ) - 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, phiGen_apply,
      matrixLambda_inv m hz, matrixX1Inf_apply, bGen_apply]; ring
  · simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, phiGen_apply,
      matrixLambda_inv m hz, matrixX1Inf_apply, bGen_apply]; ring
  · simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, phiGen_apply,
      matrixLambda_inv m hz, matrixX1Inf_apply, bGen_apply]; ring
  · simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, phiGen_apply,
      matrixLambda_inv m hz, matrixX1Inf_apply, bGen_apply]; ring
  · simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, phiGen_apply,
      matrixLambda_inv m hz, matrixX1Inf_apply, bGen_apply]; ring
  · simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, phiGen_apply,
      matrixLambda_inv m hz, matrixX1Inf_apply, bGen_apply]; ring
  · simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, phiGen_apply,
      matrixLambda_inv m hz, matrixX1Inf_apply, bGen_apply]; ring
  · simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, phiGen_apply,
      matrixLambda_inv m hz, matrixX1Inf_apply, bGen_apply]; ring
  · simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
      Fin.sum_univ_three, phiGen_apply, matrixLambda_inv m hz, Matrix.of_apply,
      matrixX1Inf_apply, bGen_apply, Fin.isValue, Fin.reduceEq, and_false,
      ↓reduceIte, mul_zero, smul_zero, add_zero, zero_add]
    rw [mul_comm (assocHGen w s S2 z) (z ^ (4 * (m : ℤ) - 2)), mul_sub, mul_left_comm,
      ← zpow_add₀ hz, show 4 * (m : ℤ) - 2 + (-2 * ((2 * m - 2 : ℕ) : ℤ) - 2) = 0 by omega,
      zpow_zero, mul_one]

/-- Entrywise `O(z ^ (-2))` large-`z` expansion of `phiGen w s m S0 S1 S2 z *
(matrixLambda m z)⁻¹` around `bGen w s m S0 S1 S2 + z⁻¹ • (bGen w s m S0 S1 S2 * matrixX1Inf)`. -/
theorem phiGen_isBigO_bGen_cobounded {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) {s : ℤ} {m : ℕ}
    (hm : 1 ≤ m) {S0 S1 S2 : Polynomial ℂ} (hS0_deg : S0.natDegree ≤ 2 * m)
    (hS1_deg : S1.natDegree ≤ 2 * m - 1) (hS2_deg : S2.natDegree ≤ 2 * m - 2)
    (hS0_orth : ∀ k < 2 * m, circleSlantedPairingRS w s (Polynomial.X ^ k) S0 = 0)
    (hS1_orth : ∀ k < 2 * m - 1, circleSlantedPairingRS w s (Polynomial.X ^ k) S1 = 0)
    (hS2_orth : ∀ k < 2 * m - 2, circleSlantedPairingRS w s (Polynomial.X ^ k) S2 = 0) :
    let B := bGen w s m S0 S1 S2
    ∀ i j : Fin 3,
      (fun z : ℂ ↦ (phiGen w s m S0 S1 S2 z * (matrixLambda m z)⁻¹ -
        (B + z⁻¹ • (B * matrixX1Inf))) i j) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ)) := by
  intro B i j
  let P0 : Polynomial ℂ := recipPoly (2 * m) S0
  let P1 : Polynomial ℂ := Polynomial.X * recipPoly (2 * m - 1) S1
  let P2 : Polynomial ℂ := Polynomial.X ^ 2 * recipPoly (2 * m - 2) S2
  have hp0 := genCol0Poly_props hm (by omega : 0 ≤ 2) S0 hS0_deg
  have hp1 := genCol0Poly_props hm (by omega : 1 ≤ 2) S1 hS1_deg
  have hp2 := genCol0Poly_props hm (by omega : 2 ≤ 2) S2 hS2_deg
  have hd0 : P0.natDegree ≤ 2 * m ∧ P0.coeff (2 * m) = S0.eval 0 ∧
      P0.coeff (2 * m - 1) = S0.derivative.eval 0 := by simpa [P0] using hp0
  have hd1 : P1.natDegree ≤ 2 * m ∧ P1.coeff (2 * m) = S1.eval 0 ∧
      P1.coeff (2 * m - 1) = S1.derivative.eval 0 := by simpa [P1] using hp1
  have hd2 : P2.natDegree ≤ 2 * m ∧ P2.coeff (2 * m) = S2.eval 0 ∧
      P2.coeff (2 * m - 1) = S2.derivative.eval 0 := by simpa [P2] using hp2
  have hH0 := isBigO_zpow_mul_of_isBigO (assocHGen_isBigO_zpow_cobounded hw hS0_orth)
    (k := 4 * (m : ℤ) - 2) (b := -2) (by omega)
  have hH1 := isBigO_zpow_mul_of_isBigO (assocHGen_isBigO_zpow_cobounded hw hS1_orth)
    (k := 4 * (m : ℤ) - 2) (b := -2) (by omega)
  have hH2 := isBigO_zpow_mul_of_isBigO (assocHGen_isBigO_cobounded hw hS2_orth)
    (k := 4 * (m : ℤ) - 2) (b := -2) (by omega)
  fin_cases i <;> fin_cases j
  · refine (isBigO_zpow_poly_cobounded' hm hd0.1).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ne_zero_cobounded'] with z hz0
    rw [hd0.2.1, hd0.2.2]
    exact (phiGen_mul_lambda_inv_sub_bGen w s m hm S0 S1 S2 hz0).1.symm
  · refine (isBigO_zpow_oddPartQuot_cobounded' hm hd0.1).congr' ?_
      (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ne_zero_cobounded'] with z hz0
    rw [hd0.2.2]
    exact (phiGen_mul_lambda_inv_sub_bGen w s m hm S0 S1 S2 hz0).2.1.symm
  · refine hH0.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ne_zero_cobounded'] with z hz0
    exact (phiGen_mul_lambda_inv_sub_bGen w s m hm S0 S1 S2 hz0).2.2.1.symm
  · refine (isBigO_zpow_poly_cobounded' hm hd1.1).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ne_zero_cobounded'] with z hz0
    rw [hd1.2.1, hd1.2.2]
    exact (phiGen_mul_lambda_inv_sub_bGen w s m hm S0 S1 S2 hz0).2.2.2.1.symm
  · refine (isBigO_zpow_oddPartQuot_cobounded' hm hd1.1).congr' ?_
      (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ne_zero_cobounded'] with z hz0
    rw [hd1.2.2]
    exact (phiGen_mul_lambda_inv_sub_bGen w s m hm S0 S1 S2 hz0).2.2.2.2.1.symm
  · refine hH1.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ne_zero_cobounded'] with z hz0
    exact (phiGen_mul_lambda_inv_sub_bGen w s m hm S0 S1 S2 hz0).2.2.2.2.2.1.symm
  · refine (isBigO_zpow_poly_cobounded' hm hd2.1).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ne_zero_cobounded'] with z hz0
    rw [hd2.2.1, hd2.2.2]
    exact (phiGen_mul_lambda_inv_sub_bGen w s m hm S0 S1 S2 hz0).2.2.2.2.2.2.1.symm
  · refine (isBigO_zpow_oddPartQuot_cobounded' hm hd2.1).congr' ?_
      (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ne_zero_cobounded'] with z hz0
    rw [hd2.2.2]
    exact (phiGen_mul_lambda_inv_sub_bGen w s m hm S0 S1 S2 hz0).2.2.2.2.2.2.2.1.symm
  · refine hH2.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ne_zero_cobounded'] with z hz0
    exact (phiGen_mul_lambda_inv_sub_bGen w s m hm S0 S1 S2 hz0).2.2.2.2.2.2.2.2.symm

/-- Limit `phiGen w s m S0 S1 S2 z * (matrixLambda m z)⁻¹ → bGen w s m S0 S1 S2` as `z → ∞`. -/
theorem phiGen_tendsto_bGen_cobounded {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) {s : ℤ} {m : ℕ}
    (hm : 1 ≤ m) {S0 S1 S2 : Polynomial ℂ} (hS0_deg : S0.natDegree ≤ 2 * m)
    (hS1_deg : S1.natDegree ≤ 2 * m - 1) (hS2_deg : S2.natDegree ≤ 2 * m - 2)
    (hS0_orth : ∀ k < 2 * m, circleSlantedPairingRS w s (Polynomial.X ^ k) S0 = 0)
    (hS1_orth : ∀ k < 2 * m - 1, circleSlantedPairingRS w s (Polynomial.X ^ k) S1 = 0)
    (hS2_orth : ∀ k < 2 * m - 2, circleSlantedPairingRS w s (Polynomial.X ^ k) S2 = 0) :
    ∀ i j : Fin 3,
      Tendsto (fun z : ℂ ↦ (phiGen w s m S0 S1 S2 z * (matrixLambda m z)⁻¹) i j)
        (cobounded ℂ) (nhds (bGen w s m S0 S1 S2 i j)) := by
  intro i j
  let B := bGen w s m S0 S1 S2
  have h1 := tendsto_zero_of_isBigO_zpow' (by norm_num)
    (phiGen_isBigO_bGen_cobounded hw hm hS0_deg hS1_deg hS2_deg hS0_orth hS1_orth hS2_orth i j)
  have h2 : Tendsto (fun z : ℂ ↦ (B + z⁻¹ • (B * matrixX1Inf)) i j) (cobounded ℂ)
      (nhds (B i j)) := by
    have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) (cobounded ℂ) (nhds 0) := by
      simpa only [_root_.zpow_neg_one] using
        tendsto_zpow_neg_cobounded' (by norm_num : (-1 : ℤ) < 0)
    simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      tendsto_const_nhds.add (hinv.mul_const ((B * matrixX1Inf) i j))
  simpa only [B, Matrix.sub_apply, sub_add_cancel, zero_add] using h1.add h2

private noncomputable def phiGenExt (m : ℕ) (S0 S1 S2 : Polynomial ℂ) (H0 H1 H2 : ℂ → ℂ)
    (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => (recipPoly (2 * m) S0).eval z
    | 0, 1 => (oddPartQuot (recipPoly (2 * m) S0)).eval z
    | 0, 2 => H0 z
    | 1, 0 => z * (recipPoly (2 * m - 1) S1).eval z
    | 1, 1 => (oddPartQuot (Polynomial.X * recipPoly (2 * m - 1) S1)).eval z
    | 1, 2 => H1 z
    | 2, 0 => z ^ 2 * (recipPoly (2 * m - 2) S2).eval z
    | 2, 1 => (oddPartQuot (Polynomial.X ^ 2 * recipPoly (2 * m - 2) S2)).eval z
    | 2, 2 => H2 z

/-- Verification that `(bGen ...)⁻¹ * phiGen ...` solves `IsXRHPSolutionCore` whenever `bGen` is
invertible and `(S0, S1, S2)` satisfy the degree bounds and `circleSlantedPairingRS`
orthogonality conditions. -/
theorem phiGen_isXRHPSolutionCore {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    {s : ℤ} {m : ℕ} (hm : 1 ≤ m) {S0 S1 S2 : Polynomial ℂ} (hS0_deg : S0.natDegree ≤ 2 * m)
    (hS1_deg : S1.natDegree ≤ 2 * m - 1) (hS2_deg : S2.natDegree ≤ 2 * m - 2)
    (hS0_orth : ∀ k < 2 * m, circleSlantedPairingRS w s (Polynomial.X ^ k) S0 = 0)
    (hS1_orth : ∀ k < 2 * m - 1, circleSlantedPairingRS w s (Polynomial.X ^ k) S1 = 0)
    (hS2_orth : ∀ k < 2 * m - 2, circleSlantedPairingRS w s (Polynomial.X ^ k) S2 = 0)
    (hB : (bGen w s m S0 S1 S2).det ≠ 0) :
    IsXRHPSolutionCore w m s (fun z ↦ (bGen w s m S0 S1 S2)⁻¹ * phiGen w s m S0 S1 S2 z) := by
  have hw := circleIntegrable_of_holder_sphere' hα hwH
  let B := bGen w s m S0 S1 S2
  let Binv := B⁻¹
  have hI : Binv * B = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB)
  have hPhi_diff : ∀ i j : Fin 3,
      DifferentiableOn ℂ (fun z ↦ phiGen w s m S0 S1 S2 z i j) (sphere (0 : ℂ) 1)ᶜ := by
    intro i j; fin_cases i <;> fin_cases j <;> simp only [phiGen_apply]
    · exact (recipPoly (2 * m) S0).differentiableOn
    · exact (oddPartQuot (recipPoly (2 * m) S0)).differentiableOn
    · exact differentiableOn_assocHGen hw s S0
    · exact differentiable_id.differentiableOn.mul (recipPoly (2 * m - 1) S1).differentiableOn
    · exact (oddPartQuot (Polynomial.X * recipPoly (2 * m - 1) S1)).differentiableOn
    · exact differentiableOn_assocHGen hw s S1
    · exact (differentiable_pow 2).differentiableOn.mul
        (recipPoly (2 * m - 2) S2).differentiableOn
    · exact (oddPartQuot (Polynomial.X ^ 2 * recipPoly (2 * m - 2) S2)).differentiableOn
    · exact differentiableOn_assocHGen hw s S2
  have hcont_ext : ∀ {H0 H1 H2 : ℂ → ℂ} {U : Set ℂ}, ContinuousOn H0 U → ContinuousOn H1 U →
      ContinuousOn H2 U → ContinuousOn (fun z ↦ Binv * phiGenExt m S0 S1 S2 H0 H1 H2 z) U := by
    intro H0 H1 H2 U h0 h1 h2
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    simp_rw [Matrix.mul_apply]
    refine continuousOn_finsetSum Finset.univ fun k _ ↦ continuousOn_const.mul ?_
    fin_cases k <;> fin_cases j <;> simp only [phiGenExt, Matrix.of_apply]
    · exact (recipPoly (2 * m) S0).differentiable.continuous.continuousOn
    · exact (oddPartQuot (recipPoly (2 * m) S0)).differentiable.continuous.continuousOn
    · exact h0
    · exact (continuous_id.mul
        (recipPoly (2 * m - 1) S1).differentiable.continuous).continuousOn
    · exact (oddPartQuot (Polynomial.X * recipPoly (2 * m - 1) S1)).differentiable.continuous
        |>.continuousOn
    · exact h1
    · exact ((continuous_pow 2).mul
        (recipPoly (2 * m - 2) S2).differentiable.continuous).continuousOn
    · exact (oddPartQuot (Polynomial.X ^ 2 * recipPoly (2 * m - 2) S2)).differentiable.continuous
        |>.continuousOn
    · exact h2
  have heq_ext : ∀ {H0 H1 H2 : ℂ → ℂ} {U : Set ℂ},
      Set.EqOn H0 (assocHGen w s S0) U → Set.EqOn H1 (assocHGen w s S1) U →
      Set.EqOn H2 (assocHGen w s S2) U →
      Set.EqOn (fun z ↦ Binv * phiGenExt m S0 S1 S2 H0 H1 H2 z)
        (fun z ↦ Binv * phiGen w s m S0 S1 S2 z) U := by
    intro H0 H1 H2 U h0 h1 h2 z hz
    refine congr_arg (Binv * ·) ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp only [phiGenExt, phiGen_apply, Matrix.of_apply]
    · exact h0 hz
    · exact h1 hz
    · exact h2 hz
  have hjump_row : ∀ (t : ℕ) (S : Polynomial ℂ), t ≤ 2 → S.natDegree ≤ 2 * m - t →
      ∀ {η : ℂ}, η ∈ sphere (0 : ℂ) 1 →
        assocHGenPlus w s S η = (Polynomial.X ^ t * recipPoly (2 * m - t) S).eval η *
          jumpK1 w m s η + (oddPartQuot (Polynomial.X ^ t * recipPoly (2 * m - t) S)).eval η *
          jumpK2 w m s η + assocHGenMinus w s S η := by
    intro t S ht hSdeg η hη
    have hη0 : η ≠ 0 :=
      norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hη]; exact zero_lt_one)
    have hH := assocHGenPlus_sub_assocHGenMinus hα hα1 hwH s S hη
    let F := Polynomial.X ^ t * recipPoly (2 * m - t) S
    have hD := oddPartQuot_eval_eq_sub_div F hη0
    have hrec1 : F.eval η = η ^ (2 * m) * S.eval η⁻¹ := by
      rw [show F = Polynomial.X ^ t * recipPoly (2 * m - t) S from rfl, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, eval_recipPoly_eq_pow_mul_eval_inv hSdeg hη0,
        ← mul_assoc, ← pow_add, show t + (2 * m - t) = 2 * m by omega]
    have hrec2 : F.eval (-η) = η ^ (2 * m) * S.eval (-η)⁻¹ := by
      rw [show F = Polynomial.X ^ t * recipPoly (2 * m - t) S from rfl, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X,
        eval_recipPoly_eq_pow_mul_eval_inv hSdeg (neg_ne_zero.mpr hη0), ← mul_assoc, ← pow_add,
        show t + (2 * m - t) = 2 * m by omega,
        show (-η) ^ (2 * m) = η ^ (2 * m) by rw [pow_mul, neg_sq, ← pow_mul]]
    have hexp1 : η ^ (-s - 2) = η ^ (-2 * (m : ℤ) - s - 2) * η ^ (2 * m) := by
      rw [← zpow_natCast η (2 * m), ← zpow_add₀ hη0]; congr 1; push_cast; ring
    have hexp2 : η ^ (-2 * (m : ℤ) - s - 1) * η⁻¹ = η ^ (-2 * (m : ℤ) - s - 2) := by
      rw [← _root_.zpow_neg_one, ← zpow_add₀ hη0]; congr 1; ring
    have hpows : (-1 : ℂ) ^ (s + 1) = -((-1 : ℂ) ^ s) := by
      rw [zpow_add₀ (by norm_num), zpow_one]; ring
    have hdiff : assocHGenPlus w s S η - assocHGenMinus w s S η =
        F.eval η * jumpK1 w m s η + (oddPartQuot F).eval η * jumpK2 w m s η := by
      rw [hH, hD, jumpK1_def, jumpK2_def, hexp1,
        show (F.eval η - F.eval (-η)) / (2 * η) *
          (2 * (-1 : ℂ) ^ (s + 1) * η ^ (-2 * (m : ℤ) - s - 1) * w (-η)) =
          (F.eval η - F.eval (-η)) * (-1 : ℂ) ^ (s + 1) *
            (η ^ (-2 * (m : ℤ) - s - 1) * η⁻¹) * w (-η) by field_simp [hη0],
        hexp2, hpows, hrec1, hrec2]
      ring
    linear_combination hdiff
  rw [IsXRHPSolutionCore_def]
  refine ⟨hm, fun i j ↦ ?_, ?_, fun i j ↦ ?_⟩
  · have hfun : (fun z ↦ (Binv * phiGen w s m S0 S1 S2 z) i j) =
        fun z ↦ ∑ k : Fin 3, Binv i k * phiGen w s m S0 S1 S2 z k j := by
      ext z; simp [Matrix.mul_apply]
    rw [hfun]
    exact DifferentiableOn.fun_sum fun k _ ↦ (differentiableOn_const _).mul (hPhi_diff k j)
  · refine ⟨fun z ↦ Binv * phiGenExt m S0 S1 S2 (assocHGenPlus w s S0)
        (assocHGenPlus w s S1) (assocHGenPlus w s S2) z,
      fun z ↦ Binv * phiGenExt m S0 S1 S2 (assocHGenMinus w s S0)
        (assocHGenMinus w s S1) (assocHGenMinus w s S2) z,
      hcont_ext (continuousOn_assocHGenPlus hα hα1 hwH s S0)
        (continuousOn_assocHGenPlus hα hα1 hwH s S1)
        (continuousOn_assocHGenPlus hα hα1 hwH s S2),
      heq_ext (eqOn_assocHGenPlus w s S0) (eqOn_assocHGenPlus w s S1)
        (eqOn_assocHGenPlus w s S2),
      hcont_ext (continuousOn_assocHGenMinus hα hα1 hwH s S0)
        (continuousOn_assocHGenMinus hα hα1 hwH s S1)
        (continuousOn_assocHGenMinus hα hα1 hwH s S2),
      heq_ext (eqOn_assocHGenMinus w s S0) (eqOn_assocHGenMinus w s S1)
        (eqOn_assocHGenMinus w s S2),
      fun η hη ↦ ?_⟩
    rw [Matrix.mul_assoc]; refine congr_arg (Binv * ·) ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [phiGenExt, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
        jumpMatrixX_apply]
    · ring
    · ring
    · simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] using
        hjump_row 0 S0 (by omega) hS0_deg hη
    · ring
    · ring
    · simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] using
        hjump_row 1 S1 (by omega) hS1_deg hη
    · ring
    · ring
    · simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] using
        hjump_row 2 S2 (by omega) hS2_deg hη
  · have hPhi_O := phiGen_isBigO_bGen_cobounded hw hm hS0_deg hS1_deg hS2_deg
      hS0_orth hS1_orth hS2_orth
    have hmul : ∀ z : ℂ, (Binv * phiGen w s m S0 S1 S2 z * (matrixLambda m z)⁻¹ -
        (1 + z⁻¹ • matrixX1Inf)) i j =
        ∑ k : Fin 3, Binv i k * (phiGen w s m S0 S1 S2 z * (matrixLambda m z)⁻¹ -
          (B + z⁻¹ • (B * matrixX1Inf))) k j := fun z ↦ by
      have hfactor : Binv * phiGen w s m S0 S1 S2 z * (matrixLambda m z)⁻¹ -
          (1 + z⁻¹ • matrixX1Inf) =
          Binv * (phiGen w s m S0 S1 S2 z * (matrixLambda m z)⁻¹ -
            (B + z⁻¹ • (B * matrixX1Inf))) := by
        rw [Matrix.mul_assoc, mul_sub, mul_add, Matrix.mul_smul, ← Matrix.mul_assoc Binv B, hI,
          Matrix.one_mul]
      rw [hfactor, Matrix.mul_apply]
    have hsum := Asymptotics.IsBigO.sum (s := Finset.univ)
      fun k _ ↦ (hPhi_O k j).const_mul_left (Binv i k)
    refine hsum.congr' (Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    rw [Finset.sum_apply]; exact (hmul z).symm

end GeneralizedMatrices

/-! ### Theorem 6: Kernel Perturbations and Main Converse Theorem -/

section XConverse

private lemma slantedPairingRS_sum_right {R ι : Type*} [CommRing R] (w : ℤ → R) (s : ℤ)
    (t : Finset ι) (f : Polynomial R) (g : ι → Polynomial R) :
    slantedPairingRS w s f (∑ i ∈ t, g i) = ∑ i ∈ t, slantedPairingRS w s f (g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => simp [Finset.sum_insert ha, slantedPairingRS_add_right, ih]

private lemma circleSlantedPairingRS_add_right {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) (s : ℤ)
    (f g₁ g₂ : Polynomial ℂ) :
    circleSlantedPairingRS w s f (g₁ + g₂) =
      circleSlantedPairingRS w s f g₁ + circleSlantedPairingRS w s f g₂ := by
  rw [circleSlantedPairingRS_eq_slantedPairingRS hw,
    circleSlantedPairingRS_eq_slantedPairingRS hw,
    circleSlantedPairingRS_eq_slantedPairingRS hw, slantedPairingRS_add_right]

private lemma circleSlantedPairingRS_smul_right {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (s : ℤ) (c : ℂ) (f g : Polynomial ℂ) :
    circleSlantedPairingRS w s f (c • g) = c * circleSlantedPairingRS w s f g := by
  rw [circleSlantedPairingRS_eq_slantedPairingRS hw,
    circleSlantedPairingRS_eq_slantedPairingRS hw, slantedPairingRS_smul_right]

private lemma exists_nonzero_orth_poly_of_detE_eq_zero {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    {s : ℤ} {n : ℕ} (hE : detE (circleMoment w) s n = 0) :
    ∃ h : Polynomial ℂ, h ≠ 0 ∧ h.natDegree < n ∧
      ∀ k < n, circleSlantedPairingRS w s (Polynomial.X ^ k) h = 0 := by
  have hn : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp only [detE_zero, one_ne_zero] at hE
  have hnu : ¬ IsUnit (momentMatE (circleMoment w) s n)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← detE_def, hE]
    exact not_isUnit_zero
  obtain ⟨v, hv0, hvm⟩ := exists_nonzero_mulVec_of_not_isUnit _ hnu
  let h : Polynomial ℂ := ∑ j : Fin n, v j • Polynomial.X ^ (j : ℕ)
  have hh0 : h ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv0
    intro hh
    have hc : h.coeff (j₀ : ℕ) = 0 := by rw [hh, Polynomial.coeff_zero]
    have hsum : h.coeff (j₀ : ℕ) =
        ∑ j : Fin n, (v j • Polynomial.X ^ (j : ℕ)).coeff (j₀ : ℕ) := by
      dsimp only [h]; simp
    have hc' : h.coeff (j₀ : ℕ) = v j₀ := by
      rw [hsum, Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj
        simp [Polynomial.coeff_X_pow,
          show (j₀ : ℕ) ≠ (j : ℕ) from fun heq ↦ hj (Fin.ext heq.symm)]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    exact hj₀ (hc' ▸ hc)
  have hhdeg : h.natDegree < n := by
    have hle : h.natDegree ≤ n - 1 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      have hsum : h.coeff k = ∑ j : Fin n, (v j • Polynomial.X ^ (j : ℕ)).coeff k := by
        dsimp only [h]; simp
      rw [hsum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj := j.isLt
      rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun hkj ↦ by omega), smul_zero]
    omega
  refine ⟨h, hh0, hhdeg, fun k hk ↦ ?_⟩
  rw [circleSlantedPairingRS_eq_slantedPairingRS hw, slantedPairingRS_sum_right]
  have hrow := congrFun hvm ⟨k, hk⟩
  simpa [Matrix.mulVec, dotProduct, momentMatE_apply, slantedPairingRS_smul_right,
    slantedPairingRS_X_pow, mul_comm] using hrow

private lemma recipPoly_recipPoly_of_natDegree_le {n : ℕ} {q : Polynomial ℂ}
    (hq : q.natDegree ≤ n) : recipPoly n (recipPoly n q) = q := by
  ext k
  by_cases hk : k ≤ n
  · rw [coeff_recipPoly, coeff_recipPoly, Polynomial.revAt_le hk,
      Polynomial.revAt_le (Nat.sub_le n k), Nat.sub_sub_self hk]
  · have hlt : n < k := Nat.lt_of_not_ge hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        ((natDegree_recipPoly_le (natDegree_recipPoly_le hq)).trans_lt hlt),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt hlt)]

private lemma recipPoly_inj_of_natDegree_le {n : ℕ} {P Q : Polynomial ℂ}
    (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ n) (heq : recipPoly n P = recipPoly n Q) :
    P = Q := by
  rw [← recipPoly_recipPoly_of_natDegree_le hP, ← recipPoly_recipPoly_of_natDegree_le hQ, heq]

private lemma eqOn_compl_ball_of_eqOn_compl_closedBall {f : ℂ → ℂ} {P : Polynomial ℂ}
    (hf : ContinuousOn f (ball (0 : ℂ) 1)ᶜ) (heq : EqOn f P.eval (closedBall (0 : ℂ) 1)ᶜ) :
    ∀ ζ ∈ sphere (0 : ℂ) 1, f ζ = P.eval ζ := by
  intro ζ hζ
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  let u : ℕ → ℂ := fun n ↦ ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * ζ
  have hu_mem : ∀ n : ℕ, u n ∈ (closedBall (0 : ℂ) 1)ᶜ := fun n ↦ by
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hnorm : ‖u n‖ = 1 + ((n : ℝ) + 1)⁻¹ := by
      dsimp only [u]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hζ1, mul_one]
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, hnorm]
    linarith
  have hu_lim : Tendsto u atTop (nhds ζ) := by
    have hr : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (nhds (1 : ℝ)) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa only [add_zero] using tendsto_const_nhds.add hinv
    have h1 : Tendsto (fun n : ℕ ↦ ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (nhds (1 : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).congr fun _ ↦ rfl
    simpa only [u, one_mul] using h1.mul_const ζ
  have hf_lim : Tendsto (fun n ↦ f (u n)) atTop (nhds (f ζ)) := by
    have hcw : ContinuousWithinAt f (ball (0 : ℂ) 1)ᶜ ζ :=
      hf ζ (by rw [mem_compl_iff, mem_ball_zero_iff, not_lt, hζ1])
    have hu_in : ∀ n : ℕ, u n ∈ (ball (0 : ℂ) 1)ᶜ := fun n ↦ by
      have h := hu_mem n
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at h
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
      exact h.le
    exact hcw.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
      (Eventually.of_forall hu_in))
  have hp_lim : Tendsto (fun n ↦ P.eval (u n)) atTop (nhds (P.eval ζ)) :=
    P.differentiable.continuous.continuousAt.tendsto.comp hu_lim
  have hfev : (fun n ↦ f (u n)) = fun n ↦ P.eval (u n) := funext fun n ↦ heq (hu_mem n)
  rw [hfev] at hf_lim
  exact tendsto_nhds_unique hf_lim hp_lim

private lemma eq_col_one_at_zero_of_differentiable {f : ℂ → ℂ} {P : Polynomial ℂ}
    (hf : DifferentiableOn ℂ f (sphere (0 : ℂ) 1)ᶜ)
    (heq : ∀ z ∉ sphere (0 : ℂ) 1, z ≠ 0 → f z = P.eval z) : f 0 = P.eval 0 := by
  let u : ℕ → ℂ := fun n ↦ ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)
  have hu_norm : ∀ n : ℕ, ‖u n‖ = ((n : ℝ) + 2)⁻¹ := fun n ↦ by
    dsimp only [u]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hu_lt : ∀ n : ℕ, ‖u n‖ < 1 := fun n ↦ by
    rw [hu_norm, inv_lt_one_iff₀]; right; linarith
  have hu_ne : ∀ n : ℕ, u n ≠ 0 := fun n ↦ by
    rw [← norm_pos_iff, hu_norm]; positivity
  have hu_lim : Tendsto u atTop (nhds (0 : ℂ)) := by
    have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have h0 : Tendsto u atTop (nhds ((0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hr
    simpa only [Complex.ofReal_zero] using h0
  have hcont0 : ContinuousAt f 0 :=
    (hf.continuousOn.continuousAt
      ((isOpen_compl_iff.mpr isClosed_sphere).mem_nhds (by simp)))
  have hf_lim : Tendsto (fun n ↦ f (u n)) atTop (nhds (f 0)) := hcont0.tendsto.comp hu_lim
  have hp_lim : Tendsto (fun n ↦ P.eval (u n)) atTop (nhds (P.eval 0)) :=
    P.differentiable.continuous.continuousAt.tendsto.comp hu_lim
  have hfev : (fun n ↦ f (u n)) = fun n ↦ P.eval (u n) := funext fun n ↦
    heq (u n) (by simp [(hu_lt n).ne]) (hu_ne n)
  rw [hfev] at hf_lim
  exact tendsto_nhds_unique hf_lim hp_lim

private lemma perturb_det_ne_zero (D0 D1 : ℂ) (hD0 : D0 ≠ 0) :
    ∃ ε : ℂ, ε ≠ 0 ∧ D0 + D1 * ε ≠ 0 := by
  by_cases h1 : D0 + D1 * 1 = 0
  · refine ⟨2, by norm_num, fun h2 ↦ hD0 ?_⟩
    linear_combination 2 * h1 - h2
  · exact ⟨1, one_ne_zero, h1⟩

private lemma bGen_det_perturb_exists_ne_zero {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    {s : ℤ} {m : ℕ} {S0 S1 S2 : Polynomial ℂ} (hdet : (bGen w s m S0 S1 S2).det ≠ 0)
    (t : Fin 3) (h : Polynomial ℂ) :
    let S0' : ℂ → Polynomial ℂ := fun ε ↦ if t = 0 then S0 + ε • h else S0
    let S1' : ℂ → Polynomial ℂ := fun ε ↦ if t = 1 then S1 + ε • h else S1
    let S2' : ℂ → Polynomial ℂ := fun ε ↦ if t = 2 then S2 + ε • h else S2
    ∃ ε : ℂ, ε ≠ 0 ∧ (bGen w s m (S0' ε) (S1' ε) (S2' ε)).det ≠ 0 := by
  intro S0' S1' S2'
  let D0 := (bGen w s m S0 S1 S2).det
  fin_cases t
  · let D1 := -2 * circleSlantedPairingRS w s (Polynomial.X ^ (2 * m - 2)) S2 *
      (h.eval 0 * S1.derivative.eval 0 - S1.eval 0 * h.derivative.eval 0)
    obtain ⟨ε, hε0, hε⟩ := perturb_det_ne_zero D0 D1 hdet
    refine ⟨ε, hε0, ?_⟩
    have hS0' : S0' ε = S0 + ε • h := by simp [S0']
    have hS1' : S1' ε = S1 := by simp [S1']
    have hS2' : S2' ε = S2 := by simp [S2']
    have hlin : (bGen w s m (S0' ε) (S1' ε) (S2' ε)).det = D0 + D1 * ε := by
      rw [hS0', hS1', hS2', bGen_det]
      simp only [D0, D1, bGen_det, Polynomial.eval_add, Polynomial.derivative_add,
        Polynomial.smul_eq_C_mul, Polynomial.derivative_C_mul, Polynomial.eval_mul,
        Polynomial.eval_C]
      ring
    rwa [hlin]
  · let D1 := -2 * circleSlantedPairingRS w s (Polynomial.X ^ (2 * m - 2)) S2 *
      (S0.eval 0 * h.derivative.eval 0 - h.eval 0 * S0.derivative.eval 0)
    obtain ⟨ε, hε0, hε⟩ := perturb_det_ne_zero D0 D1 hdet
    refine ⟨ε, hε0, ?_⟩
    have hS0' : S0' ε = S0 := by simp [S0']
    have hS1' : S1' ε = S1 + ε • h := by simp [S1']
    have hS2' : S2' ε = S2 := by simp [S2']
    have hlin : (bGen w s m (S0' ε) (S1' ε) (S2' ε)).det = D0 + D1 * ε := by
      rw [hS0', hS1', hS2', bGen_det]
      simp only [D0, D1, bGen_det, Polynomial.eval_add, Polynomial.derivative_add,
        Polynomial.smul_eq_C_mul, Polynomial.derivative_C_mul, Polynomial.eval_mul,
        Polynomial.eval_C]
      ring
    rwa [hlin]
  · let D1 := -2 * circleSlantedPairingRS w s (Polynomial.X ^ (2 * m - 2)) h *
      (S0.eval 0 * S1.derivative.eval 0 - S1.eval 0 * S0.derivative.eval 0)
    obtain ⟨ε, hε0, hε⟩ := perturb_det_ne_zero D0 D1 hdet
    refine ⟨ε, hε0, ?_⟩
    have hS0' : S0' ε = S0 := by simp [S0']
    have hS1' : S1' ε = S1 := by simp [S1']
    have hS2' : S2' ε = S2 + ε • h := by simp [S2']
    have hlin : (bGen w s m (S0' ε) (S1' ε) (S2' ε)).det = D0 + D1 * ε := by
      rw [hS0', hS1', hS2', bGen_det, circleSlantedPairingRS_add_right hw,
        circleSlantedPairingRS_smul_right hw]
      dsimp only [D0, D1]
      rw [bGen_det]
      ring
    rwa [hlin]

private lemma detE_ne_zero_by_perturb {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    {s : ℤ} {m : ℕ} (hm : 1 ≤ m) {X : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (hX : IsXRHPSolutionCore w m s X) {L : Matrix (Fin 3) (Fin 3) ℂ}
    (hL_uniq : ∀ L' : Matrix (Fin 3) (Fin 3) ℂ, IsRowReconstructionMatrix X m L' → L' = L)
    (hL_det : IsUnit L.det) {S0 S1 S2 : Polynomial ℂ}
    (hS0_deg : S0.natDegree ≤ 2 * m) (hS0_c : S0.coeff (2 * m) = 1)
    (hS1_deg : S1.natDegree ≤ 2 * m - 1) (hS1_c : S1.coeff (2 * m - 1) = 1)
    (hS2_deg : S2.natDegree ≤ 2 * m - 2) (hS2_c : S2.coeff (2 * m - 2) = 1)
    (hS0_orth : ∀ k < 2 * m, circleSlantedPairingRS w s (Polynomial.X ^ k) S0 = 0)
    (hS1_orth : ∀ k < 2 * m - 1, circleSlantedPairingRS w s (Polynomial.X ^ k) S1 = 0)
    (hS2_orth : ∀ k < 2 * m - 2, circleSlantedPairingRS w s (Polynomial.X ^ k) S2 = 0)
    (hLX : ∀ z ∉ sphere (0 : ℂ) 1, L * X z = phiGen w s m S0 S1 S2 z)
    (hLB : L = bGen w s m S0 S1 S2) (t : Fin 3) :
    detE (circleMoment w) s (2 * m - (t : ℕ)) ≠ 0 := by
  have hw := circleIntegrable_of_holder_sphere' hα hwH
  intro hE0
  obtain ⟨h, hh0, hhdeg, hhorth⟩ := exists_nonzero_orth_poly_of_detE_eq_zero hw hE0
  have hBdet : (bGen w s m S0 S1 S2).det ≠ 0 := hLB ▸ hL_det.ne_zero
  let S0' : ℂ → Polynomial ℂ := fun ε ↦ if t = 0 then S0 + ε • h else S0
  let S1' : ℂ → Polynomial ℂ := fun ε ↦ if t = 1 then S1 + ε • h else S1
  let S2' : ℂ → Polynomial ℂ := fun ε ↦ if t = 2 then S2 + ε • h else S2
  obtain ⟨ε, hε0, hB'⟩ := bGen_det_perturb_exists_ne_zero hw hBdet t h
  let B' := bGen w s m (S0' ε) (S1' ε) (S2' ε)
  have hdeg0' : (S0' ε).natDegree ≤ 2 * m := by
    fin_cases t
    · rw [show S0' ε = S0 + ε • h by simp [S0']]
      have hlt : h.natDegree < 2 * m := by simpa using hhdeg
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le hS0_deg ((Polynomial.natDegree_smul_le _ _).trans hlt.le))
    · rw [show S0' ε = S0 by simp [S0']]; exact hS0_deg
    · rw [show S0' ε = S0 by simp [S0']]; exact hS0_deg
  have hdeg1' : (S1' ε).natDegree ≤ 2 * m - 1 := by
    fin_cases t
    · rw [show S1' ε = S1 by simp [S1']]; exact hS1_deg
    · rw [show S1' ε = S1 + ε • h by simp [S1']]
      have hlt : h.natDegree < 2 * m - 1 := by simpa using hhdeg
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le hS1_deg ((Polynomial.natDegree_smul_le _ _).trans hlt.le))
    · rw [show S1' ε = S1 by simp [S1']]; exact hS1_deg
  have hdeg2' : (S2' ε).natDegree ≤ 2 * m - 2 := by
    fin_cases t
    · rw [show S2' ε = S2 by simp [S2']]; exact hS2_deg
    · rw [show S2' ε = S2 by simp [S2']]; exact hS2_deg
    · rw [show S2' ε = S2 + ε • h by simp [S2']]
      have hlt : h.natDegree < 2 * m - 2 := by simpa using hhdeg
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le hS2_deg ((Polynomial.natDegree_smul_le _ _).trans hlt.le))
  have hc0' : (S0' ε).coeff (2 * m) = 1 := by
    fin_cases t
    · rw [show S0' ε = S0 + ε • h by simp [S0'], Polynomial.coeff_add,
        AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hS0_c,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hhdeg), mul_zero, add_zero]
    · rw [show S0' ε = S0 by simp [S0']]; exact hS0_c
    · rw [show S0' ε = S0 by simp [S0']]; exact hS0_c
  have hc1' : (S1' ε).coeff (2 * m - 1) = 1 := by
    fin_cases t
    · rw [show S1' ε = S1 by simp [S1']]; exact hS1_c
    · rw [show S1' ε = S1 + ε • h by simp [S1'], Polynomial.coeff_add,
        AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hS1_c,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hhdeg), mul_zero, add_zero]
    · rw [show S1' ε = S1 by simp [S1']]; exact hS1_c
  have hc2' : (S2' ε).coeff (2 * m - 2) = 1 := by
    fin_cases t
    · rw [show S2' ε = S2 by simp [S2']]; exact hS2_c
    · rw [show S2' ε = S2 by simp [S2']]; exact hS2_c
    · rw [show S2' ε = S2 + ε • h by simp [S2'], Polynomial.coeff_add,
        AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hS2_c,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hhdeg), mul_zero, add_zero]
  have horth0' : ∀ k < 2 * m, circleSlantedPairingRS w s (Polynomial.X ^ k) (S0' ε) = 0 := by
    intro k hk
    fin_cases t
    · rw [show S0' ε = S0 + ε • h by simp [S0'], circleSlantedPairingRS_add_right hw,
        circleSlantedPairingRS_smul_right hw, hS0_orth k hk, hhorth k hk, mul_zero, add_zero]
    · rw [show S0' ε = S0 by simp [S0']]; exact hS0_orth k hk
    · rw [show S0' ε = S0 by simp [S0']]; exact hS0_orth k hk
  have horth1' : ∀ k < 2 * m - 1,
      circleSlantedPairingRS w s (Polynomial.X ^ k) (S1' ε) = 0 := by
    intro k hk
    fin_cases t
    · rw [show S1' ε = S1 by simp [S1']]; exact hS1_orth k hk
    · rw [show S1' ε = S1 + ε • h by simp [S1'], circleSlantedPairingRS_add_right hw,
        circleSlantedPairingRS_smul_right hw, hS1_orth k hk, hhorth k hk, mul_zero, add_zero]
    · rw [show S1' ε = S1 by simp [S1']]; exact hS1_orth k hk
  have horth2' : ∀ k < 2 * m - 2,
      circleSlantedPairingRS w s (Polynomial.X ^ k) (S2' ε) = 0 := by
    intro k hk
    fin_cases t
    · rw [show S2' ε = S2 by simp [S2']]; exact hS2_orth k hk
    · rw [show S2' ε = S2 by simp [S2']]; exact hS2_orth k hk
    · rw [show S2' ε = S2 + ε • h by simp [S2'], circleSlantedPairingRS_add_right hw,
        circleSlantedPairingRS_smul_right hw, hS2_orth k hk, hhorth k hk, mul_zero, add_zero]
  have hcore' := phiGen_isXRHPSolutionCore hα hα1 hwH hm hdeg0' hdeg1' hdeg2'
    horth0' horth1' horth2' hB'
  have huniq := isXRHPSolutionCore_unique hX hcore'
  have hBX' : ∀ z ∉ sphere (0 : ℂ) 1, B' * X z = phiGen w s m (S0' ε) (S1' ε) (S2' ε) z := by
    intro z hz
    dsimp only [B']
    rw [huniq hz, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB'),
      Matrix.one_mul]
  have hrowB' : IsRowReconstructionMatrix X m B' := by
    rw [IsRowReconstructionMatrix_def]
    refine ⟨⟨recipPoly (2 * m) (S0' ε), recipPoly (2 * m - 1) (S1' ε),
        recipPoly (2 * m - 2) (S2' ε), natDegree_recipPoly_le hdeg0', by simp [hc0'],
        natDegree_recipPoly_le hdeg1', by simp [hc1'], natDegree_recipPoly_le hdeg2',
        by simp [hc2'], fun z hz ↦ ?_⟩, ?_, ?_, ?_⟩
    · simp only [hBX' z hz, phiGen_apply, and_self]
    · have h0 := assocHGen_isBigO_zpow_cobounded hw horth0'
      have hexp : (-2 * ((2 * m : ℕ) : ℤ) - 2 : ℤ) = -4 * (m : ℤ) - 2 := by omega
      refine h0.congr' ?_ (Eventually.of_forall fun z ↦ by rw [hexp])
      filter_upwards [eventually_notMem_sphere_cobounded'] with z hz
      rw [hBX' z hz, phiGen_apply]
    · have h1 := assocHGen_isBigO_zpow_cobounded hw horth1'
      have hexp : (-2 * ((2 * m - 1 : ℕ) : ℤ) - 2 : ℤ) = -4 * (m : ℤ) := by omega
      refine h1.congr' ?_ (Eventually.of_forall fun z ↦ by rw [hexp])
      filter_upwards [eventually_notMem_sphere_cobounded'] with z hz
      rw [hBX' z hz, phiGen_apply]
    · have h2 := assocHGen_isBigO_zpow_cobounded hw horth2'
      have hexp : (-2 * ((2 * m - 2 : ℕ) : ℤ) - 2 : ℤ) = -4 * (m : ℤ) + 2 := by omega
      refine h2.congr' ?_ (Eventually.of_forall fun z ↦ by rw [hexp])
      filter_upwards [eventually_notMem_sphere_cobounded'] with z hz
      rw [hBX' z hz, phiGen_apply]
  have hB'_eq : B' = L := hL_uniq B' hrowB'
  have hphi_eq : ∀ z ∉ sphere (0 : ℂ) 1,
      phiGen w s m (S0' ε) (S1' ε) (S2' ε) z = phiGen w s m S0 S1 S2 z := fun z hz ↦ by
    rw [← hBX' z hz, hB'_eq, hLX z hz]
  fin_cases t
  · have hS0_eq : S0' ε = S0 + ε • h := by simp [S0']
    have hpoly : recipPoly (2 * m) (S0 + ε • h) = recipPoly (2 * m) S0 :=
      eq_of_eqOn_compl_sphere fun z hz ↦ by
        have h0 := congrFun (congrFun (hphi_eq z hz) 0) 0
        simpa [hS0_eq, phiGen_apply] using h0
    have hS_eq := recipPoly_inj_of_natDegree_le (hS0_eq ▸ hdeg0') hS0_deg hpoly
    exact hh0 ((smul_eq_zero.mp (add_eq_left.mp hS_eq)).resolve_left hε0)
  · have hS1_eq : S1' ε = S1 + ε • h := by simp [S1']
    have hpoly : Polynomial.X * recipPoly (2 * m - 1) (S1 + ε • h) =
        Polynomial.X * recipPoly (2 * m - 1) S1 :=
      eq_of_eqOn_compl_sphere fun z hz ↦ by
        have h1 := congrFun (congrFun (hphi_eq z hz) 1) 0
        simpa [hS1_eq, phiGen_apply] using h1
    have hS_eq := recipPoly_inj_of_natDegree_le (hS1_eq ▸ hdeg1') hS1_deg
      (mul_left_cancel₀ Polynomial.X_ne_zero hpoly)
    exact hh0 ((smul_eq_zero.mp (add_eq_left.mp hS_eq)).resolve_left hε0)
  · have hS2_eq : S2' ε = S2 + ε • h := by simp [S2']
    have hpoly : Polynomial.X ^ 2 * recipPoly (2 * m - 2) (S2 + ε • h) =
        Polynomial.X ^ 2 * recipPoly (2 * m - 2) S2 :=
      eq_of_eqOn_compl_sphere fun z hz ↦ by
        have h2 := congrFun (congrFun (hphi_eq z hz) 2) 0
        simpa [hS2_eq, phiGen_apply] using h2
    have hS_eq := recipPoly_inj_of_natDegree_le (hS2_eq ▸ hdeg2') hS2_deg
      (mul_left_cancel₀ (pow_ne_zero 2 Polynomial.X_ne_zero) hpoly)
    exact hh0 ((smul_eq_zero.mp (add_eq_left.mp hS_eq)).resolve_left hε0)

/-- Full statement of Theorem 6: solvability of `IsXRHPSolution w m s X`
for an `α`-Hölder weight `w` (`0 < α < 1`) implies nonvanishing of `detE` at `2 * m`,
`2 * m - 1`, and `2 * m - 2`, nonvanishing of `genericWeightDet`, invertibility of
`matrixB (circleMoment w) s m`, and the identifications `matrixB * X = matrixPhi` and
`X = matrixX` on `(Metric.sphere 0 1)ᶜ`. -/
theorem x_converse {w : ℂ → ℂ} {s : ℤ} {m : ℕ} {X : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (hX : IsXRHPSolution w m s X) {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α) :
    detE (circleMoment w) s (2 * m) ≠ 0 ∧
    detE (circleMoment w) s (2 * m - 1) ≠ 0 ∧
    detE (circleMoment w) s (2 * m - 2) ≠ 0 ∧
    genericWeightDet (circleMoment w) s m ≠ 0 ∧
    IsUnit (matrixB (circleMoment w) s m).det ∧
    (∀ z ∉ sphere (0 : ℂ) 1, matrixB (circleMoment w) s m * X z = matrixPhi w s m z) ∧
    (∀ z ∉ sphere (0 : ℂ) 1, X z = matrixX w s m z) := by
  have hw := circleIntegrable_of_holder_sphere' hα hwH
  have hXcore := hX.toCore
  have hXc' := hXcore
  rw [IsXRHPSolutionCore_def] at hXc'
  rcases hXc' with ⟨hm, hdiff, ⟨Xp, Xm, hXp_c, hXp_e, hXm_c, hXm_e, hjump⟩, hO⟩
  obtain ⟨⟨L, hL, hL_uniq⟩, hL_det_fn⟩ := xRowReconstruction_of_isXRHPSolution hX
  have hL_det : IsUnit L.det := hL_det_fn L hL
  have hL_raw := hL
  rw [IsRowReconstructionMatrix_def] at hL_raw
  rcases hL_raw with ⟨⟨q0, q1, q2, hq0_deg, hq0_0, hq1_deg, hq1_0, hq2_deg, hq2_0, hcol0⟩,
    h02, h12, h22⟩
  let qVec : ℕ → Polynomial ℂ := fun t ↦ match t with | 0 => q0 | 1 => q1 | _ => q2
  have hq_deg : ∀ t ≤ 2, (qVec t).natDegree ≤ 2 * m - t := by
    intro t ht
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;>
      [exact hq0_deg; exact hq1_deg; exact hq2_deg]
  have hq_0 : ∀ t ≤ 2, (qVec t).eval 0 = 1 := by
    intro t ht
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;>
      [exact hq0_0; exact hq1_0; exact hq2_0]
  have hLX_col0 : ∀ (t : Fin 3) {z : ℂ}, z ∉ sphere (0 : ℂ) 1 →
      (L * X z) t 0 = (Polynomial.X ^ (t : ℕ) * qVec (t : ℕ)).eval z := fun t z hz ↦ by
    fin_cases t
    · simp [qVec, (hcol0 z hz).1]
    · simp [qVec, (hcol0 z hz).2.1]
    · simp [qVec, (hcol0 z hz).2.2]
  have hLX_col1 : ∀ (t : Fin 3) {z : ℂ}, z ∉ sphere (0 : ℂ) 1 →
      (L * X z) t 1 = (oddPartQuot (Polynomial.X ^ (t : ℕ) * qVec (t : ℕ))).eval z := by
    intro t
    have hnz : ∀ z ∉ sphere (0 : ℂ) 1, z ≠ 0 →
        (L * X z) t 1 = (oddPartQuot (Polynomial.X ^ (t : ℕ) * qVec (t : ℕ))).eval z := by
      intro z hz hz0
      have hneg : -z ∉ sphere (0 : ℂ) 1 := by simpa [mem_sphere_zero_iff_norm] using hz
      have h1 : (L * X z) t 1 = ((L * X z) t 0 - (L * X (-z)) t 0) / (2 * z) := by
        simp only [Matrix.mul_apply, Fin.sum_univ_three,
          isXRHPSolutionCore_col_one_eq hXcore z hz hz0]
        ring
      rw [h1, hLX_col0 t hz, hLX_col0 t hneg,
        ← oddPartQuot_eval_eq_sub_div (Polynomial.X ^ (t : ℕ) * qVec (t : ℕ)) hz0]
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      have hdiffL : DifferentiableOn ℂ (fun w ↦ (L * X w) t 1) (sphere (0 : ℂ) 1)ᶜ := by
        have heq : (fun w ↦ (L * X w) t 1) = fun w ↦ ∑ k : Fin 3, L t k * X w k 1 := by
          ext w; simp [Matrix.mul_apply]
        rw [heq]
        exact DifferentiableOn.fun_sum fun k _ ↦ (differentiableOn_const _).mul (hdiff k 1)
      exact eq_col_one_at_zero_of_differentiable hdiffL hnz
    · exact hnz z hz hz0
  let XpHat : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun z ↦ L * Xp z
  let XmHat : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun z ↦ L * Xm z
  have hXpHat_c : ContinuousOn XpHat (closedBall (0 : ℂ) 1) := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    simp_rw [XpHat, Matrix.mul_apply]
    exact continuousOn_finsetSum Finset.univ fun k _ ↦
      continuousOn_const.mul (continuousOn_pi.mp (continuousOn_pi.mp hXp_c k) j)
  have hXmHat_c : ContinuousOn XmHat (ball (0 : ℂ) 1)ᶜ := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    simp_rw [XmHat, Matrix.mul_apply]
    exact continuousOn_finsetSum Finset.univ fun k _ ↦
      continuousOn_const.mul (continuousOn_pi.mp (continuousOn_pi.mp hXm_c k) j)
  have hXpHat_e : EqOn XpHat (fun z ↦ L * X z) (ball (0 : ℂ) 1) := fun z hz ↦ by
    dsimp only [XpHat]; rw [hXp_e hz]
  have hXmHat_e : EqOn XmHat (fun z ↦ L * X z) (closedBall (0 : ℂ) 1)ᶜ := fun z hz ↦ by
    dsimp only [XmHat]; rw [hXm_e hz]
  have hjumpHat : ∀ ζ ∈ sphere (0 : ℂ) 1, XpHat ζ = XmHat ζ * jumpMatrixX w m s ζ :=
    fun ζ hζ ↦ by dsimp only [XpHat, XmHat]; rw [hjump ζ hζ, Matrix.mul_assoc]
  have hXmHat_col0 : ∀ (t : Fin 3) {ζ : ℂ}, ζ ∈ sphere (0 : ℂ) 1 →
      XmHat ζ t 0 = (Polynomial.X ^ (t : ℕ) * qVec (t : ℕ)).eval ζ := fun t ζ hζ ↦
    eqOn_compl_ball_of_eqOn_compl_closedBall
      (continuousOn_pi.mp (continuousOn_pi.mp hXmHat_c t) 0)
      (fun z hz ↦ by
        dsimp only
        rw [congrFun (congrFun (hXmHat_e hz) t) 0]
        exact hLX_col0 t fun hs ↦
          hz (mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp hs).le))
      ζ hζ
  have hXmHat_col1 : ∀ (t : Fin 3) {ζ : ℂ}, ζ ∈ sphere (0 : ℂ) 1 →
      XmHat ζ t 1 = (oddPartQuot (Polynomial.X ^ (t : ℕ) * qVec (t : ℕ))).eval ζ := fun t ζ hζ ↦
    eqOn_compl_ball_of_eqOn_compl_closedBall
      (continuousOn_pi.mp (continuousOn_pi.mp hXmHat_c t) 1)
      (fun z hz ↦ by
        dsimp only
        rw [congrFun (congrFun (hXmHat_e hz) t) 1]
        exact hLX_col1 t fun hs ↦
          hz (mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp hs).le))
      ζ hζ
  have hjump_col2 : ∀ (t : Fin 3) {ζ : ℂ}, ζ ∈ sphere (0 : ℂ) 1 →
      XpHat ζ t 2 - XmHat ζ t 2 = ζ ^ (-2 * (m : ℤ) - s - 2) *
        ((Polynomial.X ^ (t : ℕ) * qVec (t : ℕ)).eval ζ * w ζ +
          (-1 : ℂ) ^ s * (Polynomial.X ^ (t : ℕ) * qVec (t : ℕ)).eval (-ζ) * w (-ζ)) := by
    intro t ζ hζ
    have hζ0 : ζ ≠ 0 :=
      norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ]; exact zero_lt_one)
    have hcol2 := congrFun (congrFun (hjumpHat ζ hζ) t) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, jumpMatrixX_apply] at hcol2
    rw [hXmHat_col0 t hζ, hXmHat_col1 t hζ] at hcol2
    let F := Polynomial.X ^ (t : ℕ) * qVec (t : ℕ)
    have hD := oddPartQuot_eval_eq_sub_div F hζ0
    have hexp : ζ ^ (-2 * (m : ℤ) - s - 1) * ζ⁻¹ = ζ ^ (-2 * (m : ℤ) - s - 2) := by
      rw [← _root_.zpow_neg_one, ← zpow_add₀ hζ0]; congr 1; ring
    have hpows : (-1 : ℂ) ^ (s + 1) = -((-1 : ℂ) ^ s) := by
      rw [zpow_add₀ (by norm_num), zpow_one]; ring
    have halg : F.eval ζ * jumpK1 w m s ζ + (oddPartQuot F).eval ζ * jumpK2 w m s ζ =
        ζ ^ (-2 * (m : ℤ) - s - 2) * (F.eval ζ * w ζ + (-1 : ℂ) ^ s * F.eval (-ζ) * w (-ζ)) := by
      rw [hD, jumpK1_def, jumpK2_def,
        show (F.eval ζ - F.eval (-ζ)) / (2 * ζ) *
          (2 * (-1 : ℂ) ^ (s + 1) * ζ ^ (-2 * (m : ℤ) - s - 1) * w (-ζ)) =
          (F.eval ζ - F.eval (-ζ)) * (-1 : ℂ) ^ (s + 1) *
            (ζ ^ (-2 * (m : ℤ) - s - 1) * ζ⁻¹) * w (-ζ) by field_simp [hζ0],
        hexp, hpows]
      ring
    have hcol2' : XpHat ζ t 2 - XmHat ζ t 2 =
        F.eval ζ * jumpK1 w m s ζ + (oddPartQuot F).eval ζ * jumpK2 w m s ζ := by
      dsimp only [F]; linear_combination hcol2
    exact hcol2'.trans halg
  have hS_orth : ∀ t : Fin 3,
      let S := recipPoly (2 * m - (t : ℕ)) (qVec (t : ℕ))
      S.Monic ∧ S.natDegree = 2 * m - (t : ℕ) ∧
        ∀ k < 2 * m - (t : ℕ), circleSlantedPairingRS w s (Polynomial.X ^ k) S = 0 := by
    intro t
    have ht2 : (t : ℕ) ≤ 2 := by omega
    refine large_z_gives_S_orthogonality hα hα1 hwH hm ht2 (hq_deg _ ht2) (hq_0 _ ht2)
      (Hfn := fun z ↦ (L * X z) t 2) (Hp := fun z ↦ XpHat z t 2) (Hm := fun z ↦ XmHat z t 2)
      ?_ (continuousOn_pi.mp (continuousOn_pi.mp hXpHat_c t) 2)
      (fun z hz ↦ congrFun (congrFun (hXpHat_e hz) t) 2)
      (continuousOn_pi.mp (continuousOn_pi.mp hXmHat_c t) 2)
      (fun z hz ↦ congrFun (congrFun (hXmHat_e hz) t) 2)
      (fun ζ hζ ↦ hjump_col2 t hζ) ?_
    · have heq : (fun z ↦ (L * X z) t 2) = fun z ↦ ∑ k : Fin 3, L t k * X z k 2 := by
        ext z; simp [Matrix.mul_apply]
      rw [heq]
      exact DifferentiableOn.fun_sum fun k _ ↦ (differentiableOn_const _).mul (hdiff k 2)
    · fin_cases t
      · change (fun z ↦ (L * X z) 0 2) =O[cobounded ℂ] fun z ↦ z ^ (-2 * ((2 * m : ℕ) : ℤ) - 2)
        rw [show (-2 : ℤ) * ((2 * m : ℕ) : ℤ) - 2 = -4 * (m : ℤ) - 2 by push_cast; ring]
        exact h02
      · change (fun z ↦ (L * X z) 1 2) =O[cobounded ℂ]
          fun z ↦ z ^ (-2 * ((2 * m - 1 : ℕ) : ℤ) - 2)
        rw [show (-2 : ℤ) * ((2 * m - 1 : ℕ) : ℤ) - 2 = -4 * (m : ℤ) by
          rw [Nat.cast_sub (by omega)]; push_cast; ring]
        exact h12
      · change (fun z ↦ (L * X z) 2 2) =O[cobounded ℂ]
          fun z ↦ z ^ (-2 * ((2 * m - 2 : ℕ) : ℤ) - 2)
        rw [show (-2 : ℤ) * ((2 * m - 2 : ℕ) : ℤ) - 2 = -4 * (m : ℤ) + 2 by
          rw [Nat.cast_sub (by omega)]; push_cast; ring]
        exact h22
  let S0 := recipPoly (2 * m) q0
  let S1 := recipPoly (2 * m - 1) q1
  let S2 := recipPoly (2 * m - 2) q2
  have hS0 := hS_orth 0
  have hS1 := hS_orth 1
  have hS2 := hS_orth 2
  have hS0_deg_eq : S0.natDegree = 2 * m := by simpa [S0, qVec] using hS0.2.1
  have hS1_deg_eq : S1.natDegree = 2 * m - 1 := by simpa [S1, qVec] using hS1.2.1
  have hS2_deg_eq : S2.natDegree = 2 * m - 2 := by simpa [S2, qVec] using hS2.2.1
  have hS0_c : S0.coeff (2 * m) = 1 := by rw [← hS0_deg_eq]; exact hS0.1.leadingCoeff
  have hS1_c : S1.coeff (2 * m - 1) = 1 := by rw [← hS1_deg_eq]; exact hS1.1.leadingCoeff
  have hS2_c : S2.coeff (2 * m - 2) = 1 := by rw [← hS2_deg_eq]; exact hS2.1.leadingCoeff
  have hrec_id : ∀ t : Fin 3,
      recipPoly (2 * m - (t : ℕ)) (recipPoly (2 * m - (t : ℕ)) (qVec (t : ℕ))) = qVec (t : ℕ) :=
    fun t ↦ recipPoly_recipPoly_of_natDegree_le (hq_deg _ (by omega))
  have hLX_col2 : ∀ (t : Fin 3) {z : ℂ}, z ∉ sphere (0 : ℂ) 1 →
      (L * X z) t 2 = assocHGen w s (recipPoly (2 * m - (t : ℕ)) (qVec (t : ℕ))) z := by
    intro t z hz
    let S := recipPoly (2 * m - (t : ℕ)) (qVec (t : ℕ))
    let D : ℂ → ℂ := fun z' ↦ (L * X z') t 2 - assocHGen w s S z'
    let Dp : ℂ → ℂ := fun z' ↦ XpHat z' t 2 - assocHGenPlus w s S z'
    let Dm : ℂ → ℂ := fun z' ↦ XmHat z' t 2 - assocHGenMinus w s S z'
    have hD_diff : DifferentiableOn ℂ D (sphere (0 : ℂ) 1)ᶜ := by
      have heq : (fun z' ↦ (L * X z') t 2) = fun z' ↦ ∑ k : Fin 3, L t k * X z' k 2 := by
        ext z'; simp [Matrix.mul_apply]
      have hLdiff : DifferentiableOn ℂ (fun z' ↦ (L * X z') t 2) (sphere (0 : ℂ) 1)ᶜ := by
        rw [heq]
        exact DifferentiableOn.fun_sum fun k _ ↦ (differentiableOn_const _).mul (hdiff k 2)
      exact hLdiff.sub (differentiableOn_assocHGen hw s S)
    have hDp_c : ContinuousOn Dp (closedBall (0 : ℂ) 1) :=
      (continuousOn_pi.mp (continuousOn_pi.mp hXpHat_c t) 2).sub
        (continuousOn_assocHGenPlus hα hα1 hwH s S)
    have hDm_c : ContinuousOn Dm (ball (0 : ℂ) 1)ᶜ :=
      (continuousOn_pi.mp (continuousOn_pi.mp hXmHat_c t) 2).sub
        (continuousOn_assocHGenMinus hα hα1 hwH s S)
    have hDp_e : EqOn Dp D (ball (0 : ℂ) 1) := fun z' hz' ↦ by
      simp only [Dp, D, congrFun (congrFun (hXpHat_e hz') t) 2, eqOn_assocHGenPlus w s S hz']
    have hDm_e : EqOn Dm D (closedBall (0 : ℂ) 1)ᶜ := fun z' hz' ↦ by
      simp only [Dm, D, congrFun (congrFun (hXmHat_e hz') t) 2, eqOn_assocHGenMinus w s S hz']
    have hDjump : EqOn Dp Dm (sphere (0 : ℂ) 1) := fun η hη ↦ by
      have hη0 : η ≠ 0 :=
        norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hη]; exact zero_lt_one)
      have hj1 := hjump_col2 t hη
      have hj2 := assocHGenPlus_sub_assocHGenMinus hα hα1 hwH s S hη
      have hF1 : (Polynomial.X ^ (t : ℕ) * qVec (t : ℕ)).eval η = η ^ (2 * m) * S.eval η⁻¹ := by
        rw [← hrec_id t, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          eval_recipPoly_eq_pow_mul_eval_inv (hS_orth t).2.1.le hη0, ← mul_assoc, ← pow_add,
          show (t : ℕ) + (2 * m - (t : ℕ)) = 2 * m by omega]
      have hF2 : (Polynomial.X ^ (t : ℕ) * qVec (t : ℕ)).eval (-η) =
          η ^ (2 * m) * S.eval (-η)⁻¹ := by
        rw [← hrec_id t, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          eval_recipPoly_eq_pow_mul_eval_inv (hS_orth t).2.1.le (neg_ne_zero.mpr hη0),
          ← mul_assoc, ← pow_add, show (t : ℕ) + (2 * m - (t : ℕ)) = 2 * m by omega,
          show (-η) ^ (2 * m) = η ^ (2 * m) by rw [pow_mul, neg_sq, ← pow_mul]]
      have hexp : η ^ (-s - 2) = η ^ (-2 * (m : ℤ) - s - 2) * η ^ (2 * m) := by
        rw [← zpow_natCast η (2 * m), ← zpow_add₀ hη0]; congr 1; push_cast; ring
      have hsub0 : XpHat η t 2 - XmHat η t 2 = assocHGenPlus w s S η - assocHGenMinus w s S η := by
        rw [hj1, hj2, hF1, hF2, hexp]; ring
      dsimp only [Dp, Dm]; linear_combination hsub0
    have hD_inf : Tendsto D (cobounded ℂ) (nhds 0) := by
      have h1 : Tendsto (fun z' ↦ (L * X z') t 2) (cobounded ℂ) (nhds 0) := by
        fin_cases t
        · exact tendsto_zero_of_isBigO_zpow' (by omega) h02
        · exact tendsto_zero_of_isBigO_zpow' (by omega) h12
        · exact tendsto_zero_of_isBigO_zpow' (by omega) h22
      have h2 : Tendsto (assocHGen w s S) (cobounded ℂ) (nhds 0) :=
        tendsto_zero_of_isBigO_zpow' (by omega)
          (assocHGen_isBigO_zpow_cobounded hw (hS_orth t).2.2)
      simpa only [sub_zero] using h1.sub h2
    exact sub_eq_zero.mp (Complex.eq_zero_of_circle_no_jump hD_diff hDp_c hDp_e hDm_c hDm_e
      hDjump hD_inf hz)
  have hLX_phi : ∀ z ∉ sphere (0 : ℂ) 1, L * X z = phiGen w s m S0 S1 S2 z := by
    have h0 : recipPoly (2 * m) S0 = q0 := by simpa [S0, qVec] using hrec_id 0
    have h1 : recipPoly (2 * m - 1) S1 = q1 := by simpa [S1, qVec] using hrec_id 1
    have h2 : recipPoly (2 * m - 2) S2 = q2 := by simpa [S2, qVec] using hrec_id 2
    intro z hz; ext i j
    fin_cases i <;> fin_cases j
    · simpa [phiGen_apply, qVec, h0] using hLX_col0 0 hz
    · simpa [phiGen_apply, qVec, h0] using hLX_col1 0 hz
    · simpa [phiGen_apply, S0, qVec] using hLX_col2 0 hz
    · simpa [phiGen_apply, qVec, h1] using hLX_col0 1 hz
    · simpa [phiGen_apply, qVec, h1] using hLX_col1 1 hz
    · simpa [phiGen_apply, S1, qVec] using hLX_col2 1 hz
    · simpa [phiGen_apply, qVec, h2] using hLX_col0 2 hz
    · simpa [phiGen_apply, qVec, h2] using hLX_col1 2 hz
    · simpa [phiGen_apply, S2, qVec] using hLX_col2 2 hz
  have hLB : L = bGen w s m S0 S1 S2 := by
    have hX_lim : ∀ i j : Fin 3, Tendsto (fun z ↦ (X z * (matrixLambda m z)⁻¹) i j)
        (cobounded ℂ) (nhds ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)) := fun i j ↦ by
      have h1 := tendsto_zero_of_isBigO_zpow' (by norm_num : (-2 : ℤ) < 0) (hO i j)
      have h2 : Tendsto (fun z : ℂ ↦ (1 + z⁻¹ • matrixX1Inf) i j) (cobounded ℂ)
          (nhds ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)) := by
        have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) (cobounded ℂ) (nhds 0) := by
          simpa only [_root_.zpow_neg_one] using
            tendsto_zpow_neg_cobounded' (by norm_num : (-1 : ℤ) < 0)
        simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
          tendsto_const_nhds.add (hinv.mul_const (matrixX1Inf i j))
      simpa only [Matrix.sub_apply, sub_add_cancel, zero_add] using h1.add h2
    have hL_lim : ∀ i j : Fin 3, Tendsto (fun z ↦ (L * X z * (matrixLambda m z)⁻¹) i j)
        (cobounded ℂ) (nhds (L i j)) := fun i j ↦ by
      have hmul : ∀ z, (L * X z * (matrixLambda m z)⁻¹) i j =
          ∑ k : Fin 3, L i k * (X z * (matrixLambda m z)⁻¹) k j := fun z ↦ by
        rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp_rw [hmul]
      have hsum : Tendsto (fun z ↦ ∑ k : Fin 3, L i k * (X z * (matrixLambda m z)⁻¹) k j)
          (cobounded ℂ) (nhds (∑ k : Fin 3, L i k * (1 : Matrix (Fin 3) (Fin 3) ℂ) k j)) :=
        tendsto_finsetSum Finset.univ fun k _ ↦ tendsto_const_nhds.mul (hX_lim k j)
      have hlim : (∑ k : Fin 3, L i k * (1 : Matrix (Fin 3) (Fin 3) ℂ) k j) = L i j := by
        rw [← Matrix.mul_apply, Matrix.mul_one]
      rwa [← hlim]
    have hPhi_lim := phiGen_tendsto_bGen_cobounded hw hm hS0.2.1.le hS1.2.1.le hS2.2.1.le
      hS0.2.2 hS1.2.2 hS2.2.2
    ext i j
    have hcon : (fun z ↦ (L * X z * (matrixLambda m z)⁻¹) i j) =ᶠ[cobounded ℂ]
        (fun z ↦ (phiGen w s m S0 S1 S2 z * (matrixLambda m z)⁻¹) i j) := by
      filter_upwards [eventually_notMem_sphere_cobounded'] with z hz
      rw [hLX_phi z hz]
    exact tendsto_nhds_unique ((hL_lim i j).congr' hcon) (hPhi_lim i j)
  have hE0 : detE (circleMoment w) s (2 * m) ≠ 0 := by
    simpa using detE_ne_zero_by_perturb hα hα1 hwH hm hXcore hL_uniq hL_det
      hS0_deg_eq.le hS0_c hS1_deg_eq.le hS1_c hS2_deg_eq.le hS2_c hS0.2.2 hS1.2.2 hS2.2.2
      hLX_phi hLB 0
  have hE1 : detE (circleMoment w) s (2 * m - 1) ≠ 0 := by
    simpa using detE_ne_zero_by_perturb hα hα1 hwH hm hXcore hL_uniq hL_det
      hS0_deg_eq.le hS0_c hS1_deg_eq.le hS1_c hS2_deg_eq.le hS2_c hS0.2.2 hS1.2.2 hS2.2.2
      hLX_phi hLB 1
  have hE2 : detE (circleMoment w) s (2 * m - 2) ≠ 0 := by
    simpa using detE_ne_zero_by_perturb hα hα1 hwH hm hXcore hL_uniq hL_det
      hS0_deg_eq.le hS0_c hS1_deg_eq.le hS1_c hS2_deg_eq.le hS2_c hS0.2.2 hS1.2.2 hS2.2.2
      hLX_phi hLB 2
  have hS0_eq : S0 = polyS (circleMoment w) s (2 * m) :=
    eq_polyS_of_orth hE0 hS0.1 hS0_deg_eq fun k hk ↦
      (circleSlantedPairingRS_eq_slantedPairingRS hw _ _ _).symm.trans (hS0.2.2 k hk)
  have hS1_eq : S1 = polyS (circleMoment w) s (2 * m - 1) :=
    eq_polyS_of_orth hE1 hS1.1 hS1_deg_eq fun k hk ↦
      (circleSlantedPairingRS_eq_slantedPairingRS hw _ _ _).symm.trans (hS1.2.2 k hk)
  have hS2_eq : S2 = polyS (circleMoment w) s (2 * m - 2) :=
    eq_polyS_of_orth hE2 hS2.1 hS2_deg_eq fun k hk ↦
      (circleSlantedPairingRS_eq_slantedPairingRS hw _ _ _).symm.trans (hS2.2.2 k hk)
  have hB_eq : L = matrixB (circleMoment w) s m := by
    rw [hLB, hS0_eq, hS1_eq, hS2_eq, bGen_eq_matrixB hw hE2]
  have hB_unit : IsUnit (matrixB (circleMoment w) s m).det := hB_eq ▸ hL_det
  have hgen : genericWeightDet (circleMoment w) s m ≠ 0 := by
    have hdet := matrixB_det_eq_genericWeightDet hm hE0 hE1 (w := circleMoment w)
    intro h0
    rw [h0, mul_zero] at hdet
    exact hB_unit.ne_zero hdet
  have hBX : ∀ z ∉ sphere (0 : ℂ) 1, matrixB (circleMoment w) s m * X z = matrixPhi w s m z := by
    intro z hz
    rw [← hB_eq, hLX_phi z hz, hS0_eq, hS1_eq, hS2_eq, phiGen_eq_matrixPhi hw s m hz]
  have hX_eq : ∀ z ∉ sphere (0 : ℂ) 1, X z = matrixX w s m z := by
    intro z hz
    rw [matrixX_def, ← hBX z hz, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hB_unit,
      Matrix.one_mul]
  exact ⟨hE0, hE1, hE2, hgen, hB_unit, hBX, hX_eq⟩

/-- Theorem 6 (nonvanishing of `detE`): `detE (circleMoment w) s (2 * m) ≠ 0`,
`detE (circleMoment w) s (2 * m - 1) ≠ 0`, and `detE (circleMoment w) s (2 * m - 2) ≠ 0`. -/
theorem xConverse_detE_ne_zero {w : ℂ → ℂ} {s : ℤ} {m : ℕ} {X : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (hX : IsXRHPSolution w m s X) {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α) :
    detE (circleMoment w) s (2 * m) ≠ 0 ∧
    detE (circleMoment w) s (2 * m - 1) ≠ 0 ∧
    detE (circleMoment w) s (2 * m - 2) ≠ 0 :=
  let h := x_converse hX hα hα1 hwH
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Theorem 6 (generic condition): `genericWeightDet (circleMoment w) s m ≠ 0`.
-/
theorem xConverse_genericWeightDet_ne_zero {w : ℂ → ℂ} {s : ℤ} {m : ℕ}
    {X : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hX : IsXRHPSolution w m s X) {α H : ℝ} (hα : 0 < α)
    (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α) :
    genericWeightDet (circleMoment w) s m ≠ 0 :=
  (x_converse hX hα hα1 hwH).2.2.2.1

/-- Theorem 6 (invertibility of `matrixB`):
`IsUnit (matrixB (circleMoment w) s m).det`. -/
theorem xConverse_isUnit_matrixB_det {w : ℂ → ℂ} {s : ℤ} {m : ℕ}
    {X : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hX : IsXRHPSolution w m s X) {α H : ℝ} (hα : 0 < α)
    (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α) :
    IsUnit (matrixB (circleMoment w) s m).det :=
  (x_converse hX hα hα1 hwH).2.2.2.2.1

/-- Theorem 6 (matrix reconstruction):
`matrixB (circleMoment w) s m * X z = matrixPhi w s m z` off `Metric.sphere 0 1`. -/
theorem xConverse_matrixB_mul_eq_matrixPhi {w : ℂ → ℂ} {s : ℤ} {m : ℕ}
    {X : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hX : IsXRHPSolution w m s X) {α H : ℝ} (hα : 0 < α)
    (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α) :
    ∀ z ∉ sphere (0 : ℂ) 1, matrixB (circleMoment w) s m * X z = matrixPhi w s m z :=
  (x_converse hX hα hα1 hwH).2.2.2.2.2.1

/-- Theorem 6 (identification with `matrixX`):
`X z = matrixX w s m z` off `Metric.sphere 0 1`. -/
theorem xConverse_eq_matrixX {w : ℂ → ℂ} {s : ℤ} {m : ℕ}
    {X : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hX : IsXRHPSolution w m s X) {α H : ℝ} (hα : 0 < α)
    (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α) :
    ∀ z ∉ sphere (0 : ℂ) 1, X z = matrixX w s m z :=
  (x_converse hX hα hα1 hwH).2.2.2.2.2.2

end XConverse

end Papers.arxiv_2607_00231
