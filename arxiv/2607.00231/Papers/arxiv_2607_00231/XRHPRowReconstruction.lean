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

public import Papers.arxiv_2607_00231.XRHPUniqueness

import PaperLib.Analysis.Complex.CircleCauchyTransform
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Row-Reconstruction Equivalence for the $j-2k$ Riemann--Hilbert Problem

Polynomial extension and Taylor expansion at $z = 0$ for the first column of any
`IsXRHPSolutionCore`, together with the full `1 ↔ 2` row-reconstruction equivalence, row-vector
linear characterizations, and invertibility $\det \boldsymbol{L}_m \neq 0$ (`lemma:X row
reconstruction`), following Gharakhloo and Witte (`arXiv:2607.00231v1`). All results are proved
under standard Lean axioms.

## Main declarations

* `IsRowReconstructionMatrix`, `IsRowReconstructionMatrix_def`: row-reconstruction predicate for
  $\widehat{\boldsymbol{X}}_m = \boldsymbol{L}_m \boldsymbol{X}_m$.
* `isXRHPSolutionCore_col0_eq_polynomial`: entire polynomial extension of degree $\le 2m$ and
  Taylor expansion at $z = 0$ for column $0$ of `X`.
* `xRowReconstruction_iff`: equivalence between the three rank-$3$ nondegeneracy conditions and
  existence/uniqueness of `L` satisfying `IsRowReconstructionMatrix X m L`.
* `xRowReconstruction_char_and_isUnit`, `xRowReconstruction_of_isXRHPSolution`: row-vector
  linear characterizations and invertibility `IsUnit L.det`.

## Source correspondence

* Section 7.2 Lemma 14.
-/

public section

namespace Papers.arxiv_2607_00231

open Asymptotics Bornology Filter Matrix MeasureTheory Metric Set Topology

/-! ### Elementary Helpers for Cobounded Decay, Polynomials, and Rank-3 Matrices -/

section Helpers

private lemma eventually_norm_gt_cobounded'' (R : ℝ) :
    ∀ᶠ z : ℂ in cobounded ℂ, R < ‖z‖ := by
  filter_upwards [isBounded_def.mp
    (isBounded_closedBall : Bornology.IsBounded (closedBall (0 : ℂ) R))] with z hz
  simpa [mem_compl_iff, mem_closedBall_zero_iff, not_le] using hz

private lemma eventually_ne_zero_cobounded'' : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := by
  filter_upwards [eventually_norm_gt_cobounded'' 1] with z hz
  exact norm_pos_iff.mp (zero_lt_one.trans hz)

private lemma eventually_notMem_sphere_cobounded'' :
    ∀ᶠ z : ℂ in cobounded ℂ, z ∉ sphere (0 : ℂ) 1 := by
  filter_upwards [eventually_norm_gt_cobounded'' 1] with z hz
  simp [hz.ne']

private lemma tendsto_zpow_neg_cobounded'' {k : ℤ} (hk : k < 0) :
    Tendsto (fun z : ℂ ↦ z ^ k) (cobounded ℂ) (nhds 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  have hR : 1 ≤ max (1 : ℝ) (N : ℝ) := le_max_left _ _
  filter_upwards [eventually_norm_gt_cobounded'' (max 1 (N : ℝ))] with z hz
  have hz1 : 1 < ‖z‖ := lt_of_le_of_lt hR hz
  rw [dist_zero_right, norm_zpow]
  have hle1 : ‖z‖ ^ k ≤ ‖z‖ ^ (-1 : ℤ) := zpow_le_zpow_right₀ hz1.le (by omega)
  rw [_root_.zpow_neg_one] at hle1
  have hltN : (N : ℝ) < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hz
  have hNpos : (0 : ℝ) < N := lt_trans (inv_pos.mpr hε) hN
  exact hle1.trans_lt ((inv_strictAnti₀ hNpos hltN).trans ((inv_lt_comm₀ hε hNpos).mp hN))

private lemma tendsto_zero_of_isBigO_zpow'' {f : ℂ → ℂ} {k : ℤ} (hk : k < 0)
    (hf : f =O[cobounded ℂ] (fun z : ℂ ↦ z ^ k)) :
    Tendsto f (cobounded ℂ) (nhds 0) := by
  rw [← Asymptotics.isLittleO_one_iff ℂ]
  have hk0 : (fun z : ℂ ↦ z ^ k) =o[cobounded ℂ] (fun _ : ℂ ↦ (1 : ℂ)) := by
    rw [Asymptotics.isLittleO_one_iff]; exact tendsto_zpow_neg_cobounded'' hk
  exact hf.trans_isLittleO hk0

private lemma isBigO_const_mul_zpow_cobounded'' (c : ℂ) {a b : ℤ} (hab : a ≤ b) :
    (fun z : ℂ ↦ c * z ^ a) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ b) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨‖c‖, ?_⟩
  filter_upwards [eventually_norm_gt_cobounded'' 1] with z hz
  rw [norm_mul, norm_zpow, norm_zpow]
  exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hz.le hab) (norm_nonneg c)

private lemma isBigO_zpow_mul_of_isBigO' {f : ℂ → ℂ} {a b k : ℤ}
    (hf : f =O[cobounded ℂ] (fun z ↦ z ^ a)) (hk : k + a ≤ b) :
    (fun z : ℂ ↦ z ^ k * f z) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ b) := by
  have h1 := (Asymptotics.isBigO_refl (fun z : ℂ ↦ z ^ k) (cobounded ℂ)).mul hf
  refine h1.trans ?_
  rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [eventually_norm_gt_cobounded'' 1] with z hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  rw [one_mul, ← zpow_add₀ hz0, norm_zpow, norm_zpow]
  exact zpow_le_zpow_right₀ hz.le hk

private lemma infinite_inv_nat_add_two' :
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

private lemma eq_of_eqOn_compl_sphere' {P Q : Polynomial ℂ}
    (h : ∀ z ∉ sphere (0 : ℂ) 1, P.eval z = Q.eval z) : P = Q := by
  refine Polynomial.eq_of_infinite_eval_eq P Q (infinite_inv_nat_add_two'.mono fun z hz ↦ ?_)
  exact h z (by simp [mem_ball_zero_iff.mp hz.1 |>.ne])

private lemma rank_three_iff_isUnit_transpose' (M : Matrix (Fin 3) (Fin 3) ℂ) :
    M.rank = 3 ↔ IsUnit Mᵀ := by
  rw [show (M.rank = 3) ↔ (M.rank = Fintype.card (Fin 3)) by simp,
    ← Matrix.vecMul_surjective_iff_rank_eq_card, Matrix.vecMul_surjective_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, ← Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]

private lemma exists_nonzero_mulVec_of_not_isUnit' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ¬ IsUnit A) : ∃ δ : Fin n → ℂ, δ ≠ 0 ∧ A.mulVec δ = 0 := by
  have hni : ¬ Function.Injective A.mulVec := by rwa [Matrix.mulVec_injective_iff_isUnit]
  unfold Function.Injective at hni; push Not at hni
  rcases hni with ⟨u, v, huv, hne⟩
  refine ⟨u - v, sub_ne_zero.mpr hne, ?_⟩
  rw [Matrix.mulVec_sub, huv, sub_self]

end Helpers

/-! ### Lemma 14 -/

section RowReconstruction

/-- Row-reconstruction predicate (item 2 of Lemma 14):
`L` transforms the first column of `X` into `(q0, z * q1, z ^ 2 * q2)^T` with `deg q_n ≤ n` and
`q_n(0) = 1`, and yields third-column decay `(O(z^{-4m-2}), O(z^{-4m}), O(z^{-4m+2}))^T`. -/
def IsRowReconstructionMatrix (X : ℂ → Matrix (Fin 3) (Fin 3) ℂ) (m : ℕ)
    (L : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (∃ q0 q1 q2 : Polynomial ℂ,
    q0.natDegree ≤ 2 * m ∧ q0.eval 0 = 1 ∧
    q1.natDegree ≤ 2 * m - 1 ∧ q1.eval 0 = 1 ∧
    q2.natDegree ≤ 2 * m - 2 ∧ q2.eval 0 = 1 ∧
    (∀ z ∉ sphere (0 : ℂ) 1,
      (L * X z) 0 0 = q0.eval z ∧
      (L * X z) 1 0 = z * q1.eval z ∧
      (L * X z) 2 0 = z ^ 2 * q2.eval z)) ∧
  (fun z : ℂ ↦ (L * X z) 0 2) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 * (m : ℤ) - 2)) ∧
  (fun z : ℂ ↦ (L * X z) 1 2) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 * (m : ℤ))) ∧
  (fun z : ℂ ↦ (L * X z) 2 2) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 * (m : ℤ) + 2))

/-- Definitional formula for `IsRowReconstructionMatrix`. -/
theorem IsRowReconstructionMatrix_def (X : ℂ → Matrix (Fin 3) (Fin 3) ℂ) (m : ℕ)
    (L : Matrix (Fin 3) (Fin 3) ℂ) :
    IsRowReconstructionMatrix X m L ↔
      (∃ q0 q1 q2 : Polynomial ℂ,
        q0.natDegree ≤ 2 * m ∧ q0.eval 0 = 1 ∧
        q1.natDegree ≤ 2 * m - 1 ∧ q1.eval 0 = 1 ∧
        q2.natDegree ≤ 2 * m - 2 ∧ q2.eval 0 = 1 ∧
        (∀ z ∉ sphere (0 : ℂ) 1,
          (L * X z) 0 0 = q0.eval z ∧
          (L * X z) 1 0 = z * q1.eval z ∧
          (L * X z) 2 0 = z ^ 2 * q2.eval z)) ∧
      (fun z : ℂ ↦ (L * X z) 0 2) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 * (m : ℤ) - 2)) ∧
      (fun z : ℂ ↦ (L * X z) 1 2) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 * (m : ℤ))) ∧
      (fun z : ℂ ↦ (L * X z) 2 2) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 * (m : ℤ) + 2)) := by
  unfold IsRowReconstructionMatrix; rfl

/-- Polynomial extension and Taylor expansion at `z = 0` for column 0 of any
`IsXRHPSolutionCore`. -/
theorem isXRHPSolutionCore_col0_eq_polynomial {w : ℂ → ℂ} {m : ℕ} {s : ℤ}
    {X : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hX : IsXRHPSolutionCore w m s X) :
    ∃ p : Fin 3 → Polynomial ℂ,
      (∀ i : Fin 3, (p i).natDegree ≤ 2 * m) ∧
      (∀ i : Fin 3, ∀ z ∉ sphere (0 : ℂ) 1, X z i 0 = (p i).eval z) ∧
      (∀ (j : ℕ) (i : Fin 3),
        (p i).coeff j = (Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j (fun z ↦ X z i 0) 0) ∧
      (∀ i : Fin 3,
        let v : ℕ → Fin 3 → ℂ :=
          fun j k ↦ (Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j (fun z ↦ X z k 0) 0
        (fun z : ℂ ↦ X z i 0 - (v 0 i + z * v 1 i + z ^ 2 * v 2 i))
          =O[nhds 0] (fun z : ℂ ↦ z ^ 3)) := by
  have hX' := hX
  rw [IsXRHPSolutionCore_def] at hX'
  rcases hX' with ⟨hm, hdiff, ⟨Xp, Xm, hXp_c, hXp_e, hXm_c, hXm_e, hj⟩, hO⟩
  have hpoly : ∀ i : Fin 3, ∃ p : Polynomial ℂ,
      p.natDegree ≤ 2 * m ∧ ∀ z ∉ sphere (0 : ℂ) 1, X z i 0 = p.eval z := by
    intro i
    have hjump_i : EqOn (fun z ↦ Xp z i 0) (fun z ↦ Xm z i 0) (sphere (0 : ℂ) 1) := by
      intro ζ hζ; dsimp only
      have h0 := congrFun (congrFun (hj ζ hζ) i) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_three, jumpMatrixX_apply] using h0
    obtain ⟨hE_diff, hE_off⟩ := Complex.differentiable_piecewise_sphere
      (hdiff i 0) (continuousOn_pi.mp (continuousOn_pi.mp hXp_c i) 0)
      (fun z hz ↦ congrFun (congrFun (hXp_e hz) i) 0)
      (continuousOn_pi.mp (continuousOn_pi.mp hXm_c i) 0)
      (fun z hz ↦ congrFun (congrFun (hXm_e hz) i) 0) hjump_i
    let E : ℂ → ℂ := fun z ↦ if ‖z‖ ≤ 1 then Xp z i 0 else Xm z i 0
    have hW_O : (fun z : ℂ ↦ (X z * (matrixLambda m z)⁻¹) i 0) =O[cobounded ℂ]
        (fun _ : ℂ ↦ (1 : ℂ)) := by
      have h1 : (fun z : ℂ ↦ (X z * (matrixLambda m z)⁻¹ - (1 + z⁻¹ • matrixX1Inf)) i 0)
          =O[cobounded ℂ] (fun _ : ℂ ↦ (1 : ℂ)) := by
        have hz2 : (fun z : ℂ ↦ z ^ (-2 : ℤ)) =O[cobounded ℂ] (fun _ : ℂ ↦ (1 : ℂ)) := by
          simpa using isBigO_const_mul_zpow_cobounded'' 1 (by norm_num : (-2 : ℤ) ≤ 0)
        exact (hO i 0).trans hz2
      have h2 : (fun z : ℂ ↦ (1 + z⁻¹ • matrixX1Inf) i 0) =O[cobounded ℂ]
          (fun _ : ℂ ↦ (1 : ℂ)) := by
        rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
        filter_upwards [eventually_norm_gt_cobounded'' 1] with z hz
        have hinv : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz.le
        fin_cases i <;> simp [Matrix.add_apply, Matrix.smul_apply, hinv]
      simpa only [Matrix.sub_apply, sub_add_cancel] using h1.add h2
    have hE_O : E =O[cobounded ℂ] (· ^ (2 * m)) := by
      have hmul := hW_O.mul (Asymptotics.isBigO_refl (fun z : ℂ ↦ z ^ (2 * m)) (cobounded ℂ))
      refine hmul.congr' ?_ (Eventually.of_forall fun _ ↦ one_mul _)
      filter_upwards [eventually_ne_zero_cobounded'', eventually_notMem_sphere_cobounded'']
        with z hz0 hzs
      have hinv : (X z * (matrixLambda m z)⁻¹) i 0 * z ^ (2 * m) = X z i 0 := by
        simp only [Matrix.mul_apply, Fin.sum_univ_three, matrixLambda_inv m hz0, Matrix.of_apply,
          mul_zero, add_zero]
        rw [mul_assoc, ← zpow_natCast z (2 * m), ← zpow_add₀ hz0,
          show -2 * (m : ℤ) + ((2 * m : ℕ) : ℤ) = 0 by push_cast; ring, zpow_zero, mul_one]
      exact hinv.trans (hE_off hzs).symm
    obtain ⟨p, hpdeg, hpeval⟩ := hE_diff.exists_eq_polynomial_eval_of_isBigO_pow hE_O
    exact ⟨p, hpdeg, fun z hz ↦ (hE_off hz).symm.trans (by rw [hpeval])⟩
  choose p hpdeg hpeval using hpoly
  have hcoeff : ∀ (j : ℕ) (i : Fin 3),
      (p i).coeff j = (Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j (fun z ↦ X z i 0) 0 := by
    intro j i
    have hev : (fun z ↦ X z i 0) =ᶠ[nhds 0] (p i).eval := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
      exact hpeval i z (by simp [mem_ball_zero_iff.mp hz |>.ne])
    rw [hev.iteratedDeriv_eq j, Polynomial.iteratedDeriv_eval_zero]
    have hfac : (Nat.factorial j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hfac]
  refine ⟨p, hpdeg, hpeval, hcoeff, fun i ↦ ?_⟩
  intro v
  have hvn : ∀ j, v j i = (p i).coeff j := fun j ↦ (hcoeff j i).symm
  have hev : (fun z : ℂ ↦ X z i 0 - (v 0 i + z * v 1 i + z ^ 2 * v 2 i)) =ᶠ[nhds 0]
      (fun z : ℂ ↦ z ^ 3 * (p i).divX.divX.divX.eval z) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
    rw [hpeval i z (by simp [mem_ball_zero_iff.mp hz |>.ne]), hvn 0, hvn 1, hvn 2]
    have h1 := congrArg (Polynomial.eval z) (Polynomial.X_mul_divX_add (p i))
    have h2 := congrArg (Polynomial.eval z) (Polynomial.X_mul_divX_add (p i).divX)
    have h3 := congrArg (Polynomial.eval z) (Polynomial.X_mul_divX_add (p i).divX.divX)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.coeff_divX] at h1 h2 h3
    linear_combination -h1 - z * h2 - z ^ 2 * h3
  have hbd : (fun z : ℂ ↦ z ^ 3 * (p i).divX.divX.divX.eval z) =O[nhds 0] (fun z : ℂ ↦ z ^ 3) := by
    have h1 : (fun z : ℂ ↦ (p i).divX.divX.divX.eval z) =O[nhds 0] (fun _ : ℂ ↦ (1 : ℂ)) := by
      let q := (p i).divX.divX.divX
      have ht : Tendsto (fun z : ℂ ↦ q.eval z) (nhds 0) (nhds (q.eval 0)) :=
        q.differentiable.continuous.continuousAt.tendsto
      rw [Asymptotics.isBigO_iff]
      refine ⟨‖q.eval 0‖ + 1, ?_⟩
      filter_upwards [Metric.tendsto_nhds.mp ht 1 zero_lt_one] with z hz
      rw [dist_eq_norm] at hz
      have htri : ‖q.eval z‖ ≤ ‖q.eval 0‖ + ‖q.eval z - q.eval 0‖ := by
        have h := norm_add_le (q.eval 0) (q.eval z - q.eval 0)
        simpa only [add_sub_cancel] using h
      rw [norm_one, mul_one]
      linarith
    simpa only [mul_one] using
      (Asymptotics.isBigO_refl (fun z : ℂ ↦ z ^ 3) (nhds (0 : ℂ))).mul h1
  exact hbd.congr' hev.symm (Eventually.of_forall fun _ ↦ rfl)

private lemma row_eqns_from_mulVec_single (M : Matrix (Fin 3) (Fin 3) ℂ) (ℓ v : Fin 3 → ℂ) :
    Mᵀ.mulVec ℓ = v ↔ ℓ ⬝ᵥ (fun i ↦ M i 0) = v 0 ∧
      ℓ ⬝ᵥ (fun i ↦ M i 1) = v 1 ∧ ℓ ⬝ᵥ (fun i ↦ M i 2) = v 2 := by
  have hrow : ∀ j : Fin 3, (Mᵀ.mulVec ℓ) j = ℓ ⬝ᵥ (fun i ↦ M i j) := fun j ↦ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [hrow 0] using congrFun h 0
    · simpa [hrow 1] using congrFun h 1
    · simpa [hrow 2] using congrFun h 2
  · rintro ⟨h0, h1, h2⟩
    ext j; fin_cases j <;> simp [hrow, h0, h1, h2]

private lemma row_eqns_from_mulVec (M0 M1 M2 : Matrix (Fin 3) (Fin 3) ℂ)
    (ℓ0 ℓ1 ℓ2 : Fin 3 → ℂ) :
    (M0ᵀ.mulVec ℓ0 = ![1, 0, 0] ↔ ℓ0 ⬝ᵥ (fun i ↦ M0 i 0) = 1 ∧
      ℓ0 ⬝ᵥ (fun i ↦ M0 i 1) = 0 ∧ ℓ0 ⬝ᵥ (fun i ↦ M0 i 2) = 0) ∧
    (M1ᵀ.mulVec ℓ1 = ![0, 1, 0] ↔ ℓ1 ⬝ᵥ (fun i ↦ M1 i 0) = 0 ∧
      ℓ1 ⬝ᵥ (fun i ↦ M1 i 1) = 1 ∧ ℓ1 ⬝ᵥ (fun i ↦ M1 i 2) = 0) ∧
    (M2ᵀ.mulVec ℓ2 = ![0, 0, 1] ↔ ℓ2 ⬝ᵥ (fun i ↦ M2 i 0) = 0 ∧
      ℓ2 ⬝ᵥ (fun i ↦ M2 i 1) = 0 ∧ ℓ2 ⬝ᵥ (fun i ↦ M2 i 2) = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using row_eqns_from_mulVec_single M0 ℓ0 ![1, 0, 0]
  · simpa using row_eqns_from_mulVec_single M1 ℓ1 ![0, 1, 0]
  · simpa using row_eqns_from_mulVec_single M2 ℓ2 ![0, 0, 1]

private lemma eq_zero_of_const_add_mul_zpow_neg_two_cobounded {a b : ℂ}
    (h : (fun z : ℂ ↦ a + b * z ^ (-2 : ℤ)) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 : ℤ))) :
    a = 0 ∧ b = 0 := by
  have hb_lim : Tendsto (fun z : ℂ ↦ b * z ^ (-2 : ℤ)) (cobounded ℂ) (nhds 0) :=
    tendsto_zero_of_isBigO_zpow'' (by norm_num) (isBigO_const_mul_zpow_cobounded'' b le_rfl)
  have hab_lim : Tendsto (fun z : ℂ ↦ a + b * z ^ (-2 : ℤ)) (cobounded ℂ) (nhds 0) :=
    tendsto_zero_of_isBigO_zpow'' (by norm_num) h
  have ha_lim : Tendsto (fun _ : ℂ ↦ a) (cobounded ℂ) (nhds 0) := by
    simpa only [add_sub_cancel_right, sub_zero] using hab_lim.sub hb_lim
  have ha : a = 0 := tendsto_const_nhds_iff.mp ha_lim
  subst ha
  refine ⟨rfl, ?_⟩
  have hmul := isBigO_zpow_mul_of_isBigO' (k := 2) (b := -2) h (by omega)
  have hb_O : (fun _ : ℂ ↦ b) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ)) := by
    refine hmul.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ne_zero_cobounded''] with z hz0
    rw [zero_add, ← mul_assoc, mul_comm (z ^ (2 : ℤ)) b, mul_assoc, ← zpow_add₀ hz0,
      show (2 : ℤ) + (-2 : ℤ) = 0 by ring, zpow_zero, mul_one]
  exact tendsto_const_nhds_iff.mp (tendsto_zero_of_isBigO_zpow'' (by norm_num) hb_O)

private lemma eq_zero_of_const_add_mul_zpow_neg_two_deg2 {a b : ℂ}
    (h : (fun z : ℂ ↦ a + b * z ^ (-2 : ℤ)) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ))) :
    a = 0 := by
  have hb_lim : Tendsto (fun z : ℂ ↦ b * z ^ (-2 : ℤ)) (cobounded ℂ) (nhds 0) :=
    tendsto_zero_of_isBigO_zpow'' (by norm_num) (isBigO_const_mul_zpow_cobounded'' b le_rfl)
  have hab_lim : Tendsto (fun z : ℂ ↦ a + b * z ^ (-2 : ℤ)) (cobounded ℂ) (nhds 0) :=
    tendsto_zero_of_isBigO_zpow'' (by norm_num) h
  exact tendsto_const_nhds_iff.mp
    (by simpa only [add_sub_cancel_right, sub_zero] using hab_lim.sub hb_lim)

private lemma row_third_col_asymptotic {m : ℕ} {X : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    {φ : Fin 3 → ℂ}
    (hφ : ∀ i : Fin 3,
      (fun z : ℂ ↦ z ^ (4 * (m : ℤ) - 2) * X z i 2 -
        (if i = 2 then (1 : ℂ) else 0) - φ i * z ^ (-2 : ℤ))
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 : ℤ)))
    (L : Matrix (Fin 3) (Fin 3) ℂ) (r : Fin 3) :
    let e3 : Fin 3 → ℂ := fun i ↦ if i = 2 then 1 else 0
    (fun z : ℂ ↦ z ^ (4 * (m : ℤ) - 2) * (L * X z) r 2 -
      (L r ⬝ᵥ e3 + (L r ⬝ᵥ φ) * z ^ (-2 : ℤ))) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 : ℤ)) := by
  intro e3
  have ht : ∀ i : Fin 3, (fun z : ℂ ↦ L r i * (z ^ (4 * (m : ℤ) - 2) * X z i 2 -
      e3 i - φ i * z ^ (-2 : ℤ))) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 : ℤ)) := fun i ↦
    (hφ i).const_mul_left (L r i)
  refine ((ht 0).add ((ht 1).add (ht 2))).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  refine Eventually.of_forall fun z ↦ ?_
  simp only [Matrix.mul_apply, dotProduct, Fin.sum_univ_three, e3]
  ring

private lemma divX_natDegree_le {p : Polynomial ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hp : p.natDegree ≤ n) : p.divX.natDegree ≤ n - 1 :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [Polynomial.coeff_divX]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma isRowReconstructionMatrix_iff_row_eqns {w : ℂ → ℂ} {m : ℕ} {s : ℤ}
    {X : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hX : IsXRHPSolutionCore w m s X) {φ : Fin 3 → ℂ}
    (hφ : ∀ i : Fin 3,
      (fun z : ℂ ↦ z ^ (4 * (m : ℤ) - 2) * X z i 2 -
        (if i = 2 then (1 : ℂ) else 0) - φ i * z ^ (-2 : ℤ))
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 : ℤ)))
    (L : Matrix (Fin 3) (Fin 3) ℂ) :
    let v : ℕ → Fin 3 → ℂ :=
      fun j i ↦ (Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j (fun z ↦ X z i 0) 0
    let e3 : Fin 3 → ℂ := fun i ↦ if i = 2 then 1 else 0
    let cols : (Fin 3 → ℂ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ :=
      fun c0 c1 c2 ↦ Matrix.of fun i j ↦ match j with | 0 => c0 i | 1 => c1 i | 2 => c2 i
    IsRowReconstructionMatrix X m L ↔
      (cols (v 0) e3 φ)ᵀ.mulVec (L 0) = ![1, 0, 0] ∧
      (cols (v 0) (v 1) e3)ᵀ.mulVec (L 1) = ![0, 1, 0] ∧
      (cols (v 0) (v 1) (v 2))ᵀ.mulVec (L 2) = ![0, 0, 1] := by
  intro v e3 cols
  have hm : 1 ≤ m := by
    have hX' := hX; rw [IsXRHPSolutionCore_def] at hX'; exact hX'.1
  obtain ⟨p, hpdeg, hpeval, hcoeff, _⟩ := isXRHPSolutionCore_col0_eq_polynomial hX
  let Q : Fin 3 → Polynomial ℂ := fun r ↦ ∑ i : Fin 3, Polynomial.C (L r i) * p i
  have hQ_deg : ∀ r : Fin 3, (Q r).natDegree ≤ 2 * m := fun r ↦
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans (hpdeg i)
  have hQ_eval : ∀ (r : Fin 3) {z : ℂ}, z ∉ sphere (0 : ℂ) 1 →
      (L * X z) r 0 = (Q r).eval z := fun r z hz ↦ by
    simp only [Q, Fin.sum_univ_three, Matrix.mul_apply, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, hpeval _ z hz]
  have hQ_coeff : ∀ (r : Fin 3) (j : ℕ), (Q r).coeff j = L r ⬝ᵥ v j := fun r j ↦ by
    simp only [Q, Fin.sum_univ_three, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      dotProduct, hcoeff j _, v]
  have hcols0 := row_eqns_from_mulVec (cols (v 0) e3 φ) (cols (v 0) (v 1) e3)
    (cols (v 0) (v 1) (v 2)) (L 0) (L 1) (L 2)
  have hcols : (cols (v 0) e3 φ)ᵀ.mulVec (L 0) = ![1, 0, 0] ∧
      (cols (v 0) (v 1) e3)ᵀ.mulVec (L 1) = ![0, 1, 0] ∧
      (cols (v 0) (v 1) (v 2))ᵀ.mulVec (L 2) = ![0, 0, 1] ↔
      (L 0 ⬝ᵥ v 0 = 1 ∧ L 0 ⬝ᵥ e3 = 0 ∧ L 0 ⬝ᵥ φ = 0) ∧
      (L 1 ⬝ᵥ v 0 = 0 ∧ L 1 ⬝ᵥ v 1 = 1 ∧ L 1 ⬝ᵥ e3 = 0) ∧
      (L 2 ⬝ᵥ v 0 = 0 ∧ L 2 ⬝ᵥ v 1 = 0 ∧ L 2 ⬝ᵥ v 2 = 1) := by
    simpa [cols, Matrix.of_apply] using
      and_congr hcols0.1 (and_congr hcols0.2.1 hcols0.2.2)
  rw [IsRowReconstructionMatrix_def, hcols]
  constructor
  · rintro ⟨⟨q0, q1, q2, _, hq0_0, _, hq1_0, _, hq2_0, hcol0⟩, h02, h12, _⟩
    have hQ0 : Q 0 = q0 := eq_of_eqOn_compl_sphere' fun z hz ↦ by
      rw [← hQ_eval 0 hz, (hcol0 z hz).1]
    have hQ1 : Q 1 = Polynomial.X * q1 := eq_of_eqOn_compl_sphere' fun z hz ↦ by
      rw [← hQ_eval 1 hz, (hcol0 z hz).2.1, Polynomial.eval_mul, Polynomial.eval_X]
    have hQ2 : Q 2 = Polynomial.X ^ 2 * q2 := eq_of_eqOn_compl_sphere' fun z hz ↦ by
      rw [← hQ_eval 2 hz, (hcol0 z hz).2.2, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X]
    have h0v : L 0 ⬝ᵥ v 0 = 1 := by
      rw [← hQ_coeff 0 0, hQ0, Polynomial.coeff_zero_eq_eval_zero, hq0_0]
    have h1v0 : L 1 ⬝ᵥ v 0 = 0 := by rw [← hQ_coeff 1 0, hQ1, Polynomial.coeff_X_mul_zero]
    have h1v1 : L 1 ⬝ᵥ v 1 = 1 := by
      rw [← hQ_coeff 1 1, hQ1, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero, hq1_0]
    have h2v0 : L 2 ⬝ᵥ v 0 = 0 := by
      rw [← hQ_coeff 2 0, hQ2, Polynomial.coeff_X_pow_mul']
      simp
    have h2v1 : L 2 ⬝ᵥ v 1 = 0 := by
      rw [← hQ_coeff 2 1, hQ2, Polynomial.coeff_X_pow_mul']
      simp
    have h2v2 : L 2 ⬝ᵥ v 2 = 1 := by
      rw [← hQ_coeff 2 2, hQ2, Polynomial.coeff_X_pow_mul']
      simp [Polynomial.coeff_zero_eq_eval_zero, hq2_0]
    have h03 : L 0 ⬝ᵥ e3 = 0 ∧ L 0 ⬝ᵥ φ = 0 := by
      have hm0 := isBigO_zpow_mul_of_isBigO' h02 (k := 4 * (m : ℤ) - 2) (b := -4) (by omega)
      have ha0 := row_third_col_asymptotic hφ L 0
      have hsub : (fun z : ℂ ↦ L 0 ⬝ᵥ e3 + (L 0 ⬝ᵥ φ) * z ^ (-2 : ℤ))
          =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 : ℤ)) :=
        (hm0.sub ha0).congr' (Eventually.of_forall fun z ↦ by dsimp only [e3]; ring)
          (Eventually.of_forall fun _ ↦ rfl)
      exact eq_zero_of_const_add_mul_zpow_neg_two_cobounded hsub
    have h13 : L 1 ⬝ᵥ e3 = 0 := by
      have hm1 := isBigO_zpow_mul_of_isBigO' h12 (k := 4 * (m : ℤ) - 2) (b := -2) (by omega)
      have ha1 := (row_third_col_asymptotic hφ L 1).trans
        ((isBigO_const_mul_zpow_cobounded'' 1 (by norm_num : (-4 : ℤ) ≤ -2)).congr'
          (Eventually.of_forall fun z ↦ one_mul _) (Eventually.of_forall fun _ ↦ rfl))
      have hsub : (fun z : ℂ ↦ L 1 ⬝ᵥ e3 + (L 1 ⬝ᵥ φ) * z ^ (-2 : ℤ))
          =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ)) :=
        (hm1.sub ha1).congr' (Eventually.of_forall fun z ↦ by dsimp only [e3]; ring)
          (Eventually.of_forall fun _ ↦ rfl)
      exact eq_zero_of_const_add_mul_zpow_neg_two_deg2 hsub
    exact ⟨⟨h0v, h03.1, h03.2⟩, ⟨h1v0, h1v1, h13⟩, ⟨h2v0, h2v1, h2v2⟩⟩
  · rintro ⟨⟨h0v, h0e, h0φ⟩, ⟨h1v0, h1v1, h1e⟩, ⟨h2v0, h2v1, h2v2⟩⟩
    have hQ1_eq : Q 1 = Polynomial.X * (Q 1).divX := by
      have hc0 : (Q 1).coeff 0 = 0 := by rw [hQ_coeff 1 0, h1v0]
      have hx := Polynomial.X_mul_divX_add (Q 1)
      rw [hc0, map_zero, add_zero] at hx
      exact hx.symm
    have hQ2_eq : Q 2 = Polynomial.X ^ 2 * (Q 2).divX.divX := by
      have hc0 : (Q 2).coeff 0 = 0 := by rw [hQ_coeff 2 0, h2v0]
      have hc1 : (Q 2).divX.coeff 0 = 0 := by
        rw [Polynomial.coeff_divX, zero_add, hQ_coeff 2 1, h2v1]
      have hx1 := Polynomial.X_mul_divX_add (Q 2)
      rw [hc0, map_zero, add_zero] at hx1
      have hx2 := Polynomial.X_mul_divX_add (Q 2).divX
      rw [hc1, map_zero, add_zero] at hx2
      calc Q 2 = Polynomial.X * (Q 2).divX := hx1.symm
        _ = Polynomial.X * (Polynomial.X * (Q 2).divX.divX) := by rw [hx2]
        _ = Polynomial.X ^ 2 * (Q 2).divX.divX := by ring
    refine ⟨⟨Q 0, (Q 1).divX, (Q 2).divX.divX, hQ_deg 0, ?_,
        divX_natDegree_le (n := 2 * m) (by omega) (hQ_deg 1), ?_,
        divX_natDegree_le (n := 2 * m - 1) (by omega)
          (divX_natDegree_le (n := 2 * m) (by omega) (hQ_deg 2)), ?_,
        fun z hz ↦ ?_⟩, ?_, ?_, ?_⟩
    · rw [← Polynomial.coeff_zero_eq_eval_zero, hQ_coeff 0 0, h0v]
    · rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX, zero_add,
        hQ_coeff 1 1, h1v1]
    · rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX, Polynomial.coeff_divX,
        hQ_coeff 2 2, h2v2]
    · refine ⟨hQ_eval 0 hz, ?_, ?_⟩
      · conv_lhs => rw [hQ_eval 1 hz, hQ1_eq, Polynomial.eval_mul, Polynomial.eval_X]
      · conv_lhs =>
          rw [hQ_eval 2 hz, hQ2_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    · have ha0 := row_third_col_asymptotic hφ L 0
      have hmul : (fun z : ℂ ↦ z ^ (4 * (m : ℤ) - 2) * (L * X z) 0 2)
          =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 : ℤ)) :=
        ha0.congr' (Eventually.of_forall fun z ↦ by
          dsimp only [e3]; rw [h0e, h0φ, zero_mul, add_zero, sub_zero])
          (Eventually.of_forall fun _ ↦ rfl)
      have hres := isBigO_zpow_mul_of_isBigO' hmul (k := -4 * (m : ℤ) + 2)
        (b := -4 * (m : ℤ) - 2) (by omega)
      refine hres.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [eventually_ne_zero_cobounded''] with z hz0
      rw [← mul_assoc, ← zpow_add₀ hz0, show -4 * (m : ℤ) + 2 + (4 * (m : ℤ) - 2) = 0 by ring,
        zpow_zero, one_mul]
    · have ha1 := (row_third_col_asymptotic hφ L 1).trans
        ((isBigO_const_mul_zpow_cobounded'' 1 (by norm_num : (-4 : ℤ) ≤ -2)).congr'
          (Eventually.of_forall fun z ↦ one_mul _) (Eventually.of_forall fun _ ↦ rfl))
      have hb1 := isBigO_const_mul_zpow_cobounded'' (L 1 ⬝ᵥ φ) (le_refl (-2 : ℤ))
      have hmul : (fun z : ℂ ↦ z ^ (4 * (m : ℤ) - 2) * (L * X z) 1 2)
          =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ)) :=
        (ha1.add hb1).congr' (Eventually.of_forall fun z ↦ by
          dsimp only [e3]; rw [h1e, zero_add, sub_add_cancel])
          (Eventually.of_forall fun _ ↦ rfl)
      have hres := isBigO_zpow_mul_of_isBigO' hmul (k := -4 * (m : ℤ) + 2)
        (b := -4 * (m : ℤ)) (by omega)
      refine hres.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [eventually_ne_zero_cobounded''] with z hz0
      rw [← mul_assoc, ← zpow_add₀ hz0, show -4 * (m : ℤ) + 2 + (4 * (m : ℤ) - 2) = 0 by ring,
        zpow_zero, one_mul]
    · have ha2 := (row_third_col_asymptotic hφ L 2).trans
        ((isBigO_const_mul_zpow_cobounded'' 1 (by norm_num : (-4 : ℤ) ≤ 0)).congr'
          (Eventually.of_forall fun z ↦ one_mul _) (Eventually.of_forall fun _ ↦ rfl))
      have hb2 : (fun z : ℂ ↦ L 2 ⬝ᵥ e3 + (L 2 ⬝ᵥ φ) * z ^ (-2 : ℤ))
          =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (0 : ℤ)) :=
        (isBigO_const_mul_zpow_cobounded'' (L 2 ⬝ᵥ e3) (le_refl (0 : ℤ))).add
          (isBigO_const_mul_zpow_cobounded'' (L 2 ⬝ᵥ φ) (by norm_num : (-2 : ℤ) ≤ 0)) |>.congr'
          (Eventually.of_forall fun z ↦ by simp only [zpow_zero, mul_one])
          (Eventually.of_forall fun _ ↦ rfl)
      have hmul : (fun z : ℂ ↦ z ^ (4 * (m : ℤ) - 2) * (L * X z) 2 2)
          =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (0 : ℤ)) :=
        (ha2.add hb2).congr' (Eventually.of_forall fun z ↦ by dsimp only [e3]; ring)
          (Eventually.of_forall fun _ ↦ rfl)
      have hres := isBigO_zpow_mul_of_isBigO' hmul (k := -4 * (m : ℤ) + 2)
        (b := -4 * (m : ℤ) + 2) (by omega)
      refine hres.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [eventually_ne_zero_cobounded''] with z hz0
      rw [← mul_assoc, ← zpow_add₀ hz0, show -4 * (m : ℤ) + 2 + (4 * (m : ℤ) - 2) = 0 by ring,
        zpow_zero, one_mul]

/-- Equivalence `1 ↔ 2` of Lemma 14: the three rank-3
nondegeneracy conditions hold iff there exists a unique constant matrix `L` satisfying
`IsRowReconstructionMatrix X m L`. -/
theorem xRowReconstruction_iff {w : ℂ → ℂ} {m : ℕ} {s : ℤ}
    {X : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hX : IsXRHPSolutionCore w m s X) {φ : Fin 3 → ℂ}
    (hφ : ∀ i : Fin 3,
      (fun z : ℂ ↦ z ^ (4 * (m : ℤ) - 2) * X z i 2 -
        (if i = 2 then (1 : ℂ) else 0) - φ i * z ^ (-2 : ℤ))
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 : ℤ))) :
    let v : ℕ → Fin 3 → ℂ :=
      fun j i ↦ (Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j (fun z ↦ X z i 0) 0
    let e3 : Fin 3 → ℂ := fun i ↦ if i = 2 then 1 else 0
    let cols : (Fin 3 → ℂ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ :=
      fun c0 c1 c2 ↦ Matrix.of fun i j ↦ match j with | 0 => c0 i | 1 => c1 i | 2 => c2 i
    ((cols (v 0) e3 φ).rank = 3 ∧
      (cols (v 0) (v 1) e3).rank = 3 ∧
      (cols (v 0) (v 1) (v 2)).rank = 3) ↔
      ∃! L : Matrix (Fin 3) (Fin 3) ℂ, IsRowReconstructionMatrix X m L := by
  intro v e3 cols
  let M0 := cols (v 0) e3 φ
  let M1 := cols (v 0) (v 1) e3
  let M2 := cols (v 0) (v 1) (v 2)
  have hiff := isRowReconstructionMatrix_iff_row_eqns hX hφ
  constructor
  · rintro ⟨hr0, hr1, hr2⟩
    have hu0 : IsUnit M0ᵀ := (rank_three_iff_isUnit_transpose' M0).mp hr0
    have hu1 : IsUnit M1ᵀ := (rank_three_iff_isUnit_transpose' M1).mp hr1
    have hu2 : IsUnit M2ᵀ := (rank_three_iff_isUnit_transpose' M2).mp hr2
    have hd0 : IsUnit M0ᵀ.det := (Matrix.isUnit_iff_isUnit_det M0ᵀ).mp hu0
    have hd1 : IsUnit M1ᵀ.det := (Matrix.isUnit_iff_isUnit_det M1ᵀ).mp hu1
    have hd2 : IsUnit M2ᵀ.det := (Matrix.isUnit_iff_isUnit_det M2ᵀ).mp hu2
    let ℓ0 := (M0ᵀ)⁻¹.mulVec ![1, 0, 0]
    let ℓ1 := (M1ᵀ)⁻¹.mulVec ![0, 1, 0]
    let ℓ2 := (M2ᵀ)⁻¹.mulVec ![0, 0, 1]
    let L : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun i j ↦ match i with | 0 => ℓ0 j | 1 => ℓ1 j | 2 => ℓ2 j
    refine ⟨L, (hiff L).mpr ⟨?_, ?_, ?_⟩, fun L' hL' ↦ ?_⟩
    · change M0ᵀ.mulVec ℓ0 = ![1, 0, 0]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd0, Matrix.one_mulVec]
    · change M1ᵀ.mulVec ℓ1 = ![0, 1, 0]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd1, Matrix.one_mulVec]
    · change M2ᵀ.mulVec ℓ2 = ![0, 0, 1]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd2, Matrix.one_mulVec]
    · obtain ⟨h0', h1', h2'⟩ := (hiff L').mp hL'
      have hi0 : Function.Injective M0ᵀ.mulVec :=
        (Matrix.mulVec_injective_iff_isUnit (A := M0ᵀ)).mpr hu0
      have hi1 : Function.Injective M1ᵀ.mulVec :=
        (Matrix.mulVec_injective_iff_isUnit (A := M1ᵀ)).mpr hu1
      have hi2 : Function.Injective M2ᵀ.mulVec :=
        (Matrix.mulVec_injective_iff_isUnit (A := M2ᵀ)).mpr hu2
      have heq0 : L' 0 = ℓ0 := hi0 (by
        have hl : M0ᵀ.mulVec (L' 0) = ![1, 0, 0] := h0'
        have hr : M0ᵀ.mulVec ℓ0 = ![1, 0, 0] := by
          dsimp only [ℓ0]
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd0, Matrix.one_mulVec]
        exact hl.trans hr.symm)
      have heq1 : L' 1 = ℓ1 := hi1 (by
        have hl : M1ᵀ.mulVec (L' 1) = ![0, 1, 0] := h1'
        have hr : M1ᵀ.mulVec ℓ1 = ![0, 1, 0] := by
          dsimp only [ℓ1]
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd1, Matrix.one_mulVec]
        exact hl.trans hr.symm)
      have heq2 : L' 2 = ℓ2 := hi2 (by
        have hl : M2ᵀ.mulVec (L' 2) = ![0, 0, 1] := h2'
        have hr : M2ᵀ.mulVec ℓ2 = ![0, 0, 1] := by
          dsimp only [ℓ2]
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd2, Matrix.one_mulVec]
        exact hl.trans hr.symm)
      ext i j; fin_cases i
      · exact congrFun heq0 j
      · exact congrFun heq1 j
      · exact congrFun heq2 j
  · rintro ⟨L, hL, huniq⟩
    obtain ⟨h0, h1, h2⟩ := (hiff L).mp hL
    have hr0 : M0.rank = 3 := by
      rw [rank_three_iff_isUnit_transpose']; by_contra hnu
      obtain ⟨δ, hδ0, hδm⟩ := exists_nonzero_mulVec_of_not_isUnit' M0ᵀ hnu
      let L' : Matrix (Fin 3) (Fin 3) ℂ :=
        Matrix.of fun i j ↦ if i = 0 then L 0 j + δ j else L i j
      have hL' : IsRowReconstructionMatrix X m L' := (hiff L').mpr ⟨by
        have hL0' : L' 0 = L 0 + δ := by ext j; simp [L']
        rw [hL0', Matrix.mulVec_add, h0, add_eq_left]
        exact hδm,
        by simpa [show L' 1 = L 1 by ext j; simp [L']] using h1,
        by simpa [show L' 2 = L 2 by ext j; simp [L']] using h2⟩
      have heq := congrFun (congrFun (huniq L' hL') 0)
      exact hδ0 (funext fun j ↦ by
        have h := heq j; simp only [L', Matrix.of_apply, ↓reduceIte] at h
        exact add_eq_left.mp h)
    have hr1 : M1.rank = 3 := by
      rw [rank_three_iff_isUnit_transpose']; by_contra hnu
      obtain ⟨δ, hδ0, hδm⟩ := exists_nonzero_mulVec_of_not_isUnit' M1ᵀ hnu
      let L' : Matrix (Fin 3) (Fin 3) ℂ :=
        Matrix.of fun i j ↦ if i = 1 then L 1 j + δ j else L i j
      have hL' : IsRowReconstructionMatrix X m L' := (hiff L').mpr ⟨
        by simpa [show L' 0 = L 0 by ext j; simp [L']] using h0,
        by
          have hL1' : L' 1 = L 1 + δ := by ext j; simp [L']
          rw [hL1', Matrix.mulVec_add, h1, add_eq_left]
          exact hδm,
        by simpa [show L' 2 = L 2 by ext j; simp [L']] using h2⟩
      have heq := congrFun (congrFun (huniq L' hL') 1)
      exact hδ0 (funext fun j ↦ by
        have h := heq j; simp only [L', Matrix.of_apply, ↓reduceIte] at h
        exact add_eq_left.mp h)
    have hr2 : M2.rank = 3 := by
      rw [rank_three_iff_isUnit_transpose']; by_contra hnu
      obtain ⟨δ, hδ0, hδm⟩ := exists_nonzero_mulVec_of_not_isUnit' M2ᵀ hnu
      let L' : Matrix (Fin 3) (Fin 3) ℂ :=
        Matrix.of fun i j ↦ if i = 2 then L 2 j + δ j else L i j
      have hL' : IsRowReconstructionMatrix X m L' := (hiff L').mpr ⟨
        by simpa [show L' 0 = L 0 by ext j; simp [L']] using h0,
        by simpa [show L' 1 = L 1 by ext j; simp [L']] using h1,
        by
          have hL2' : L' 2 = L 2 + δ := by ext j; simp [L']
          rw [hL2', Matrix.mulVec_add, h2, add_eq_left]
          exact hδm⟩
      have heq := congrFun (congrFun (huniq L' hL') 2)
      exact hδ0 (funext fun j ↦ by
        have h := heq j; simp only [L', Matrix.of_apply, ↓reduceIte] at h
        exact add_eq_left.mp h)
    exact ⟨hr0, hr1, hr2⟩

/-- Row-vector linear characterizations and invertibility `IsUnit L.det` in Lemma
14. -/
theorem xRowReconstruction_char_and_isUnit {w : ℂ → ℂ} {m : ℕ} {s : ℤ}
    {X : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hX : IsXRHPSolutionCore w m s X) {φ : Fin 3 → ℂ}
    (hφ : ∀ i : Fin 3,
      (fun z : ℂ ↦ z ^ (4 * (m : ℤ) - 2) * X z i 2 -
        (if i = 2 then (1 : ℂ) else 0) - φ i * z ^ (-2 : ℤ))
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 : ℤ)))
    {L : Matrix (Fin 3) (Fin 3) ℂ} (hL : IsRowReconstructionMatrix X m L) :
    let v : ℕ → Fin 3 → ℂ :=
      fun j i ↦ (Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j (fun z ↦ X z i 0) 0
    let e3 : Fin 3 → ℂ := fun i ↦ if i = 2 then 1 else 0
    (L 0 ⬝ᵥ v 0 = 1 ∧ L 0 ⬝ᵥ e3 = 0 ∧ L 0 ⬝ᵥ φ = 0) ∧
    (L 1 ⬝ᵥ v 0 = 0 ∧ L 1 ⬝ᵥ v 1 = 1 ∧ L 1 ⬝ᵥ e3 = 0) ∧
    (L 2 ⬝ᵥ v 0 = 0 ∧ L 2 ⬝ᵥ v 1 = 0 ∧ L 2 ⬝ᵥ v 2 = 1) ∧
    IsUnit L.det := by
  intro v e3
  obtain ⟨h0, h1, h2⟩ := (isRowReconstructionMatrix_iff_row_eqns hX hφ L).mp hL
  let cols : (Fin 3 → ℂ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ :=
    fun c0 c1 c2 ↦ Matrix.of fun i j ↦ match j with | 0 => c0 i | 1 => c1 i | 2 => c2 i
  let M0 := cols (v 0) e3 φ
  let M1 := cols (v 0) (v 1) e3
  let M2' := cols (v 0) (v 1) (v 2)
  have h0' : M0ᵀ.mulVec (L 0) = ![1, 0, 0] := h0
  have h1' : M1ᵀ.mulVec (L 1) = ![0, 1, 0] := h1
  have h2' : M2'ᵀ.mulVec (L 2) = ![0, 0, 1] := h2
  obtain ⟨h0v, h0e, h0φ⟩ := (row_eqns_from_mulVec M0 M1 M2' (L 0) (L 1) (L 2)).1.mp h0'
  obtain ⟨h1v0, h1v1, h1e⟩ := (row_eqns_from_mulVec M0 M1 M2' (L 0) (L 1) (L 2)).2.1.mp h1'
  obtain ⟨h2v0, h2v1, h2v2⟩ := (row_eqns_from_mulVec M0 M1 M2' (L 0) (L 1) (L 2)).2.2.mp h2'
  simp only [M0, M1, M2', cols, Matrix.of_apply] at h0v h0e h0φ h1v0 h1v1 h1e h2v0 h2v1 h2v2
  let M2 : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j ↦ match j with | 0 => v 0 i | 1 => v 1 i | 2 => v 2 i
  have hprod : (L * M2).det = 1 := by
    have hent : ∀ i j : Fin 3, (L * M2) i j = L i ⬝ᵥ v j := fun i j ↦ by
      fin_cases j <;> simp [Matrix.mul_apply, dotProduct, Fin.sum_univ_three, M2]
    rw [Matrix.det_fin_three, hent 0 0, hent 1 0, hent 2 0, hent 1 1, hent 2 1, hent 2 2]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [h0v, h1v0, h2v0, h1v1, h2v1, h2v2]
    ring
  have hdet : L.det * M2.det = 1 := by rw [← Matrix.det_mul, hprod]
  exact ⟨⟨h0v, h0e, h0φ⟩, ⟨h1v0, h1v1, h1e⟩, ⟨h2v0, h2v1, h2v2⟩,
    isUnit_iff_exists_inv.mpr ⟨M2.det, hdet⟩⟩

/-- Existence, uniqueness, and invertibility of the row-reconstruction matrix `L` for any
full `IsXRHPSolution`. -/
theorem xRowReconstruction_of_isXRHPSolution {w : ℂ → ℂ} {m : ℕ} {s : ℤ}
    {X : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hX : IsXRHPSolution w m s X) :
    (∃! L : Matrix (Fin 3) (Fin 3) ℂ, IsRowReconstructionMatrix X m L) ∧
      ∀ L : Matrix (Fin 3) (Fin 3) ℂ, IsRowReconstructionMatrix X m L → IsUnit L.det := by
  have hX' := hX; rw [IsXRHPSolution_def] at hX'
  rcases hX' with ⟨_, _, _, _, φ, hφ, hr0, hr1, hr2⟩
  exact ⟨(xRowReconstruction_iff hX.toCore hφ).mp ⟨hr0, hr1, hr2⟩,
    fun L hL ↦ (xRowReconstruction_char_and_isUnit hX.toCore hφ hL).2.2.2⟩

end RowReconstruction

end Papers.arxiv_2607_00231
