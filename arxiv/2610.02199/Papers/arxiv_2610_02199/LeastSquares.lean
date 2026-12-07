module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jichao Jiang, Cristian McGee, El Houcine
   Bergou, HanQin Cai, Aritra Dutta, "TACO: Ternary Absolute-max Column-wise One-sparse
   Optimizer for LLM Fine-Tuning", arXiv:2610.02199 (v2), https://arxiv.org/abs/2610.02199.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02199.MuonSeparation

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Least-Squares Specialization, Minimum-Norm Corrections, and Joint Witness

This module formalizes the least-squares specialization
$F_{\mathrm{LS}}(W) = \frac12\|Wz - u^\star\|_2^2$, the minimum-max-norm (TACO/Adam) and
minimum-spectral-norm (Muon) displacement optimality theorems, and the concrete $2 \times 3$ joint
non-vacuity convergence witness for Theorems 2–3 of `arXiv:2610.02199v2`.

## Main declarations

* `leastSquaresPhi`, `leastSquaresObj`, `differentiable_leastSquaresPhi`,
  `fderiv_leastSquaresPhi_single`, `matGrad_leastSquaresObj`: least-squares objective and gradient
  `∇F_LS(W) = (W z - u★) zᵀ`.
* `taco_min_maxNorm_correction`, `l2_opNorm_vecMulVec`, `muon_min_spectralNorm_correction`:
  elementwise max-norm optimality of `W_TACO★ - W₀` and spectral-norm optimality of `W_Muon★ - W₀`.
* `lsInitW`, `lsInput`, `lsTarget`, `lsTacoLimit`, `lsMuonLimit`, `ls_taco_traj_converges`,
  `ls_adam_traj_converges`, `ls_muon_traj_converges`, `ls_example_joint_witness_and_norms`:
  explicit $2 \times 3$ joint convergence trajectories for practical TACO, Adam, and Muon with
  norm comparisons `1/2 < 2/3` (max norm) and `2/√3 < √6/2` (spectral norm).

## Source correspondence

* `Appendix.tex` lines 240–345 (`least-squares example`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2610_02199

section LeastSquaresAndWitness

/-- Outer quadratic loss `φ(u) = (1/2) * ‖u - u★‖₂²` for least squares. -/
noncomputable def leastSquaresPhi {m : Type*} [Fintype m] (ustar u : m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : m, (u i - ustar i) ^ 2

/-- Least-squares objective `F_LS(W) = (1/2) * ‖W *ᵥ z - u★‖₂²`. -/
noncomputable def leastSquaresObj {m n : Type*} [Fintype m] [Fintype n] (z : n → ℝ)
    (ustar : m → ℝ) (W : Matrix m n ℝ) : ℝ :=
  leastSquaresPhi ustar (W *ᵥ z)

private lemma hasFDerivAt_leastSquaresPhi {m : Type*} [Fintype m]
    (ustar u : m → ℝ) :
    HasFDerivAt (leastSquaresPhi ustar)
      ((1 / 2 : ℝ) • ∑ r ∈ Finset.univ, (2 * (u r - ustar r)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) r) u := by
  classical
  have hsum : ∀ s : Finset m, HasFDerivAt (fun v : m → ℝ ↦ ∑ r ∈ s, (v r - ustar r) ^ 2)
      (∑ r ∈ s, (2 * (u r - ustar r)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) r) u := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hsub : HasFDerivAt (fun v : m → ℝ ↦ v a - ustar a)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) a) u :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) a).hasFDerivAt.sub_const _
      have hsq : HasFDerivAt (fun v : m → ℝ ↦ (v a - ustar a) ^ 2)
          ((2 * (u a - ustar a)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) a) u := by
        have hmul : HasFDerivAt (fun v : m → ℝ ↦ (v a - ustar a) * (v a - ustar a))
            ((2 * (u a - ustar a)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) a) u :=
          (hsub.fun_mul hsub).congr_fderiv (by ext v; simp; ring)
        simpa only [sq] using hmul
      exact hsq.add ih
  exact (hsum Finset.univ).const_smul (1 / 2 : ℝ)

/-- Differentiability of `leastSquaresPhi ustar` on `m → ℝ`. -/
theorem differentiable_leastSquaresPhi {m : Type*} [Fintype m] (ustar : m → ℝ) :
    Differentiable ℝ (leastSquaresPhi ustar) :=
  fun u ↦ (hasFDerivAt_leastSquaresPhi ustar u).differentiableAt

/-- Exact Fréchet derivative formula for `leastSquaresPhi ustar` along coordinate directions. -/
theorem fderiv_leastSquaresPhi_single {m : Type*} [Fintype m] [DecidableEq m]
    (ustar u : m → ℝ) (i : m) :
    fderiv ℝ (leastSquaresPhi ustar) u (Pi.single i 1) = u i - ustar i := by
  rw [(hasFDerivAt_leastSquaresPhi ustar u).fderiv]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq']

/-- Exact gradient of the least-squares objective: `∇F_LS(W) = (W z - u★) zᵀ`. -/
theorem matGrad_leastSquaresObj {m n : Type*} [Fintype m] [Fintype n] (z : n → ℝ)
    (ustar : m → ℝ) (W : Matrix m n ℝ) :
    matGrad (leastSquaresObj z ustar) W = Matrix.vecMulVec (W *ᵥ z - ustar) z := by
  classical
  have hc := coherent_matGrad (m := m) (n := n) (φ := leastSquaresPhi ustar)
    (differentiable_leastSquaresPhi ustar (W *ᵥ z))
  change matGrad (leastSquaresObj z ustar) W = Matrix.vecMulVec (W *ᵥ z - ustar) z
  rw [show leastSquaresObj z ustar = fun M : Matrix m n ℝ ↦ leastSquaresPhi ustar (M *ᵥ z) from
    rfl, hc]
  congr 1
  ext i
  exact fderiv_leastSquaresPhi_single ustar (W *ᵥ z) i

/-- Minimum elementwise max-norm correction: among all solutions `W *ᵥ z = ustar` (`z ≠ 0`),
`W_TACO★ - W₀ = ((r sign(z)ᵀ) / ‖z‖₁)` minimizes the elementwise supremum norm `‖W - W₀‖`. -/
theorem taco_min_maxNorm_correction {m n : Type*} [Fintype m] [Fintype n]
    {W₀ W : Matrix m n ℝ} {z : n → ℝ} (hz : z ≠ 0) {ustar : m → ℝ} (hWz : W *ᵥ z = ustar) :
    let W_TACOstar :=
      W₀ + Matrix.vecMulVec ((∑ j : n, |z j|)⁻¹ • (ustar - W₀ *ᵥ z)) (Real.sign ∘ z)
    open scoped Matrix.Norms.Elementwise in ‖W_TACOstar - W₀‖ ≤ ‖W - W₀‖ := by
  open scoped Matrix.Norms.Elementwise in
  intro W_TACOstar
  have hz_pos : 0 < ∑ j : n, |z j| := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hz
    change z j₀ ≠ 0 at hj₀
    exact Finset.sum_pos' (fun j _ ↦ abs_nonneg _) ⟨j₀, Finset.mem_univ j₀, abs_pos.mpr hj₀⟩
  rw [Matrix.norm_le_iff (norm_nonneg (W - W₀))]
  intro i j
  have hri : ustar i - (W₀ *ᵥ z) i = ∑ k : n, (W - W₀) i k * z k := by
    rw [← hWz]
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hrow_le : |ustar i - (W₀ *ᵥ z) i| ≤ ‖W - W₀‖ * ∑ k : n, |z k| := by
    calc
      |ustar i - (W₀ *ᵥ z) i|
          = |∑ k : n, (W - W₀) i k * z k| := by rw [hri]
      _ ≤ ∑ k : n, |(W - W₀) i k * z k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : n, ‖(W - W₀) i k‖ * |z k| := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, Real.norm_eq_abs]
      _ ≤ ∑ k : n, ‖W - W₀‖ * |z k| :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_right (Matrix.norm_apply_le_norm (W - W₀)) (abs_nonneg _)
      _ = ‖W - W₀‖ * ∑ k : n, |z k| := (Finset.mul_sum _ _ _).symm
  have hsgn : |Real.sign (z j)| ≤ 1 := by
    rcases Real.sign_apply_eq (z j) with h | h | h <;> rw [h] <;> norm_num
  rw [Real.norm_eq_abs]
  have hent : (W_TACOstar - W₀) i j =
      ((∑ k : n, |z k|)⁻¹ * (ustar i - (W₀ *ᵥ z) i)) * Real.sign (z j) := by
    simp [W_TACOstar, Matrix.vecMulVec_apply]
    ring
  rw [hent, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hz_pos)]
  calc
    (∑ k : n, |z k|)⁻¹ * |ustar i - (W₀ *ᵥ z) i| * |Real.sign (z j)|
        ≤ (∑ k : n, |z k|)⁻¹ * (‖W - W₀‖ * ∑ k : n, |z k|) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrow_le (inv_pos.mpr hz_pos).le) hsgn
            (abs_nonneg _) (mul_nonneg (inv_pos.mpr hz_pos).le
              (mul_nonneg (norm_nonneg _) hz_pos.le))
    _ = ‖W - W₀‖ := by field_simp [hz_pos.ne']

/-- Exact spectral norm of a rank-1 outer product:
`‖vecMulVec a z‖₂ = √(∑ i, a i ^ 2) * √(∑ j, z j ^ 2)`. -/
theorem l2_opNorm_vecMulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (a : m → ℝ) (z : n → ℝ) :
    (open scoped Matrix.Norms.L2Operator in ‖Matrix.vecMulVec a z‖) =
      √(∑ i : m, a i ^ 2) * √(∑ j : n, z j ^ 2) := by
  open scoped Matrix.Norms.L2Operator in
  let A := Matrix.vecMulVec a z
  let na : ℝ := √(∑ i : m, a i ^ 2)
  let nz : ℝ := √(∑ j : n, z j ^ 2)
  have hna_nn : 0 ≤ na := Real.sqrt_nonneg _
  have hnz_nn : 0 ≤ nz := Real.sqrt_nonneg _
  have hna_norm : ‖(EuclideanSpace.equiv m ℝ).symm a‖ = na := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs, na]
    rfl
  have hnz_norm : ‖(EuclideanSpace.equiv n ℝ).symm z‖ = nz := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs, nz]
    rfl
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hna_nn hnz_nn) fun x ↦ ?_
    have hx_norm : ‖x‖ = √(∑ j : n, x.ofLp j ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.norm_eq_abs, sq_abs]
    have hcs : |dotProduct z x.ofLp| ≤ nz * ‖x‖ := by
      rw [hx_norm]
      have hsq : (∑ j : n, z j * x.ofLp j) ^ 2 ≤ (∑ j : n, z j ^ 2) * (∑ j : n, x.ofLp j ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z x.ofLp
      have hsq_rt : |dotProduct z x.ofLp| ≤ √((∑ j : n, z j ^ 2) * (∑ j : n, x.ofLp j ^ 2)) :=
        Real.le_sqrt_of_sq_le (by simpa [dotProduct, sq_abs] using hsq)
      rwa [Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq_rt
    have hmul : (Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap x =
        (dotProduct z x.ofLp) • (EuclideanSpace.equiv m ℝ).symm a := by
      ext i
      change (A *ᵥ x.ofLp) i = (dotProduct z x.ofLp) * a i
      rw [mulVec_vecMulVec]
      rfl
    change ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap x‖ ≤ na * nz * ‖x‖
    rw [hmul, norm_smul, Real.norm_eq_abs, hna_norm]
    calc
      |dotProduct z x.ofLp| * na ≤ (nz * ‖x‖) * na := mul_le_mul_of_nonneg_right hcs hna_nn
      _ = na * nz * ‖x‖ := by ring
  · by_cases hz : z = 0
    · subst hz
      have h0 : Matrix.vecMulVec a (0 : n → ℝ) = 0 := by ext i j; simp [Matrix.vecMulVec_apply]
      rw [h0]
      simp
    · have hnz_pos : 0 < nz := by
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hz
        change z j₀ ≠ 0 at hj₀
        rw [← hnz_norm, norm_pos_iff]
        intro h
        exact hj₀ (congrFun (congrArg WithLp.ofLp h) j₀)
      have hbound := A.l2_opNorm_mulVec ((EuclideanSpace.equiv n ℝ).symm z)
      have hmul : (EuclideanSpace.equiv m ℝ).symm (A *ᵥ ((EuclideanSpace.equiv n ℝ).symm z).ofLp) =
          (nz ^ 2) • (EuclideanSpace.equiv m ℝ).symm a := by
        ext i
        have hdot : dotProduct z z = nz ^ 2 := by
          trans ∑ j : n, z j ^ 2
          · simp only [dotProduct]
            exact Finset.sum_congr rfl fun j _ ↦ (sq (z j)).symm
          · exact (Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (z j))).symm
        change (A *ᵥ z) i = nz ^ 2 * a i
        rw [mulVec_vecMulVec, hdot]
        rfl
      rw [hmul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg nz), hna_norm, hnz_norm]
        at hbound
      nlinarith

/-- Minimum spectral-norm correction: among all solutions `W *ᵥ z = ustar` (`z ≠ 0`),
`W_Muon★ - W₀ = (r zᵀ) / ‖z‖₂²` minimizes the spectral norm `‖W - W₀‖₂`. -/
theorem muon_min_spectralNorm_correction {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {W₀ W : Matrix m n ℝ} {z : n → ℝ} (hz : z ≠ 0) {ustar : m → ℝ} (hWz : W *ᵥ z = ustar) :
    let W_Muonstar := W₀ + Matrix.vecMulVec ((∑ j : n, z j ^ 2)⁻¹ • (ustar - W₀ *ᵥ z)) z
    open scoped Matrix.Norms.L2Operator in ‖W_Muonstar - W₀‖ ≤ ‖W - W₀‖ := by
  open scoped Matrix.Norms.L2Operator in
  intro W_Muonstar
  have hnz_sq : 0 < ∑ j : n, z j ^ 2 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hz
    change z j₀ ≠ 0 at hj₀
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (z j))
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
  let nz : ℝ := √(∑ j : n, z j ^ 2)
  have hnz_pos : 0 < nz := Real.sqrt_pos.mpr hnz_sq
  have hnz_sq_eq : nz ^ 2 = ∑ j : n, z j ^ 2 := Real.sq_sqrt hnz_sq.le
  let r : m → ℝ := ustar - W₀ *ᵥ z
  have hsub : W_Muonstar - W₀ = Matrix.vecMulVec ((∑ j : n, z j ^ 2)⁻¹ • r) z := by
    simp [W_Muonstar, r]
  have hlhs : ‖W_Muonstar - W₀‖ = √(∑ i : m, r i ^ 2) / nz := by
    rw [hsub, l2_opNorm_vecMulVec]
    have ha_sq : ∑ i : m, (((∑ j : n, z j ^ 2)⁻¹ * r i) ^ 2) =
        ((∑ j : n, z j ^ 2)⁻¹) ^ 2 * ∑ i : m, r i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    change √(∑ i : m, (((∑ j : n, z j ^ 2)⁻¹ * r i) ^ 2)) * nz = √(∑ i : m, r i ^ 2) / nz
    rw [ha_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hnz_sq).le, ← hnz_sq_eq]
    field_simp [hnz_pos.ne']
  have hmv := (W - W₀).l2_opNorm_mulVec ((EuclideanSpace.equiv n ℝ).symm z)
  have hr_eq : (EuclideanSpace.equiv m ℝ).symm
      ((W - W₀) *ᵥ ((EuclideanSpace.equiv n ℝ).symm z).ofLp) =
      (EuclideanSpace.equiv m ℝ).symm r := by
    ext i
    change ((W - W₀) *ᵥ z) i = r i
    rw [Matrix.sub_mulVec, hWz]
  have hr_norm : ‖(EuclideanSpace.equiv m ℝ).symm r‖ = √(∑ i : m, r i ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hz_norm : ‖(EuclideanSpace.equiv n ℝ).symm z‖ = nz := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs, nz]
    rfl
  rw [hr_eq, hr_norm, hz_norm] at hmv
  rw [hlhs, div_le_iff₀ hnz_pos]
  exact hmv

/-- Initial weight matrix `W₀` in the $2 \times 3$ least-squares example. -/
def lsInitW : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 1, 0]]

/-- Fixed input vector `z = (1, 2, -1)ᵀ` in the $2 \times 3$ least-squares example. -/
def lsInput : Fin 3 → ℝ := ![1, 2, -1]

/-- Target output `u★ = (3, 0)ᵀ` in the $2 \times 3$ least-squares example. -/
def lsTarget : Fin 2 → ℝ := ![3, 0]

/-- Shared TACO/Adam limit matrix `W_TACO★` in the $2 \times 3$ least-squares example. -/
noncomputable def lsTacoLimit : Matrix (Fin 2) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • Matrix.of ![![3, 1, -1], ![-1, 1, 1]]

/-- Muon limit matrix `W_Muon★` in the $2 \times 3$ least-squares example. -/
noncomputable def lsMuonLimit : Matrix (Fin 2) (Fin 3) ℝ :=
  (1 / 3 : ℝ) • Matrix.of ![![4, 2, -1], ![-1, 1, 1]]

private lemma lsInput_ne_zero : lsInput ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num [lsInput] at h0

private lemma lsTacoLimit_mulVec : lsTacoLimit *ᵥ lsInput = lsTarget := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, lsTacoLimit, lsInput,
    lsTarget] <;> norm_num

private lemma lsMuonLimit_mulVec : lsMuonLimit *ᵥ lsInput = lsTarget := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, lsMuonLimit, lsInput,
    lsTarget] <;> norm_num

/-- Concrete finite-step convergence of practical TACO (`k = 2, μ = 0, η_t = 3/4`) to
`lsTacoLimit` in 2 steps (`W_t = lsTacoLimit` for all `t ≥ 2`). -/
theorem ls_taco_traj_converges :
    let F := leastSquaresObj lsInput lsTarget
    let W := practicalTacoWeight 2 0 F (fun _ ↦ 3 / 4) lsInitW
    (∀ t ≥ 2, W t = lsTacoLimit) ∧ Filter.Tendsto W Filter.atTop (𝓝 lsTacoLimit) := by
  intro F W
  let W1 : Matrix (Fin 2) (Fin 3) ℝ := (1 / 2 : ℝ) • Matrix.of ![![3, 1, -1], ![0, 2, 0]]
  have hg0 : lsInitW *ᵥ lsInput - lsTarget = ![-2, 2] := by
    ext i; fin_cases i <;> simp [lsInitW, lsInput, lsTarget]; norm_num
  have hpick0 : rowIndexPick (![-2, 2] : Fin 2 → ℝ) = 0 := by
    have heq : |((![-2, 2] : Fin 2 → ℝ) 0)| =
        |((![-2, 2] : Fin 2 → ℝ) (rowIndexPick ![-2, 2]))| := by
      have h1 := (rowIndexPick_spec (![-2, 2] : Fin 2 → ℝ)).1 0
      have hr : ∀ r : Fin 2, |((![-2, 2] : Fin 2 → ℝ) r)| ≤ 2 := fun r ↦ by
        fin_cases r <;> norm_num
      have h2 := hr (rowIndexPick ![-2, 2])
      norm_num at h1 ⊢
      linarith
    exact Fin.le_zero_iff.mp ((rowIndexPick_spec _).2 0 heq)
  have hsgn_in : Real.sign ∘ lsInput = ![1, 1, -1] := by
    ext j
    fin_cases j
    · simp [lsInput]
    · exact Real.sign_of_pos (show (0 : ℝ) < 2 by norm_num)
    · exact Real.sign_of_neg (show (-1 : ℝ) < 0 by norm_num)
  have hW1 : W 1 = W1 := by
    dsimp only [W]
    have hvan := practicalTacoWeight_eq_vanilla (by decide : Fintype.card (Fin 2) ≤ 2) F
      (fun _ ↦ 3 / 4) lsInitW 1
    rw [hvan, vanillaTacoIterates_def, vanillaTacoIteratesWith_succ, vanillaTacoIteratesWith_zero,
      tacoDirectionWith_def, ← tacoSelector_def,
      show F = leastSquaresObj lsInput lsTarget from rfl,
      matGrad_leastSquaresObj, hg0, tacoSelector_vecMulVec, hpick0, hsgn_in]
    have hsgn0 : Real.sign ((![-2, 2] : Fin 2 → ℝ) 0) = -1 := Real.sign_of_neg (by norm_num)
    rw [hsgn0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lsInitW, W1] <;> norm_num
  have hg1 : W1 *ᵥ lsInput - lsTarget = ![0, 2] := by
    ext i; fin_cases i <;> simp [W1, lsInput, lsTarget]; norm_num
  have hpick1 : rowIndexPick (![0, 2] : Fin 2 → ℝ) = 1 := by
    by_contra hne
    have hr0 : ∀ r : Fin 2, r ≠ 1 → r = 0 := fun r hr ↦ by fin_cases r <;> simp_all
    have h0 : rowIndexPick (![0, 2] : Fin 2 → ℝ) = 0 := hr0 _ hne
    have hle := (rowIndexPick_spec (![0, 2] : Fin 2 → ℝ)).1 1
    rw [h0] at hle
    norm_num at hle
  have hW2 : W 2 = lsTacoLimit := by
    dsimp only [W]
    have hvan := practicalTacoWeight_eq_vanilla (by decide : Fintype.card (Fin 2) ≤ 2) F
      (fun _ ↦ 3 / 4) lsInitW 2
    have hvan1 := practicalTacoWeight_eq_vanilla (by decide : Fintype.card (Fin 2) ≤ 2) F
      (fun _ ↦ 3 / 4) lsInitW 1
    rw [hvan, vanillaTacoIterates_def, vanillaTacoIteratesWith_succ, ← vanillaTacoIterates_def,
      ← hvan1, show practicalTacoWeight 2 0 F (fun _ ↦ 3 / 4) lsInitW 1 = W 1 from rfl,
      hW1, tacoDirectionWith_def, ← tacoSelector_def,
      show F = leastSquaresObj lsInput lsTarget from rfl,
      matGrad_leastSquaresObj, hg1, tacoSelector_vecMulVec, hpick1, hsgn_in]
    have hsgn1 : Real.sign ((![0, 2] : Fin 2 → ℝ) 1) = 1 := Real.sign_of_pos (by norm_num)
    rw [hsgn1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W1, lsTacoLimit] <;> norm_num
  have hgrad_lim : matGrad F lsTacoLimit = 0 := by
    rw [show F = leastSquaresObj lsInput lsTarget from rfl, matGrad_leastSquaresObj,
      lsTacoLimit_mulVec, sub_self]
    ext i j; simp [Matrix.vecMulVec_apply]
  have hconst : ∀ k : ℕ, W (k + 2) = lsTacoLimit := by
    intro k
    induction k with
    | zero => exact hW2
    | succ k ih =>
      change practicalTacoWeight 2 0 F (fun _ ↦ 3 / 4) lsInitW (k + 3) = lsTacoLimit
      have hvan := practicalTacoWeight_eq_vanilla (by decide : Fintype.card (Fin 2) ≤ 2) F
        (fun _ ↦ 3 / 4) lsInitW (k + 3)
      have hvan_prev := practicalTacoWeight_eq_vanilla (by decide : Fintype.card (Fin 2) ≤ 2) F
        (fun _ ↦ 3 / 4) lsInitW (k + 2)
      rw [hvan, show k + 3 = (k + 2) + 1 from rfl, vanillaTacoIterates_def,
        vanillaTacoIteratesWith_succ, ← vanillaTacoIterates_def, ← hvan_prev,
        show practicalTacoWeight 2 0 F (fun _ ↦ 3 / 4) lsInitW (k + 2) = W (k + 2) from rfl,
        ih, hgrad_lim, tacoDirectionWith_zero, smul_zero, sub_zero]
  have hall : ∀ t ≥ 2, W t = lsTacoLimit := fun t ht ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    exact hconst k
  refine ⟨hall, tendsto_const_nhds.congr' ?_⟩
  exact Filter.eventually_atTop.mpr ⟨2, fun t ht ↦ (hall t ht).symm⟩

/-- Concrete 1-step convergence of the zero-epsilon Adam proxy (`β₁ = β₂ = 0, η_t = 1/2`)
to `lsTacoLimit` (`W_t = lsTacoLimit` for all `t ≥ 1`). -/
theorem ls_adam_traj_converges :
    let F := leastSquaresObj lsInput lsTarget
    let W := adamProxyWeight 0 0 F (fun _ ↦ 1 / 2) lsInitW
    (∀ t ≥ 1, W t = lsTacoLimit) ∧ Filter.Tendsto W Filter.atTop (𝓝 lsTacoLimit) := by
  intro F W
  have hg0 : matGrad F lsInitW = Matrix.vecMulVec ![-2, 2] lsInput := by
    rw [show F = leastSquaresObj lsInput lsTarget from rfl, matGrad_leastSquaresObj]
    congr 1
    ext i; fin_cases i <;> simp [lsInitW, lsInput, lsTarget]
    norm_num
  have hW1 : W 1 = lsTacoLimit := by
    ext i j
    rw [show W 1 = adamProxyWeight 0 0 F (fun _ ↦ 1 / 2) lsInitW 1 from rfl, adamProxyWeight_def,
      adamProxyState_succ, adamProxyStep_def, adamProxyState_zero]
    simp only [Matrix.of_apply, Function.curry_apply, Optimization.adamStep_params,
      Optimization.AdamState.init_params, Optimization.AdamState.init_firstMoment,
      Optimization.AdamState.init_secondMoment, Optimization.AdamState.init_step,
      zero_mul, zero_add, sub_zero, ne_eq, one_ne_zero, not_false_eq_true, zero_pow, div_one,
      one_mul]
    have hgrad_ij : Function.uncurry (matGrad F (Matrix.of (Function.curry
        (Function.uncurry lsInitW)))) (i, j) = (![-2, 2] : Fin 2 → ℝ) i * lsInput j := by
      have hcur : Matrix.of (Function.curry (Function.uncurry lsInitW)) = lsInitW := by
        ext r c; rfl
      rw [hcur, hg0]
      rfl
    rw [hgrad_ij]
    change lsInitW i j - 1 / 2 * (![-2, 2] i * lsInput j / (√((![-2, 2] i * lsInput j) ^ 2) + 0)) =
      lsTacoLimit i j
    fin_cases i <;> fin_cases j <;>
      simp [lsInitW, lsTacoLimit, lsInput] <;> norm_num
  have hgrad_lim : matGrad F lsTacoLimit = 0 := by
    rw [show F = leastSquaresObj lsInput lsTarget from rfl, matGrad_leastSquaresObj,
      lsTacoLimit_mulVec, sub_self]
    ext i j; simp [Matrix.vecMulVec_apply]
  have hconst : ∀ k : ℕ, W (k + 1) = lsTacoLimit := by
    intro k
    induction k with
    | zero => exact hW1
    | succ k ih =>
      ext i j
      rw [show W (k + 2) = adamProxyWeight 0 0 F (fun _ ↦ 1 / 2) lsInitW ((k + 1) + 1) from rfl,
        adamProxyWeight_def, adamProxyState_succ, adamProxyStep_def]
      have hprev : Matrix.of (Function.curry
          (adamProxyState 0 0 F (fun _ ↦ 1 / 2) lsInitW (k + 1)).params) = lsTacoLimit := by
        rw [← adamProxyWeight_def]
        exact ih
      have hgrad_ij : Function.uncurry (matGrad F (Matrix.of (Function.curry
          (adamProxyState 0 0 F (fun _ ↦ 1 / 2) lsInitW (k + 1)).params))) (i, j) = 0 := by
        rw [hprev, hgrad_lim]; rfl
      simp only [Matrix.of_apply, Function.curry_apply, Optimization.adamStep_params, zero_mul,
        sub_zero, one_mul, zero_add, hgrad_ij, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        not_false_eq_true, zero_pow, div_one, mul_zero, zero_div, add_zero]
      exact congrFun (congrFun ih i) j
  have hall : ∀ t ≥ 1, W t = lsTacoLimit := fun t ht ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    exact hconst k
  refine ⟨hall, tendsto_const_nhds.congr' ?_⟩
  exact Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ (hall t ht).symm⟩

/-- Concrete 1-step convergence of the Muon proxy (`β = 0, η_t = 2 / √3`) to `lsMuonLimit`
(`W_t = lsMuonLimit` for all `t ≥ 1`). -/
theorem ls_muon_traj_converges :
    let F := leastSquaresObj lsInput lsTarget
    let W := muonProxyWeight 0 F (fun _ ↦ 2 / √3) lsInitW
    (∀ t ≥ 1, W t = lsMuonLimit) ∧ Filter.Tendsto W Filter.atTop (𝓝 lsMuonLimit) := by
  intro F W
  have hg0 : matGrad F lsInitW = Matrix.vecMulVec ![-2, 2] lsInput := by
    rw [show F = leastSquaresObj lsInput lsTarget from rfl, matGrad_leastSquaresObj]
    congr 1
    ext i; fin_cases i <;> simp [lsInitW, lsInput, lsTarget]
    norm_num
  have hb_ne : (![-2, 2] : Fin 2 → ℝ) ≠ 0 := by
    intro h; have h0 := congrFun h 0; norm_num at h0
  have hpol : (Matrix.vecMulVec ![-2, 2] lsInput).polarFactor =
      (4 * √3)⁻¹ • Matrix.vecMulVec ![-2, 2] lsInput := by
    rw [polarFactor_vecMulVec_of_ne_zero hb_ne lsInput_ne_zero]
    have h1 : ∑ i : Fin 2, (![-2, 2] : Fin 2 → ℝ) i ^ 2 = 8 := by norm_num [Fin.sum_univ_two]
    have h2 : ∑ j : Fin 3, lsInput j ^ 2 = 6 := by
      simp [Fin.sum_univ_three, lsInput]; norm_num
    have hprod : √8 * √6 = 4 * √3 := by
      have hpos1 : 0 ≤ √8 * √6 := by positivity
      have hpos2 : 0 ≤ 4 * √3 := by positivity
      rw [← Real.sqrt_sq hpos1, ← Real.sqrt_sq hpos2, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [h1, h2, hprod]
  have hW1 : W 1 = lsMuonLimit := by
    dsimp only [W]
    rw [muonProxyWeight_succ, muonProxyWeight_zero, zero_smul, zero_add, hg0, hpol, smul_smul]
    have hcoeff : (2 / √3) * (4 * √3)⁻¹ = (1 / 6 : ℝ) := by
      have hs : √3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
      calc
        (2 / √3) * (4 * √3)⁻¹ = 2 / (4 * (√3 * √3)) := by field_simp [hs]
        _ = 2 / (4 * 3) := by rw [hsq]
        _ = 1 / 6 := by norm_num
    rw [hcoeff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lsInitW, lsMuonLimit, lsInput] <;> norm_num
  have hgrad_lim : matGrad F lsMuonLimit = 0 := by
    rw [show F = leastSquaresObj lsInput lsTarget from rfl, matGrad_leastSquaresObj,
      lsMuonLimit_mulVec, sub_self]
    ext i j; simp [Matrix.vecMulVec_apply]
  have hconst : ∀ k : ℕ, W (k + 1) = lsMuonLimit := by
    intro k
    induction k with
    | zero => exact hW1
    | succ k ih =>
      dsimp only [W] at ih ⊢
      rw [muonProxyWeight_succ, ih, hgrad_lim, zero_smul, add_zero,
        PaperLib.Matrix.polarFactor_zero, smul_zero, sub_zero]
  have hall : ∀ t ≥ 1, W t = lsMuonLimit := fun t ht ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    exact hconst k
  refine ⟨hall, tendsto_const_nhds.congr' ?_⟩
  exact Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ (hall t ht).symm⟩

/-- Joint convergence and norm-comparison witness on the $2 \times 3$ least-squares problem:
instantiates `taco_adam_continuation_equiv` and `muon_continuation_separation` simultaneously
with positive constant step sizes and verifies the strict max-norm and spectral-norm separations
`‖W_TACO★ - W₀‖_{max} = 1/2 < 2/3 = ‖W_Muon★ - W₀‖_{max}` and
`‖W_Muon★ - W₀‖₂ = 2/√3 < √6/2 = ‖W_TACO★ - W₀‖₂`. -/
theorem ls_example_joint_witness_and_norms :
    lsTacoLimit *ᵥ lsInput = lsTarget ∧
      lsMuonLimit *ᵥ lsInput = lsTarget ∧
      (∀ t : ℕ, practicalTacoWeight 2 0 (leastSquaresObj lsInput lsTarget)
          (fun _ ↦ 3 / 4) lsInitW t ∈ continuationSet lsInitW (Real.sign ∘ lsInput)) ∧
      (∀ t : ℕ, adamProxyWeight 0 0 (leastSquaresObj lsInput lsTarget)
          (fun _ ↦ 1 / 2) lsInitW t ∈ continuationSet lsInitW (Real.sign ∘ lsInput)) ∧
      (∀ t : ℕ, muonProxyWeight 0 (leastSquaresObj lsInput lsTarget)
          (fun _ ↦ 2 / √3) lsInitW t ∈ continuationSet lsInitW lsInput) ∧
      ((open scoped Matrix.Norms.Elementwise in ‖lsTacoLimit - lsInitW‖) = 1 / 2) ∧
      ((open scoped Matrix.Norms.Elementwise in ‖lsMuonLimit - lsInitW‖) = 2 / 3) ∧
      ((open scoped Matrix.Norms.Elementwise in
        ‖lsTacoLimit - lsInitW‖ < ‖lsMuonLimit - lsInitW‖)) ∧
      ((open scoped Matrix.Norms.L2Operator in ‖lsMuonLimit - lsInitW‖) = 2 / √3) ∧
      ((open scoped Matrix.Norms.L2Operator in ‖lsTacoLimit - lsInitW‖) = √6 / 2) ∧
      ((open scoped Matrix.Norms.L2Operator in
        ‖lsMuonLimit - lsInitW‖ < ‖lsTacoLimit - lsInitW‖)) := by
  have hT := ls_taco_traj_converges
  have hA := ls_adam_traj_converges
  have hM := ls_muon_traj_converges
  have hTA := taco_adam_continuation_equiv (differentiable_leastSquaresPhi lsTarget) lsInput_ne_zero
    lsInitW lsTarget 2 0 le_rfl zero_lt_one le_rfl zero_lt_one (fun _ ↦ 3 / 4)
    (fun _ ↦ 1 / 2) hT.2 lsTacoLimit_mulVec hA.2 lsTacoLimit_mulVec
  have hMuon := muon_continuation_separation (differentiable_leastSquaresPhi lsTarget)
    lsInput_ne_zero lsInitW lsTarget 2 0 0 (fun _ ↦ 3 / 4) (fun _ ↦ 2 / √3)
    hT.2 lsTacoLimit_mulVec hM.2 lsMuonLimit_mulVec
  have hmaxT : (open scoped Matrix.Norms.Elementwise in ‖lsTacoLimit - lsInitW‖) = 1 / 2 := by
    open scoped Matrix.Norms.Elementwise in
    apply le_antisymm
    · rw [Matrix.norm_le_iff (by norm_num)]
      intro i j
      rw [Real.norm_eq_abs]
      fin_cases i <;> fin_cases j <;> simp [lsTacoLimit, lsInitW] <;> norm_num
    · have h00 : (1 / 2 : ℝ) = ‖(lsTacoLimit - lsInitW) 0 0‖ := by
        rw [Real.norm_eq_abs]; simp [lsTacoLimit, lsInitW]; norm_num
      exact h00.trans_le (Matrix.norm_apply_le_norm _)
  have hmaxM : (open scoped Matrix.Norms.Elementwise in ‖lsMuonLimit - lsInitW‖) = 2 / 3 := by
    open scoped Matrix.Norms.Elementwise in
    apply le_antisymm
    · rw [Matrix.norm_le_iff (by norm_num)]
      intro i j
      rw [Real.norm_eq_abs]
      fin_cases i <;> fin_cases j <;> simp [lsMuonLimit, lsInitW] <;> norm_num
    · have h01 : (2 / 3 : ℝ) = ‖(lsMuonLimit - lsInitW) 0 1‖ := by
        rw [Real.norm_eq_abs]; simp [lsMuonLimit, lsInitW]; norm_num
      exact h01.trans_le (Matrix.norm_apply_le_norm _)
  have hl2M : (open scoped Matrix.Norms.L2Operator in ‖lsMuonLimit - lsInitW‖) = 2 / √3 := by
    have hfac : lsMuonLimit - lsInitW = Matrix.vecMulVec ![1 / 3, -(1 / 3)] lsInput := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [lsMuonLimit, lsInitW, lsInput, Matrix.vecMulVec_apply] <;> norm_num
    rw [hfac, l2_opNorm_vecMulVec]
    have h1 : ∑ i : Fin 2, (![1 / 3, -(1 / 3)] : Fin 2 → ℝ) i ^ 2 = 2 / 9 := by
      norm_num [Fin.sum_univ_two]
    have h2 : ∑ j : Fin 3, lsInput j ^ 2 = 6 := by
      simp [Fin.sum_univ_three, lsInput]; norm_num
    rw [h1, h2]
    have hpos1 : 0 ≤ √(2 / 9) * √6 := by positivity
    have hpos2 : 0 ≤ 2 / √3 := by positivity
    rw [← Real.sqrt_sq hpos1, ← Real.sqrt_sq hpos2, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num), div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hl2T : (open scoped Matrix.Norms.L2Operator in ‖lsTacoLimit - lsInitW‖) = √6 / 2 := by
    have hfac : lsTacoLimit - lsInitW = Matrix.vecMulVec ![1 / 2, -(1 / 2)] ![1, 1, -1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [lsTacoLimit, lsInitW, Matrix.vecMulVec_apply] <;> norm_num
    rw [hfac, l2_opNorm_vecMulVec]
    have h1 : ∑ i : Fin 2, (![1 / 2, -(1 / 2)] : Fin 2 → ℝ) i ^ 2 = 1 / 2 := by
      norm_num [Fin.sum_univ_two]
    have h2 : ∑ j : Fin 3, (![1, 1, -1] : Fin 3 → ℝ) j ^ 2 = 3 := by
      norm_num [Fin.sum_univ_three]
    rw [h1, h2]
    have hpos1 : 0 ≤ √(1 / 2) * √3 := by positivity
    have hpos2 : 0 ≤ √6 / 2 := by positivity
    rw [← Real.sqrt_sq hpos1, ← Real.sqrt_sq hpos2, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num), div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hl2_cmp : (2 / √3 : ℝ) < √6 / 2 := by
    have hs3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
    have hs6 : 0 < √6 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : (2 / √3 : ℝ) ^ 2 < (√6 / 2) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  refine ⟨lsTacoLimit_mulVec, lsMuonLimit_mulVec, hTA.1, hTA.2.1, hMuon.1, hmaxT, hmaxM,
    ?_, hl2M, hl2T, ?_⟩
  · rw [hmaxT, hmaxM]; norm_num
  · rw [hl2M, hl2T]; exact hl2_cmp

/-- Differentiability of `leastSquaresObj z ustar` on `Matrix m n ℝ`. -/
theorem differentiable_leastSquaresObj {m n : Type*} [Fintype m] [Fintype n] (z : n → ℝ)
    (ustar : m → ℝ) :
    Differentiable ℝ (leastSquaresObj z ustar (m := m)) := by
  open scoped Matrix.Norms.Elementwise in
  let Tlin : Matrix m n ℝ →ₗ[ℝ] (m → ℝ) :=
    { toFun := fun W ↦ W *ᵥ z
      map_add' := fun W₁ W₂ ↦ Matrix.add_mulVec W₁ W₂ z
      map_smul' := fun c W ↦ Matrix.smul_mulVec c W z }
  let T : Matrix m n ℝ →L[ℝ] (m → ℝ) := ⟨Tlin, Tlin.continuous_of_finiteDimensional⟩
  exact (differentiable_leastSquaresPhi ustar).comp T.differentiable

/-- Lower boundedness (`0 ≤ F_LS(W)`) of `leastSquaresObj z ustar`. -/
theorem bddBelow_leastSquaresObj {m n : Type*} [Fintype m] [Fintype n] (z : n → ℝ)
    (ustar : m → ℝ) :
    BddBelow (Set.range (leastSquaresObj z ustar (m := m))) :=
  ⟨0, by
    rintro _ ⟨W, rfl⟩
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩

/-- `leastSquaresObj z ustar` is `L`-smooth in the `(tacoNorm, tacoDualNorm)` geometry with
`L = ((card m / card n) * ∑ j, |z j|) ^ 2`. -/
theorem leastSquaresObj_smooth {m n : Type*} [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    (z : n → ℝ) (ustar : m → ℝ) (W₁ W₂ : Matrix m n ℝ) :
    tacoDualNorm (matGrad (leastSquaresObj z ustar) W₁ -
        matGrad (leastSquaresObj z ustar) W₂) ≤
      (((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) ^ 2 * (∑ j : n, |z j|) ^ 2) *
        tacoNorm (W₁ - W₂) := by
  let ratio : ℝ := (Fintype.card m : ℝ) / (Fintype.card n : ℝ)
  let nz1 : ℝ := ∑ j : n, |z j|
  let D : Matrix m n ℝ := W₁ - W₂
  have hdiff_eq : matGrad (leastSquaresObj z ustar) W₁ - matGrad (leastSquaresObj z ustar) W₂ =
      Matrix.vecMulVec (D *ᵥ z) z := by
    rw [matGrad_leastSquaresObj, matGrad_leastSquaresObj]
    ext i j
    have hsub_i : (W₁ *ᵥ z) i - (W₂ *ᵥ z) i = (D *ᵥ z) i := by
      dsimp [D]; rw [Matrix.sub_mulVec]; rfl
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.sub_apply]
    linarith [congrArg (· * z j) hsub_i]
  rw [hdiff_eq, tacoDualNorm_eq_sup']
  have hrow_le : ∀ i : m, |(D *ᵥ z) i| ≤ (ratio * nz1) * tacoNorm D := by
    intro i
    calc
      |(D *ᵥ z) i| = |∑ k : n, D i k * z k| := rfl
      _ ≤ ∑ k : n, |D i k| * |z k| := by
            simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun k ↦ D i k * z k) Finset.univ
      _ ≤ ∑ k : n, (ratio * tacoNorm D) * |z k| :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_right (abs_apply_le_tacoNorm D i k) (abs_nonneg _)
      _ = (ratio * nz1) * tacoNorm D := by
            rw [← Finset.mul_sum]; dsimp [nz1]; ring
  have hcol_le : ∀ j : n,
      Finset.univ.sup' Finset.univ_nonempty (fun i : m ↦ |Matrix.vecMulVec (D *ᵥ z) z i j|) ≤
        ((ratio * nz1) * tacoNorm D) * |z j| := by
    intro j
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    rw [Matrix.vecMulVec_apply, abs_mul]
    exact mul_le_mul_of_nonneg_right (hrow_le i) (abs_nonneg _)
  have hratio_nn : 0 ≤ ratio := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc
    ratio * ∑ j : n, Finset.univ.sup' Finset.univ_nonempty
        (fun i : m ↦ |Matrix.vecMulVec (D *ᵥ z) z i j|)
        ≤ ratio * ∑ j : n, ((ratio * nz1) * tacoNorm D) * |z j| :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hcol_le j) hratio_nn
    _ = (ratio ^ 2 * nz1 ^ 2) * tacoNorm D := by
          rw [← Finset.mul_sum]; dsimp [nz1]; ring

/-- Non-degenerate rectangular (`2 × 3`) witness for `vanillaTaco_convergence_const` on
`leastSquaresObj lsInput lsTarget` from `lsInitW`, with strictly positive smoothness constant
`L = 64 / 9 > 0` and strictly positive initial objective gap `Δ_F = 4 > 0`. -/
theorem ls_vanillaTaco_convergence_witness {T : ℕ} (hT : 0 < T) :
    let F := leastSquaresObj lsInput lsTarget
    let L : ℝ := 64 / 9
    0 < L ∧
      objGap F lsInitW = 4 ∧
      (∀ W₁ W₂ : Matrix (Fin 2) (Fin 3) ℝ,
        tacoDualNorm (matGrad F W₁ - matGrad F W₂) ≤ L * tacoNorm (W₁ - W₂)) ∧
      let η : ℝ := √(2 * objGap F lsInitW / (L * T))
      let W := vanillaTacoIterates F (fun _ ↦ η) lsInitW
      Finset.inf' (Finset.range T) (Finset.nonempty_range_iff.mpr hT.ne')
          (fun t ↦ tacoDualNorm (matGrad F (W t))) ≤
        √(2 * L * objGap F lsInitW / T) := by
  intro F L
  have hL_pos : 0 < L := by norm_num [L]
  have hsInf : sInf (Set.range F) = 0 := by
    apply le_antisymm
    · have hlim0 : F lsTacoLimit = 0 := by
        simp [F, leastSquaresObj, leastSquaresPhi, lsTacoLimit_mulVec]
      exact (csInf_le (bddBelow_leastSquaresObj lsInput lsTarget) ⟨lsTacoLimit, rfl⟩).trans_eq hlim0
    · refine le_csInf ⟨F lsInitW, lsInitW, rfl⟩ ?_
      rintro _ ⟨W, rfl⟩
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hF0 : F lsInitW = 4 := by
    simp [F, leastSquaresObj, leastSquaresPhi, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_three, lsInitW, lsInput, lsTarget]
    norm_num
  have hgap : objGap F lsInitW = 4 := by
    rw [objGap_def, hF0, hsInf, sub_zero]
  have hsmooth : ∀ W₁ W₂ : Matrix (Fin 2) (Fin 3) ℝ,
      tacoDualNorm (matGrad F W₁ - matGrad F W₂) ≤ L * tacoNorm (W₁ - W₂) := by
    intro W₁ W₂
    have hs := leastSquaresObj_smooth lsInput lsTarget W₁ W₂
    have hL_eq : ((Fintype.card (Fin 2) : ℝ) / (Fintype.card (Fin 3) : ℝ)) ^ 2 *
        (∑ j : Fin 3, |lsInput j|) ^ 2 = L := by
      simp [Fin.sum_univ_three, lsInput, L]
      norm_num
    rwa [hL_eq] at hs
  exact ⟨hL_pos, hgap, hsmooth,
    vanillaTaco_convergence_const (differentiable_leastSquaresObj lsInput lsTarget)
      (bddBelow_leastSquaresObj lsInput lsTarget) hsmooth lsInitW hT⟩

/-- Entrywise sign gradient descent (`SignGD`) trajectory
`W_{t+1} = W_t - η_t • sign(∇F(W_t))`. -/
noncomputable def signGDIterates {m n : Type*}
    (F : Matrix m n ℝ → ℝ) (η : ℕ → ℝ) (W₀ : Matrix m n ℝ) : ℕ → Matrix m n ℝ
  | 0 => W₀
  | t + 1 =>
    let Wt := signGDIterates F η W₀ t
    Wt - η t • Matrix.of (fun i j ↦ Real.sign (matGrad F Wt i j))

@[simp]
theorem signGDIterates_zero {m n : Type*}
    (F : Matrix m n ℝ → ℝ) (η : ℕ → ℝ) (W₀ : Matrix m n ℝ) :
    signGDIterates F η W₀ 0 = W₀ :=
  rfl

/-- At `β₁ = β₂ = 0`, the zero-epsilon Adam proxy coincides entrywise at every iteration with
`signGDIterates`, so SignGD shares the exact continuation path `C(W₀, sign(z))` and limit
`W_SignGD★ = W_TACO★ = W_Adam★`. -/
theorem adamProxyWeight_zero_zero_eq_signGDIterates {m n : Type*}
    (F : Matrix m n ℝ → ℝ) (η : ℕ → ℝ) (W₀ : Matrix m n ℝ) (t : ℕ) :
    adamProxyWeight 0 0 F η W₀ t = signGDIterates F η W₀ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    ext i j
    rw [adamProxyWeight_def, adamProxyState_succ, adamProxyStep_def]
    have hprev : Matrix.of (Function.curry (adamProxyState 0 0 F η W₀ t).params) =
        signGDIterates F η W₀ t := by
      rw [← adamProxyWeight_def]; exact ih
    have hp : (adamProxyState 0 0 F η W₀ t).params (i, j) = signGDIterates F η W₀ t i j :=
      congrFun (congrFun ih i) j
    let g : ℝ := matGrad F (signGDIterates F η W₀ t) i j
    have hsgn : g / √(g ^ 2) = Real.sign g := by
      rw [Real.sqrt_sq_eq_abs]
      obtain hn | hg0 | hp := lt_trichotomy g 0
      · rw [abs_of_neg hn, Real.sign_of_neg hn, div_neg_eq_neg_div, div_self hn.ne]
      · simp [hg0]
      · rw [abs_of_pos hp, Real.sign_of_pos hp, div_self hp.ne']
    simp only [Matrix.of_apply, Function.curry_apply, Optimization.adamStep_params, zero_mul,
      sub_zero, one_mul, zero_add, hprev, hp, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, div_one, add_zero]
    change signGDIterates F η W₀ t i j - η t * (g / √(g ^ 2)) =
      (signGDIterates F η W₀ (t + 1)) i j
    rw [hsgn]
    rfl

/-- Even on square `n × n` matrices (`n = 3`), the outer products `z sign(z)ᵀ` and `sign(z) zᵀ`
are distinct matrices for `lsInput = (1, 2, -1)ᵀ`. -/
theorem vecMulVec_sign_ne_comm :
    Matrix.vecMulVec lsInput (Real.sign ∘ lsInput) ≠
      Matrix.vecMulVec (Real.sign ∘ lsInput) lsInput := by
  intro h
  have h10 := congrFun (congrFun h 1) 0
  have hs0 : Real.sign (lsInput 0) = 1 := by simp [lsInput]
  have hs1 : Real.sign (lsInput 1) = 1 := Real.sign_of_pos (by simp [lsInput])
  simp only [Matrix.vecMulVec_apply, Function.comp_apply, hs0, hs1] at h10
  norm_num [lsInput] at h10

end LeastSquaresAndWitness

end Papers.arxiv_2610_02199
