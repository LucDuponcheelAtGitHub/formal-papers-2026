module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Klein, Mario Ohlberger, Thomas
   Schuster, "Adaptive Reduced-Basis Trust-Region Methods for Defect Identification in Elastic
   Materials", arXiv:2605.19896 (v2), https://arxiv.org/abs/2605.19896. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19896.ReducedBasisModel

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A Posteriori State and Objective Error Estimators (`arXiv:2605.19896v2`)

Formalization of the primal residual operator, discrete $H_h'$ dual norm and Riesz attainment,
discrete energy error balance, a posteriori state and objective error estimators, and local
Lipschitz error control on compact trust regions from Section 3.2.1,
Section 4 (`main.tex:1049-1054`), and Appendix A.1--A.2 of *Adaptive Reduced-Basis Trust-Region
Methods for Defect Identification in Elastic Materials* (`arXiv:2605.19896v2`) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2605_19896.primalResidual`, `Papers.arxiv_2605_19896.romPrimalResidual`,
  `Papers.arxiv_2605_19896.primalResidual_fomPrimal_eq_zero`,
  `Papers.arxiv_2605_19896.romPrimalResidual_orthog`,
  `Papers.arxiv_2605_19896.romPrimalResidual_eq_zero_of_mem_range`: primal residual operator
  (`\eqref{eq:primal_residual}`) and Galerkin orthogonality.
* `Papers.arxiv_2605_19896.dualNormHh`, `Papers.arxiv_2605_19896.abs_dotProduct_le_dualNormHh`,
  `Papers.arxiv_2605_19896.exists_dualNormHh_attainment`: discrete $H_h'$ dual norm and sharp
  Riesz duality.
* `Papers.arxiv_2605_19896.primalErrorU`, `Papers.arxiv_2605_19896.primalErrorV`,
  `Papers.arxiv_2605_19896.primalError_system`,
  `Papers.arxiv_2605_19896.primalError_energy_balance`, `Papers.arxiv_2605_19896.energyNormSq`,
  `Papers.arxiv_2605_19896.energyNorm`, `Papers.arxiv_2605_19896.stateErrorEst`,
  `Papers.arxiv_2605_19896.energyNorm_step_le`,
  `Papers.arxiv_2605_19896.energyNorm_primalError_le`,
  `Papers.arxiv_2605_19896.state_apost_error_est_general`,
  `Papers.arxiv_2605_19896.state_apost_error_est`,
  `Papers.arxiv_2605_19896.state_apost_error_est_unit_density`: discrete error equations,
  energy balance, and a posteriori state error estimates (`\eqref{eq:state_apost_error_est}`).
* `Papers.arxiv_2605_19896.tildeStateErrorEst`, `Papers.arxiv_2605_19896.objErrorEst`,
  `Papers.arxiv_2605_19896.tildeStateErrorEst_le_stateErrorEst`,
  `Papers.arxiv_2605_19896.fomJ_sub_romJ_eq`,
  `Papers.arxiv_2605_19896.objective_apost_error_est`,
  `Papers.arxiv_2605_19896.objective_apost_error_est_residual`: quadratic misfit
  decomposition and a posteriori objective error estimates (`\eqref{eq:J_apost_error_est}`).
* `Papers.arxiv_2605_19896.lipschitz_romPrimal_on_compact`,
  `Papers.arxiv_2605_19896.local_error_control_on_compact`: local Lipschitz control of the
  reduced primal trajectory and error estimators on compact trust-region sets.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.19896v2`), Section 3.2.1, Section 4
(`main.tex:1049-1054`), and Appendix A.1--A.2.

## Formalization Notes

* State and energy scaling (`main.tex:968-1014`, `1528`, `1644`): `\eqref{eq:error_eqs_fixed}`
  omits `\rho > 0` from `\eqref{eq:primal_residual}` and sets `e^0 = \dot{e}^0 = 0`, while
  `\eqref{eq:J_apost_error_est}` writes `\tilde{\Delta}^{\mathrm{pr}}(q_r) \le
  \Delta^{\mathrm{pr}}(q_r)` without `\sqrt{\Delta t / \rho}`. Here `state_apost_error_est_general`,
  `state_apost_error_est`, and `tildeStateErrorEst_le_stateErrorEst` retain exact `\rho > 0`,
  `\Delta t > 0`, and initial error terms, while `state_apost_error_est_unit_density` recovers
  `\eqref{eq:state_apost_error_est}` verbatim when `\rho = 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_19896

open Matrix
open scoped InnerProductSpace Matrix Topology

/-! ### 1. Primal Residual Operator & Discrete $H_h'$ Dual Norm -/

section PrimalResidualAndDualNorm

/-- Discrete primal residual operator
`r^k_{pr}(u, \dot{u}; q) = R^{k-1+\zeta}_{1,h} - A_h(q) u^{k-1+\zeta} -
(\rho / \Delta t) M_H (\dot{u}^k - \dot{u}^{k-1})` (`\eqref{eq:primal_residual}`,
`main.tex:948-956`). -/
def primalResidual (F : FOMData) (q : Fin F.N_Q → ℝ)
    (u v : Fin (F.K + 1) → (Fin F.N_V → ℝ)) (k : Fin F.K) : Fin F.N_V → ℝ :=
  zetaStep F.ζ (F.l_h k.castSucc) (F.l_h k.succ) -
    A_h F q *ᵥ zetaStep F.ζ (u k.castSucc) (u k.succ) -
    (F.ρ / F.dt) • (F.M_H *ᵥ (v k.succ - v k.castSucc))

/-- Reduced-order primal residual `r^k_{pr}(\Psi_V u_r, \Psi_V \dot{u}_r; \Psi_Q q_r)`
evaluated on the lifted ROM trajectory. -/
def romPrimalResidual (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q)
    (k : Fin F.K) : Fin F.N_V → ℝ :=
  primalResidual F (R.liftQ q_r).ofLp (romLiftedU F R q_r) (romLiftedV F R q_r) k

lemma primalResidual_def (F : FOMData) (q : Fin F.N_Q → ℝ)
    (u v : Fin (F.K + 1) → (Fin F.N_V → ℝ)) (k : Fin F.K) :
    primalResidual F q u v k =
      zetaStep F.ζ (F.l_h k.castSucc) (F.l_h k.succ) -
        A_h F q *ᵥ zetaStep F.ζ (u k.castSucc) (u k.succ) -
        (F.ρ / F.dt) • (F.M_H *ᵥ (v k.succ - v k.castSucc)) := by rfl

lemma romPrimalResidual_def (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) (k : Fin F.K) :
    romPrimalResidual F R q_r k =
      primalResidual F (R.liftQ q_r).ofLp (romLiftedU F R q_r) (romLiftedV F R q_r) k := by rfl

/-- Vanishing of `primalResidual` on the exact full-order primal trajectory
`(fomPrimalU, fomPrimalV)`. -/
theorem primalResidual_fomPrimal_eq_zero {F : FOMData} (hdt : F.dt ≠ 0)
    {q : Fin F.N_Q → ℝ} (hS : IsUnit (S_h F q F.ζ)) (k : Fin F.K) :
    primalResidual F q (fomPrimalU F q) (fomPrimalV F q) k = 0 := by
  have hode := isFOMPrimalODE_fomPrimal (F := F) (q := WithLp.toLp 2 q) hdt hS
  rw [isFOMPrimalODE_iff, isPrimalODE_iff] at hode
  have hk := (hode.2.2 k).1
  rw [primalResidual_def, ← fomPrimalForcing_def]
  ext i
  have hki := congr_fun hk i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at hki ⊢
  linarith

/-- Galerkin orthogonality of `romPrimalResidual` against the reduced state basis `\Psi_V`. -/
theorem romPrimalResidual_orthog {F : FOMData} (hdt : F.dt ≠ 0) (R : RBData F)
    {q_r : Q_h R.n_Q} (hS : IsUnit (S_h (romAsFOM F R) q_r.ofLp F.ζ)) (k : Fin F.K) :
    R.Ψ_Vᵀ *ᵥ romPrimalResidual F R q_r k = 0 := by
  have hgal := romPrimal_galerkin_orthogonality hdt R hS k
  have hneg : romPrimalResidual F R q_r k =
      -((F.ρ / F.dt) • F.M_H *ᵥ (romLiftedV F R q_r k.succ - romLiftedV F R q_r k.castSucc) +
        A_h F (R.liftQ q_r).ofLp *ᵥ zetaStep F.ζ (romLiftedU F R q_r k.castSucc)
          (romLiftedU F R q_r k.succ) -
        fomPrimalForcing F k) := by
    rw [romPrimalResidual_def, primalResidual_def, ← fomPrimalForcing_def, ← smul_mulVec]; abel
  rw [hneg, mulVec_neg, hgal, neg_zero]

/-- Vanishing of `romPrimalResidual` under exact full-order primal snapshot inclusion. -/
theorem romPrimalResidual_eq_zero_of_mem_range {F : FOMData} (hdt : F.dt ≠ 0) (hζ : F.ζ ≠ 0)
    {R : RBData F} {q_r : Q_h R.n_Q}
    (hS_fom : IsUnit (S_h F (R.liftQ q_r).ofLp F.ζ))
    (hS_rom : IsUnit (S_h (romAsFOM F R) q_r.ofLp F.ζ))
    (hu0 : R.liftV R.u0_r = F.u₀) (hv0 : R.liftV R.v0_r = F.v₀)
    (hu_mem : ∀ k : Fin (F.K + 1), fomPrimalU F (R.liftQ q_r).ofLp k ∈ Set.range R.liftV)
    (k : Fin F.K) :
    romPrimalResidual F R q_r k = 0 := by
  have htraj := (romLifted_eq_fomPrimal_of_mem_range hdt hζ hS_fom hS_rom hu0 hv0 hu_mem).1
  have hu : romLiftedU F R q_r = fomPrimalU F (R.liftQ q_r).ofLp := funext fun j ↦ (htraj j).1
  have hv : romLiftedV F R q_r = fomPrimalV F (R.liftQ q_r).ofLp := funext fun j ↦ (htraj j).2
  rw [romPrimalResidual_def, hu, hv]
  exact primalResidual_fomPrimal_eq_zero hdt hS_fom k

private lemma posDef_inv_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosDef) : M⁻¹.PosDef := by
  have hsymm_inv : M⁻¹.IsSymm := by
    rw [IsSymm, transpose_nonsing_inv, (isHermitian_iff_isSymm.mp hM.isHermitian).eq]
  refine .of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsymm_inv) fun x hx ↦ ?_
  have hmul : M *ᵥ (M⁻¹ *ᵥ x) = x := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hM.isUnit), one_mulVec]
  have hy_ne : M⁻¹ *ᵥ x ≠ 0 := fun h0 ↦ hx (by rw [← hmul, h0, mulVec_zero])
  have hpos := hM.dotProduct_mulVec_pos hy_ne
  simp only [star_trivial, hmul, dotProduct_comm (M⁻¹ *ᵥ x) x] at hpos ⊢
  exact hpos

private lemma abs_mInner_le_sqrt_mNormSq {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) (x y : n → ℝ) :
    |mInner M x y| ≤ Real.sqrt (mNormSq M x) * Real.sqrt (mNormSq M y) := by
  have hsymm : M.IsSymm := isHermitian_iff_isSymm.mp hM.isHermitian
  have hquad : ∀ t : ℝ, 0 ≤ mNormSq M x + 2 * t * mInner M x y + t ^ 2 * mNormSq M y := fun t ↦ by
    have h0 := mNormSq_nonneg hM (x + t • y)
    rw [mNormSq_add hsymm, mInner_smul_right, mNormSq_smul] at h0; linarith
  have hsq : mInner M x y ^ 2 ≤ mNormSq M x * mNormSq M y := by
    by_cases hy : mNormSq M y = 0
    · by_contra hlt; push Not at hlt
      have hm_ne : mInner M x y ≠ 0 := fun h0 ↦ by simp [h0, hy] at hlt
      have ht := hquad (-(mNormSq M x + 1) / (2 * mInner M x y))
      have htsimp : 2 * (-(mNormSq M x + 1) / (2 * mInner M x y)) * mInner M x y =
          -(mNormSq M x + 1) := by field_simp [hm_ne]
      rw [hy, mul_zero, add_zero, htsimp] at ht; linarith
    · have hy_pos : 0 < mNormSq M y := lt_of_le_of_ne (mNormSq_nonneg hM y) (Ne.symm hy)
      have hmul := mul_nonneg (hquad (-mInner M x y / mNormSq M y)) hy_pos.le
      have hcalc : (mNormSq M x + 2 * (-mInner M x y / mNormSq M y) * mInner M x y +
          (-mInner M x y / mNormSq M y) ^ 2 * mNormSq M y) * mNormSq M y =
          mNormSq M x * mNormSq M y - mInner M x y ^ 2 := by field_simp [hy]; ring
      linarith
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (mNormSq_nonneg hM x)] at h1

private lemma sqrt_mNormSq_add_le {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) (x y : n → ℝ) :
    Real.sqrt (mNormSq M (x + y)) ≤ Real.sqrt (mNormSq M x) + Real.sqrt (mNormSq M y) := by
  have hsymm : M.IsSymm := isHermitian_iff_isSymm.mp hM.isHermitian
  have hcs := abs_mInner_le_sqrt_mNormSq hM x y
  have hx := Real.sq_sqrt (mNormSq_nonneg hM x)
  have hy := Real.sq_sqrt (mNormSq_nonneg hM y)
  have hle : mNormSq M (x + y) ≤ (Real.sqrt (mNormSq M x) + Real.sqrt (mNormSq M y)) ^ 2 := by
    rw [mNormSq_add hsymm]; nlinarith [le_abs_self (mInner M x y)]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hle⟩

/-- Discrete dual `H_h'` norm `\|r\|_{H_h'} = \sqrt{r^\top M_H^{-1} r}` (`main.tex:988`,
`1603-1606`). -/
def dualNormHh (F : FOMData) (r : Fin F.N_V → ℝ) : ℝ := Real.sqrt (mNormSq F.M_H⁻¹ r)

lemma dualNormHh_def (F : FOMData) (r : Fin F.N_V → ℝ) :
    dualNormHh F r = Real.sqrt (mNormSq F.M_H⁻¹ r) := by rfl

lemma dualNormHh_nonneg (F : FOMData) (r : Fin F.N_V → ℝ) : 0 ≤ dualNormHh F r :=
  Real.sqrt_nonneg _

@[simp] lemma dualNormHh_zero (F : FOMData) : dualNormHh F 0 = 0 := by simp [dualNormHh_def]

@[simp] lemma dualNormHh_neg (F : FOMData) (r : Fin F.N_V → ℝ) :
    dualNormHh F (-r) = dualNormHh F r := by simp [dualNormHh_def]

lemma dualNormHh_smul (F : FOMData) (c : ℝ) (r : Fin F.N_V → ℝ) :
    dualNormHh F (c • r) = |c| * dualNormHh F r := by
  rw [dualNormHh_def, mNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← dualNormHh_def]

/-- Definiteness of `dualNormHh` when `F.M_H` is positive definite. -/
theorem dualNormHh_eq_zero_iff {F : FOMData} (hMH : F.M_H.PosDef) (r : Fin F.N_V → ℝ) :
    dualNormHh F r = 0 ↔ r = 0 := by
  have hinv := posDef_inv_of_posDef hMH
  rw [dualNormHh_def, Real.sqrt_eq_zero (mNormSq_nonneg hinv.posSemidef r),
    mNormSq_eq_zero_iff hinv]

/-- Triangle inequality for `dualNormHh` when `F.M_H` is positive definite. -/
theorem dualNormHh_add_le {F : FOMData} (hMH : F.M_H.PosDef) (r₁ r₂ : Fin F.N_V → ℝ) :
    dualNormHh F (r₁ + r₂) ≤ dualNormHh F r₁ + dualNormHh F r₂ :=
  sqrt_mNormSq_add_le (posDef_inv_of_posDef hMH).posSemidef r₁ r₂

/-- Reverse triangle inequality for `dualNormHh` when `F.M_H` is positive definite. -/
theorem dualNormHh_sub_le_norm {F : FOMData} (hMH : F.M_H.PosDef) (r₁ r₂ : Fin F.N_V → ℝ) :
    |dualNormHh F r₁ - dualNormHh F r₂| ≤ dualNormHh F (r₁ - r₂) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h1 := dualNormHh_add_le hMH (r₁ - r₂) r₂; rw [sub_add_cancel] at h1; linarith
  · have h2 := dualNormHh_add_le hMH (r₂ - r₁) r₁
    rw [sub_add_cancel, ← neg_sub, dualNormHh_neg] at h2; linarith

/-- Sharp Cauchy--Schwarz duality bound `|w ⬝ᵥ r| ≤ \|r\|_{H_h'} \|w\|_{M_H}`
(`main.tex:1603-1606`). -/
theorem abs_dotProduct_le_dualNormHh {F : FOMData} (hMH : F.M_H.PosDef) (w r : Fin F.N_V → ℝ) :
    |dotProduct w r| ≤ dualNormHh F r * Real.sqrt (mNormSq F.M_H w) := by
  have hmul : F.M_H *ᵥ (F.M_H⁻¹ *ᵥ r) = r := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hMH.isUnit), one_mulVec]
  have hinner : dotProduct w r = mInner F.M_H w (F.M_H⁻¹ *ᵥ r) := by rw [mInner_def, hmul]
  have hnorm : mNormSq F.M_H (F.M_H⁻¹ *ᵥ r) = mNormSq F.M_H⁻¹ r := by
    rw [mNormSq_def, mInner_def, hmul, dotProduct_comm, ← mInner_def, ← mNormSq_def]
  rw [hinner, dualNormHh_def, ← hnorm, mul_comm]
  exact abs_mInner_le_sqrt_mNormSq hMH.posSemidef w (F.M_H⁻¹ *ᵥ r)

/-- Exact Riesz attainment for `dualNormHh`: choosing `w = F.M_H⁻¹ *ᵥ r` attains
`w ⬝ᵥ r = \|r\|_{H_h'}^2` with `\|w\|_{M_H} = \|r\|_{H_h'}`. -/
theorem exists_dualNormHh_attainment {F : FOMData} (hMH : F.M_H.PosDef) (r : Fin F.N_V → ℝ) :
    let w := F.M_H⁻¹ *ᵥ r
    dotProduct w r = (dualNormHh F r) ^ 2 ∧ Real.sqrt (mNormSq F.M_H w) = dualNormHh F r := by
  intro w
  have hinv := posDef_inv_of_posDef hMH
  have hmul : F.M_H *ᵥ w = r := by
    dsimp [w]
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hMH.isUnit), one_mulVec]
  have hdot : dotProduct w r = mNormSq F.M_H⁻¹ r := by
    dsimp [w]; rw [dotProduct_comm, ← mInner_def, ← mNormSq_def]
  have hmw : mNormSq F.M_H w = mNormSq F.M_H⁻¹ r := by rw [mNormSq_def, mInner_def, hmul, hdot]
  exact ⟨by rw [hdot, dualNormHh_def, Real.sq_sqrt (mNormSq_nonneg hinv.posSemidef r)],
    by rw [hmw, dualNormHh_def]⟩

end PrimalResidualAndDualNorm

/-! ### 2. Error Equations, Energy Balance & State Error Estimator -/

section StateErrorEstimator

/-- Primal displacement error `e^k = u_h^k(\Psi_Q q_r) - \Psi_V u_r^k(q_r)` (`main.tex:963`). -/
def primalErrorU (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q)
    (k : Fin (F.K + 1)) : Fin F.N_V → ℝ :=
  fomPrimalU F (R.liftQ q_r).ofLp k - romLiftedU F R q_r k

/-- Primal velocity error `\dot{e}^k = \dot{u}_h^k(\Psi_Q q_r) - \Psi_V \dot{u}_r^k(q_r)`
(`main.tex:965`). -/
def primalErrorV (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q)
    (k : Fin (F.K + 1)) : Fin F.N_V → ℝ :=
  fomPrimalV F (R.liftQ q_r).ofLp k - romLiftedV F R q_r k

lemma primalErrorU_def (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) (k : Fin (F.K + 1)) :
    primalErrorU F R q_r k = fomPrimalU F (R.liftQ q_r).ofLp k - romLiftedU F R q_r k := by rfl

lemma primalErrorV_def (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) (k : Fin (F.K + 1)) :
    primalErrorV F R q_r k = fomPrimalV F (R.liftQ q_r).ofLp k - romLiftedV F R q_r k := by rfl

@[simp] lemma primalErrorU_zero (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) :
    primalErrorU F R q_r 0 = F.u₀ - R.liftV R.u0_r := by simp [primalErrorU_def]

@[simp] lemma primalErrorV_zero (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) :
    primalErrorV F R q_r 0 = F.v₀ - R.liftV R.v0_r := by simp [primalErrorV_def]

/-- Exact discrete error evolution system (`\eqref{eq:error_eqs_fixed}`, `main.tex:1526-1534`,
retaining the physical density factor `F.ρ`). -/
theorem primalError_system {F : FOMData} (hdt : F.dt ≠ 0) (R : RBData F) {q_r : Q_h R.n_Q}
    (hS_fom : IsUnit (S_h F (R.liftQ q_r).ofLp F.ζ))
    (hS_rom : IsUnit (S_h (romAsFOM F R) q_r.ofLp F.ζ)) (k : Fin F.K) :
    (F.ρ / F.dt) • (F.M_H *ᵥ (primalErrorV F R q_r k.succ - primalErrorV F R q_r k.castSucc)) +
        A_h F (R.liftQ q_r).ofLp *ᵥ
          zetaStep F.ζ (primalErrorU F R q_r k.castSucc) (primalErrorU F R q_r k.succ) =
      romPrimalResidual F R q_r k ∧
    (1 / F.dt) • (primalErrorU F R q_r k.succ - primalErrorU F R q_r k.castSucc) =
      zetaStep F.ζ (primalErrorV F R q_r k.castSucc) (primalErrorV F R q_r k.succ) := by
  have hfom := isFOMPrimalODE_fomPrimal (F := F) (q := R.liftQ q_r) hdt hS_fom
  rw [isFOMPrimalODE_iff, isPrimalODE_iff] at hfom
  obtain ⟨hf1, hf2⟩ := hfom.2.2 k
  have hrom2 := romLifted_vel_disp_step hdt R hS_rom k
  refine ⟨?_, ?_⟩
  · rw [romPrimalResidual_def, primalResidual_def, primalErrorU_def, primalErrorU_def,
      primalErrorV_def, primalErrorV_def]
    have hv_sub : fomPrimalV F (R.liftQ q_r).ofLp k.succ - romLiftedV F R q_r k.succ -
        (fomPrimalV F (R.liftQ q_r).ofLp k.castSucc - romLiftedV F R q_r k.castSucc) =
        (fomPrimalV F (R.liftQ q_r).ofLp k.succ - fomPrimalV F (R.liftQ q_r).ofLp k.castSucc) -
          (romLiftedV F R q_r k.succ - romLiftedV F R q_r k.castSucc) := by abel
    rw [hv_sub, zetaStep_sub, mulVec_sub, mulVec_sub, smul_sub]
    ext i
    have hf1i := congr_fun hf1 i
    simp only [fomPrimalForcing_def, mulVec_sub, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply] at hf1i ⊢
    linarith
  · rw [primalErrorU_def, primalErrorU_def, primalErrorV_def, primalErrorV_def]
    have hu_sub : fomPrimalU F (R.liftQ q_r).ofLp k.succ - romLiftedU F R q_r k.succ -
        (fomPrimalU F (R.liftQ q_r).ofLp k.castSucc - romLiftedU F R q_r k.castSucc) =
        (fomPrimalU F (R.liftQ q_r).ofLp k.succ - fomPrimalU F (R.liftQ q_r).ofLp k.castSucc) -
          (romLiftedU F R q_r k.succ - romLiftedU F R q_r k.castSucc) := by abel
    rw [hu_sub, smul_sub, hf2, hrom2, zetaStep_sub]

/-- Exact discrete energy balance (`\eqref{eq:energy_balance_fixed}`, `main.tex:1545-1551`,
retaining `F.ρ`). -/
theorem primalError_energy_balance {F : FOMData} (hdt : F.dt ≠ 0) (R : RBData F)
    {q_r : Q_h R.n_Q} (hA : (A_h F (R.liftQ q_r).ofLp).IsSymm)
    (hS_fom : IsUnit (S_h F (R.liftQ q_r).ofLp F.ζ))
    (hS_rom : IsUnit (S_h (romAsFOM F R) q_r.ofLp F.ζ)) (k : Fin F.K) :
    (F.ρ / F.dt) * mInner F.M_H
        (zetaStep F.ζ (primalErrorV F R q_r k.castSucc) (primalErrorV F R q_r k.succ))
        (primalErrorV F R q_r k.succ - primalErrorV F R q_r k.castSucc) +
      (1 / F.dt) * mInner (A_h F (R.liftQ q_r).ofLp)
        (zetaStep F.ζ (primalErrorU F R q_r k.castSucc) (primalErrorU F R q_r k.succ))
        (primalErrorU F R q_r k.succ - primalErrorU F R q_r k.castSucc) =
      dotProduct (zetaStep F.ζ (primalErrorV F R q_r k.castSucc) (primalErrorV F R q_r k.succ))
        (romPrimalResidual F R q_r k) := by
  obtain ⟨he1, he2⟩ := primalError_system hdt R hS_fom hS_rom k
  have hdot := congr_arg
    (dotProduct (zetaStep F.ζ (primalErrorV F R q_r k.castSucc) (primalErrorV F R q_r k.succ))) he1
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, ← mInner_def, ← mInner_def] at hdot
  have hstiff : mInner (A_h F (R.liftQ q_r).ofLp)
      (zetaStep F.ζ (primalErrorV F R q_r k.castSucc) (primalErrorV F R q_r k.succ))
      (zetaStep F.ζ (primalErrorU F R q_r k.castSucc) (primalErrorU F R q_r k.succ)) =
      (1 / F.dt) * mInner (A_h F (R.liftQ q_r).ofLp)
        (zetaStep F.ζ (primalErrorU F R q_r k.castSucc) (primalErrorU F R q_r k.succ))
        (primalErrorU F R q_r k.succ - primalErrorU F R q_r k.castSucc) := by
    rw [mInner_symm hA, ← he2, mInner_smul_right]
  rwa [hstiff] at hdot

/-- Squared physical discrete energy norm `\|(u_k, v_k)\|_E^2 = \rho \|v_k\|_{M_H}^2 +
\|u_k\|_{A_h(q)}^2` (`main.tex:974-979`, `1588-1593`). -/
def energyNormSq (F : FOMData) (q : Fin F.N_Q → ℝ) (u_k v_k : Fin F.N_V → ℝ) : ℝ :=
  F.ρ * mNormSq F.M_H v_k + mNormSq (A_h F q) u_k

/-- Physical discrete energy norm `\|(u_k, v_k)\|_E` (`main.tex:974-979`). -/
def energyNorm (F : FOMData) (q : Fin F.N_Q → ℝ) (u_k v_k : Fin F.N_V → ℝ) : ℝ :=
  Real.sqrt (energyNormSq F q u_k v_k)

/-- Residual-based a posteriori primal state error estimator `\Delta^{\mathrm{pr}}(q_r)`
(`main.tex:982-990`). -/
def stateErrorEst (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) : ℝ :=
  2 * Real.sqrt (∑ k : Fin F.K,
    (F.dt * ∑ k' ∈ Finset.univ.filter (· ≤ k), dualNormHh F (romPrimalResidual F R q_r k')) ^ 2)

lemma energyNormSq_def (F : FOMData) (q : Fin F.N_Q → ℝ) (u_k v_k : Fin F.N_V → ℝ) :
    energyNormSq F q u_k v_k = F.ρ * mNormSq F.M_H v_k + mNormSq (A_h F q) u_k := by rfl

lemma energyNorm_def (F : FOMData) (q : Fin F.N_Q → ℝ) (u_k v_k : Fin F.N_V → ℝ) :
    energyNorm F q u_k v_k = Real.sqrt (energyNormSq F q u_k v_k) := by rfl

lemma stateErrorEst_def (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) :
    stateErrorEst F R q_r = 2 * Real.sqrt (∑ k : Fin F.K,
      (F.dt * ∑ k' ∈ Finset.univ.filter (· ≤ k),
        dualNormHh F (romPrimalResidual F R q_r k')) ^ 2) := by rfl

lemma energyNormSq_nonneg {F : FOMData} (hρ : 0 ≤ F.ρ) (hMH : F.M_H.PosSemidef)
    {q : Fin F.N_Q → ℝ} (hAq : (A_h F q).PosSemidef) (u_k v_k : Fin F.N_V → ℝ) :
    0 ≤ energyNormSq F q u_k v_k :=
  add_nonneg (mul_nonneg hρ (mNormSq_nonneg hMH v_k)) (mNormSq_nonneg hAq u_k)

lemma energyNorm_nonneg (F : FOMData) (q : Fin F.N_Q → ℝ) (u_k v_k : Fin F.N_V → ℝ) :
    0 ≤ energyNorm F q u_k v_k := Real.sqrt_nonneg _

lemma stateErrorEst_nonneg (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) :
    0 ≤ stateErrorEst F R q_r := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

@[simp] lemma energyNormSq_zero (F : FOMData) (q : Fin F.N_Q → ℝ) :
    energyNormSq F q 0 0 = 0 := by simp [energyNormSq_def]

@[simp] lemma energyNorm_zero (F : FOMData) (q : Fin F.N_Q → ℝ) :
    energyNorm F q 0 0 = 0 := by simp [energyNorm_def]

/-- Single-step discrete energy norm bound for the primal error (`main.tex:1596-1643`). -/
theorem energyNorm_step_le {F : FOMData} (hdt : 0 < F.dt) (hζ : F.ζ ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hρ : 0 < F.ρ) (hMH : F.M_H.PosDef) (R : RBData F) {q_r : Q_h R.n_Q}
    (hAq : (A_h F (R.liftQ q_r).ofLp).PosSemidef)
    (hS_rom : IsUnit (S_h (romAsFOM F R) q_r.ofLp F.ζ)) (k : Fin F.K) :
    let q := (R.liftQ q_r).ofLp
    energyNorm F q (primalErrorU F R q_r k.succ) (primalErrorV F R q_r k.succ) -
      energyNorm F q (primalErrorU F R q_r k.castSucc) (primalErrorV F R q_r k.castSucc) ≤
      (2 * F.dt / Real.sqrt F.ρ) * dualNormHh F (romPrimalResidual F R q_r k) := by
  intro q
  have hζ0 : 0 ≤ F.ζ := by linarith [hζ.1]
  have hS_fom : IsUnit (S_h F q F.ζ) := (S_h_posDef hρ hMH hAq (mul_nonneg hζ0 hζ0)).isUnit
  have hMH_symm : F.M_H.IsSymm := isHermitian_iff_isSymm.mp hMH.isHermitian
  have hA_symm : (A_h F q).IsSymm := isHermitian_iff_isSymm.mp hAq.isHermitian
  have hbal := primalError_energy_balance hdt.ne' R hA_symm hS_fom hS_rom k
  let e_u0 := primalErrorU F R q_r k.castSucc; let e_u1 := primalErrorU F R q_r k.succ
  let e_v0 := primalErrorV F R q_r k.castSucc; let e_v1 := primalErrorV F R q_r k.succ
  let E0 := energyNorm F q e_u0 e_v0; let E1 := energyNorm F q e_u1 e_v1
  have hv_lb := half_mNormSq_sub_le_mInner_sub_zetaStep hMH.posSemidef hζ.1 e_v0 e_v1
  have hu_lb := half_mNormSq_sub_le_mInner_sub_zetaStep hAq hζ.1 e_u0 e_u1
  rw [mInner_symm hMH_symm] at hv_lb; rw [mInner_symm hA_symm] at hu_lb
  have hstep_sq : E1 ^ 2 - E0 ^ 2 ≤
      2 * F.dt * dotProduct (zetaStep F.ζ e_v0 e_v1) (romPrimalResidual F R q_r k) := by
    have hE0_sq : E0 ^ 2 = energyNormSq F q e_u0 e_v0 :=
      Real.sq_sqrt (energyNormSq_nonneg hρ.le hMH.posSemidef hAq e_u0 e_v0)
    have hE1_sq : E1 ^ 2 = energyNormSq F q e_u1 e_v1 :=
      Real.sq_sqrt (energyNormSq_nonneg hρ.le hMH.posSemidef hAq e_u1 e_v1)
    have hbal_dt := congr_arg (2 * F.dt * ·) hbal
    have hsc1 : 2 * F.dt * (F.ρ / F.dt * mInner F.M_H (zetaStep F.ζ e_v0 e_v1) (e_v1 - e_v0)) =
        2 * F.ρ * mInner F.M_H (zetaStep F.ζ e_v0 e_v1) (e_v1 - e_v0) := by field_simp [hdt.ne']
    have hsc2 : 2 * F.dt * (1 / F.dt * mInner (A_h F q) (zetaStep F.ζ e_u0 e_u1) (e_u1 - e_u0)) =
        2 * mInner (A_h F q) (zetaStep F.ζ e_u0 e_u1) (e_u1 - e_u0) := by field_simp [hdt.ne']
    rw [mul_add, hsc1, hsc2] at hbal_dt
    rw [hE1_sq, hE0_sq, energyNormSq_def, energyNormSq_def]
    nlinarith [mul_le_mul_of_nonneg_left hv_lb hρ.le]
  have hv_norm_le : Real.sqrt F.ρ * Real.sqrt (mNormSq F.M_H (zetaStep F.ζ e_v0 e_v1)) ≤
      E0 + E1 := by
    have htri := sqrt_mNormSq_add_le hMH.posSemidef ((1 - F.ζ) • e_v0) (F.ζ • e_v1)
    rw [← zetaStep_def, mNormSq_smul, mNormSq_smul, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [hζ.2]), Real.sqrt_sq hζ0] at htri
    have hv0_le : Real.sqrt F.ρ * Real.sqrt (mNormSq F.M_H e_v0) ≤ E0 := by
      rw [← Real.sqrt_mul hρ.le]
      exact Real.sqrt_le_sqrt (by rw [energyNormSq_def]; linarith [mNormSq_nonneg hAq e_u0])
    have hv1_le : Real.sqrt F.ρ * Real.sqrt (mNormSq F.M_H e_v1) ≤ E1 := by
      rw [← Real.sqrt_mul hρ.le]
      exact Real.sqrt_le_sqrt (by rw [energyNormSq_def]; linarith [mNormSq_nonneg hAq e_u1])
    have h1z : 1 - F.ζ ≤ 1 := by linarith [hζ.1]
    have hz1 : F.ζ ≤ 1 := hζ.2
    have htri_one : Real.sqrt (mNormSq F.M_H (zetaStep F.ζ e_v0 e_v1)) ≤
        Real.sqrt (mNormSq F.M_H e_v0) + Real.sqrt (mNormSq F.M_H e_v1) := by
      nlinarith [Real.sqrt_nonneg (mNormSq F.M_H e_v0), Real.sqrt_nonneg (mNormSq F.M_H e_v1)]
    have hmul := mul_le_mul_of_nonneg_left htri_one (Real.sqrt_nonneg F.ρ); linarith
  have hsqrt_pos : 0 < Real.sqrt F.ρ := Real.sqrt_pos.mpr hρ
  have hdual := (le_abs_self _).trans
    (abs_dotProduct_le_dualNormHh hMH (zetaStep F.ζ e_v0 e_v1) (romPrimalResidual F R q_r k))
  have hv_div : Real.sqrt (mNormSq F.M_H (zetaStep F.ζ e_v0 e_v1)) ≤ (E1 + E0) / Real.sqrt F.ρ :=
    (le_div_iff₀ hsqrt_pos).mpr (by linarith)
  have hrhs_bound : 2 * F.dt * dotProduct (zetaStep F.ζ e_v0 e_v1) (romPrimalResidual F R q_r k) ≤
      ((2 * F.dt / Real.sqrt F.ρ) * dualNormHh F (romPrimalResidual F R q_r k)) * (E1 + E0) := by
    have hp := mul_le_mul_of_nonneg_left
      (hdual.trans (mul_le_mul_of_nonneg_left hv_div (dualNormHh_nonneg _ _)))
      (by positivity : 0 ≤ 2 * F.dt)
    exact hp.trans_eq (by ring)
  have hprod_le : (E1 - E0) * (E1 + E0) ≤
      ((2 * F.dt / Real.sqrt F.ρ) * dualNormHh F (romPrimalResidual F R q_r k)) * (E1 + E0) := by
    linarith [show (E1 - E0) * (E1 + E0) = E1 ^ 2 - E0 ^ 2 by ring]
  change E1 - E0 ≤ (2 * F.dt / Real.sqrt F.ρ) * dualNormHh F (romPrimalResidual F R q_r k)
  rcases eq_or_lt_of_le (add_nonneg (energyNorm_nonneg F q e_u1 e_v1)
      (energyNorm_nonneg F q e_u0 e_v0)) with hsum0 | hsum_pos
  · have hE0_0 : E0 = 0 := by
      linarith [energyNorm_nonneg F q e_u0 e_v0, energyNorm_nonneg F q e_u1 e_v1]
    have hE1_0 : E1 = 0 := by
      linarith [energyNorm_nonneg F q e_u0 e_v0, energyNorm_nonneg F q e_u1 e_v1]
    rw [hE1_0, hE0_0, sub_zero]
    exact mul_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _)) (dualNormHh_nonneg _ _)
  · exact le_of_mul_le_mul_right hprod_le hsum_pos

/-- Pointwise-in-time discrete energy error bound (`\eqref{eq:pointwise_bound_fixed}`,
`main.tex:1646-1650`, generalized to arbitrary initial error `(e^0, \dot{e}^0)` and density
`F.ρ > 0`). -/
theorem energyNorm_primalError_le {F : FOMData} (hdt : 0 < F.dt)
    (hζ : F.ζ ∈ Set.Icc (1 / 2 : ℝ) 1) (hρ : 0 < F.ρ) (hMH : F.M_H.PosDef) (R : RBData F)
    {q_r : Q_h R.n_Q} (hAq : (A_h F (R.liftQ q_r).ofLp).PosSemidef)
    (hS_rom : IsUnit (S_h (romAsFOM F R) q_r.ofLp F.ζ)) (k : Fin F.K) :
    let q := (R.liftQ q_r).ofLp
    energyNorm F q (primalErrorU F R q_r k.succ) (primalErrorV F R q_r k.succ) ≤
      energyNorm F q (primalErrorU F R q_r 0) (primalErrorV F R q_r 0) +
        (2 * F.dt / Real.sqrt F.ρ) *
          ∑ k' ∈ Finset.univ.filter (· ≤ k), dualNormHh F (romPrimalResidual F R q_r k') := by
  intro q
  have hind : ∀ m : ℕ, ∀ hm : m < F.K,
      energyNorm F q (primalErrorU F R q_r ⟨m + 1, Nat.succ_lt_succ hm⟩)
          (primalErrorV F R q_r ⟨m + 1, Nat.succ_lt_succ hm⟩) ≤
        energyNorm F q (primalErrorU F R q_r 0) (primalErrorV F R q_r 0) +
          (2 * F.dt / Real.sqrt F.ρ) *
            ∑ k' ∈ Finset.univ.filter (· ≤ (⟨m, hm⟩ : Fin F.K)),
              dualNormHh F (romPrimalResidual F R q_r k') := by
    intro m; induction m with
    | zero =>
      intro hm; let k0 : Fin F.K := ⟨0, hm⟩
      have h0 := energyNorm_step_le hdt hζ hρ hMH R hAq hS_rom k0
      have hfilt : Finset.univ.filter (· ≤ k0) = {k0} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hj ↦ Fin.ext (Nat.eq_zero_of_le_zero hj), fun hj ↦ by rw [hj]⟩
      rw [hfilt, Finset.sum_singleton]
      change energyNorm F q (primalErrorU F R q_r k0.succ) (primalErrorV F R q_r k0.succ) ≤ _
      have hcast : k0.castSucc = 0 := rfl; rw [hcast] at h0; linarith
    | succ m ih =>
      intro hm; have hm_lt : m < F.K := Nat.lt_of_succ_lt hm
      let km : Fin F.K := ⟨m, hm_lt⟩; let km1 : Fin F.K := ⟨m + 1, hm⟩
      have hstep := energyNorm_step_le hdt hζ hρ hMH R hAq hS_rom km1
      have hprev := ih hm_lt
      have hfilt : Finset.univ.filter (· ≤ km1) = insert km1 (Finset.univ.filter (· ≤ km)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, Fin.ext_iff]; change j.1 ≤ m + 1 ↔ j.1 = m + 1 ∨ j.1 ≤ m; omega
      have hnotmem : km1 ∉ Finset.univ.filter (· ≤ km) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        change ¬ (m + 1 ≤ m); omega
      rw [hfilt, Finset.sum_insert hnotmem, mul_add]
      have hlink : km1.castSucc = ⟨m + 1, Nat.succ_lt_succ hm_lt⟩ := rfl
      change energyNorm F q (primalErrorU F R q_r km1.succ) (primalErrorV F R q_r km1.succ) ≤ _
      rw [hlink] at hstep; linarith
  exact hind k.1 k.2

private lemma sqrt_sum_add_sq_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have hcs := Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq s a b)
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hcs
  have ha := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ s) ↦ sq_nonneg (a i))
  have hb := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ s) ↦ sq_nonneg (b i))
  have hle : ∑ i ∈ s, (a i + b i) ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2)) ^ 2 := by
    have hexp : ∑ i ∈ s, (a i + b i) ^ 2 =
        (∑ i ∈ s, a i ^ 2) + 2 * (∑ i ∈ s, a i * b i) + (∑ i ∈ s, b i ^ 2) := by
      simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
      exact congrArg (· + ∑ i ∈ s, b i ^ 2) (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring))
    rw [hexp]; nlinarith [le_abs_self (∑ i ∈ s, a i * b i)]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hle⟩

/-- **General a posteriori primal state error bound** (`main.tex:959-992`, retaining general
initial error `(e^0, \dot{e}^0)` and physical density `F.ρ > 0`). -/
theorem state_apost_error_est_general {F : FOMData} (hdt : 0 < F.dt)
    (hζ : F.ζ ∈ Set.Icc (1 / 2 : ℝ) 1) (hρ : 0 < F.ρ) (hMH : F.M_H.PosDef) (R : RBData F)
    {q_r : Q_h R.n_Q} (hAq : (A_h F (R.liftQ q_r).ofLp).PosSemidef)
    (hS_rom : IsUnit (S_h (romAsFOM F R) q_r.ofLp F.ζ)) :
    let q := (R.liftQ q_r).ofLp
    Real.sqrt (∑ k : Fin F.K,
      energyNormSq F q (primalErrorU F R q_r k.succ) (primalErrorV F R q_r k.succ)) ≤
      Real.sqrt F.K * energyNorm F q (primalErrorU F R q_r 0) (primalErrorV F R q_r 0) +
        (1 / Real.sqrt F.ρ) * stateErrorEst F R q_r := by
  intro q
  let a : Fin F.K → ℝ := fun _ ↦ energyNorm F q (primalErrorU F R q_r 0) (primalErrorV F R q_r 0)
  let b : Fin F.K → ℝ := fun k ↦ (2 * F.dt / Real.sqrt F.ρ) *
    ∑ k' ∈ Finset.univ.filter (· ≤ k), dualNormHh F (romPrimalResidual F R q_r k')
  have hpt : ∀ k : Fin F.K,
      energyNormSq F q (primalErrorU F R q_r k.succ) (primalErrorV F R q_r k.succ) ≤
        (a k + b k) ^ 2 := fun k ↦ by
    have hsq := pow_le_pow_left₀ (energyNorm_nonneg F q _ _)
      (energyNorm_primalError_le hdt hζ hρ hMH R hAq hS_rom k) 2
    rwa [energyNorm_def, Real.sq_sqrt (energyNormSq_nonneg hρ.le hMH.posSemidef hAq _ _)] at hsq
  have ha_eval : Real.sqrt (∑ k : Fin F.K, a k ^ 2) =
      Real.sqrt F.K * energyNorm F q (primalErrorU F R q_r 0) (primalErrorV F R q_r 0) := by
    simp only [a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.sqrt_mul (Nat.cast_nonneg F.K), Real.sqrt_sq (energyNorm_nonneg _ _ _ _)]
  have hb_eval : Real.sqrt (∑ k : Fin F.K, b k ^ 2) =
      (1 / Real.sqrt F.ρ) * stateErrorEst F R q_r := by
    have hb_eq : ∑ k : Fin F.K, b k ^ 2 = (2 / Real.sqrt F.ρ) ^ 2 * ∑ k : Fin F.K,
        (F.dt * ∑ k' ∈ Finset.univ.filter (· ≤ k),
          dualNormHh F (romPrimalResidual F R q_r k')) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp [b]; ring
    rw [hb_eq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (div_nonneg (by norm_num) (Real.sqrt_nonneg _)), stateErrorEst_def]; ring
  exact (Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ hpt k)).trans
    ((sqrt_sum_add_sq_le Finset.univ a b).trans (by rw [ha_eval, hb_eval]))

/-- **A posteriori primal state error estimate** (`\label{thm:state_apost_error_est}`,
`\eqref{eq:state_apost_error_est}`, `main.tex:959-992`): when the reduced initial state reproduces
`(F.u₀, F.v₀)`, the `L^2`-in-time discrete energy error is bounded by
`(1 / \sqrt{\rho}) \Delta^{\mathrm{pr}}(q_r)`. -/
theorem state_apost_error_est {F : FOMData} (hF : IsWellPosedFOM F) {R : RBData F}
    (hR : IsOrthonormalRB F R) {q_r : Q_h R.n_Q}
    (hAq : (A_h F (R.liftQ q_r).ofLp).PosSemidef)
    (hu0 : R.liftV R.u0_r = F.u₀) (hv0 : R.liftV R.v0_r = F.v₀) :
    Real.sqrt (∑ k : Fin F.K, energyNormSq F (R.liftQ q_r).ofLp
      (primalErrorU F R q_r k.succ) (primalErrorV F R q_r k.succ)) ≤
      (1 / Real.sqrt F.ρ) * stateErrorEst F R q_r := by
  obtain ⟨_, hdt, hζ, hρ, _, hMH, _, _, _, _⟩ := (isWellPosedFOM_def F).mp hF
  have hζ0 : 0 ≤ F.ζ := by linarith [hζ.1]
  have hS_rom : IsUnit (S_h (romAsFOM F R) q_r.ofLp F.ζ) := by
    refine (S_h_posDef (F := romAsFOM F R) hρ (M_Hr_posDef hMH hR) ?_ (mul_nonneg hζ0 hζ0)).isUnit
    rw [A_h_romAsFOM]; rw [ofLp_liftQ] at hAq; exact A_r_posSemidef hAq
  have hgen := state_apost_error_est_general hdt hζ hρ hMH R hAq hS_rom
  have h0 : energyNorm F (R.liftQ q_r).ofLp (primalErrorU F R q_r 0) (primalErrorV F R q_r 0) =
      0 := by simp [hu0, hv0]
  simpa only [h0, mul_zero, zero_add] using hgen

/-- Unit-density specialization (`F.ρ = 1`) matching `\eqref{eq:state_apost_error_est}` verbatim
with prefactor `1`. -/
theorem state_apost_error_est_unit_density {F : FOMData} (hF : IsWellPosedFOM F) (hρ1 : F.ρ = 1)
    {R : RBData F} (hR : IsOrthonormalRB F R) {q_r : Q_h R.n_Q}
    (hAq : (A_h F (R.liftQ q_r).ofLp).PosSemidef)
    (hu0 : R.liftV R.u0_r = F.u₀) (hv0 : R.liftV R.v0_r = F.v₀) :
    Real.sqrt (∑ k : Fin F.K, energyNormSq F (R.liftQ q_r).ofLp
      (primalErrorU F R q_r k.succ) (primalErrorV F R q_r k.succ)) ≤
      stateErrorEst F R q_r := by
  simpa [hρ1] using state_apost_error_est hF hR hAq hu0 hv0

end StateErrorEstimator

/-! ### 3. Objective A Posteriori Error Estimator -/

section ObjectiveErrorEstimator

/-- Stiffness-seminorm primal state error quantity `\tilde{\Delta}^{\mathrm{pr}}(q_r)`
(`main.tex:1010-1014`). -/
def tildeStateErrorEst (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) : ℝ :=
  Real.sqrt (F.dt * ∑ k : Fin F.K,
    mNormSq (A_h F (R.liftQ q_r).ofLp) (primalErrorU F R q_r k.succ))

/-- A posteriori objective error estimator functional
`\Delta^J(q_r, J_{\mathrm{val}}) = (\|\mathcal{C}\|^2 / (2 a_{q_r})) \tilde{\Delta}^2 +
\|\mathcal{C}\| \sqrt{2 J_{\mathrm{val}} / a_{q_r}} \tilde{\Delta}`
(`\eqref{eq:J_apost_error_est}`, `main.tex:998-1007`). -/
def objErrorEst (C_norm a_qr tildeΔ J_val : ℝ) : ℝ :=
  (C_norm ^ 2 / (2 * a_qr)) * tildeΔ ^ 2 +
    C_norm * Real.sqrt (2 * J_val / a_qr) * tildeΔ

lemma tildeStateErrorEst_def (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) :
    tildeStateErrorEst F R q_r = Real.sqrt (F.dt * ∑ k : Fin F.K,
      mNormSq (A_h F (R.liftQ q_r).ofLp) (primalErrorU F R q_r k.succ)) := by rfl

lemma objErrorEst_def (C_norm a_qr tildeΔ J_val : ℝ) :
    objErrorEst C_norm a_qr tildeΔ J_val =
      (C_norm ^ 2 / (2 * a_qr)) * tildeΔ ^ 2 +
        C_norm * Real.sqrt (2 * J_val / a_qr) * tildeΔ := by rfl

lemma tildeStateErrorEst_nonneg (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) :
    0 ≤ tildeStateErrorEst F R q_r := Real.sqrt_nonneg _

@[simp] lemma objErrorEst_zero_delta (C_norm a_qr J_val : ℝ) :
    objErrorEst C_norm a_qr 0 J_val = 0 := by simp [objErrorEst_def]

lemma objErrorEst_mono_delta {C_norm a_qr Δ₁ Δ₂ J_val : ℝ}
    (hC : 0 ≤ C_norm) (ha : 0 < a_qr) (hΔ₁ : 0 ≤ Δ₁) (hΔ : Δ₁ ≤ Δ₂) :
    objErrorEst C_norm a_qr Δ₁ J_val ≤ objErrorEst C_norm a_qr Δ₂ J_val := by
  rw [objErrorEst_def, objErrorEst_def]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΔ₁ hΔ 2)
      (div_nonneg (sq_nonneg _) (by positivity)))
    (mul_le_mul_of_nonneg_left hΔ (mul_nonneg hC (Real.sqrt_nonneg _)))

/-- Bound on `\tilde{\Delta}^{\mathrm{pr}}(q_r)` in terms of `\Delta^{\mathrm{pr}}(q_r)` with
exact `\sqrt{\Delta t / \rho}` scaling (`main.tex:1010-1014`), plus `\tilde{\Delta}^{\mathrm{pr}}
\le \Delta^{\mathrm{pr}}` whenever `F.dt ≤ F.ρ`. -/
theorem tildeStateErrorEst_le_stateErrorEst {F : FOMData} (hF : IsWellPosedFOM F)
    {R : RBData F} (hR : IsOrthonormalRB F R) {q_r : Q_h R.n_Q}
    (hAq : (A_h F (R.liftQ q_r).ofLp).PosSemidef)
    (hu0 : R.liftV R.u0_r = F.u₀) (hv0 : R.liftV R.v0_r = F.v₀) :
    tildeStateErrorEst F R q_r ≤
        Real.sqrt F.dt * (1 / Real.sqrt F.ρ) * stateErrorEst F R q_r ∧
      (F.dt ≤ F.ρ → tildeStateErrorEst F R q_r ≤ stateErrorEst F R q_r) := by
  obtain ⟨_, hdt, _, hρ, _, hMH, _, _, _, _⟩ := (isWellPosedFOM_def F).mp hF
  have hsum_le : ∑ k : Fin F.K,
        mNormSq (A_h F (R.liftQ q_r).ofLp) (primalErrorU F R q_r k.succ) ≤
      ∑ k : Fin F.K, energyNormSq F (R.liftQ q_r).ofLp
        (primalErrorU F R q_r k.succ) (primalErrorV F R q_r k.succ) :=
    Finset.sum_le_sum fun k _ ↦ by
      rw [energyNormSq_def]
      linarith [mul_nonneg hρ.le (mNormSq_nonneg hMH.posSemidef (primalErrorV F R q_r k.succ))]
  have h1 : tildeStateErrorEst F R q_r ≤ Real.sqrt F.dt * Real.sqrt (∑ k : Fin F.K,
      energyNormSq F (R.liftQ q_r).ofLp (primalErrorU F R q_r k.succ)
        (primalErrorV F R q_r k.succ)) := by
    rw [tildeStateErrorEst_def, Real.sqrt_mul hdt.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_le) (Real.sqrt_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left (state_apost_error_est hF hR hAq hu0 hv0)
    (Real.sqrt_nonneg F.dt)
  have hmain : tildeStateErrorEst F R q_r ≤
      Real.sqrt F.dt * (1 / Real.sqrt F.ρ) * stateErrorEst F R q_r := by linarith
  refine ⟨hmain, fun hdt_le ↦ hmain.trans ?_⟩
  have hratio : Real.sqrt F.dt * (1 / Real.sqrt F.ρ) ≤ 1 := by
    rw [mul_one_div, div_le_one (Real.sqrt_pos.mpr hρ)]; exact Real.sqrt_le_sqrt hdt_le
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hratio (stateErrorEst_nonneg F R q_r)

/-- Exact quadratic misfit difference decomposition between `J_h(\Psi_Q q_r)` and `J_r(q_r)`
(`\eqref{eq:error_est_J_intermed_1}`, `main.tex:1673-1680`). -/
theorem fomJ_sub_romJ_eq {F : FOMData} (hMC : F.M_C.IsSymm) (R : RBData F) (q_r : Q_h R.n_Q) :
    fomJ F (R.liftQ q_r) - romJ F R q_r =
      F.dt * ∑ k : Fin F.K,
        ((1 / 2) * mNormSq F.M_C (F.C_mat *ᵥ primalErrorU F R q_r k.succ) +
          mInner F.M_C (F.C_mat *ᵥ primalErrorU F R q_r k.succ)
            (F.C_mat *ᵥ romLiftedU F R q_r k.succ - F.y_h_delta k.succ)) := by
  rw [fomJ_def, romJ_eq_lifted_misfit]
  have hstep : ∀ k : Fin F.K,
      mNormSq F.M_C (fomMisfit F (R.liftQ q_r) k.succ) -
        mNormSq F.M_C (F.C_mat *ᵥ romLiftedU F R q_r k.succ - F.y_h_delta k.succ) =
      mNormSq F.M_C (F.C_mat *ᵥ primalErrorU F R q_r k.succ) +
        2 * mInner F.M_C (F.C_mat *ᵥ primalErrorU F R q_r k.succ)
          (F.C_mat *ᵥ romLiftedU F R q_r k.succ - F.y_h_delta k.succ) := fun k ↦ by
    have hdecomp : fomMisfit F (R.liftQ q_r) k.succ =
        (F.C_mat *ᵥ romLiftedU F R q_r k.succ - F.y_h_delta k.succ) +
          F.C_mat *ᵥ primalErrorU F R q_r k.succ := by
      rw [fomMisfit_def, primalErrorU_def, mulVec_sub]; abel
    rw [hdecomp, mNormSq_add hMC, mInner_symm hMC]; ring
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ ↦ hstep k,
    Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **A posteriori objective error estimate** (`\label{thm:J_apost_error_est}`,
`\eqref{eq:objective_error_est}`, `\eqref{eq:J_apost_error_est}`, `main.tex:994-1021`,
`1666-1702`): bounds `|J_h(\Psi_Q q_r) - J_r(q_r)|` via `tildeStateErrorEst`. -/
theorem objective_apost_error_est {F : FOMData} (hdt : 0 ≤ F.dt) (hMC : F.M_C.PosSemidef)
    (R : RBData F) (q_r : Q_h R.n_Q) {C_norm a_qr : ℝ} (hC : 0 ≤ C_norm) (ha : 0 < a_qr)
    (hobs : ∀ w : Fin F.N_V → ℝ, mNormSq F.M_C (F.C_mat *ᵥ w) ≤ C_norm ^ 2 * mNormSq F.M_V w)
    (hcoerc : ∀ w : Fin F.N_V → ℝ,
      a_qr * mNormSq F.M_V w ≤ mNormSq (A_h F (R.liftQ q_r).ofLp) w) :
    |fomJ F (R.liftQ q_r) - romJ F R q_r| ≤
      objErrorEst C_norm a_qr (tildeStateErrorEst F R q_r) (romJ F R q_r) := by
  have hMC_symm : F.M_C.IsSymm := isHermitian_iff_isSymm.mp hMC.isHermitian
  rw [fomJ_sub_romJ_eq hMC_symm R q_r]
  by_cases hC0 : C_norm = 0
  · have hCe0 : ∀ k : Fin F.K, mNormSq F.M_C (F.C_mat *ᵥ primalErrorU F R q_r k.succ) = 0 :=
      fun k ↦ le_antisymm (by simpa [hC0] using hobs (primalErrorU F R q_r k.succ))
        (mNormSq_nonneg hMC _)
    have hin0 : ∀ k : Fin F.K, mInner F.M_C (F.C_mat *ᵥ primalErrorU F R q_r k.succ)
        (F.C_mat *ᵥ romLiftedU F R q_r k.succ - F.y_h_delta k.succ) = 0 := fun k ↦ by
      have hcs := abs_mInner_le_sqrt_mNormSq hMC (F.C_mat *ᵥ primalErrorU F R q_r k.succ)
        (F.C_mat *ᵥ romLiftedU F R q_r k.succ - F.y_h_delta k.succ)
      rw [hCe0 k, Real.sqrt_zero, zero_mul] at hcs; exact abs_nonpos_iff.mp hcs
    simp [hC0, objErrorEst_def, hCe0, hin0]
  · have hC_pos : 0 < C_norm := lt_of_le_of_ne hC (Ne.symm hC0)
    have hMV_nn : ∀ w : Fin F.N_V → ℝ, 0 ≤ mNormSq F.M_V w := fun w ↦
      nonneg_of_mul_nonneg_right ((mNormSq_nonneg hMC (F.C_mat *ᵥ w)).trans (hobs w))
        (sq_pos_of_pos hC_pos)
    have hAq_nn : ∀ w : Fin F.N_V → ℝ, 0 ≤ mNormSq (A_h F (R.liftQ q_r).ofLp) w := fun w ↦
      (mul_nonneg ha.le (hMV_nn w)).trans (hcoerc w)
    have hCe_le : ∀ k : Fin F.K,
        mNormSq F.M_C (F.C_mat *ᵥ primalErrorU F R q_r k.succ) ≤
          (C_norm ^ 2 / a_qr) *
            mNormSq (A_h F (R.liftQ q_r).ofLp) (primalErrorU F R q_r k.succ) := fun k ↦
      (hobs (primalErrorU F R q_r k.succ)).trans
        ((mul_le_mul_of_nonneg_left ((le_div_iff₀' ha).mpr (hcoerc _)) (sq_nonneg C_norm)).trans_eq
          (by ring))
    let m_k : Fin F.K → ℝ := fun k ↦
      Real.sqrt (mNormSq F.M_C (F.C_mat *ᵥ romLiftedU F R q_r k.succ - F.y_h_delta k.succ))
    let a_k : Fin F.K → ℝ := fun k ↦
      Real.sqrt (mNormSq (A_h F (R.liftQ q_r).ofLp) (primalErrorU F R q_r k.succ))
    have hterm_abs : ∀ k : Fin F.K,
        |(1 / 2) * mNormSq F.M_C (F.C_mat *ᵥ primalErrorU F R q_r k.succ) +
          mInner F.M_C (F.C_mat *ᵥ primalErrorU F R q_r k.succ)
            (F.C_mat *ᵥ romLiftedU F R q_r k.succ - F.y_h_delta k.succ)| ≤
        (C_norm ^ 2 / (2 * a_qr)) *
            mNormSq (A_h F (R.liftQ q_r).ofLp) (primalErrorU F R q_r k.succ) +
          (C_norm / Real.sqrt a_qr) * (m_k k * a_k k) := fun k ↦ by
      have hsqrt_Ce : Real.sqrt (mNormSq F.M_C (F.C_mat *ᵥ primalErrorU F R q_r k.succ)) ≤
          (C_norm / Real.sqrt a_qr) * a_k k := by
        have hs := Real.sqrt_le_sqrt (hCe_le k)
        rwa [Real.sqrt_mul (div_nonneg (sq_nonneg C_norm) ha.le), Real.sqrt_div (sq_nonneg C_norm),
          Real.sqrt_sq hC] at hs
      have h1 : |(1 / 2) * mNormSq F.M_C (F.C_mat *ᵥ primalErrorU F R q_r k.succ) +
            mInner F.M_C (F.C_mat *ᵥ primalErrorU F R q_r k.succ)
              (F.C_mat *ᵥ romLiftedU F R q_r k.succ - F.y_h_delta k.succ)| ≤
          (1 / 2) * mNormSq F.M_C (F.C_mat *ᵥ primalErrorU F R q_r k.succ) +
            |mInner F.M_C (F.C_mat *ᵥ primalErrorU F R q_r k.succ)
              (F.C_mat *ᵥ romLiftedU F R q_r k.succ - F.y_h_delta k.succ)| :=
        (abs_add_le _ _).trans (by
          rw [abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (mNormSq_nonneg hMC _))])
      have h2 : (1 / 2) * mNormSq F.M_C (F.C_mat *ᵥ primalErrorU F R q_r k.succ) ≤
          (C_norm ^ 2 / (2 * a_qr)) *
            mNormSq (A_h F (R.liftQ q_r).ofLp) (primalErrorU F R q_r k.succ) :=
        (mul_le_mul_of_nonneg_left (hCe_le k) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)
      have hcs := abs_mInner_le_sqrt_mNormSq hMC (F.C_mat *ᵥ primalErrorU F R q_r k.succ)
        (F.C_mat *ᵥ romLiftedU F R q_r k.succ - F.y_h_delta k.succ)
      have h3 : |mInner F.M_C (F.C_mat *ᵥ primalErrorU F R q_r k.succ)
            (F.C_mat *ᵥ romLiftedU F R q_r k.succ - F.y_h_delta k.succ)| ≤
          (C_norm / Real.sqrt a_qr) * (m_k k * a_k k) :=
        (hcs.trans (mul_le_mul_of_nonneg_right hsqrt_Ce (Real.sqrt_nonneg _))).trans_eq (by ring)
      linarith
    have habs_sum : |F.dt * ∑ k : Fin F.K,
        ((1 / 2) * mNormSq F.M_C (F.C_mat *ᵥ primalErrorU F R q_r k.succ) +
          mInner F.M_C (F.C_mat *ᵥ primalErrorU F R q_r k.succ)
            (F.C_mat *ᵥ romLiftedU F R q_r k.succ - F.y_h_delta k.succ))| ≤
        (C_norm ^ 2 / (2 * a_qr)) * (F.dt * ∑ k : Fin F.K,
            mNormSq (A_h F (R.liftQ q_r).ofLp) (primalErrorU F R q_r k.succ)) +
          (C_norm / Real.sqrt a_qr) * (F.dt * ∑ k : Fin F.K, m_k k * a_k k) := by
      rw [abs_mul, abs_of_nonneg hdt]
      have hsum_le := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
        (Finset.sum_le_sum fun k _ ↦ hterm_abs k)
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, mul_left_comm F.dt] using
        mul_le_mul_of_nonneg_left hsum_le hdt
    have htilde_sq : tildeStateErrorEst F R q_r ^ 2 =
        F.dt * ∑ k : Fin F.K, mNormSq (A_h F (R.liftQ q_r).ofLp) (primalErrorU F R q_r k.succ) := by
      rw [tildeStateErrorEst_def,
        Real.sq_sqrt (mul_nonneg hdt (Finset.sum_nonneg fun k _ ↦ hAq_nn _))]
    have hcs_time : F.dt * ∑ k : Fin F.K, m_k k * a_k k ≤
        Real.sqrt (2 * romJ F R q_r) * tildeStateErrorEst F R q_r := by
      have hcs := Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ m_k a_k)
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hcs
      have hm_sq : ∑ k : Fin F.K, m_k k ^ 2 = ∑ k : Fin F.K,
          mNormSq F.M_C (F.C_mat *ᵥ romLiftedU F R q_r k.succ - F.y_h_delta k.succ) :=
        Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (mNormSq_nonneg hMC _)
      have ha_sq : ∑ k : Fin F.K, a_k k ^ 2 =
          ∑ k : Fin F.K, mNormSq (A_h F (R.liftQ q_r).ofLp) (primalErrorU F R q_r k.succ) :=
        Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hAq_nn _)
      have hsum_le := (le_abs_self _).trans hcs
      rw [hm_sq, ha_sq] at hsum_le
      have hJ_sqrt : Real.sqrt (2 * romJ F R q_r) = Real.sqrt F.dt * Real.sqrt (∑ k : Fin F.K,
          mNormSq F.M_C (F.C_mat *ᵥ romLiftedU F R q_r k.succ - F.y_h_delta k.succ)) := by
        rw [romJ_eq_lifted_misfit,
          show 2 * (F.dt / 2 * ∑ k : Fin F.K, mNormSq F.M_C (F.C_mat *ᵥ romLiftedU F R q_r k.succ -
              F.y_h_delta k.succ)) = F.dt * ∑ k : Fin F.K, mNormSq F.M_C
              (F.C_mat *ᵥ romLiftedU F R q_r k.succ - F.y_h_delta k.succ) by ring,
          Real.sqrt_mul hdt]
      have htilde_sqrt : tildeStateErrorEst F R q_r = Real.sqrt F.dt * Real.sqrt (∑ k : Fin F.K,
          mNormSq (A_h F (R.liftQ q_r).ofLp) (primalErrorU F R q_r k.succ)) := by
        rw [tildeStateErrorEst_def, Real.sqrt_mul hdt]
      let sm := Real.sqrt (∑ k : Fin F.K,
        mNormSq F.M_C (F.C_mat *ᵥ romLiftedU F R q_r k.succ - F.y_h_delta k.succ))
      let sa := Real.sqrt (∑ k : Fin F.K,
        mNormSq (A_h F (R.liftQ q_r).ofLp) (primalErrorU F R q_r k.succ))
      have hmul_eq : (Real.sqrt F.dt * sm) * (Real.sqrt F.dt * sa) = F.dt * (sm * sa) := by
        calc (Real.sqrt F.dt * sm) * (Real.sqrt F.dt * sa)
            = (Real.sqrt F.dt * Real.sqrt F.dt) * (sm * sa) := by ring
          _ = F.dt * (sm * sa) := by rw [Real.mul_self_sqrt hdt]
      exact (mul_le_mul_of_nonneg_left hsum_le hdt).trans_eq (by
        rw [hJ_sqrt, htilde_sqrt]; exact hmul_eq.symm)
    have hromJ_nn : 0 ≤ 2 * romJ F R q_r := by
      rw [romJ_def]; exact mul_nonneg (by norm_num) (fomJ_nonneg (F := romAsFOM F R) hdt hMC q_r)
    have h2 : (C_norm / Real.sqrt a_qr) * (F.dt * ∑ k : Fin F.K, m_k k * a_k k) ≤
        C_norm * Real.sqrt (2 * romJ F R q_r / a_qr) * tildeStateErrorEst F R q_r := by
      have hm := mul_le_mul_of_nonneg_left hcs_time (div_nonneg hC (Real.sqrt_nonneg a_qr))
      rw [Real.sqrt_div hromJ_nn]; exact hm.trans_eq (by ring)
    rw [objErrorEst_def, htilde_sq]; linarith

/-- Computable residual-based a posteriori objective error estimate replacing
`tildeStateErrorEst` by `\sqrt{\Delta t / \rho} \Delta^{\mathrm{pr}}(q_r)`. -/
theorem objective_apost_error_est_residual {F : FOMData} (hF : IsWellPosedFOM F)
    {R : RBData F} (hR : IsOrthonormalRB F R) {q_r : Q_h R.n_Q}
    (hu0 : R.liftV R.u0_r = F.u₀) (hv0 : R.liftV R.v0_r = F.v₀)
    {C_norm a_qr : ℝ} (hC : 0 ≤ C_norm) (ha : 0 < a_qr)
    (hobs : ∀ w : Fin F.N_V → ℝ, mNormSq F.M_C (F.C_mat *ᵥ w) ≤ C_norm ^ 2 * mNormSq F.M_V w)
    (hcoerc : ∀ w : Fin F.N_V → ℝ,
      a_qr * mNormSq F.M_V w ≤ mNormSq (A_h F (R.liftQ q_r).ofLp) w) :
    |fomJ F (R.liftQ q_r) - romJ F R q_r| ≤
      objErrorEst C_norm a_qr (Real.sqrt (F.dt / F.ρ) * stateErrorEst F R q_r) (romJ F R q_r) := by
  obtain ⟨_, hdt, _, hρ, _, _, hMV, hMC, hA₀, hAp⟩ := (isWellPosedFOM_def F).mp hF
  have hAq : (A_h F (R.liftQ q_r).ofLp).PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (A_h_isSymm hA₀ hAp _)) fun x ↦ ?_
    exact (mul_nonneg ha.le (mNormSq_nonneg hMV.posSemidef x)).trans (hcoerc x)
  have htilde := (tildeStateErrorEst_le_stateErrorEst hF hR hAq hu0 hv0).1
  rw [show Real.sqrt F.dt * (1 / Real.sqrt F.ρ) * stateErrorEst F R q_r =
      Real.sqrt (F.dt / F.ρ) * stateErrorEst F R q_r by rw [Real.sqrt_div hdt.le, mul_one_div]]
    at htilde
  exact (objective_apost_error_est hdt.le hMC.posSemidef R q_r hC ha hobs hcoerc).trans
    (objErrorEst_mono_delta hC ha (tildeStateErrorEst_nonneg F R q_r) htilde)

end ObjectiveErrorEstimator

/-! ### 4. Local Lipschitz Control on Compact Trust-Region Sets -/

section LocalErrorControl

private lemma continuous_A_h (F : FOMData) : Continuous (fun q : Q_h F.N_Q ↦ A_h F q.ofLp) := by
  refine continuous_matrix fun i j ↦ ?_
  have heq : (fun q : Q_h F.N_Q ↦ A_h F q.ofLp i j) =
      fun q ↦ F.A₀ i j + ∑ p : Fin F.N_Q, q.ofLp p * F.Ap p i j := by
    ext q; simp [A_h_def, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact continuous_const.add (continuous_finsetSum _ fun p _ ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin F.N_Q ↦ ℝ) p).comp continuous_id).mul continuous_const)

private lemma continuous_S_r (F : FOMData) (R : RBData F) (χ : ℝ) :
    Continuous (fun q_r : Q_h R.n_Q ↦ S_h (romAsFOM F R) q_r.ofLp χ) := by
  refine continuous_matrix fun i j ↦ ?_
  have heq : (fun q_r : Q_h R.n_Q ↦ S_h (romAsFOM F R) q_r.ofLp χ i j) =
      fun q_r ↦ ∑ k₂ : Fin F.N_V, (∑ k₁ : Fin F.N_V, R.Ψ_V k₁ i *
        (F.ρ * F.M_H k₁ k₂ + (F.dt ^ 2 * F.ζ * χ) * A_h F (R.liftQ q_r).ofLp k₁ k₂)) *
        R.Ψ_V k₂ j := by
    ext q_r; rw [S_h_romAsFOM, ofLp_liftQ, S_h_def, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [Matrix.mul_apply]; rfl
  rw [heq]
  exact continuous_finsetSum _ fun k₂ _ ↦ (continuous_finsetSum _ fun k₁ _ ↦
    continuous_const.mul (continuous_const.add (continuous_const.mul
      ((continuous_apply_apply k₁ k₂).comp
        ((continuous_A_h F).comp (continuous_liftQ R)))))).mul continuous_const

private lemma continuous_A_r (F : FOMData) (R : RBData F) :
    Continuous (fun q_r : Q_h R.n_Q ↦ A_r F R q_r.ofLp) := by
  refine continuous_matrix fun i j ↦ ?_
  have heq : (fun q_r : Q_h R.n_Q ↦ A_r F R q_r.ofLp i j) =
      fun q_r ↦ A_r0 F R i j + ∑ p : Fin R.n_Q, q_r.ofLp p * A_rj F R p i j := by
    ext q_r; simp [A_r_def, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact continuous_const.add (continuous_finsetSum _ fun p _ ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin R.n_Q ↦ ℝ) p).comp continuous_id).mul continuous_const)

private lemma l2_opNorm_mulVec_toLp {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    open scoped Matrix.Norms.L2Operator in
    ‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 x‖ := by
  open scoped Matrix.Norms.L2Operator in simpa using Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 x)

private lemma mNormSq_le_l2OpNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    open scoped Matrix.Norms.L2Operator in mNormSq M x ≤ ‖M‖ * ‖WithLp.toLp 2 x‖ ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  have hm : mNormSq M x = ⟪WithLp.toLp 2 x, WithLp.toLp 2 (M *ᵥ x)⟫_ℝ := by
    simp [mNormSq_def, mInner_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
      mul_comm]
  rw [hm]
  have hcs := real_inner_le_norm (WithLp.toLp 2 x) (WithLp.toLp 2 (M *ᵥ x))
  have hmul := l2_opNorm_mulVec_toLp M x
  calc _ ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 (M *ᵥ x)‖ := hcs
    _ ≤ ‖WithLp.toLp 2 x‖ * (‖M‖ * ‖WithLp.toLp 2 x‖) :=
        mul_le_mul_of_nonneg_left hmul (norm_nonneg _)
    _ = ‖M‖ * ‖WithLp.toLp 2 x‖ ^ 2 := by ring

private lemma norm_toLp_zetaStep_le (ζ : ℝ) {n : ℕ} (x y : Fin n → ℝ) :
    ‖WithLp.toLp 2 (zetaStep ζ x y)‖ ≤ |1 - ζ| * ‖WithLp.toLp 2 x‖ + |ζ| * ‖WithLp.toLp 2 y‖ := by
  rw [zetaStep_def, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul]
  exact (norm_add_le _ _).trans_eq
    (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])

private lemma bddOn_compact_l2OpNorm {X : Type*} [TopologicalSpace X] {m n : ℕ} {K : Set X}
    (hK : IsCompact K) {M : X → Matrix (Fin m) (Fin n) ℝ} (hM : ContinuousOn M K) :
    open scoped Matrix.Norms.L2Operator in ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ‖M x‖ ≤ B := by
  open scoped Matrix.Norms.L2Operator in
  let φ : Matrix (Fin m) (Fin n) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ (Matrix.toEuclideanLin A).toContinuousLinearMap
        map_add' := fun _ _ ↦ by ext x i; simp
        map_smul' := fun _ _ ↦ by ext x i; simp }
  have hcont : Continuous (fun A : Matrix (Fin m) (Fin n) ℝ ↦ ‖A‖) := by
    change Continuous (fun A ↦ ‖φ A‖); exact continuous_norm.comp φ.continuous
  obtain ⟨B, hB⟩ := hK.bddAbove_image (hcont.comp_continuousOn hM)
  exact ⟨max B 0, le_max_right _ _, fun x hx ↦ (hB ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩

private lemma lipschitz_dA_l2Op (F : FOMData) :
    open scoped Matrix.Norms.L2Operator in
    ∃ L_A : ℝ, 0 ≤ L_A ∧ ∀ q₁ q₂ : Q_h F.N_Q,
      ‖A_h F q₁.ofLp - A_h F q₂.ofLp‖ ≤ L_A * ‖q₁ - q₂‖ := by
  open scoped Matrix.Norms.L2Operator in
  refine ⟨∑ p : Fin F.N_Q, ‖F.Ap p‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun q₁ q₂ ↦ ?_⟩
  rw [A_h_sub, dA_def]
  calc ‖∑ p : Fin F.N_Q, (q₁.ofLp p - q₂.ofLp p) • F.Ap p‖
      ≤ ∑ p : Fin F.N_Q, ‖(q₁.ofLp p - q₂.ofLp p) • F.Ap p‖ := norm_sum_le _ _
    _ = ∑ p : Fin F.N_Q, |q₁.ofLp p - q₂.ofLp p| * ‖F.Ap p‖ :=
        Finset.sum_congr rfl fun p _ ↦ norm_smul _ _
    _ ≤ ∑ p : Fin F.N_Q, ‖q₁ - q₂‖ * ‖F.Ap p‖ := Finset.sum_le_sum fun p _ ↦
        mul_le_mul_of_nonneg_right
          (by simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (q₁ - q₂) p)
          (norm_nonneg (F.Ap p))
    _ = (∑ p : Fin F.N_Q, ‖F.Ap p‖) * ‖q₁ - q₂‖ := by
        simp_rw [mul_comm ‖q₁ - q₂‖]
        rw [← Finset.sum_mul (s := (Finset.univ : Finset (Fin F.N_Q)))]

private lemma lipschitz_A_r_l2Op (F : FOMData) (R : RBData F) :
    open scoped Matrix.Norms.L2Operator in
    ∃ L_Ar : ℝ, 0 ≤ L_Ar ∧ ∀ q₁ q₂ : Q_h R.n_Q,
      ‖A_r F R q₁.ofLp - A_r F R q₂.ofLp‖ ≤ L_Ar * ‖q₁ - q₂‖ := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨L_A, hLA, hlip⟩ := lipschitz_dA_l2Op F
  refine ⟨‖R.Ψ_Vᵀ‖ * (L_A * ‖liftQCLM R‖) * ‖R.Ψ_V‖, by positivity, fun q₁ q₂ ↦ ?_⟩
  rw [A_r_eq_projected_A_h, A_r_eq_projected_A_h, ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hmul : ‖R.Ψ_Vᵀ * (A_h F (R.Ψ_Q *ᵥ q₁.ofLp) - A_h F (R.Ψ_Q *ᵥ q₂.ofLp)) * R.Ψ_V‖ ≤
      ‖R.Ψ_Vᵀ * (A_h F (R.Ψ_Q *ᵥ q₁.ofLp) - A_h F (R.Ψ_Q *ᵥ q₂.ofLp))‖ * ‖R.Ψ_V‖ :=
    Matrix.l2_opNorm_mul _ _
  have hmul' : ‖R.Ψ_Vᵀ * (A_h F (R.Ψ_Q *ᵥ q₁.ofLp) - A_h F (R.Ψ_Q *ᵥ q₂.ofLp))‖ ≤
      ‖R.Ψ_Vᵀ‖ * ‖A_h F (R.Ψ_Q *ᵥ q₁.ofLp) - A_h F (R.Ψ_Q *ᵥ q₂.ofLp)‖ :=
    Matrix.l2_opNorm_mul _ _
  have hQ : ‖R.liftQ q₁ - R.liftQ q₂‖ ≤ ‖liftQCLM R‖ * ‖q₁ - q₂‖ := by
    simpa only [← liftQCLM_apply, ← map_sub] using (liftQCLM R).le_opNorm (q₁ - q₂)
  have hdiff : ‖A_h F (R.Ψ_Q *ᵥ q₁.ofLp) - A_h F (R.Ψ_Q *ᵥ q₂.ofLp)‖ ≤
      L_A * (‖liftQCLM R‖ * ‖q₁ - q₂‖) := by
    have hq := hlip (R.liftQ q₁) (R.liftQ q₂); simp only [ofLp_liftQ] at hq
    exact hq.trans (mul_le_mul_of_nonneg_left hQ hLA)
  exact (hmul.trans (mul_le_mul_of_nonneg_right hmul' (norm_nonneg R.Ψ_V))).trans
    ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiff (norm_nonneg R.Ψ_Vᵀ)) (norm_nonneg R.Ψ_V)).trans_eq
      (by ring))

private lemma resolvent_sub_matrix {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsUnit A) (hB : IsUnit B) : A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
  calc A⁻¹ - B⁻¹ = A⁻¹ * 1 - 1 * B⁻¹ := by simp
    _ = A⁻¹ * (B * B⁻¹) - (A⁻¹ * A) * B⁻¹ := by
        rw [mul_nonsing_inv B ((isUnit_iff_isUnit_det B).mp hB),
          nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp hA)]
    _ = A⁻¹ * (B - A) * B⁻¹ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]

private def romPrimalRhs (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) (k : Fin F.K)
    (u v : Fin R.n_V → ℝ) : Fin R.n_V → ℝ :=
  S_h (romAsFOM F R) q_r.ofLp (F.ζ - 1) *ᵥ v - F.dt • A_r F R q_r.ofLp *ᵥ u +
    F.dt • fomPrimalForcing (romAsFOM F R) k

private lemma norm_romPrimalRhs_le {F : FOMData} {R : RBData F} {q_r : Q_h R.n_Q}
    {k : Fin F.K} {u v : Fin R.n_V → ℝ} {B_S B_A B_f B : ℝ}
    (hBS_nn : 0 ≤ B_S) (hBA_nn : 0 ≤ B_A)
    (hBS : open scoped Matrix.Norms.L2Operator in ‖S_h (romAsFOM F R) q_r.ofLp (F.ζ - 1)‖ ≤ B_S)
    (hBA : open scoped Matrix.Norms.L2Operator in ‖A_r F R q_r.ofLp‖ ≤ B_A)
    (hBf : ‖WithLp.toLp 2 (fomPrimalForcing (romAsFOM F R) k)‖ ≤ B_f)
    (hu : ‖WithLp.toLp 2 u‖ ≤ B) (hv : ‖WithLp.toLp 2 v‖ ≤ B) :
    ‖WithLp.toLp 2 (romPrimalRhs F R q_r k u v)‖ ≤ B_S * B + |F.dt| * B_A * B + |F.dt| * B_f := by
  dsimp [romPrimalRhs]
  let a := WithLp.toLp 2 (S_h (romAsFOM F R) q_r.ofLp (F.ζ - 1) *ᵥ v)
  let b := WithLp.toLp 2 (F.dt • A_r F R q_r.ofLp *ᵥ u)
  let c := WithLp.toLp 2 (F.dt • fomPrimalForcing (romAsFOM F R) k)
  change ‖a - b + c‖ ≤ _
  have htri : ‖a - b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le (a - b) c).trans (add_le_add (norm_sub_le a b) le_rfl)
  have hn1 : ‖a‖ ≤ B_S * B :=
    (l2_opNorm_mulVec_toLp _ _).trans (mul_le_mul hBS hv (norm_nonneg _) hBS_nn)
  have hn2 : ‖b‖ ≤ |F.dt| * B_A * B := by
    have hsm : b = F.dt • WithLp.toLp 2 (A_r F R q_r.ofLp *ᵥ u) := rfl
    rw [hsm, norm_smul, Real.norm_eq_abs]
    have hA := (l2_opNorm_mulVec_toLp (A_r F R q_r.ofLp) u).trans
      (mul_le_mul hBA hu (norm_nonneg _) hBA_nn)
    exact (mul_le_mul_of_nonneg_left hA (abs_nonneg _)).trans_eq (by ring)
  have hn3 : ‖c‖ ≤ |F.dt| * B_f := by
    have hsm : c = F.dt • WithLp.toLp 2 (fomPrimalForcing (romAsFOM F R) k) := rfl
    rw [hsm, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hBf (abs_nonneg _)
  linarith

private lemma norm_romPrimalRhs_sub_le {F : FOMData} {R : RBData F} {q₁ q₂ : Q_h R.n_Q}
    {k : Fin F.K} {u₁ u₂ v₁ v₂ : Fin R.n_V → ℝ} {B_S B_A L_Ar M_U L : ℝ}
    (hBS_nn : 0 ≤ B_S) (hBA_nn : 0 ≤ B_A) (hLAr_nn : 0 ≤ L_Ar)
    (hBS : open scoped Matrix.Norms.L2Operator in ‖S_h (romAsFOM F R) q₂.ofLp (F.ζ - 1)‖ ≤ B_S)
    (hBA : open scoped Matrix.Norms.L2Operator in ‖A_r F R q₂.ofLp‖ ≤ B_A)
    (hLAr : open scoped Matrix.Norms.L2Operator in
      ‖A_r F R q₁.ofLp - A_r F R q₂.ofLp‖ ≤ L_Ar * ‖q₁ - q₂‖)
    (hu1 : ‖WithLp.toLp 2 u₁‖ ≤ M_U) (hv1 : ‖WithLp.toLp 2 v₁‖ ≤ M_U)
    (hu_diff : ‖WithLp.toLp 2 u₁ - WithLp.toLp 2 u₂‖ ≤ L * ‖q₁ - q₂‖)
    (hv_diff : ‖WithLp.toLp 2 v₁ - WithLp.toLp 2 v₂‖ ≤ L * ‖q₁ - q₂‖) :
    ‖WithLp.toLp 2 (romPrimalRhs F R q₁ k u₁ v₁ - romPrimalRhs F R q₂ k u₂ v₂)‖ ≤
      ((|F.dt ^ 2 * F.ζ * (F.ζ - 1)| * L_Ar * M_U + B_S * L) +
        |F.dt| * (L_Ar * M_U + B_A * L)) * ‖q₁ - q₂‖ := by
  let S₁ := S_h (romAsFOM F R) q₁.ofLp (F.ζ - 1)
  let S₂ := S_h (romAsFOM F R) q₂.ofLp (F.ζ - 1)
  let A₁ := A_r F R q₁.ofLp; let A₂ := A_r F R q₂.ofLp
  have heq : romPrimalRhs F R q₁ k u₁ v₁ - romPrimalRhs F R q₂ k u₂ v₂ =
      ((S₁ - S₂) *ᵥ v₁ + S₂ *ᵥ (v₁ - v₂)) - F.dt • ((A₁ - A₂) *ᵥ u₁ + A₂ *ᵥ (u₁ - u₂)) := by
    dsimp [romPrimalRhs, S₁, S₂, A₁, A₂]; ext i
    simp only [sub_mulVec, mulVec_sub, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [heq, WithLp.toLp_sub, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_add]
  have hSm1 : open scoped Matrix.Norms.L2Operator in
      ‖S₁ - S₂‖ ≤ (|F.dt ^ 2 * F.ζ * (F.ζ - 1)| * L_Ar) * ‖q₁ - q₂‖ := by
    open scoped Matrix.Norms.L2Operator in
    have hd : S₁ - S₂ = (F.dt ^ 2 * F.ζ * (F.ζ - 1)) • (A₁ - A₂) := by
      simp only [S₁, S₂, A₁, A₂, S_h_def, A_h_romAsFOM]; ext i j; simp; ring
    rw [hd, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hLAr (abs_nonneg _)).trans_eq (by ring)
  have h1 := (l2_opNorm_mulVec_toLp (S₁ - S₂) v₁).trans (mul_le_mul hSm1 hv1 (norm_nonneg _)
    (mul_nonneg (mul_nonneg (abs_nonneg _) hLAr_nn) (norm_nonneg _)))
  have h2 : ‖WithLp.toLp 2 (S₂ *ᵥ (v₁ - v₂))‖ ≤ B_S * (L * ‖q₁ - q₂‖) :=
    (l2_opNorm_mulVec_toLp S₂ (v₁ - v₂)).trans
      (by rw [WithLp.toLp_sub]; exact mul_le_mul hBS hv_diff (norm_nonneg _) hBS_nn)
  have h3 := (l2_opNorm_mulVec_toLp (A₁ - A₂) u₁).trans
    (mul_le_mul hLAr hu1 (norm_nonneg _) (mul_nonneg hLAr_nn (norm_nonneg _)))
  have h4 : ‖WithLp.toLp 2 (A₂ *ᵥ (u₁ - u₂))‖ ≤ B_A * (L * ‖q₁ - q₂‖) :=
    (l2_opNorm_mulVec_toLp A₂ (u₁ - u₂)).trans
      (by rw [WithLp.toLp_sub]; exact mul_le_mul hBA hu_diff (norm_nonneg _) hBA_nn)
  let x1 := WithLp.toLp 2 ((S₁ - S₂) *ᵥ v₁); let x2 := WithLp.toLp 2 (S₂ *ᵥ (v₁ - v₂))
  let y1 := WithLp.toLp 2 ((A₁ - A₂) *ᵥ u₁); let y2 := WithLp.toLp 2 (A₂ *ᵥ (u₁ - u₂))
  have hsc : ‖F.dt • (y1 + y2)‖ ≤ |F.dt| * (L_Ar * ‖q₁ - q₂‖ * M_U + B_A * (L * ‖q₁ - q₂‖)) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_add_le y1 y2).trans (add_le_add h3 h4)) (abs_nonneg F.dt)
  have htri : ‖x1 + x2 - F.dt • (y1 + y2)‖ ≤ ‖x1‖ + ‖x2‖ + ‖F.dt • (y1 + y2)‖ :=
    (norm_sub_le (x1 + x2) (F.dt • (y1 + y2))).trans (add_le_add (norm_add_le x1 x2) le_rfl)
  exact (htri.trans (add_le_add (add_le_add h1 h2) hsc)).trans_eq (by ring)

/-- Uniform boundedness and Lipschitz continuity of the reduced primal trajectories
`romPrimalU`, `romPrimalV` on any compact parameter set `K_tr` where `S_r(q_r, \zeta)` is
invertible (`main.tex:1049-1054`). -/
theorem lipschitz_romPrimal_on_compact {F : FOMData} {R : RBData F} {K_tr : Set (Q_h R.n_Q)}
    (hK : IsCompact K_tr) (hS_rom : ∀ q_r ∈ K_tr, IsUnit (S_h (romAsFOM F R) q_r.ofLp F.ζ)) :
    ∃ M_U L_U : ℝ, 0 ≤ M_U ∧ 0 ≤ L_U ∧
      (∀ k : Fin (F.K + 1), ∀ q_r ∈ K_tr,
        ‖WithLp.toLp 2 (romPrimalU F R q_r.ofLp k)‖ ≤ M_U ∧
        ‖WithLp.toLp 2 (romPrimalV F R q_r.ofLp k)‖ ≤ M_U) ∧
      (∀ k : Fin (F.K + 1), ∀ q₁ ∈ K_tr, ∀ q₂ ∈ K_tr,
        ‖WithLp.toLp 2 (romPrimalU F R q₁.ofLp k) -
          WithLp.toLp 2 (romPrimalU F R q₂.ofLp k)‖ ≤ L_U * ‖q₁ - q₂‖ ∧
        ‖WithLp.toLp 2 (romPrimalV F R q₁.ofLp k) -
          WithLp.toLp 2 (romPrimalV F R q₂.ofLp k)‖ ≤ L_U * ‖q₁ - q₂‖) := by
  open scoped Matrix.Norms.L2Operator in
  have hSinv_cont : ContinuousOn (fun q_r : Q_h R.n_Q ↦ (S_h (romAsFOM F R) q_r.ofLp F.ζ)⁻¹)
      K_tr := fun q_r hq ↦ by
    have hdet : (S_h (romAsFOM F R) q_r.ofLp F.ζ).det ≠ 0 :=
      ((isUnit_iff_isUnit_det _).mp (hS_rom q_r hq)).ne_zero
    have hinv_at : ContinuousAt Ring.inverse (S_h (romAsFOM F R) q_r.ofLp F.ζ).det := by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet
    have hinv_mat : ContinuousAt (fun M : Matrix (Fin R.n_V) (Fin R.n_V) ℝ ↦ M⁻¹)
        (S_h (romAsFOM F R) q_r.ofLp F.ζ) := continuousAt_matrix_inv _ hinv_at
    exact ContinuousAt.comp_continuousWithinAt (g := fun M : Matrix (Fin R.n_V) (Fin R.n_V) ℝ ↦ M⁻¹)
      hinv_mat ((continuous_S_r F R F.ζ).continuousOn q_r hq)
  obtain ⟨B_inv, hBinv_nn, hBinv⟩ := bddOn_compact_l2OpNorm hK hSinv_cont
  obtain ⟨B_A, hBA_nn, hBA⟩ := bddOn_compact_l2OpNorm hK (continuous_A_r F R).continuousOn
  obtain ⟨B_S, hBS_nn, hBS⟩ := bddOn_compact_l2OpNorm hK (continuous_S_r F R (F.ζ - 1)).continuousOn
  obtain ⟨L_Ar, hLAr_nn, hLAr⟩ := lipschitz_A_r_l2Op F R
  let B_f : ℝ := ∑ k : Fin F.K, ‖WithLp.toLp 2 (fomPrimalForcing (romAsFOM F R) k)‖
  have hBf_le : ∀ k : Fin F.K, ‖WithLp.toLp 2 (fomPrimalForcing (romAsFOM F R) k)‖ ≤ B_f :=
    fun k ↦ Finset.single_le_sum (f := fun j : Fin F.K ↦
      ‖WithLp.toLp 2 (fomPrimalForcing (romAsFOM F R) j)‖) (fun j _ ↦ norm_nonneg _)
      (Finset.mem_univ k)
  have hv_eq : ∀ (k : Fin F.K) (q_r : Q_h R.n_Q), romPrimalV F R q_r.ofLp k.succ =
      (S_h (romAsFOM F R) q_r.ofLp F.ζ)⁻¹ *ᵥ romPrimalRhs F R q_r k
        (romPrimalU F R q_r.ofLp k.castSucc) (romPrimalV F R q_r.ofLp k.castSucc) := fun k q_r ↦ by
    rw [romPrimalV_def, fomPrimalV_def, primalSolveV_succ]
    simp only [romPrimalRhs, romPrimalU_def, fomPrimalU_def, A_h_romAsFOM]
  have hu_eq : ∀ (k : Fin F.K) (q_r : Q_h R.n_Q), romPrimalU F R q_r.ofLp k.succ =
      romPrimalU F R q_r.ofLp k.castSucc + F.dt • zetaStep F.ζ
        (romPrimalV F R q_r.ofLp k.castSucc) (romPrimalV F R q_r.ofLp k.succ) := fun k q_r ↦ by
    rw [romPrimalU_def, fomPrimalU_def, primalSolveU_succ, ← fomPrimalU_def, ← romPrimalU_def,
      ← fomPrimalV_def, ← romPrimalV_def]
  have hstep_bdd : ∀ m : ℕ, ∀ hm : m ≤ F.K,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ q_r ∈ K_tr,
        ‖WithLp.toLp 2 (romPrimalU F R q_r.ofLp ⟨m, Nat.lt_succ_of_le hm⟩)‖ ≤ B ∧
        ‖WithLp.toLp 2 (romPrimalV F R q_r.ofLp ⟨m, Nat.lt_succ_of_le hm⟩)‖ ≤ B := by
    intro m; induction m with
    | zero =>
      intro _
      refine ⟨max ‖WithLp.toLp 2 R.u0_r‖ ‖WithLp.toLp 2 R.v0_r‖, by positivity, fun q_r _ ↦ ?_⟩
      simp only [Fin.mk_zero, romPrimalU_zero, romPrimalV_zero, le_max_iff, le_rfl, true_or,
        or_true, and_self]
    | succ m ih =>
      intro hm; have hm_lt : m < F.K := Nat.lt_of_succ_le hm
      obtain ⟨B, _, hB⟩ := ih hm_lt.le
      let k : Fin F.K := ⟨m, hm_lt⟩
      let Bv : ℝ := B_inv * (B_S * B + |F.dt| * B_A * B + |F.dt| * B_f)
      let Bu : ℝ := B + |F.dt| * (|1 - F.ζ| * B + |F.ζ| * Bv)
      refine ⟨max Bu Bv, by positivity, fun q_r hq ↦ ?_⟩
      have hprev := hB q_r hq
      have hv_succ : ‖WithLp.toLp 2 (romPrimalV F R q_r.ofLp k.succ)‖ ≤ Bv := by
        rw [hv_eq]; exact (l2_opNorm_mulVec_toLp _ _).trans (mul_le_mul (hBinv q_r hq)
          (norm_romPrimalRhs_le hBS_nn hBA_nn (hBS q_r hq) (hBA q_r hq) (hBf_le k)
            hprev.1 hprev.2) (norm_nonneg _) hBinv_nn)
      have hu_succ : ‖WithLp.toLp 2 (romPrimalU F R q_r.ofLp k.succ)‖ ≤ Bu := by
        rw [hu_eq k q_r, WithLp.toLp_add, WithLp.toLp_smul]
        have h1 := norm_add_le (WithLp.toLp 2 (romPrimalU F R q_r.ofLp k.castSucc))
          (F.dt • WithLp.toLp 2 (zetaStep F.ζ (romPrimalV F R q_r.ofLp k.castSucc)
            (romPrimalV F R q_r.ofLp k.succ)))
        rw [norm_smul, Real.norm_eq_abs] at h1
        have hz := norm_toLp_zetaStep_le F.ζ (romPrimalV F R q_r.ofLp k.castSucc)
          (romPrimalV F R q_r.ofLp k.succ)
        have hmul := mul_le_mul_of_nonneg_left
          (hz.trans (add_le_add (mul_le_mul_of_nonneg_left hprev.2 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hv_succ (abs_nonneg _)))) (abs_nonneg F.dt)
        have hU0 : ‖WithLp.toLp 2 (romPrimalU F R q_r.ofLp k.castSucc)‖ ≤ B := hprev.1
        dsimp [Bu]; linarith
      exact ⟨hu_succ.trans (le_max_left _ _), hv_succ.trans (le_max_right _ _)⟩
  choose B_m hB_nn hB_spec using fun k : Fin (F.K + 1) ↦ hstep_bdd k.1 (Nat.lt_succ_iff.mp k.2)
  let M_U : ℝ := ∑ k : Fin (F.K + 1), B_m k
  have hMU_nn : 0 ≤ M_U := Finset.sum_nonneg fun k _ ↦ hB_nn k
  have hMU : ∀ k : Fin (F.K + 1), ∀ q_r ∈ K_tr,
      ‖WithLp.toLp 2 (romPrimalU F R q_r.ofLp k)‖ ≤ M_U ∧
      ‖WithLp.toLp 2 (romPrimalV F R q_r.ofLp k)‖ ≤ M_U := fun k q_r hq ↦ by
    have hle : B_m k ≤ M_U := Finset.single_le_sum (fun j _ ↦ hB_nn j) (Finset.mem_univ k)
    exact ⟨(hB_spec k q_r hq).1.trans hle, (hB_spec k q_r hq).2.trans hle⟩
  have hSinv_lip : ∀ q₁ ∈ K_tr, ∀ q₂ ∈ K_tr,
      ‖(S_h (romAsFOM F R) q₁.ofLp F.ζ)⁻¹ - (S_h (romAsFOM F R) q₂.ofLp F.ζ)⁻¹‖ ≤
        (B_inv ^ 2 * |F.dt ^ 2 * F.ζ ^ 2| * L_Ar) * ‖q₁ - q₂‖ := fun q₁ hq₁ q₂ hq₂ ↦ by
    rw [resolvent_sub_matrix (hS_rom q₁ hq₁) (hS_rom q₂ hq₂)]
    have hSdiff : S_h (romAsFOM F R) q₂.ofLp F.ζ - S_h (romAsFOM F R) q₁.ofLp F.ζ =
        (F.dt ^ 2 * F.ζ ^ 2) • (A_r F R q₂.ofLp - A_r F R q₁.ofLp) := by
      simp only [S_h_def, A_h_romAsFOM]; ext i j; simp; ring
    have hSnorm : ‖S_h (romAsFOM F R) q₂.ofLp F.ζ - S_h (romAsFOM F R) q₁.ofLp F.ζ‖ ≤
        |F.dt ^ 2 * F.ζ ^ 2| * L_Ar * ‖q₁ - q₂‖ := by
      rw [hSdiff, norm_smul, Real.norm_eq_abs, norm_sub_rev, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hLAr q₁ q₂) (abs_nonneg _)
    let S₁i := (S_h (romAsFOM F R) q₁.ofLp F.ζ)⁻¹
    let S₂i := (S_h (romAsFOM F R) q₂.ofLp F.ζ)⁻¹
    let dS := S_h (romAsFOM F R) q₂.ofLp F.ζ - S_h (romAsFOM F R) q₁.ofLp F.ζ
    have h12 : ‖S₁i * dS‖ ≤ B_inv * (|F.dt ^ 2 * F.ζ ^ 2| * L_Ar * ‖q₁ - q₂‖) :=
      (Matrix.l2_opNorm_mul S₁i dS).trans
        (mul_le_mul (hBinv q₁ hq₁) hSnorm (norm_nonneg _) hBinv_nn)
    exact ((Matrix.l2_opNorm_mul (S₁i * dS) S₂i).trans (mul_le_mul h12 (hBinv q₂ hq₂)
      (norm_nonneg S₂i) (by positivity))).trans_eq (by ring)
  have hstep_lip : ∀ m : ℕ, ∀ hm : m ≤ F.K,
      ∃ L : ℝ, 0 ≤ L ∧ ∀ q₁ ∈ K_tr, ∀ q₂ ∈ K_tr,
        ‖WithLp.toLp 2 (romPrimalU F R q₁.ofLp ⟨m, Nat.lt_succ_of_le hm⟩) -
          WithLp.toLp 2 (romPrimalU F R q₂.ofLp ⟨m, Nat.lt_succ_of_le hm⟩)‖ ≤ L * ‖q₁ - q₂‖ ∧
        ‖WithLp.toLp 2 (romPrimalV F R q₁.ofLp ⟨m, Nat.lt_succ_of_le hm⟩) -
          WithLp.toLp 2 (romPrimalV F R q₂.ofLp ⟨m, Nat.lt_succ_of_le hm⟩)‖ ≤ L * ‖q₁ - q₂‖ := by
    intro m; induction m with
    | zero =>
      intro _; refine ⟨0, le_rfl, fun q₁ _ q₂ _ ↦ ?_⟩
      simp only [Fin.mk_zero, romPrimalU_zero, romPrimalV_zero, sub_self, norm_zero, zero_mul,
        le_rfl, and_self]
    | succ m ih =>
      intro hm; have hm_lt : m < F.K := Nat.lt_of_succ_le hm
      obtain ⟨L, _, hL⟩ := ih hm_lt.le
      let k : Fin F.K := ⟨m, hm_lt⟩
      let L_rhs : ℝ := (|F.dt ^ 2 * F.ζ * (F.ζ - 1)| * L_Ar * M_U + B_S * L) +
        |F.dt| * (L_Ar * M_U + B_A * L)
      let L_v : ℝ := (B_inv ^ 2 * |F.dt ^ 2 * F.ζ ^ 2| * L_Ar) *
        (B_S * M_U + |F.dt| * B_A * M_U + |F.dt| * B_f) + B_inv * L_rhs
      let L_u : ℝ := L + |F.dt| * (|1 - F.ζ| * L + |F.ζ| * L_v)
      refine ⟨max L_u L_v, by positivity, fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
      have hprev := hL q₁ hq₁ q₂ hq₂
      have hM1 := hMU k.castSucc q₁ hq₁; have hM2 := hMU k.castSucc q₂ hq₂
      let r1 := romPrimalRhs F R q₁ k (romPrimalU F R q₁.ofLp k.castSucc)
        (romPrimalV F R q₁.ofLp k.castSucc)
      let r2 := romPrimalRhs F R q₂ k (romPrimalU F R q₂.ofLp k.castSucc)
        (romPrimalV F R q₂.ofLp k.castSucc)
      have hr2_norm := norm_romPrimalRhs_le hBS_nn hBA_nn (hBS q₂ hq₂) (hBA q₂ hq₂) (hBf_le k)
        hM2.1 hM2.2
      have hr_diff : ‖WithLp.toLp 2 (r1 - r2)‖ ≤ L_rhs * ‖q₁ - q₂‖ :=
        norm_romPrimalRhs_sub_le hBS_nn hBA_nn hLAr_nn (hBS q₂ hq₂) (hBA q₂ hq₂) (hLAr q₁ q₂)
          hM1.1 hM1.2 hprev.1 hprev.2
      have hv_succ : ‖WithLp.toLp 2 (romPrimalV F R q₁.ofLp k.succ) -
          WithLp.toLp 2 (romPrimalV F R q₂.ofLp k.succ)‖ ≤ L_v * ‖q₁ - q₂‖ := by
        rw [hv_eq k q₁, hv_eq k q₂, ← WithLp.toLp_sub]
        have hsplit : (S_h (romAsFOM F R) q₁.ofLp F.ζ)⁻¹ *ᵥ r1 -
            (S_h (romAsFOM F R) q₂.ofLp F.ζ)⁻¹ *ᵥ r2 =
            ((S_h (romAsFOM F R) q₁.ofLp F.ζ)⁻¹ - (S_h (romAsFOM F R) q₂.ofLp F.ζ)⁻¹) *ᵥ r2 +
            (S_h (romAsFOM F R) q₁.ofLp F.ζ)⁻¹ *ᵥ (r1 - r2) := by
          simp only [sub_mulVec, mulVec_sub]; abel
        rw [hsplit, WithLp.toLp_add]
        have h1 := (l2_opNorm_mulVec_toLp _ r2).trans (mul_le_mul (hSinv_lip q₁ hq₁ q₂ hq₂)
          hr2_norm (norm_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _)) hLAr_nn)
            (norm_nonneg _)))
        have h2 := (l2_opNorm_mulVec_toLp (S_h (romAsFOM F R) q₁.ofLp F.ζ)⁻¹ (r1 - r2)).trans
          (mul_le_mul (hBinv q₁ hq₁) hr_diff (norm_nonneg _) hBinv_nn)
        exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by dsimp [L_v]; ring)
      have hu_succ : ‖WithLp.toLp 2 (romPrimalU F R q₁.ofLp k.succ) -
          WithLp.toLp 2 (romPrimalU F R q₂.ofLp k.succ)‖ ≤ L_u * ‖q₁ - q₂‖ := by
        rw [hu_eq k q₁, hu_eq k q₂, ← WithLp.toLp_sub]
        let u₁ := romPrimalU F R q₁.ofLp k.castSucc; let u₂ := romPrimalU F R q₂.ofLp k.castSucc
        let v₁ := romPrimalV F R q₁.ofLp k.castSucc; let v₂ := romPrimalV F R q₂.ofLp k.castSucc
        let w₁ := romPrimalV F R q₁.ofLp k.succ; let w₂ := romPrimalV F R q₂.ofLp k.succ
        have hdiff : u₁ + F.dt • zetaStep F.ζ v₁ w₁ - (u₂ + F.dt • zetaStep F.ζ v₂ w₂) =
            (u₁ - u₂) + F.dt • zetaStep F.ζ (v₁ - v₂) (w₁ - w₂) := by
          simp only [zetaStep_def, smul_add, smul_sub]; abel
        rw [hdiff, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_sub]
        have h1 := norm_add_le (WithLp.toLp 2 u₁ - WithLp.toLp 2 u₂)
          (F.dt • WithLp.toLp 2 (zetaStep F.ζ (v₁ - v₂) (w₁ - w₂)))
        rw [norm_smul, Real.norm_eq_abs] at h1
        have hz := norm_toLp_zetaStep_le F.ζ (v₁ - v₂) (w₁ - w₂)
        rw [WithLp.toLp_sub, WithLp.toLp_sub] at hz
        have hmul := mul_le_mul_of_nonneg_left
          (hz.trans (add_le_add (mul_le_mul_of_nonneg_left hprev.2 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hv_succ (abs_nonneg _)))) (abs_nonneg F.dt)
        have hU0 : ‖WithLp.toLp 2 u₁ - WithLp.toLp 2 u₂‖ ≤ L * ‖q₁ - q₂‖ := hprev.1
        dsimp [L_u]; linarith
      exact ⟨hu_succ.trans (mul_le_mul_of_nonneg_right (le_max_left L_u L_v) (norm_nonneg _)),
        hv_succ.trans (mul_le_mul_of_nonneg_right (le_max_right L_u L_v) (norm_nonneg _))⟩
  choose L_m hL_nn hL_spec using fun k : Fin (F.K + 1) ↦ hstep_lip k.1 (Nat.lt_succ_iff.mp k.2)
  refine ⟨M_U, ∑ k : Fin (F.K + 1), L_m k, hMU_nn, Finset.sum_nonneg fun k _ ↦ hL_nn k, hMU,
    fun k q₁ hq₁ q₂ hq₂ ↦ ?_⟩
  have hle : L_m k ≤ ∑ j : Fin (F.K + 1), L_m j :=
    Finset.single_le_sum (fun j _ ↦ hL_nn j) (Finset.mem_univ k)
  exact ⟨(hL_spec k q₁ hq₁ q₂ hq₂).1.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _)),
    (hL_spec k q₁ hq₁ q₂ hq₂).2.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩

/-- Uniform Lipschitz bound on `romPrimalResidual`, `stateErrorEst`, `romJ`, `objErrorEst`, and
`fomJ - romJ` on any compact trust-region set `K_tr` containing a snapshot-reproducing center
`q_center` where `A_h(\Psi_Q q_r)` is uniformly coercive (`main.tex:1049-1054`). -/
theorem local_error_control_on_compact {F : FOMData} (hF : IsWellPosedFOM F) {R : RBData F}
    (hR : IsOrthonormalRB F R) {K_tr : Set (Q_h R.n_Q)} (hK : IsCompact K_tr)
    {C_norm a_min : ℝ} (hC : 0 ≤ C_norm) (ha : 0 < a_min)
    (hobs : ∀ w : Fin F.N_V → ℝ, mNormSq F.M_C (F.C_mat *ᵥ w) ≤ C_norm ^ 2 * mNormSq F.M_V w)
    (hcoerc : ∀ q_r ∈ K_tr, ∀ w : Fin F.N_V → ℝ,
      a_min * mNormSq F.M_V w ≤ mNormSq (A_h F (R.liftQ q_r).ofLp) w)
    {q_center : Q_h R.n_Q} (hq_center : q_center ∈ K_tr)
    (hu0 : R.liftV R.u0_r = F.u₀) (hv0 : R.liftV R.v0_r = F.v₀)
    (hu_mem : ∀ k : Fin (F.K + 1), fomPrimalU F (R.liftQ q_center).ofLp k ∈ Set.range R.liftV) :
    ∃ C > 0, ∀ q_r ∈ K_tr,
      stateErrorEst F R q_r ≤ C * ‖q_r - q_center‖ ∧
      objErrorEst C_norm a_min (Real.sqrt (F.dt / F.ρ) * stateErrorEst F R q_r) (romJ F R q_r) ≤
        C * ‖q_r - q_center‖ ∧
      |fomJ F (R.liftQ q_r) - romJ F R q_r| ≤ C * ‖q_r - q_center‖ := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨_, hdt, hζ, hρ, _, hMH, hMV, _, hA₀, hAp⟩ := (isWellPosedFOM_def F).mp hF
  have hζ0 : 0 ≤ F.ζ := by linarith [hζ.1]
  have hζ_ne : F.ζ ≠ 0 := by linarith [hζ.1]
  have hAq_psd : ∀ q_r ∈ K_tr, (A_h F (R.liftQ q_r).ofLp).PosSemidef := fun q_r hq ↦
    .of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr (A_h_isSymm hA₀ hAp _)) fun x ↦
      (mul_nonneg ha.le (mNormSq_nonneg hMV.posSemidef x)).trans (hcoerc q_r hq x)
  have hS_fom : ∀ q_r ∈ K_tr, IsUnit (S_h F (R.liftQ q_r).ofLp F.ζ) := fun q_r hq ↦
    (S_h_posDef hρ hMH (hAq_psd q_r hq) (mul_nonneg hζ0 hζ0)).isUnit
  have hS_rom : ∀ q_r ∈ K_tr, IsUnit (S_h (romAsFOM F R) q_r.ofLp F.ζ) := fun q_r hq ↦ by
    refine (S_h_posDef (F := romAsFOM F R) hρ (M_Hr_posDef hMH hR) ?_ (mul_nonneg hζ0 hζ0)).isUnit
    rw [A_h_romAsFOM]; refine A_r_posSemidef ?_; rw [← ofLp_liftQ]; exact hAq_psd q_r hq
  obtain ⟨M_U, L_U, hMU_nn, hLU_nn, hMU, hLU⟩ := lipschitz_romPrimal_on_compact hK hS_rom
  obtain ⟨L_A, hLA_nn, hLA_lip⟩ := lipschitz_dA_l2Op F
  let B_A : ℝ := ‖A_h F (R.liftQ q_center).ofLp‖
  let B_r : ℝ := (|1 - F.ζ| + |F.ζ|) *
    (L_A * ‖liftQCLM R‖ * ‖R.Ψ_V‖ * M_U + B_A * ‖R.Ψ_V‖ * L_U) +
    |F.ρ / F.dt| * ‖F.M_H‖ * ‖R.Ψ_V‖ * (2 * L_U)
  have hA_diff : ∀ q_r ∈ K_tr,
      ‖A_h F (R.liftQ q_r).ofLp - A_h F (R.liftQ q_center).ofLp‖ ≤
        L_A * ‖liftQCLM R‖ * ‖q_r - q_center‖ := fun q_r _ ↦ by
    have hQ : ‖R.liftQ q_r - R.liftQ q_center‖ ≤ ‖liftQCLM R‖ * ‖q_r - q_center‖ := by
      simpa only [← liftQCLM_apply, ← map_sub] using (liftQCLM R).le_opNorm (q_r - q_center)
    exact (hLA_lip (R.liftQ q_r) (R.liftQ q_center)).trans
      ((mul_le_mul_of_nonneg_left hQ hLA_nn).trans_eq (by ring))
  have hres_center : ∀ k : Fin F.K, romPrimalResidual F R q_center k = 0 := fun k ↦
    romPrimalResidual_eq_zero_of_mem_range hdt.ne' hζ_ne (hS_fom q_center hq_center)
      (hS_rom q_center hq_center) hu0 hv0 hu_mem k
  have hres_lip : ∀ k : Fin F.K, ∀ q_r ∈ K_tr,
      ‖WithLp.toLp 2 (romPrimalResidual F R q_r k)‖ ≤ B_r * ‖q_r - q_center‖ := fun k q_r hq ↦ by
    rw [← sub_zero (romPrimalResidual F R q_r k), ← hres_center k,
      romPrimalResidual_def, romPrimalResidual_def, primalResidual_def, primalResidual_def]
    let dU := fun j ↦ romLiftedU F R q_r j - romLiftedU F R q_center j
    let dV := fun j ↦ romLiftedV F R q_r j - romLiftedV F R q_center j
    have hsub :
        (zetaStep F.ζ (F.l_h k.castSucc) (F.l_h k.succ) -
          A_h F (R.liftQ q_r).ofLp *ᵥ
            zetaStep F.ζ (romLiftedU F R q_r k.castSucc) (romLiftedU F R q_r k.succ) -
          (F.ρ / F.dt) • (F.M_H *ᵥ (romLiftedV F R q_r k.succ - romLiftedV F R q_r k.castSucc))) -
        (zetaStep F.ζ (F.l_h k.castSucc) (F.l_h k.succ) -
          A_h F (R.liftQ q_center).ofLp *ᵥ
            zetaStep F.ζ (romLiftedU F R q_center k.castSucc) (romLiftedU F R q_center k.succ) -
          (F.ρ / F.dt) • (F.M_H *ᵥ
            (romLiftedV F R q_center k.succ - romLiftedV F R q_center k.castSucc))) =
        -((A_h F (R.liftQ q_r).ofLp - A_h F (R.liftQ q_center).ofLp) *ᵥ
            zetaStep F.ζ (romLiftedU F R q_r k.castSucc) (romLiftedU F R q_r k.succ) +
          A_h F (R.liftQ q_center).ofLp *ᵥ zetaStep F.ζ (dU k.castSucc) (dU k.succ)) -
        (F.ρ / F.dt) • (F.M_H *ᵥ (dV k.succ - dV k.castSucc)) := by
      dsimp [dU, dV]; simp only [zetaStep_sub, sub_mulVec, mulVec_sub, smul_sub]; abel
    rw [hsub, WithLp.toLp_sub, WithLp.toLp_neg, WithLp.toLp_add, WithLp.toLp_smul]
    have hU_bdd : ∀ j, ‖WithLp.toLp 2 (romLiftedU F R q_r j)‖ ≤ ‖R.Ψ_V‖ * M_U := fun j ↦ by
      rw [romLiftedU_def, liftV_def]
      exact (l2_opNorm_mulVec_toLp _ _).trans
        (mul_le_mul_of_nonneg_left (hMU j q_r hq).1 (norm_nonneg _))
    have hU_diff : ∀ j, ‖WithLp.toLp 2 (dU j)‖ ≤ ‖R.Ψ_V‖ * L_U * ‖q_r - q_center‖ := fun j ↦ by
      dsimp [dU]; rw [romLiftedU_def, romLiftedU_def, liftV_def, liftV_def, ← WithLp.toLp_sub,
        ← mulVec_sub]
      have hsub_u : ‖WithLp.toLp 2 (romPrimalU F R q_r.ofLp j -
          romPrimalU F R q_center.ofLp j)‖ ≤ L_U * ‖q_r - q_center‖ := by
        rw [WithLp.toLp_sub]; exact (hLU j q_r hq q_center hq_center).1
      exact ((l2_opNorm_mulVec_toLp R.Ψ_V _).trans
        (mul_le_mul_of_nonneg_left hsub_u (norm_nonneg R.Ψ_V))).trans_eq (by ring)
    have hV_diff : ∀ j, ‖WithLp.toLp 2 (dV j)‖ ≤ ‖R.Ψ_V‖ * L_U * ‖q_r - q_center‖ := fun j ↦ by
      dsimp [dV]; rw [romLiftedV_def, romLiftedV_def, liftV_def, liftV_def, ← WithLp.toLp_sub,
        ← mulVec_sub]
      have hsub_v : ‖WithLp.toLp 2 (romPrimalV F R q_r.ofLp j -
          romPrimalV F R q_center.ofLp j)‖ ≤ L_U * ‖q_r - q_center‖ := by
        rw [WithLp.toLp_sub]; exact (hLU j q_r hq q_center hq_center).2
      exact ((l2_opNorm_mulVec_toLp R.Ψ_V _).trans
        (mul_le_mul_of_nonneg_left hsub_v (norm_nonneg R.Ψ_V))).trans_eq (by ring)
    have hz1 := (norm_toLp_zetaStep_le F.ζ (romLiftedU F R q_r k.castSucc)
        (romLiftedU F R q_r k.succ)).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hU_bdd k.castSucc) (abs_nonneg (1 - F.ζ)))
      (mul_le_mul_of_nonneg_left (hU_bdd k.succ) (abs_nonneg F.ζ)))
    have hz2 := (norm_toLp_zetaStep_le F.ζ (dU k.castSucc) (dU k.succ)).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hU_diff k.castSucc) (abs_nonneg (1 - F.ζ)))
      (mul_le_mul_of_nonneg_left (hU_diff k.succ) (abs_nonneg F.ζ)))
    let t1 := WithLp.toLp 2 ((A_h F (R.liftQ q_r).ofLp - A_h F (R.liftQ q_center).ofLp) *ᵥ
      zetaStep F.ζ (romLiftedU F R q_r k.castSucc) (romLiftedU F R q_r k.succ))
    let t2 := WithLp.toLp 2 (A_h F (R.liftQ q_center).ofLp *ᵥ
      zetaStep F.ζ (dU k.castSucc) (dU k.succ))
    let t3 := (F.ρ / F.dt) • WithLp.toLp 2 (F.M_H *ᵥ (dV k.succ - dV k.castSucc))
    have ht1 : ‖t1‖ ≤ (|1 - F.ζ| + |F.ζ|) * (L_A * ‖liftQCLM R‖ * ‖R.Ψ_V‖ * M_U) *
        ‖q_r - q_center‖ :=
      ((l2_opNorm_mulVec_toLp _ _).trans (mul_le_mul (hA_diff q_r hq) hz1 (norm_nonneg _)
        (mul_nonneg (mul_nonneg hLA_nn (norm_nonneg _)) (norm_nonneg _)))).trans_eq (by ring)
    have ht2 : ‖t2‖ ≤ (|1 - F.ζ| + |F.ζ|) * (B_A * ‖R.Ψ_V‖ * L_U) * ‖q_r - q_center‖ :=
      ((l2_opNorm_mulVec_toLp _ _).trans (mul_le_mul_of_nonneg_left hz2 (norm_nonneg _))).trans_eq
        (by ring)
    have ht3 : ‖t3‖ ≤ |F.ρ / F.dt| * ‖F.M_H‖ * ‖R.Ψ_V‖ * (2 * L_U) * ‖q_r - q_center‖ := by
      dsimp [t3]; rw [norm_smul, Real.norm_eq_abs]
      have hM_le := l2_opNorm_mulVec_toLp F.M_H (dV k.succ - dV k.castSucc)
      rw [WithLp.toLp_sub] at hM_le
      have hvs := (norm_sub_le _ _).trans (add_le_add (hV_diff k.succ) (hV_diff k.castSucc))
      exact (mul_le_mul_of_nonneg_left (hM_le.trans (mul_le_mul_of_nonneg_left hvs
        (norm_nonneg _))) (abs_nonneg _)).trans_eq (by ring)
    have htri : ‖-(t1 + t2) - t3‖ ≤ ‖t1‖ + ‖t2‖ + ‖t3‖ :=
      (norm_sub_le (-(t1 + t2)) t3).trans
        (add_le_add ((norm_neg (t1 + t2)).le.trans (norm_add_le t1 t2)) le_rfl)
    exact (htri.trans (add_le_add (add_le_add ht1 ht2) ht3)).trans_eq (by dsimp [B_r]; ring)
  let C_est : ℝ := 2 * Real.sqrt F.K * (F.dt * F.K * Real.sqrt ‖F.M_H⁻¹‖ * B_r)
  have hCest_nn : 0 ≤ C_est := by dsimp [C_est, B_r]; positivity
  have hest_bound : ∀ q_r ∈ K_tr, stateErrorEst F R q_r ≤ C_est * ‖q_r - q_center‖ :=
    fun q_r hq ↦ by
      rw [stateErrorEst_def]
      have hterm : ∀ k : Fin F.K, F.dt * ∑ k' ∈ Finset.univ.filter (· ≤ k),
            dualNormHh F (romPrimalResidual F R q_r k') ≤
          (F.dt * F.K * Real.sqrt ‖F.M_H⁻¹‖ * B_r) * ‖q_r - q_center‖ := fun k ↦ by
        have h1 : ∀ k', dualNormHh F (romPrimalResidual F R q_r k') ≤
            Real.sqrt ‖F.M_H⁻¹‖ * B_r * ‖q_r - q_center‖ := fun k' ↦ by
          have h0 := Real.sqrt_le_sqrt
            (mNormSq_le_l2OpNorm F.M_H⁻¹ (romPrimalResidual F R q_r k'))
          rw [Real.sqrt_mul (norm_nonneg (F.M_H⁻¹)), Real.sqrt_sq (norm_nonneg _)] at h0
          exact h0.trans ((mul_le_mul_of_nonneg_left (hres_lip k' q_r hq)
            (Real.sqrt_nonneg _)).trans_eq (by ring))
        have h2 : ∑ k' ∈ Finset.univ.filter (· ≤ k),
              dualNormHh F (romPrimalResidual F R q_r k') ≤
            ((Finset.univ.filter (· ≤ k)).card : ℝ) *
              (Real.sqrt ‖F.M_H⁻¹‖ * B_r * ‖q_r - q_center‖) :=
          (Finset.sum_le_sum fun k' _ ↦ h1 k').trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
        have hcard : ((Finset.univ.filter (· ≤ k)).card : ℝ) ≤ F.K := by
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
        have hsum_res := h2.trans (mul_le_mul_of_nonneg_right hcard (by dsimp [B_r]; positivity))
        exact (mul_le_mul_of_nonneg_left hsum_res hdt.le).trans_eq (by ring)
      have hsum_sq : ∑ k : Fin F.K, (F.dt * ∑ k' ∈ Finset.univ.filter (· ≤ k),
            dualNormHh F (romPrimalResidual F R q_r k')) ^ 2 ≤
          F.K * ((F.dt * F.K * Real.sqrt ‖F.M_H⁻¹‖ * B_r) * ‖q_r - q_center‖) ^ 2 :=
        (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀
          (mul_nonneg hdt.le (Finset.sum_nonneg fun _ _ ↦ dualNormHh_nonneg _ _))
          (hterm k) 2).trans_eq (by
            rw [Finset.sum_const (s := (Finset.univ : Finset (Fin F.K))), Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul])
      have hsqrt := (Real.sqrt_le_sqrt hsum_sq).trans_eq
        (by rw [Real.sqrt_mul (Nat.cast_nonneg F.K), Real.sqrt_sq (by positivity)])
      exact (mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
        (by dsimp [C_est]; ring)
  obtain ⟨B_d, hBd⟩ := hK.bddAbove_image
    (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
  let D_tr : ℝ := max B_d 0
  have hDtr : ∀ q_r ∈ K_tr, ‖q_r - q_center‖ ≤ D_tr := fun q_r hq ↦
    (hBd ⟨q_r, hq, rfl⟩).trans (le_max_left _ _)
  let M_J : ℝ := (F.dt / 2) * ∑ k : Fin F.K, ‖F.M_C‖ *
    (‖F.C_mat‖ * (‖R.Ψ_V‖ * M_U) + ‖WithLp.toLp 2 (F.y_h_delta k.succ)‖) ^ 2
  have hMJ : ∀ q_r ∈ K_tr, romJ F R q_r ≤ M_J := fun q_r hq ↦ by
    rw [romJ_eq_lifted_misfit]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
    let v := F.C_mat *ᵥ romLiftedU F R q_r k.succ - F.y_h_delta k.succ
    have hU : ‖WithLp.toLp 2 (romLiftedU F R q_r k.succ)‖ ≤ ‖R.Ψ_V‖ * M_U := by
      rw [romLiftedU_def, liftV_def]
      exact (l2_opNorm_mulVec_toLp _ _).trans
        (mul_le_mul_of_nonneg_left (hMU k.succ q_r hq).1 (norm_nonneg _))
    have hv_norm : ‖WithLp.toLp 2 v‖ ≤
        ‖F.C_mat‖ * (‖R.Ψ_V‖ * M_U) + ‖WithLp.toLp 2 (F.y_h_delta k.succ)‖ := by
      dsimp [v]
      exact (norm_sub_le _ _).trans (add_le_add
        ((l2_opNorm_mulVec_toLp _ _).trans (mul_le_mul_of_nonneg_left hU (norm_nonneg _))) le_rfl)
    exact (mNormSq_le_l2OpNorm F.M_C v).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv_norm 2) (norm_nonneg _))
  let C_obj : ℝ := (C_norm ^ 2 / (2 * a_min)) * ((Real.sqrt (F.dt / F.ρ) * C_est) ^ 2 * D_tr) +
    C_norm * Real.sqrt (2 * M_J / a_min) * (Real.sqrt (F.dt / F.ρ) * C_est)
  let C : ℝ := max C_est C_obj + 1
  refine ⟨C, by positivity, fun q_r hq ↦ ?_⟩
  have h1 : stateErrorEst F R q_r ≤ C * ‖q_r - q_center‖ :=
    (hest_bound q_r hq).trans (mul_le_mul_of_nonneg_right
      (by dsimp [C]; linarith [le_max_left C_est C_obj]) (norm_nonneg _))
  have h2 : objErrorEst C_norm a_min (Real.sqrt (F.dt / F.ρ) * stateErrorEst F R q_r)
      (romJ F R q_r) ≤ C * ‖q_r - q_center‖ := by
    let δ := Real.sqrt (F.dt / F.ρ) * stateErrorEst F R q_r
    have hδ_le : δ ≤ (Real.sqrt (F.dt / F.ρ) * C_est) * ‖q_r - q_center‖ :=
      (mul_le_mul_of_nonneg_left (hest_bound q_r hq) (Real.sqrt_nonneg _)).trans_eq (by ring)
    have hδ_sq : δ ^ 2 ≤ ((Real.sqrt (F.dt / F.ρ) * C_est) ^ 2 * D_tr) * ‖q_r - q_center‖ := by
      have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (stateErrorEst_nonneg _ _ _))
        hδ_le 2
      have hdiam := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hDtr q_r hq) (sq_nonneg (Real.sqrt (F.dt / F.ρ) * C_est)))
        (norm_nonneg (q_r - q_center))
      exact hsq.trans ((by ring : ((Real.sqrt (F.dt / F.ρ) * C_est) * ‖q_r - q_center‖) ^ 2 =
        (Real.sqrt (F.dt / F.ρ) * C_est) ^ 2 * ‖q_r - q_center‖ * ‖q_r - q_center‖).le.trans
        (hdiam.trans_eq (by ring)))
    have hJ_le : Real.sqrt (2 * romJ F R q_r / a_min) ≤ Real.sqrt (2 * M_J / a_min) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hMJ q_r hq) (by norm_num)) ha.le)
    rw [objErrorEst_def]
    have hterm1 : (C_norm ^ 2 / (2 * a_min)) * δ ^ 2 ≤
        ((C_norm ^ 2 / (2 * a_min)) * ((Real.sqrt (F.dt / F.ρ) * C_est) ^ 2 * D_tr)) *
          ‖q_r - q_center‖ :=
      (mul_le_mul_of_nonneg_left hδ_sq (div_nonneg (sq_nonneg _) (by positivity))).trans_eq
        (by ring)
    have hterm2 : C_norm * Real.sqrt (2 * romJ F R q_r / a_min) * δ ≤
        (C_norm * Real.sqrt (2 * M_J / a_min) * (Real.sqrt (F.dt / F.ρ) * C_est)) *
          ‖q_r - q_center‖ :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hJ_le hC) hδ_le
        (mul_nonneg (Real.sqrt_nonneg _) (stateErrorEst_nonneg _ _ _))
        (mul_nonneg hC (Real.sqrt_nonneg _))).trans_eq (by ring)
    have hC_ge : C_obj ≤ C := by dsimp [C]; linarith [le_max_right C_est C_obj]
    exact ((add_le_add hterm1 hterm2).trans_eq (by dsimp [C_obj]; ring)).trans
      (mul_le_mul_of_nonneg_right hC_ge (norm_nonneg _))
  exact ⟨h1, h2, (objective_apost_error_est_residual hF hR hu0 hv0 hC ha hobs
    (hcoerc q_r hq)).trans h2⟩

end LocalErrorControl

end Papers.arxiv_2605_19896

end
