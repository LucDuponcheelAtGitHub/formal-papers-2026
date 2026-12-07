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

public import Papers.arxiv_2605_19896.DiscreteBochner
public import PaperLib.Optimization.TrustRegion.SubspaceUpdate
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Finite-Element Sensitivity, Backward Adjoint, Gradients, and FOM-IRGNM (`arXiv:2605.19896v2`)

Formalization of the Fréchet derivative of the discrete primal $\zeta$-scheme, the discrete
misfit objective $J_h$, the backward adjoint $\zeta$-scheme, discrete integration by parts,
exact $M_Q$-gradients $\nabla J_h$ and $\nabla \tilde{J}_h$, and FOM-IRGNM optimality
characterizations from Section 3.1 of *Adaptive Reduced-Basis Trust-Region Methods for Defect
Identification in Elastic Materials* (`arXiv:2605.19896v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_19896.fomLinPrimalU`, `Papers.arxiv_2605_19896.fomLinPrimalV`,
  `Papers.arxiv_2605_19896.fomLinPrimalULin`, `Papers.arxiv_2605_19896.fomLinPrimalVLin`,
  `Papers.arxiv_2605_19896.hasFDerivAt_fomPrimal`: Fréchet differentiability of the FOM
  primal trajectory (`\eqref{eq:FOM_lin_primal_PDE_system}`).
* `Papers.arxiv_2605_19896.fomMisfit`, `Papers.arxiv_2605_19896.fomJ`,
  `Papers.arxiv_2605_19896.fomJ_eq_quadratic_expansion`, `Papers.arxiv_2605_19896.fomJZeta`:
  discrete misfit objective (`\eqref{eq:J_h}`).
* `Papers.arxiv_2605_19896.IsAdjointODE`, `Papers.arxiv_2605_19896.IsAdjointBlockSystem`,
  `Papers.arxiv_2605_19896.isAdjointODE_iff_blockSystem`,
  `Papers.arxiv_2605_19896.existsUnique_adjoint`,
  `Papers.arxiv_2605_19896.discrete_integration_by_parts`,
  `Papers.arxiv_2605_19896.adjointEndpointForcing`, `Papers.arxiv_2605_19896.fomAdjointP`,
  `Papers.arxiv_2605_19896.fomAdjointW`: backward adjoint $\zeta$-scheme
  (`\eqref{eq:FOM_adjoint_PDE_system}`) and discrete integration by parts.
* `Papers.arxiv_2605_19896.hasFDerivAt_fomJ`, `Papers.arxiv_2605_19896.fderiv_fomJ_apply`,
  `Papers.arxiv_2605_19896.fomGradJ`, `Papers.arxiv_2605_19896.mInner_fomGradJ_eq_fderiv`,
  `Papers.arxiv_2605_19896.fomLinObjective`, `Papers.arxiv_2605_19896.fomLinAdjointP`,
  `Papers.arxiv_2605_19896.fomLinGrad`, `Papers.arxiv_2605_19896.hasFDerivAt_fomLinObjective`,
  `Papers.arxiv_2605_19896.IsFOMMinimizer`, `Papers.arxiv_2605_19896.IsFOMIRGNMMinimizer`,
  `Papers.arxiv_2605_19896.fomAdaptiveAlphaCond`,
  `Papers.arxiv_2605_19896.isFOMMinimizer_criticality`,
  `Papers.arxiv_2605_19896.isFOMIRGNMMinimizer_iff_criticality`: exact discrete gradients,
  FOM-IRGNM subproblem (`\eqref{prob:lin_prob_FOM}`), and KKT projection criticality.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.19896v2`), Section 3.1: `\eqref{eq:J_h}`,
`\eqref{eq:FOM_adjoint_PDE_system}`,
`\eqref{eq:FOM_lin_primal_PDE_system}`--`\eqref{eq:FOM_lin_adjoint_PDE_system}`,
`\eqref{eq:minJ_FOM}`, `\eqref{prob:lin_prob_FOM}`, and `\eqref{eq:choice_of_alpha_FOM}`.

## Formalization Notes

* Discrete gradient (`main.tex:719`, `784`, `880`, `932`): `main.tex` sums
  $\bm{B}_h(u_h^k)^\top \bm{p}_h^k$
  over $k = 1, \dots, K$ with terminal condition $\bm{p}_h^K = 0$; the exact derivative of $J_h$
  (`hasFDerivAt_fomJ`, `fomGradJ`) pairs $\zeta$-weighted steps
  $\zeta\text{-step}(p^{k+1}, p^k)$ and $\zeta\text{-step}(u^k, u^{k+1})$ with backward
  $\zeta$-recursion endpoint forcing `adjointEndpointForcing`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_19896

open Matrix
open scoped InnerProductSpace Matrix Topology

/-! ### 1. Linearized FOM Primal System & Fréchet Differentiability -/

section LinearizedPrimal

/-- Linearized primal forcing `R_{3,h}^{k + \zeta}(u_h, d_h) = - dA(d_h) u_h^{k + \zeta}`. -/
def fomLinPrimalForcing (F : FOMData) (q d : Q_h F.N_Q) (k : Fin F.K) :
    Fin F.N_V → ℝ :=
  -(dA F d.ofLp) *ᵥ zetaStep F.ζ (fomPrimalU F q.ofLp k.castSucc) (fomPrimalU F q.ofLp k.succ)

lemma fomLinPrimalForcing_def (F : FOMData) (q d : Q_h F.N_Q) (k : Fin F.K) :
    fomLinPrimalForcing F q d k =
      -(dA F d.ofLp) *ᵥ zetaStep F.ζ (fomPrimalU F q.ofLp k.castSucc)
        (fomPrimalU F q.ofLp k.succ) := by rfl

/-- Linearized FOM primal displacement trajectory `\tilde{u}_h(q, d)`. -/
def fomLinPrimalU (F : FOMData) (q d : Q_h F.N_Q) :
    Fin (F.K + 1) → (Fin F.N_V → ℝ) :=
  primalSolveU F q.ofLp 0 0 (fomLinPrimalForcing F q d)

/-- Linearized FOM primal velocity trajectory `\dot{\tilde{u}}_h(q, d)`. -/
def fomLinPrimalV (F : FOMData) (q d : Q_h F.N_Q) :
    Fin (F.K + 1) → (Fin F.N_V → ℝ) :=
  primalSolveV F q.ofLp 0 0 (fomLinPrimalForcing F q d)

lemma fomLinPrimalU_def (F : FOMData) (q d : Q_h F.N_Q) :
    fomLinPrimalU F q d = primalSolveU F q.ofLp 0 0 (fomLinPrimalForcing F q d) := by rfl

lemma fomLinPrimalV_def (F : FOMData) (q d : Q_h F.N_Q) :
    fomLinPrimalV F q d = primalSolveV F q.ofLp 0 0 (fomLinPrimalForcing F q d) := by rfl

@[simp] lemma fomLinPrimalU_zero (F : FOMData) (q d : Q_h F.N_Q) :
    fomLinPrimalU F q d 0 = 0 := by rw [fomLinPrimalU_def, primalSolveU_zero]

@[simp] lemma fomLinPrimalV_zero (F : FOMData) (q d : Q_h F.N_Q) :
    fomLinPrimalV F q d 0 = 0 := by rw [fomLinPrimalV_def, primalSolveV_zero]

lemma fomLinPrimalV_succ (F : FOMData) (q d : Q_h F.N_Q) (k : Fin F.K) :
    fomLinPrimalV F q d k.succ = (S_h F q.ofLp F.ζ)⁻¹ *ᵥ (S_h F q.ofLp (F.ζ - 1) *ᵥ
      fomLinPrimalV F q d k.castSucc - F.dt • (A_h F q.ofLp) *ᵥ
      fomLinPrimalU F q d k.castSucc + F.dt • fomLinPrimalForcing F q d k) := by
  rw [fomLinPrimalU_def, fomLinPrimalV_def]
  exact primalSolveV_succ F q.ofLp 0 0 (fomLinPrimalForcing F q d) k

lemma fomLinPrimalU_succ (F : FOMData) (q d : Q_h F.N_Q) (k : Fin F.K) :
    fomLinPrimalU F q d k.succ = fomLinPrimalU F q d k.castSucc +
      F.dt • zetaStep F.ζ (fomLinPrimalV F q d k.castSucc)
        (fomLinPrimalV F q d k.succ) := by
  rw [fomLinPrimalU_def, fomLinPrimalV_def]
  exact primalSolveU_succ F q.ofLp 0 0 (fomLinPrimalForcing F q d) k

lemma isPrimalBlockSystem_fomLinPrimal {F : FOMData} {q : Q_h F.N_Q}
    (hS : IsUnit (S_h F q.ofLp F.ζ)) (d : Q_h F.N_Q) :
    IsPrimalBlockSystem F q.ofLp 0 0 (fomLinPrimalForcing F q d)
      (fomLinPrimalU F q d) (fomLinPrimalV F q d) := by
  rw [fomLinPrimalU_def, fomLinPrimalV_def]
  exact isPrimalBlockSystem_primalSolve hS 0 0 (fomLinPrimalForcing F q d)

lemma isPrimalODE_fomLinPrimal {F : FOMData} (hdt : F.dt ≠ 0) {q : Q_h F.N_Q}
    (hS : IsUnit (S_h F q.ofLp F.ζ)) (d : Q_h F.N_Q) :
    IsPrimalODE F q.ofLp 0 0 (fomLinPrimalForcing F q d)
      (fomLinPrimalU F q d) (fomLinPrimalV F q d) :=
  (isPrimalODE_iff_blockSystem hdt _ _ _ _ _ _).2 (isPrimalBlockSystem_fomLinPrimal hS d)

lemma fomLinPrimalForcing_add (F : FOMData) (q d₁ d₂ : Q_h F.N_Q) :
    fomLinPrimalForcing F q (d₁ + d₂) =
      fomLinPrimalForcing F q d₁ + fomLinPrimalForcing F q d₂ := by
  ext k i; simp only [fomLinPrimalForcing, Pi.add_apply, WithLp.ofLp_add, dA_add, neg_mulVec,
    add_mulVec, neg_add_rev]; ring

lemma fomLinPrimalForcing_smul (F : FOMData) (q : Q_h F.N_Q) (c : ℝ) (d : Q_h F.N_Q) :
    fomLinPrimalForcing F q (c • d) = c • fomLinPrimalForcing F q d := by
  ext k i; simp only [fomLinPrimalForcing, Pi.smul_apply, WithLp.ofLp_smul, dA_smul, neg_mulVec,
    smul_mulVec, Pi.neg_apply, smul_eq_mul]; ring

/-- Continuous linear sensitivity operator `d ↦ \tilde{u}_h^k(q, d)` in `EuclideanSpace ℝ`. -/
def fomLinPrimalULin (F : FOMData) (q : Q_h F.N_Q) (hS : IsUnit (S_h F q.ofLp F.ζ))
    (k : Fin (F.K + 1)) : Q_h F.N_Q →L[ℝ] EuclideanSpace ℝ (Fin F.N_V) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d ↦ WithLp.toLp 2 (fomLinPrimalU F q d k)
      map_add' := fun d₁ d₂ ↦ by
        have h := (primalSolve_add hS 0 0 0 0 (fomLinPrimalForcing F q d₁)
          (fomLinPrimalForcing F q d₂)).1
        simp only [add_zero, ← fomLinPrimalForcing_add] at h
        ext i; exact congr_fun (congr_fun h k) i
      map_smul' := fun c d ↦ by
        have h := (primalSolve_smul hS c 0 0 (fomLinPrimalForcing F q d)).1
        simp only [smul_zero, ← fomLinPrimalForcing_smul] at h
        ext i; exact congr_fun (congr_fun h k) i }

/-- Continuous linear sensitivity operator `d ↦ \dot{\tilde{u}}_h^k(q, d)` in `EuclideanSpace ℝ`. -/
def fomLinPrimalVLin (F : FOMData) (q : Q_h F.N_Q) (hS : IsUnit (S_h F q.ofLp F.ζ))
    (k : Fin (F.K + 1)) : Q_h F.N_Q →L[ℝ] EuclideanSpace ℝ (Fin F.N_V) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d ↦ WithLp.toLp 2 (fomLinPrimalV F q d k)
      map_add' := fun d₁ d₂ ↦ by
        have h := (primalSolve_add hS 0 0 0 0 (fomLinPrimalForcing F q d₁)
          (fomLinPrimalForcing F q d₂)).2
        simp only [add_zero, ← fomLinPrimalForcing_add] at h
        ext i; exact congr_fun (congr_fun h k) i
      map_smul' := fun c d ↦ by
        have h := (primalSolve_smul hS c 0 0 (fomLinPrimalForcing F q d)).2
        simp only [smul_zero, ← fomLinPrimalForcing_smul] at h
        ext i; exact congr_fun (congr_fun h k) i }

@[simp] lemma fomLinPrimalULin_apply (F : FOMData) (q : Q_h F.N_Q)
    (hS : IsUnit (S_h F q.ofLp F.ζ)) (k : Fin (F.K + 1)) (d : Q_h F.N_Q) :
    (fomLinPrimalULin F q hS k d).ofLp = fomLinPrimalU F q d k := by rfl

@[simp] lemma fomLinPrimalVLin_apply (F : FOMData) (q : Q_h F.N_Q)
    (hS : IsUnit (S_h F q.ofLp F.ζ)) (k : Fin (F.K + 1)) (d : Q_h F.N_Q) :
    (fomLinPrimalVLin F q hS k d).ofLp = fomLinPrimalV F q d k := by rfl

lemma fomLinPrimalU_zero_dir {F : FOMData} {q : Q_h F.N_Q} (hS : IsUnit (S_h F q.ofLp F.ζ)) :
    fomLinPrimalU F q 0 = 0 := by
  ext k i
  simpa only [fomLinPrimalULin_apply, WithLp.ofLp_zero, Pi.zero_apply] using
    congr_fun (congr_arg WithLp.ofLp (map_zero (fomLinPrimalULin F q hS k))) i

/-- Exact Fréchet differentiability of `(fomPrimalU, fomPrimalV)` w.r.t. `q : Q_h F.N_Q`. -/
theorem hasFDerivAt_fomPrimal {F : FOMData} (q₀ : Q_h F.N_Q) (hS : IsUnit (S_h F q₀.ofLp F.ζ))
    (k : Fin (F.K + 1)) :
    HasFDerivAt (fun q : Q_h F.N_Q ↦ WithLp.toLp 2 (fomPrimalU F q.ofLp k))
        (fomLinPrimalULin F q₀ hS k) q₀ ∧
      HasFDerivAt (fun q : Q_h F.N_Q ↦ WithLp.toLp 2 (fomPrimalV F q.ofLp k))
        (fomLinPrimalVLin F q₀ hS k) q₀ := by
  let Φ := Matrix.toEuclideanCLM (n := Fin F.N_V) (𝕜 := ℝ)
  open scoped Matrix.Norms.L2Operator in
  let Φ_clm : Matrix (Fin F.N_V) (Fin F.N_V) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin F.N_V) →L[ℝ] EuclideanSpace ℝ (Fin F.N_V)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ Φ M, map_add' := fun A B ↦ map_add Φ A B,
        map_smul' := fun c A ↦ map_smul Φ c A }
  open scoped Matrix.Norms.L2Operator in
  let L_mat : Q_h F.N_Q →L[ℝ] Matrix (Fin F.N_V) (Fin F.N_V) ℝ :=
    ∑ p : Fin F.N_Q, (PiLp.proj 2 (fun _ : Fin F.N_Q ↦ ℝ) p).smulRight (F.Ap p)
  have hL_mat : ∀ q : Q_h F.N_Q, L_mat q = dA F q.ofLp := fun q ↦ by simp [L_mat, dA_def]
  let L_dA : Q_h F.N_Q →L[ℝ] (EuclideanSpace ℝ (Fin F.N_V) →L[ℝ] EuclideanSpace ℝ (Fin F.N_V)) :=
    Φ_clm.comp L_mat
  have hL_dA : ∀ q : Q_h F.N_Q, L_dA q = Φ (dA F q.ofLp) := fun q ↦ by
    simp [L_dA, Φ_clm, hL_mat]
  have hA_fd : HasFDerivAt (fun q : Q_h F.N_Q ↦ Φ (A_h F q.ofLp)) L_dA q₀ := by
    have heq : ∀ q : Q_h F.N_Q, Φ (A_h F q.ofLp) = Φ F.A₀ + L_dA q := fun q ↦ by
      rw [A_h_def, ← dA_def, map_add, hL_dA]
    simpa only [funext heq] using L_dA.hasFDerivAt.const_add (Φ F.A₀)
  have hS_fd : ∀ χ, HasFDerivAt (fun q : Q_h F.N_Q ↦ Φ (S_h F q.ofLp χ))
      ((F.dt ^ 2 * F.ζ * χ) • L_dA) q₀ := fun χ ↦ by
    have heq : ∀ q : Q_h F.N_Q, Φ (S_h F q.ofLp χ) =
        Φ (F.ρ • F.M_H + (F.dt ^ 2 * F.ζ * χ) • F.A₀) + ((F.dt ^ 2 * F.ζ * χ) • L_dA) q :=
      fun q ↦ by simp only [smul_apply, hL_dA, S_h_def, A_h_def, ← dA_def, smul_add, ← add_assoc,
        map_add, map_smul]
    simpa only [funext heq] using ((F.dt ^ 2 * F.ζ * χ) • L_dA).hasFDerivAt.const_add _
  open scoped Matrix.Norms.L2Operator in
  let Sinv_d : Q_h F.N_Q →L[ℝ] Matrix (Fin F.N_V) (Fin F.N_V) ℝ :=
    (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin F.N_V) (Fin F.N_V) ℝ)
      ↑hS.unit⁻¹ ↑hS.unit⁻¹).comp ((F.dt ^ 2 * F.ζ ^ 2) • L_mat)
  have hSinv_fd : HasFDerivAt (fun q : Q_h F.N_Q ↦ Φ (S_h F q.ofLp F.ζ)⁻¹)
      (Φ_clm.comp Sinv_d) q₀ := by
    open scoped Matrix.Norms.L2Operator in
    have hS_mat : HasFDerivAt (fun q : Q_h F.N_Q ↦ S_h F q.ofLp F.ζ)
        ((F.dt ^ 2 * F.ζ ^ 2) • L_mat) q₀ := by
      have heq : ∀ q : Q_h F.N_Q, S_h F q.ofLp F.ζ =
          (F.ρ • F.M_H + (F.dt ^ 2 * F.ζ ^ 2) • F.A₀) + ((F.dt ^ 2 * F.ζ ^ 2) • L_mat) q :=
        fun q ↦ by ext i j; simp [smul_apply, hL_mat, S_h_def, A_h_def, dA_def]; ring
      simpa only [funext heq] using ((F.dt ^ 2 * F.ζ ^ 2) • L_mat).hasFDerivAt.const_add _
    open scoped Matrix.Norms.L2Operator in
    have hinv_mat := (hasFDerivAt_ringInverse (𝕜 := ℝ) hS.unit).comp q₀ hS_mat
    open scoped Matrix.Norms.L2Operator in
    have hcomp := Φ_clm.hasFDerivAt.comp q₀ hinv_mat
    have heq_f : (fun q : Q_h F.N_Q ↦ Φ (S_h F q.ofLp F.ζ)⁻¹) =
        (fun q ↦ Φ_clm (Ring.inverse (S_h F q.ofLp F.ζ))) := by
      ext q i; simp [Φ_clm, Matrix.nonsing_inv_eq_ringInverse]
    rw [heq_f]; exact hcomp
  have hstep : ∀ m : ℕ, ∀ hm : m ≤ F.K,
      ∃ (dU dV : Q_h F.N_Q →L[ℝ] EuclideanSpace ℝ (Fin F.N_V)),
        HasFDerivAt (fun q ↦ WithLp.toLp 2 (fomPrimalU F q.ofLp ⟨m, Nat.lt_succ_of_le hm⟩)) dU q₀ ∧
        HasFDerivAt (fun q ↦ WithLp.toLp 2 (fomPrimalV F q.ofLp ⟨m, Nat.lt_succ_of_le hm⟩)) dV q₀ ∧
        ∀ d, (dU d).ofLp = fomLinPrimalU F q₀ d ⟨m, Nat.lt_succ_of_le hm⟩ ∧
             (dV d).ofLp = fomLinPrimalV F q₀ d ⟨m, Nat.lt_succ_of_le hm⟩ := by
    intro m; induction m with
    | zero =>
      intro _
      refine ⟨0, 0, ?_, ?_, fun d ↦ by simp⟩
      · simpa only [Fin.mk_zero, fomPrimalU_zero] using
          hasFDerivAt_const (WithLp.toLp 2 F.u₀) q₀
      · simpa only [Fin.mk_zero, fomPrimalV_zero] using
          hasFDerivAt_const (WithLp.toLp 2 F.v₀) q₀
    | succ m ih =>
      intro hm; have hmlt : m < F.K := Nat.lt_of_succ_le hm
      obtain ⟨dU, dV, hU_fd, hV_fd, hU_eq⟩ := ih hmlt.le
      let idx : Fin F.K := ⟨m, hmlt⟩
      have hrhs_eq : ∀ q : Q_h F.N_Q, WithLp.toLp 2 (S_h F q.ofLp (F.ζ - 1) *ᵥ
            fomPrimalV F q.ofLp idx.castSucc - F.dt • (A_h F q.ofLp) *ᵥ
            fomPrimalU F q.ofLp idx.castSucc + F.dt • fomPrimalForcing F idx) =
          (Φ (S_h F q.ofLp (F.ζ - 1))) (WithLp.toLp 2 (fomPrimalV F q.ofLp idx.castSucc)) -
            F.dt • (Φ (A_h F q.ofLp)) (WithLp.toLp 2 (fomPrimalU F q.ofLp idx.castSucc)) +
            WithLp.toLp 2 (F.dt • fomPrimalForcing F idx) := fun q ↦ by
        rw [WithLp.toLp_add, WithLp.toLp_sub, WithLp.toLp_smul,
          ← Matrix.toEuclideanCLM_toLp, ← Matrix.toEuclideanCLM_toLp]
      have hrhs_fd := (((hS_fd (F.ζ - 1)).clm_apply hV_fd).sub
        ((hA_fd.clm_apply hU_fd).const_smul F.dt)).add_const
        (WithLp.toLp 2 (F.dt • fomPrimalForcing F idx))
      have hrhs_fd' := hrhs_fd.congr_of_eventuallyEq (Filter.Eventually.of_forall hrhs_eq)
      have hv_succ_eq : ∀ q : Q_h F.N_Q, WithLp.toLp 2 (fomPrimalV F q.ofLp idx.succ) =
          (Φ (S_h F q.ofLp F.ζ)⁻¹) (WithLp.toLp 2 (S_h F q.ofLp (F.ζ - 1) *ᵥ
            fomPrimalV F q.ofLp idx.castSucc - F.dt • (A_h F q.ofLp) *ᵥ
            fomPrimalU F q.ofLp idx.castSucc + F.dt • fomPrimalForcing F idx)) := fun q ↦ by
        rw [fomPrimalV_succ, ← Matrix.toEuclideanCLM_toLp]
      have hv_fd :=
        (hSinv_fd.clm_apply hrhs_fd').congr_of_eventuallyEq (Filter.Eventually.of_forall hv_succ_eq)
      have hu_succ_eq : ∀ q : Q_h F.N_Q, WithLp.toLp 2 (fomPrimalU F q.ofLp idx.succ) =
          WithLp.toLp 2 (fomPrimalU F q.ofLp idx.castSucc) + F.dt • ((1 - F.ζ) •
            WithLp.toLp 2 (fomPrimalV F q.ofLp idx.castSucc) +
            F.ζ • WithLp.toLp 2 (fomPrimalV F q.ofLp idx.succ)) := fun q ↦ by
        rw [fomPrimalU_succ]
        ext i
        simp only [zetaStep_def, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
      have hu_fd := (hU_fd.add (((hV_fd.const_smul (1 - F.ζ)).add
        (hv_fd.const_smul F.ζ)).const_smul F.dt)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hu_succ_eq)
      refine ⟨_, _, hu_fd, hv_fd, fun d ↦ ?_⟩
      have hSinv_eq : (↑hS.unit⁻¹ : Matrix (Fin F.N_V) (Fin F.N_V) ℝ) = (S_h F q₀.ofLp F.ζ)⁻¹ := by
        rw [Matrix.nonsing_inv_eq_ringInverse]; exact (Ring.inverse_unit hS.unit).symm
      have hcast : (⟨m, Nat.lt_succ_of_le hmlt.le⟩ : Fin (F.K + 1)) = idx.castSucc := rfl
      have hdU : (dU d).ofLp = fomLinPrimalU F q₀ d idx.castSucc := (hU_eq d).1
      have hdV : (dV d).ofLp = fomLinPrimalV F q₀ d idx.castSucc := (hU_eq d).2
      suffices hV_then_U : ∀ {P Q : Prop}, Q → (Q → P) → P ∧ Q by
        refine hV_then_U ?_ (fun hlinV ↦ ?_)
        · change _ = fomLinPrimalV F q₀ d idx.succ
          simp only [hcast, add_apply, sub_apply, smul_apply, neg_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
            ContinuousLinearMap.mulLeftRight_apply, Sinv_d, Φ_clm, hL_mat, hL_dA, hSinv_eq, Φ,
            LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
            Matrix.ofLp_toEuclideanCLM, hdU, hdV]
          rw [neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
            ← fomPrimalV_succ F q₀.ofLp idx, smul_mulVec, ← mulVec_neg, ← mulVec_add,
            fomLinPrimalV_succ]
          refine congr_arg ((S_h F q₀.ofLp F.ζ)⁻¹ *ᵥ ·) ?_
          simp only [fomLinPrimalForcing_def, fomPrimalU_succ, zetaStep_def,
            neg_mulVec, mulVec_add, mulVec_smul]
          ext i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
          ring
        · have hlinV' : _ = fomLinPrimalV F q₀ d idx.succ := hlinV
          change _ = fomLinPrimalU F q₀ d idx.succ
          rw [add_apply, smul_apply, add_apply, smul_apply, smul_apply,
            WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_smul,
            WithLp.ofLp_smul, hdU, hdV, hlinV', fomLinPrimalU_succ, zetaStep_def]
      exact fun hQ hQP ↦ ⟨hQP hQ, hQ⟩
  obtain ⟨dU, dV, hU_fd, hV_fd, heq⟩ := hstep k.1 (Nat.lt_succ_iff.mp k.2)
  have hU_clm : dU = fomLinPrimalULin F q₀ hS k :=
    ContinuousLinearMap.ext fun d ↦ WithLp.ofLp_injective 2 <| by
      rw [(heq d).1, fomLinPrimalULin_apply]
  have hV_clm : dV = fomLinPrimalVLin F q₀ hS k :=
    ContinuousLinearMap.ext fun d ↦ WithLp.ofLp_injective 2 <| by
      rw [(heq d).2, fomLinPrimalVLin_apply]
  exact ⟨hU_clm ▸ hU_fd, hV_clm ▸ hV_fd⟩

end LinearizedPrimal

/-! ### 2. Objective `J_h`, Backward Adjoint, Integration by Parts, Gradient & FOM-IRGNM -/

section ObjectiveAdjointAndIRGNM

/-- Discrete observation misfit `C_mat u_h^k(q) - y_h^{\delta,k}` at step `k`. -/
def fomMisfit (F : FOMData) (q : Q_h F.N_Q) (k : Fin (F.K + 1)) : Fin F.N_C → ℝ :=
  F.C_mat *ᵥ (fomPrimalU F q.ofLp k) - F.y_h_delta k

lemma fomMisfit_def (F : FOMData) (q : Q_h F.N_Q) (k : Fin (F.K + 1)) :
    fomMisfit F q k = F.C_mat *ᵥ (fomPrimalU F q.ofLp k) - F.y_h_delta k := by rfl

/-- Discrete FOM tracking objective
`J_h(q) = (\Delta t / 2) \sum_{k=1}^K \|C u_h^k - y_h^{\delta,k}\|_{M_C}^2`. -/
def fomJ (F : FOMData) (q : Q_h F.N_Q) : ℝ :=
  (F.dt / 2) * ∑ k : Fin F.K, mNormSq F.M_C (fomMisfit F q k.succ)

lemma fomJ_def (F : FOMData) (q : Q_h F.N_Q) :
    fomJ F q = (F.dt / 2) * ∑ k : Fin F.K, mNormSq F.M_C (fomMisfit F q k.succ) := by rfl

/-- Midpoint `\zeta`-weighted discrete FOM tracking objective variant. -/
def fomJZeta (F : FOMData) (q : Q_h F.N_Q) : ℝ :=
  (1 / 2) * zetaBochnerInner F.K F.dt F.ζ F.M_C (fomMisfit F q) (fomMisfit F q)

lemma fomJZeta_def (F : FOMData) (q : Q_h F.N_Q) :
    fomJZeta F q =
      (1 / 2) * zetaBochnerInner F.K F.dt F.ζ F.M_C (fomMisfit F q) (fomMisfit F q) := by rfl

lemma fomJ_eq_half_rightBochnerInner (F : FOMData) (q : Q_h F.N_Q) :
    fomJ F q = (1 / 2) * rightBochnerInner F.K F.dt F.M_C (fomMisfit F q) (fomMisfit F q) := by
  simp only [fomJ_def, rightBochnerInner_def, mNormSq_def]; ring

lemma fomJ_nonneg {F : FOMData} (hdt : 0 ≤ F.dt) (hMC : F.M_C.PosSemidef) (q : Q_h F.N_Q) :
    0 ≤ fomJ F q := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ mNormSq_nonneg hMC _)

/-- Quadratic expansion of `J_h(q)` separating data norm, state quadratic form, and cross term. -/
theorem fomJ_eq_quadratic_expansion {F : FOMData} (hMC : F.M_C.IsSymm) (q : Q_h F.N_Q) :
    fomJ F q = F.dt * ∑ k : Fin F.K, (1 / 2) * mNormSq F.M_C (F.y_h_delta k.succ) +
      F.dt * ∑ k : Fin F.K, ((1 / 2) * mNormSq (F.C_matᵀ * F.M_C * F.C_mat)
        (fomPrimalU F q.ofLp k.succ) - dotProduct (fomPrimalU F q.ofLp k.succ)
        (F.C_matᵀ *ᵥ F.M_C *ᵥ F.y_h_delta k.succ)) := by
  simp only [fomJ, fomMisfit, mNormSq_sub hMC, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum]
  have h1 : ∀ k : Fin F.K, F.dt / 2 * mNormSq F.M_C (F.C_mat *ᵥ fomPrimalU F q.ofLp k.succ) =
      F.dt * ((1 / 2) * mNormSq (F.C_matᵀ * F.M_C * F.C_mat) (fomPrimalU F q.ofLp k.succ)) :=
    fun k ↦ by simp only [mNormSq_def, mInner_def, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose]; ring
  have h2 : ∀ k : Fin F.K, F.dt / 2 * (2 * mInner F.M_C (F.C_mat *ᵥ fomPrimalU F q.ofLp k.succ)
      (F.y_h_delta k.succ)) = F.dt * dotProduct (fomPrimalU F q.ofLp k.succ)
      (F.C_matᵀ *ᵥ F.M_C *ᵥ F.y_h_delta k.succ) := fun k ↦ by
    simp only [mInner_def, dotProduct_mulVec, vecMul_transpose]; ring
  simp_rw [h1, h2, ← Finset.mul_sum]; ring

/-- Backward `\zeta`-scheme first-order discrete adjoint system with homogeneous terminal data. -/
@[expose] def IsAdjointODE (F : FOMData) (q : Fin F.N_Q → ℝ) (g : Fin F.K → (Fin F.N_V → ℝ))
    (p w : Fin (F.K + 1) → (Fin F.N_V → ℝ)) : Prop :=
  p (Fin.last F.K) = 0 ∧ w (Fin.last F.K) = 0 ∧ ∀ k : Fin F.K,
    (F.ρ / F.dt) • F.M_H *ᵥ (w k.castSucc - w k.succ) +
        (A_h F q)ᵀ *ᵥ zetaStep F.ζ (p k.succ) (p k.castSucc) = g k ∧
      (1 / F.dt) • (p k.castSucc - p k.succ) = zetaStep F.ζ (w k.succ) (w k.castSucc)

lemma isAdjointODE_iff (F : FOMData) (q : Fin F.N_Q → ℝ) (g : Fin F.K → (Fin F.N_V → ℝ))
    (p w : Fin (F.K + 1) → (Fin F.N_V → ℝ)) :
    IsAdjointODE F q g p w ↔
      p (Fin.last F.K) = 0 ∧ w (Fin.last F.K) = 0 ∧ ∀ k : Fin F.K,
        (F.ρ / F.dt) • F.M_H *ᵥ (w k.castSucc - w k.succ) +
            (A_h F q)ᵀ *ᵥ zetaStep F.ζ (p k.succ) (p k.castSucc) = g k ∧
          (1 / F.dt) • (p k.castSucc - p k.succ) = zetaStep F.ζ (w k.succ) (w k.castSucc) :=
  Iff.rfl

/-- Backward block-step formulation of the discrete adjoint `\zeta`-scheme. -/
@[expose] def IsAdjointBlockSystem (F : FOMData) (q : Fin F.N_Q → ℝ)
    (g : Fin F.K → (Fin F.N_V → ℝ)) (p w : Fin (F.K + 1) → (Fin F.N_V → ℝ)) : Prop :=
  p (Fin.last F.K) = 0 ∧ w (Fin.last F.K) = 0 ∧ ∀ k : Fin F.K,
    (S_h F q F.ζ)ᵀ *ᵥ w k.castSucc = (S_h F q (F.ζ - 1))ᵀ *ᵥ w k.succ -
        F.dt • (A_h F q)ᵀ *ᵥ p k.succ + F.dt • g k ∧
      p k.castSucc = p k.succ + F.dt • zetaStep F.ζ (w k.succ) (w k.castSucc)

lemma isAdjointBlockSystem_iff (F : FOMData) (q : Fin F.N_Q → ℝ)
    (g : Fin F.K → (Fin F.N_V → ℝ)) (p w : Fin (F.K + 1) → (Fin F.N_V → ℝ)) :
    IsAdjointBlockSystem F q g p w ↔
      p (Fin.last F.K) = 0 ∧ w (Fin.last F.K) = 0 ∧ ∀ k : Fin F.K,
        (S_h F q F.ζ)ᵀ *ᵥ w k.castSucc = (S_h F q (F.ζ - 1))ᵀ *ᵥ w k.succ -
            F.dt • (A_h F q)ᵀ *ᵥ p k.succ + F.dt • g k ∧
          p k.castSucc = p k.succ + F.dt • zetaStep F.ζ (w k.succ) (w k.castSucc) :=
  Iff.rfl

private lemma isAdjointODE_iff_rev_primalODE {F : FOMData} (hMH : F.M_H.IsSymm)
    (q : Fin F.N_Q → ℝ) (g : Fin F.K → (Fin F.N_V → ℝ))
    (p w : Fin (F.K + 1) → (Fin F.N_V → ℝ)) :
    IsAdjointODE F q g p w ↔
      IsPrimalODE F.transposeOp q 0 0 (fun k ↦ g k.rev) (fun j ↦ p j.rev) (fun j ↦ w j.rev) := by
  simp only [isAdjointODE_iff, isPrimalODE_iff, Fin.rev_zero, hMH.eq, A_h_transposeOp]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩ <;>
    simpa only [Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev] using h k.rev

private lemma isAdjointBlockSystem_iff_rev_primalBlockSystem {F : FOMData}
    (q : Fin F.N_Q → ℝ) (g : Fin F.K → (Fin F.N_V → ℝ))
    (p w : Fin (F.K + 1) → (Fin F.N_V → ℝ)) :
    IsAdjointBlockSystem F q g p w ↔ IsPrimalBlockSystem F.transposeOp q 0 0
      (fun k ↦ g k.rev) (fun j ↦ p j.rev) (fun j ↦ w j.rev) := by
  simp only [isAdjointBlockSystem_iff, isPrimalBlockSystem_iff, Fin.rev_zero, A_h_transposeOp,
    S_h_transposeOp]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩ <;>
    simpa only [Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev] using h k.rev

/-- Equivalence between `IsAdjointODE` and `IsAdjointBlockSystem` when `F.dt ≠ 0` and `M_H` is
symmetric. -/
theorem isAdjointODE_iff_blockSystem {F : FOMData} (hdt : F.dt ≠ 0) (hMH : F.M_H.IsSymm)
    (q : Fin F.N_Q → ℝ) (g : Fin F.K → (Fin F.N_V → ℝ))
    (p w : Fin (F.K + 1) → (Fin F.N_V → ℝ)) :
    IsAdjointODE F q g p w ↔ IsAdjointBlockSystem F q g p w := by
  rw [isAdjointODE_iff_rev_primalODE hMH, isAdjointBlockSystem_iff_rev_primalBlockSystem]
  exact isPrimalODE_iff_blockSystem (F := F.transposeOp) hdt q 0 0 _ _ _

/-- Explicit backward time-stepping displacement trajectory `p^k` of the discrete adjoint system. -/
def adjointSolveP (F : FOMData) (q : Fin F.N_Q → ℝ) (g : Fin F.K → (Fin F.N_V → ℝ))
    (k : Fin (F.K + 1)) : Fin F.N_V → ℝ :=
  primalSolveU F.transposeOp q 0 0 (fun j ↦ g j.rev) k.rev

/-- Explicit backward time-stepping velocity trajectory `\dot{p}^k` of the discrete adjoint
system. -/
def adjointSolveW (F : FOMData) (q : Fin F.N_Q → ℝ) (g : Fin F.K → (Fin F.N_V → ℝ))
    (k : Fin (F.K + 1)) : Fin F.N_V → ℝ :=
  primalSolveV F.transposeOp q 0 0 (fun j ↦ g j.rev) k.rev

lemma adjointSolveP_def (F : FOMData) (q : Fin F.N_Q → ℝ) (g : Fin F.K → (Fin F.N_V → ℝ))
    (k : Fin (F.K + 1)) :
    adjointSolveP F q g k = primalSolveU F.transposeOp q 0 0 (fun j ↦ g j.rev) k.rev := by rfl

lemma adjointSolveW_def (F : FOMData) (q : Fin F.N_Q → ℝ) (g : Fin F.K → (Fin F.N_V → ℝ))
    (k : Fin (F.K + 1)) :
    adjointSolveW F q g k = primalSolveV F.transposeOp q 0 0 (fun j ↦ g j.rev) k.rev := by rfl

@[simp] lemma adjointSolveP_last (F : FOMData) (q : Fin F.N_Q → ℝ)
    (g : Fin F.K → (Fin F.N_V → ℝ)) :
    adjointSolveP F q g (Fin.last F.K) = 0 := by simp [adjointSolveP_def]

@[simp] lemma adjointSolveW_last (F : FOMData) (q : Fin F.N_Q → ℝ)
    (g : Fin F.K → (Fin F.N_V → ℝ)) :
    adjointSolveW F q g (Fin.last F.K) = 0 := by simp [adjointSolveW_def]

private lemma isUnit_transposeOp {F : FOMData} {q : Fin F.N_Q → ℝ}
    (hS : IsUnit (S_h F q F.ζ)) : IsUnit (S_h F.transposeOp q F.ζ) := by
  rw [S_h_transposeOp, isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]; exact hS

lemma isAdjointBlockSystem_adjointSolve {F : FOMData} {q : Fin F.N_Q → ℝ}
    (hS : IsUnit (S_h F q F.ζ)) (g : Fin F.K → (Fin F.N_V → ℝ)) :
    IsAdjointBlockSystem F q g (adjointSolveP F q g) (adjointSolveW F q g) := by
  rw [isAdjointBlockSystem_iff_rev_primalBlockSystem]
  simpa only [adjointSolveP_def, adjointSolveW_def, Fin.rev_rev] using
    isPrimalBlockSystem_primalSolve (F := F.transposeOp) (isUnit_transposeOp hS) 0 0 _

lemma isAdjointODE_adjointSolve {F : FOMData} (hdt : F.dt ≠ 0) (hMH : F.M_H.IsSymm)
    {q : Fin F.N_Q → ℝ} (hS : IsUnit (S_h F q F.ζ)) (g : Fin F.K → (Fin F.N_V → ℝ)) :
    IsAdjointODE F q g (adjointSolveP F q g) (adjointSolveW F q g) :=
  (isAdjointODE_iff_blockSystem hdt hMH q g _ _).2 (isAdjointBlockSystem_adjointSolve hS g)

/-- Existence and uniqueness of solutions to `IsAdjointODE` when `F.dt ≠ 0`, `M_H` is symmetric,
and `S_h(q, ζ)` is invertible. -/
theorem existsUnique_adjoint {F : FOMData} (hdt : F.dt ≠ 0) (hMH : F.M_H.IsSymm)
    {q : Fin F.N_Q → ℝ} (hS : IsUnit (S_h F q F.ζ)) (g : Fin F.K → (Fin F.N_V → ℝ)) :
    ∃! pw : (Fin (F.K + 1) → (Fin F.N_V → ℝ)) × (Fin (F.K + 1) → (Fin F.N_V → ℝ)),
      IsAdjointODE F q g pw.1 pw.2 := by
  refine ⟨⟨adjointSolveP F q g, adjointSolveW F q g⟩, isAdjointODE_adjointSolve hdt hMH hS g,
    fun pw hpw ↦ ?_⟩
  have hrev := (isAdjointODE_iff_rev_primalODE hMH _ _ _ _).1 hpw
  obtain ⟨h1, h2⟩ := eq_primalSolve_of_isPrimalBlockSystem (F := F.transposeOp)
    (isUnit_transposeOp hS)
    ((isPrimalODE_iff_blockSystem (F := F.transposeOp) hdt _ _ _ _ _ _).1 hrev)
  exact Prod.ext
    (funext fun k ↦ by simpa only [adjointSolveP_def, Fin.rev_rev] using congr_fun h1 k.rev)
    (funext fun k ↦ by simpa only [adjointSolveW_def, Fin.rev_rev] using congr_fun h2 k.rev)

/-- **Discrete integration by parts** between homogeneous-initial primal `(du, dv)` and
homogeneous-terminal backward adjoint `(p, w)`. -/
theorem discrete_integration_by_parts {F : FOMData} (hdt : F.dt ≠ 0) (hMH : F.M_H.IsSymm)
    {q : Fin F.N_Q → ℝ} {f g : Fin F.K → (Fin F.N_V → ℝ)}
    {du dv p w : Fin (F.K + 1) → (Fin F.N_V → ℝ)}
    (hpr : IsPrimalODE F q 0 0 f du dv) (hadj : IsAdjointODE F q g p w) :
    ∑ k : Fin F.K, F.dt * dotProduct (zetaStep F.ζ (du k.castSucc) (du k.succ)) (g k) =
      ∑ k : Fin F.K, F.dt * dotProduct (zetaStep F.ζ (p k.succ) (p k.castSucc)) (f k) := by
  let T : Fin (F.K + 1) → ℝ := fun k ↦ F.ρ * (mInner F.M_H (du k) (w k) + mInner F.M_H (p k) (dv k))
  have hstep : ∀ k : Fin F.K,
      F.dt * dotProduct (zetaStep F.ζ (du k.castSucc) (du k.succ)) (g k) -
        F.dt * dotProduct (zetaStep F.ζ (p k.succ) (p k.castSucc)) (f k) =
        T k.castSucc - T k.succ := by
    intro k; obtain ⟨hf1, hf2⟩ := hpr.2.2 k; obtain ⟨hg1, hg2⟩ := hadj.2.2 k
    have hdu : du k.succ - du k.castSucc = F.dt • zetaStep F.ζ (dv k.castSucc) (dv k.succ) := by
      have := congr_arg (F.dt • ·) hf2; rwa [smul_smul, mul_one_div_cancel hdt, one_smul] at this
    have hp : p k.castSucc - p k.succ = F.dt • zetaStep F.ζ (w k.succ) (w k.castSucc) := by
      have := congr_arg (F.dt • ·) hg2; rwa [smul_smul, mul_one_div_cancel hdt, one_smul] at this
    have hA : dotProduct (zetaStep F.ζ (du k.castSucc) (du k.succ))
          ((A_h F q)ᵀ *ᵥ zetaStep F.ζ (p k.succ) (p k.castSucc)) =
        dotProduct (zetaStep F.ζ (p k.succ) (p k.castSucc))
          ((A_h F q) *ᵥ zetaStep F.ζ (du k.castSucc) (du k.succ)) := by
      rw [dotProduct_mulVec, ← vecMul_transpose, dotProduct_comm]
    have hdg : F.dt * dotProduct (zetaStep F.ζ (du k.castSucc) (du k.succ)) (g k) =
        F.ρ * mInner F.M_H (zetaStep F.ζ (du k.castSucc) (du k.succ)) (w k.castSucc - w k.succ) +
        F.dt * dotProduct (zetaStep F.ζ (du k.castSucc) (du k.succ))
          ((A_h F q)ᵀ *ᵥ zetaStep F.ζ (p k.succ) (p k.castSucc)) := by
      rw [← hg1, dotProduct_add, dotProduct_smul, smul_eq_mul, mul_add]
      have hsc : F.dt * ((F.ρ / F.dt) * mInner F.M_H (zetaStep F.ζ (du k.castSucc) (du k.succ))
          (w k.castSucc - w k.succ)) =
          F.ρ * mInner F.M_H (zetaStep F.ζ (du k.castSucc) (du k.succ))
            (w k.castSucc - w k.succ) := by field_simp [hdt]
      simpa only [mInner_def] using congrArg (· + F.dt * dotProduct
        (zetaStep F.ζ (du k.castSucc) (du k.succ)) ((A_h F q)ᵀ *ᵥ
        zetaStep F.ζ (p k.succ) (p k.castSucc))) hsc
    have hdf : F.dt * dotProduct (zetaStep F.ζ (p k.succ) (p k.castSucc)) (f k) =
        F.ρ * mInner F.M_H (zetaStep F.ζ (p k.succ) (p k.castSucc)) (dv k.succ - dv k.castSucc) +
        F.dt * dotProduct (zetaStep F.ζ (p k.succ) (p k.castSucc))
          ((A_h F q) *ᵥ zetaStep F.ζ (du k.castSucc) (du k.succ)) := by
      rw [← hf1, dotProduct_add, dotProduct_smul, smul_eq_mul, mul_add]
      have hsc : F.dt * ((F.ρ / F.dt) * mInner F.M_H (zetaStep F.ζ (p k.succ) (p k.castSucc))
          (dv k.succ - dv k.castSucc)) =
          F.ρ * mInner F.M_H (zetaStep F.ζ (p k.succ) (p k.castSucc))
            (dv k.succ - dv k.castSucc) := by field_simp [hdt]
      simpa only [mInner_def] using congrArg (· + F.dt * dotProduct
        (zetaStep F.ζ (p k.succ) (p k.castSucc)) ((A_h F q) *ᵥ
        zetaStep F.ζ (du k.castSucc) (du k.succ))) hsc
    have hMsub : mInner F.M_H (zetaStep F.ζ (du k.castSucc) (du k.succ)) (w k.castSucc - w k.succ) -
        mInner F.M_H (zetaStep F.ζ (p k.succ) (p k.castSucc)) (dv k.succ - dv k.castSucc) =
        (mInner F.M_H (du k.castSucc) (w k.castSucc) +
          mInner F.M_H (p k.castSucc) (dv k.castSucc)) -
        (mInner F.M_H (du k.succ) (w k.succ) + mInner F.M_H (p k.succ) (dv k.succ)) := by
      have h1 : mInner F.M_H (du k.succ - du k.castSucc) (zetaStep F.ζ (w k.succ) (w k.castSucc)) =
          mInner F.M_H (zetaStep F.ζ (dv k.castSucc) (dv k.succ)) (p k.castSucc - p k.succ) := by
        rw [hdu, hp, mInner_smul_left, mInner_smul_right, mInner_symm hMH]
      simp only [zetaStep_def, mInner_sub_left, mInner_sub_right, mInner_add_left, mInner_add_right,
        mInner_smul_left, mInner_smul_right] at h1 ⊢
      rw [mInner_symm hMH (dv k.succ) (p k.succ), mInner_symm hMH (dv k.castSucc) (p k.succ),
        mInner_symm hMH (dv k.succ) (p k.castSucc),
        mInner_symm hMH (dv k.castSucc) (p k.castSucc)] at h1
      simp only [mul_sub, sub_mul, one_mul] at h1 ⊢
      linarith
    rw [hdg, hdf, hA]; dsimp only [T]; linarith [congr_arg (F.ρ * ·) hMsub]
  have hsum : (∑ k : Fin F.K, F.dt * dotProduct (zetaStep F.ζ (du k.castSucc) (du k.succ)) (g k)) -
      (∑ k : Fin F.K, F.dt * dotProduct (zetaStep F.ζ (p k.succ) (p k.castSucc)) (f k)) =
      T 0 - T (Fin.last F.K) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ ↦ hstep k,
      ← neg_neg (∑ k : Fin F.K, (T k.castSucc - T k.succ)), ← Finset.sum_neg_distrib]
    simp_rw [neg_sub]; rw [fin_sum_sub T]; ring
  have hT0 : T 0 = 0 := by simp [T, hpr.1, hpr.2.1]
  have hTK : T (Fin.last F.K) = 0 := by simp [T, hadj.1, hadj.2.1]
  linarith

/-- Auxiliary backward `\zeta`-deconvolution recursion converting right-endpoint pairings into
midpoint `\zeta`-step pairings. -/
def backwardZetaRec {n : Type*} (ζ : ℝ) (K : ℕ) (r : Fin (K + 1) → (n → ℝ)) :
    ℕ → (n → ℝ)
  | 0 => if h : 0 < K then ζ⁻¹ • r ⟨K, Nat.lt_succ_self K⟩ else 0
  | i + 1 => if h : i + 1 < K then
      ζ⁻¹ • (r ⟨K - 1 - i, by omega⟩ - (1 - ζ) • backwardZetaRec ζ K r i) else 0

/-- Adjoint forcing trajectory deconvolving right-endpoint residuals `r^{k+1}` across
`zetaStep ζ`. -/
def adjointEndpointForcing {n : Type*} (ζ : ℝ) {K : ℕ} (r : Fin (K + 1) → (n → ℝ))
    (k : Fin K) : n → ℝ :=
  backwardZetaRec ζ K r (K - 1 - k.1)

lemma adjointEndpointForcing_def {n : Type*} (ζ : ℝ) {K : ℕ} (r : Fin (K + 1) → (n → ℝ))
    (k : Fin K) :
    adjointEndpointForcing ζ r k = backwardZetaRec ζ K r (K - 1 - k.1) := by rfl

lemma sum_zetaStep_adjointEndpointForcing {n : Type*} [Fintype n] {K : ℕ} {ζ dt : ℝ} (hζ : ζ ≠ 0)
    (r : Fin (K + 1) → (n → ℝ)) {du : Fin (K + 1) → (n → ℝ)} (hdu0 : du 0 = 0) :
    ∑ k : Fin K, dt * dotProduct (zetaStep ζ (du k.castSucc) (du k.succ))
        (adjointEndpointForcing ζ r k) =
      ∑ k : Fin K, dt * dotProduct (du k.succ) (r k.succ) := by
  cases K with
  | zero => simp
  | succ m =>
    have hlast : ζ • adjointEndpointForcing ζ r (Fin.last m) = r (Fin.last (m + 1)) := by
      simp [adjointEndpointForcing, backwardZetaRec, smul_inv_smul₀ hζ, Fin.last]
    have hrec : ∀ j : Fin m, ζ • adjointEndpointForcing ζ r j.castSucc +
        (1 - ζ) • adjointEndpointForcing ζ r j.succ = r j.succ.castSucc := by
      intro j
      have hidx : m + 1 - 1 - j.castSucc.1 = (m - 1 - j.1) + 1 := by simp; omega
      have hidx2 : m + 1 - 1 - j.succ.1 = m - 1 - j.1 := by simp; omega
      simp only [adjointEndpointForcing, hidx, hidx2, backwardZetaRec]
      rw [dite_eq_left (by omega : m - 1 - j.1 + 1 < m + 1), smul_inv_smul₀ hζ,
        show (⟨m + 1 - 1 - (m - 1 - j.1), by omega⟩ : Fin (m + 2)) = j.succ.castSucc from
          by ext; simp; omega]; abel
    have hsplit : ∑ k : Fin (m + 1), dt * dotProduct (zetaStep ζ (du k.castSucc) (du k.succ))
          (adjointEndpointForcing ζ r k) = dt * ∑ k : Fin (m + 1),
          ((1 - ζ) * dotProduct (du k.castSucc) (adjointEndpointForcing ζ r k) +
            ζ * dotProduct (du k.succ) (adjointEndpointForcing ζ r k)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [zetaStep_def, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    rw [hsplit, Finset.sum_add_distrib,
      Fin.sum_univ_succ (f := fun k : Fin (m + 1) ↦ (1 - ζ) *
        dotProduct (du k.castSucc) (adjointEndpointForcing ζ r k)),
      Fin.sum_univ_castSucc (f := fun k : Fin (m + 1) ↦ ζ *
        dotProduct (du k.succ) (adjointEndpointForcing ζ r k)),
      Fin.castSucc_zero, hdu0, zero_dotProduct, mul_zero, zero_add, Fin.succ_last]
    have hmid : (∑ j : Fin m, (1 - ζ) * dotProduct (du j.succ.castSucc)
          (adjointEndpointForcing ζ r j.succ)) +
        ∑ j : Fin m, ζ * dotProduct (du j.castSucc.succ) (adjointEndpointForcing ζ r j.castSucc) =
        ∑ j : Fin m, dotProduct (du j.castSucc.succ) (r j.castSucc.succ) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.succ_castSucc, ← hrec j, ← Fin.succ_castSucc, dotProduct_add, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    rw [← add_assoc, hmid, ← show dotProduct (du (Fin.last (m + 1))) (r (Fin.last (m + 1))) =
        ζ * dotProduct (du (Fin.last (m + 1))) (adjointEndpointForcing ζ r (Fin.last m)) from by
      rw [← hlast, dotProduct_smul, smul_eq_mul],
      Fin.sum_univ_castSucc (f := fun k : Fin (m + 1) ↦ dt * dotProduct (du k.succ) (r k.succ)),
      Fin.succ_last, mul_add, ← Finset.mul_sum]

/-- Nodal observation residual vector `C^\top M_C (C u_h^k(q) - y_h^{\delta,k})`. -/
def fomMisfitAdjointVec (F : FOMData) (q : Q_h F.N_Q) (k : Fin (F.K + 1)) :
    Fin F.N_V → ℝ :=
  F.C_matᵀ *ᵥ (F.M_C *ᵥ fomMisfit F q k)

lemma fomMisfitAdjointVec_def (F : FOMData) (q : Q_h F.N_Q) (k : Fin (F.K + 1)) :
    fomMisfitAdjointVec F q k = F.C_matᵀ *ᵥ (F.M_C *ᵥ fomMisfit F q k) := by rfl

/-- FOM backward adjoint displacement trajectory `p_h(q)`. -/
def fomAdjointP (F : FOMData) (q : Q_h F.N_Q) : Fin (F.K + 1) → (Fin F.N_V → ℝ) :=
  adjointSolveP F q.ofLp (adjointEndpointForcing F.ζ (fomMisfitAdjointVec F q))

/-- FOM backward adjoint velocity trajectory `\dot{p}_h(q)`. -/
def fomAdjointW (F : FOMData) (q : Q_h F.N_Q) : Fin (F.K + 1) → (Fin F.N_V → ℝ) :=
  adjointSolveW F q.ofLp (adjointEndpointForcing F.ζ (fomMisfitAdjointVec F q))

lemma fomAdjointP_def (F : FOMData) (q : Q_h F.N_Q) :
    fomAdjointP F q =
      adjointSolveP F q.ofLp (adjointEndpointForcing F.ζ (fomMisfitAdjointVec F q)) := by rfl

lemma fomAdjointW_def (F : FOMData) (q : Q_h F.N_Q) :
    fomAdjointW F q =
      adjointSolveW F q.ofLp (adjointEndpointForcing F.ζ (fomMisfitAdjointVec F q)) := by rfl

@[simp] lemma fomAdjointP_last (F : FOMData) (q : Q_h F.N_Q) :
    fomAdjointP F q (Fin.last F.K) = 0 := by rw [fomAdjointP_def, adjointSolveP_last]

@[simp] lemma fomAdjointW_last (F : FOMData) (q : Q_h F.N_Q) :
    fomAdjointW F q (Fin.last F.K) = 0 := by rw [fomAdjointW_def, adjointSolveW_last]

lemma isAdjointODE_fomAdjoint {F : FOMData} (hdt : F.dt ≠ 0) (hMH : F.M_H.IsSymm)
    {q : Q_h F.N_Q} (hS : IsUnit (S_h F q.ofLp F.ζ)) :
    IsAdjointODE F q.ofLp (adjointEndpointForcing F.ζ (fomMisfitAdjointVec F q))
      (fomAdjointP F q) (fomAdjointW F q) := by
  rw [fomAdjointP_def, fomAdjointW_def]
  exact isAdjointODE_adjointSolve hdt hMH hS _

private lemma inner_toLp_mulVec {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    ⟪WithLp.toLp 2 (M *ᵥ x), v⟫_ℝ = mInner M v.ofLp x := by
  simp [mInner_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]

private lemma hasFDerivAt_mNormSq_comp {N_Q N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm)
    {f : Q_h N_Q → EuclideanSpace ℝ (Fin N)} {f' : Q_h N_Q →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {q₀ : Q_h N_Q} (hf : HasFDerivAt f f' q₀) :
    HasFDerivAt (fun q ↦ (1 / 2 : ℝ) * mNormSq M (f q).ofLp)
      ((innerSL ℝ (WithLp.toLp 2 (M *ᵥ (f q₀).ofLp))).comp f') q₀ := by
  let Φ := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)
  have heq : ∀ q, (1 / 2 : ℝ) * mNormSq M (f q).ofLp =
      (1 / 2 : ℝ) * ⟪f q, Φ M (f q)⟫_ℝ := fun q ↦ by
    rw [real_inner_comm]
    change (1 / 2 : ℝ) * mNormSq M (f q).ofLp =
      (1 / 2 : ℝ) * ⟪WithLp.toLp 2 (M *ᵥ (f q).ofLp), f q⟫_ℝ
    rw [inner_toLp_mulVec, mNormSq_def]
  have hinner := (hf.inner ℝ ((Φ M).hasFDerivAt.comp q₀ hf)).const_mul (1 / 2 : ℝ)
  refine (hinner.congr_fderiv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ by dsimp; exact heq q)
  ext d
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_comm (Φ M (f' d)) (f q₀)]
  change (1 / 2 : ℝ) * (⟪WithLp.toLp 2 (M *ᵥ (f' d).ofLp), f q₀⟫_ℝ +
      ⟪f' d, WithLp.toLp 2 (M *ᵥ (f q₀).ofLp)⟫_ℝ) =
    ⟪WithLp.toLp 2 (M *ᵥ (f q₀).ofLp), f' d⟫_ℝ
  rw [real_inner_comm (WithLp.toLp 2 (M *ᵥ (f q₀).ofLp)) (f' d), inner_toLp_mulVec,
    inner_toLp_mulVec, mInner_symm hM (f q₀).ofLp (f' d).ofLp]; ring

/-- Fréchet differentiability of `fomJ` and adjoint representation of `D J_h(q_0)[d]`. -/
theorem hasFDerivAt_fomJ {F : FOMData} (hdt : F.dt ≠ 0) (hζ : F.ζ ≠ 0) (hMH : F.M_H.IsSymm)
    (hMC : F.M_C.IsSymm) {q₀ : Q_h F.N_Q} (hS : IsUnit (S_h F q₀.ofLp F.ζ)) :
    ∃ D : Q_h F.N_Q →L[ℝ] ℝ, HasFDerivAt (fomJ F) D q₀ ∧
      ∀ d : Q_h F.N_Q, D d = - ∑ k : Fin F.K, F.dt * dotProduct
        (zetaStep F.ζ (fomAdjointP F q₀ k.succ) (fomAdjointP F q₀ k.castSucc))
        ((dA F d.ofLp) *ᵥ zetaStep F.ζ (fomPrimalU F q₀.ofLp k.castSucc)
          (fomPrimalU F q₀.ofLp k.succ)) := by
  let C_clm : EuclideanSpace ℝ (Fin F.N_V) →L[ℝ] EuclideanSpace ℝ (Fin F.N_C) :=
    (Matrix.toEuclideanLin F.C_mat).toContinuousLinearMap
  have hmis_fd : ∀ k : Fin (F.K + 1),
      HasFDerivAt (fun q : Q_h F.N_Q ↦ WithLp.toLp 2 (fomMisfit F q k))
        (C_clm.comp (fomLinPrimalULin F q₀ hS k)) q₀ := fun k ↦ by
    have hcomp := (C_clm.hasFDerivAt.comp q₀ (hasFDerivAt_fomPrimal q₀ hS k).1).sub
      (hasFDerivAt_const (WithLp.toLp 2 (F.y_h_delta k)) q₀)
    exact (hcomp.congr_fderiv (sub_zero _)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by ext i; simp [fomMisfit, C_clm])
  have hsum_fd := HasFDerivAt.sum (u := Finset.univ) fun (k : Fin F.K) _ ↦
    (hasFDerivAt_mNormSq_comp hMC (hmis_fd k.succ)).const_mul F.dt
  have hJ_eq : ∀ q : Q_h F.N_Q, fomJ F q = ∑ k : Fin F.K,
      F.dt * ((1 / 2 : ℝ) * mNormSq F.M_C (WithLp.toLp 2 (fomMisfit F q k.succ)).ofLp) :=
    fun q ↦ by simp only [fomJ, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  refine ⟨_, hsum_fd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ by rw [Finset.sum_apply]; exact hJ_eq q), fun d ↦ ?_⟩
  have hlin := isPrimalODE_fomLinPrimal hdt hS d
  have hibp := discrete_integration_by_parts hdt hMH hlin (isAdjointODE_fomAdjoint hdt hMH hS)
  have hst := sum_zetaStep_adjointEndpointForcing (dt := F.dt) hζ (fomMisfitAdjointVec F q₀) hlin.1
  have hd_val : (∑ k : Fin F.K, F.dt * mInner F.M_C
        (C_clm (fomLinPrimalULin F q₀ hS k.succ d)).ofLp (fomMisfit F q₀ k.succ)) =
      ∑ k : Fin F.K, F.dt * dotProduct (fomLinPrimalU F q₀ d k.succ)
        (fomMisfitAdjointVec F q₀ k.succ) := by
    refine Finset.sum_congr rfl fun k _ ↦ congr_arg (F.dt * ·) ?_
    have hC : (C_clm (fomLinPrimalULin F q₀ hS k.succ d)).ofLp =
        F.C_mat *ᵥ fomLinPrimalU F q₀ d k.succ := by
      simp [C_clm]
    rw [hC, mInner_def, fomMisfitAdjointVec, dotProduct_mulVec _ F.C_matᵀ, vecMul_transpose]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul]
  rw [show (∑ i : Fin F.K, F.dt * ⟪WithLp.toLp 2 (F.M_C *ᵥ fomMisfit F q₀ i.succ),
        C_clm (fomLinPrimalULin F q₀ hS i.succ d)⟫_ℝ) =
      ∑ k : Fin F.K, F.dt * mInner F.M_C
        (C_clm (fomLinPrimalULin F q₀ hS k.succ d)).ofLp (fomMisfit F q₀ k.succ) from
      Finset.sum_congr rfl fun k _ ↦ by rw [inner_toLp_mulVec],
    hd_val, ← hst, hibp]
  simp only [fomLinPrimalForcing_def, neg_mulVec, dotProduct_neg, mul_neg, Finset.sum_neg_distrib]

/-- Explicit directional formula for `fderiv ℝ (fomJ F) q₀` via the backward adjoint trajectory. -/
theorem fderiv_fomJ_apply {F : FOMData} (hdt : F.dt ≠ 0) (hζ : F.ζ ≠ 0) (hMH : F.M_H.IsSymm)
    (hMC : F.M_C.IsSymm) {q₀ : Q_h F.N_Q} (hS : IsUnit (S_h F q₀.ofLp F.ζ)) (d : Q_h F.N_Q) :
    (fderiv ℝ (fomJ F) q₀) d = - ∑ k : Fin F.K, F.dt * dotProduct
      (zetaStep F.ζ (fomAdjointP F q₀ k.succ) (fomAdjointP F q₀ k.castSucc))
      ((dA F d.ofLp) *ᵥ zetaStep F.ζ (fomPrimalU F q₀.ofLp k.castSucc)
        (fomPrimalU F q₀.ofLp k.succ)) := by
  obtain ⟨D, hD, hDeq⟩ := hasFDerivAt_fomJ hdt hζ hMH hMC hS; rw [hD.fderiv, hDeq]

/-- Euclidean coordinate gradient vector `g_i = D J_h(q)[e_i]` prior to `M_Q⁻¹` Riesz lifting. -/
def fomGradJEuclid (F : FOMData) (q : Q_h F.N_Q) : Fin F.N_Q → ℝ :=
  fun i ↦ - ∑ k : Fin F.K, F.dt * dotProduct
    (zetaStep F.ζ (fomAdjointP F q k.succ) (fomAdjointP F q k.castSucc))
    ((F.Ap i) *ᵥ zetaStep F.ζ (fomPrimalU F q.ofLp k.castSucc) (fomPrimalU F q.ofLp k.succ))

lemma fomGradJEuclid_def (F : FOMData) (q : Q_h F.N_Q) (i : Fin F.N_Q) :
    fomGradJEuclid F q i = - ∑ k : Fin F.K, F.dt * dotProduct
      (zetaStep F.ζ (fomAdjointP F q k.succ) (fomAdjointP F q k.castSucc))
      ((F.Ap i) *ᵥ zetaStep F.ζ (fomPrimalU F q.ofLp k.castSucc)
        (fomPrimalU F q.ofLp k.succ)) := by rfl

/-- `M_Q`-gradient `\nabla J_h(q) \in Q_h` satisfying `⟨\nabla J_h(q), d⟩_{M_Q} = D J_h(q)[d]`. -/
def fomGradJ (F : FOMData) (q : Q_h F.N_Q) : Q_h F.N_Q :=
  WithLp.toLp 2 (F.M_Q⁻¹ *ᵥ fomGradJEuclid F q)

lemma fomGradJ_def (F : FOMData) (q : Q_h F.N_Q) :
    fomGradJ F q = WithLp.toLp 2 (F.M_Q⁻¹ *ᵥ fomGradJEuclid F q) := by rfl

lemma mInner_fomGradJ_eq_fderiv {F : FOMData} (hdt : F.dt ≠ 0) (hζ : F.ζ ≠ 0)
    (hMQ : F.M_Q.PosDef) (hMH : F.M_H.IsSymm) (hMC : F.M_C.IsSymm) {q₀ : Q_h F.N_Q}
    (hS : IsUnit (S_h F q₀.ofLp F.ζ)) (d : Q_h F.N_Q) :
    mInner F.M_Q (fomGradJ F q₀).ofLp d.ofLp = (fderiv ℝ (fomJ F) q₀) d := by
  rw [mInner_symm (isHermitian_iff_isSymm.mp hMQ.isHermitian), mInner_def, fomGradJ_def,
    WithLp.ofLp_toLp, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hMQ.isUnit),
    one_mulVec, fderiv_fomJ_apply hdt hζ hMH hMC hS]
  simp only [dA_def, sum_mulVec, smul_mulVec, fomGradJEuclid, dotProduct, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_neg, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]; refine congr_arg Neg.neg (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Tikhonov-regularized Gauss--Newton linearized FOM subproblem objective `\widetilde{J}_h`. -/
def fomLinObjective (F : FOMData) (α : ℝ) (q₀ q d : Q_h F.N_Q) : ℝ :=
  (F.dt / 2) * ∑ k : Fin F.K, mNormSq F.M_C
    (F.C_mat *ᵥ (fomPrimalU F q.ofLp k.succ + fomLinPrimalU F q d k.succ) - F.y_h_delta k.succ) +
    (α / 2) * mNormSq F.M_Q (q + d - q₀).ofLp

lemma fomLinObjective_def (F : FOMData) (α : ℝ) (q₀ q d : Q_h F.N_Q) :
    fomLinObjective F α q₀ q d =
      (F.dt / 2) * ∑ k : Fin F.K, mNormSq F.M_C
        (F.C_mat *ᵥ (fomPrimalU F q.ofLp k.succ + fomLinPrimalU F q d k.succ) -
          F.y_h_delta k.succ) +
      (α / 2) * mNormSq F.M_Q (q + d - q₀).ofLp := by rfl

lemma fomLinObjective_zero_dir {F : FOMData} (α : ℝ) (q₀ q : Q_h F.N_Q)
    (hS : IsUnit (S_h F q.ofLp F.ζ)) :
    fomLinObjective F α q₀ q 0 = fomJ F q + (α / 2) * mNormSq F.M_Q (q - q₀).ofLp := by
  simp [fomLinObjective_def, fomJ_def, fomMisfit_def, fomLinPrimalU_zero_dir hS]

/-- Quadratic expansion of `\widetilde{J}_h(d; q, \alpha)` in powers of `d`. -/
theorem fomLinObjective_eq_expanded {F : FOMData} (hMC : F.M_C.IsSymm) (hMQ : F.M_Q.IsSymm)
    (α : ℝ) (q₀ q d : Q_h F.N_Q) :
    fomLinObjective F α q₀ q d = fomJ F q +
      F.dt * ∑ k : Fin F.K, ((1 / 2) * mNormSq F.M_C (F.C_mat *ᵥ fomLinPrimalU F q d k.succ) +
        mInner F.M_C (F.C_mat *ᵥ fomLinPrimalU F q d k.succ) (fomMisfit F q k.succ)) +
      (α / 2) * mNormSq F.M_Q (q₀ - q).ofLp +
      α * ((1 / 2) * mNormSq F.M_Q d.ofLp - mInner F.M_Q d.ofLp (q₀ - q).ofLp) := by
  have h1 : ∀ k : Fin F.K, mNormSq F.M_C (F.C_mat *ᵥ (fomPrimalU F q.ofLp k.succ +
        fomLinPrimalU F q d k.succ) - F.y_h_delta k.succ) =
      mNormSq F.M_C (fomMisfit F q k.succ) + mNormSq F.M_C (F.C_mat *ᵥ fomLinPrimalU F q d k.succ) +
        2 * mInner F.M_C (F.C_mat *ᵥ fomLinPrimalU F q d k.succ) (fomMisfit F q k.succ) :=
    fun k ↦ by
      rw [show F.C_mat *ᵥ (fomPrimalU F q.ofLp k.succ + fomLinPrimalU F q d k.succ) -
          F.y_h_delta k.succ = fomMisfit F q k.succ + F.C_mat *ᵥ fomLinPrimalU F q d k.succ from by
        simp only [fomMisfit, mulVec_add]; abel, mNormSq_add hMC, mInner_symm hMC]; ring
  have h2 : mNormSq F.M_Q (q + d - q₀).ofLp =
      mNormSq F.M_Q (q₀ - q).ofLp + mNormSq F.M_Q d.ofLp - 2 * mInner F.M_Q d.ofLp (q₀ - q).ofLp :=
    by rw [show (q + d - q₀).ofLp = d.ofLp - (q₀ - q).ofLp from by ext i; simp; ring,
      mNormSq_sub hMQ]; ring
  have hsum1 : (F.dt / 2) * ∑ k : Fin F.K, mNormSq F.M_C (F.C_mat *ᵥ (fomPrimalU F q.ofLp k.succ +
        fomLinPrimalU F q d k.succ) - F.y_h_delta k.succ) =
      fomJ F q + F.dt * ∑ k : Fin F.K, ((1 / 2) * mNormSq F.M_C
        (F.C_mat *ᵥ fomLinPrimalU F q d k.succ) + mInner F.M_C
        (F.C_mat *ᵥ fomLinPrimalU F q d k.succ) (fomMisfit F q k.succ)) := by
    simp only [fomJ_def, h1, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [fomLinObjective_def, hsum1, h2]; ring

/-- Nodal linearized misfit residual `C^\top M_C (C(u_h^k + \tilde{u}_h^k) - y_h^{\delta,k})`. -/
def fomLinMisfitAdjointVec (F : FOMData) (q d : Q_h F.N_Q) (k : Fin (F.K + 1)) :
    Fin F.N_V → ℝ :=
  F.C_matᵀ *ᵥ (F.M_C *ᵥ (F.C_mat *ᵥ (fomPrimalU F q.ofLp k + fomLinPrimalU F q d k) -
    F.y_h_delta k))

lemma fomLinMisfitAdjointVec_def (F : FOMData) (q d : Q_h F.N_Q) (k : Fin (F.K + 1)) :
    fomLinMisfitAdjointVec F q d k =
      F.C_matᵀ *ᵥ (F.M_C *ᵥ (F.C_mat *ᵥ (fomPrimalU F q.ofLp k + fomLinPrimalU F q d k) -
        F.y_h_delta k)) := by rfl

/-- Linearized FOM backward adjoint displacement trajectory `\tilde{p}_h(q, d)`. -/
def fomLinAdjointP (F : FOMData) (q d : Q_h F.N_Q) : Fin (F.K + 1) → (Fin F.N_V → ℝ) :=
  adjointSolveP F q.ofLp (adjointEndpointForcing F.ζ (fomLinMisfitAdjointVec F q d))

/-- Linearized FOM backward adjoint velocity trajectory `\dot{\tilde{p}}_h(q, d)`. -/
def fomLinAdjointW (F : FOMData) (q d : Q_h F.N_Q) : Fin (F.K + 1) → (Fin F.N_V → ℝ) :=
  adjointSolveW F q.ofLp (adjointEndpointForcing F.ζ (fomLinMisfitAdjointVec F q d))

lemma fomLinAdjointP_def (F : FOMData) (q d : Q_h F.N_Q) :
    fomLinAdjointP F q d =
      adjointSolveP F q.ofLp (adjointEndpointForcing F.ζ (fomLinMisfitAdjointVec F q d)) := by rfl

lemma fomLinAdjointW_def (F : FOMData) (q d : Q_h F.N_Q) :
    fomLinAdjointW F q d =
      adjointSolveW F q.ofLp (adjointEndpointForcing F.ζ (fomLinMisfitAdjointVec F q d)) := by rfl

@[simp] lemma fomLinAdjointP_last (F : FOMData) (q d : Q_h F.N_Q) :
    fomLinAdjointP F q d (Fin.last F.K) = 0 := by rw [fomLinAdjointP_def, adjointSolveP_last]

@[simp] lemma fomLinAdjointW_last (F : FOMData) (q d : Q_h F.N_Q) :
    fomLinAdjointW F q d (Fin.last F.K) = 0 := by rw [fomLinAdjointW_def, adjointSolveW_last]

lemma isAdjointODE_fomLinAdjoint {F : FOMData} (hdt : F.dt ≠ 0) (hMH : F.M_H.IsSymm)
    {q : Q_h F.N_Q} (hS : IsUnit (S_h F q.ofLp F.ζ)) (d : Q_h F.N_Q) :
    IsAdjointODE F q.ofLp (adjointEndpointForcing F.ζ (fomLinMisfitAdjointVec F q d))
      (fomLinAdjointP F q d) (fomLinAdjointW F q d) := by
  rw [fomLinAdjointP_def, fomLinAdjointW_def]
  exact isAdjointODE_adjointSolve hdt hMH hS _

/-- Euclidean coordinate gradient of `\widetilde{J}_h(d; q, \alpha)` with respect to `d`. -/
def fomLinGradEuclid (F : FOMData) (α : ℝ) (q₀ q d : Q_h F.N_Q) : Fin F.N_Q → ℝ :=
  fun i ↦ - ∑ k : Fin F.K, F.dt * dotProduct
    (zetaStep F.ζ (fomLinAdjointP F q d k.succ) (fomLinAdjointP F q d k.castSucc))
    ((F.Ap i) *ᵥ zetaStep F.ζ (fomPrimalU F q.ofLp k.castSucc) (fomPrimalU F q.ofLp k.succ)) +
    α * (F.M_Q *ᵥ (q + d - q₀).ofLp) i

lemma fomLinGradEuclid_def (F : FOMData) (α : ℝ) (q₀ q d : Q_h F.N_Q) (i : Fin F.N_Q) :
    fomLinGradEuclid F α q₀ q d i = - ∑ k : Fin F.K, F.dt * dotProduct
      (zetaStep F.ζ (fomLinAdjointP F q d k.succ) (fomLinAdjointP F q d k.castSucc))
      ((F.Ap i) *ᵥ zetaStep F.ζ (fomPrimalU F q.ofLp k.castSucc) (fomPrimalU F q.ofLp k.succ)) +
      α * (F.M_Q *ᵥ (q + d - q₀).ofLp) i := by rfl

/-- `M_Q`-gradient `\nabla_d \widetilde{J}_h(d; q, \alpha) \in Q_h`. -/
def fomLinGrad (F : FOMData) (α : ℝ) (q₀ q d : Q_h F.N_Q) : Q_h F.N_Q :=
  WithLp.toLp 2 (F.M_Q⁻¹ *ᵥ fomLinGradEuclid F α q₀ q d)

lemma fomLinGrad_def (F : FOMData) (α : ℝ) (q₀ q d : Q_h F.N_Q) :
    fomLinGrad F α q₀ q d = WithLp.toLp 2 (F.M_Q⁻¹ *ᵥ fomLinGradEuclid F α q₀ q d) := by rfl

/-- Fréchet differentiability of `fomLinObjective` with respect to `d` and exact `M_Q`-gradient
representation via `fomLinGrad`. -/
theorem hasFDerivAt_fomLinObjective {F : FOMData} (hdt : F.dt ≠ 0) (hζ : F.ζ ≠ 0)
    (hMQ : F.M_Q.PosDef) (hMH : F.M_H.IsSymm) (hMC : F.M_C.IsSymm) (α : ℝ) (q₀ q d₀ : Q_h F.N_Q)
    (hS : IsUnit (S_h F q.ofLp F.ζ)) :
    ∃ D : Q_h F.N_Q →L[ℝ] ℝ, HasFDerivAt (fomLinObjective F α q₀ q) D d₀ ∧
      ∀ h : Q_h F.N_Q, D h = mInner F.M_Q (fomLinGrad F α q₀ q d₀).ofLp h.ofLp := by
  let L_step (k : Fin (F.K + 1)) : Q_h F.N_Q →L[ℝ] EuclideanSpace ℝ (Fin F.N_C) :=
    (Matrix.toEuclideanLin F.C_mat).toContinuousLinearMap.comp (fomLinPrimalULin F q hS k)
  have hmis_fd : ∀ k : Fin (F.K + 1), HasFDerivAt (fun d : Q_h F.N_Q ↦ WithLp.toLp 2 (F.C_mat *ᵥ
      (fomPrimalU F q.ofLp k + fomLinPrimalU F q d k) - F.y_h_delta k)) (L_step k) d₀ :=
    fun k ↦ by
      have heq : ∀ d : Q_h F.N_Q, WithLp.toLp 2 (F.C_mat *ᵥ
            (fomPrimalU F q.ofLp k + fomLinPrimalU F q d k) - F.y_h_delta k) =
          L_step k d + WithLp.toLp 2 (F.C_mat *ᵥ fomPrimalU F q.ofLp k - F.y_h_delta k) :=
        fun d ↦ by ext i; simp [L_step, mulVec_add]; ring
      simpa only [funext heq] using (L_step k).hasFDerivAt.add_const _
  have hsum_fd := HasFDerivAt.sum (u := Finset.univ) fun (k : Fin F.K) _ ↦
    (hasFDerivAt_mNormSq_comp hMC (hmis_fd k.succ)).const_mul F.dt
  have hreg_fd := (hasFDerivAt_mNormSq_comp (isHermitian_iff_isSymm.mp hMQ.isHermitian)
    ((hasFDerivAt_id d₀).const_add q |>.sub_const q₀)).const_mul α
  have hobj_eq : ∀ d : Q_h F.N_Q, fomLinObjective F α q₀ q d =
      (∑ k : Fin F.K, F.dt * ((1 / 2 : ℝ) * mNormSq F.M_C (WithLp.toLp 2 (F.C_mat *ᵥ
        (fomPrimalU F q.ofLp k.succ + fomLinPrimalU F q d k.succ) - F.y_h_delta k.succ)).ofLp)) +
      α * ((1 / 2 : ℝ) * mNormSq F.M_Q (q + d - q₀).ofLp) := fun d ↦ by
    simp only [fomLinObjective_def, Finset.mul_sum]; congr 1
    · refine Finset.sum_congr rfl fun _ _ ↦ by ring
    · ring
  refine ⟨_, (hsum_fd.add hreg_fd).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun d ↦ by
      simp only [Pi.add_apply, Finset.sum_apply, id_eq]; exact hobj_eq d), fun h ↦ ?_⟩
  have hlin := isPrimalODE_fomLinPrimal hdt hS h
  have hibp := discrete_integration_by_parts hdt hMH hlin (isAdjointODE_fomLinAdjoint hdt hMH hS d₀)
  have hst := sum_zetaStep_adjointEndpointForcing (dt := F.dt) hζ
    (fomLinMisfitAdjointVec F q d₀) hlin.1
  have hd_val : (∑ k : Fin F.K, F.dt * mInner F.M_C (L_step k.succ h).ofLp
        (F.C_mat *ᵥ (fomPrimalU F q.ofLp k.succ + fomLinPrimalU F q d₀ k.succ) -
          F.y_h_delta k.succ)) =
      ∑ k : Fin F.K, F.dt * dotProduct (fomLinPrimalU F q h k.succ)
        (fomLinMisfitAdjointVec F q d₀ k.succ) := by
    refine Finset.sum_congr rfl fun k _ ↦ congr_arg (F.dt * ·) ?_
    have hL : (L_step k.succ h).ofLp = F.C_mat *ᵥ fomLinPrimalU F q h k.succ := by
      simp [L_step]
    rw [hL, mInner_def, fomLinMisfitAdjointVec_def, dotProduct_mulVec _ F.C_matᵀ, vecMul_transpose]
  have hMQ_grad : mInner F.M_Q (fomLinGrad F α q₀ q d₀).ofLp h.ofLp =
      dotProduct h.ofLp (fomLinGradEuclid F α q₀ q d₀) := by
    rw [mInner_symm (isHermitian_iff_isSymm.mp hMQ.isHermitian), mInner_def, fomLinGrad_def,
      WithLp.ofLp_toLp, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hMQ.isUnit),
      one_mulVec]
  simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, ContinuousLinearMap.id_apply, smul_eq_mul, id_eq]
  have hinner_eq : (∑ i : Fin F.K, F.dt * ⟪WithLp.toLp 2 (F.M_C *ᵥ (F.C_mat *ᵥ
        (fomPrimalU F q.ofLp i.succ + fomLinPrimalU F q d₀ i.succ) - F.y_h_delta i.succ)),
        (L_step i.succ) h⟫_ℝ) =
      ∑ k : Fin F.K, F.dt * mInner F.M_C ((L_step k.succ) h).ofLp
        (F.C_mat *ᵥ (fomPrimalU F q.ofLp k.succ + fomLinPrimalU F q d₀ k.succ) -
          F.y_h_delta k.succ) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [inner_toLp_mulVec]
  rw [hinner_eq, inner_toLp_mulVec, hMQ_grad, hd_val, ← hst, hibp]
  have h1 : (∑ k : Fin F.K, F.dt * dotProduct
        (zetaStep F.ζ (fomLinAdjointP F q d₀ k.succ) (fomLinAdjointP F q d₀ k.castSucc))
        (fomLinPrimalForcing F q h k)) =
      ∑ i : Fin F.N_Q, h.ofLp i * (- ∑ k : Fin F.K, F.dt * dotProduct
        (zetaStep F.ζ (fomLinAdjointP F q d₀ k.succ) (fomLinAdjointP F q d₀ k.castSucc))
        ((F.Ap i) *ᵥ zetaStep F.ζ (fomPrimalU F q.ofLp k.castSucc)
          (fomPrimalU F q.ofLp k.succ))) := by
    simp only [fomLinPrimalForcing_def, dA_def, sum_mulVec, smul_mulVec, neg_mulVec,
      dotProduct_neg, dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_neg,
      Finset.mul_sum, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine congr_arg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_)
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : α * mInner F.M_Q h.ofLp (q + d₀ - q₀).ofLp =
      ∑ i : Fin F.N_Q, h.ofLp i * (α * (F.M_Q *ᵥ (q + d₀ - q₀).ofLp) i) := by
    rw [mInner_def, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2, dotProduct, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [fomLinGradEuclid_def]; ring

/-- Global optimality predicate for the constrained FOM inverse problem
`\min_{q \in Q_{\mathrm{ad},h}} J_h(q)`. -/
@[expose] def IsFOMMinimizer (F : FOMData) (Qad_h : Set (Q_h F.N_Q)) (q : Q_h F.N_Q) : Prop :=
  q ∈ Qad_h ∧ ∀ q' ∈ Qad_h, fomJ F q ≤ fomJ F q'

lemma isFOMMinimizer_iff (F : FOMData) (Qad_h : Set (Q_h F.N_Q)) (q : Q_h F.N_Q) :
    IsFOMMinimizer F Qad_h q ↔ q ∈ Qad_h ∧ ∀ q' ∈ Qad_h, fomJ F q ≤ fomJ F q' := Iff.rfl

/-- Optimality predicate for the constrained FOM-IRGNM linearized subproblem. -/
@[expose] def IsFOMIRGNMMinimizer (F : FOMData) (Qad_h : Set (Q_h F.N_Q)) (α : ℝ)
    (q₀ q d : Q_h F.N_Q) : Prop :=
  q + d ∈ Qad_h ∧ ∀ d' : Q_h F.N_Q, q + d' ∈ Qad_h →
    fomLinObjective F α q₀ q d ≤ fomLinObjective F α q₀ q d'

lemma isFOMIRGNMMinimizer_iff (F : FOMData) (Qad_h : Set (Q_h F.N_Q)) (α : ℝ)
    (q₀ q d : Q_h F.N_Q) :
    IsFOMIRGNMMinimizer F Qad_h α q₀ q d ↔
      q + d ∈ Qad_h ∧ ∀ d' : Q_h F.N_Q, q + d' ∈ Qad_h →
        fomLinObjective F α q₀ q d ≤ fomLinObjective F α q₀ q d' := Iff.rfl

/-- Inexact discrepancy-principle acceptance condition
`\theta J_h(q) \le 2 \widetilde{J}_h(d; q, 0) \le \Theta J_h(q)`. -/
@[expose] def fomAdaptiveAlphaCond (F : FOMData) (θ Θ : ℝ) (q₀ q d : Q_h F.N_Q) : Prop :=
  θ * fomJ F q ≤ 2 * fomLinObjective F 0 q₀ q d ∧ 2 * fomLinObjective F 0 q₀ q d ≤ Θ * fomJ F q

lemma fomAdaptiveAlphaCond_iff (F : FOMData) (θ Θ : ℝ) (q₀ q d : Q_h F.N_Q) :
    fomAdaptiveAlphaCond F θ Θ q₀ q d ↔
      θ * fomJ F q ≤ 2 * fomLinObjective F 0 q₀ q d ∧
        2 * fomLinObjective F 0 q₀ q d ≤ Θ * fomJ F q := Iff.rfl

private lemma convex_set_optimality {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {Ω : Set E} (hconv : Convex ℝ Ω) {x : E} (hx : x ∈ Ω)
    (hf : HasFDerivAt f f' x) (hmin : ∀ y ∈ Ω, f x ≤ f y) {y : E} (hy : y ∈ Ω) :
    0 ≤ f' (y - x) := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hg : HasDerivAt g (f' (y - x)) 0 :=
    (by simpa using hf : HasFDerivAt f f' (x + (0 : ℝ) • (y - x))).comp_hasDerivAt 0 hline
  have hnonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ • (g (0 + t) - g 0) := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have hmem : x + t • (y - x) ∈ Ω := by
      rw [show x + t • (y - x) = (1 - t) • x + t • y by rw [sub_smul, one_smul, smul_sub]; abel]
      exact hconv hx hy (by linarith [ht.2]) ht.1.le (by ring)
    rw [smul_eq_mul, inv_mul_eq_div, zero_add]
    exact div_nonneg (sub_nonneg.mpr (by simpa [g] using hmin _ hmem)) ht.1.le
  exact ge_of_tendsto hg.tendsto_slope_zero_right hnonneg

/-- Necessary variational inequality and projected-gradient criticality for a minimizer of
`fomJ`. -/
theorem isFOMMinimizer_criticality {F : FOMData} {Qad_h : Set (Q_h F.N_Q)}
    (hclosed : IsClosed Qad_h) (hconv : Convex ℝ Qad_h) (hdt : F.dt ≠ 0) (hζ : F.ζ ≠ 0)
    (hMQ : F.M_Q.PosDef) (hMH : F.M_H.IsSymm) (hMC : F.M_C.IsSymm) {q : Q_h F.N_Q}
    (hS : IsUnit (S_h F q.ofLp F.ζ)) (hmin : IsFOMMinimizer F Qad_h q) :
    let g := WithLp.toLp 2 (F.M_Q *ᵥ (fomGradJ F q).ofLp)
    (∀ y ∈ Qad_h, 0 ≤ mInner F.M_Q (fomGradJ F q).ofLp (y - q).ofLp) ∧
      Optimization.metricProj Qad_h (q - g) = q ∧
      Optimization.projectedGradient Qad_h g q = 0 := by
  intro g
  obtain ⟨D, hD, _⟩ := hasFDerivAt_fomJ hdt hζ hMH hMC hS
  have hVI : ∀ y ∈ Qad_h, 0 ≤ mInner F.M_Q (fomGradJ F q).ofLp (y - q).ofLp := fun y hy ↦ by
    have h0 := convex_set_optimality hconv hmin.1 hD hmin.2 hy
    rwa [← hD.fderiv, ← mInner_fomGradJ_eq_fderiv hdt hζ hMQ hMH hMC hS] at h0
  have hVI_euc : ∀ y ∈ Qad_h, 0 ≤ ⟪g, y - q⟫_ℝ := fun y hy ↦ by
    rw [show g = WithLp.toLp 2 (F.M_Q *ᵥ (fomGradJ F q).ofLp) from rfl, inner_toLp_mulVec,
      mInner_symm (isHermitian_iff_isSymm.mp hMQ.isHermitian)]
    exact hVI y hy
  have htfae := Optimization.criticality_tfae hclosed hconv hmin.1 g
  exact ⟨hVI, (htfae.out 1 2).mpr hVI_euc, (htfae.out 4 2).mpr hVI_euc⟩

lemma fomLinObjective_add_smul {F : FOMData} (hMC : F.M_C.IsSymm) (hMQ : F.M_Q.IsSymm)
    (α : ℝ) (q₀ q d δ : Q_h F.N_Q) (hS : IsUnit (S_h F q.ofLp F.ζ)) (t : ℝ) :
    fomLinObjective F α q₀ q (d + t • δ) = fomLinObjective F α q₀ q d +
      t * (F.dt * ∑ k : Fin F.K, mInner F.M_C (F.C_mat *ᵥ fomLinPrimalU F q δ k.succ)
        (F.C_mat *ᵥ (fomPrimalU F q.ofLp k.succ + fomLinPrimalU F q d k.succ) -
          F.y_h_delta k.succ) + α * mInner F.M_Q δ.ofLp (q + d - q₀).ofLp) +
      t ^ 2 * ((F.dt / 2) * ∑ k : Fin F.K,
        mNormSq F.M_C (F.C_mat *ᵥ fomLinPrimalU F q δ k.succ) +
        (α / 2) * mNormSq F.M_Q δ.ofLp) := by
  have ht_add : fomLinPrimalU F q (d + t • δ) = fomLinPrimalU F q d + t • fomLinPrimalU F q δ := by
    have ha := (primalSolve_add hS 0 0 0 0 (fomLinPrimalForcing F q d)
      (fomLinPrimalForcing F q (t • δ))).1
    have hs := (primalSolve_smul hS t 0 0 (fomLinPrimalForcing F q δ)).1
    simp only [add_zero, smul_zero, ← fomLinPrimalForcing_add, ← fomLinPrimalForcing_smul] at ha hs
    change primalSolveU F q.ofLp 0 0 (fomLinPrimalForcing F q (d + t • δ)) = _
    rw [ha, hs]; rfl
  have hsq : ∀ k : Fin F.K, mNormSq F.M_C (F.C_mat *ᵥ (fomPrimalU F q.ofLp k.succ +
        (fomLinPrimalU F q d k.succ + t • fomLinPrimalU F q δ k.succ)) - F.y_h_delta k.succ) =
      mNormSq F.M_C (F.C_mat *ᵥ (fomPrimalU F q.ofLp k.succ + fomLinPrimalU F q d k.succ) -
        F.y_h_delta k.succ) + 2 * t * mInner F.M_C (F.C_mat *ᵥ fomLinPrimalU F q δ k.succ)
        (F.C_mat *ᵥ (fomPrimalU F q.ofLp k.succ + fomLinPrimalU F q d k.succ) -
          F.y_h_delta k.succ) + t ^ 2 * mNormSq F.M_C (F.C_mat *ᵥ fomLinPrimalU F q δ k.succ) :=
    fun k ↦ by
      rw [show F.C_mat *ᵥ (fomPrimalU F q.ofLp k.succ + (fomLinPrimalU F q d k.succ +
          t • fomLinPrimalU F q δ k.succ)) - F.y_h_delta k.succ =
          (F.C_mat *ᵥ (fomPrimalU F q.ofLp k.succ + fomLinPrimalU F q d k.succ) -
            F.y_h_delta k.succ) + t • (F.C_mat *ᵥ fomLinPrimalU F q δ k.succ) from by
        simp only [mulVec_add, mulVec_smul]; abel, mNormSq_add hMC]
      simp only [mNormSq_def, mInner_smul_left, mInner_smul_right,
        mInner_symm hMC (F.C_mat *ᵥ fomLinPrimalU F q δ k.succ)]; ring
  have hqsq : mNormSq F.M_Q (q + (d + t • δ) - q₀).ofLp = mNormSq F.M_Q (q + d - q₀).ofLp +
       2 * t * mInner F.M_Q δ.ofLp (q + d - q₀).ofLp + t ^ 2 * mNormSq F.M_Q δ.ofLp := by
    rw [show (q + (d + t • δ) - q₀).ofLp = (q + d - q₀).ofLp + t • δ.ofLp from by
      ext i; simp; ring, mNormSq_add hMQ]
    simp only [mNormSq_def, mInner_smul_left, mInner_smul_right, mInner_symm hMQ δ.ofLp]; ring
  simp only [fomLinObjective_def, ht_add, Pi.add_apply, Pi.smul_apply, hsq, hqsq,
    Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Necessary and sufficient KKT variational inequality and projected-gradient criticality for the
convex quadratic FOM-IRGNM subproblem. -/
theorem isFOMIRGNMMinimizer_iff_criticality {F : FOMData} {Qad_h : Set (Q_h F.N_Q)}
    (hclosed : IsClosed Qad_h) (hconv : Convex ℝ Qad_h) (hdt_nn : 0 ≤ F.dt) (hdt : F.dt ≠ 0)
    (hζ : F.ζ ≠ 0) {α : ℝ} (hα : 0 ≤ α) (hMQ : F.M_Q.PosDef) (hMH : F.M_H.IsSymm)
    (hMC : F.M_C.PosDef) (q₀ q d : Q_h F.N_Q) (hS : IsUnit (S_h F q.ofLp F.ζ))
    (hd_mem : q + d ∈ Qad_h) :
    let Ω : Set (Q_h F.N_Q) := {d' | q + d' ∈ Qad_h}
    let g := WithLp.toLp 2 (F.M_Q *ᵥ (fomLinGrad F α q₀ q d).ofLp)
    IsFOMIRGNMMinimizer F Qad_h α q₀ q d ↔
      (∀ d' ∈ Ω, 0 ≤ mInner F.M_Q (fomLinGrad F α q₀ q d).ofLp (d' - d).ofLp) ∧
      Optimization.metricProj Ω (d - g) = d ∧ Optimization.projectedGradient Ω g d = 0 := by
  intro Ω g
  have hΩ_closed : IsClosed Ω := hclosed.preimage (continuous_const.add continuous_id)
  have hΩ_conv : Convex ℝ Ω := fun x hx y hy a b ha hb hab ↦ by
    change q + (a • x + b • y) ∈ Qad_h
    rw [show q + (a • x + b • y) = a • (q + x) + b • (q + y) by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]]
    exact hconv hx hy ha hb hab
  have hMC_symm : F.M_C.IsSymm := isHermitian_iff_isSymm.mp hMC.isHermitian
  have hMQ_symm : F.M_Q.IsSymm := isHermitian_iff_isSymm.mp hMQ.isHermitian
  have hVI_euc : (∀ z ∈ Ω, 0 ≤ mInner F.M_Q (fomLinGrad F α q₀ q d).ofLp (z - d).ofLp) ↔
      ∀ z ∈ Ω, 0 ≤ ⟪g, z - d⟫_ℝ :=
    forall₂_congr fun z _ ↦ by
      rw [show g = WithLp.toLp 2 (F.M_Q *ᵥ (fomLinGrad F α q₀ q d).ofLp) from rfl,
        inner_toLp_mulVec, mInner_symm hMQ_symm]
  have htfae := Optimization.criticality_tfae hΩ_closed hΩ_conv hd_mem g
  obtain ⟨D, hD, hDeq⟩ := hasFDerivAt_fomLinObjective hdt hζ hMQ hMH hMC_symm α q₀ q d hS
  refine ⟨fun hmin ↦ ?_, fun ⟨hVI, _, _⟩ ↦ ⟨hd_mem, fun d' hd' ↦ ?_⟩⟩
  · have hVI : ∀ z ∈ Ω, 0 ≤ mInner F.M_Q (fomLinGrad F α q₀ q d).ofLp (z - d).ofLp := fun z hz ↦ by
      have h0 := convex_set_optimality hΩ_conv hd_mem hD (fun y hy ↦ hmin.2 y hy) hz
      rwa [hDeq] at h0
    have hVI' := hVI_euc.mp hVI
    exact ⟨hVI, (htfae.out 1 2).mpr hVI', (htfae.out 4 2).mpr hVI'⟩
  · have hquad := fomLinObjective_add_smul hMC_symm hMQ_symm α q₀ q d (d' - d) hS 1
    rw [one_smul, add_sub_cancel, one_mul, one_pow, one_mul] at hquad
    have hlin_eq : F.dt * ∑ k : Fin F.K, mInner F.M_C (F.C_mat *ᵥ fomLinPrimalU F q (d' - d) k.succ)
          (F.C_mat *ᵥ (fomPrimalU F q.ofLp k.succ + fomLinPrimalU F q d k.succ) -
            F.y_h_delta k.succ) + α * mInner F.M_Q (d' - d).ofLp (q + d - q₀).ofLp =
        mInner F.M_Q (fomLinGrad F α q₀ q d).ofLp (d' - d).ofLp := by
      have hline : HasDerivAt (fun t : ℝ ↦ d + t • (d' - d)) (d' - d) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (d' - d)).const_add d
      have h0 : HasFDerivAt (fomLinObjective F α q₀ q) D (d + (0 : ℝ) • (d' - d)) := by
        simpa using hD
      have h1 := h0.comp_hasDerivAt 0 hline
      have h2 : HasDerivAt (fun t : ℝ ↦ fomLinObjective F α q₀ q (d + t • (d' - d)))
          (F.dt * ∑ k : Fin F.K, mInner F.M_C (F.C_mat *ᵥ fomLinPrimalU F q (d' - d) k.succ)
            (F.C_mat *ᵥ (fomPrimalU F q.ofLp k.succ + fomLinPrimalU F q d k.succ) -
              F.y_h_delta k.succ) + α * mInner F.M_Q (d' - d).ofLp (q + d - q₀).ofLp) 0 := by
        have hp : HasDerivAt (fun t : ℝ ↦ fomLinObjective F α q₀ q d +
            t * (F.dt * ∑ k : Fin F.K, mInner F.M_C (F.C_mat *ᵥ fomLinPrimalU F q (d' - d) k.succ)
              (F.C_mat *ᵥ (fomPrimalU F q.ofLp k.succ + fomLinPrimalU F q d k.succ) -
                F.y_h_delta k.succ) + α * mInner F.M_Q (d' - d).ofLp (q + d - q₀).ofLp) +
            t ^ 2 * ((F.dt / 2) * ∑ k : Fin F.K,
              mNormSq F.M_C (F.C_mat *ᵥ fomLinPrimalU F q (d' - d) k.succ) +
              (α / 2) * mNormSq F.M_Q (d' - d).ofLp))
            (1 * (F.dt * ∑ k : Fin F.K, mInner F.M_C (F.C_mat *ᵥ fomLinPrimalU F q (d' - d) k.succ)
              (F.C_mat *ᵥ (fomPrimalU F q.ofLp k.succ + fomLinPrimalU F q d k.succ) -
                F.y_h_delta k.succ) + α * mInner F.M_Q (d' - d).ofLp (q + d - q₀).ofLp) +
              (2 * (0 : ℝ) ^ 1) * _) 0 :=
          (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).add
            ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)
        simp only [one_mul, pow_one, mul_zero, zero_mul, add_zero] at hp
        exact hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦
          fomLinObjective_add_smul hMC_symm hMQ_symm α q₀ q d (d' - d) hS t)
      exact (h2.unique h1).trans (hDeq (d' - d))
    have hnn_quad : 0 ≤ (F.dt / 2) * ∑ k : Fin F.K,
        mNormSq F.M_C (F.C_mat *ᵥ fomLinPrimalU F q (d' - d) k.succ) +
        (α / 2) * mNormSq F.M_Q (d' - d).ofLp :=
      add_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ mNormSq_nonneg hMC.posSemidef _))
        (mul_nonneg (by positivity) (mNormSq_nonneg hMQ.posSemidef _))
    linarith [hVI d' hd']

end ObjectiveAdjointAndIRGNM

end Papers.arxiv_2605_19896

end
