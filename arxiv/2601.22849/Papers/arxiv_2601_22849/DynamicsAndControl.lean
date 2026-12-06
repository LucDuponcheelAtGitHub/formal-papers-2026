module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Dietz, Sebastian Albrecht,
   Gianluca Frison, Moritz Diehl, Armin Nurkanović, "Robust Rigid Body Assembly via
   Contact-Implicit Optimal Control with Exact Second-Order Derivatives", arXiv:2601.22849 (v1),
   https://arxiv.org/abs/2601.22849. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.Basic
public import PaperLib.Optimization.Complementarity.ScholtesRelaxation
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2601_22849.CollisionDetection
public import Papers.arxiv_2601_22849.ContactDerivatives
public import Papers.arxiv_2601_22849.HoganDerivative
public import Papers.arxiv_2601_22849.ImpedanceAndCost

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Positivity

/-!
# Differentiable Multi-Contact Dynamics and Robust Contact-Implicit Optimal Control

Formalizes Sections 4.A, 4.B, and 5.B (`\eqref{discretizedOCP}`) of Dietz, Albrecht, Frison,
Diehl, and Nurkanović (arXiv:2601.22849v1, CC BY 4.0) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Multi-polytope assembly system & mapped contact normals (Section 4.A–4.B)**:
   `AssemblySystem`, `AssemblySystem.IsRegular`, `mappedContactNormal`, `mappedNormalMatrix`, and
   `contDiffOn_mappedContactNormal`.
2. **Continuous-time frictionless contact dynamics (Section 4.A, `\eqref{cls}`)**:
   `IsContinuousContactTraj` and quaternion norm conservation along `\eqref{cls:a}`.
3. **Moreau semi-implicit Euler time-stepping & convex QP equivalence (Section 4.B, `\eqref{ts}`)**:
   `IsDiscreteContactStep`, quaternion norm drift formulas (`quatNormSq_explicitEuler`,
   `quatNormSq_implicitEuler`), Moreau's velocity-space convex QP (`moreauVelocityQP`,
   `isDiscreteContactStep_vel_comp_iff_isQPKKT`,
   `isDiscreteContactStep_vel_comp_iff_isQPPrimalOpt`), and the dual Delassus LCP (`delassusMatrix`,
   `freeVelocityGap`, `isDiscreteContactStep_vel_comp_iff_isLCPSolution`).
4. **Scholtes smoothing/relaxation & smooth dynamics residuals (Section 4.B, `main.tex:498–518`)**:
   `ComplementarityMode`, `contactDynEqMap`, `contactDynIneqMap`, recovery of `\eqref{ts}` at
   `σ = 0`, link to `Complementarity.MPEC.scholtesNLP`, and `ContDiffOn ℝ ⊤` smoothness.
5. **Multi-scenario contact-implicit optimal control problem
   (Section 5.B, `\eqref{discretizedOCP}`)**:
   `ScenarioOCP`, `OCPTrajectory`, `IsFeasibleOCP`, and `isFeasibleOCP_zero_iff_discreteContact`
   (with non-degenerate witnesses in `Papers.arxiv_2601_22849.AssemblyWitnesses`).
-/

public section

namespace Papers.arxiv_2601_22849

open Filter Matrix Set Topology
open scoped ContDiff Matrix Quaternion

/-! ### 1. Multi-Polytope Assembly System and Mapped Contact Normals -/

section AssemblySystem

/-- An assembly geometry consisting of `nAct` actuated polytopes, `nEnv` environment polytopes,
and `nPairs` active contact pairs `Π ⊆ {1,…,nAct} × {1,…,nEnv}` (`main.tex:224–236`). -/
structure AssemblySystem where
  /-- Number of actuated polytopes `n_act`. -/
  nAct : ℕ
  /-- Number of static environment polytopes `n_env`. -/
  nEnv : ℕ
  /-- Number of considered contact pairs `|Π|`. -/
  nPairs : ℕ
  /-- Actuated polytopes in body-local frames. -/
  actuated : Fin nAct → PlacedPolytope
  /-- Static environment polytopes in world frame. -/
  env : Fin nEnv → PlacedPolytope
  /-- Index pairs `(i, j) ∈ Π`. -/
  pairs : Fin nPairs → Fin nAct × Fin nEnv

/-- All polytopes in the assembly system satisfy Assumption 1 (`PlacedPolytope.IsRegular`). -/
@[expose] def AssemblySystem.IsRegular (sys : AssemblySystem) : Prop :=
  (∀ i, (sys.actuated i).IsRegular) ∧ (∀ j, (sys.env j).IsRegular)

lemma AssemblySystem.isRegular_def (sys : AssemblySystem) :
    sys.IsRegular = ((∀ i, (sys.actuated i).IsRegular) ∧ (∀ j, (sys.env j).IsRegular)) := rfl

lemma AssemblySystem.isRegular_iff (sys : AssemblySystem) :
    sys.IsRegular ↔ (∀ i, (sys.actuated i).IsRegular) ∧ (∀ j, (sys.env j).IsRegular) :=
  Iff.rfl

/-- Smooth SDF `Φ_τ^{(i,j)}(q)` for the `l`-th pair in `sys`. -/
@[expose] noncomputable def AssemblySystem.pairSmoothSDF (sys : AssemblySystem) (τ : ℝ)
    (l : Fin sys.nPairs) (q : Pose) : ℝ :=
  smoothSDF (sys.actuated (sys.pairs l).1) (sys.env (sys.pairs l).2) τ q

lemma AssemblySystem.pairSmoothSDF_def (sys : AssemblySystem) (τ : ℝ)
    (l : Fin sys.nPairs) (q : Pose) :
    sys.pairSmoothSDF τ l q =
      smoothSDF (sys.actuated (sys.pairs l).1) (sys.env (sys.pairs l).2) τ q := rfl

/-- Contact normal `n_τ^{(i,j)}(q) ∈ ℝ⁷` for the `l`-th pair in `sys`. -/
@[expose] noncomputable def AssemblySystem.pairContactNormal (sys : AssemblySystem) (τ : ℝ)
    (l : Fin sys.nPairs) (q : Pose) : Fin 7 → ℝ :=
  contactNormalApprox (sys.actuated (sys.pairs l).1) (sys.env (sys.pairs l).2) τ q

lemma AssemblySystem.pairContactNormal_def (sys : AssemblySystem) (τ : ℝ)
    (l : Fin sys.nPairs) (q : Pose) :
    sys.pairContactNormal τ l q =
      contactNormalApprox (sys.actuated (sys.pairs l).1) (sys.env (sys.pairs l).2) τ q := rfl

/-- Contact normal mapped into velocity space: `ñ_τ^{(i,j)}(q) = Q(q)ᵀ n_τ^{(i,j)}(q) ∈ ℝ⁶`
(`main.tex:476`). -/
@[expose] noncomputable def mappedContactNormal (P₁ P₂ : PlacedPolytope) (τ : ℝ) (q : Pose) :
    Fin 6 → ℝ :=
  (kinematicMap q)ᵀ *ᵥ contactNormalApprox P₁ P₂ τ q

lemma mappedContactNormal_def (P₁ P₂ : PlacedPolytope) (τ : ℝ) (q : Pose) :
    mappedContactNormal P₁ P₂ τ q = (kinematicMap q)ᵀ *ᵥ contactNormalApprox P₁ P₂ τ q := rfl

/-- Matrix `N(q) ∈ ℝ^{|Π| × 6}` whose `l`-th row is `(ñ_τ^{(i,j)}(q))ᵀ`. -/
@[expose] noncomputable def mappedNormalMatrix (sys : AssemblySystem) (τ : ℝ) (q : Pose) :
    Matrix (Fin sys.nPairs) (Fin 6) ℝ :=
  Matrix.of fun l k ↦
    mappedContactNormal (sys.actuated (sys.pairs l).1) (sys.env (sys.pairs l).2) τ q k

lemma mappedNormalMatrix_def (sys : AssemblySystem) (τ : ℝ) (q : Pose) :
    mappedNormalMatrix sys τ q = Matrix.of fun l k ↦
      mappedContactNormal (sys.actuated (sys.pairs l).1) (sys.env (sys.pairs l).2) τ q k := rfl

@[simp, grind =] lemma mappedNormalMatrix_apply (sys : AssemblySystem) (τ : ℝ) (q : Pose)
    (l : Fin sys.nPairs) (k : Fin 6) :
    mappedNormalMatrix sys τ q l k =
      mappedContactNormal (sys.actuated (sys.pairs l).1) (sys.env (sys.pairs l).2) τ q k := rfl

theorem mappedNormalMatrix_transpose_mulVec (sys : AssemblySystem) (τ : ℝ) (q : Pose)
    (lam : Fin sys.nPairs → ℝ) :
    (mappedNormalMatrix sys τ q)ᵀ *ᵥ lam =
      ∑ l : Fin sys.nPairs, lam l •
        mappedContactNormal (sys.actuated (sys.pairs l).1) (sys.env (sys.pairs l).2) τ q := by
  ext k
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, mappedNormalMatrix_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem mappedNormalMatrix_mulVec_apply (sys : AssemblySystem) (τ : ℝ) (q : Pose)
    (v : Fin 6 → ℝ) (l : Fin sys.nPairs) :
    (mappedNormalMatrix sys τ q *ᵥ v) l =
      mappedContactNormal (sys.actuated (sys.pairs l).1) (sys.env (sys.pairs l).2) τ q ⬝ᵥ v := by
  simp [Matrix.mulVec, dotProduct]

theorem contDiff_mappedContactNormal {P₁ P₂ : PlacedPolytope} (hP₁ : P₁.IsRegular)
    (hP₂ : P₂.IsRegular) {τ : ℝ} (hτ : 0 < τ) {k : ℕ∞ω} :
    ContDiff ℝ k (fun q : Fin 7 → ℝ ↦ mappedContactNormal P₁ P₂ τ (poseEquiv.symm q)) := by
  rw [contDiff_pi]
  intro i
  have hn : ContDiff ℝ k (fun q : Fin 7 → ℝ ↦
      contactNormalApprox P₁ P₂ τ (poseEquiv.symm q)) := by
    rw [contDiff_pi]
    intro r
    have hc := (contDiff_pi.mp (contDiff_contactInfoApprox hP₁ hP₂ hτ (k := k))) r.succ
    simpa only [contactInfoApprox_succ] using hc
  have hQ : ContDiff ℝ k (fun q : Fin 7 → ℝ ↦
      fun a b ↦ kinematicMap (poseEquiv.symm q) a b) := contDiff_kinematicMap
  have hsum : (fun q : Fin 7 → ℝ ↦ mappedContactNormal P₁ P₂ τ (poseEquiv.symm q) i) =
      fun q : Fin 7 → ℝ ↦ ∑ j : Fin 7,
        kinematicMap (poseEquiv.symm q) j i *
          contactNormalApprox P₁ P₂ τ (poseEquiv.symm q) j := by
    ext q
    simp [mappedContactNormal_def, Matrix.mulVec, dotProduct]
  rw [hsum]
  refine ContDiff.sum fun j _ ↦ ContDiff.mul ?_ ((contDiff_pi.mp hn) j)
  exact (contDiff_pi.mp ((contDiff_pi.mp hQ) j)) i

theorem contDiffOn_poseNormalize {k : ℕ∞ω} :
    ContDiffOn ℝ k (fun q : Fin 7 → ℝ ↦ poseEquiv (poseNormalize (poseEquiv.symm q)))
      {q : Fin 7 → ℝ | (poseEquiv.symm q).2 ≠ 0} := by
  have hfst : ContDiffOn ℝ k (fun q : Fin 7 → ℝ ↦ (poseEquiv.symm q).1)
      {q : Fin 7 → ℝ | (poseEquiv.symm q).2 ≠ 0} :=
    (contDiff_pi.mpr fun i ↦ by
      simpa only [poseEquiv_symm_fst] using
        (contDiff_apply ℝ (fun _ : Fin 7 ↦ ℝ) (Fin.castAdd 4 i) :
          ContDiff ℝ k (fun q : Fin 7 → ℝ ↦ q (Fin.castAdd 4 i)))).contDiffOn
  have hsnd_raw : ContDiff ℝ k (fun q : Fin 7 → ℝ ↦ (poseEquiv.symm q).2) :=
    contDiff_pi.mpr fun j ↦ by
      simpa only [poseEquiv_symm_snd] using
        (contDiff_apply ℝ (fun _ : Fin 7 ↦ ℝ) (Fin.natAdd 3 j) :
          ContDiff ℝ k (fun q : Fin 7 → ℝ ↦ q (Fin.natAdd 3 j)))
  have hsnd : ContDiffOn ℝ k (fun q : Fin 7 → ℝ ↦ quatNormalize (poseEquiv.symm q).2)
      {q : Fin 7 → ℝ | (poseEquiv.symm q).2 ≠ 0} :=
    contDiffOn_quatNormalize.comp hsnd_raw.contDiffOn fun _ hq ↦ hq
  exact contDiff_poseEquiv.comp_contDiffOn (hfst.prodMk hsnd)

end AssemblySystem

/-! ### 2. Continuous-Time Frictionless Contact Dynamics (`\eqref{cls}`) -/

section ContinuousTime

/-- Continuous-time complementarity Lagrangian system `\eqref{cls:a}`–`\eqref{cls:c}`
(`main.tex:463–470`) on an interval `I ⊆ ℝ`. -/
structure IsContinuousContactTraj (sys : AssemblySystem) (M : Matrix (Fin 6) (Fin 6) ℝ) (τ : ℝ)
    (I : Set ℝ) (q : ℝ → Pose) (v : ℝ → Velocity) (U : ℝ → Fin 6 → ℝ)
    (lam : ℝ → Fin sys.nPairs → ℝ) : Prop where
  /-- Mass matrix `M ∈ ℝ^{6 × 6}` is positive definite (`main.tex:471`). -/
  mass_posDef : M.PosDef
  /-- Kinematic equation `\eqref{cls:a}`: `q̇(t) = Q(q(t)) v(t)`. -/
  kinematics : ∀ t ∈ I, HasDerivAt (fun s ↦ poseEquiv (q s))
    (kinematicMap (q t) *ᵥ velEquiv (v t)) t
  /-- Newton–Euler balance `\eqref{cls:b}`: `M v̇(t) = U(t) + ∑ l, Q(q(t))ᵀ n_τ(q(t)) λ_n`. -/
  dynamics : ∀ t ∈ I, ∃ dv : Fin 6 → ℝ,
    HasDerivAt (fun s ↦ velEquiv (v s)) dv t ∧
      M *ᵥ dv = U t + (mappedNormalMatrix sys τ (q t))ᵀ *ᵥ lam t
  /-- Signorini contact complementarity `\eqref{cls:c}`: `0 ≤ Φ_τ(q(t)) ⊥ λ_n(t) ≥ 0`. -/
  complementarity : ∀ t ∈ I,
    Complementarity.IsNCPSolution (fun _ l ↦ sys.pairSmoothSDF τ l (q t)) (lam t)

theorem hasDerivAt_quatNormSq_of_cls {sys : AssemblySystem} {M : Matrix (Fin 6) (Fin 6) ℝ}
    {τ : ℝ} {I : Set ℝ} {q : ℝ → Pose} {v : ℝ → Velocity} {U : ℝ → Fin 6 → ℝ}
    {lam : ℝ → Fin sys.nPairs → ℝ}
    (htraj : IsContinuousContactTraj sys M τ I q v U lam) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ (q s).2 ⬝ᵥ (q s).2) 0 t := by
  have hq : HasDerivAt q (poseEquiv.symm (kinematicMap (q t) *ᵥ velEquiv (v t))) t := by
    have hcomp := poseEquiv.symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
      (htraj.kinematics t ht)
    rw [show (poseEquiv.symm.toContinuousLinearEquiv ∘ fun s ↦ poseEquiv (q s)) = q from
      funext fun s ↦ poseEquiv.symm_apply_apply (q s)] at hcomp
    exact hcomp
  exact hasDerivAt_quatNorm_of_kinematics hq

theorem isUnitQuat_of_cls_of_convex {sys : AssemblySystem} {M : Matrix (Fin 6) (Fin 6) ℝ}
    {τ : ℝ} {I : Set ℝ} (hI : Convex ℝ I) {q : ℝ → Pose} {v : ℝ → Velocity} {U : ℝ → Fin 6 → ℝ}
    {lam : ℝ → Fin sys.nPairs → ℝ}
    (htraj : IsContinuousContactTraj sys M τ I q v U lam) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hunit : IsUnitQuat (q t₀).2) :
    IsUnitQuat (q t).2 := by
  rw [isUnitQuat_iff] at hunit ⊢
  let f : ℝ → ℝ := fun s ↦ (q s).2 ⬝ᵥ (q s).2
  have hdiff : DifferentiableOn ℝ f I := fun s hs ↦
    (hasDerivAt_quatNormSq_of_cls htraj hs).differentiableAt.differentiableWithinAt
  have hzero : ∀ s ∈ I, fderivWithin ℝ f I s = 0 := by
    intro s hs
    by_cases huniq : UniqueDiffWithinAt ℝ I s
    · have hfd : HasFDerivWithinAt f (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)) I s :=
        (hasDerivAt_quatNormSq_of_cls htraj hs).hasDerivWithinAt.hasFDerivWithinAt
      rw [hfd.fderivWithin huniq]
      simp
    · rw [uniqueDiffWithinAt_iff_accPt] at huniq
      exact fderivWithin_zero_of_not_accPt huniq
  exact (hI.is_const_of_fderivWithin_eq_zero hdiff hzero ht ht₀).trans hunit

end ContinuousTime

/-! ### 3. Moreau Semi-Implicit Euler Step, Quaternion Norm Drift, and QP/LCP Equivalence -/

section DiscreteTime

/-- Explicit Euler quaternion norm growth (`main.tex:494, 598`):
`‖ξ_k + (Δt / 2) W(ξ_k) ω‖² = ‖ξ_k‖² (1 + (Δt² / 4) ‖ω‖²)`. -/
theorem quatNormSq_explicitEuler (q₀ q₁ : Pose) (v₁ : Velocity) (Δt : ℝ)
    (hstep : poseEquiv q₁ = poseEquiv q₀ + Δt • (kinematicMap q₀ *ᵥ velEquiv v₁)) :
    q₁.2 ⬝ᵥ q₁.2 = q₀.2 ⬝ᵥ q₀.2 * (1 + (Δt ^ 2 / 4) * (v₁.2 ⬝ᵥ v₁.2)) := by
  have hpose : q₁ = poseEquiv.symm (poseEquiv q₀ + Δt • (kinematicMap q₀ *ᵥ velEquiv v₁)) := by
    simpa only [poseEquiv.symm_apply_apply] using congrArg poseEquiv.symm hstep
  have hξ : q₁.2 = q₀.2 + (Δt / 2) • (Quaternion.kinematicMatrix (quatOfVec q₀.2) *ᵥ v₁.2) := by
    have h2 := congrArg Prod.snd hpose
    rw [map_add, map_smul, poseEquiv.symm_apply_apply, poseEquiv_symm_kinematicMap_mulVec] at h2
    ext j
    have hj := congrFun h2 j
    simp only [Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
    change q₁.2 j = q₀.2 j + Δt * ((1 / 2 : ℝ) *
      (Quaternion.kinematicMatrix (quatOfVec q₀.2) *ᵥ v₁.2) j) at hj
    linarith
  have horth : q₀.2 ⬝ᵥ (Quaternion.kinematicMatrix (quatOfVec q₀.2) *ᵥ v₁.2) = 0 := by
    have h := Quaternion.dotProduct_self_kinematicMatrix_mulVec (quatOfVec q₀.2) v₁.2
    rw [← quatOfVec_def] at h
    simpa only [LinearEquiv.symm_apply_apply] using h
  have hnorm : (Quaternion.kinematicMatrix (quatOfVec q₀.2) *ᵥ v₁.2) ⬝ᵥ
      (Quaternion.kinematicMatrix (quatOfVec q₀.2) *ᵥ v₁.2) =
      (q₀.2 ⬝ᵥ q₀.2) * (v₁.2 ⬝ᵥ v₁.2) := by
    have hmul : (Quaternion.kinematicMatrix (quatOfVec q₀.2) *ᵥ v₁.2) ⬝ᵥ
        (Quaternion.kinematicMatrix (quatOfVec q₀.2) *ᵥ v₁.2) =
        v₁.2 ⬝ᵥ (((Quaternion.kinematicMatrix (quatOfVec q₀.2))ᵀ *
          Quaternion.kinematicMatrix (quatOfVec q₀.2)) *ᵥ v₁.2) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_comm v₁.2, Matrix.dotProduct_mulVec,
        Matrix.mulVec_transpose]
    rw [hmul, Quaternion.kinematicMatrix_transpose_mul_self, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, quatOfVec_def, Quaternion.dotProduct_self_eq_normSq]
  rw [hξ, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, dotProduct_comm (Quaternion.kinematicMatrix _ *ᵥ v₁.2) q₀.2,
    horth, hnorm]
  ring

/-- Implicit Euler quaternion norm shrinkage (`\eqref{ts1}`, `main.tex:481, 494`):
`‖ξ_k‖² = ‖ξ_{k+1}‖² (1 + (Δt² / 4) ‖ω_{k+1}‖²)`. -/
theorem quatNormSq_implicitEuler (q₀ q₁ : Pose) (v₁ : Velocity) (Δt : ℝ)
    (hstep : poseEquiv q₁ = poseEquiv q₀ + Δt • (kinematicMap q₁ *ᵥ velEquiv v₁)) :
    q₀.2 ⬝ᵥ q₀.2 = q₁.2 ⬝ᵥ q₁.2 * (1 + (Δt ^ 2 / 4) * (v₁.2 ⬝ᵥ v₁.2)) := by
  have hback : poseEquiv q₀ = poseEquiv q₁ + (-Δt) • (kinematicMap q₁ *ᵥ velEquiv v₁) := by
    rw [hstep, neg_smul, add_neg_cancel_right]
  simpa [neg_sq] using quatNormSq_explicitEuler q₁ q₀ v₁ (-Δt) hback

theorem quatNormSq_implicitEuler_le (q₀ q₁ : Pose) (v₁ : Velocity) (Δt : ℝ)
    (hstep : poseEquiv q₁ = poseEquiv q₀ + Δt • (kinematicMap q₁ *ᵥ velEquiv v₁)) :
    q₁.2 ⬝ᵥ q₁.2 ≤ q₀.2 ⬝ᵥ q₀.2 := by
  have heq := quatNormSq_implicitEuler q₀ q₁ v₁ Δt hstep
  have h1 : 0 ≤ (Δt ^ 2 / 4) * (v₁.2 ⬝ᵥ v₁.2) := by
    have hv : 0 ≤ v₁.2 ⬝ᵥ v₁.2 := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    positivity
  have hq1 : 0 ≤ q₁.2 ⬝ᵥ q₁.2 := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  nlinarith

/-- Discrete-time semi-implicit Euler contact step `\eqref{ts1}`–`\eqref{ts3}` (`main.tex:480–488`).
Note `q_k` is normalized to `q̃_k = poseNormalize q_k` when evaluating `Φ_τ` and `ñ_τ`. -/
structure IsDiscreteContactStep (sys : AssemblySystem) (M : Matrix (Fin 6) (Fin 6) ℝ)
    (τ Δt : ℝ) (q₀ : Pose) (v₀ : Velocity) (U : Fin 6 → ℝ) (q₁ : Pose) (v₁ : Velocity)
    (lam₁ : Fin sys.nPairs → ℝ) : Prop where
  /-- Implicit pose update `\eqref{ts1}`. -/
  pose_step : poseEquiv q₁ = poseEquiv q₀ + Δt • (kinematicMap q₁ *ᵥ velEquiv v₁)
  /-- Semi-implicit velocity update `\eqref{ts2}` (`M (v₁ - v₀) = Δt (U + N(q̃₀)ᵀ λ₁)`). -/
  vel_step : M *ᵥ (velEquiv v₁ - velEquiv v₀) =
    Δt • (U + (mappedNormalMatrix sys τ (poseNormalize q₀))ᵀ *ᵥ lam₁)
  /-- Linearized Signorini complementarity `\eqref{ts3}` at `q̃₀ = poseNormalize q₀`. -/
  comp : Complementarity.IsNCPSolution
    (fun _ l ↦ sys.pairSmoothSDF τ l (poseNormalize q₀) +
      Δt * (mappedNormalMatrix sys τ (poseNormalize q₀) *ᵥ velEquiv v₁) l)
    lam₁

theorem vel_step_iff_eq_inv_mulVec {sys : AssemblySystem} {M : Matrix (Fin 6) (Fin 6) ℝ}
    (hM : IsUnit M) (τ Δt : ℝ) (q₀ : Pose) (v₀ v₁ : Velocity) (U : Fin 6 → ℝ)
    (lam₁ : Fin sys.nPairs → ℝ) :
    M *ᵥ (velEquiv v₁ - velEquiv v₀) =
      Δt • (U + (mappedNormalMatrix sys τ (poseNormalize q₀))ᵀ *ᵥ lam₁) ↔
      velEquiv v₁ = velEquiv v₀ +
        Δt • (M⁻¹ *ᵥ (U + (mappedNormalMatrix sys τ (poseNormalize q₀))ᵀ *ᵥ lam₁)) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  constructor
  · intro h
    have hmul := congrArg (M⁻¹ *ᵥ ·) h
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_smul] at hmul
    exact eq_add_of_sub_eq' hmul
  · intro h
    have hsub : velEquiv v₁ - velEquiv v₀ =
        Δt • (M⁻¹ *ᵥ (U + (mappedNormalMatrix sys τ (poseNormalize q₀))ᵀ *ᵥ lam₁)) :=
      sub_eq_of_eq_add' h
    rw [hsub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]

/-- Free-flight velocity `v_free = v₀ + Δt M⁻¹ U` before contact impulses. -/
@[expose] noncomputable def freeVelocity (M : Matrix (Fin 6) (Fin 6) ℝ) (Δt : ℝ)
    (v₀ : Velocity) (U : Fin 6 → ℝ) : Fin 6 → ℝ :=
  velEquiv v₀ + Δt • (M⁻¹ *ᵥ U)

lemma freeVelocity_def (M : Matrix (Fin 6) (Fin 6) ℝ) (Δt : ℝ) (v₀ : Velocity) (U : Fin 6 → ℝ) :
    freeVelocity M Δt v₀ U = velEquiv v₀ + Δt • (M⁻¹ *ᵥ U) := rfl

/-- Moreau's velocity-space convex QP linear gradient `-(M *ᵥ v_free)` and constraint data. -/
theorem isDiscreteContactStep_vel_comp_iff_isQPKKT {sys : AssemblySystem}
    {M : Matrix (Fin 6) (Fin 6) ℝ} (hM : M.PosDef) (τ Δt : ℝ) (q₀ : Pose) (v₀ : Velocity)
    (U : Fin 6 → ℝ) (v₁ : Velocity) (lam₁ : Fin sys.nPairs → ℝ) :
    (M *ᵥ (velEquiv v₁ - velEquiv v₀) =
        Δt • (U + (mappedNormalMatrix sys τ (poseNormalize q₀))ᵀ *ᵥ lam₁) ∧
      Complementarity.IsNCPSolution
        (fun _ l ↦ sys.pairSmoothSDF τ l (poseNormalize q₀) +
          Δt * (mappedNormalMatrix sys τ (poseNormalize q₀) *ᵥ velEquiv v₁) l)
        lam₁) ↔
      Optimization.IsQPKKT M (-(M *ᵥ freeVelocity M Δt v₀ U))
        (-(Δt • mappedNormalMatrix sys τ (poseNormalize q₀)))
        (fun l ↦ sys.pairSmoothSDF τ l (poseNormalize q₀)) (velEquiv v₁) lam₁ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hstat : M *ᵥ (velEquiv v₁ - velEquiv v₀) =
        Δt • (U + (mappedNormalMatrix sys τ (poseNormalize q₀))ᵀ *ᵥ lam₁) ↔
      -(M *ᵥ freeVelocity M Δt v₀ U) + M *ᵥ velEquiv v₁ -
        (Δt • mappedNormalMatrix sys τ (poseNormalize q₀))ᵀ *ᵥ lam₁ = 0 := by
    have hMf : M *ᵥ freeVelocity M Δt v₀ U = M *ᵥ velEquiv v₀ + Δt • U := by
      rw [freeVelocity_def, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    rw [hMf, Matrix.mulVec_sub, Matrix.transpose_smul, Matrix.smul_mulVec]
    constructor
    · intro h
      have h' : M *ᵥ velEquiv v₁ - M *ᵥ velEquiv v₀ =
          Δt • U + Δt • ((mappedNormalMatrix sys τ (poseNormalize q₀))ᵀ *ᵥ lam₁) := by
        simpa [smul_add] using h
      ext i
      have hi := congrFun h' i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
        Pi.zero_apply] at hi ⊢
      linarith
    · intro h
      rw [smul_add]
      ext i
      have hi := congrFun h i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
        Pi.zero_apply] at hi ⊢
      linarith
  rw [Optimization.isQPKKT_neg_iff, Complementarity.isNCPSolution_iff]
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨hv, hlam, hgap, hcomp⟩
    exact ⟨hgap, hlam, hcomp, hstat.mp hv⟩
  · rintro ⟨hgap, hlam, hcomp, hst⟩
    exact ⟨hstat.mpr hst, hlam, hgap, hcomp⟩

/-- Equivalence of Moreau's time-stepping `\eqref{ts}` with optimality of a convex QP
(`main.tex:478, 510`). -/
theorem isDiscreteContactStep_vel_comp_iff_isQPPrimalOpt {sys : AssemblySystem}
    {M : Matrix (Fin 6) (Fin 6) ℝ} (hM : M.PosDef) (τ Δt : ℝ) (q₀ : Pose) (v₀ : Velocity)
    (U : Fin 6 → ℝ) (v₁ : Velocity) :
    (∃ lam₁ : Fin sys.nPairs → ℝ,
      M *ᵥ (velEquiv v₁ - velEquiv v₀) =
        Δt • (U + (mappedNormalMatrix sys τ (poseNormalize q₀))ᵀ *ᵥ lam₁) ∧
      Complementarity.IsNCPSolution
        (fun _ l ↦ sys.pairSmoothSDF τ l (poseNormalize q₀) +
          Δt * (mappedNormalMatrix sys τ (poseNormalize q₀) *ᵥ velEquiv v₁) l)
        lam₁) ↔
      Optimization.IsQPPrimalOpt M (-(M *ᵥ freeVelocity M Δt v₀ U))
        (-(Δt • mappedNormalMatrix sys τ (poseNormalize q₀)))
        (fun l ↦ sys.pairSmoothSDF τ l (poseNormalize q₀)) (velEquiv v₁) := by
  rw [Optimization.isQPPrimalOpt_iff_exists_isQPKKT hM.posSemidef]
  exact exists_congr fun lam₁ ↦ isDiscreteContactStep_vel_comp_iff_isQPKKT hM τ Δt q₀ v₀ U v₁ lam₁

/-- Delassus compliance matrix `W = Δt² N M⁻¹ Nᵀ` (`main.tex:478, 496`). -/
@[expose] noncomputable def delassusMatrix (sys : AssemblySystem) (M : Matrix (Fin 6) (Fin 6) ℝ)
    (τ Δt : ℝ) (q₀ : Pose) : Matrix (Fin sys.nPairs) (Fin sys.nPairs) ℝ :=
  Δt ^ 2 • (mappedNormalMatrix sys τ (poseNormalize q₀) * M⁻¹ *
    (mappedNormalMatrix sys τ (poseNormalize q₀))ᵀ)

lemma delassusMatrix_def (sys : AssemblySystem) (M : Matrix (Fin 6) (Fin 6) ℝ) (τ Δt : ℝ)
    (q₀ : Pose) :
    delassusMatrix sys M τ Δt q₀ =
      Δt ^ 2 • (mappedNormalMatrix sys τ (poseNormalize q₀) * M⁻¹ *
        (mappedNormalMatrix sys τ (poseNormalize q₀))ᵀ) := rfl

/-- Free-velocity gap vector `Φ_τ(q̃₀) + Δt N(q̃₀) v_free`. -/
@[expose] noncomputable def freeVelocityGap (sys : AssemblySystem) (M : Matrix (Fin 6) (Fin 6) ℝ)
    (τ Δt : ℝ) (q₀ : Pose) (v₀ : Velocity) (U : Fin 6 → ℝ) : Fin sys.nPairs → ℝ :=
  (fun l ↦ sys.pairSmoothSDF τ l (poseNormalize q₀)) +
    Δt • (mappedNormalMatrix sys τ (poseNormalize q₀) *ᵥ freeVelocity M Δt v₀ U)

lemma freeVelocityGap_def (sys : AssemblySystem) (M : Matrix (Fin 6) (Fin 6) ℝ) (τ Δt : ℝ)
    (q₀ : Pose) (v₀ : Velocity) (U : Fin 6 → ℝ) :
    freeVelocityGap sys M τ Δt q₀ v₀ U =
      (fun l ↦ sys.pairSmoothSDF τ l (poseNormalize q₀)) +
        Δt • (mappedNormalMatrix sys τ (poseNormalize q₀) *ᵥ freeVelocity M Δt v₀ U) := rfl

/-- Dual Delassus LCP characterization of Moreau's contact resolution
`\eqref{ts2}`–`\eqref{ts3}`. -/
theorem isDiscreteContactStep_vel_comp_iff_isLCPSolution {sys : AssemblySystem}
    {M : Matrix (Fin 6) (Fin 6) ℝ} (hM : M.PosDef) (τ Δt : ℝ) (q₀ : Pose) (v₀ : Velocity)
    (U : Fin 6 → ℝ) (v₁ : Velocity) (lam₁ : Fin sys.nPairs → ℝ) :
    (M *ᵥ (velEquiv v₁ - velEquiv v₀) =
        Δt • (U + (mappedNormalMatrix sys τ (poseNormalize q₀))ᵀ *ᵥ lam₁) ∧
      Complementarity.IsNCPSolution
        (fun _ l ↦ sys.pairSmoothSDF τ l (poseNormalize q₀) +
          Δt * (mappedNormalMatrix sys τ (poseNormalize q₀) *ᵥ velEquiv v₁) l)
        lam₁) ↔
      (velEquiv v₁ = freeVelocity M Δt v₀ U +
          Δt • (M⁻¹ *ᵥ ((mappedNormalMatrix sys τ (poseNormalize q₀))ᵀ *ᵥ lam₁)) ∧
        Complementarity.IsLCPSolution (delassusMatrix sys M τ Δt q₀)
          (freeVelocityGap sys M τ Δt q₀ v₀ U) lam₁) := by
  have hunit : IsUnit M := hM.isUnit
  have hvel_eq : M *ᵥ (velEquiv v₁ - velEquiv v₀) =
        Δt • (U + (mappedNormalMatrix sys τ (poseNormalize q₀))ᵀ *ᵥ lam₁) ↔
      velEquiv v₁ = freeVelocity M Δt v₀ U +
        Δt • (M⁻¹ *ᵥ ((mappedNormalMatrix sys τ (poseNormalize q₀))ᵀ *ᵥ lam₁)) := by
    rw [vel_step_iff_eq_inv_mulVec hunit, freeVelocity_def, Matrix.mulVec_add, smul_add, add_assoc]
  constructor
  · rintro ⟨hv, hcomp⟩
    have hv' := hvel_eq.mp hv
    refine ⟨hv', ?_⟩
    rw [Complementarity.isLCPSolution_iff]
    rw [Complementarity.isNCPSolution_iff] at hcomp
    have hgap : (delassusMatrix sys M τ Δt q₀ *ᵥ lam₁ + freeVelocityGap sys M τ Δt q₀ v₀ U) =
        fun l ↦ sys.pairSmoothSDF τ l (poseNormalize q₀) +
          Δt * (mappedNormalMatrix sys τ (poseNormalize q₀) *ᵥ velEquiv v₁) l := by
      ext l
      rw [Pi.add_apply, delassusMatrix_def, freeVelocityGap_def, hv', Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hgap]
    exact ⟨hcomp.1, hcomp.2.1, hcomp.2.2⟩
  · rintro ⟨hv', hlcp⟩
    refine ⟨hvel_eq.mpr hv', ?_⟩
    rw [Complementarity.isLCPSolution_iff] at hlcp
    rw [Complementarity.isNCPSolution_iff]
    have hgap : (delassusMatrix sys M τ Δt q₀ *ᵥ lam₁ + freeVelocityGap sys M τ Δt q₀ v₀ U) =
        fun l ↦ sys.pairSmoothSDF τ l (poseNormalize q₀) +
          Δt * (mappedNormalMatrix sys τ (poseNormalize q₀) *ᵥ velEquiv v₁) l := by
      ext l
      rw [Pi.add_apply, delassusMatrix_def, freeVelocityGap_def, hv', Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hgap] at hlcp
    exact ⟨hlcp.1, hlcp.2.1, hlcp.2.2⟩

end DiscreteTime

/-! ### 4. Scholtes Smoothing & Relaxation, and Smooth Dynamics Maps (`H_{σ,τ}`, `G_{σ,τ}`) -/

section ScholtesDynamics

/-- Complementarity relaxation mode (`main.tex:498–514`): Scholtes smoothing (`a_l b_l = σ`) or
Scholtes relaxation (`a_l b_l ≤ σ`). -/
inductive ComplementarityMode : Type
  | smoothing
  | relaxation
  deriving DecidableEq

/-- Contact-step gap vector `a_l = Φ_τ^{(l)}(q̃₀) + Δt (ñ_τ^{(l)}(q̃₀) · v₁)`
(`main.tex:485, 500`). -/
@[expose] noncomputable def discreteContactGap (sys : AssemblySystem) (τ Δt : ℝ)
    (q₀ : Pose) (v₁ : Velocity) (l : Fin sys.nPairs) : ℝ :=
  sys.pairSmoothSDF τ l (poseNormalize q₀) +
    Δt * (mappedNormalMatrix sys τ (poseNormalize q₀) *ᵥ velEquiv v₁) l

lemma discreteContactGap_def (sys : AssemblySystem) (τ Δt : ℝ) (q₀ : Pose) (v₁ : Velocity)
    (l : Fin sys.nPairs) :
    discreteContactGap sys τ Δt q₀ v₁ l =
      sys.pairSmoothSDF τ l (poseNormalize q₀) +
        Δt * (mappedNormalMatrix sys τ (poseNormalize q₀) *ᵥ velEquiv v₁) l := rfl

/-- Step MPEC framing connecting `discreteContactGap` and `lam₁` to
`Complementarity.MPEC.scholtesNLP` (`main.tex:506–509`). -/
@[expose] noncomputable def stepContactMPEC (sys : AssemblySystem) (τ Δt : ℝ) (q₀ : Pose) :
    Complementarity.MPEC (Velocity × (Fin sys.nPairs → ℝ)) (Fin sys.nPairs) where
  obj _ := 0
  compG l y := discreteContactGap sys τ Δt q₀ y.1 l
  compH l y := y.2 l

theorem isFeasible_stepContactMPEC_scholtesNLP_iff (sys : AssemblySystem) (τ Δt σ : ℝ)
    (q₀ : Pose) (v₁ : Velocity) (lam₁ : Fin sys.nPairs → ℝ) :
    ((stepContactMPEC sys τ Δt q₀).scholtesNLP σ).IsFeasible (v₁, lam₁) ↔
      ∀ l, 0 ≤ discreteContactGap sys τ Δt q₀ v₁ l ∧ 0 ≤ lam₁ l ∧
        discreteContactGap sys τ Δt q₀ v₁ l * lam₁ l ≤ σ :=
  Complementarity.MPEC.isFeasible_scholtesNLP_iff _ σ (v₁, lam₁)

/-- Equality residual map `H_{σ,τ}(x_k, x_{k+1}, U_k, λ_k) ∈ ℝ^{13}` (plus `|Π|` complementarity
products `a_l b_l - σ` in smoothing mode) (`main.tex:512`). -/
@[expose] noncomputable def contactDynEqMap (sys : AssemblySystem) (M : Matrix (Fin 6) (Fin 6) ℝ)
    (mode : ComplementarityMode) (σ τ Δt : ℝ) (x₀ x₁ : RigidPhase) (U : Fin 6 → ℝ)
    (lam : Fin sys.nPairs → ℝ) :
    Fin 7 ⊕ Fin 6 ⊕ Fin sys.nPairs → ℝ :=
  Sum.elim
    (poseEquiv x₁.1 - (poseEquiv x₀.1 + Δt • (kinematicMap x₁.1 *ᵥ velEquiv x₁.2)))
    (Sum.elim
      (M *ᵥ (velEquiv x₁.2 - velEquiv x₀.2) -
        Δt • (U + (mappedNormalMatrix sys τ (poseNormalize x₀.1))ᵀ *ᵥ lam))
      (fun l ↦ match mode with
        | .smoothing => discreteContactGap sys τ Δt x₀.1 x₁.2 l * lam l - σ
        | .relaxation => 0))

lemma contactDynEqMap_def (sys : AssemblySystem) (M : Matrix (Fin 6) (Fin 6) ℝ)
    (mode : ComplementarityMode) (σ τ Δt : ℝ) (x₀ x₁ : RigidPhase) (U : Fin 6 → ℝ)
    (lam : Fin sys.nPairs → ℝ) :
    contactDynEqMap sys M mode σ τ Δt x₀ x₁ U lam =
      Sum.elim
        (poseEquiv x₁.1 - (poseEquiv x₀.1 + Δt • (kinematicMap x₁.1 *ᵥ velEquiv x₁.2)))
        (Sum.elim
          (M *ᵥ (velEquiv x₁.2 - velEquiv x₀.2) -
            Δt • (U + (mappedNormalMatrix sys τ (poseNormalize x₀.1))ᵀ *ᵥ lam))
          (fun l ↦ match mode with
            | .smoothing => discreteContactGap sys τ Δt x₀.1 x₁.2 l * lam l - σ
            | .relaxation => 0)) := by
  cases mode <;> rfl

@[simp, grind =] lemma contactDynEqMap_inl (sys : AssemblySystem) (M : Matrix (Fin 6) (Fin 6) ℝ)
    (mode : ComplementarityMode) (σ τ Δt : ℝ) (x₀ x₁ : RigidPhase) (U : Fin 6 → ℝ)
    (lam : Fin sys.nPairs → ℝ) (i : Fin 7) :
    contactDynEqMap sys M mode σ τ Δt x₀ x₁ U lam (Sum.inl i) =
      (poseEquiv x₁.1 - (poseEquiv x₀.1 + Δt • (kinematicMap x₁.1 *ᵥ velEquiv x₁.2))) i := rfl

@[simp, grind =] lemma contactDynEqMap_inr_inl (sys : AssemblySystem)
    (M : Matrix (Fin 6) (Fin 6) ℝ) (mode : ComplementarityMode) (σ τ Δt : ℝ)
    (x₀ x₁ : RigidPhase) (U : Fin 6 → ℝ) (lam : Fin sys.nPairs → ℝ) (j : Fin 6) :
    contactDynEqMap sys M mode σ τ Δt x₀ x₁ U lam (Sum.inr (Sum.inl j)) =
      (M *ᵥ (velEquiv x₁.2 - velEquiv x₀.2) -
        Δt • (U + (mappedNormalMatrix sys τ (poseNormalize x₀.1))ᵀ *ᵥ lam)) j := rfl

@[simp, grind =] lemma contactDynEqMap_inr_inr (sys : AssemblySystem)
    (M : Matrix (Fin 6) (Fin 6) ℝ) (mode : ComplementarityMode) (σ τ Δt : ℝ)
    (x₀ x₁ : RigidPhase) (U : Fin 6 → ℝ) (lam : Fin sys.nPairs → ℝ) (l : Fin sys.nPairs) :
    contactDynEqMap sys M mode σ τ Δt x₀ x₁ U lam (Sum.inr (Sum.inr l)) =
      match mode with
      | .smoothing => discreteContactGap sys τ Δt x₀.1 x₁.2 l * lam l - σ
      | .relaxation => 0 := rfl

/-- Inequality residual map `G_{σ,τ}(x_k, x_{k+1}, U_k, λ_k) ≤ 0` (`main.tex:513`):
`-a_l ≤ 0`, `-λ_l ≤ 0`, and in relaxation mode `a_l λ_l - σ ≤ 0`. -/
@[expose] noncomputable def contactDynIneqMap (sys : AssemblySystem) (mode : ComplementarityMode)
    (σ τ Δt : ℝ) (x₀ x₁ : RigidPhase) (lam : Fin sys.nPairs → ℝ) :
    Fin sys.nPairs ⊕ Fin sys.nPairs ⊕ Fin sys.nPairs → ℝ :=
  Sum.elim (fun l ↦ -discreteContactGap sys τ Δt x₀.1 x₁.2 l)
    (Sum.elim (fun l ↦ -lam l)
      (fun l ↦ match mode with
        | .smoothing => 0
        | .relaxation => discreteContactGap sys τ Δt x₀.1 x₁.2 l * lam l - σ))

lemma contactDynIneqMap_def (sys : AssemblySystem) (mode : ComplementarityMode)
    (σ τ Δt : ℝ) (x₀ x₁ : RigidPhase) (lam : Fin sys.nPairs → ℝ) :
    contactDynIneqMap sys mode σ τ Δt x₀ x₁ lam =
      Sum.elim (fun l ↦ -discreteContactGap sys τ Δt x₀.1 x₁.2 l)
        (Sum.elim (fun l ↦ -lam l)
          (fun l ↦ match mode with
            | .smoothing => 0
            | .relaxation => discreteContactGap sys τ Δt x₀.1 x₁.2 l * lam l - σ)) := by
  cases mode <;> rfl

@[simp, grind =] lemma contactDynIneqMap_inl (sys : AssemblySystem) (mode : ComplementarityMode)
    (σ τ Δt : ℝ) (x₀ x₁ : RigidPhase) (lam : Fin sys.nPairs → ℝ) (l : Fin sys.nPairs) :
    contactDynIneqMap sys mode σ τ Δt x₀ x₁ lam (Sum.inl l) =
      -discreteContactGap sys τ Δt x₀.1 x₁.2 l := rfl

@[simp, grind =] lemma contactDynIneqMap_inr_inl (sys : AssemblySystem)
    (mode : ComplementarityMode) (σ τ Δt : ℝ) (x₀ x₁ : RigidPhase)
    (lam : Fin sys.nPairs → ℝ) (l : Fin sys.nPairs) :
    contactDynIneqMap sys mode σ τ Δt x₀ x₁ lam (Sum.inr (Sum.inl l)) = -lam l := rfl

@[simp, grind =] lemma contactDynIneqMap_inr_inr (sys : AssemblySystem)
    (mode : ComplementarityMode) (σ τ Δt : ℝ) (x₀ x₁ : RigidPhase)
    (lam : Fin sys.nPairs → ℝ) (l : Fin sys.nPairs) :
    contactDynIneqMap sys mode σ τ Δt x₀ x₁ lam (Sum.inr (Sum.inr l)) =
      match mode with
      | .smoothing => 0
      | .relaxation => discreteContactGap sys τ Δt x₀.1 x₁.2 l * lam l - σ := rfl

theorem contactDynEq_and_ineq_zero_iff_isDiscreteContactStep (sys : AssemblySystem)
    (M : Matrix (Fin 6) (Fin 6) ℝ) (mode : ComplementarityMode) (τ Δt : ℝ)
    (x₀ x₁ : RigidPhase) (U : Fin 6 → ℝ) (lam : Fin sys.nPairs → ℝ) :
    (contactDynEqMap sys M mode 0 τ Δt x₀ x₁ U lam = 0 ∧
      ∀ r, contactDynIneqMap sys mode 0 τ Δt x₀ x₁ lam r ≤ 0) ↔
      IsDiscreteContactStep sys M τ Δt x₀.1 x₀.2 U x₁.1 x₁.2 lam := by
  have heq_iff : contactDynEqMap sys M mode 0 τ Δt x₀ x₁ U lam = 0 ↔
      (poseEquiv x₁.1 = poseEquiv x₀.1 + Δt • (kinematicMap x₁.1 *ᵥ velEquiv x₁.2)) ∧
      (M *ᵥ (velEquiv x₁.2 - velEquiv x₀.2) =
        Δt • (U + (mappedNormalMatrix sys τ (poseNormalize x₀.1))ᵀ *ᵥ lam)) ∧
      (mode = .smoothing → ∀ l, discreteContactGap sys τ Δt x₀.1 x₁.2 l * lam l = 0) := by
    rw [funext_iff]
    simp only [contactDynEqMap, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
    cases mode <;> simp [sub_eq_zero, funext_iff]
  have hineq_iff : (∀ r, contactDynIneqMap sys mode 0 τ Δt x₀ x₁ lam r ≤ 0) ↔
      (∀ l, 0 ≤ discreteContactGap sys τ Δt x₀.1 x₁.2 l) ∧
      (∀ l, 0 ≤ lam l) ∧
      (mode = .relaxation → ∀ l, discreteContactGap sys τ Δt x₀.1 x₁.2 l * lam l ≤ 0) := by
    simp only [contactDynIneqMap, Sum.forall, Sum.elim_inl, Sum.elim_inr, neg_nonpos, sub_zero]
    cases mode <;> simp
  rw [heq_iff, hineq_iff]
  constructor
  · rintro ⟨⟨hp, hv, hs⟩, hg, hl, hr⟩
    refine ⟨hp, hv, ?_⟩
    rw [Complementarity.isNCPSolution_iff]
    refine ⟨hl, hg, fun l ↦ ?_⟩
    rw [mul_comm, ← discreteContactGap_def]
    cases mode
    · exact hs rfl l
    · exact le_antisymm (hr rfl l) (mul_nonneg (hg l) (hl l))
  · intro hstep
    have hc := (Complementarity.isNCPSolution_iff).mp hstep.comp
    refine ⟨⟨hstep.pose_step, hstep.vel_step, fun _ l ↦ ?_⟩, hc.2.1, hc.1, fun _ l ↦ ?_⟩
    · rw [mul_comm]; exact hc.2.2 l
    · rw [mul_comm]; exact le_of_eq (hc.2.2 l)

private lemma contDiff_phaseFstPose {k : ℕ∞ω} :
    ContDiff ℝ k (fun x : Fin 13 → ℝ ↦ poseEquiv (phaseEquiv.symm x).1) := by
  rw [contDiff_pi]
  intro i
  have h : (fun x : Fin 13 → ℝ ↦ poseEquiv (phaseEquiv.symm x).1 i) =
      fun x ↦ x (Fin.castAdd 6 i) := by
    ext x
    simp only [phaseEquiv_symm_fst, poseEquiv.apply_symm_apply]
  rw [h]
  exact contDiff_apply ℝ (fun _ : Fin 13 ↦ ℝ) (Fin.castAdd 6 i)

private lemma contDiff_phaseSndVel {k : ℕ∞ω} :
    ContDiff ℝ k (fun x : Fin 13 → ℝ ↦ velEquiv (phaseEquiv.symm x).2) := by
  rw [contDiff_pi]
  intro j
  have h : (fun x : Fin 13 → ℝ ↦ velEquiv (phaseEquiv.symm x).2 j) =
      fun x ↦ x (Fin.natAdd 7 j) := by
    ext x
    simp only [phaseEquiv_symm_snd, velEquiv.apply_symm_apply]
  rw [h]
  exact contDiff_apply ℝ (fun _ : Fin 13 ↦ ℝ) (Fin.natAdd 7 j)

private lemma contDiffOn_poseNormalize_comp {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {k : ℕ∞ω} {f : Q → Fin 13 → ℝ} (hf : ContDiff ℝ k f) :
    ContDiffOn ℝ k (fun z : Q ↦ poseEquiv (poseNormalize (phaseEquiv.symm (f z)).1))
      {z : Q | (phaseEquiv.symm (f z)).1.2 ≠ 0} := by
  have hg : ContDiff ℝ k (fun z : Q ↦ poseEquiv (phaseEquiv.symm (f z)).1) :=
    (contDiff_phaseFstPose (k := k)).comp hf
  have hcomp := (contDiffOn_poseNormalize (k := k)).comp hg.contDiffOn
    (s := {z : Q | (phaseEquiv.symm (f z)).1.2 ≠ 0}) fun z hz ↦ by
      simpa only [Set.mem_ofPred_eq, poseEquiv.symm_apply_apply] using hz
  simpa only [Function.comp_def, poseEquiv.symm_apply_apply] using hcomp

private lemma contDiffOn_pairSmoothSDF_comp {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {sys : AssemblySystem} (hsys : sys.IsRegular)
    {τ : ℝ} (hτ : 0 < τ) (l : Fin sys.nPairs) {k : ℕ∞ω}
    {f : Q → Fin 13 → ℝ} (hf : ContDiff ℝ k f) :
    ContDiffOn ℝ k (fun z : Q ↦
      sys.pairSmoothSDF τ l (poseNormalize (phaseEquiv.symm (f z)).1))
      {z : Q | (phaseEquiv.symm (f z)).1.2 ≠ 0} := by
  have hq0_norm := contDiffOn_poseNormalize_comp (k := k) hf
  have hs : ContDiff ℝ k (fun q : Fin 7 → ℝ ↦
      smoothSDF (sys.actuated (sys.pairs l).1) (sys.env (sys.pairs l).2) τ (poseEquiv.symm q)) :=
    (contDiff_smoothSDF (hsys.1 (sys.pairs l).1) (hsys.2 (sys.pairs l).2) hτ).of_le le_top
  have hcomp := hs.comp_contDiffOn hq0_norm
  have heq : (fun z : Q ↦
      sys.pairSmoothSDF τ l (poseNormalize (phaseEquiv.symm (f z)).1)) =
      (fun q : Fin 7 → ℝ ↦
        smoothSDF (sys.actuated (sys.pairs l).1) (sys.env (sys.pairs l).2) τ
          (poseEquiv.symm q)) ∘
        fun z : Q ↦ poseEquiv (poseNormalize (phaseEquiv.symm (f z)).1) := by
    ext z
    simp only [Function.comp_apply, AssemblySystem.pairSmoothSDF_def, poseEquiv.symm_apply_apply]
  rw [heq]
  exact hcomp

private lemma contDiffOn_mappedContactNormal_comp {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {sys : AssemblySystem} (hsys : sys.IsRegular)
    {τ : ℝ} (hτ : 0 < τ) (l : Fin sys.nPairs) {k : ℕ∞ω}
    {f : Q → Fin 13 → ℝ} (hf : ContDiff ℝ k f) :
    ContDiffOn ℝ k (fun z : Q ↦
      mappedContactNormal (sys.actuated (sys.pairs l).1) (sys.env (sys.pairs l).2) τ
        (poseNormalize (phaseEquiv.symm (f z)).1))
      {z : Q | (phaseEquiv.symm (f z)).1.2 ≠ 0} := by
  have hq0_norm := contDiffOn_poseNormalize_comp (k := k) hf
  have hcomp := (contDiff_mappedContactNormal (hsys.1 (sys.pairs l).1)
    (hsys.2 (sys.pairs l).2) hτ (k := k)).comp_contDiffOn hq0_norm
  have heq : (fun z : Q ↦
      mappedContactNormal (sys.actuated (sys.pairs l).1) (sys.env (sys.pairs l).2) τ
        (poseNormalize (phaseEquiv.symm (f z)).1)) =
      (fun q : Fin 7 → ℝ ↦
        mappedContactNormal (sys.actuated (sys.pairs l).1) (sys.env (sys.pairs l).2) τ
          (poseEquiv.symm q)) ∘
        fun z : Q ↦ poseEquiv (poseNormalize (phaseEquiv.symm (f z)).1) := by
    ext z
    simp only [Function.comp_apply, poseEquiv.symm_apply_apply]
  rw [heq]
  exact hcomp

theorem contDiffOn_discreteContactGap {sys : AssemblySystem} (hsys : sys.IsRegular)
    {τ : ℝ} (hτ : 0 < τ) (Δt : ℝ) (l : Fin sys.nPairs) {k : ℕ∞ω} :
    ContDiffOn ℝ k (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) ↦
      discreteContactGap sys τ Δt (phaseEquiv.symm z.1).1 (phaseEquiv.symm z.2).2 l)
      {z | (phaseEquiv.symm z.1).1.2 ≠ 0} := by
  have hsdf := contDiffOn_pairSmoothSDF_comp hsys hτ l (k := k)
    (f := fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) ↦ z.1) contDiff_fst
  have hn := contDiffOn_mappedContactNormal_comp hsys hτ l (k := k)
    (f := fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) ↦ z.1) contDiff_fst
  have hv1 : ContDiff ℝ k (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) ↦
      velEquiv (phaseEquiv.symm z.2).2) :=
    (contDiff_phaseSndVel (k := k)).comp contDiff_snd
  have hdot : ContDiffOn ℝ k (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) ↦
      (mappedNormalMatrix sys τ (poseNormalize (phaseEquiv.symm z.1).1) *ᵥ
        velEquiv (phaseEquiv.symm z.2).2) l)
      {z | (phaseEquiv.symm z.1).1.2 ≠ 0} := by
    have heq : (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) ↦
        (mappedNormalMatrix sys τ (poseNormalize (phaseEquiv.symm z.1).1) *ᵥ
          velEquiv (phaseEquiv.symm z.2).2) l) =
        fun z ↦ ∑ j : Fin 6,
          mappedContactNormal (sys.actuated (sys.pairs l).1) (sys.env (sys.pairs l).2) τ
            (poseNormalize (phaseEquiv.symm z.1).1) j *
            velEquiv (phaseEquiv.symm z.2).2 j := by
      ext z
      simp [mappedNormalMatrix_mulVec_apply, dotProduct]
    rw [heq]
    exact ContDiffOn.sum fun j _ ↦ ((contDiffOn_pi.mp hn) j).mul ((contDiff_pi.mp hv1) j).contDiffOn
  have hmain : ContDiffOn ℝ k (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) ↦
      sys.pairSmoothSDF τ l (poseNormalize (phaseEquiv.symm z.1).1) +
        Δt * (mappedNormalMatrix sys τ (poseNormalize (phaseEquiv.symm z.1).1) *ᵥ
          velEquiv (phaseEquiv.symm z.2).2) l)
      {z | (phaseEquiv.symm z.1).1.2 ≠ 0} :=
    hsdf.add (contDiffOn_const.mul hdot)
  have heq : (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) ↦
      discreteContactGap sys τ Δt (phaseEquiv.symm z.1).1 (phaseEquiv.symm z.2).2 l) =
      fun z ↦ sys.pairSmoothSDF τ l (poseNormalize (phaseEquiv.symm z.1).1) +
        Δt * (mappedNormalMatrix sys τ (poseNormalize (phaseEquiv.symm z.1).1) *ᵥ
          velEquiv (phaseEquiv.symm z.2).2) l := by
    ext z; exact discreteContactGap_def sys τ Δt _ _ l
  rw [heq]
  exact hmain

private lemma contDiff_kinematicStep {k : ℕ∞ω} (nPairs : ℕ) (Δt : ℝ) (i : Fin 7) :
    ContDiff ℝ k (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin 6 → ℝ) × (Fin nPairs → ℝ) ↦
      (poseEquiv (phaseEquiv.symm z.2.1).1 - (poseEquiv (phaseEquiv.symm z.1).1 +
        Δt • (kinematicMap (phaseEquiv.symm z.2.1).1 *ᵥ
          velEquiv (phaseEquiv.symm z.2.1).2))) i) := by
  have hx0_pose : ContDiff ℝ k (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin 6 → ℝ) ×
      (Fin nPairs → ℝ) ↦ poseEquiv (phaseEquiv.symm z.1).1) :=
    (contDiff_phaseFstPose (k := k)).comp contDiff_fst
  have hx1_pose : ContDiff ℝ k (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin 6 → ℝ) ×
      (Fin nPairs → ℝ) ↦ poseEquiv (phaseEquiv.symm z.2.1).1) :=
    (contDiff_phaseFstPose (k := k)).comp (contDiff_fst.comp contDiff_snd)
  have hx1_vel : ContDiff ℝ k (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin 6 → ℝ) ×
      (Fin nPairs → ℝ) ↦ velEquiv (phaseEquiv.symm z.2.1).2) :=
    (contDiff_phaseSndVel (k := k)).comp (contDiff_fst.comp contDiff_snd)
  have hQ : ContDiff ℝ k (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin 6 → ℝ) ×
      (Fin nPairs → ℝ) ↦ (kinematicMap (phaseEquiv.symm z.2.1).1 *ᵥ
        velEquiv (phaseEquiv.symm z.2.1).2) i) := by
    have hsum : (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin 6 → ℝ) × (Fin nPairs → ℝ) ↦
        (kinematicMap (phaseEquiv.symm z.2.1).1 *ᵥ velEquiv (phaseEquiv.symm z.2.1).2) i) =
        fun z ↦ ∑ j : Fin 6,
          kinematicMap (poseEquiv.symm (poseEquiv (phaseEquiv.symm z.2.1).1)) i j *
            velEquiv (phaseEquiv.symm z.2.1).2 j := by
      ext z; simp [Matrix.mulVec, dotProduct]
    rw [hsum]
    refine ContDiff.sum fun j _ ↦ ContDiff.mul ?_ ((contDiff_pi.mp hx1_vel) j)
    have hQk := contDiff_kinematicMap (k := k).comp hx1_pose
    exact (contDiff_pi.mp ((contDiff_pi.mp hQk) i)) j
  have hmain : ContDiff ℝ k (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin 6 → ℝ) ×
      (Fin nPairs → ℝ) ↦ poseEquiv (phaseEquiv.symm z.2.1).1 i -
        (poseEquiv (phaseEquiv.symm z.1).1 i +
          Δt * (kinematicMap (phaseEquiv.symm z.2.1).1 *ᵥ
            velEquiv (phaseEquiv.symm z.2.1).2) i)) :=
    ((contDiff_pi.mp hx1_pose) i).sub
      (((contDiff_pi.mp hx0_pose) i).add (contDiff_const.mul hQ))
  have heq : (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin 6 → ℝ) × (Fin nPairs → ℝ) ↦
      (poseEquiv (phaseEquiv.symm z.2.1).1 - (poseEquiv (phaseEquiv.symm z.1).1 +
        Δt • (kinematicMap (phaseEquiv.symm z.2.1).1 *ᵥ
          velEquiv (phaseEquiv.symm z.2.1).2))) i) =
      fun z ↦ poseEquiv (phaseEquiv.symm z.2.1).1 i -
        (poseEquiv (phaseEquiv.symm z.1).1 i +
          Δt * (kinematicMap (phaseEquiv.symm z.2.1).1 *ᵥ
            velEquiv (phaseEquiv.symm z.2.1).2) i) := by
    ext z; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact hmain

private lemma contDiffOn_velStep {sys : AssemblySystem} (hsys : sys.IsRegular)
    (M : Matrix (Fin 6) (Fin 6) ℝ) {τ : ℝ} (hτ : 0 < τ) (Δt : ℝ) {k : ℕ∞ω} (j : Fin 6) :
    ContDiffOn ℝ k (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin 6 → ℝ) × (Fin sys.nPairs → ℝ) ↦
      (M *ᵥ (velEquiv (phaseEquiv.symm z.2.1).2 - velEquiv (phaseEquiv.symm z.1).2) -
        Δt • (z.2.2.1 + (mappedNormalMatrix sys τ
          (poseNormalize (phaseEquiv.symm z.1).1))ᵀ *ᵥ z.2.2.2)) j)
      {z | (phaseEquiv.symm z.1).1.2 ≠ 0} := by
  have hx0_vel : ContDiff ℝ k (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin 6 → ℝ) ×
      (Fin sys.nPairs → ℝ) ↦ velEquiv (phaseEquiv.symm z.1).2) :=
    (contDiff_phaseSndVel (k := k)).comp contDiff_fst
  have hx1_vel : ContDiff ℝ k (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin 6 → ℝ) ×
      (Fin sys.nPairs → ℝ) ↦ velEquiv (phaseEquiv.symm z.2.1).2) :=
    (contDiff_phaseSndVel (k := k)).comp (contDiff_fst.comp contDiff_snd)
  have hMmul : ContDiff ℝ k (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin 6 → ℝ) ×
      (Fin sys.nPairs → ℝ) ↦ (M *ᵥ (velEquiv (phaseEquiv.symm z.2.1).2 -
        velEquiv (phaseEquiv.symm z.1).2)) j) := by
    have heq : (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin 6 → ℝ) × (Fin sys.nPairs → ℝ) ↦
        (M *ᵥ (velEquiv (phaseEquiv.symm z.2.1).2 -
          velEquiv (phaseEquiv.symm z.1).2)) j) =
        fun z ↦ ∑ c : Fin 6, M j c * (velEquiv (phaseEquiv.symm z.2.1).2 c -
          velEquiv (phaseEquiv.symm z.1).2 c) := by
      ext z; simp [Matrix.mulVec, dotProduct]
    rw [heq]
    exact ContDiff.sum fun c _ ↦ contDiff_const.mul
      (((contDiff_pi.mp hx1_vel) c).sub ((contDiff_pi.mp hx0_vel) c))
  have hU : ContDiff ℝ k (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin 6 → ℝ) ×
      (Fin sys.nPairs → ℝ) ↦ z.2.2.1 j) :=
    (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) j).comp
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have hN : ContDiffOn ℝ k (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin 6 → ℝ) ×
      (Fin sys.nPairs → ℝ) ↦ ((mappedNormalMatrix sys τ
        (poseNormalize (phaseEquiv.symm z.1).1))ᵀ *ᵥ z.2.2.2) j)
      {z | (phaseEquiv.symm z.1).1.2 ≠ 0} := by
    have heq : (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin 6 → ℝ) × (Fin sys.nPairs → ℝ) ↦
        ((mappedNormalMatrix sys τ (poseNormalize (phaseEquiv.symm z.1).1))ᵀ *ᵥ z.2.2.2) j) =
        fun z ↦ ∑ l : Fin sys.nPairs,
          mappedContactNormal (sys.actuated (sys.pairs l).1) (sys.env (sys.pairs l).2) τ
            (poseNormalize (phaseEquiv.symm z.1).1) j * z.2.2.2 l := by
      ext z; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [heq]
    refine ContDiffOn.sum fun l _ ↦ ?_
    have hn := contDiffOn_mappedContactNormal_comp hsys hτ l (k := k)
      (f := fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin 6 → ℝ) × (Fin sys.nPairs → ℝ) ↦ z.1)
      contDiff_fst
    exact ((contDiffOn_pi.mp hn) j).mul
      ((contDiff_apply ℝ (fun _ : Fin sys.nPairs ↦ ℝ) l).comp
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
  have hmain : ContDiffOn ℝ k (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin 6 → ℝ) ×
      (Fin sys.nPairs → ℝ) ↦
      (M *ᵥ (velEquiv (phaseEquiv.symm z.2.1).2 - velEquiv (phaseEquiv.symm z.1).2)) j -
        Δt * (z.2.2.1 j + ((mappedNormalMatrix sys τ
          (poseNormalize (phaseEquiv.symm z.1).1))ᵀ *ᵥ z.2.2.2) j))
      {z | (phaseEquiv.symm z.1).1.2 ≠ 0} :=
    hMmul.contDiffOn.sub (contDiffOn_const.mul (hU.contDiffOn.add hN))
  have heq : (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin 6 → ℝ) × (Fin sys.nPairs → ℝ) ↦
      (M *ᵥ (velEquiv (phaseEquiv.symm z.2.1).2 - velEquiv (phaseEquiv.symm z.1).2) -
        Δt • (z.2.2.1 + (mappedNormalMatrix sys τ
          (poseNormalize (phaseEquiv.symm z.1).1))ᵀ *ᵥ z.2.2.2)) j) =
      fun z ↦ (M *ᵥ (velEquiv (phaseEquiv.symm z.2.1).2 - velEquiv (phaseEquiv.symm z.1).2)) j -
        Δt * (z.2.2.1 j + ((mappedNormalMatrix sys τ
          (poseNormalize (phaseEquiv.symm z.1).1))ᵀ *ᵥ z.2.2.2) j) := by
    ext z; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact hmain

private lemma contDiffOn_discreteContactGap_prod3 {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {sys : AssemblySystem} (hsys : sys.IsRegular)
    {τ : ℝ} (hτ : 0 < τ) (Δt : ℝ) (l : Fin sys.nPairs) {k : ℕ∞ω}
    {f₁ f₂ : Q → Fin 13 → ℝ} (hf₁ : ContDiff ℝ k f₁) (hf₂ : ContDiff ℝ k f₂) :
    ContDiffOn ℝ k (fun z : Q ↦
      discreteContactGap sys τ Δt (phaseEquiv.symm (f₁ z)).1 (phaseEquiv.symm (f₂ z)).2 l)
      {z : Q | (phaseEquiv.symm (f₁ z)).1.2 ≠ 0} := by
  have hproj : ContDiff ℝ k (fun z : Q ↦ (f₁ z, f₂ z)) := hf₁.prodMk hf₂
  have hcomp := (contDiffOn_discreteContactGap hsys hτ Δt l (k := k)).comp
    hproj.contDiffOn (s := {z : Q | (phaseEquiv.symm (f₁ z)).1.2 ≠ 0}) fun _ hz ↦ hz
  exact hcomp

private lemma contDiffOn_compStep {sys : AssemblySystem} (hsys : sys.IsRegular)
    (mode : ComplementarityMode) (σ : ℝ) {τ : ℝ} (hτ : 0 < τ) (Δt : ℝ) {k : ℕ∞ω}
    (l : Fin sys.nPairs) :
    ContDiffOn ℝ k (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin 6 → ℝ) × (Fin sys.nPairs → ℝ) ↦
      match mode with
      | .smoothing => discreteContactGap sys τ Δt (phaseEquiv.symm z.1).1
          (phaseEquiv.symm z.2.1).2 l * z.2.2.2 l - σ
      | .relaxation => 0)
      {z | (phaseEquiv.symm z.1).1.2 ≠ 0} := by
  cases mode
  · have hgap := contDiffOn_discreteContactGap_prod3 hsys hτ Δt l (k := k)
      (f₁ := fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin 6 → ℝ) × (Fin sys.nPairs → ℝ) ↦ z.1)
      (f₂ := fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin 6 → ℝ) × (Fin sys.nPairs → ℝ) ↦ z.2.1)
      contDiff_fst (contDiff_fst.comp contDiff_snd)
    have hlam : ContDiffOn ℝ k (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin 6 → ℝ) ×
        (Fin sys.nPairs → ℝ) ↦ z.2.2.2 l)
        {z | (phaseEquiv.symm z.1).1.2 ≠ 0} :=
      ((contDiff_apply ℝ (fun _ : Fin sys.nPairs ↦ ℝ) l).comp
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
    exact (hgap.mul hlam).sub contDiffOn_const
  · exact contDiffOn_const

theorem contDiffOn_contactDynEqMap {sys : AssemblySystem} (hsys : sys.IsRegular)
    (M : Matrix (Fin 6) (Fin 6) ℝ) (mode : ComplementarityMode) (σ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (Δt : ℝ) {k : ℕ∞ω} :
    ContDiffOn ℝ k (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin 6 → ℝ) × (Fin sys.nPairs → ℝ) ↦
      contactDynEqMap sys M mode σ τ Δt
        (phaseEquiv.symm z.1) (phaseEquiv.symm z.2.1) z.2.2.1 z.2.2.2)
      {z | (phaseEquiv.symm z.1).1.2 ≠ 0} := by
  rw [contDiffOn_pi]
  rintro (i | j | l)
  · simp only [contactDynEqMap, Sum.elim_inl]
    exact (contDiff_kinematicStep (k := k) sys.nPairs Δt i).contDiffOn
  · simp only [contactDynEqMap, Sum.elim_inr, Sum.elim_inl]
    exact contDiffOn_velStep hsys M hτ Δt j
  · simp only [contactDynEqMap, Sum.elim_inr]
    exact contDiffOn_compStep hsys mode σ hτ Δt l

theorem contDiffOn_contactDynIneqMap {sys : AssemblySystem} (hsys : sys.IsRegular)
    (mode : ComplementarityMode) (σ : ℝ) {τ : ℝ} (hτ : 0 < τ) (Δt : ℝ) {k : ℕ∞ω} :
    ContDiffOn ℝ k (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin sys.nPairs → ℝ) ↦
      contactDynIneqMap sys mode σ τ Δt (phaseEquiv.symm z.1) (phaseEquiv.symm z.2.1) z.2.2)
      {z | (phaseEquiv.symm z.1).1.2 ≠ 0} := by
  have hgap : ∀ l, ContDiffOn ℝ k (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin sys.nPairs → ℝ) ↦
      discreteContactGap sys τ Δt (phaseEquiv.symm z.1).1
        (phaseEquiv.symm z.2.1).2 l)
      {z | (phaseEquiv.symm z.1).1.2 ≠ 0} := fun l ↦
    contDiffOn_discreteContactGap_prod3 hsys hτ Δt l (k := k)
      (f₁ := fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin sys.nPairs → ℝ) ↦ z.1)
      (f₂ := fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin sys.nPairs → ℝ) ↦ z.2.1)
      contDiff_fst (contDiff_fst.comp contDiff_snd)
  rw [contDiffOn_pi]
  rintro (l | l | l)
  · simp only [contactDynIneqMap, Sum.elim_inl]
    exact (hgap l).neg
  · simp only [contactDynIneqMap, Sum.elim_inr, Sum.elim_inl]
    exact (((contDiff_apply ℝ (fun _ : Fin sys.nPairs ↦ ℝ) l).comp
      (contDiff_snd.comp contDiff_snd)).neg).contDiffOn
  · cases mode
    · simpa [contactDynIneqMap] using contDiffOn_const
    · simp only [contactDynIneqMap, Sum.elim_inr]
      have hlam : ContDiffOn ℝ k (fun z : (Fin 13 → ℝ) × (Fin 13 → ℝ) × (Fin sys.nPairs → ℝ) ↦
          z.2.2 l) {z | (phaseEquiv.symm z.1).1.2 ≠ 0} :=
        ((contDiff_apply ℝ (fun _ : Fin sys.nPairs ↦ ℝ) l).comp
          (contDiff_snd.comp contDiff_snd)).contDiffOn
      exact ((hgap l).mul hlam).sub contDiffOn_const

end ScholtesDynamics

/-! ### 5. Multi-Scenario Contact-Implicit Optimal Control Problem (`\eqref{discretizedOCP}`) -/

section OptimalControl

/-- Problem data for the multi-scenario contact-implicit OCP `\eqref{discretizedOCP}`
(`main.tex:594–607`). -/
structure ScenarioOCP where
  /-- Polytopic assembly system (`Π`, `actuated`, `env`). -/
  sys : AssemblySystem
  /-- Positive definite mass matrix `M ∈ ℝ^{6 × 6}`. -/
  mass : Matrix (Fin 6) (Fin 6) ℝ
  /-- Cartesian impedance controller parameters. -/
  imp : IsotropicImpedanceParams
  /-- Cost function weights. -/
  weights : OCPCostWeights
  /-- Optimization horizon `N`. -/
  horizon : ℕ
  /-- Number of uncertainty scenarios `n_s`. -/
  nScen : ℕ
  /-- Scenario offset poses `q̂^{(l)}`. -/
  qHat : Fin nScen → Pose
  /-- Initial reference state `x̄₀`. -/
  xInit : RigidPhase
  /-- Goal state `x̄_goal`. -/
  xGoal : RigidPhase
  /-- Time step `Δt > 0`. -/
  dt : ℝ
  /-- Complementarity mode (Scholtes smoothing vs relaxation). -/
  mode : ComplementarityMode

/-- Validity of `ScenarioOCP` parameters. -/
@[expose] def ScenarioOCP.IsValid (ocp : ScenarioOCP) : Prop :=
  ocp.sys.IsRegular ∧ ocp.mass.PosDef ∧ ocp.imp.IsValid ∧ ocp.weights.IsNonneg ∧
    0 < ocp.dt ∧ 0 < ocp.horizon ∧ 0 < ocp.nScen ∧ (∀ l, IsUnitQuat (ocp.qHat l).2) ∧
    IsUnitQuat ocp.xInit.1.2 ∧ IsUnitQuat ocp.xGoal.1.2

lemma ScenarioOCP.isValid_def (ocp : ScenarioOCP) :
    ocp.IsValid =
      (ocp.sys.IsRegular ∧ ocp.mass.PosDef ∧ ocp.imp.IsValid ∧ ocp.weights.IsNonneg ∧
        0 < ocp.dt ∧ 0 < ocp.horizon ∧ 0 < ocp.nScen ∧ (∀ l, IsUnitQuat (ocp.qHat l).2) ∧
        IsUnitQuat ocp.xInit.1.2 ∧ IsUnitQuat ocp.xGoal.1.2) := rfl

lemma ScenarioOCP.isValid_iff (ocp : ScenarioOCP) :
    ocp.IsValid ↔
      ocp.sys.IsRegular ∧ ocp.mass.PosDef ∧ ocp.imp.IsValid ∧ ocp.weights.IsNonneg ∧
        0 < ocp.dt ∧ 0 < ocp.horizon ∧ 0 < ocp.nScen ∧ (∀ l, IsUnitQuat (ocp.qHat l).2) ∧
        IsUnitQuat ocp.xInit.1.2 ∧ IsUnitQuat ocp.xGoal.1.2 := .rfl

/-- Decision-variable trajectory `(x_c, x_r, λ_n)` for `\eqref{discretizedOCP}`. -/
structure OCPTrajectory (ocp : ScenarioOCP) where
  /-- Compliant scenario states `x_{c,k}^{(l)}`. -/
  xComp : Fin ocp.nScen → Fin (ocp.horizon + 1) → RigidPhase
  /-- Reference trajectory states `x_{r,k}`. -/
  xRef : Fin (ocp.horizon + 1) → RigidPhase
  /-- Contact force magnitudes `λ_{n,k+1}^{(l)} ≥ 0`. -/
  lam : Fin ocp.nScen → Fin ocp.horizon → Fin ocp.sys.nPairs → ℝ

/-- Closed-loop impedance control input `U_k^{(l)} = J(x_{r,k+1}, P_x(x_{c,k+1}^{(l)}, q̂^{(l)}))`
(`main.tex:603`). -/
@[expose] noncomputable def scenarioImpedanceInput (ocp : ScenarioOCP) (traj : OCPTrajectory ocp)
    (l : Fin ocp.nScen) (k : Fin ocp.horizon) : Fin 6 → ℝ :=
  impedanceWrench ocp.imp (traj.xRef k.succ)
    (statePerturb (traj.xComp l k.succ) (ocp.qHat l))

/-- Feasibility predicate for the multi-scenario OCP `\eqref{discretizedOCP}`
(`main.tex:597–605`). -/
@[expose] def IsFeasibleOCP (ocp : ScenarioOCP) (σ τ : ℝ) (traj : OCPTrajectory ocp) : Prop :=
  traj.xRef 0 = ocp.xInit ∧
  (∀ k : Fin ocp.horizon,
    poseEquiv (traj.xRef k.succ).1 =
      poseEquiv (traj.xRef k.castSucc).1 +
        ocp.dt • (kinematicMap (traj.xRef k.castSucc).1 *ᵥ velEquiv (traj.xRef k.succ).2)) ∧
  (∀ l : Fin ocp.nScen, traj.xComp l 0 = statePerturbInv ocp.xInit (ocp.qHat l)) ∧
  (∀ (l : Fin ocp.nScen) (k : Fin ocp.horizon),
    contactDynEqMap ocp.sys ocp.mass ocp.mode σ τ ocp.dt
      (traj.xComp l k.castSucc) (traj.xComp l k.succ) (scenarioImpedanceInput ocp traj l k)
      (traj.lam l k) = 0 ∧
    ∀ r, contactDynIneqMap ocp.sys ocp.mode σ τ ocp.dt
      (traj.xComp l k.castSucc) (traj.xComp l k.succ) (traj.lam l k) r ≤ 0)

/-- Objective value `C(x, x̄_goal)` of `\eqref{discretizedOCP}` (`main.tex:596, 634`). -/
@[expose] noncomputable def ocpObjective (ocp : ScenarioOCP) (traj : OCPTrajectory ocp) : ℝ :=
  totalOCPCost ocp.weights traj.xComp traj.xRef ocp.xGoal

theorem ocpObjective_nonneg {ocp : ScenarioOCP} (hw : ocp.weights.IsNonneg)
    (traj : OCPTrajectory ocp) : 0 ≤ ocpObjective ocp traj :=
  totalOCPCost_nonneg hw traj.xComp traj.xRef ocp.xGoal

theorem isFeasibleOCP_zero_iff_discreteContact (ocp : ScenarioOCP) (τ : ℝ)
    (traj : OCPTrajectory ocp) :
    IsFeasibleOCP ocp 0 τ traj ↔
      traj.xRef 0 = ocp.xInit ∧
      (∀ k : Fin ocp.horizon,
        poseEquiv (traj.xRef k.succ).1 =
          poseEquiv (traj.xRef k.castSucc).1 +
            ocp.dt • (kinematicMap (traj.xRef k.castSucc).1 *ᵥ velEquiv (traj.xRef k.succ).2)) ∧
      (∀ l : Fin ocp.nScen, traj.xComp l 0 = statePerturbInv ocp.xInit (ocp.qHat l)) ∧
      (∀ (l : Fin ocp.nScen) (k : Fin ocp.horizon),
        IsDiscreteContactStep ocp.sys ocp.mass τ ocp.dt
          (traj.xComp l k.castSucc).1 (traj.xComp l k.castSucc).2
          (scenarioImpedanceInput ocp traj l k)
          (traj.xComp l k.succ).1 (traj.xComp l k.succ).2 (traj.lam l k)) := by
  simp only [IsFeasibleOCP, contactDynEq_and_ineq_zero_iff_isDiscreteContactStep]

end OptimalControl

end Papers.arxiv_2601_22849
