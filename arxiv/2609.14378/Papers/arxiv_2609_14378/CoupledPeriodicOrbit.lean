module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Wiggins, "From Transition-State
   Geometry to Gap Times: What Lagrangian Betweenness Measures in Chemical Reaction Dynamics",
   arXiv:2609.14378 (v2), https://arxiv.org/abs/2609.14378. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Floquet
public import Papers.arxiv_2609_14378.Defs
public import Papers.arxiv_2609_14378.QuarticModel
public import TauCeti.Geometry.Symplectic.Hamiltonian.Flow

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Symplectic.StandardCompatible

/-!
# Coupled Periodic Orbit, Hill Linearization, Reflection Symmetry, and HCN Jacobi Hamiltonian

Formalizes Section 4.2 (`\label{sec:floquetcheck}`, Eqs. 483-534) and Section 5.1 (Eqs. 557-562)
of Stephen Wiggins, *From Transition-State Geometry to Gap Times: What Lagrangian Betweenness
Measures in Chemical Reaction Dynamics* (`arXiv:2609.14378v2`), under standard Lean axioms.
Errata: None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix Matrix.Norms.Operator NNReal

namespace Papers.arxiv_2609_14378

/-! ### Coupled Hamiltonian, Vector Field, and Exact Periodic Orbit -/

/-- Coupled 2-DOF Hamiltonian
`H = H_hyp(x, p_x) + H_cen(y, p_y) + ε x^2 y + η x^3 y` (Eq. 483). -/
noncomputable def coupledHam (eps eta : ℝ) (z : QuarticPhase) : ℝ :=
  quarticHypHam (quarticHypProj z) + quarticCenHam (quarticCenProj z) +
    eps * (quarticHypProj z).ofLp 0 ^ 2 * (quarticCenProj z).ofLp 0 +
    eta * (quarticHypProj z).ofLp 0 ^ 3 * (quarticCenProj z).ofLp 0
theorem coupledHam_def (eps eta : ℝ) (z : QuarticPhase) : coupledHam eps eta z =
    quarticHypHam (quarticHypProj z) + quarticCenHam (quarticCenProj z) +
      eps * (quarticHypProj z).ofLp 0 ^ 2 * (quarticCenProj z).ofLp 0 +
      eta * (quarticHypProj z).ofLp 0 ^ 3 * (quarticCenProj z).ofLp 0 := by rw [coupledHam]
@[simp] theorem coupledHam_quarticPairCLE (eps eta : ℝ) (u v : HypPhase) :
    coupledHam eps eta (quarticPairCLE (u, v)) = quarticHypHam u + quarticCenHam v +
      eps * u.ofLp 0 ^ 2 * v.ofLp 0 + eta * u.ofLp 0 ^ 3 * v.ofLp 0 := by simp [coupledHam_def]

/-- Exact Hamiltonian vector field of `coupledHam eps eta` for `quarticSymplecticForm`. -/
noncomputable def coupledHamiltonianVF (eps eta : ℝ) (z : QuarticPhase) : QuarticPhase :=
  let x := (quarticHypProj z).ofLp 0; let px := (quarticHypProj z).ofLp 1
  let y := (quarticCenProj z).ofLp 0; let py := (quarticCenProj z).ofLp 1
  quarticPairCLE (hypPairCLE (px, x - x ^ 3 - 2 * eps * x * y - 3 * eta * x ^ 2 * y),
    hypPairCLE (py, -y - eps * x ^ 2 - eta * x ^ 3))
theorem coupledHamiltonianVF_def (eps eta : ℝ) (z : QuarticPhase) :
    coupledHamiltonianVF eps eta z =
      let x := (quarticHypProj z).ofLp 0; let px := (quarticHypProj z).ofLp 1
      let y := (quarticCenProj z).ofLp 0; let py := (quarticCenProj z).ofLp 1
      quarticPairCLE (hypPairCLE (px, x - x ^ 3 - 2 * eps * x * y - 3 * eta * x ^ 2 * y),
        hypPairCLE (py, -y - eps * x ^ 2 - eta * x ^ 3)) := by rw [coupledHamiltonianVF]
@[simp] theorem coupledHamiltonianVF_ofLp_inl_zero (eps eta : ℝ) (z : QuarticPhase) :
    (coupledHamiltonianVF eps eta z).ofLp (Sum.inl 0) = z.ofLp (Sum.inl 1) := by
  simp [coupledHamiltonianVF_def, quarticPairCLE_def]
@[simp] theorem coupledHamiltonianVF_ofLp_inl_one (eps eta : ℝ) (z : QuarticPhase) :
    (coupledHamiltonianVF eps eta z).ofLp (Sum.inl 1) = z.ofLp (Sum.inl 0) -
      z.ofLp (Sum.inl 0) ^ 3 - 2 * eps * z.ofLp (Sum.inl 0) * z.ofLp (Sum.inr 0) -
      3 * eta * z.ofLp (Sum.inl 0) ^ 2 * z.ofLp (Sum.inr 0) := by
  simp [coupledHamiltonianVF_def, quarticPairCLE_def]
@[simp] theorem coupledHamiltonianVF_ofLp_inr_zero (eps eta : ℝ) (z : QuarticPhase) :
    (coupledHamiltonianVF eps eta z).ofLp (Sum.inr 0) = z.ofLp (Sum.inr 1) := by
  simp [coupledHamiltonianVF_def, quarticPairCLE_def]
@[simp] theorem coupledHamiltonianVF_ofLp_inr_one (eps eta : ℝ) (z : QuarticPhase) :
    (coupledHamiltonianVF eps eta z).ofLp (Sum.inr 1) =
      -z.ofLp (Sum.inr 0) - eps * z.ofLp (Sum.inl 0) ^ 2 - eta * z.ofLp (Sum.inl 0) ^ 3 := by
  simp [coupledHamiltonianVF_def, quarticPairCLE_def]

theorem contDiff_coupledHam (eps eta : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (coupledHam eps eta) := by
  let c (i : Fin 2 ⊕ Fin 2) : QuarticPhase →L[ℝ] ℝ := EuclideanSpace.proj i
  have hc (i) : ContDiff ℝ n (c i) := (c i).contDiff
  rw [show coupledHam eps eta = fun z ↦ c (Sum.inl 1) z ^ 2 / 2 - c (Sum.inl 0) z ^ 2 / 2 +
      c (Sum.inl 0) z ^ 4 / 4 + (c (Sum.inr 1) z ^ 2 + c (Sum.inr 0) z ^ 2) / 2 +
      eps * c (Sum.inl 0) z ^ 2 * c (Sum.inr 0) z +
      eta * c (Sum.inl 0) z ^ 3 * c (Sum.inr 0) z from funext fun z ↦ by
    simp [coupledHam_def, quarticHypHam_def, quarticCenHam_def, c, PiLp.proj_apply]]
  exact (((((((hc (Sum.inl 1)).pow 2).div_const 2).sub
      (((hc (Sum.inl 0)).pow 2).div_const 2)).add (((hc (Sum.inl 0)).pow 4).div_const 4)).add
      ((((hc (Sum.inr 1)).pow 2).add ((hc (Sum.inr 0)).pow 2)).div_const 2)).add
      (((contDiff_const (c := eps)).mul ((hc (Sum.inl 0)).pow 2)).mul (hc (Sum.inr 0)))).add
    (((contDiff_const (c := eta)).mul ((hc (Sum.inl 0)).pow 3)).mul (hc (Sum.inr 0)))
theorem hasFDerivAt_coupledHam (eps eta : ℝ) (z : QuarticPhase) :
    HasFDerivAt (coupledHam eps eta)
      ((-z.ofLp (Sum.inl 0) + z.ofLp (Sum.inl 0) ^ 3 +
          2 * eps * z.ofLp (Sum.inl 0) * z.ofLp (Sum.inr 0) +
          3 * eta * z.ofLp (Sum.inl 0) ^ 2 * z.ofLp (Sum.inr 0)) •
          EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl 0) +
        z.ofLp (Sum.inl 1) • EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl 1) +
        (z.ofLp (Sum.inr 0) + eps * z.ofLp (Sum.inl 0) ^ 2 +
          eta * z.ofLp (Sum.inl 0) ^ 3) • EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr 0) +
        z.ofLp (Sum.inr 1) • EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr 1)) z := by
  let c (i : Fin 2 ⊕ Fin 2) : QuarticPhase →L[ℝ] ℝ := EuclideanSpace.proj i
  have hx := (c (Sum.inl 0)).hasFDerivAt (x := z)
  have hpx := (c (Sum.inl 1)).hasFDerivAt (x := z)
  have hy := (c (Sum.inr 0)).hasFDerivAt (x := z)
  have hpy := (c (Sum.inr 1)).hasFDerivAt (x := z)
  refine ((((((hpx.pow 2).mul_const (2⁻¹ : ℝ)).sub ((hx.pow 2).mul_const (2⁻¹ : ℝ))).add
      ((hx.pow 4).mul_const (4⁻¹ : ℝ))).add
      (((hpy.pow 2).add (hy.pow 2)).mul_const (2⁻¹ : ℝ))).add
    ((((hx.pow 2).const_mul eps).mul hy).add
      (((hx.pow 3).const_mul eta).mul hy))).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by
      simp [coupledHam_def, quarticHypHam_def, quarticCenHam_def, c, PiLp.proj_apply]; ring)
    |>.congr_fderiv (by
      ext v; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, c, PiLp.proj_apply]; ring)
theorem quarticSymplecticForm_hamiltonianVectorField_coupledHam (eps eta : ℝ) (z : QuarticPhase) :
    quarticSymplecticForm.hamiltonianVectorField (coupledHam eps eta) z =
      coupledHamiltonianVF eps eta z := by
  symm; rw [quarticSymplecticForm.eq_hamiltonianVectorField_iff,
    (hasFDerivAt_coupledHam eps eta z).fderiv]
  intro v; simp [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]; ring
theorem contDiff_coupledHamiltonianVF (eps eta : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (coupledHamiltonianVF eps eta) := by
  rw [show coupledHamiltonianVF eps eta =
      quarticSymplecticForm.hamiltonianVectorField (coupledHam eps eta) from
    funext fun z ↦ (quarticSymplecticForm_hamiltonianVectorField_coupledHam eps eta z).symm]
  exact quarticSymplecticForm.contDiff_hamiltonianVectorField
    (contDiff_coupledHam eps eta (n + 1))

/-- Exact `2π`-periodic orbit `(x, p_x, y, p_y) = (0, 0, cos t, -sin t)` at energy `1 / 2`
(Eq. 489). -/
noncomputable def coupledPeriodicOrbit (t : ℝ) : QuarticPhase :=
  quarticPairCLE (0, hypPairCLE (Real.cos t, -Real.sin t))
theorem coupledPeriodicOrbit_def (t : ℝ) : coupledPeriodicOrbit t =
    quarticPairCLE (0, hypPairCLE (Real.cos t, -Real.sin t)) := by rw [coupledPeriodicOrbit]
@[simp] theorem quarticHypProj_coupledPeriodicOrbit (t : ℝ) :
    quarticHypProj (coupledPeriodicOrbit t) = 0 := by rw [coupledPeriodicOrbit_def]; simp
@[simp] theorem quarticCenProj_coupledPeriodicOrbit (t : ℝ) :
    quarticCenProj (coupledPeriodicOrbit t) = hypPairCLE (Real.cos t, -Real.sin t) := by
  rw [coupledPeriodicOrbit_def, quarticCenProj_quarticPairCLE]
@[simp] theorem coupledPeriodicOrbit_ofLp_inl (t : ℝ) (i : Fin 2) :
    (coupledPeriodicOrbit t).ofLp (Sum.inl i) = 0 := by
  rw [← quarticHypProj_ofLp, quarticHypProj_coupledPeriodicOrbit]; rfl
@[simp] theorem coupledPeriodicOrbit_ofLp_inr_zero (t : ℝ) :
    (coupledPeriodicOrbit t).ofLp (Sum.inr 0) = Real.cos t := by
  rw [← quarticCenProj_ofLp, quarticCenProj_coupledPeriodicOrbit, hypPairCLE_ofLp_zero]
@[simp] theorem coupledPeriodicOrbit_ofLp_inr_one (t : ℝ) :
    (coupledPeriodicOrbit t).ofLp (Sum.inr 1) = -Real.sin t := by
  rw [← quarticCenProj_ofLp, quarticCenProj_coupledPeriodicOrbit, hypPairCLE_ofLp_one]
theorem norm_coupledPeriodicOrbit (t : ℝ) : ‖coupledPeriodicOrbit t‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_two, Real.norm_eq_abs,
    sq_abs, coupledPeriodicOrbit_ofLp_inl, coupledPeriodicOrbit_ofLp_inr_zero,
    coupledPeriodicOrbit_ofLp_inr_one]
  linear_combination Real.cos_sq_add_sin_sq t
theorem periodic_coupledPeriodicOrbit : Function.Periodic coupledPeriodicOrbit (2 * Real.pi) :=
  fun t ↦ by simp [coupledPeriodicOrbit_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
theorem coupledHam_coupledPeriodicOrbit (eps eta t : ℝ) :
    coupledHam eps eta (coupledPeriodicOrbit t) = 1 / 2 := by
  simp [coupledHam_def, quarticCenHam_def]
theorem hasDerivAt_coupledPeriodicOrbit (eps eta t : ℝ) : HasDerivAt coupledPeriodicOrbit
    (coupledHamiltonianVF eps eta (coupledPeriodicOrbit t)) t := by
  let e : (ℝ × ℝ) →L[ℝ] QuarticPhase := quarticPairCLE.toContinuousLinearMap.comp
    ((0 : (ℝ × ℝ) →L[ℝ] HypPhase).prod hypPairCLE.toContinuousLinearMap)
  refine ((e.hasFDerivAt.comp_hasDerivAt t ((Real.hasDerivAt_cos t).prodMk
    (Real.hasDerivAt_sin t).neg)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_))
    |>.congr_deriv ?_ <;> (ext i; rcases i with i | i <;> fin_cases i <;>
      simp [e, coupledPeriodicOrbit_def, quarticPairCLE_def])

/-! ### Linearization Along the Periodic Orbit and Transverse Hill Equation -/

/-- Exact `4 × 4` Jacobian matrix of `coupledHamiltonianVF eps eta` at `z : QuarticPhase`. -/
noncomputable def coupledJacobianMatrix (eps eta : ℝ) (z : QuarticPhase) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  let x := z.ofLp (Sum.inl 0); let y := z.ofLp (Sum.inr 0)
  Matrix.fromBlocks !![0, 1; 1 - 3 * x ^ 2 - 2 * eps * y - 6 * eta * x * y, 0]
    !![0, 0; -2 * eps * x - 3 * eta * x ^ 2, 0] !![0, 0; -2 * eps * x - 3 * eta * x ^ 2, 0]
    !![0, 1; -1, 0]
theorem coupledJacobianMatrix_def (eps eta : ℝ) (z : QuarticPhase) :
    coupledJacobianMatrix eps eta z =
      let x := z.ofLp (Sum.inl 0); let y := z.ofLp (Sum.inr 0)
      Matrix.fromBlocks !![0, 1; 1 - 3 * x ^ 2 - 2 * eps * y - 6 * eta * x * y, 0]
        !![0, 0; -2 * eps * x - 3 * eta * x ^ 2, 0] !![0, 0; -2 * eps * x - 3 * eta * x ^ 2, 0]
        !![0, 1; -1, 0] := by rw [coupledJacobianMatrix]

theorem fderiv_coupledHamiltonianVF (eps eta : ℝ) (z : QuarticPhase) :
    fderiv ℝ (coupledHamiltonianVF eps eta) z =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (coupledJacobianMatrix eps eta z) := by
  let c (i : Fin 2 ⊕ Fin 2) : QuarticPhase →L[ℝ] ℝ := EuclideanSpace.proj i
  have hx := (c (Sum.inl 0)).hasFDerivAt (x := z)
  have hy := (c (Sum.inr 0)).hasFDerivAt (x := z)
  have hd0 : HasFDerivAt (fun w ↦ (coupledHamiltonianVF eps eta w).ofLp (Sum.inl 0))
      (c (Sum.inl 1)) z := (c (Sum.inl 1)).hasFDerivAt.congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by simp [c, PiLp.proj_apply])
  have hd1 : HasFDerivAt (fun w ↦ (coupledHamiltonianVF eps eta w).ofLp (Sum.inl 1)) _ z :=
    (((hx.sub (hx.pow 3)).sub ((hx.const_mul (2 * eps)).mul hy)).sub
      (((hx.pow 2).const_mul (3 * eta)).mul hy)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [c, PiLp.proj_apply])
  have hd2 : HasFDerivAt (fun w ↦ (coupledHamiltonianVF eps eta w).ofLp (Sum.inr 0))
      (c (Sum.inr 1)) z := (c (Sum.inr 1)).hasFDerivAt.congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by simp [c, PiLp.proj_apply])
  have hd3 : HasFDerivAt (fun w ↦ (coupledHamiltonianVF eps eta w).ofLp (Sum.inr 1)) _ z :=
    ((hy.neg.sub ((hx.pow 2).const_mul eps)).sub ((hx.pow 3).const_mul eta)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [c, PiLp.proj_apply])
  let e : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] QuarticPhase := quarticPairCLE.toContinuousLinearMap.comp
    (hypPairCLE.prodCongr hypPairCLE).toContinuousLinearMap
  rw [((e.hasFDerivAt.comp z ((hd0.prodMk hd1).prodMk (hd2.prodMk hd3))).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by
      ext i; rcases i with i | i <;> fin_cases i <;> simp [e, quarticPairCLE_def])).fderiv]
  ext v i; rw [Matrix.ofLp_toEuclideanCLM]
  rcases i with i | i <;> fin_cases i <;> simp [e, quarticPairCLE_def, coupledJacobianMatrix_def,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, c, PiLp.proj_apply] <;> ring

theorem hillCompanionMatrix_coupled_eq (eps t : ℝ) :
    Matrix.hillCompanionMatrix (fun s ↦ -(1 - 2 * eps * Real.cos s)) t =
      !![0, 1; 1 - 2 * eps * Real.cos t, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Along `coupledPeriodicOrbit t`, the Jacobian is block-diagonal with hyperbolic block
`Matrix.hillCompanionMatrix (fun s ↦ -(1 - 2 * eps * Real.cos s)) t` (independent of `eta`)
and harmonic center block `!![0, 1; -1, 0]`. -/
theorem fderiv_coupledHamiltonianVF_coupledPeriodicOrbit (eps eta t : ℝ) :
    fderiv ℝ (coupledHamiltonianVF eps eta) (coupledPeriodicOrbit t) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.fromBlocks
        (Matrix.hillCompanionMatrix (fun s ↦ -(1 - 2 * eps * Real.cos s)) t) 0
        0 !![0, 1; -1, 0]) := by
  rw [fderiv_coupledHamiltonianVF]; congr 1; ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [coupledJacobianMatrix_def]
theorem fderiv_coupledHamiltonianVF_coupledPeriodicOrbit_eta_indep (eps eta t : ℝ) :
    fderiv ℝ (coupledHamiltonianVF eps eta) (coupledPeriodicOrbit t) =
      fderiv ℝ (coupledHamiltonianVF eps 0) (coupledPeriodicOrbit t) := by
  simp [fderiv_coupledHamiltonianVF_coupledPeriodicOrbit]
theorem hasDerivAt_coupledHill_iff (eps : ℝ) (ξ π : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ ![ξ s, π s])
      (Matrix.hillCompanionMatrix (fun s ↦ -(1 - 2 * eps * Real.cos s)) t *ᵥ ![ξ t, π t]) t ↔
      HasDerivAt ξ (π t) t ∧ HasDerivAt π ((1 - 2 * eps * Real.cos t) * ξ t) t := by
  rw [show Matrix.hillCompanionMatrix (fun s ↦ -(1 - 2 * eps * Real.cos s)) t *ᵥ ![ξ t, π t] =
      ![π t, (1 - 2 * eps * Real.cos t) * ξ t] from by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two], hasDerivAt_pi]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma positive_coupled_ode_strictMono {c₁ c₂ f g : ℝ → ℝ}
    (hc₁ : ∀ t, 0 < c₁ t) (hc₂ : ∀ t, 0 < c₂ t)
    (hf : ∀ t, HasDerivAt f (c₁ t * g t) t) (hg : ∀ t, HasDerivAt g (c₂ t * f t) t)
    {T : ℝ} (hT : 0 < T) (hf0 : 0 < f 0) (hg0 : 0 ≤ g 0) : f 0 < f T := by
  have hfc := continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt
  have hgc := continuous_iff_continuousAt.mpr fun t ↦ (hg t).continuousAt
  have hf_pos : ∀ t ∈ Icc 0 T, 0 < f t := fun t ht ↦ by
    by_contra! hle
    let S : Set ℝ := Icc 0 T ∩ {b | f b ≤ 0}
    have hSbdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    obtain ⟨hmem, hle'⟩ := (isClosed_Icc.inter (isClosed_le hfc continuous_const)).csInf_mem
      ⟨t, ht, hle⟩ hSbdd
    rw [Set.mem_ofPred_eq] at hle'
    have hpos : 0 < sInf S := hmem.1.lt_of_ne' fun h0 ↦ by rw [h0] at hle'; linarith
    have hg_mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 (sInf S)) hgc.continuousOn
      (fun s _ ↦ (hg s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        rw [interior_Icc] at hs; rw [(hg s).deriv]
        refine mul_nonneg (hc₂ s).le ?_; by_contra! hn
        exact (not_lt_of_ge (csInf_le hSbdd ⟨⟨hs.1.le, hs.2.le.trans hmem.2⟩, hn.le⟩)) hs.2
    have hf_mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 (sInf S)) hfc.continuousOn
      (fun s _ ↦ (hf s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        rw [interior_Icc] at hs; rw [(hf s).deriv]
        exact mul_nonneg (hc₁ s).le
          (hg0.trans (hg_mono (left_mem_Icc.mpr hpos.le) (Ioo_subset_Icc_self hs) hs.1.le))
    linarith [hf_mono (left_mem_Icc.mpr hpos.le) (right_mem_Icc.mpr hpos.le) hpos.le,
      show f (sInf S) ≤ 0 from hle']
  have hg_sm := strictMonoOn_of_deriv_pos (convex_Icc 0 T) hgc.continuousOn fun s hs ↦ by
    rw [interior_Icc] at hs; rw [(hg s).deriv]
    exact mul_pos (hc₂ s) (hf_pos s (Ioo_subset_Icc_self hs))
  exact (strictMonoOn_of_deriv_pos (convex_Icc 0 T) hfc.continuousOn fun s hs ↦ by
    rw [interior_Icc] at hs; rw [(hf s).deriv]
    exact mul_pos (hc₁ s) (hg0.trans_lt (hg_sm (left_mem_Icc.mpr hT.le)
      (Ioo_subset_Icc_self hs) hs.1))) (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT

/-- For `|ε| < 1 / 2` (in particular `ε = 0.15`), Hill's discriminant over `T = 2π` strictly
exceeds `2`, proving hyperbolicity of `coupledPeriodicOrbit`. -/
theorem two_lt_hillDiscriminant_coupled {eps : ℝ} (heps : |eps| < 1 / 2) :
    2 < TauCeti.hillDiscriminant
      (Matrix.hillCompanionMatrix (fun s ↦ -(1 - 2 * eps * Real.cos s))) (2 * Real.pi) := by
  set a : ℝ → ℝ := fun s ↦ 1 - 2 * eps * Real.cos s
  set A := Matrix.hillCompanionMatrix (fun s ↦ -a s)
  have hA : Continuous A := Matrix.continuous_hillCompanionMatrix
    (continuous_const.sub (continuous_const.mul Real.continuous_cos)).neg
  have ha_pos : ∀ s, 0 < a s := fun s ↦ by
    have hbd : |2 * eps * Real.cos s| ≤ 2 * |eps| := by
      simpa [abs_mul] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one s) (by positivity)
    dsimp [a]; linarith [le_abs_self (2 * eps * Real.cos s)]
  have hsol (v : Fin 2 → ℝ) :
      (∀ s, HasDerivAt (fun r ↦ (TauCeti.dysonSeriesLeft A r *ᵥ v) 0)
        (1 * (TauCeti.dysonSeriesLeft A s *ᵥ v) 1) s) ∧
      (∀ s, HasDerivAt (fun r ↦ (TauCeti.dysonSeriesLeft A r *ᵥ v) 1)
        (a s * (TauCeti.dysonSeriesLeft A s *ᵥ v) 0) s) :=
    ⟨fun s ↦ ((hasDerivAt_pi.mp (TauCeti.hasDerivAt_dysonSeriesLeft_mulVec hA v s)) 0
        |>.congr_deriv (by simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two])),
     fun s ↦ ((hasDerivAt_pi.mp (TauCeti.hasDerivAt_dysonSeriesLeft_mulVec hA v s)) 1
        |>.congr_deriv (by simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]))⟩
  have hu_gt : 1 < (TauCeti.dysonSeriesLeft A (2 * Real.pi) *ᵥ ![1, 0]) 0 := by
    simpa using positive_coupled_ode_strictMono (fun _ ↦ zero_lt_one) ha_pos
      (hsol ![1, 0]).1 (hsol ![1, 0]).2 Real.two_pi_pos (by simp) (by simp)
  have hz_gt : 1 < (TauCeti.dysonSeriesLeft A (2 * Real.pi) *ᵥ ![0, 1]) 1 := by
    simpa using positive_coupled_ode_strictMono ha_pos (fun _ ↦ zero_lt_one)
      (hsol ![0, 1]).2 (hsol ![0, 1]).1 Real.two_pi_pos (by simp) (by simp)
  have htr : TauCeti.hillDiscriminant A (2 * Real.pi) =
      (TauCeti.dysonSeriesLeft A (2 * Real.pi) *ᵥ ![1, 0]) 0 +
        (TauCeti.dysonSeriesLeft A (2 * Real.pi) *ᵥ ![0, 1]) 1 := by
    rw [TauCeti.hillDiscriminant_def, Matrix.trace_fin_two]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  dsimp [A] at htr; linarith
theorem exists_hyperbolic_floquetMultipliers_coupledHill {eps : ℝ} (heps : |eps| < 1 / 2) :
    let A := Matrix.hillCompanionMatrix (fun s ↦ -(1 - 2 * eps * Real.cos s))
    let Δ := TauCeti.hillDiscriminant A (2 * Real.pi)
    let μplus := (Δ + Real.sqrt (Δ ^ 2 - 4)) / 2
    let μminus := (Δ - Real.sqrt (Δ ^ 2 - 4)) / 2
    (1 < |μplus| ∧ |μminus| < 1) ∧
      (0 < μminus ∧ μminus < 1 ∧ 1 < μplus ∧ μplus * μminus = 1 ∧
        0 < (2 * Real.pi)⁻¹ * Real.log μplus) ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ TauCeti.dysonSeriesLeft A (2 * Real.pi) *ᵥ v = μplus • v) ∧
      (∃ w : Fin 2 → ℝ, w ≠ 0 ∧
        TauCeti.dysonSeriesLeft A (2 * Real.pi) *ᵥ w = μminus • w) := by
  intro A Δ μplus μminus
  have hΔ : 2 < Δ := two_lt_hillDiscriminant_coupled heps
  have hsplit := TauCeti.exists_eigenvalues_of_two_lt_abs_hillDiscriminant
    (Matrix.continuous_hillCompanionMatrix
      (continuous_const.sub (continuous_const.mul Real.continuous_cos)).neg)
    (by simp) (lt_of_lt_of_le hΔ (le_abs_self _))
  have hsqrt_sq : Real.sqrt (Δ ^ 2 - 4) ^ 2 = Δ ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hprod : μplus * μminus = 1 := by dsimp [μplus, μminus]; nlinarith [hsqrt_sq]
  have hp1 : 1 < μplus := by dsimp [μplus]; linarith [Real.sqrt_nonneg (Δ ^ 2 - 4)]
  have hm0 : 0 < μminus := by nlinarith
  have hm1 : μminus < 1 := by nlinarith
  have hlam : 0 < (2 * Real.pi)⁻¹ * Real.log μplus :=
    mul_pos (inv_pos.mpr Real.two_pi_pos) (Real.log_pos hp1)
  exact ⟨hsplit.2.2.2.1 hΔ, ⟨hm0, hm1, hp1, hprod, hlam⟩, hsplit.2.1, hsplit.2.2.1⟩

/-! ### Reflection Symmetry for `η = 0` and Flow Equivariance -/

/-- Transverse reflection symmetry `(x, p_x, y, p_y) ↦ (-x, -p_x, y, p_y)` on `QuarticPhase`. -/
noncomputable def coupledReflection : QuarticPhase ≃ₗᵢ[ℝ] QuarticPhase :=
  let e : QuarticPhase ≃ₗ[ℝ] QuarticPhase :=
    { toFun := fun z ↦ quarticPairCLE (-quarticHypProj z, quarticCenProj z)
      invFun := fun z ↦ quarticPairCLE (-quarticHypProj z, quarticCenProj z)
      map_add' := fun _ _ ↦ by ext i; cases i <;> simp [quarticPairCLE_def]; ring
      map_smul' := fun _ _ ↦ by ext i; cases i <;> simp [quarticPairCLE_def]
      left_inv := fun _ ↦ by ext i; cases i <;> simp [quarticPairCLE_def]
      right_inv := fun _ ↦ by ext i; cases i <;> simp [quarticPairCLE_def] }
  ⟨e, fun z ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp [e, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, quarticPairCLE_def]⟩
theorem coupledReflection_def (z : QuarticPhase) : coupledReflection z =
    quarticPairCLE (-quarticHypProj z, quarticCenProj z) := by rw [coupledReflection]; rfl
@[simp] theorem quarticHypProj_coupledReflection (z : QuarticPhase) :
    quarticHypProj (coupledReflection z) = -quarticHypProj z := by simp [coupledReflection_def]
@[simp] theorem quarticCenProj_coupledReflection (z : QuarticPhase) :
    quarticCenProj (coupledReflection z) = quarticCenProj z := by simp [coupledReflection_def]
@[simp] theorem coupledReflection_ofLp_inl (z : QuarticPhase) (i : Fin 2) :
    (coupledReflection z).ofLp (Sum.inl i) = -z.ofLp (Sum.inl i) := by
  rw [← quarticHypProj_ofLp, quarticHypProj_coupledReflection]; simp
@[simp] theorem coupledReflection_ofLp_inr (z : QuarticPhase) (j : Fin 2) :
    (coupledReflection z).ofLp (Sum.inr j) = z.ofLp (Sum.inr j) := by
  rw [← quarticCenProj_ofLp, quarticCenProj_coupledReflection]; simp
@[simp] theorem coupledReflection_symm_eq : coupledReflection.symm = coupledReflection := by
  ext z i; cases i <;> rfl
@[simp] theorem coupledReflection_apply_apply (z : QuarticPhase) :
    coupledReflection (coupledReflection z) = z := by ext i; cases i <;> simp
theorem quarticSymplecticForm_coupledReflection (u v : QuarticPhase) :
    quarticSymplecticForm (coupledReflection u) (coupledReflection v) =
      quarticSymplecticForm u v := by
  simp only [quarticSymplecticForm_apply, coupledReflection_ofLp_inl, coupledReflection_ofLp_inr]
  ring
@[simp] theorem coupledHam_coupledReflection (eps : ℝ) (z : QuarticPhase) :
    coupledHam eps 0 (coupledReflection z) = coupledHam eps 0 z := by
  simp [coupledHam_def, quarticHypHam_def]; ring
theorem coupledHamiltonianVF_coupledReflection (eps : ℝ) (z : QuarticPhase) :
    coupledHamiltonianVF eps 0 (coupledReflection z) =
      coupledReflection (coupledHamiltonianVF eps 0 z) := by
  ext i; rcases i with i | i <;> fin_cases i <;> simp; ring

theorem flowOfLipschitz_coupledReflection {X : QuarticPhase → QuarticPhase} {K : ℝ≥0}
    (hX : LipschitzWith K X) (hsym : ∀ z, X (coupledReflection z) = coupledReflection (X z))
    (t : ℝ) (z : QuarticPhase) :
    TauCeti.flowOfLipschitz X hX t (coupledReflection z) =
      coupledReflection (TauCeti.flowOfLipschitz X hX t z) := by
  let γ : ℝ → QuarticPhase := fun s ↦ coupledReflection (TauCeti.flowOfLipschitz X hX s z)
  have hγ : ∀ s, HasDerivAt γ (X (γ s)) s := fun s ↦
    (coupledReflection.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      s (TauCeti.hasDerivAt_flowOfLipschitz hX z s)).congr_deriv (by simp [γ, hsym])
  simpa [TauCeti.flowOfLipschitz_apply, γ] using (TauCeti.eq_flowOfLipschitz hX hγ t).symm

theorem hamiltonianVectorField_coupledReflection {G : QuarticPhase → ℝ}
    (hG : Differentiable ℝ G) (hsym : ∀ z, G (coupledReflection z) = G z) (z : QuarticPhase) :
    quarticSymplecticForm.hamiltonianVectorField G (coupledReflection z) =
      coupledReflection (quarticSymplecticForm.hamiltonianVectorField G z) := by
  set X := quarticSymplecticForm.hamiltonianVectorField G
  symm; rw [quarticSymplecticForm.eq_hamiltonianVectorField_iff]; intro v
  have hcomp := (hG (coupledReflection z)).hasFDerivAt.comp z
    coupledReflection.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  rw [show (G ∘ ⇑coupledReflection) = G from funext hsym] at hcomp
  have hv := quarticSymplecticForm_coupledReflection (X z) (coupledReflection v)
  rw [coupledReflection_apply_apply] at hv
  rw [hv, quarticSymplecticForm.apply_hamiltonianVectorField, hcomp.fderiv]; simp

theorem hamiltonianFlow_coupledReflection {G : QuarticPhase → ℝ} {K : ℝ≥0}
    (hG : Differentiable ℝ G)
    (hX : LipschitzWith K (quarticSymplecticForm.hamiltonianVectorField G))
    (hsym : ∀ z, G (coupledReflection z) = G z) (t : ℝ) (z : QuarticPhase) :
    quarticSymplecticForm.hamiltonianFlow G hX t (coupledReflection z) =
      coupledReflection (quarticSymplecticForm.hamiltonianFlow G hX t z) := by
  rw [quarticSymplecticForm.hamiltonianFlow_eq]
  exact flowOfLipschitz_coupledReflection hX
    (hamiltonianVectorField_coupledReflection hG hsym) t z

theorem autoLagrangianBetweenness_coupledReflection {φ : ℝ → QuarticPhase → QuarticPhase}
    (heq : ∀ t z, φ t (coupledReflection z) = coupledReflection (φ t z))
    (z : QuarticPhase) (τ : ℝ) :
    autoLagrangianBetweenness φ (coupledReflection z) τ = autoLagrangianBetweenness φ z τ := by
  have h := autoLagrangianBetweenness_conj_isometry coupledReflection φ z τ
  rwa [show (fun t y ↦ coupledReflection (φ t (coupledReflection.symm y))) = φ from by
    ext t y; rw [coupledReflection_symm_eq, heq t y, coupledReflection_apply_apply]] at h

/-! ### Symmetrized Cutoff Flow, Continuity, and Positivity -/

/-- Symmetrized smooth cutoff bump function equal to `1` on `closedBall 0 (max R 1)`. -/
noncomputable def coupledCutoffBump (R : ℝ) : ContDiffBump (0 : QuarticPhase) :=
  ⟨max R 1, max R 1 + 1, by positivity, lt_add_one _⟩

/-- Symmetrized cutoff Hamiltonian agreeing with `coupledHam eps eta` on
`closedBall 0 (max R 1)`, reflection-invariant when `eta = 0`. -/
noncomputable def coupledCutoffHam (eps eta R : ℝ) (z : QuarticPhase) : ℝ :=
  ((coupledCutoffBump R z + coupledCutoffBump R (coupledReflection z)) / 2) *
    coupledHam eps eta z
theorem coupledCutoffHam_def (eps eta R : ℝ) (z : QuarticPhase) :
    coupledCutoffHam eps eta R z =
      ((coupledCutoffBump R z + coupledCutoffBump R (coupledReflection z)) / 2) *
        coupledHam eps eta z := by rw [coupledCutoffHam]
@[simp] theorem coupledCutoffHam_coupledReflection (eps R : ℝ) (z : QuarticPhase) :
    coupledCutoffHam eps 0 R (coupledReflection z) = coupledCutoffHam eps 0 R z := by
  simp only [coupledCutoffHam_def, coupledReflection_apply_apply, coupledHam_coupledReflection]
  ring
theorem contDiff_coupledCutoffHam_nat (eps eta R : ℝ) (n : ℕ) :
    ContDiff ℝ (n : WithTop ℕ∞) (coupledCutoffHam eps eta R) := by
  have hb : ContDiff ℝ (n : WithTop ℕ∞) (coupledCutoffBump R) :=
    (coupledCutoffBump R).contDiff (n := (n : ℕ∞))
  exact (((hb.add (hb.comp
    coupledReflection.toContinuousLinearEquiv.toContinuousLinearMap.contDiff)).div_const 2).mul
    (contDiff_coupledHam eps eta _))
theorem hasCompactSupport_coupledCutoffHam (eps eta R : ℝ) :
    HasCompactSupport (coupledCutoffHam eps eta R) := by
  have hb := (coupledCutoffBump R).hasCompactSupport.add
    ((coupledCutoffBump R).hasCompactSupport.comp_isClosedEmbedding
      coupledReflection.toHomeomorph.isClosedEmbedding)
  exact (by simpa [Function.comp_def] using hb.comp_left (g := fun y : ℝ ↦ y / 2) (zero_div 2) :
    HasCompactSupport
      (fun z ↦ (coupledCutoffBump R z + coupledCutoffBump R (coupledReflection z)) / 2)).mul_right
private theorem exists_lipschitz_coupledCutoffVF (eps eta R : ℝ) :
    ∃ K, LipschitzWith K
      (quarticSymplecticForm.hamiltonianVectorField (coupledCutoffHam eps eta R)) :=
  quarticSymplecticForm.exists_lipschitzWith_hamiltonianVectorField
    (contDiff_coupledCutoffHam_nat eps eta R 2) (hasCompactSupport_coupledCutoffHam eps eta R)

/-- Global cutoff Hamiltonian flow for the coupled 2-DOF model. -/
noncomputable def coupledCutoffFlow (eps eta R : ℝ) : Flow ℝ QuarticPhase :=
  quarticSymplecticForm.hamiltonianFlow (coupledCutoffHam eps eta R)
    (exists_lipschitz_coupledCutoffVF eps eta R).choose_spec
theorem coupledCutoffFlow_coupledReflection (eps R t : ℝ) (z : QuarticPhase) :
    coupledCutoffFlow eps 0 R t (coupledReflection z) =
      coupledReflection (coupledCutoffFlow eps 0 R t z) :=
  hamiltonianFlow_coupledReflection
    ((contDiff_coupledCutoffHam_nat eps 0 R 1).differentiable (by norm_num))
    (exists_lipschitz_coupledCutoffVF eps 0 R).choose_spec
    (coupledCutoffHam_coupledReflection eps R) t z
theorem autoLagrangianBetweenness_coupledCutoffFlow_reflection (eps R : ℝ) (z : QuarticPhase)
    (τ : ℝ) :
    autoLagrangianBetweenness (coupledCutoffFlow eps 0 R) (coupledReflection z) τ =
      autoLagrangianBetweenness (coupledCutoffFlow eps 0 R) z τ :=
  autoLagrangianBetweenness_coupledReflection (coupledCutoffFlow_coupledReflection eps R) z τ
theorem coupledCutoffFlow_periodicOrbit (eps eta R : ℝ) (hR : 1 < R) (t : ℝ) :
    coupledCutoffFlow eps eta R t (coupledPeriodicOrbit 0) = coupledPeriodicOrbit t := by
  set X := quarticSymplecticForm.hamiltonianVectorField (coupledCutoffHam eps eta R)
  let B := coupledCutoffBump R
  have hPO : ∀ s, HasDerivAt coupledPeriodicOrbit (X (coupledPeriodicOrbit s)) s := fun s ↦ by
    have hmem : coupledPeriodicOrbit s ∈ Metric.ball (0 : QuarticPhase) B.rIn := by
      simp [B, coupledCutoffBump, dist_zero_right, norm_coupledPeriodicOrbit, hR]
    have href : coupledReflection (coupledPeriodicOrbit s) ∈
        Metric.ball (0 : QuarticPhase) B.rIn := by
      simpa [Metric.mem_ball, dist_zero_right, coupledReflection.norm_map] using hmem
    have hev :
        coupledCutoffHam eps eta R =ᶠ[𝓝 (coupledPeriodicOrbit s)] coupledHam eps eta := by
      filter_upwards [B.eventuallyEq_one_of_mem_ball hmem,
        coupledReflection.continuous.continuousAt.preimage_mem_nhds
          (B.eventuallyEq_one_of_mem_ball href)] with w hw1 hw2
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Pi.one_apply] at hw1 hw2
      simp [coupledCutoffHam_def, B, hw1, hw2]
    rw [show X (coupledPeriodicOrbit s) =
        coupledHamiltonianVF eps eta (coupledPeriodicOrbit s) from
      (quarticSymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq hev).trans
        (quarticSymplecticForm_hamiltonianVectorField_coupledHam eps eta _)]
    exact hasDerivAt_coupledPeriodicOrbit eps eta s
  rw [coupledCutoffFlow, quarticSymplecticForm.hamiltonianFlow_eq]
  exact (TauCeti.eq_flowOfLipschitz
    (exists_lipschitz_coupledCutoffVF eps eta R).choose_spec hPO t).symm

private lemma coupledCutoffHam_eventuallyEq_of_norm_lt (eps eta R : ℝ) {w : QuarticPhase}
    (hw : ‖w‖ < max R 1) : coupledCutoffHam eps eta R =ᶠ[𝓝 w] coupledHam eps eta := by
  let B := coupledCutoffBump R
  have hmem : w ∈ Metric.ball (0 : QuarticPhase) B.rIn := by
    simpa [B, coupledCutoffBump, dist_zero_right] using hw
  have href : coupledReflection w ∈ Metric.ball (0 : QuarticPhase) B.rIn := by
    simpa [Metric.mem_ball, dist_zero_right, coupledReflection.norm_map] using hmem
  filter_upwards [B.eventuallyEq_one_of_mem_ball hmem,
    coupledReflection.continuous.continuousAt.preimage_mem_nhds
      (B.eventuallyEq_one_of_mem_ball href)] with u hu1 hu2
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Pi.one_apply] at hu1 hu2
  simp [coupledCutoffHam_def, B, hu1, hu2]

/-- Whenever `‖coupledCutoffFlow eps eta R t z‖ < max R 1`, the cutoff flow solves the uncut
coupled Hamiltonian ODE `ż = coupledHamiltonianVF eps eta z` at time `t`. -/
theorem coupledCutoffFlow_hasDerivAt_of_norm_lt {eps eta R t : ℝ} {z : QuarticPhase}
    (ht : ‖coupledCutoffFlow eps eta R t z‖ < max R 1) :
    HasDerivAt (fun s ↦ coupledCutoffFlow eps eta R s z)
      (coupledHamiltonianVF eps eta (coupledCutoffFlow eps eta R t z)) t := by
  have hX := (exists_lipschitz_coupledCutoffVF eps eta R).choose_spec
  have hd := quarticSymplecticForm.hasDerivAt_hamiltonianFlow (coupledCutoffHam eps eta R) hX z t
  have heq : quarticSymplecticForm.hamiltonianFlow (coupledCutoffHam eps eta R) hX =
      coupledCutoffFlow eps eta R := by rw [coupledCutoffFlow]
  have hev := coupledCutoffHam_eventuallyEq_of_norm_lt eps eta R ht
  rwa [heq, quarticSymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq hev,
    quarticSymplecticForm_hamiltonianVectorField_coupledHam] at hd

private lemma exists_nhds_continuous_tube {Y : Type*} [TopologicalSpace Y]
    {g : ℝ → Y → ℝ} (hg : Continuous (fun p : ℝ × Y ↦ g p.1 p.2)) {y₀ : Y} {τ R : ℝ}
    (h_orbit : ∀ t ∈ Set.Icc (-|τ|) |τ|, g t y₀ < R) :
    ∃ U ∈ 𝓝 y₀, ∀ z ∈ U, ∀ t ∈ Set.Icc (-|τ|) |τ|, g t z < R := by
  have hcov : ∀ t ∈ Set.Icc (-|τ|) |τ|,
      ∃ u ∈ 𝓝 t, ∃ v ∈ 𝓝 y₀, ∀ s ∈ u, ∀ z ∈ v, g s z < R := by
    intro t ht
    have hcont : ContinuousAt (fun p : ℝ × Y ↦ g p.1 p.2) (t, y₀) := hg.continuousAt
    have hp : (fun p : ℝ × Y ↦ g p.1 p.2) ⁻¹' Set.Iio R ∈ 𝓝 t ×ˢ 𝓝 y₀ := by
      rw [← nhds_prod_eq]
      exact hcont.preimage_mem_nhds (Iio_mem_nhds (h_orbit t ht))
    obtain ⟨u, hu, v, hv, huv⟩ := Filter.mem_prod_iff.mp hp
    exact ⟨u, hu, v, hv, fun s hs z hz ↦ huv (Set.mk_mem_prod hs hz)⟩
  choose! u hu v hv huv using hcov
  obtain ⟨F, hF_sub, hF_cov⟩ := isCompact_Icc.elim_nhds_subcover u hu
  refine ⟨⋂ t ∈ F, v t, (Filter.biInter_finset_mem F).mpr fun t ht ↦ hv t (hF_sub t ht),
    fun z hz t ht ↦ ?_⟩
  obtain ⟨t₀, ht₀, hmem⟩ := Set.mem_iUnion₂.mp (hF_cov ht)
  exact huv t₀ (hF_sub t₀ ht₀) t hmem z (Set.mem_iInter₂.mp hz t₀ ht₀)

/-- For `1 < R` and any `τ : ℝ`, there is a neighborhood `U` of `coupledPeriodicOrbit 0` on
which `coupledCutoffFlow eps eta R` solves the uncut coupled Hamiltonian ODE (Eq. 483) and
conserves `coupledHam eps eta` for all `t ∈ [-|τ|, |τ|]`. -/
theorem exists_nhds_coupledCutoffFlow_solves_coupledHamiltonianVF {eps eta R : ℝ}
    (hR : 1 < R) (τ : ℝ) :
    ∃ U ∈ 𝓝 (coupledPeriodicOrbit 0), ∀ z ∈ U, ∀ t ∈ Set.Icc (-|τ|) |τ|,
      ‖coupledCutoffFlow eps eta R t z‖ < R ∧
        HasDerivAt (fun s ↦ coupledCutoffFlow eps eta R s z)
          (coupledHamiltonianVF eps eta (coupledCutoffFlow eps eta R t z)) t ∧
        coupledHam eps eta (coupledCutoffFlow eps eta R t z) = coupledHam eps eta z := by
  have h_orbit : ∀ t ∈ Set.Icc (-|τ|) |τ|,
      ‖coupledCutoffFlow eps eta R t (coupledPeriodicOrbit 0)‖ < R := fun t _ ↦ by
    rw [coupledCutoffFlow_periodicOrbit eps eta R hR t, norm_coupledPeriodicOrbit]
    exact hR
  obtain ⟨U, hU, hball_all⟩ := exists_nhds_continuous_tube
    (g := fun s z ↦ ‖coupledCutoffFlow eps eta R s z‖)
    (continuous_norm.comp ((coupledCutoffFlow eps eta R).continuous continuous_fst continuous_snd))
    h_orbit
  refine ⟨U, hU, fun z hz t ht ↦ ?_⟩
  have hball : ‖coupledCutoffFlow eps eta R t z‖ < R := hball_all z hz t ht
  have hball0 : ‖z‖ < R := by
    have h0 : (0 : ℝ) ∈ Set.Icc (-|τ|) |τ| := ⟨neg_nonpos.mpr (abs_nonneg τ), abs_nonneg τ⟩
    have h := hball_all z hz 0 h0
    rwa [Flow.map_zero_apply] at h
  have hev_t := coupledCutoffHam_eventuallyEq_of_norm_lt eps eta R
    (hball.trans_le (le_max_left R 1))
  have hev_0 := coupledCutoffHam_eventuallyEq_of_norm_lt eps eta R
    (hball0.trans_le (le_max_left R 1))
  have hX := (exists_lipschitz_coupledCutoffVF eps eta R).choose_spec
  have hcons := quarticSymplecticForm.hamiltonianFlow_conserves (coupledCutoffHam eps eta R) hX t z
  have heq : quarticSymplecticForm.hamiltonianFlow (coupledCutoffHam eps eta R) hX =
      coupledCutoffFlow eps eta R := by rw [coupledCutoffFlow]
  rw [heq] at hcons
  refine ⟨hball, coupledCutoffFlow_hasDerivAt_of_norm_lt (hball.trans_le (le_max_left R 1)), ?_⟩
  rw [← hev_t.eq_of_nhds, ← hev_0.eq_of_nhds]
  exact hcons

theorem contDiff_coupledCutoffFlow_one (eps eta R : ℝ) :
    ContDiff ℝ 1 (Function.uncurry (coupledCutoffFlow eps eta R)) := by
  have hVF : ContDiff ℝ (0 + 1 : ℕ)
      (quarticSymplecticForm.hamiltonianVectorField (coupledCutoffHam eps eta R)) := by
    simpa using quarticSymplecticForm.contDiff_hamiltonianVectorField
      (contDiff_coupledCutoffHam_nat eps eta R 2)
  simpa [coupledCutoffFlow, quarticSymplecticForm.hamiltonianFlow_eq] using
    TauCeti.contDiff_flowOfLipschitz 0 _
      (exists_lipschitz_coupledCutoffVF eps eta R).choose_spec hVF
theorem continuous_fderiv_coupledCutoffFlow (eps eta R : ℝ) :
    Continuous (fun p : ℝ × QuarticPhase ↦ fderiv ℝ (coupledCutoffFlow eps eta R p.1) p.2) := by
  have hcd : ContDiff ℝ 1
      (Function.uncurry fun p : ℝ × QuarticPhase ↦ coupledCutoffFlow eps eta R p.1) :=
    (contDiff_coupledCutoffFlow_one eps eta R).comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact Continuous.fderiv_one hcd continuous_snd
theorem continuous_autoLagrangianBetweenness_coupledCutoffFlow (eps eta R τ : ℝ) :
    Continuous (fun z : QuarticPhase ↦
      autoLagrangianBetweenness (coupledCutoffFlow eps eta R) z τ) := by
  set φ := coupledCutoffFlow eps eta R
  set K := (exists_lipschitz_coupledCutoffVF eps eta R).choose
  have hX : LipschitzWith K
      (quarticSymplecticForm.hamiltonianVectorField (coupledCutoffHam eps eta R)) :=
    (exists_lipschitz_coupledCutoffVF eps eta R).choose_spec
  have hfd := continuous_fderiv_coupledCutoffFlow eps eta R
  have hcont_split : Continuous (fun p : ℝ × QuarticPhase ↦ autoSplitProduct φ p.2 p.1 τ) := by
    simp_rw [autoSplitProduct_def, autoStretchBwd_def, autoStretchFwd_def, autoTangentMap_def,
      sigmaMax_def]
    refine (continuous_norm.comp (hfd.comp ((continuous_fst.neg).prodMk continuous_snd))).mul
      (continuous_norm.comp (hfd.comp ((continuous_const.sub continuous_fst).prodMk
        continuous_snd)))
  simp_rw [autoLagrangianBetweenness_def]
  refine Continuous.const_mul ?_ τ⁻¹
  refine intervalIntegral.continuous_of_dominated_interval
    (bound := fun _ ↦ Real.exp (2 * (K : ℝ) * |τ|)) ?_ ?_ intervalIntegrable_const ?_
  · intro z
    exact (hcont_split.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · intro z
    refine Eventually.of_forall fun s hs ↦ ?_
    have hs_le : |s| ≤ |τ| ∧ |τ - s| ≤ |τ| := by
      have hmem := Set.uIoc_subset_uIcc hs
      rcases le_total 0 τ with hτ | hτ
      · rw [Set.uIcc_of_le hτ] at hmem
        have hτa : |τ| = τ := abs_of_nonneg hτ
        exact ⟨abs_le.mpr ⟨by linarith [hmem.1, hτa], by linarith [hmem.2, hτa]⟩,
          abs_le.mpr ⟨by linarith [hmem.2, hτa], by linarith [hmem.1, hτa]⟩⟩
      · rw [Set.uIcc_of_ge hτ] at hmem
        have hτa : |τ| = -τ := abs_of_nonpos hτ
        exact ⟨abs_le.mpr ⟨by linarith [hmem.1, hτa], by linarith [hmem.2, hτa]⟩,
          abs_le.mpr ⟨by linarith [hmem.2, hτa], by linarith [hmem.1, hτa]⟩⟩
    have hb : autoStretchBwd φ z s ≤ Real.exp ((K : ℝ) * |τ|) := by
      rw [autoStretchBwd_def, autoTangentMap_def, sigmaMax_def,
        show φ = TauCeti.flowOfLipschitz _ hX from quarticSymplecticForm.hamiltonianFlow_eq _ hX]
      refine (TauCeti.norm_fderiv_flowOfLipschitz_le hX z (-s)).trans (Real.exp_le_exp.mpr ?_)
      rw [abs_neg]; exact mul_le_mul_of_nonneg_left hs_le.1 K.2
    have hf : autoStretchFwd φ z (τ - s) ≤ Real.exp ((K : ℝ) * |τ|) := by
      rw [autoStretchFwd_def, autoTangentMap_def, sigmaMax_def,
        show φ = TauCeti.flowOfLipschitz _ hX from quarticSymplecticForm.hamiltonianFlow_eq _ hX]
      refine (TauCeti.norm_fderiv_flowOfLipschitz_le hX z (τ - s)).trans (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_left hs_le.2 K.2
    rw [Real.norm_of_nonneg (autoSplitProduct_nonneg φ z s τ), autoSplitProduct_def]
    refine (mul_le_mul hb hf (by rw [autoStretchFwd_def]; exact sigmaMax_nonneg _)
      (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; ring_nf
  · refine Eventually.of_forall fun s _ ↦ ?_
    exact hcont_split.comp (continuous_const.prodMk continuous_id)
theorem pos_autoLagrangianBetweenness_coupledCutoffFlow (eps eta R : ℝ) (z : QuarticPhase)
    {τ : ℝ} (hτ : 0 < τ) :
    0 < autoLagrangianBetweenness (coupledCutoffFlow eps eta R) z τ := by
  set φ := coupledCutoffFlow eps eta R
  have hX := (exists_lipschitz_coupledCutoffVF eps eta R).choose_spec
  have hdiff (t : ℝ) : Differentiable ℝ (φ t) :=
    (quarticSymplecticForm.contDiff_hamiltonianFlow_apply (coupledCutoffHam eps eta R) 0 hX
      (contDiff_coupledCutoffHam_nat eps eta R 2) t).differentiable (by norm_num)
  have hsigma_pos (t : ℝ) : 0 < sigmaMax (autoTangentMap φ t z) := by
    rw [autoTangentMap_def, sigmaMax_def]
    have hcomp := φ.fderiv_neg_comp (hdiff (-t) (φ t z)) (hdiff t z)
    have h1 : (1 : ℝ) ≤ ‖fderiv ℝ (φ (-t)) (φ t z)‖ * ‖fderiv ℝ (φ t) z‖ := by
      calc (1 : ℝ) = ‖ContinuousLinearMap.id ℝ QuarticPhase‖ :=
            ContinuousLinearMap.norm_id.symm
        _ = ‖(fderiv ℝ (φ (-t)) (φ t z)).comp (fderiv ℝ (φ t) z)‖ := by rw [hcomp]
        _ ≤ ‖fderiv ℝ (φ (-t)) (φ t z)‖ * ‖fderiv ℝ (φ t) z‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
    by_contra! hle
    have hzero : ‖fderiv ℝ (φ t) z‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [hzero, mul_zero] at h1
    linarith
  have hcont_s : Continuous (fun s : ℝ ↦ autoSplitProduct φ z s τ) := by
    have hfd := continuous_fderiv_coupledCutoffFlow eps eta R
    simp_rw [autoSplitProduct_def, autoStretchBwd_def, autoStretchFwd_def, autoTangentMap_def,
      sigmaMax_def]
    exact (continuous_norm.comp (hfd.comp (continuous_neg.prodMk continuous_const))).mul
      (continuous_norm.comp (hfd.comp ((continuous_const.sub continuous_id).prodMk
        continuous_const)))
  rw [autoLagrangianBetweenness_def]
  refine mul_pos (inv_pos.mpr hτ) ?_
  refine intervalIntegral.intervalIntegral_pos_of_pos (hcont_s.intervalIntegrable 0 τ)
    (fun s ↦ ?_) hτ
  rw [autoSplitProduct_def, autoStretchBwd_def, autoStretchFwd_def]
  exact mul_pos (hsigma_pos (-s)) (hsigma_pos (τ - s))

/-! ### Energy Section, Continuity, and `η = 0` Evenness -/

/-- Positive `y`-branch on the `p_y = 0` energy section
`y^2/2 + (ε x^2 + η x^3) y + H_hyp(x, p_x) - E = 0`. -/
noncomputable def coupledSectionY (eps eta E x px : ℝ) : ℝ :=
  -(eps * x ^ 2 + eta * x ^ 3) +
    Real.sqrt ((eps * x ^ 2 + eta * x ^ 3) ^ 2 + 2 * (E - quarticHypHam (hypPairCLE (x, px))))
theorem coupledSectionY_def (eps eta E x px : ℝ) : coupledSectionY eps eta E x px =
    -(eps * x ^ 2 + eta * x ^ 3) + Real.sqrt ((eps * x ^ 2 + eta * x ^ 3) ^ 2 +
      2 * (E - quarticHypHam (hypPairCLE (x, px)))) := by
  rw [coupledSectionY]
@[simp] theorem coupledSectionY_neg (eps E x px : ℝ) :
    coupledSectionY eps 0 E (-x) (-px) = coupledSectionY eps 0 E x px := by
  simp only [coupledSectionY_def, quarticHypHam_def, hypPairCLE_ofLp_zero, hypPairCLE_ofLp_one]
  ring_nf
theorem coupledSectionY_zero (eps eta : ℝ) : coupledSectionY eps eta (1 / 2) 0 0 = 1 := by
  simp [coupledSectionY_def, quarticHypHam_def]
theorem coupledSectionY_pos_of_lt {eps eta E x px : ℝ}
    (h : quarticHypHam (hypPairCLE (x, px)) < E) : 0 < coupledSectionY eps eta E x px := by
  rw [coupledSectionY_def]
  have hsq : |eps * x ^ 2 + eta * x ^ 3| < Real.sqrt ((eps * x ^ 2 + eta * x ^ 3) ^ 2 +
      2 * (E - quarticHypHam (hypPairCLE (x, px)))) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith [le_abs_self (eps * x ^ 2 + eta * x ^ 3)]
theorem coupledSectionY_solves {eps eta E x px : ℝ}
    (h : quarticHypHam (hypPairCLE (x, px)) ≤ E) :
    coupledSectionY eps eta E x px ^ 2 / 2 +
      (eps * x ^ 2 + eta * x ^ 3) * coupledSectionY eps eta E x px +
      quarticHypHam (hypPairCLE (x, px)) - E = 0 := by
  rw [coupledSectionY_def]
  linear_combination (1 / 2 : ℝ) * Real.sq_sqrt
    (by nlinarith [sq_nonneg (eps * x ^ 2 + eta * x ^ 3)] :
      0 ≤ (eps * x ^ 2 + eta * x ^ 3) ^ 2 + 2 * (E - quarticHypHam (hypPairCLE (x, px))))
theorem coupledSectionY_eq_of_pos {eps eta E x px y : ℝ}
    (h : quarticHypHam (hypPairCLE (x, px)) < E) (hy : 0 < y)
    (heq : y ^ 2 / 2 + (eps * x ^ 2 + eta * x ^ 3) * y +
      quarticHypHam (hypPairCLE (x, px)) - E = 0) :
    y = coupledSectionY eps eta E x px := by
  have hsq : (y + (eps * x ^ 2 + eta * x ^ 3)) ^ 2 =
      Real.sqrt ((eps * x ^ 2 + eta * x ^ 3) ^ 2 +
        2 * (E - quarticHypHam (hypPairCLE (x, px)))) ^ 2 := by
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg (eps * x ^ 2 + eta * x ^ 3)])]; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · rw [coupledSectionY_def]; linarith
  · have hlt : |eps * x ^ 2 + eta * x ^ 3| < Real.sqrt ((eps * x ^ 2 + eta * x ^ 3) ^ 2 +
        2 * (E - quarticHypHam (hypPairCLE (x, px)))) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith [neg_le_abs (eps * x ^ 2 + eta * x ^ 3)]
theorem continuous_coupledSectionY (eps eta E : ℝ) :
    Continuous (fun q : ℝ × ℝ ↦ coupledSectionY eps eta E q.1 q.2) := by
  simp_rw [coupledSectionY_def]
  have hc : Continuous (fun q : ℝ × ℝ ↦ eps * q.1 ^ 2 + eta * q.1 ^ 3) := by fun_prop
  have hH : Continuous (fun q : ℝ × ℝ ↦ quarticHypHam (hypPairCLE q)) :=
    (contDiff_quarticHypHam 0).continuous.comp hypPairCLE.continuous
  exact hc.neg.add (Real.continuous_sqrt.comp ((hc.pow 2).add (continuous_const.mul
    (continuous_const.sub hH))))

/-- Lift `(x, p_x) ∈ HypPhase` onto the `p_y = 0` positive-`y` energy section. -/
noncomputable def coupledSectionLift (eps eta E : ℝ) (w : HypPhase) : QuarticPhase :=
  quarticPairCLE (w, hypPairCLE (coupledSectionY eps eta E (w.ofLp 0) (w.ofLp 1), 0))
theorem coupledSectionLift_def (eps eta E : ℝ) (w : HypPhase) : coupledSectionLift eps eta E w =
    quarticPairCLE (w, hypPairCLE (coupledSectionY eps eta E (w.ofLp 0) (w.ofLp 1), 0)) := by
  rw [coupledSectionLift]
theorem coupledSectionLift_zero (eps eta : ℝ) :
    coupledSectionLift eps eta (1 / 2) 0 = coupledPeriodicOrbit 0 := by
  simp [coupledSectionLift_def, coupledPeriodicOrbit_def, coupledSectionY_def, quarticHypHam_def]
theorem coupledHam_coupledSectionLift {eps eta E : ℝ} {w : HypPhase}
    (hw : quarticHypHam w ≤ E) :
    coupledHam eps eta (coupledSectionLift eps eta E w) = E := by
  have hw' : hypPairCLE (w.ofLp 0, w.ofLp 1) = w := by
    rw [← hypPairCLE_symm_apply, hypPairCLE.apply_symm_apply]
  have hsol := coupledSectionY_solves (eps := eps) (eta := eta) (hw'.symm ▸ hw)
  rw [hw'] at hsol
  rw [coupledSectionLift_def, coupledHam_quarticPairCLE, quarticCenHam_def, hypPairCLE_ofLp_zero,
    hypPairCLE_ofLp_one]; dsimp only
  linear_combination hsol
theorem coupledSectionLift_neg (eps E : ℝ) (w : HypPhase) :
    coupledSectionLift eps 0 E (-w) = coupledReflection (coupledSectionLift eps 0 E w) := by
  rw [coupledSectionLift_def, coupledSectionLift_def, coupledReflection_def,
    quarticHypProj_quarticPairCLE, quarticCenProj_quarticPairCLE]; simp [coupledSectionY_neg]
theorem continuous_coupledSectionLift (eps eta E : ℝ) :
    Continuous (coupledSectionLift eps eta E) := by
  have h0 : Continuous (fun w : HypPhase ↦ w.ofLp 0) := by
    rw [show (fun w : HypPhase ↦ w.ofLp 0) = hypCoord 0 from
      funext fun w ↦ (hypCoord_apply 0 w).symm]
    exact (hypCoord 0).continuous
  have h1 : Continuous (fun w : HypPhase ↦ w.ofLp 1) := by
    rw [show (fun w : HypPhase ↦ w.ofLp 1) = hypCoord 1 from
      funext fun w ↦ (hypCoord_apply 1 w).symm]
    exact (hypCoord 1).continuous
  have hY : Continuous (fun w : HypPhase ↦ coupledSectionY eps eta E (w.ofLp 0) (w.ofLp 1)) :=
    (continuous_coupledSectionY eps eta E).comp (h0.prodMk h1)
  rw [show coupledSectionLift eps eta E = fun w ↦
      quarticPairCLE (w, hypPairCLE (coupledSectionY eps eta E (w.ofLp 0) (w.ofLp 1), 0)) from
    funext (coupledSectionLift_def eps eta E)]
  exact quarticPairCLE.continuous.comp
    (continuous_id.prodMk (hypPairCLE.continuous.comp (hY.prodMk continuous_const)))
theorem continuousAt_coupledSectionLift (eps eta E : ℝ) (w : HypPhase) :
    ContinuousAt (coupledSectionLift eps eta E) w :=
  (continuous_coupledSectionLift eps eta E).continuousAt
theorem continuous_autoLagrangianBetweenness_coupledSection (eps eta R E τ : ℝ) :
    Continuous (fun q : ℝ × ℝ ↦
      autoLagrangianBetweenness (coupledCutoffFlow eps eta R)
        (coupledSectionLift eps eta E (hypPairCLE q)) τ) :=
  (continuous_autoLagrangianBetweenness_coupledCutoffFlow eps eta R τ).comp
    ((continuous_coupledSectionLift eps eta E).comp hypPairCLE.continuous)
theorem pos_autoLagrangianBetweenness_coupledSection_zero (eps eta R : ℝ) {τ : ℝ}
    (hτ : 0 < τ) :
    0 < autoLagrangianBetweenness (coupledCutoffFlow eps eta R)
      (coupledSectionLift eps eta (1 / 2) (hypPairCLE (0, 0))) τ :=
  pos_autoLagrangianBetweenness_coupledCutoffFlow eps eta R _ hτ

/-- For `1 < R` and any `τ : ℝ`, near `(0, 0)` the energy-section lift
`coupledSectionLift eps eta (1 / 2)` evolves under `coupledCutoffFlow eps eta R` as an exact
solution of the uncut coupled Hamiltonian ODE (Eq. 483) at energy `E = 1 / 2` over
`[-|τ|, |τ|]`. -/
theorem coupledCutoffFlow_section_solves_coupledHamiltonianVF {eps eta R : ℝ}
    (hR : 1 < R) (τ : ℝ) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)),
      ∀ t ∈ Set.Icc (-|τ|) |τ|,
        HasDerivAt (fun s ↦ coupledCutoffFlow eps eta R s
            (coupledSectionLift eps eta (1 / 2) (hypPairCLE q)))
          (coupledHamiltonianVF eps eta (coupledCutoffFlow eps eta R t
            (coupledSectionLift eps eta (1 / 2) (hypPairCLE q)))) t ∧
        coupledHam eps eta (coupledCutoffFlow eps eta R t
          (coupledSectionLift eps eta (1 / 2) (hypPairCLE q))) = 1 / 2 := by
  obtain ⟨U, hU, hsol⟩ := exists_nhds_coupledCutoffFlow_solves_coupledHamiltonianVF
    (eps := eps) (eta := eta) hR τ
  have hcont_lift : ContinuousAt
      (fun q : ℝ × ℝ ↦ coupledSectionLift eps eta (1 / 2) (hypPairCLE q)) (0, 0) :=
    ((continuous_coupledSectionLift eps eta (1 / 2)).comp hypPairCLE.continuous).continuousAt
  have hmem_U : ∀ᶠ q : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)),
      coupledSectionLift eps eta (1 / 2) (hypPairCLE q) ∈ U := by
    refine hcont_lift.preimage_mem_nhds ?_
    rw [show hypPairCLE ((0 : ℝ), (0 : ℝ)) = 0 from hypPairCLE.map_zero, coupledSectionLift_zero]
    exact hU
  have hcont_ham : Continuous (fun q : ℝ × ℝ ↦ quarticHypHam (hypPairCLE q)) :=
    (contDiff_quarticHypHam 0).continuous.comp hypPairCLE.continuous
  have hlt_E : ∀ᶠ q : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)),
      quarticHypHam (hypPairCLE q) < 1 / 2 :=
    (isOpen_lt hcont_ham continuous_const).mem_nhds (by simp [quarticHypHam_def])
  filter_upwards [hmem_U, hlt_E] with q hqU hqE t ht
  have hst := hsol _ hqU t ht
  exact ⟨hst.2.1, hst.2.2.trans (coupledHam_coupledSectionLift hqE.le)⟩

/-- On the `η = 0` positive-`y` energy section (`quarticHypHam w < E`), points have `0 < y` and
lie on `coupledHam = E`, and Lagrangian betweenness is even in `(x, p_x)`. -/
theorem autoLagrangianBetweenness_coupledSection_even {φ : ℝ → QuarticPhase → QuarticPhase}
    (heq : ∀ t z, φ t (coupledReflection z) = coupledReflection (φ t z))
    (eps : ℝ) {E : ℝ} (τ : ℝ) {w : HypPhase} (hw : quarticHypHam w < E) :
    autoLagrangianBetweenness φ (coupledSectionLift eps 0 E (-w)) τ =
        autoLagrangianBetweenness φ (coupledSectionLift eps 0 E w) τ ∧
      0 < coupledSectionY eps 0 E (w.ofLp 0) (w.ofLp 1) ∧
      coupledHam eps 0 (coupledSectionLift eps 0 E w) = E := by
  have hw' : quarticHypHam (hypPairCLE (w.ofLp 0, w.ofLp 1)) < E := by
    rw [← hypPairCLE_symm_apply, hypPairCLE.apply_symm_apply]
    exact hw
  refine ⟨?_, coupledSectionY_pos_of_lt hw', coupledHam_coupledSectionLift hw.le⟩
  rw [coupledSectionLift_neg]
  exact autoLagrangianBetweenness_coupledReflection heq (coupledSectionLift eps 0 E w) τ

private lemma fderiv_zero_of_even {E_sp : Type*} [NormedAddCommGroup E_sp] [NormedSpace ℝ E_sp]
    {f : E_sp → ℝ} (hd : DifferentiableAt ℝ f 0)
    (heven : ∀ᶠ w in 𝓝 (0 : E_sp), f (-w) = f w) : fderiv ℝ f 0 = 0 := by
  have hneg : HasFDerivAt (fun w : E_sp ↦ f (-w))
      ((fderiv ℝ f 0).comp (-ContinuousLinearMap.id ℝ E_sp)) 0 :=
    (by simpa using hd.hasFDerivAt : HasFDerivAt f (fderiv ℝ f 0) (-0 : E_sp)).comp 0
      (-ContinuousLinearMap.id ℝ E_sp).hasFDerivAt
  have hneg' : HasFDerivAt f (-(fderiv ℝ f 0)) 0 := by
    refine (hneg.congr_of_eventuallyEq ?_).congr_fderiv (by simp)
    filter_upwards [heven] with w hw
    exact hw.symm
  have hcomp : fderiv ℝ f 0 = -(fderiv ℝ f 0) := hd.hasFDerivAt.unique hneg'
  ext v; have hv := DFunLike.congr_fun hcomp v; rw [neg_apply] at hv
  change (fderiv ℝ f 0) v = 0; linarith

/-- Vanishing Fréchet derivative of LB at `(0, 0)` on the `η = 0` positive-energy section
(`0 < E`, `y > 0`, `H = E`), given differentiability at `(0, 0)` (forbids `O(δ)` terms). -/
theorem fderiv_autoLagrangianBetweenness_coupledSection_zero {φ : ℝ → QuarticPhase → QuarticPhase}
    (heq : ∀ t z, φ t (coupledReflection z) = coupledReflection (φ t z))
    (eps : ℝ) {E : ℝ} (hE : 0 < E) (τ : ℝ)
    (hdiff : DifferentiableAt ℝ
      (fun w ↦ autoLagrangianBetweenness φ (coupledSectionLift eps 0 E w) τ) 0) :
    fderiv ℝ (fun w ↦ autoLagrangianBetweenness φ (coupledSectionLift eps 0 E w) τ) 0 = 0 := by
  have hU : {w : HypPhase | quarticHypHam w < E} ∈ 𝓝 (0 : HypPhase) :=
    (isOpen_lt (contDiff_quarticHypHam 0).continuous continuous_const).mem_nhds
      (by simpa using hE)
  refine fderiv_zero_of_even hdiff ?_
  filter_upwards [hU] with w hw
  exact (autoLagrangianBetweenness_coupledSection_even heq eps τ hw).1

theorem hasFDerivAt_autoLagrangianBetweenness_coupledSection_zero
    {φ : ℝ → QuarticPhase → QuarticPhase}
    (heq : ∀ t z, φ t (coupledReflection z) = coupledReflection (φ t z))
    {eps E τ : ℝ} (hE : 0 < E) {L : HypPhase →L[ℝ] ℝ}
    (hL : HasFDerivAt
      (fun w ↦ autoLagrangianBetweenness φ (coupledSectionLift eps 0 E w) τ) L 0) :
    L = 0 := by
  rw [← hL.fderiv]
  exact fderiv_autoLagrangianBetweenness_coupledSection_zero heq eps hE τ hL.differentiableAt

theorem fderiv_autoLagrangianBetweenness_coupledCutoffFlow_section_zero
    (eps R : ℝ) {E : ℝ} (hE : 0 < E) (τ : ℝ)
    (hdiff : DifferentiableAt ℝ
      (fun w ↦ autoLagrangianBetweenness (coupledCutoffFlow eps 0 R)
        (coupledSectionLift eps 0 E w) τ) 0) :
    fderiv ℝ (fun w ↦ autoLagrangianBetweenness (coupledCutoffFlow eps 0 R)
      (coupledSectionLift eps 0 E w) τ) 0 = 0 :=
  fderiv_autoLagrangianBetweenness_coupledSection_zero
    (coupledCutoffFlow_coupledReflection eps R) eps hE τ hdiff

/-! ### 3-DOF Mass-Scaled Jacobi HCN Hamiltonian (Section 5.1, Eqs. 557-562) -/

/-- Phase space `(q₁, q₂, γ, p₁, p₂, p_γ) ∈ ℝ⁶` for the 3-DOF planar HCN/CNH system. -/
abbrev HCNPhase : Type := EuclideanSpace ℝ (Fin 3 ⊕ Fin 3)

/-- Continuous linear assembly between `(q, p) : ℝ³ × ℝ³` and `HCNPhase`. -/
noncomputable def hcnPairCLE :
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] HCNPhase :=
  let e : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ] HCNPhase :=
    { toFun := fun p ↦ WithLp.toLp 2 (Sum.elim p.1.ofLp p.2.ofLp)
      invFun := fun z ↦
        (WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inl i)), WithLp.toLp 2 (fun j ↦ z.ofLp (Sum.inr j)))
      map_add' := fun _ _ ↦ by ext i; cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; cases i <;> rfl
      left_inv := fun _ ↦ by ext i <;> rfl, right_inv := fun _ ↦ by ext i; cases i <;> rfl }
  ⟨e, e.toLinearMap.continuous_of_finiteDimensional,
    e.symm.toLinearMap.continuous_of_finiteDimensional⟩
theorem hcnPairCLE_def (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hcnPairCLE p = WithLp.toLp 2 (Sum.elim p.1.ofLp p.2.ofLp) := by rw [hcnPairCLE]; rfl
@[simp] theorem hcnPairCLE_symm_fst_ofLp (z : HCNPhase) (i : Fin 3) :
    (hcnPairCLE.symm z).1.ofLp i = z.ofLp (Sum.inl i) := by rw [hcnPairCLE]; rfl
@[simp] theorem hcnPairCLE_symm_snd_ofLp (z : HCNPhase) (i : Fin 3) :
    (hcnPairCLE.symm z).2.ofLp i = z.ofLp (Sum.inr i) := by rw [hcnPairCLE]; rfl
/-- Canonical symplectic form `dq₁ ∧ dp₁ + dq₂ ∧ dp₂ + dγ ∧ dp_γ` on `HCNPhase`. -/
noncomputable def hcnSymplecticForm : TauCeti.SymplecticForm HCNPhase :=
  (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).transport hcnPairCLE.toLinearEquiv
@[simp] theorem hcnSymplecticForm_apply (u v : HCNPhase) :
    hcnSymplecticForm u v = ∑ i : Fin 3,
      (u.ofLp (Sum.inl i) * v.ofLp (Sum.inr i) - u.ofLp (Sum.inr i) * v.ofLp (Sum.inl i)) := by
  rw [hcnSymplecticForm]
  change TauCeti.stdSymplecticForm (hcnPairCLE.symm u) (hcnPairCLE.symm v) = _
  rw [TauCeti.stdSymplecticForm_apply, PiLp.inner_apply, PiLp.inner_apply,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, conj_trivial]; ring

/-- 3-DOF mass-scaled Jacobi HCN Hamiltonian (Eqs. 557-562). -/
noncomputable def hcnJacobiHam (μCN μHCN : ℝ) (V : ℝ → ℝ → ℝ → ℝ) (z : HCNPhase) : ℝ :=
  let q1 := z.ofLp (Sum.inl 0); let q2 := z.ofLp (Sum.inl 1); let gamma := z.ofLp (Sum.inl 2)
  let p1 := z.ofLp (Sum.inr 0); let p2 := z.ofLp (Sum.inr 1); let pGamma := z.ofLp (Sum.inr 2)
  (p1 ^ 2 + p2 ^ 2) / 2 + (1 / q1 ^ 2 + 1 / q2 ^ 2) * pGamma ^ 2 / 2 +
    V (q1 / Real.sqrt μCN) (q2 / Real.sqrt μHCN) gamma
theorem hcnJacobiHam_def (μCN μHCN : ℝ) (V : ℝ → ℝ → ℝ → ℝ) (z : HCNPhase) :
    hcnJacobiHam μCN μHCN V z =
      (z.ofLp (Sum.inr 0) ^ 2 + z.ofLp (Sum.inr 1) ^ 2) / 2 +
        (1 / z.ofLp (Sum.inl 0) ^ 2 + 1 / z.ofLp (Sum.inl 1) ^ 2) * z.ofLp (Sum.inr 2) ^ 2 / 2 +
        V (z.ofLp (Sum.inl 0) / Real.sqrt μCN) (z.ofLp (Sum.inl 1) / Real.sqrt μHCN)
          (z.ofLp (Sum.inl 2)) := by rw [hcnJacobiHam]
theorem hcnJacobiHam_of_jacobiScale {μCN μHCN rCN R : ℝ} (hμCN : 0 < μCN) (hμHCN : 0 < μHCN)
    (V : ℝ → ℝ → ℝ → ℝ) {z : HCNPhase} (hq1 : z.ofLp (Sum.inl 0) = Real.sqrt μCN * rCN)
    (hq2 : z.ofLp (Sum.inl 1) = Real.sqrt μHCN * R) :
    hcnJacobiHam μCN μHCN V z =
      (z.ofLp (Sum.inr 0) ^ 2 + z.ofLp (Sum.inr 1) ^ 2) / 2 +
        (1 / z.ofLp (Sum.inl 0) ^ 2 + 1 / z.ofLp (Sum.inl 1) ^ 2) * z.ofLp (Sum.inr 2) ^ 2 / 2 +
        V rCN R (z.ofLp (Sum.inl 2)) := by
  rw [hcnJacobiHam_def, hq1, hq2, mul_div_cancel_left₀ rCN (Real.sqrt_pos.mpr hμCN).ne',
    mul_div_cancel_left₀ R (Real.sqrt_pos.mpr hμHCN).ne']

private lemma contDiffAt_hcnKinetic {n : WithTop ℕ∞} {z : HCNPhase}
    (hq1 : z.ofLp (Sum.inl 0) ≠ 0) (hq2 : z.ofLp (Sum.inl 1) ≠ 0) :
    ContDiffAt ℝ n (fun w : HCNPhase ↦ (w.ofLp (Sum.inr 0) ^ 2 + w.ofLp (Sum.inr 1) ^ 2) / 2 +
      (1 / w.ofLp (Sum.inl 0) ^ 2 + 1 / w.ofLp (Sum.inl 1) ^ 2) * w.ofLp (Sum.inr 2) ^ 2 / 2)
        z := by
  let c (i : Fin 3 ⊕ Fin 3) : HCNPhase →L[ℝ] ℝ := EuclideanSpace.proj i
  have hc (i) : ContDiffAt ℝ n (c i) z := (c i).contDiff.contDiffAt
  exact (((((hc (Sum.inr 0)).pow 2).add ((hc (Sum.inr 1)).pow 2)).div_const (2 : ℝ)).add
    ((((((hc (Sum.inl 0)).pow 2).inv (pow_ne_zero 2 hq1)).add
      (((hc (Sum.inl 1)).pow 2).inv (pow_ne_zero 2 hq2))).mul
        ((hc (Sum.inr 2)).pow 2)).div_const (2 : ℝ))).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by simp [c, PiLp.proj_apply, one_div])
theorem contDiffAt_hcnJacobiHam {μCN μHCN : ℝ} (hμCN : 0 < μCN) (hμHCN : 0 < μHCN)
    {V : ℝ → ℝ → ℝ → ℝ} {n : WithTop ℕ∞} {z : HCNPhase}
    (hq1 : z.ofLp (Sum.inl 0) ≠ 0) (hq2 : z.ofLp (Sum.inl 1) ≠ 0)
    (hV : z.ofLp (Sum.inl 0) / Real.sqrt μCN ≠ 0 →
      z.ofLp (Sum.inl 1) / Real.sqrt μHCN ≠ 0 →
      ContDiffAt ℝ n (fun x : ℝ × ℝ × ℝ ↦ V x.1 x.2.1 x.2.2)
        (z.ofLp (Sum.inl 0) / Real.sqrt μCN, z.ofLp (Sum.inl 1) / Real.sqrt μHCN,
          z.ofLp (Sum.inl 2))) :
    ContDiffAt ℝ n (hcnJacobiHam μCN μHCN V) z := by
  let c (i : Fin 3 ⊕ Fin 3) : HCNPhase →L[ℝ] ℝ := EuclideanSpace.proj i
  have hc (i) : ContDiffAt ℝ n (c i) z := (c i).contDiff.contDiffAt
  have hrCN : z.ofLp (Sum.inl 0) / Real.sqrt μCN ≠ 0 :=
    div_ne_zero hq1 (Real.sqrt_pos.mpr hμCN).ne'
  have hR : z.ofLp (Sum.inl 1) / Real.sqrt μHCN ≠ 0 :=
    div_ne_zero hq2 (Real.sqrt_pos.mpr hμHCN).ne'
  have hpot := (hV hrCN hR).comp z (((hc (Sum.inl 0)).div_const (Real.sqrt μCN)).prodMk
    (((hc (Sum.inl 1)).div_const (Real.sqrt μHCN)).prodMk (hc (Sum.inl 2))))
  exact ((contDiffAt_hcnKinetic hq1 hq2).add hpot).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by simp [hcnJacobiHam_def, c, PiLp.proj_apply])
theorem differentiableAt_hcnJacobiHam {μCN μHCN : ℝ} (hμCN : 0 < μCN) (hμHCN : 0 < μHCN)
    {V : ℝ → ℝ → ℝ → ℝ} {z : HCNPhase}
    (hq1 : z.ofLp (Sum.inl 0) ≠ 0) (hq2 : z.ofLp (Sum.inl 1) ≠ 0)
    (hV : z.ofLp (Sum.inl 0) / Real.sqrt μCN ≠ 0 →
      z.ofLp (Sum.inl 1) / Real.sqrt μHCN ≠ 0 →
      DifferentiableAt ℝ (fun x : ℝ × ℝ × ℝ ↦ V x.1 x.2.1 x.2.2)
        (z.ofLp (Sum.inl 0) / Real.sqrt μCN, z.ofLp (Sum.inl 1) / Real.sqrt μHCN,
          z.ofLp (Sum.inl 2))) :
    DifferentiableAt ℝ (hcnJacobiHam μCN μHCN V) z := by
  let c (i : Fin 3 ⊕ Fin 3) : HCNPhase →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd (i) (r : ℝ) : DifferentiableAt ℝ (fun w ↦ c i w / r) z := by simp [div_eq_mul_inv]
  have hrCN : z.ofLp (Sum.inl 0) / Real.sqrt μCN ≠ 0 :=
    div_ne_zero hq1 (Real.sqrt_pos.mpr hμCN).ne'
  have hR : z.ofLp (Sum.inl 1) / Real.sqrt μHCN ≠ 0 :=
    div_ne_zero hq2 (Real.sqrt_pos.mpr hμHCN).ne'
  exact (((contDiffAt_hcnKinetic (n := 1) hq1 hq2).differentiableAt one_ne_zero).add
    ((hV hrCN hR).comp z ((hd (Sum.inl 0) (Real.sqrt μCN)).prodMk
      ((hd (Sum.inl 1) (Real.sqrt μHCN)).prodMk
        (c (Sum.inl 2)).differentiableAt)))).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by simp [hcnJacobiHam_def, c, PiLp.proj_apply])

/-- Conservation of `hcnJacobiHam` along integral curves avoiding `q₁ = 0` and `q₂ = 0`. -/
theorem hcnJacobiHam_conserved_of_hasDerivWithinAt {μCN μHCN : ℝ} (hμCN : 0 < μCN)
    (hμHCN : 0 < μHCN) {V : ℝ → ℝ → ℝ → ℝ}
    (hV : ∀ x : ℝ × ℝ × ℝ, x.1 ≠ 0 → x.2.1 ≠ 0 →
      DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ V p.1 p.2.1 p.2.2) x)
    {γ : ℝ → HCNPhase} {s : Set ℝ} (hs : IsPreconnected s)
    (hq : ∀ t ∈ s, (γ t).ofLp (Sum.inl 0) ≠ 0 ∧ (γ t).ofLp (Sum.inl 1) ≠ 0)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ
      (hcnSymplecticForm.hamiltonianVectorField (hcnJacobiHam μCN μHCN V) (γ t)) s t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    hcnJacobiHam μCN μHCN V (γ t) = hcnJacobiHam μCN μHCN V (γ t₀) :=
  hcnSymplecticForm.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField hs hγ
    (fun r hr ↦ differentiableAt_hcnJacobiHam hμCN hμHCN (hq r hr).1 (hq r hr).2
      fun h1 h2 ↦ hV _ h1 h2) ht₀ ht

end Papers.arxiv_2609_14378
