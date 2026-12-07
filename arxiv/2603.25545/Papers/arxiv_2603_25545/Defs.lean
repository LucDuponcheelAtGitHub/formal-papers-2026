module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. D. Appleby, Subham Pal,
   "Characterisation of Convergence, Boundedness and Unboundedness in Solutions of Second Order
   Linear Differential Equations", arXiv:2603.25545v1, https://arxiv.org/abs/2603.25545v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HurwitzISS
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Core Definitions, Fundamental Kernel, and Carathéodory Existence/Uniqueness (`arXiv:2603.25545`)

This module sets up the state-space carriers, companion system, fundamental matrix $\Phi(t)$,
impulse-response kernel $k(t) = \phi_{12}(t)$, averaging functionals ($y_1$, $y_2$, $f_\theta$,
$\delta f$, $F_{(\theta_1, \theta_2)}$), limsup functionals ($\bar{X}$, $\bar{Y}_2$, $\bar{F}$),
exponential decay and $L^1(0,\infty)$ bounds for $a > 0, b > 0$, half-line convolution lemmas, and
Carathéodory existence and uniqueness for $x''(t) + a x'(t) + b x(t) = f(t)$ under standard Lean
axioms.
-/

public section

open Filter MeasureTheory NormedSpace Set Topology
open scoped ENNReal ContDiff InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2603_25545

/-! ### 1. State Space, Companion Matrix, and Vector Embeddings -/

/-- Two-dimensional Euclidean state space `ℝ²` indexed by `Unit ⊕ Unit`. -/
abbrev StateSpace := EuclideanSpace ℝ (Unit ⊕ Unit)

/-- Companion matrix `[[0, 1], [-b, -a]]` associated with `x'' + a x' + b x = f`. -/
@[expose] def companionMatrix (a b : ℝ) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
  Matrix.dampedOscillatorMatrix Unit b a

/-- Definitional unfolding of `companionMatrix`. -/
theorem companionMatrix_def (a b : ℝ) :
    companionMatrix a b = Matrix.dampedOscillatorMatrix Unit b a := rfl

@[simp] theorem companionMatrix_apply_inl_inl (a b : ℝ) :
    companionMatrix a b (Sum.inl ()) (Sum.inl ()) = 0 := by simp [companionMatrix_def]

@[simp] theorem companionMatrix_apply_inl_inr (a b : ℝ) :
    companionMatrix a b (Sum.inl ()) (Sum.inr ()) = 1 := by simp [companionMatrix_def]

@[simp] theorem companionMatrix_apply_inr_inl (a b : ℝ) :
    companionMatrix a b (Sum.inr ()) (Sum.inl ()) = -b := by simp [companionMatrix_def]

@[simp] theorem companionMatrix_apply_inr_inr (a b : ℝ) :
    companionMatrix a b (Sum.inr ()) (Sum.inr ()) = -a := by simp [companionMatrix_def]

/-- Continuous linear operator on `StateSpace` induced by `companionMatrix a b`. -/
@[expose] noncomputable def companionCLM (a b : ℝ) : StateSpace →L[ℝ] StateSpace :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (companionMatrix a b)

/-- Definitional unfolding of `companionCLM`. -/
theorem companionCLM_def (a b : ℝ) :
    companionCLM a b = Matrix.toEuclideanCLM (𝕜 := ℝ) (companionMatrix a b) := rfl

@[simp] theorem companionCLM_apply_inl (a b : ℝ) (z : StateSpace) :
    companionCLM a b z (Sum.inl ()) = z (Sum.inr ()) := by
  rw [companionCLM_def, Matrix.toEuclideanCLM_apply_apply]; simp [Fintype.sum_sum_type]

@[simp] theorem companionCLM_apply_inr (a b : ℝ) (z : StateSpace) :
    companionCLM a b z (Sum.inr ()) = -b * z (Sum.inl ()) - a * z (Sum.inr ()) := by
  rw [companionCLM_def, Matrix.toEuclideanCLM_apply_apply]
  simp [Fintype.sum_sum_type, sub_eq_add_neg]

/-- Hurwitz stability characterization `0 < a ∧ 0 < b` for `companionCLM a b`. -/
theorem companionCLM_isHurwitzStable_iff (a b : ℝ) :
    (companionCLM a b).IsHurwitzStable ↔ 0 < a ∧ 0 < b := by
  rw [companionCLM_def, companionMatrix_def,
    Matrix.isHurwitzStable_toEuclideanCLM_dampedOscillatorMatrix_iff Unit, and_comm]

/-- Embed scalar position `x t` and velocity `v t` into `StateSpace`. -/
@[expose] noncomputable def stateVec (x v : ℝ → ℝ) (t : ℝ) : StateSpace :=
  WithLp.toLp 2 (Sum.elim (fun _ ↦ x t) (fun _ ↦ v t))

/-- Definitional unfolding of `stateVec`. -/
theorem stateVec_def (x v : ℝ → ℝ) (t : ℝ) :
    stateVec x v t = WithLp.toLp 2 (Sum.elim (fun _ ↦ x t) (fun _ ↦ v t)) := rfl

@[simp] theorem stateVec_apply_inl (x v : ℝ → ℝ) (t : ℝ) : stateVec x v t (Sum.inl ()) = x t := rfl
@[simp] theorem stateVec_apply_inr (x v : ℝ → ℝ) (t : ℝ) : stateVec x v t (Sum.inr ()) = v t := rfl
@[simp] theorem stateVec_zero (t : ℝ) : stateVec 0 0 t = 0 := by ext i; cases i <;> rfl

/-- Embed scalar forcing `f t` as `(0, f t)` in `StateSpace`. -/
@[expose] noncomputable def forcingVec (f : ℝ → ℝ) (t : ℝ) : StateSpace :=
  WithLp.toLp 2 (Sum.elim (fun _ ↦ (0 : ℝ)) (fun _ ↦ f t))

/-- Definitional unfolding of `forcingVec`. -/
theorem forcingVec_def (f : ℝ → ℝ) (t : ℝ) :
    forcingVec f t = WithLp.toLp 2 (Sum.elim (fun _ ↦ (0 : ℝ)) (fun _ ↦ f t)) := rfl

@[simp] theorem forcingVec_apply_inl (f : ℝ → ℝ) (t : ℝ) : forcingVec f t (Sum.inl ()) = 0 := rfl
@[simp] theorem forcingVec_apply_inr (f : ℝ → ℝ) (t : ℝ) : forcingVec f t (Sum.inr ()) = f t := rfl
theorem forcingVec_eq_stateVec (f : ℝ → ℝ) (t : ℝ) : forcingVec f t = stateVec 0 f t := rfl

private noncomputable def stateProj₁ : StateSpace →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single (Sum.inl ()) (1 : ℝ))

private lemma stateProj₁_apply (z : StateSpace) : stateProj₁ z = z (Sum.inl ()) := by
  simp [stateProj₁, EuclideanSpace.inner_single_left]

private noncomputable def stateProj₂ : StateSpace →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single (Sum.inr ()) (1 : ℝ))

private lemma stateProj₂_apply (z : StateSpace) : stateProj₂ z = z (Sum.inr ()) := by
  simp [stateProj₂, EuclideanSpace.inner_single_left]

private noncomputable def forcingEmb : ℝ →L[ℝ] StateSpace :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (Sum.inr ()) (1 : ℝ))

private lemma forcingEmb_apply (c : ℝ) : forcingEmb c = forcingVec (fun _ ↦ c) 0 := by
  ext i; cases i <;> simp [forcingEmb, forcingVec, EuclideanSpace.single]

private noncomputable def matEntryCLM (i j : Unit ⊕ Unit) :
    Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-! ### 2. Fundamental Matrix `Φ(t)` and Kernel `k(t)` -/

/-- Fundamental matrix `Φ(t) = exp(t A)` of the companion system. -/
@[expose] noncomputable def fundamentalMatrix (a b t : ℝ) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
  NormedSpace.exp (t • companionMatrix a b)

/-- Definitional unfolding of `fundamentalMatrix`. -/
theorem fundamentalMatrix_def (a b t : ℝ) :
    fundamentalMatrix a b t = NormedSpace.exp (t • companionMatrix a b) := rfl

@[simp] theorem fundamentalMatrix_zero (a b : ℝ) : fundamentalMatrix a b 0 = 1 := by
  simp [fundamentalMatrix_def]

/-- `toEuclideanCLM` intertwines `fundamentalMatrix a b t` with `exp (t • companionCLM a b)`. -/
theorem toEuclideanCLM_fundamentalMatrix (a b t : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (fundamentalMatrix a b t) =
      NormedSpace.exp (t • companionCLM a b) := by
  let e := Matrix.toEuclideanCLM (n := Unit ⊕ Unit) (𝕜 := ℝ)
  let eL : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ →L[ℝ] (StateSpace →L[ℝ] StateSpace) :=
    { toFun := e, map_add' := map_add e, map_smul' := map_smul e,
      cont := Matrix.continuous_toEuclideanCLM }
  have hsum : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (t • companionCLM a b) ^ n)
      (e (fundamentalMatrix a b t)) := by
    refine ((exp_series_hasSum_exp' (𝕂 := ℝ) (t • companionMatrix a b)).mapL eL).congr_fun
      fun n ↦ ?_
    change (n.factorial : ℝ)⁻¹ • (t • companionCLM a b) ^ n =
      e ((n.factorial : ℝ)⁻¹ • (t • companionMatrix a b) ^ n)
    rw [map_smul, map_pow, map_smul]; rfl
  exact hsum.unique (exp_series_hasSum_exp' (𝕂 := ℝ) (t • companionCLM a b))

/-- Smoothness of `fundamentalMatrix a b`. -/
theorem contDiff_fundamentalMatrix (a b : ℝ) (n : ℕ∞ω) : ContDiff ℝ n (fundamentalMatrix a b) :=
  (NormedSpace.contDiff_exp (𝕂 := ℝ)).comp (contDiff_id.smul contDiff_const)

/-- Matrix ODE `Φ'(t) = A Φ(t)`. -/
theorem hasDerivAt_fundamentalMatrix (a b t : ℝ) :
    HasDerivAt (fundamentalMatrix a b) (companionMatrix a b * fundamentalMatrix a b t) t := by
  have h1 : HasDerivAt (fundamentalMatrix a b) (fundamentalMatrix a b t * companionMatrix a b) t :=
    hasDerivAt_exp_smul_const (companionMatrix a b) t
  have hcomm : Commute (companionMatrix a b) (fundamentalMatrix a b t) :=
    (Commute.refl (companionMatrix a b)).smul_right t |>.exp_right
  rwa [← hcomm.eq] at h1

/-- Right-multiplication matrix ODE `Φ'(t) = Φ(t) A`. -/
theorem hasDerivAt_fundamentalMatrix_right (a b t : ℝ) :
    HasDerivAt (fundamentalMatrix a b) (fundamentalMatrix a b t * companionMatrix a b) t :=
  hasDerivAt_exp_smul_const (companionMatrix a b) t

private lemma hasDerivAt_fundamentalMatrix_entry (a b t : ℝ) (i j : Unit ⊕ Unit) :
    HasDerivAt (fun s ↦ fundamentalMatrix a b s i j)
      ((companionMatrix a b * fundamentalMatrix a b t) i j) t :=
  (matEntryCLM i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_fundamentalMatrix a b t)

private lemma hasDerivAt_fundamentalMatrix_entry_right (a b t : ℝ) (i j : Unit ⊕ Unit) :
    HasDerivAt (fun s ↦ fundamentalMatrix a b s i j)
      ((fundamentalMatrix a b t * companionMatrix a b) i j) t :=
  (matEntryCLM i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_fundamentalMatrix_right a b t)

/-- Impulse-response kernel `k(t) = Φ(t)₁₂`. -/
@[expose] noncomputable def kernelK (a b t : ℝ) : ℝ :=
  fundamentalMatrix a b t (Sum.inl ()) (Sum.inr ())

/-- Definitional unfolding of `kernelK`. -/
theorem kernelK_def (a b t : ℝ) :
    kernelK a b t = fundamentalMatrix a b t (Sum.inl ()) (Sum.inr ()) := rfl

/-- Smoothness of `kernelK a b`. -/
theorem contDiff_kernelK (a b : ℝ) (n : ℕ∞ω) : ContDiff ℝ n (kernelK a b) :=
  (matEntryCLM (Sum.inl ()) (Sum.inr ())).contDiff.comp (contDiff_fundamentalMatrix a b n)

@[simp] theorem kernelK_zero (a b : ℝ) : kernelK a b 0 = 0 := by simp [kernelK_def]

/-- First derivative of `kernelK a b` is `Φ(t)₂₂`. -/
theorem hasDerivAt_kernelK (a b t : ℝ) :
    HasDerivAt (kernelK a b) (fundamentalMatrix a b t (Sum.inr ()) (Sum.inr ())) t := by
  refine (hasDerivAt_fundamentalMatrix_entry a b t (Sum.inl ()) (Sum.inr ())).congr_deriv ?_
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem deriv_kernelK (a b t : ℝ) :
    deriv (kernelK a b) t = fundamentalMatrix a b t (Sum.inr ()) (Sum.inr ()) :=
  (hasDerivAt_kernelK a b t).deriv

@[simp] theorem deriv_kernelK_zero (a b : ℝ) : deriv (kernelK a b) 0 = 1 := by simp [deriv_kernelK]

/-- Second derivative of `kernelK a b` satisfies `k''(t) = -a k'(t) - b k(t)`. -/
theorem hasDerivAt_deriv_kernelK (a b t : ℝ) :
    HasDerivAt (deriv (kernelK a b)) (-a * deriv (kernelK a b) t - b * kernelK a b t) t := by
  have hfun : deriv (kernelK a b) =
      fun s ↦ fundamentalMatrix a b s (Sum.inr ()) (Sum.inr ()) := funext (deriv_kernelK a b)
  rw [hfun]
  refine (hasDerivAt_fundamentalMatrix_entry a b t (Sum.inr ()) (Sum.inr ())).congr_deriv ?_
  simp [Matrix.mul_apply, Fintype.sum_sum_type, kernelK_def]; ring

/-- `kernelK a b` solves `k''(t) + a k'(t) + b k(t) = 0`. -/
theorem kernelK_second_deriv (a b t : ℝ) :
    deriv (deriv (kernelK a b)) t + a * deriv (kernelK a b) t + b * kernelK a b t = 0 := by
  rw [(hasDerivAt_deriv_kernelK a b t).deriv]; ring

/-- Entry `Φ(t)₁₁` equals `k'(t) + a k(t)`. -/
theorem fundamentalMatrix_apply_inl_inl_eq (a b t : ℝ) :
    fundamentalMatrix a b t (Sum.inl ()) (Sum.inl ()) =
      deriv (kernelK a b) t + a * kernelK a b t := by
  have hd : deriv (kernelK a b) t =
      (fundamentalMatrix a b t * companionMatrix a b) (Sum.inl ()) (Sum.inr ()) :=
    (hasDerivAt_fundamentalMatrix_entry_right a b t (Sum.inl ()) (Sum.inr ())).deriv
  have hd' : deriv (kernelK a b) t =
      fundamentalMatrix a b t (Sum.inl ()) (Sum.inl ()) * 1 +
        fundamentalMatrix a b t (Sum.inl ()) (Sum.inr ()) * (-a) := by
    simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hd
  rw [hd', kernelK_def]; ring

/-! ### 3. Solutions, Carathéodory Predicate, and Functionals -/

/-- Homogeneous solution `x_H(t) = Φ(t)₁₁ ξ₀ + Φ(t)₁₂ ξ₁`. -/
@[expose] noncomputable def homSol (a b ξ₀ ξ₁ t : ℝ) : ℝ :=
  fundamentalMatrix a b t (Sum.inl ()) (Sum.inl ()) * ξ₀ +
    fundamentalMatrix a b t (Sum.inl ()) (Sum.inr ()) * ξ₁

/-- Definitional unfolding of `homSol`. -/
theorem homSol_def (a b ξ₀ ξ₁ t : ℝ) :
    homSol a b ξ₀ ξ₁ t =
      fundamentalMatrix a b t (Sum.inl ()) (Sum.inl ()) * ξ₀ +
        fundamentalMatrix a b t (Sum.inl ()) (Sum.inr ()) * ξ₁ := rfl

@[simp] theorem homSol_zero (a b ξ₀ ξ₁ : ℝ) : homSol a b ξ₀ ξ₁ 0 = ξ₀ := by simp [homSol_def]
@[simp] theorem homSol_zero_init (a b t : ℝ) : homSol a b 0 0 t = 0 := by simp [homSol_def]

theorem homSol_eq_exp_companionCLM (a b ξ₀ ξ₁ t : ℝ) :
    homSol a b ξ₀ ξ₁ t =
      (NormedSpace.exp (t • companionCLM a b)
        (stateVec (fun _ ↦ ξ₀) (fun _ ↦ ξ₁) 0)) (Sum.inl ()) := by
  rw [← toEuclideanCLM_fundamentalMatrix, Matrix.toEuclideanCLM_apply_apply]
  simp [homSol_def, Fintype.sum_sum_type]

/-- Zero-initial-data forced solution `x_0(t) = ∫₀ᵗ k(t - s) f(s) ds`. -/
@[expose] noncomputable def zeroInitSol (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, kernelK a b (t - s) * f s

/-- Definitional unfolding of `zeroInitSol`. -/
theorem zeroInitSol_def (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    zeroInitSol a b f t = ∫ s in (0 : ℝ)..t, kernelK a b (t - s) * f s := rfl

@[simp] theorem zeroInitSol_zero (a b : ℝ) (f : ℝ → ℝ) : zeroInitSol a b f 0 = 0 := by
  simp [zeroInitSol_def]

/-- Canonical solution `x(t; ξ₀, ξ₁) = x_H(t) + x_0(t)` of `x'' + a x' + b x = f`. -/
@[expose] noncomputable def canonicalSol (a b : ℝ) (f : ℝ → ℝ) (ξ₀ ξ₁ t : ℝ) : ℝ :=
  homSol a b ξ₀ ξ₁ t + zeroInitSol a b f t

/-- Definitional unfolding of `canonicalSol`. -/
theorem canonicalSol_def (a b : ℝ) (f : ℝ → ℝ) (ξ₀ ξ₁ t : ℝ) :
    canonicalSol a b f ξ₀ ξ₁ t = homSol a b ξ₀ ξ₁ t + zeroInitSol a b f t := rfl

@[simp] theorem canonicalSol_zero (a b : ℝ) (f : ℝ → ℝ) (ξ₀ ξ₁ : ℝ) :
    canonicalSol a b f ξ₀ ξ₁ 0 = ξ₀ := by simp [canonicalSol_def]

@[simp] theorem canonicalSol_zero_init (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    canonicalSol a b f 0 0 t = zeroInitSol a b f t := by simp [canonicalSol_def]

/-- Second-order Carathéodory solution of `x'' + a x' + b x = f` on `[0, ∞)` with initial state
`(x(0), x'(0)) = (ξ₀, ξ₁)`. -/
@[expose] def IsSecondOrderCaratheodorySol (a b : ℝ) (f : ℝ → ℝ) (ξ₀ ξ₁ : ℝ) (x : ℝ → ℝ) : Prop :=
  x 0 = ξ₀ ∧ ContinuousOn x (Set.Ici 0) ∧
    ∃ v : ℝ → ℝ, v 0 = ξ₁ ∧ (∀ t ≥ 0, HasDerivWithinAt x (v t) (Set.Ici 0) t) ∧
      ODE.IsLinearCaratheodorySolFrom (companionCLM a b) (forcingVec f) 0 (stateVec x v)

/-- Definitional unfolding of `IsSecondOrderCaratheodorySol`. -/
theorem isSecondOrderCaratheodorySol_def (a b : ℝ) (f : ℝ → ℝ) (ξ₀ ξ₁ : ℝ) (x : ℝ → ℝ) :
    IsSecondOrderCaratheodorySol a b f ξ₀ ξ₁ x =
      (x 0 = ξ₀ ∧ ContinuousOn x (Set.Ici 0) ∧
        ∃ v : ℝ → ℝ, v 0 = ξ₁ ∧ (∀ t ≥ 0, HasDerivWithinAt x (v t) (Set.Ici 0) t) ∧
          ODE.IsLinearCaratheodorySolFrom (companionCLM a b) (forcingVec f) 0 (stateVec x v)) :=
  rfl

/-- Characterization of `IsSecondOrderCaratheodorySol`. -/
@[simp, grind =]
theorem isSecondOrderCaratheodorySol_iff {a b : ℝ} {f : ℝ → ℝ} {ξ₀ ξ₁ : ℝ} {x : ℝ → ℝ} :
    IsSecondOrderCaratheodorySol a b f ξ₀ ξ₁ x ↔
      x 0 = ξ₀ ∧ ContinuousOn x (Set.Ici 0) ∧
        ∃ v : ℝ → ℝ, v 0 = ξ₁ ∧ (∀ t ≥ 0, HasDerivWithinAt x (v t) (Set.Ici 0) t) ∧
          ODE.IsLinearCaratheodorySolFrom (companionCLM a b) (forcingVec f) 0 (stateVec x v) :=
  Iff.rfl

/-- First-order exponential filter `y₁(t) = ∫₀ᵗ e^{-(t - s)} f(s) ds`. -/
@[expose] noncomputable def y1 (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * f s

/-- Definitional unfolding of `y1`. -/
theorem y1_def (f : ℝ → ℝ) (t : ℝ) : y1 f t = ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * f s := rfl

@[simp] theorem y1_zero (f : ℝ → ℝ) : y1 f 0 = 0 := by simp [y1_def]

/-- Second-order exponential filter `y₂(t) = ∫₀ᵗ (t - s) e^{-(t - s)} f(s) ds`. -/
@[expose] noncomputable def y2 (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (t - s) * Real.exp (-(t - s)) * f s

/-- Definitional unfolding of `y2`. -/
theorem y2_def (f : ℝ → ℝ) (t : ℝ) :
    y2 f t = ∫ s in (0 : ℝ)..t, (t - s) * Real.exp (-(t - s)) * f s := rfl

@[simp] theorem y2_zero (f : ℝ → ℝ) : y2 f 0 = 0 := by simp [y2_def]

/-- Sliding integral functional `f_θ(t) = ∫_{(t - θ)^+}^t f(s) ds`. -/
@[expose] noncomputable def movingAvg (f : ℝ → ℝ) (θ t : ℝ) : ℝ :=
  ∫ s in max (t - θ) 0..t, f s

/-- Definitional unfolding of `movingAvg`. -/
theorem movingAvg_def (f : ℝ → ℝ) (θ t : ℝ) : movingAvg f θ t = ∫ s in max (t - θ) 0..t, f s := rfl

@[simp] theorem movingAvg_zero_len (f : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) : movingAvg f 0 t = 0 := by
  simp [movingAvg_def, ht]

@[simp] theorem movingAvg_at_zero (f : ℝ → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) : movingAvg f θ 0 = 0 := by
  simp [movingAvg_def, hθ]

theorem movingAvg_eq_of_le (f : ℝ → ℝ) {θ t : ℝ} (hθt : θ ≤ t) :
    movingAvg f θ t = ∫ s in (t - θ)..t, f s := by
  rw [movingAvg_def, max_eq_left (sub_nonneg.mpr hθt)]

/-- Difference functional `(δ f)(t) = f(t) - f₁(t)`. -/
@[expose] noncomputable def deltaAvg (f : ℝ → ℝ) (t : ℝ) : ℝ := f t - movingAvg f 1 t

/-- Definitional unfolding of `deltaAvg`. -/
theorem deltaAvg_def (f : ℝ → ℝ) (t : ℝ) : deltaAvg f t = f t - movingAvg f 1 t := rfl

/-- Iterated two-parameter sliding integral `F_{(θ₁, θ₂)}(t)`. -/
@[expose] noncomputable def iteratedAvg (f : ℝ → ℝ) (θ₁ θ₂ t : ℝ) : ℝ :=
  ∫ s in max (t - θ₁) 0..t, ∫ u in max (s - θ₂) 0..s, f u

/-- Definitional unfolding of `iteratedAvg`. -/
theorem iteratedAvg_def (f : ℝ → ℝ) (θ₁ θ₂ t : ℝ) :
    iteratedAvg f θ₁ θ₂ t = ∫ s in max (t - θ₁) 0..t, ∫ u in max (s - θ₂) 0..s, f u := rfl

@[simp] theorem iteratedAvg_zero_left (f : ℝ → ℝ) (θ₂ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    iteratedAvg f 0 θ₂ t = 0 := by simp [iteratedAvg_def, ht]

@[simp] theorem iteratedAvg_zero_right (f : ℝ → ℝ) (θ₁ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    iteratedAvg f θ₁ 0 t = 0 := by
  rw [iteratedAvg_def]
  have hcongr : Set.EqOn (fun s ↦ ∫ u in max (s - 0) 0..s, f u) (fun _ ↦ (0 : ℝ))
      (Set.uIcc (max (t - θ₁) 0) t) := by
    intro s hs
    have hs0 : 0 ≤ s := by
      rcases le_total (max (t - θ₁) 0) t with h | h
      · rw [Set.uIcc_of_le h] at hs; exact (le_max_right (t - θ₁) 0).trans hs.1
      · rw [Set.uIcc_of_ge h] at hs; exact ht.trans hs.1
    simp [hs0]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

@[simp] theorem iteratedAvg_at_zero (f : ℝ → ℝ) {θ₁ : ℝ} (hθ₁ : 0 ≤ θ₁) (θ₂ : ℝ) :
    iteratedAvg f θ₁ θ₂ 0 = 0 := by simp [iteratedAvg_def, hθ₁]

theorem iteratedAvg_eq_movingAvg (f : ℝ → ℝ) (θ₁ θ₂ t : ℝ) :
    iteratedAvg f θ₁ θ₂ t = movingAvg (movingAvg f θ₂) θ₁ t := rfl

/-- Upper limit `limsup_{t → ∞} |g(t)|` in `[0, ∞]`. -/
@[expose] noncomputable def limsupAbs (g : ℝ → ℝ) : ℝ≥0∞ :=
  Filter.limsup (fun t ↦ ENNReal.ofReal |g t|) Filter.atTop

/-- Definitional unfolding of `limsupAbs`. -/
theorem limsupAbs_def (g : ℝ → ℝ) :
    limsupAbs g = Filter.limsup (fun t ↦ ENNReal.ofReal |g t|) Filter.atTop := rfl

/-- `limsupAbs g = 0` if and only if `g(t) → 0` as `t → ∞`. -/
theorem limsupAbs_eq_zero_iff {g : ℝ → ℝ} :
    limsupAbs g = 0 ↔ Filter.Tendsto g Filter.atTop (𝓝 0) := by
  rw [limsupAbs_def, ← nonpos_iff_eq_zero, Filter.limsup_le_iff, Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε))
    refine ⟨N, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp (hN t ht)
  · intro h u hu
    obtain ⟨ε, _, h0ε, hεu⟩ := ENNReal.lt_iff_exists_real_btwn.mp hu
    have hε_pos : 0 < ε := ENNReal.ofReal_pos.mp h0ε
    obtain ⟨N, hN⟩ := h ε hε_pos
    refine eventually_atTop.mpr ⟨N, fun t ht ↦ ?_⟩
    have hlt : |g t| < ε := by simpa [Real.dist_eq] using hN t ht
    exact ((ENNReal.ofReal_lt_ofReal_iff hε_pos).mpr hlt).trans hεu

/-- Upper limit `limsup_{t → ∞} sup_{(θ₁, θ₂) ∈ [0, 1]²} |F_{(θ₁, θ₂)}(t)|` in `[0, ∞]`. -/
@[expose] noncomputable def limsupSupIteratedAvg (f : ℝ → ℝ) : ℝ≥0∞ :=
  Filter.limsup
    (fun t ↦ ENNReal.ofReal
      (sSup ((fun p : ℝ × ℝ ↦ |iteratedAvg f p.1 p.2 t|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1))))
    Filter.atTop

/-- Definitional unfolding of `limsupSupIteratedAvg`. -/
theorem limsupSupIteratedAvg_def (f : ℝ → ℝ) :
    limsupSupIteratedAvg f =
      Filter.limsup
        (fun t ↦ ENNReal.ofReal
          (sSup ((fun p : ℝ × ℝ ↦ |iteratedAvg f p.1 p.2 t|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1))))
        Filter.atTop := rfl

/-! ### 4. Exponential Decay, `L¹(0, ∞)` Integrability, and Half-Line Convolutions -/

/-- For `0 < a` and `0 < b`, every entry of `fundamentalMatrix a b t` decays exponentially. -/
theorem exists_exp_decay_fundamentalMatrix {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ t ≥ 0, ∀ i j : Unit ⊕ Unit, |fundamentalMatrix a b t i j| ≤ K * Real.exp (-α * t) := by
  have hstab : (companionCLM a b).IsHurwitzStable :=
    (companionCLM_isHurwitzStable_iff a b).mpr ⟨ha, hb⟩
  obtain ⟨K, α, hK, hα, hdecay⟩ := hstab.exists_exp_decay
  refine ⟨K, α, hK, hα, fun t ht i j ↦ ?_⟩
  have hij : fundamentalMatrix a b t i j =
      (NormedSpace.exp (t • companionCLM a b) (EuclideanSpace.single j (1 : ℝ))) i := by
    rw [← toEuclideanCLM_fundamentalMatrix, Matrix.toEuclideanCLM_apply_apply]
    simp [EuclideanSpace.single]
  rw [hij, ← Real.norm_eq_abs]
  calc ‖(NormedSpace.exp (t • companionCLM a b) (EuclideanSpace.single j (1 : ℝ))) i‖
    _ ≤ ‖NormedSpace.exp (t • companionCLM a b) (EuclideanSpace.single j (1 : ℝ))‖ :=
        PiLp.norm_apply_le _ i
    _ ≤ ‖NormedSpace.exp (t • companionCLM a b)‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ K * Real.exp (-α * t) * 1 := by
        have hsing : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
          rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
        rw [hsing]
        exact mul_le_mul_of_nonneg_right (hdecay t ht) zero_le_one
    _ = K * Real.exp (-α * t) := mul_one _

/-- For `0 < a` and `0 < b`, `k`, `k'`, and `k''` all decay exponentially on `[0, ∞)`. -/
theorem exists_exp_decay_kernelK {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ t ≥ 0, |kernelK a b t| ≤ C * Real.exp (-α * t) ∧
        |deriv (kernelK a b) t| ≤ C * Real.exp (-α * t) ∧
        |deriv (deriv (kernelK a b)) t| ≤ C * Real.exp (-α * t) := by
  obtain ⟨K, α, hK, hα, hmat⟩ := exists_exp_decay_fundamentalMatrix ha hb
  refine ⟨(1 + |a| + |b|) * K, α, by positivity, hα, fun t ht ↦ ?_⟩
  have hk0 : |kernelK a b t| ≤ K * Real.exp (-α * t) := hmat t ht (Sum.inl ()) (Sum.inr ())
  have hk1 : |deriv (kernelK a b) t| ≤ K * Real.exp (-α * t) := by
    rw [deriv_kernelK]; exact hmat t ht (Sum.inr ()) (Sum.inr ())
  have hk2 : |deriv (deriv (kernelK a b)) t| ≤ (|a| + |b|) * K * Real.exp (-α * t) := by
    rw [(hasDerivAt_deriv_kernelK a b t).deriv]
    calc |-a * deriv (kernelK a b) t - b * kernelK a b t|
      _ ≤ |-a * deriv (kernelK a b) t| + |b * kernelK a b t| := abs_sub _ _
      _ = |a| * |deriv (kernelK a b) t| + |b| * |kernelK a b t| := by rw [abs_mul, abs_neg, abs_mul]
      _ ≤ |a| * (K * Real.exp (-α * t)) + |b| * (K * Real.exp (-α * t)) := by gcongr
      _ = (|a| + |b|) * K * Real.exp (-α * t) := by ring
  have hexp_nn : 0 ≤ Real.exp (-α * t) := (Real.exp_pos _).le
  have h1 : K * Real.exp (-α * t) ≤ (1 + |a| + |b|) * K * Real.exp (-α * t) :=
    mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg a, abs_nonneg b]) hexp_nn
  have h2 : (|a| + |b|) * K * Real.exp (-α * t) ≤ (1 + |a| + |b|) * K * Real.exp (-α * t) :=
    mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg a, abs_nonneg b]) hexp_nn
  exact ⟨hk0.trans h1, hk1.trans h1, hk2.trans h2⟩

private lemma continuous_deriv_kernelK (a b : ℝ) : Continuous (deriv (kernelK a b)) := by
  have hfun : deriv (kernelK a b) =
      fun s ↦ (matEntryCLM (Sum.inr ()) (Sum.inr ())) (fundamentalMatrix a b s) :=
    funext (deriv_kernelK a b)
  rw [hfun]
  exact (matEntryCLM (Sum.inr ()) (Sum.inr ())).continuous.comp
    (contDiff_fundamentalMatrix a b 1).continuous

private lemma integrableOn_exp_neg_mul_Ioi {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t)) (Set.Ioi 0) volume :=
  (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hα).congr_fun
    (fun t _ ↦ by simp [neg_mul]) measurableSet_Ioi

/-- `kernelK a b` is integrable on `(0, ∞)` when `0 < a` and `0 < b`. -/
theorem integrableOn_kernelK {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (kernelK a b) (Set.Ioi 0) volume := by
  obtain ⟨C, α, _, hα, hdec⟩ := exists_exp_decay_kernelK ha hb
  refine ((integrableOn_exp_neg_mul_Ioi hα).const_mul C).mono'
    ((contDiff_kernelK a b 1).continuous.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs]; exact (hdec t (le_of_lt ht)).1

/-- `deriv (kernelK a b)` is integrable on `(0, ∞)` when `0 < a` and `0 < b`. -/
theorem integrableOn_deriv_kernelK {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (deriv (kernelK a b)) (Set.Ioi 0) volume := by
  obtain ⟨C, α, _, hα, hdec⟩ := exists_exp_decay_kernelK ha hb
  refine ((integrableOn_exp_neg_mul_Ioi hα).const_mul C).mono'
    (continuous_deriv_kernelK a b).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs]; exact (hdec t (le_of_lt ht)).2.1

/-- `deriv (deriv (kernelK a b))` is integrable on `(0, ∞)` when `0 < a` and `0 < b`. -/
theorem integrableOn_second_deriv_kernelK {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (deriv (deriv (kernelK a b))) (Set.Ioi 0) volume := by
  obtain ⟨C, α, _, hα, hdec⟩ := exists_exp_decay_kernelK ha hb
  have hcont : Continuous (deriv (deriv (kernelK a b))) := by
    have hfun : deriv (deriv (kernelK a b)) =
        fun s ↦ -a * deriv (kernelK a b) s - b * kernelK a b s :=
      funext fun s ↦ (hasDerivAt_deriv_kernelK a b s).deriv
    rw [hfun]
    exact (continuous_const.mul (continuous_deriv_kernelK a b)).sub
      (continuous_const.mul (contDiff_kernelK a b 1).continuous)
  refine ((integrableOn_exp_neg_mul_Ioi hα).const_mul C).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs]; exact (hdec t (le_of_lt ht)).2.2

/-- Homogeneous solution `homSol a b ξ₀ ξ₁ t` converges to `0` as `t → ∞` when `0 < a, 0 < b`. -/
theorem tendsto_homSol_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ξ₀ ξ₁ : ℝ) :
    Tendsto (homSol a b ξ₀ ξ₁) atTop (𝓝 0) := by
  obtain ⟨K, α, hK, hα, hmat⟩ := exists_exp_decay_fundamentalMatrix ha hb
  have hexp : Tendsto (fun t : ℝ ↦ K * (|ξ₀| + |ξ₁|) * Real.exp (-α * t)) atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ -(α * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα)
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp harg
    simpa only [mul_zero] using h0.const_mul (K * (|ξ₀| + |ξ₁|))
  refine squeeze_zero_norm' ?_ hexp
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, homSol_def]
  calc |fundamentalMatrix a b t (Sum.inl ()) (Sum.inl ()) * ξ₀ +
        fundamentalMatrix a b t (Sum.inl ()) (Sum.inr ()) * ξ₁|
    _ ≤ |fundamentalMatrix a b t (Sum.inl ()) (Sum.inl ())| * |ξ₀| +
        |fundamentalMatrix a b t (Sum.inl ()) (Sum.inr ())| * |ξ₁| := by
        simpa only [abs_mul] using
          abs_add_le (fundamentalMatrix a b t (Sum.inl ()) (Sum.inl ()) * ξ₀)
            (fundamentalMatrix a b t (Sum.inl ()) (Sum.inr ()) * ξ₁)
    _ ≤ (K * Real.exp (-α * t)) * |ξ₀| + (K * Real.exp (-α * t)) * |ξ₁| := by
        gcongr
        · exact hmat t ht (Sum.inl ()) (Sum.inl ())
        · exact hmat t ht (Sum.inl ()) (Sum.inr ())
    _ = K * (|ξ₀| + |ξ₁|) * Real.exp (-α * t) := by ring

private lemma intervalIntegrable_norm_comp_sub_left {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Ioi 0) volume) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ ‖h (t - s)‖) volume 0 t := by
  have h1 : IntervalIntegrable (fun u ↦ ‖h u‖) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      (IntegrableOn.mono_set hh.norm Set.Ioc_subset_Ioi_self)
  simpa using (h1.comp_sub_left t).symm

private lemma integral_norm_comp_sub_left_le {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Ioi 0) volume) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, ‖h (t - s)‖) ≤ ∫ u in Set.Ioi 0, ‖h u‖ := by
  rw [intervalIntegral.integral_comp_sub_left (fun u ↦ ‖h u‖) t, sub_zero, sub_self,
    intervalIntegral.integral_of_le ht]
  exact setIntegral_mono_set hh.norm (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    Set.Ioc_subset_Ioi_self.eventuallySubset

private lemma halfLineConv_tail_le {h g : ℝ → ℝ} (hh : IntegrableOn h (Set.Ioi 0) volume)
    {T t δ : ℝ} (hT : 0 ≤ T) (hTt : T ≤ t) (hδ : 0 ≤ δ)
    (hg : ∀ s ∈ Set.Ioc T t, |g s| ≤ δ) :
    ‖∫ s in T..t, h (t - s) * g s‖ ≤ δ * ∫ u in Set.Ioi 0, ‖h u‖ := by
  have ht : 0 ≤ t := hT.trans hTt
  have hpt : ∀ᵐ s, s ∈ Set.Ioc T t → ‖h (t - s) * g s‖ ≤ δ * ‖h (t - s)‖ := by
    refine Filter.Eventually.of_forall fun s hs ↦ ?_
    rw [norm_mul, Real.norm_eq_abs (g s), mul_comm]
    exact mul_le_mul_of_nonneg_right (hg s hs) (norm_nonneg _)
  have hdom : IntervalIntegrable (fun s ↦ δ * ‖h (t - s)‖) volume T t :=
    ((intervalIntegrable_norm_comp_sub_left hh ht).mono_set
      (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hT hTt) Set.right_mem_uIcc)).const_mul δ
  have hle : (∫ s in T..t, ‖h (t - s)‖) ≤ ∫ u in Set.Ioi 0, ‖h u‖ := by
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 t)] fun s ↦ ‖h (t - s)‖ :=
      Filter.Eventually.of_forall fun _ ↦ norm_nonneg _
    calc (∫ s in T..t, ‖h (t - s)‖)
      _ ≤ ∫ s in (0 : ℝ)..t, ‖h (t - s)‖ :=
          intervalIntegral.integral_mono_interval hT hTt le_rfl hnn
            (intervalIntegrable_norm_comp_sub_left hh ht)
      _ ≤ ∫ u in Set.Ioi 0, ‖h u‖ := integral_norm_comp_sub_left_le hh ht
  calc ‖∫ s in T..t, h (t - s) * g s‖
    _ ≤ ∫ s in T..t, δ * ‖h (t - s)‖ :=
        intervalIntegral.norm_integral_le_of_norm_le hTt hpt hdom
    _ = δ * ∫ s in T..t, ‖h (t - s)‖ := intervalIntegral.integral_const_mul _ _
    _ ≤ δ * ∫ u in Set.Ioi 0, ‖h u‖ := mul_le_mul_of_nonneg_left hle hδ

private lemma aestronglyMeasurable_comp_sub_left {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Ioi 0) volume) {t : ℝ} (ht : 0 ≤ t) :
    AEStronglyMeasurable (fun s ↦ h (t - s)) (volume.restrict (Set.Ioc 0 t)) := by
  have h0 : IntervalIntegrable h volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (hh.mono_set Set.Ioc_subset_Ioi_self)
  have h1 : IntervalIntegrable (fun s ↦ h (t - s)) volume 0 t := by
    simpa using (h0.comp_sub_left t).symm
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp h1).aestronglyMeasurable

private lemma tendsto_halfLineConv_zero_of_split {h g : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Ioi 0) volume) (hlim : Tendsto g atTop (𝓝 0))
    (hhead : ∀ T₁' ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ R₀ ≥ (0 : ℝ), ∀ t ≥ T₁' + R₀,
      IntervalIntegrable (fun s ↦ h (t - s) * g s) volume 0 t ∧
        ‖∫ s in (0 : ℝ)..T₁', h (t - s) * g s‖ < ε / 2) :
    Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, h (t - s) * g s) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set Ih := ∫ u in Set.Ioi 0, ‖h u‖
  have hIh_nn : 0 ≤ Ih := integral_nonneg fun _ ↦ norm_nonneg _
  set δ := ε / (2 * (Ih + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hlim δ hδ
  set T₁' := max T₁ 0
  have hT₁'_nn : 0 ≤ T₁' := le_max_right T₁ 0
  obtain ⟨R₀, hR₀_nn, hR₀⟩ := hhead T₁' hT₁'_nn ε hε
  refine ⟨T₁' + R₀, fun t ht ↦ ?_⟩
  have ht_ge_T₁' : T₁' ≤ t := by linarith
  obtain ⟨hint_all, hpart1⟩ := hR₀ t ht
  have hmem : T₁' ∈ Set.uIcc 0 t := Set.mem_uIcc_of_le hT₁'_nn ht_ge_T₁'
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_all.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem))
    (hint_all.mono_set (Set.uIcc_subset_uIcc hmem Set.right_mem_uIcc))
  have hpart2 : ‖∫ s in T₁'..t, h (t - s) * g s‖ < ε / 2 := by
    have hle := halfLineConv_tail_le hh hT₁'_nn ht_ge_T₁' hδ.le fun s hs ↦ by
      simpa only [Real.dist_eq, sub_zero] using (hT₁ s ((le_max_left T₁ 0).trans hs.1.le)).le
    calc ‖∫ s in T₁'..t, h (t - s) * g s‖
      _ ≤ δ * Ih := hle
      _ < (ε / (2 * (Ih + 1))) * (Ih + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one Ih) (by positivity)
      _ = ε / 2 := by field_simp
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs, ← hsplit]
  calc ‖(∫ s in (0 : ℝ)..T₁', h (t - s) * g s) + (∫ s in T₁'..t, h (t - s) * g s)‖
    _ ≤ ‖∫ s in (0 : ℝ)..T₁', h (t - s) * g s‖ + ‖∫ s in T₁'..t, h (t - s) * g s‖ :=
        norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hpart1 hpart2
    _ = ε := add_halves ε

/-- Half-line convolution of `h ∈ L¹(0, ∞)` with a bounded `g ∈ L¹_loc([0, ∞))` is bounded on
`[0, ∞)`. -/
theorem bdd_halfLineConv_of_bdd {h g : ℝ → ℝ} (hh : IntegrableOn h (Set.Ioi 0) volume)
    (_hg : LocallyIntegrableOn g (Set.Ici 0) volume) (hbdd : ∃ B, ∀ t ≥ 0, |g t| ≤ B) :
    ∃ M, ∀ t ≥ 0, |∫ s in (0 : ℝ)..t, h (t - s) * g s| ≤ M := by
  obtain ⟨B, hB⟩ := hbdd
  refine ⟨max B 0 * ∫ u in Set.Ioi 0, ‖h u‖, fun t ht ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  exact halfLineConv_tail_le hh le_rfl ht (le_max_right B 0) fun s hs ↦
    (hB s hs.1.le).trans (le_max_left B 0)

/-- Half-line convolution of `h ∈ L¹(0, ∞)` with a bounded `g ∈ L¹_loc([0, ∞))` tending to `0`
converges to `0` as `t → ∞`. -/
theorem tendsto_halfLineConv_zero_of_bdd {h g : ℝ → ℝ} (hh : IntegrableOn h (Set.Ioi 0) volume)
    (hg : LocallyIntegrableOn g (Set.Ici 0) volume) (hbdd : ∃ B, ∀ t ≥ 0, |g t| ≤ B)
    (hlim : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, h (t - s) * g s) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hbdd
  set B' := max B 0
  have hB' : ∀ t ≥ 0, |g t| ≤ B' := fun t ht ↦ (hB t ht).trans (le_max_left B 0)
  have hB'_nn : 0 ≤ B' := le_max_right B 0
  have htail_int : IntegrableOn (fun u ↦ ‖h u‖) (Set.Ioi 0) volume := hh.norm
  have ht_lim : Tendsto (fun R : ℝ ↦ ∫ u in Set.Ioi R, ‖h u‖) atTop (𝓝 0) := by
    have hcomp0 : Tendsto (fun R : ℝ ↦ ∫ u in Set.Ioi 0, (Set.Ioi R).indicator (fun u ↦ ‖h u‖) u)
        (atTop : Filter ℝ) (𝓝 (∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (F := fun R u ↦ (Set.Ioi R).indicator (fun u ↦ ‖h u‖) u)
        (f := fun _ ↦ (0 : ℝ)) (l := (Filter.atTop : Filter ℝ)) (fun u ↦ ‖h u‖)
        (Filter.Eventually.of_forall fun R ↦
          htail_int.aestronglyMeasurable.indicator measurableSet_Ioi)
        (Filter.Eventually.of_forall fun R ↦ ?_) htail_int ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
        by_cases hu : u ∈ Set.Ioi R <;> simp [hu]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop u] with R hRu
        rw [Set.indicator_of_notMem (not_lt.mpr hRu.le)]
    have hcomp : Tendsto (fun R : ℝ ↦ ∫ u in Set.Ioi 0, (Set.Ioi R).indicator (fun u ↦ ‖h u‖) u)
        (atTop : Filter ℝ) (𝓝 0) := by simpa using hcomp0
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hR)]
  refine tendsto_halfLineConv_zero_of_split hh hlim fun T₁' hT₁'_nn ε hε ↦ ?_
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp ht_lim (ε / (2 * (B' + 1))) (by positivity)
  refine ⟨max R₀ 0, le_max_right R₀ 0, fun t ht ↦ ?_⟩
  have ht_ge_T₁' : T₁' ≤ t := by linarith [le_max_right R₀ 0]
  have ht_nn : 0 ≤ t := hT₁'_nn.trans ht_ge_T₁'
  refine ⟨?_, ?_⟩
  · have hg_loc : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 t)) :=
      ((hg.mono_set Set.Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self |>.aestronglyMeasurable
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_nn).mpr ?_
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_nn).mp
      ((intervalIntegrable_norm_comp_sub_left hh ht_nn).const_mul B')).mono'
      ((aestronglyMeasurable_comp_sub_left hh ht_nn).mul hg_loc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_mul, Real.norm_eq_abs (g s), mul_comm]
    exact mul_le_mul_of_nonneg_right (hB' s hs.1.le) (norm_nonneg _)
  · have hpt1 : ∀ᵐ s, s ∈ Set.Ioc 0 T₁' → ‖h (t - s) * g s‖ ≤ B' * ‖h (t - s)‖ := by
      refine Filter.Eventually.of_forall fun s hs ↦ ?_
      rw [norm_mul, Real.norm_eq_abs (g s), mul_comm]
      exact mul_le_mul_of_nonneg_right (hB' s hs.1.le) (norm_nonneg _)
    have hdom1 : IntervalIntegrable (fun s ↦ B' * ‖h (t - s)‖) volume 0 T₁' :=
      ((intervalIntegrable_norm_comp_sub_left hh ht_nn).mono_set
        (Set.uIcc_subset_uIcc Set.left_mem_uIcc
          (Set.mem_uIcc_of_le hT₁'_nn ht_ge_T₁'))).const_mul B'
    have hle1 : (∫ s in (0 : ℝ)..T₁', ‖h (t - s)‖) ≤ ∫ u in Set.Ioi (t - T₁'), ‖h u‖ := by
      rw [intervalIntegral.integral_comp_sub_left (fun u ↦ ‖h u‖) t, sub_zero,
        intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set (htail_int.mono_set (Set.Ioi_subset_Ioi (by linarith)))
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) Set.Ioc_subset_Ioi_self.eventuallySubset
    have htail_small : ∫ u in Set.Ioi (t - T₁'), ‖h u‖ < ε / (2 * (B' + 1)) := by
      have hnn : 0 ≤ ∫ u in Set.Ioi (t - T₁'), ‖h u‖ := integral_nonneg fun _ ↦ norm_nonneg _
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using
        hR₀ (t - T₁') (by linarith [le_max_left R₀ 0])
    calc ‖∫ s in (0 : ℝ)..T₁', h (t - s) * g s‖
      _ ≤ ∫ s in (0 : ℝ)..T₁', B' * ‖h (t - s)‖ :=
          intervalIntegral.norm_integral_le_of_norm_le hT₁'_nn hpt1 hdom1
      _ = B' * ∫ s in (0 : ℝ)..T₁', ‖h (t - s)‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ B' * ∫ u in Set.Ioi (t - T₁'), ‖h u‖ := mul_le_mul_of_nonneg_left hle1 hB'_nn
      _ ≤ B' * (ε / (2 * (B' + 1))) := mul_le_mul_of_nonneg_left htail_small.le hB'_nn
      _ < (B' + 1) * (ε / (2 * (B' + 1))) :=
          mul_lt_mul_of_pos_right (lt_add_one B') (by positivity)
      _ = ε / 2 := by field_simp

/-- Half-line convolution of a bounded vanishing `h ∈ L¹(0, ∞)` with `g ∈ L¹_loc([0, ∞))`
tending to `0` converges to `0` as `t → ∞`. -/
theorem tendsto_halfLineConv_zero {h g : ℝ → ℝ} (hh : IntegrableOn h (Set.Ioi 0) volume)
    (hh_bdd : ∃ C, ∀ u > 0, |h u| ≤ C) (hh_lim : Tendsto h atTop (𝓝 0))
    (hg : LocallyIntegrableOn g (Set.Ici 0) volume) (hlim : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, h (t - s) * g s) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hh_bdd
  set C' := max C 0
  have hC' : ∀ u > 0, |h u| ≤ C' := fun u hu ↦ (hC u hu).trans (le_max_left C 0)
  refine tendsto_halfLineConv_zero_of_split hh hlim fun T₁' hT₁'_nn ε hε ↦ ?_
  have hg_int1 : IntervalIntegrable g volume 0 T₁' :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT₁'_nn).mpr
      ((hg.mono_set Set.Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
  set Ig := ∫ s in (0 : ℝ)..T₁', ‖g s‖
  have hIg_nn : 0 ≤ Ig := intervalIntegral.integral_nonneg hT₁'_nn fun _ _ ↦ norm_nonneg _
  set η := ε / (2 * (Ig + 1))
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hh_lim η (by positivity)
  refine ⟨max R₀ 0, le_max_right R₀ 0, fun t ht ↦ ?_⟩
  have ht_ge_T₁' : T₁' ≤ t := by linarith [le_max_right R₀ 0]
  have ht_nn : 0 ≤ t := hT₁'_nn.trans ht_ge_T₁'
  refine ⟨?_, ?_⟩
  · have hg_loc : IntegrableOn g (Set.Ioc 0 t) volume :=
      ((hg.mono_set Set.Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hne : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t), s ≠ t :=
      ae_iff.mpr (measure_mono_null
        (fun x hx ↦ by simp only [Set.mem_ofPred_eq, not_not] at hx; exact hx)
        (measure_singleton t))
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_nn).mpr ?_
    refine (hg_loc.norm.const_mul C').mono'
      ((aestronglyMeasurable_comp_sub_left hh ht_nn).mul hg_loc.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with s hs hst
    rw [norm_mul, Real.norm_eq_abs (h (t - s))]
    exact mul_le_mul_of_nonneg_right (hC' (t - s) (sub_pos.mpr (lt_of_le_of_ne hs.2 hst)))
      (norm_nonneg _)
  · have hpt1 : ∀ᵐ s, s ∈ Set.Ioc 0 T₁' → ‖h (t - s) * g s‖ ≤ η * ‖g s‖ := by
      refine Filter.Eventually.of_forall fun s hs ↦ ?_
      rw [norm_mul, Real.norm_eq_abs (h (t - s))]
      have hhs : |h (t - s)| ≤ η := by
        simpa only [Real.dist_eq, sub_zero] using
          (hR₀ (t - s) (by linarith [hs.2, le_max_left R₀ 0])).le
      exact mul_le_mul_of_nonneg_right hhs (norm_nonneg _)
    calc ‖∫ s in (0 : ℝ)..T₁', h (t - s) * g s‖
      _ ≤ ∫ s in (0 : ℝ)..T₁', η * ‖g s‖ :=
          intervalIntegral.norm_integral_le_of_norm_le hT₁'_nn hpt1 (hg_int1.norm.const_mul η)
      _ = η * Ig := intervalIntegral.integral_const_mul _ _
      _ < (ε / (2 * (Ig + 1))) * (Ig + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one Ig) (by positivity)
      _ = ε / 2 := by field_simp

/-! ### 5. Theorem 5: Existence and Uniqueness of Carathéodory Solutions -/

private lemma integrableOn_forcingVec {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {t : ℝ} :
    IntegrableOn (forcingVec f) (Set.Icc 0 t) volume := by
  have h1 : IntegrableOn (fun s ↦ forcingEmb (f s)) (Set.Icc 0 t) volume :=
    forcingEmb.integrable_comp
      ((hf.mono_set Set.Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
  exact IntegrableOn.congr_fun h1 (fun s _ ↦ forcingEmb_apply (f s)) measurableSet_Icc

private lemma integrableOn_exp_neg_companion_forcing_of_integrableOn (a b : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (hg_int : IntegrableOn (forcingVec f) (Set.Icc 0 t) volume) :
    IntegrableOn (fun s ↦ NormedSpace.exp ((-s) • companionCLM a b) (forcingVec f s))
      (Set.Icc 0 t) volume := by
  have hF_cont : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • companionCLM a b)) :=
    (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := 1)).continuous.comp
      (continuous_neg.smul continuous_const)
  have hmeas : AEStronglyMeasurable
      (fun s ↦ NormedSpace.exp ((-s) • companionCLM a b) (forcingVec f s))
      (volume.restrict (Set.Icc 0 t)) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hF_cont.aestronglyMeasurable.prodMk hg_int.aestronglyMeasurable)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_cont.continuousOn
  refine (hg_int.norm.const_mul (max C 0)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  calc ‖NormedSpace.exp ((-s) • companionCLM a b) (forcingVec f s)‖
    _ ≤ ‖NormedSpace.exp ((-s) • companionCLM a b)‖ * ‖forcingVec f s‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ max C 0 * ‖forcingVec f s‖ :=
        mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left C 0)) (norm_nonneg _)

private lemma stateProj₁_integral_exp_forcing (a b : ℝ) {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hg_int : IntegrableOn (forcingVec f) (Set.Icc 0 t) volume) :
    stateProj₁ (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • companionCLM a b) (forcingVec f s)) =
      ∫ s in (0 : ℝ)..t, kernelK a b (t - s) * f s := by
  have hint : IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((t - s) • companionCLM a b) (forcingVec f s)) volume 0 t := by
    have hsub : (fun s ↦ NormedSpace.exp ((t - s) • companionCLM a b) (forcingVec f s)) =
        fun s ↦ NormedSpace.exp (t • companionCLM a b)
          (NormedSpace.exp ((-s) • companionCLM a b) (forcingVec f s)) := by
      ext s; rw [← ContinuousLinearMap.exp_add_smul_apply, ← sub_eq_add_neg]
    rw [hsub]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      ((NormedSpace.exp (t • companionCLM a b)).integrable_comp
        (integrableOn_exp_neg_companion_forcing_of_integrableOn a b hg_int))
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm (μ := volume) stateProj₁ hint]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [stateProj₁_apply, ← toEuclideanCLM_fundamentalMatrix, Matrix.toEuclideanCLM_apply_apply]
  simp [kernelK_def, Fintype.sum_sum_type]

private lemma variationOfConstants_isLinearCaratheodorySolFrom
    (A : StateSpace →L[ℝ] StateSpace) (g : ℝ → StateSpace) (ξvec : StateSpace)
    (hg_int : ∀ T ≥ (0 : ℝ), IntervalIntegrable g volume 0 T)
    (hW_int : ∀ T ≥ (0 : ℝ),
      IntegrableOn (fun u ↦ NormedSpace.exp ((-u) • A) (g u)) (Set.Icc 0 T) volume) :
    ODE.IsLinearCaratheodorySolFrom A g 0
      (fun t ↦ NormedSpace.exp (t • A)
        (ξvec + ∫ u in (0 : ℝ)..t, NormedSpace.exp ((-u) • A) (g u))) := by
  let W : ℝ → StateSpace := fun s ↦ ∫ u in (0 : ℝ)..s, NormedSpace.exp ((-u) • A) (g u)
  have hW_ii : ∀ T ≥ (0 : ℝ),
      IntervalIntegrable (fun u ↦ NormedSpace.exp ((-u) • A) (g u)) volume 0 T :=
    fun T hT ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hW_int T hT)
  have hW_cont : ContinuousOn W (Set.Ici 0) := by
    intro s hs
    have hT : 0 ≤ s + 1 := by linarith [show (0 : ℝ) ≤ s from hs]
    have hprim := intervalIntegral.continuousOn_primitive_interval' (hW_ii (s + 1) hT)
      left_mem_uIcc
    rw [Set.uIcc_of_le hT] at hprim
    exact (hprim.continuousWithinAt ⟨hs, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Iio (s + 1), isOpen_Iio, lt_add_one s,
        fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩)
  have hexp_cont : Continuous (fun t : ℝ ↦ NormedSpace.exp (t • A)) :=
    (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := 1)).continuous.comp
      (continuous_id.smul continuous_const)
  have hZ_cont : ContinuousOn (fun t ↦ NormedSpace.exp (t • A) (ξvec + W t)) (Set.Ici 0) :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn
      (hexp_cont.continuousOn.prodMk (continuousOn_const.add hW_cont))
  rw [ODE.isLinearCaratheodorySolFrom_iff]
  refine ⟨hZ_cont, fun T hT ↦ ⟨hg_int T hT.le, fun t ht ↦ ?_⟩⟩
  have hW_ac_deriv :
      AbsolutelyContinuousOnInterval W 0 t ∧
        ∀ᵐ s ∂volume.restrict (Set.Icc 0 t),
          HasDerivAt W (NormedSpace.exp ((-s) • A) (g s)) s :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      ht.1 (hW_int t ht.1)).mpr fun s _ ↦ by
        change (∫ u in (0 : ℝ)..s, NormedSpace.exp ((-u) • A) (g u)) =
          (∫ u in (0 : ℝ)..0, NormedSpace.exp ((-u) • A) (g u)) +
            ∫ u in (0 : ℝ)..s, NormedSpace.exp ((-u) • A) (g u)
        simp
  let φ : ℝ × StateSpace → StateSpace := fun p ↦ NormedSpace.exp (p.1 • A) (ξvec + p.2)
  have hφ_cd : ContDiff ℝ 1 φ :=
    ((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := 1)).comp
      (contDiff_fst.smul contDiff_const)).clm_apply (contDiff_const.add contDiff_snd)
  have hid_ac : AbsolutelyContinuousOnInterval (id : ℝ → ℝ) 0 t :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  have hpair_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ (s, W s)) 0 t :=
    AbsolutelyContinuousOnInterval.prodMk (X := ℝ) (Y := StateSpace) hid_ac hW_ac_deriv.1
  have hZ_ac : AbsolutelyContinuousOnInterval
      (fun s ↦ NormedSpace.exp (s • A) (ξvec + W s)) 0 t :=
    hpair_ac.comp_of_contDiffAt (φ := φ) fun _ _ ↦ hφ_cd.contDiffAt
  have hZ_deriv : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t),
      HasDerivAt (fun r ↦ NormedSpace.exp (r • A) (ξvec + W r))
        (A (NormedSpace.exp (s • A) (ξvec + W s)) + g s) s := by
    filter_upwards [hW_ac_deriv.2] with s hWs
    have hexp_d : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A))
        (A * NormedSpace.exp (s • A)) s := by
      have h1 := hasDerivAt_exp_smul_const A s
      have hcomm : Commute A (NormedSpace.exp (s • A)) :=
        (Commute.refl A).smul_right s |>.exp_right
      rwa [← hcomm.eq] at h1
    refine (hexp_d.clm_apply (hWs.const_add ξvec)).congr_deriv ?_
    change A (NormedSpace.exp (s • A) (ξvec + W s)) +
      NormedSpace.exp (s • A) (NormedSpace.exp ((-s) • A) (g s)) =
      A (NormedSpace.exp (s • A) (ξvec + W s)) + g s
    rw [← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]
    rfl
  have hrhs_int : IntegrableOn
      (fun s ↦ A (NormedSpace.exp (s • A) (ξvec + W s)) + g s) (Set.Icc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mp
      (((A.continuous.comp_continuousOn
        (hZ_cont.mono Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht.1).add
        ((hg_int T hT.le).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
          (Set.mem_uIcc_of_le ht.1 ht.2))))
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    ht.1 hrhs_int).mp ⟨hZ_ac, hZ_deriv⟩) t ⟨ht.1, le_rfl⟩

private lemma stateProj₁_hasDerivWithinAt_of_isLinearCaratheodorySolFrom
    {a b : ℝ} {f : ℝ → ℝ} {x : ℝ → ℝ} {Z : ℝ → StateSpace}
    (hZ_sol : ODE.IsLinearCaratheodorySolFrom (companionCLM a b) (forcingVec f) 0 Z)
    (hxZ : Set.EqOn x (fun t ↦ stateProj₁ (Z t)) (Set.Ici 0)) :
    ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (stateProj₂ (Z t)) (Set.Ici 0) t := by
  have hv_cont : ContinuousOn (fun t ↦ stateProj₂ (Z t)) (Set.Ici 0) :=
    stateProj₂.continuous.comp_continuousOn hZ_sol.continuousOn
  let vExt : ℝ → ℝ := fun r ↦ if 0 ≤ r then stateProj₂ (Z r) else stateProj₂ (Z 0)
  have hvExt_cont : Continuous vExt :=
    continuous_if_le continuous_const continuous_id hv_cont continuousOn_const
      fun _ h ↦ by simp [← h]
  intro t ht
  have hx_int : ∀ s ≥ (0 : ℝ), x s = x 0 + ∫ u in (0 : ℝ)..s, vExt u := by
    intro s hs
    rw [hxZ hs, hxZ le_rfl]
    dsimp only
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (μ := volume) stateProj₁
      (hZ_sol.intervalIntegrable_rhs hs)
    rw [hZ_sol.eq_add_intervalIntegral hs, map_add, ← hcomm]
    congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hs] at hu
    rw [stateProj₁_apply]
    change (companionCLM a b (Z u) + forcingVec f u) (Sum.inl ()) =
      if 0 ≤ u then stateProj₂ (Z u) else stateProj₂ (Z 0)
    rw [ite_eq_left_iff.mpr fun h ↦ (h hu.1).elim, stateProj₂_apply]
    simp
  have hftc : HasDerivWithinAt (fun s ↦ ∫ u in (0 : ℝ)..s, vExt u)
      (stateProj₂ (Z t)) (Set.Ici 0) t := by
    have hda : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, vExt u) (vExt t) t :=
      intervalIntegral.integral_hasDerivAt_right (hvExt_cont.intervalIntegrable 0 t)
        (hvExt_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hvExt_cont.continuousAt
    have hvt : vExt t = stateProj₂ (Z t) := ite_eq_left_iff.mpr fun h ↦ (h ht).elim
    rw [hvt] at hda
    exact hda.hasDerivWithinAt
  exact (hftc.const_add (x 0)).congr (fun s hs ↦ hx_int s hs) (hx_int t ht)

/-- **Theorem 5 (existence)**: For any `a, b ∈ ℝ`, `ξ₀, ξ₁ ∈ ℝ`, and
`f ∈ L¹_loc([0, ∞); ℝ)`, `canonicalSol a b f ξ₀ ξ₁` is a second-order Carathéodory solution of
`x'' + a x' + b x = f` with `(x(0), x'(0)) = (ξ₀, ξ₁)`. -/
theorem canonicalSol_isSecondOrderCaratheodorySol (a b : ℝ) {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) (ξ₀ ξ₁ : ℝ) :
    IsSecondOrderCaratheodorySol a b f ξ₀ ξ₁ (canonicalSol a b f ξ₀ ξ₁) := by
  let A : StateSpace →L[ℝ] StateSpace := companionCLM a b
  let g : ℝ → StateSpace := forcingVec f
  let ξvec : StateSpace := stateVec (fun _ ↦ ξ₀) (fun _ ↦ ξ₁) 0
  let Z : ℝ → StateSpace := fun t ↦
    NormedSpace.exp (t • A) (ξvec + ∫ u in (0 : ℝ)..t, NormedSpace.exp ((-u) • A) (g u))
  have hg_int : ∀ T ≥ (0 : ℝ), IntervalIntegrable g volume 0 T :=
    fun T hT ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (integrableOn_forcingVec hf)
  have hW_int : ∀ T ≥ (0 : ℝ),
      IntegrableOn (fun u ↦ NormedSpace.exp ((-u) • A) (g u)) (Set.Icc 0 T) volume :=
    fun _ _ ↦
      integrableOn_exp_neg_companion_forcing_of_integrableOn a b (integrableOn_forcingVec hf)
  have hZ_sol : ODE.IsLinearCaratheodorySolFrom A g 0 Z :=
    variationOfConstants_isLinearCaratheodorySolFrom A g ξvec hg_int hW_int
  have hxZ : Set.EqOn (canonicalSol a b f ξ₀ ξ₁) (fun t ↦ stateProj₁ (Z t)) (Set.Ici 0) := by
    intro t ht
    rw [canonicalSol_def, homSol_eq_exp_companionCLM, zeroInitSol_def]
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
      (NormedSpace.exp (t • A))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (hW_int t ht))
    change _ = stateProj₁ (NormedSpace.exp (t • A)
      (ξvec + ∫ u in (0 : ℝ)..t, NormedSpace.exp ((-u) • A) (g u)))
    rw [map_add, ← hcomm, map_add]
    congr 1
    · rw [stateProj₁_apply]
    · have hsub : (∫ u in (0 : ℝ)..t, NormedSpace.exp (t • A) (NormedSpace.exp ((-u) • A) (g u))) =
          ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (g s) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [← ContinuousLinearMap.exp_add_smul_apply, ← sub_eq_add_neg]
      rw [hsub]
      exact (stateProj₁_integral_exp_forcing a b ht (integrableOn_forcingVec hf)).symm
  let v : ℝ → ℝ := fun t ↦ stateProj₂ (Z t)
  have hxv_eq : Set.EqOn (stateVec (canonicalSol a b f ξ₀ ξ₁) v) Z (Set.Ici 0) := by
    intro t ht
    ext i
    cases i with
    | inl u =>
      cases u
      change (stateVec (canonicalSol a b f ξ₀ ξ₁) v t) (Sum.inl ()) = (Z t) (Sum.inl ())
      rw [stateVec_apply_inl, ← stateProj₁_apply]
      exact hxZ ht
    | inr u =>
      cases u
      exact stateProj₂_apply (Z t)
  have hv0 : v 0 = ξ₁ := by
    change stateProj₂ (Z 0) = ξ₁
    rw [stateProj₂_apply]
    simp [Z, ξvec]
  have hxv_sol :
      ODE.IsLinearCaratheodorySolFrom A g 0 (stateVec (canonicalSol a b f ξ₀ ξ₁) v) := by
    rw [ODE.isLinearCaratheodorySolFrom_iff]
    refine ⟨hZ_sol.continuousOn.congr hxv_eq, fun T hT ↦ ⟨hg_int T hT.le, fun t ht ↦ ?_⟩⟩
    rw [hxv_eq ht.1, hxv_eq le_rfl, hZ_sol.eq_add_intervalIntegral ht.1]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    rw [hxv_eq hs.1]
  exact ⟨canonicalSol_zero a b f ξ₀ ξ₁,
    (stateProj₁.continuous.comp_continuousOn hZ_sol.continuousOn).congr hxZ,
    v, hv0, stateProj₁_hasDerivWithinAt_of_isLinearCaratheodorySolFrom hZ_sol hxZ, hxv_sol⟩

/-- **Theorem 5 (zero-initial-data existence)**: `zeroInitSol a b f` is a second-order
Carathéodory solution of `x'' + a x' + b x = f` with `x(0) = 0, x'(0) = 0`. -/
theorem zeroInitSol_isSecondOrderCaratheodorySol (a b : ℝ) {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) :
    IsSecondOrderCaratheodorySol a b f 0 0 (zeroInitSol a b f) := by
  have h := canonicalSol_isSecondOrderCaratheodorySol a b hf 0 0
  have heq : canonicalSol a b f 0 0 = zeroInitSol a b f :=
    funext (canonicalSol_zero_init a b f)
  rwa [heq] at h

/-- **Theorem 5 (uniqueness)**: Any two second-order Carathéodory solutions with the same
initial state `(ξ₀, ξ₁)` agree on `[0, ∞)` with `canonicalSol a b f ξ₀ ξ₁`. -/
theorem eqOn_canonicalSol_of_isSecondOrderCaratheodorySol {a b : ℝ} {f : ℝ → ℝ} {ξ₀ ξ₁ : ℝ}
    {x : ℝ → ℝ} (hx : IsSecondOrderCaratheodorySol a b f ξ₀ ξ₁ x) :
    Set.EqOn x (canonicalSol a b f ξ₀ ξ₁) (Set.Ici 0) := by
  obtain ⟨hx0, _, v, hv0, _, hsol⟩ := hx
  intro t ht
  have hvoc := hsol.eq_variationOfConstants ht
  have h0 : stateVec x v 0 = stateVec (fun _ ↦ ξ₀) (fun _ ↦ ξ₁) 0 := by
    ext i
    cases i with
    | inl u => cases u; exact hx0
    | inr u => cases u; exact hv0
  rw [h0, sub_zero] at hvoc
  have hcoord := congrArg stateProj₁ hvoc
  rw [stateProj₁_apply, stateVec_apply_inl, map_add, stateProj₁_apply,
    ← homSol_eq_exp_companionCLM] at hcoord
  rw [hcoord, canonicalSol_def, zeroInitSol_def]
  congr 1
  exact stateProj₁_integral_exp_forcing a b ht
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp (hsol.intervalIntegrable ht))

end Papers.arxiv_2603_25545

end
