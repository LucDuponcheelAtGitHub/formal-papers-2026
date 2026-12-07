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

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2609_14378.Defs
public import TauCeti.Geometry.Symplectic.Hamiltonian.Flow
public import TauCeti.Geometry.Symplectic.Prod.Basic
public import TauCeti.Geometry.Symplectic.StandardCompatible
public import TauCeti.Geometry.Symplectic.SymplecticTransport

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Determinant.Prod

/-!
# Separable Quartic Saddle Model, Global Cutoff Flow, and Block-Diagonal Reduction

Formalizes the first half of Section 4.1 (`\label{sec:benchmarks}`, Eqs. 339-386) of
Stephen Wiggins, *From Transition-State Geometry to Gap Times: What Lagrangian Betweenness
Measures in Chemical Reaction Dynamics* (`arXiv:2609.14378v2`), under standard Lean axioms.
Source correspondence: `LB_HCN_arxiv_v2.tex` (v1), Sec. 4.1,
Eqs. (340), (345)-(348), (352)-(355), (361), (365), (372), (379)-(386). Errata: None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Papers.arxiv_2609_14378

/-! ### Phase Spaces, Projections, and Symplectic Forms -/

/-- The 2-dimensional hyperbolic (or center) phase plane `(x, p_x) ∈ ℝ²`. -/
abbrev HypPhase := EuclideanSpace ℝ (Fin 2)

/-- The 4-dimensional separable quartic phase space `(x, p_x, y, p_y) ∈ ℝ⁴`. -/
abbrev QuarticPhase := EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)

/-- Continuous linear isomorphism `(ℝ × ℝ) ≃L[ℝ] HypPhase`. -/
noncomputable def hypPairCLE : (ℝ × ℝ) ≃L[ℝ] HypPhase :=
  let e : (ℝ × ℝ) ≃ₗ[ℝ] HypPhase :=
    { toFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2], invFun := fun z ↦ (z.ofLp 0, z.ofLp 1)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun _ ↦ rfl, right_inv := fun z ↦ by ext i; fin_cases i <;> rfl }
  ⟨e, e.toLinearMap.continuous_of_finiteDimensional,
    e.symm.toLinearMap.continuous_of_finiteDimensional⟩

@[simp] theorem hypPairCLE_ofLp_zero (p : ℝ × ℝ) : (hypPairCLE p).ofLp 0 = p.1 := by
  rw [hypPairCLE]; rfl
@[simp] theorem hypPairCLE_ofLp_one (p : ℝ × ℝ) : (hypPairCLE p).ofLp 1 = p.2 := by
  rw [hypPairCLE]; rfl
@[simp] theorem hypPairCLE_symm_apply (z : HypPhase) :
    hypPairCLE.symm z = (z.ofLp 0, z.ofLp 1) := by rw [hypPairCLE]; rfl

/-- Projection from `QuarticPhase` onto the hyperbolic plane `(x, p_x)`. -/
noncomputable def quarticHypProj : QuarticPhase →L[ℝ] HypPhase :=
  ⟨{ toFun := fun z ↦ WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inl i))
     map_add' := fun _ _ ↦ by ext i; rfl, map_smul' := fun _ _ ↦ by ext i; rfl },
    LinearMap.continuous_of_finiteDimensional _⟩

@[simp] theorem quarticHypProj_ofLp (z : QuarticPhase) (i : Fin 2) :
    (quarticHypProj z).ofLp i = z.ofLp (Sum.inl i) := by rw [quarticHypProj]; rfl

/-- Projection from `QuarticPhase` onto the center plane `(y, p_y)`. -/
noncomputable def quarticCenProj : QuarticPhase →L[ℝ] HypPhase :=
  ⟨{ toFun := fun z ↦ WithLp.toLp 2 (fun j ↦ z.ofLp (Sum.inr j))
     map_add' := fun _ _ ↦ by ext j; rfl, map_smul' := fun _ _ ↦ by ext j; rfl },
    LinearMap.continuous_of_finiteDimensional _⟩

@[simp] theorem quarticCenProj_ofLp (z : QuarticPhase) (j : Fin 2) :
    (quarticCenProj z).ofLp j = z.ofLp (Sum.inr j) := by rw [quarticCenProj]; rfl

/-- Continuous linear assembly `(z_hyp, z_cen) ≃L[ℝ] QuarticPhase`. -/
noncomputable def quarticPairCLE : (HypPhase × HypPhase) ≃L[ℝ] QuarticPhase :=
  let e : (HypPhase × HypPhase) ≃ₗ[ℝ] QuarticPhase :=
    { toFun := fun p ↦ WithLp.toLp 2 (Sum.elim p.1.ofLp p.2.ofLp)
      invFun := fun z ↦ (quarticHypProj z, quarticCenProj z)
      map_add' := fun _ _ ↦ by ext i; cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; cases i <;> rfl
      left_inv := fun p ↦ by ext i <;> simp, right_inv := fun z ↦ by ext i; cases i <;> simp }
  ⟨e, e.toLinearMap.continuous_of_finiteDimensional,
    e.symm.toLinearMap.continuous_of_finiteDimensional⟩

theorem quarticPairCLE_def (p : HypPhase × HypPhase) :
    quarticPairCLE p = WithLp.toLp 2 (Sum.elim p.1.ofLp p.2.ofLp) := by rw [quarticPairCLE]; rfl
@[simp] theorem quarticHypProj_quarticPairCLE (z₁ z₂ : HypPhase) :
    quarticHypProj (quarticPairCLE (z₁, z₂)) = z₁ := by ext i; simp [quarticPairCLE_def]
@[simp] theorem quarticCenProj_quarticPairCLE (z₁ z₂ : HypPhase) :
    quarticCenProj (quarticPairCLE (z₁, z₂)) = z₂ := by ext j; simp [quarticPairCLE_def]
@[simp] theorem quarticPairCLE_proj (z : QuarticPhase) :
    quarticPairCLE (quarticHypProj z, quarticCenProj z) = z := by
  ext i; cases i <;> simp [quarticPairCLE_def]

/-- Canonical symplectic form `ω = dx ∧ dp_x` on `HypPhase`. -/
noncomputable def hypSymplecticForm : TauCeti.SymplecticForm HypPhase :=
  (TauCeti.stdSymplecticForm (V := ℝ)).transport hypPairCLE.toLinearEquiv

@[simp] theorem hypSymplecticForm_apply (u v : HypPhase) :
    hypSymplecticForm u v = u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0 := by
  rw [hypSymplecticForm]
  change TauCeti.stdSymplecticForm (hypPairCLE.symm u) (hypPairCLE.symm v) = _
  simp [RCLike.inner_apply, mul_comm]

/-- Canonical symplectic form `ω = dx ∧ dp_x + dy ∧ dp_y` on `QuarticPhase`. -/
noncomputable def quarticSymplecticForm : TauCeti.SymplecticForm QuarticPhase :=
  (hypSymplecticForm.prod hypSymplecticForm).transport quarticPairCLE.toLinearEquiv

@[simp] theorem quarticSymplecticForm_apply (u v : QuarticPhase) :
    quarticSymplecticForm u v =
      (u.ofLp (Sum.inl 0) * v.ofLp (Sum.inl 1) - u.ofLp (Sum.inl 1) * v.ofLp (Sum.inl 0)) +
        (u.ofLp (Sum.inr 0) * v.ofLp (Sum.inr 1) - u.ofLp (Sum.inr 1) * v.ofLp (Sum.inr 0)) := by
  rw [quarticSymplecticForm]
  change (hypSymplecticForm.prod hypSymplecticForm)
    (quarticPairCLE.symm u) (quarticPairCLE.symm v) = _
  simp [show ∀ q : QuarticPhase, quarticPairCLE.symm q =
    (quarticHypProj q, quarticCenProj q) from fun q ↦ by rw [quarticPairCLE]; rfl]

/-! ### Hamiltonians and Vector Fields -/

/-- Coordinate projection `z ↦ z.ofLp i` on `HypPhase`. -/
noncomputable def hypCoord (i : Fin 2) : HypPhase →L[ℝ] ℝ :=
  ⟨{ toFun := fun z ↦ z.ofLp i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
    LinearMap.continuous_of_finiteDimensional _⟩

@[simp] theorem hypCoord_apply (i : Fin 2) (z : HypPhase) : hypCoord i z = z.ofLp i := by
  rw [hypCoord]; rfl

/-- Hyperbolic quartic Hamiltonian `H_hyp(x, p_x) = p_x^2 / 2 - x^2 / 2 + x^4 / 4` (Eq. 345). -/
noncomputable def quarticHypHam (z : HypPhase) : ℝ :=
  z.ofLp 1 ^ 2 / 2 - z.ofLp 0 ^ 2 / 2 + z.ofLp 0 ^ 4 / 4

theorem quarticHypHam_def (z : HypPhase) :
    quarticHypHam z = z.ofLp 1 ^ 2 / 2 - z.ofLp 0 ^ 2 / 2 + z.ofLp 0 ^ 4 / 4 := by
  rw [quarticHypHam]
@[simp] theorem quarticHypHam_zero : quarticHypHam 0 = 0 := by simp [quarticHypHam_def]

/-- Harmonic center Hamiltonian `H_cen(y, p_y) = (p_y^2 + y^2) / 2` (Eq. 347). -/
noncomputable def quarticCenHam (w : HypPhase) : ℝ := (w.ofLp 1 ^ 2 + w.ofLp 0 ^ 2) / 2

theorem quarticCenHam_def (w : HypPhase) :
    quarticCenHam w = (w.ofLp 1 ^ 2 + w.ofLp 0 ^ 2) / 2 := by rw [quarticCenHam]
theorem quarticCenHam_nonneg (w : HypPhase) : 0 ≤ quarticCenHam w := by
  rw [quarticCenHam_def]; positivity

/-- Full separable quartic Hamiltonian `H = H_hyp + H_cen` (Eq. 340). -/
noncomputable def quarticHam (z : QuarticPhase) : ℝ :=
  quarticHypHam (quarticHypProj z) + quarticCenHam (quarticCenProj z)

theorem quarticHam_def (z : QuarticPhase) :
    quarticHam z = quarticHypHam (quarticHypProj z) + quarticCenHam (quarticCenProj z) := by
  rw [quarticHam]
theorem quarticHypHam_le_quarticHam (z : QuarticPhase) :
    quarticHypHam (quarticHypProj z) ≤ quarticHam z := by
  rw [quarticHam_def]; linarith [quarticCenHam_nonneg (quarticCenProj z)]

/-- Exact hyperbolic Hamilton vector field `X_{H_hyp}(x, p_x) = (p_x, x - x^3)` (Eq. 352). -/
noncomputable def hypHamiltonianVF (z : HypPhase) : HypPhase :=
  hypPairCLE (z.ofLp 1, z.ofLp 0 - z.ofLp 0 ^ 3)

theorem hypHamiltonianVF_def (z : HypPhase) :
    hypHamiltonianVF z = hypPairCLE (z.ofLp 1, z.ofLp 0 - z.ofLp 0 ^ 3) := by
  rw [hypHamiltonianVF]

/-- Exact center Hamilton vector field `X_{H_cen}(y, p_y) = (p_y, -y)` (Eq. 354). -/
noncomputable def cenHamiltonianVF (w : HypPhase) : HypPhase := hypPairCLE (w.ofLp 1, -w.ofLp 0)

theorem cenHamiltonianVF_def (w : HypPhase) :
    cenHamiltonianVF w = hypPairCLE (w.ofLp 1, -w.ofLp 0) := by rw [cenHamiltonianVF]

/-- Full separable quartic Hamilton vector field `X_H = (X_{H_hyp}, X_{H_cen})`. -/
noncomputable def quarticHamiltonianVF (z : QuarticPhase) : QuarticPhase :=
  quarticPairCLE (hypHamiltonianVF (quarticHypProj z), cenHamiltonianVF (quarticCenProj z))

theorem quarticHamiltonianVF_def (z : QuarticPhase) :
    quarticHamiltonianVF z = quarticPairCLE
      (hypHamiltonianVF (quarticHypProj z), cenHamiltonianVF (quarticCenProj z)) := by
  rw [quarticHamiltonianVF]

theorem contDiff_quarticHypHam (n : WithTop ℕ∞) : ContDiff ℝ n quarticHypHam := by
  have h0 : ContDiff ℝ n (hypCoord 0) := (hypCoord 0).contDiff
  have h1 : ContDiff ℝ n (hypCoord 1) := (hypCoord 1).contDiff
  rw [show quarticHypHam = fun z ↦ hypCoord 1 z ^ 2 / 2 - hypCoord 0 z ^ 2 / 2 +
    hypCoord 0 z ^ 4 / 4 from funext fun z ↦ by simp [quarticHypHam_def]]
  exact (((h1.pow 2).div_const 2).sub ((h0.pow 2).div_const 2)).add ((h0.pow 4).div_const 4)

theorem hasFDerivAt_quarticHypHam (z : HypPhase) :
    HasFDerivAt quarticHypHam
      ((-z.ofLp 0 + z.ofLp 0 ^ 3) • hypCoord 0 + z.ofLp 1 • hypCoord 1) z := by
  have h0 := (hypCoord 0).hasFDerivAt (x := z); have h1 := (hypCoord 1).hasFDerivAt (x := z)
  have h := (((h1.pow 2).mul_const (2⁻¹ : ℝ)).sub ((h0.pow 2).mul_const (2⁻¹ : ℝ))).add
    ((h0.pow 4).mul_const (4⁻¹ : ℝ))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
    simp [quarticHypHam_def]; ring)).congr_fderiv (by ext v; simp; ring)

theorem hypSymplecticForm_hamiltonianVectorField_eq (z : HypPhase) :
    hypSymplecticForm.hamiltonianVectorField quarticHypHam z = hypHamiltonianVF z := by
  symm; rw [hypSymplecticForm.eq_hamiltonianVectorField_iff, (hasFDerivAt_quarticHypHam z).fderiv]
  intro v; simp [hypHamiltonianVF_def]; ring

theorem quarticSymplecticForm_hamiltonianVectorField_eq (z : QuarticPhase) :
    quarticSymplecticForm.hamiltonianVectorField quarticHam z = quarticHamiltonianVF z := by
  have hcen : HasFDerivAt quarticCenHam _ (quarticCenProj z) :=
    ((((hypCoord 1).hasFDerivAt.pow 2).add ((hypCoord 0).hasFDerivAt.pow 2)).mul_const
      (2⁻¹ : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        simp [quarticCenHam_def]; ring)
  have hsum : HasFDerivAt quarticHam _ z :=
    (((hasFDerivAt_quarticHypHam (quarticHypProj z)).comp z quarticHypProj.hasFDerivAt).add
      (hcen.comp z quarticCenProj.hasFDerivAt)).congr_of_eventuallyEq
        (Eventually.of_forall quarticHam_def)
  symm; rw [quarticSymplecticForm.eq_hamiltonianVectorField_iff, hsum.fderiv]
  intro v; simp [quarticHamiltonianVF_def, hypHamiltonianVF_def, cenHamiltonianVF_def,
    quarticPairCLE_def]; ring

/-! ### Exact Separatrices and Energy Section -/

/-- Exact hyperbolic separatrix characterization `H_hyp(x, p_x) = 0` (Eq. 372). -/
theorem quarticHypHam_eq_zero_iff (z : HypPhase) :
    quarticHypHam z = 0 ↔
      |z.ofLp 0| ≤ Real.sqrt 2 ∧
        (z.ofLp 1 = z.ofLp 0 * Real.sqrt (1 - z.ofLp 0 ^ 2 / 2) ∨
          z.ofLp 1 = -(z.ofLp 0 * Real.sqrt (1 - z.ofLp 0 ^ 2 / 2))) := by
  set x := z.ofLp 0; set p := z.ofLp 1; rw [quarticHypHam_def]
  have hsq2 : ∀ hx : |x| ≤ Real.sqrt 2, 0 ≤ 1 - x ^ 2 / 2 := fun hx ↦ by
    have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs, Real.sq_sqrt (by norm_num)] at h; linarith
  constructor
  · intro h
    have hp2 : p ^ 2 = x ^ 2 * (1 - x ^ 2 / 2) := by linarith
    have hx_le : |x| ≤ Real.sqrt 2 := by
      by_contra! hgt
      have := pow_lt_pow_left₀ hgt (by positivity) two_ne_zero
      rw [sq_abs, Real.sq_sqrt (by norm_num)] at this; nlinarith [sq_nonneg p, sq_nonneg x]
    exact ⟨hx_le, sq_eq_sq_iff_eq_or_eq_neg.mp
      (by rw [mul_pow, Real.sq_sqrt (hsq2 hx_le), hp2])⟩
  · rintro ⟨hx_le, hbr | hbr⟩
    all_goals
      have hp2 : p ^ 2 = x ^ 2 * (1 - x ^ 2 / 2) := by
        simp only [hbr, neg_sq, mul_pow, Real.sq_sqrt (hsq2 hx_le)]
      linarith

/-- Center momentum `p_y = sqrt(2 (E - H_hyp(x, p_x)))` on `y = 0, p_y > 0` (Eq. 365). -/
noncomputable def quarticSectionPy (E : ℝ) (z : HypPhase) : ℝ :=
  Real.sqrt (2 * (E - quarticHypHam z))

theorem quarticSectionPy_def (E : ℝ) (z : HypPhase) :
    quarticSectionPy E z = Real.sqrt (2 * (E - quarticHypHam z)) := by rw [quarticSectionPy]
theorem quarticSectionPy_pos_of_lt {E : ℝ} {z : HypPhase} (hz : quarticHypHam z < E) :
    0 < quarticSectionPy E z := Real.sqrt_pos.mpr (by linarith)

/-- Lift `(x, p_x)` onto the 2D section `y = 0, p_y = quarticSectionPy E (x, p_x)`. -/
noncomputable def quarticSectionLift (E : ℝ) (z : HypPhase) : QuarticPhase :=
  quarticPairCLE (z, hypPairCLE (0, quarticSectionPy E z))

theorem quarticSectionLift_def (E : ℝ) (z : HypPhase) :
    quarticSectionLift E z = quarticPairCLE (z, hypPairCLE (0, quarticSectionPy E z)) := by
  rw [quarticSectionLift]
theorem quarticHam_quarticSectionLift {E : ℝ} {z : HypPhase} (hz : quarticHypHam z ≤ E) :
    quarticHam (quarticSectionLift E z) = E := by
  rw [quarticSectionLift_def, quarticHam_def, quarticHypProj_quarticPairCLE,
    quarticCenProj_quarticPairCLE, quarticCenHam_def, hypPairCLE_ofLp_zero,
    hypPairCLE_ofLp_one, quarticSectionPy_def, Real.sq_sqrt (by linarith)]; ring

theorem quarticPeriodicOrbit_ham_eq (E : ℝ) {z : QuarticPhase} (hz : quarticHypProj z = 0) :
    quarticHam z = E ↔ (quarticCenProj z).ofLp 0 ^ 2 + (quarticCenProj z).ofLp 1 ^ 2 = 2 * E := by
  rw [quarticHam_def, hz, quarticHypHam_zero, zero_add, quarticCenHam_def]
  constructor <;> intro h <;> linarith

/-! ### Coercivity, Smooth Cutoff, and Global Uncut Hyperbolic Flow -/

/-- Coercivity radius `cutoffRadius E = sqrt(max (2E + 3) 1)`. -/
noncomputable def cutoffRadius (E : ℝ) : ℝ := Real.sqrt (max (2 * E + 3) 1)

theorem cutoffRadius_def (E : ℝ) : cutoffRadius E = Real.sqrt (max (2 * E + 3) 1) := by
  rw [cutoffRadius]
theorem cutoffRadius_pos (E : ℝ) : 0 < cutoffRadius E :=
  Real.sqrt_pos.mpr (lt_max_of_lt_right zero_lt_one)

theorem norm_sq_hypPhase_eq (z : HypPhase) : ‖z‖ ^ 2 = z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- Energy coercivity on `HypPhase`: `H_hyp(z) ≤ E` implies `‖z‖² ≤ 2E + 2`. -/
theorem norm_sq_le_of_quarticHypHam_le {E : ℝ} {z : HypPhase} (hz : quarticHypHam z ≤ E) :
    ‖z‖ ^ 2 ≤ 2 * E + 2 := by
  rw [norm_sq_hypPhase_eq]; rw [quarticHypHam_def] at hz
  nlinarith [sq_nonneg (z.ofLp 0 ^ 2 - 2)]

theorem norm_lt_cutoffRadius_of_quarticHypHam_lt {E : ℝ} {z : HypPhase}
    (hz : quarticHypHam z < E + 1 / 2) : ‖z‖ < cutoffRadius E := by
  refine (sq_lt_sq₀ (norm_nonneg z) (cutoffRadius_pos E).le).mp ?_
  rw [cutoffRadius_def, Real.sq_sqrt (le_max_of_le_right zero_le_one)]
  exact (norm_sq_le_of_quarticHypHam_le (E := quarticHypHam z) le_rfl).trans_lt
    ((by linarith : 2 * quarticHypHam z + 2 < 2 * E + 3).trans_le (le_max_left _ _))
theorem norm_lt_cutoffRadius_of_quarticHypHam_le {E : ℝ} {z : HypPhase}
    (hz : quarticHypHam z ≤ E) : ‖z‖ < cutoffRadius E :=
  norm_lt_cutoffRadius_of_quarticHypHam_lt (by linarith)

/-- Smooth bump function `χ` equal to `1` on `closedBall 0 (cutoffRadius E)`. -/
noncomputable def quarticCutoffBump (E : ℝ) : ContDiffBump (0 : HypPhase) :=
  ⟨cutoffRadius E, cutoffRadius E + 1, cutoffRadius_pos E, lt_add_one _⟩

/-- Cutoff Hamiltonian `G(z) = χ(z) * (H_hyp(z) - (E + 2))`. -/
noncomputable def quarticCutoffHam (E : ℝ) (z : HypPhase) : ℝ :=
  (quarticCutoffBump E) z * (quarticHypHam z - (E + 2))

theorem quarticCutoffHam_def (E : ℝ) (z : HypPhase) :
    quarticCutoffHam E z = (quarticCutoffBump E) z * (quarticHypHam z - (E + 2)) := by
  rw [quarticCutoffHam]
theorem contDiff_quarticCutoffHam_nat (E : ℝ) (n : ℕ) :
    ContDiff ℝ (n : WithTop ℕ∞) (quarticCutoffHam E) :=
  ((quarticCutoffBump E).contDiff (n := (n : ℕ∞))).mul
    ((contDiff_quarticHypHam _).sub contDiff_const)
theorem hasCompactSupport_quarticCutoffHam (E : ℝ) : HasCompactSupport (quarticCutoffHam E) :=
  (quarticCutoffBump E).hasCompactSupport.mul_right

private theorem exists_lipschitz_quarticCutoffVF (E : ℝ) :
    ∃ K, LipschitzWith K (hypSymplecticForm.hamiltonianVectorField (quarticCutoffHam E)) :=
  hypSymplecticForm.exists_lipschitzWith_hamiltonianVectorField
    (contDiff_quarticCutoffHam_nat E 2) (hasCompactSupport_quarticCutoffHam E)

/-- Global Hamiltonian flow of `G_E` on `HypPhase`, solving the exact uncut Hamilton equations
for all `t : ℝ` whenever `H_hyp(z₀) ≤ E`. -/
noncomputable def quarticHypFlow (E : ℝ) : Flow ℝ HypPhase :=
  hypSymplecticForm.hamiltonianFlow (quarticCutoffHam E)
    (exists_lipschitz_quarticCutoffVF E).choose_spec

private lemma quarticHypFlow_eq_hamFlow (E : ℝ) :
    quarticHypFlow E = hypSymplecticForm.hamiltonianFlow (quarticCutoffHam E)
      (exists_lipschitz_quarticCutoffVF E).choose_spec := rfl

theorem quarticHypFlow_symplectic (E t : ℝ) (z u v : HypPhase) :
    hypSymplecticForm (fderiv ℝ (quarticHypFlow E t) z u)
        (fderiv ℝ (quarticHypFlow E t) z v) = hypSymplecticForm u v :=
  hypSymplecticForm.apply_fderiv_hamiltonianFlow (quarticCutoffHam E)
    (exists_lipschitz_quarticCutoffVF E).choose_spec (contDiff_quarticCutoffHam_nat E 2) t z u v

theorem contDiff_quarticHypFlow_apply (E : ℝ) (n : ℕ) (t : ℝ) :
    ContDiff ℝ (n + 1) (quarticHypFlow E t) :=
  hypSymplecticForm.contDiff_hamiltonianFlow_apply (quarticCutoffHam E) n
    (exists_lipschitz_quarticCutoffVF E).choose_spec
    (by exact_mod_cast contDiff_quarticCutoffHam_nat E (n + 2)) t
theorem differentiable_quarticHypFlow_apply (E t : ℝ) : Differentiable ℝ (quarticHypFlow E t) :=
  (contDiff_quarticHypFlow_apply E 0 t).differentiable (by norm_num)

private lemma quarticHypFlow_ball_and_conserves_of_lt {E : ℝ} {z₀ : HypPhase}
    (hz₀ : quarticHypHam z₀ < E + 1 / 2) (t : ℝ) :
    quarticHypFlow E t z₀ ∈ Metric.ball (0 : HypPhase) (cutoffRadius E) ∧
      quarticHypHam (quarticHypFlow E t z₀) = quarticHypHam z₀ := by
  have h0 : z₀ ∈ Metric.closedBall (0 : HypPhase) (quarticCutoffBump E).rIn := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_lt_cutoffRadius_of_quarticHypHam_lt hz₀).le
  have hc := hypSymplecticForm.hamiltonianFlow_conserves (quarticCutoffHam E)
    (exists_lipschitz_quarticCutoffVF E).choose_spec t z₀
  rw [← quarticHypFlow_eq_hamFlow, quarticCutoffHam_def, quarticCutoffHam_def,
    (quarticCutoffBump E).one_of_mem_closedBall h0, one_mul] at hc
  have hle : quarticHypHam (quarticHypFlow E t z₀) ≤ quarticHypHam z₀ := by
    by_contra! hgt
    rcases le_or_gt 0 (quarticHypHam (quarticHypFlow E t z₀) - (E + 2)) with hp | hn
    · linarith [mul_nonneg ((quarticCutoffBump E).nonneg (x := quarticHypFlow E t z₀)) hp]
    · linarith [mul_le_mul_of_nonpos_right
        ((quarticCutoffBump E).le_one (x := quarticHypFlow E t z₀)) hn.le]
  have hmem : quarticHypFlow E t z₀ ∈ Metric.ball (0 : HypPhase) (cutoffRadius E) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact norm_lt_cutoffRadius_of_quarticHypHam_lt (hle.trans_lt hz₀)
  rw [(quarticCutoffBump E).one_of_mem_closedBall (Metric.ball_subset_closedBall hmem),
    one_mul] at hc; exact ⟨hmem, by linarith⟩

theorem quarticHypFlow_mem_ball_of_lt {E : ℝ} {z₀ : HypPhase} (hz₀ : quarticHypHam z₀ < E + 1 / 2)
    (t : ℝ) : quarticHypFlow E t z₀ ∈ Metric.ball (0 : HypPhase) (cutoffRadius E) :=
  (quarticHypFlow_ball_and_conserves_of_lt hz₀ t).1
theorem quarticHypFlow_mem_ball_of_le {E : ℝ} {z₀ : HypPhase} (hz₀ : quarticHypHam z₀ ≤ E)
    (t : ℝ) : quarticHypFlow E t z₀ ∈ Metric.ball (0 : HypPhase) (cutoffRadius E) :=
  quarticHypFlow_mem_ball_of_lt (by linarith) t

theorem quarticHypFlow_conserves_of_lt {E : ℝ} {z₀ : HypPhase}
    (hz₀ : quarticHypHam z₀ < E + 1 / 2) (t : ℝ) :
    quarticHypHam (quarticHypFlow E t z₀) = quarticHypHam z₀ :=
  (quarticHypFlow_ball_and_conserves_of_lt hz₀ t).2
/-- Conservation of `H_hyp` along `quarticHypFlow E` for sublevel initial data `H_hyp(z₀) ≤ E`. -/
theorem quarticHypFlow_conserves {E : ℝ} {z₀ : HypPhase} (hz₀ : quarticHypHam z₀ ≤ E) (t : ℝ) :
    quarticHypHam (quarticHypFlow E t z₀) = quarticHypHam z₀ :=
  quarticHypFlow_conserves_of_lt (by linarith) t

private lemma cutoffVF_eq_hypVF_of_mem_ball {E : ℝ} {z : HypPhase}
    (hz : z ∈ Metric.ball (0 : HypPhase) (cutoffRadius E)) :
    hypSymplecticForm.hamiltonianVectorField (quarticCutoffHam E) z = hypHamiltonianVF z := by
  have hG : quarticCutoffHam E =ᶠ[𝓝 z] fun w ↦ quarticHypHam w + -(E + 2) := by
    filter_upwards [(quarticCutoffBump E).eventuallyEq_one_of_mem_ball hz] with w hw
    simp [quarticCutoffHam_def, hw, sub_eq_add_neg]
  rw [hypSymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq hG,
    hypSymplecticForm.hamiltonianVectorField_add_const,
    hypSymplecticForm_hamiltonianVectorField_eq]

theorem hasDerivAt_quarticHypFlow_of_lt {E : ℝ} {z₀ : HypPhase}
    (hz₀ : quarticHypHam z₀ < E + 1 / 2) (t : ℝ) :
    HasDerivAt (fun s ↦ quarticHypFlow E s z₀) (hypHamiltonianVF (quarticHypFlow E t z₀)) t := by
  have hd := hypSymplecticForm.hasDerivAt_hamiltonianFlow (quarticCutoffHam E)
    (exists_lipschitz_quarticCutoffVF E).choose_spec z₀ t
  rw [← quarticHypFlow_eq_hamFlow] at hd
  rwa [cutoffVF_eq_hypVF_of_mem_ball (quarticHypFlow_mem_ball_of_lt hz₀ t)] at hd
/-- Exact uncut Hamilton equations `d/dt Φ_hyp^t(z₀) = X_{H_hyp}(Φ_hyp^t(z₀))` for all `t`. -/
theorem hasDerivAt_quarticHypFlow {E : ℝ} {z₀ : HypPhase} (hz₀ : quarticHypHam z₀ ≤ E) (t : ℝ) :
    HasDerivAt (fun s ↦ quarticHypFlow E s z₀) (hypHamiltonianVF (quarticHypFlow E t z₀)) t :=
  hasDerivAt_quarticHypFlow_of_lt (by linarith) t

theorem hasDerivAt_quarticHypFlow_coord {E : ℝ} {z₀ : HypPhase} (hz₀ : quarticHypHam z₀ ≤ E)
    (t : ℝ) :
    HasDerivAt (fun s ↦ (quarticHypFlow E s z₀).ofLp 0) ((quarticHypFlow E t z₀).ofLp 1) t ∧
      HasDerivAt (fun s ↦ (quarticHypFlow E s z₀).ofLp 1)
        ((quarticHypFlow E t z₀).ofLp 0 - (quarticHypFlow E t z₀).ofLp 0 ^ 3) t :=
  ⟨by simpa [Function.comp_def, hypHamiltonianVF_def] using
      (hypCoord 0).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_quarticHypFlow hz₀ t),
    by simpa [Function.comp_def, hypHamiltonianVF_def] using
      (hypCoord 1).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_quarticHypFlow hz₀ t)⟩

/-! ### Center Rotation Flow and Full Separable Flow -/

/-- Planar orthogonal rotation matrix `R_t = [[cos t, sin t], [-sin t, cos t]]` (Eq. 379). -/
noncomputable def quarticCenRotMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t]

theorem quarticCenRotMatrix_def (t : ℝ) :
    quarticCenRotMatrix t = !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] := by
  rw [quarticCenRotMatrix]
@[simp] theorem quarticCenRotMatrix_zero : quarticCenRotMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quarticCenRotMatrix_def]
theorem quarticCenRotMatrix_add (t₁ t₂ : ℝ) :
    quarticCenRotMatrix (t₁ + t₂) = quarticCenRotMatrix t₁ * quarticCenRotMatrix t₂ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [quarticCenRotMatrix_def, Matrix.mul_apply, Real.cos_add, Real.sin_add] <;> ring

/-- Continuous linear center rotation operator `w ↦ R_t w` on `HypPhase`. -/
noncomputable def quarticCenRotCLM (t : ℝ) : HypPhase →L[ℝ] HypPhase :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (quarticCenRotMatrix t)

theorem quarticCenRotCLM_def (t : ℝ) :
    quarticCenRotCLM t = Matrix.toEuclideanCLM (𝕜 := ℝ) (quarticCenRotMatrix t) := by
  rw [quarticCenRotCLM]
@[simp] theorem quarticCenRotCLM_zero : quarticCenRotCLM 0 = 1 := by simp [quarticCenRotCLM_def]
@[simp] theorem quarticCenRotCLM_ofLp_zero (t : ℝ) (w : HypPhase) :
    (quarticCenRotCLM t w).ofLp 0 = Real.cos t * w.ofLp 0 + Real.sin t * w.ofLp 1 := by
  rw [quarticCenRotCLM_def, Matrix.ofLp_toEuclideanCLM, quarticCenRotMatrix_def]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
@[simp] theorem quarticCenRotCLM_ofLp_one (t : ℝ) (w : HypPhase) :
    (quarticCenRotCLM t w).ofLp 1 = -Real.sin t * w.ofLp 0 + Real.cos t * w.ofLp 1 := by
  rw [quarticCenRotCLM_def, Matrix.ofLp_toEuclideanCLM, quarticCenRotMatrix_def]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem norm_quarticCenRotCLM (t : ℝ) (w : HypPhase) : ‖quarticCenRotCLM t w‖ = ‖w‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_hypPhase_eq, norm_sq_hypPhase_eq, quarticCenRotCLM_ofLp_zero,
    quarticCenRotCLM_ofLp_one]
  linear_combination (w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2) * Real.sin_sq_add_cos_sq t

@[simp] theorem sigmaMax_quarticCenRotCLM (t : ℝ) : sigmaMax (quarticCenRotCLM t) = 1 := by
  refine le_antisymm ((sigmaMax_le_iff zero_le_one).mpr fun w ↦ by
    rw [norm_quarticCenRotCLM, one_mul]) ?_
  let e₀ : HypPhase := EuclideanSpace.single 0 1
  simpa [norm_quarticCenRotCLM, show ‖e₀‖ = 1 by simp [e₀, PiLp.norm_single]] using
    norm_apply_le_sigmaMax_mul (quarticCenRotCLM t) e₀

/-- Exact harmonic center flow `Φ_cen^t(w) = R_t w`. -/
noncomputable def quarticCenFlow : Flow ℝ HypPhase where
  toFun t w := quarticCenRotCLM t w
  cont' := by
    have hmat : Continuous quarticCenRotMatrix :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ by
        fin_cases i <;> fin_cases j <;> (dsimp [quarticCenRotMatrix]; fun_prop)
    exact (Matrix.continuous_toEuclideanCLM.comp (hmat.comp continuous_fst)).clm_apply
      continuous_snd
  map_add' t₁ t₂ w := by
    simp only [quarticCenRotCLM_def, quarticCenRotMatrix_add, map_mul, mul_apply_eq_comp]
  map_zero' w := by simp

@[simp] theorem quarticCenFlow_apply (t : ℝ) (w : HypPhase) :
    quarticCenFlow t w = quarticCenRotCLM t w := by rw [quarticCenFlow]

theorem hasDerivAt_quarticCenFlow (w : HypPhase) (t : ℝ) :
    HasDerivAt (fun s ↦ quarticCenFlow s w) (cenHamiltonianVF (quarticCenFlow t w)) t := by
  have h0 : HasDerivAt (fun s ↦ Real.cos s * w.ofLp 0 + Real.sin s * w.ofLp 1)
      (-Real.sin t * w.ofLp 0 + Real.cos t * w.ofLp 1) t := by
    convert (((Real.hasDerivAt_cos t).mul_const (w.ofLp 0)).add
      ((Real.hasDerivAt_sin t).mul_const (w.ofLp 1))) using 1
  have h1 : HasDerivAt (fun s ↦ -Real.sin s * w.ofLp 0 + Real.cos s * w.ofLp 1)
      (-(Real.cos t * w.ofLp 0 + Real.sin t * w.ofLp 1)) t := by
    convert ((((Real.hasDerivAt_sin t).neg).mul_const (w.ofLp 0)).add
      ((Real.hasDerivAt_cos t).mul_const (w.ofLp 1))) using 1; ring
  refine ((hypPairCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (h0.prodMk h1)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      ext i; fin_cases i <;> simp)).congr_deriv ?_
  ext i; fin_cases i <;> simp [cenHamiltonianVF_def]

theorem quarticCenFlow_conserves (t : ℝ) (w : HypPhase) :
    quarticCenHam (quarticCenFlow t w) = quarticCenHam w := by
  rw [quarticCenFlow_apply, quarticCenHam_def, quarticCenHam_def,
    quarticCenRotCLM_ofLp_zero, quarticCenRotCLM_ofLp_one]
  linear_combination (1 / 2 * (w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2)) * Real.sin_sq_add_cos_sq t

/-- Full separable 2-DOF flow `Φ^t` on `QuarticPhase`. -/
noncomputable def quarticFullFlow (E : ℝ) : Flow ℝ QuarticPhase where
  toFun t z := quarticPairCLE (quarticHypFlow E t (quarticHypProj z),
    quarticCenFlow t (quarticCenProj z))
  cont' := quarticPairCLE.continuous.comp
    (((quarticHypFlow E).continuous continuous_fst (quarticHypProj.continuous.comp
      continuous_snd)).prodMk (quarticCenFlow.continuous continuous_fst
        (quarticCenProj.continuous.comp continuous_snd)))
  map_add' t₁ t₂ z := by rw [quarticHypProj_quarticPairCLE, quarticCenProj_quarticPairCLE,
    ← Flow.map_add, ← Flow.map_add]
  map_zero' z := by simp [Flow.map_zero_apply]

theorem quarticFullFlow_def (E t : ℝ) (z : QuarticPhase) :
    quarticFullFlow E t z = quarticPairCLE
      (quarticHypFlow E t (quarticHypProj z), quarticCenFlow t (quarticCenProj z)) := by
  rw [quarticFullFlow]
@[simp] theorem quarticFullFlow_hypProj (E t : ℝ) (z : QuarticPhase) :
    quarticHypProj (quarticFullFlow E t z) = quarticHypFlow E t (quarticHypProj z) := by
  rw [quarticFullFlow_def, quarticHypProj_quarticPairCLE]
@[simp] theorem quarticFullFlow_cenProj (E t : ℝ) (z : QuarticPhase) :
    quarticCenProj (quarticFullFlow E t z) = quarticCenFlow t (quarticCenProj z) := by
  rw [quarticFullFlow_def, quarticCenProj_quarticPairCLE]

theorem hasDerivAt_quarticFullFlow {E : ℝ} {z₀ : QuarticPhase}
    (hz₀ : quarticHypHam (quarticHypProj z₀) ≤ E) (t : ℝ) :
    HasDerivAt (fun s ↦ quarticFullFlow E s z₀)
      (quarticHamiltonianVF (quarticFullFlow E t z₀)) t := by
  have h := quarticPairCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_quarticHypFlow hz₀ t).prodMk (hasDerivAt_quarticCenFlow (quarticCenProj z₀) t))
  rw [quarticHamiltonianVF_def, quarticFullFlow_hypProj, quarticFullFlow_cenProj]
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (quarticFullFlow_def E s z₀).symm)

theorem quarticHam_quarticFullFlow {E : ℝ} {z₀ : QuarticPhase}
    (hz₀ : quarticHypHam (quarticHypProj z₀) ≤ E) (t : ℝ) :
    quarticHam (quarticFullFlow E t z₀) = quarticHam z₀ := by
  rw [quarticHam_def, quarticHam_def, quarticFullFlow_hypProj, quarticFullFlow_cenProj,
    quarticHypFlow_conserves hz₀ t, quarticCenFlow_conserves t]

/-! ### Block-Diagonal Tangent Map and Stretching Reduction -/

/-- The `2 × 2` hyperbolic tangent matrix `M_hyp(t)` representing `D(quarticHypFlow E t)(z)`. -/
noncomputable def hypTangentMatrix (E t : ℝ) (z : HypPhase) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ (quarticHypFlow E t) z)

theorem hypTangentMatrix_def (E t : ℝ) (z : HypPhase) :
    hypTangentMatrix E t z =
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ (quarticHypFlow E t) z) := by
  rw [hypTangentMatrix]
@[simp] theorem toEuclideanCLM_hypTangentMatrix (E t : ℝ) (z : HypPhase) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (hypTangentMatrix E t z) =
      fderiv ℝ (quarticHypFlow E t) z := by
  rw [hypTangentMatrix_def, StarAlgEquiv.apply_symm_apply]

theorem hypTangentMatrix_entry (E t : ℝ) (z : HypPhase) (i j : Fin 2) :
    hypTangentMatrix E t z i j =
      (fderiv ℝ (quarticHypFlow E t) z (EuclideanSpace.single j 1)).ofLp i := by
  have h := congrArg (fun T : HypPhase →L[ℝ] HypPhase ↦ (T (EuclideanSpace.single j 1)).ofLp i)
    (toEuclideanCLM_hypTangentMatrix E t z)
  rw [← h, Matrix.ofLp_toEuclideanCLM]; simp [Matrix.mulVec, dotProduct]

/-- Exact block-diagonal structure `DΦ^t(z) = diag(M_hyp(t), R_t)` (Eq. 379). -/
theorem fderiv_quarticFullFlow_eq_blockDiagonal (E t : ℝ) (z : QuarticPhase) :
    fderiv ℝ (quarticFullFlow E t) z =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.fromBlocks (hypTangentMatrix E t (quarticHypProj z)) 0 0
          (quarticCenRotMatrix t)) := by
  have hfull := (quarticPairCLE.toContinuousLinearMap.hasFDerivAt.comp z
    (((differentiable_quarticHypFlow_apply E t (quarticHypProj z)).hasFDerivAt.comp z
      quarticHypProj.hasFDerivAt).prodMk (((quarticCenRotCLM t).comp
        quarticCenProj).hasFDerivAt : HasFDerivAt
          (fun w : QuarticPhase ↦ quarticCenFlow t (quarticCenProj w)) _
            z))).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ quarticFullFlow_def E t w)
  rw [hfull.fderiv]; ext v i; rw [Matrix.ofLp_toEuclideanCLM]
  rcases i with i | j
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, quarticPairCLE_def,
      ← toEuclideanCLM_hypTangentMatrix]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, quarticPairCLE_def,
      quarticCenRotCLM_def]

/-- The hyperbolic tangent map preserves area: `det M_hyp(t) = 1`. -/
theorem det_hypTangentMatrix_eq_one (E t : ℝ) (z : HypPhase) :
    (hypTangentMatrix E t z).det = 1 := by
  let q : HypPhase := EuclideanSpace.single 0 1; let p : HypPhase := EuclideanSpace.single 1 1
  let M := hypTangentMatrix E t z
  let B : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun v ↦ (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)
      map_add' := fun _ _ ↦ by ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> simp <;> ring }
  have hTq : fderiv ℝ (quarticHypFlow E t) z q = (B (1, 0)).1 • q + (B (1, 0)).2 • p := by
    ext i; fin_cases i <;> simp [q, p, B, M, (hypTangentMatrix_entry E t z _ 0).symm]
  have hTp : fderiv ℝ (quarticHypFlow E t) z p = (B (0, 1)).1 • q + (B (0, 1)).2 • p := by
    ext i; fin_cases i <;> simp [q, p, B, M, (hypTangentMatrix_entry E t z _ 1).symm]
  have hsymp := quarticHypFlow_symplectic E t z q p
  rw [hTq, hTp, hypSymplecticForm.apply_smul_add_smul_det B q p,
    show LinearMap.det B = M.det by
      rw [LinearMap.det_finTwoProd, Matrix.det_fin_two]; simp [B]; ring,
    show hypSymplecticForm q p = 1 by simp [q, p], mul_one] at hsymp
  exact hsymp

/-- Because `M_hyp(t)` is symplectic (`det = 1`), `1 ≤ σ_max(M_hyp(t))`. -/
theorem one_le_sigmaMax_fderiv_quarticHypFlow (E t : ℝ) (z : HypPhase) :
    1 ≤ sigmaMax (fderiv ℝ (quarticHypFlow E t) z) := by
  let q : HypPhase := EuclideanSpace.single 0 1; let p : HypPhase := EuclideanSpace.single 1 1
  set T := fderiv ℝ (quarticHypFlow E t) z; set M := hypTangentMatrix E t z
  have hdet := det_hypTangentMatrix_eq_one E t z; rw [Matrix.det_fin_two] at hdet
  have hhad : (1 : ℝ) ≤ ‖T q‖ ^ 2 * ‖T p‖ ^ 2 := by
    rw [norm_sq_hypPhase_eq, norm_sq_hypPhase_eq, ← hypTangentMatrix_entry E t z 0 0,
      ← hypTangentMatrix_entry E t z 1 0, ← hypTangentMatrix_entry E t z 0 1,
      ← hypTangentMatrix_entry E t z 1 1,
      show (1 : ℝ) = (M 0 0 * M 1 1 - M 0 1 * M 1 0) ^ 2 by rw [hdet, one_pow]]
    nlinarith [sq_nonneg (M 0 0 * M 0 1 + M 1 0 * M 1 1)]
  have hmul : (1 : ℝ) ≤ sigmaMax T ^ 2 * sigmaMax T ^ 2 := hhad.trans (mul_le_mul
    (pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [q, PiLp.norm_single] using norm_apply_le_sigmaMax_mul T q) 2)
    (pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [p, PiLp.norm_single] using norm_apply_le_sigmaMax_mul T p) 2) (by positivity)
    (by positivity))
  exact (sq_le_sq₀ zero_le_one (sigmaMax_nonneg T)).mp
    (by nlinarith [sq_nonneg (sigmaMax T ^ 2 - 1)])

/-- Exact singular-value reduction `σ_max(DΦ^t(z)) = σ_max(M_hyp(t))` (Eq. 384). -/
theorem sigmaMax_fderiv_quarticFullFlow_eq (E t : ℝ) (z : QuarticPhase) :
    sigmaMax (fderiv ℝ (quarticFullFlow E t) z) =
      sigmaMax (fderiv ℝ (quarticHypFlow E t) (quarticHypProj z)) := by
  rw [fderiv_quarticFullFlow_eq_blockDiagonal, sigmaMax_blockDiagonal,
    toEuclideanCLM_hypTangentMatrix, ← quarticCenRotCLM_def, sigmaMax_quarticCenRotCLM]
  exact max_eq_left (one_le_sigmaMax_fderiv_quarticHypFlow E t (quarticHypProj z))

@[simp] theorem autoStretchFwd_quarticFull_eq_hyp (E : ℝ) (z : QuarticPhase) (T : ℝ) :
    autoStretchFwd (quarticFullFlow E) z T =
      autoStretchFwd (quarticHypFlow E) (quarticHypProj z) T := by
  simp [autoStretchFwd_def, autoTangentMap_def, sigmaMax_fderiv_quarticFullFlow_eq]
@[simp] theorem autoStretchBwd_quarticFull_eq_hyp (E : ℝ) (z : QuarticPhase) (T : ℝ) :
    autoStretchBwd (quarticFullFlow E) z T =
      autoStretchBwd (quarticHypFlow E) (quarticHypProj z) T := by
  simp [autoStretchBwd_def, autoTangentMap_def, sigmaMax_fderiv_quarticFullFlow_eq]

/-- Reduction of Lagrangian betweenness on the 2-DOF model to the 1-DOF subsystem (Eq. 386). -/
theorem autoLagrangianBetweenness_quarticFull_eq_hyp (E : ℝ) (z : QuarticPhase) (τ : ℝ) :
    autoLagrangianBetweenness (quarticFullFlow E) z τ =
      autoLagrangianBetweenness (quarticHypFlow E) (quarticHypProj z) τ := by
  simp [autoLagrangianBetweenness_def, autoSplitProduct_def]

/-! ### Time-Reversal Symmetry -/

/-- Linear time-reversal involution `R(x, p_x) = (x, -p_x)` on `HypPhase`. -/
noncomputable def quarticTimeRev : HypPhase ≃ₗᵢ[ℝ] HypPhase :=
  let e : HypPhase ≃ₗ[ℝ] HypPhase :=
    { toFun := fun z ↦ hypPairCLE (z.ofLp 0, -z.ofLp 1)
      invFun := fun z ↦ hypPairCLE (z.ofLp 0, -z.ofLp 1)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      left_inv := fun _ ↦ by ext i; fin_cases i <;> simp
      right_inv := fun _ ↦ by ext i; fin_cases i <;> simp }
  ⟨e, fun z ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_hypPhase_eq, norm_sq_hypPhase_eq]; simp [e]⟩

@[simp] theorem quarticTimeRev_ofLp_zero (z : HypPhase) :
    (quarticTimeRev z).ofLp 0 = z.ofLp 0 := by rw [quarticTimeRev]; simp
@[simp] theorem quarticTimeRev_ofLp_one (z : HypPhase) :
    (quarticTimeRev z).ofLp 1 = -z.ofLp 1 := by rw [quarticTimeRev]; simp
@[simp] theorem quarticTimeRev_symm_eq : quarticTimeRev.symm = quarticTimeRev := by
  rw [quarticTimeRev]; ext z i; fin_cases i <;> rfl
@[simp] theorem quarticTimeRev_apply_apply (z : HypPhase) :
    quarticTimeRev (quarticTimeRev z) = z := by ext i; fin_cases i <;> simp
@[simp] theorem quarticHypHam_timeRev (z : HypPhase) :
    quarticHypHam (quarticTimeRev z) = quarticHypHam z := by simp [quarticHypHam_def]

theorem hypHamiltonianVF_timeRev (z : HypPhase) :
    hypHamiltonianVF (quarticTimeRev z) = -quarticTimeRev (hypHamiltonianVF z) := by
  ext i; fin_cases i <;> simp [hypHamiltonianVF_def]

theorem quarticHypFlow_neg_eq_timeRev_of_lt {E : ℝ} {z : HypPhase}
    (hz : quarticHypHam z < E + 1 / 2) (t : ℝ) :
    quarticHypFlow E (-t) z = quarticTimeRev (quarticHypFlow E t (quarticTimeRev z)) := by
  set X := hypSymplecticForm.hamiltonianVectorField (quarticCutoffHam E)
  have hX : LipschitzWith (exists_lipschitz_quarticCutoffVF E).choose X :=
    (exists_lipschitz_quarticCutoffVF E).choose_spec
  let γ₁ : ℝ → HypPhase := fun s ↦ quarticHypFlow E (-s) z
  let γ₂ : ℝ → HypPhase := fun s ↦ quarticTimeRev (quarticHypFlow E s (quarticTimeRev z))
  have hγ₁ : ∀ s : ℝ, HasDerivAt γ₁ ((-X) (γ₁ s)) s := fun s ↦ by
    have hd := (hypSymplecticForm.hasDerivAt_hamiltonianFlow (quarticCutoffHam E) hX z
      (-s)).scomp s (hasDerivAt_neg s)
    rw [← quarticHypFlow_eq_hamFlow] at hd
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp [γ₁, X])
  have hzrev : quarticHypHam (quarticTimeRev z) < E + 1 / 2 := by simpa using hz
  have hγ₂ : ∀ s : ℝ, HasDerivAt γ₂ ((-X) (γ₂ s)) s := fun s ↦ by
    have hL := quarticTimeRev.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      |>.comp_hasDerivAt s (hasDerivAt_quarticHypFlow_of_lt hzrev s)
    have hmem : γ₂ s ∈ Metric.ball (0 : HypPhase) (cutoffRadius E) := by
      simpa [γ₂, Metric.mem_ball, dist_zero_right, quarticTimeRev.norm_map] using
        quarticHypFlow_mem_ball_of_lt hzrev s
    refine hL.congr_deriv ?_
    change (quarticTimeRev : HypPhase → HypPhase)
      (hypHamiltonianVF (quarticHypFlow E s (quarticTimeRev z))) = (-X) (γ₂ s)
    rw [show quarticHypFlow E s (quarticTimeRev z) = quarticTimeRev (γ₂ s) by simp [γ₂],
      hypHamiltonianVF_timeRev, map_neg, quarticTimeRev_apply_apply, Pi.neg_apply,
      show X (γ₂ s) = hypHamiltonianVF (γ₂ s) from cutoffVF_eq_hypVF_of_mem_ball hmem]
  change γ₁ t = γ₂ t
  rw [TauCeti.eq_flowOfLipschitz hX.neg hγ₁ t, TauCeti.eq_flowOfLipschitz hX.neg hγ₂ t]
  simp [γ₁, γ₂]
/-- Time-reversal symmetry `Φ_hyp^{-t}(z) = R(Φ_hyp^t(R z))` for `H_hyp(z) ≤ E`. -/
theorem quarticHypFlow_neg_eq_timeRev {E : ℝ} {z : HypPhase} (hz : quarticHypHam z ≤ E) (t : ℝ) :
    quarticHypFlow E (-t) z = quarticTimeRev (quarticHypFlow E t (quarticTimeRev z)) :=
  quarticHypFlow_neg_eq_timeRev_of_lt (by linarith) t

/-- Backward stretching at `z` equals forward stretching at `R z` (`S₋(z; s) = S₊(R z; s)`). -/
theorem autoStretchBwd_quarticHyp_eq_fwd_timeRev {E : ℝ} {z : HypPhase}
    (hz : quarticHypHam z ≤ E) (s : ℝ) :
    autoStretchBwd (quarticHypFlow E) z s =
      autoStretchFwd (quarticHypFlow E) (quarticTimeRev z) s := by
  have hev : quarticHypFlow E (-s) =ᶠ[𝓝 z]
      fun w ↦ quarticTimeRev (quarticHypFlow E s (quarticTimeRev w)) := by
    filter_upwards [(isOpen_lt (contDiff_quarticHypHam 0).continuous continuous_const).mem_nhds
      (show quarticHypHam z < E + 1 / 2 by linarith)] with w hw
    exact quarticHypFlow_neg_eq_timeRev_of_lt hw s
  have hderiv : fderiv ℝ (fun w ↦ quarticTimeRev (quarticHypFlow E s (quarticTimeRev w))) z =
      (quarticTimeRev : HypPhase →L[ℝ] HypPhase).comp
        ((fderiv ℝ (quarticHypFlow E s) (quarticTimeRev z)).comp
          (quarticTimeRev.symm : HypPhase →L[ℝ] HypPhase)) := by
    have h2 : HasFDerivAt (fun w ↦ quarticTimeRev (quarticHypFlow E s (quarticTimeRev w))) _ z :=
      quarticTimeRev.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp _
        ((differentiable_quarticHypFlow_apply E s (quarticTimeRev z)).hasFDerivAt.comp z
          quarticTimeRev.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt)
    rw [h2.fderiv, quarticTimeRev_symm_eq]
  rw [autoStretchBwd_def, autoStretchFwd_def, autoTangentMap_def, autoTangentMap_def,
    hev.fderiv_eq, hderiv]
  exact sigmaMax_conj_isometry quarticTimeRev quarticTimeRev _

end Papers.arxiv_2609_14378
