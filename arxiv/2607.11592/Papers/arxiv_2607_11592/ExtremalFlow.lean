module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Z. Ali, Yu. L. Sachkov, "The Lorentzian
   Problem on the Group $SU(2)$", arXiv:2607.11592, https://arxiv.org/abs/2607.11592. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.CurveBitension
public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import Papers.arxiv_2607_11592.SU2Lorentzian

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Exponential
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Lie.IntegralCurve

/-!
# The Lorentzian Problem on $SU(2)$: PMP Hamiltonian and General Extremal Flow

Pontryagin Maximum Principle Hamiltonian system, geodesic property, and factorized Lie-exponential
flow on `TauCeti.SU2`:
1. PMP Hamiltonian `pmpHamiltonian`, Lie--Poisson bracket `su2PoissonBracket`, vertical
   Euler--Arnold ODE `IsVerticalExtremal`, conservation laws, and `extremalControl`.
2. Koszul covariant acceleration and geodesic property
   `isPseudoGeodesicCurveFrom_of_isVerticalExtremal`, plus global uniqueness on `SU2` and in
   $\mathbb{R}^4$.
3. General Rodrigues exponential `coe_lieExp_smul_pauliDeriv_of_dot_eq`, factor matrix
   `extremalFactorMatrix`, and factorized flow `extremalFlow`.

## Main declarations

* `Papers.«arxiv-2607.11592».pmpHamiltonian`, `Papers.«arxiv-2607.11592».su2PoissonBracket`,
  `Papers.«arxiv-2607.11592».IsVerticalExtremal`, `Papers.«arxiv-2607.11592».extremalControl`
* `Papers.«arxiv-2607.11592».isPseudoGeodesicCurveFrom_of_isVerticalExtremal`
* `Papers.«arxiv-2607.11592».coe_lieExp_smul_pauliDeriv_of_dot_eq`,
  `Papers.«arxiv-2607.11592».extremalFactorMatrix`, `Papers.«arxiv-2607.11592».extremalFlow`,
  `Papers.«arxiv-2607.11592».curveVelocity_extremalFlow`

## Source correspondence

* `main.tex` (`arXiv:2607.11592v1`), Sections 4.1--4.2:
  - Eq. (5) (`main.tex:221--228`): `pmpHamiltonian`, `su2PoissonBracket`, `IsVerticalExtremal`,
    `su2PoissonBracket_pmpHamiltonian_eq_verticalRHS`.
  - Steps (a)--(d) of Theorems 2 and 3: `coe_lieExp_smul_pauliDeriv_of_dot_eq`,
    `extremalFactorMatrix`, `extremalRealCoordsOfParams`, `extremalFlow`,
    `curveVelocity_extremalFlow`.
-/

public section

open Bundle Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace Papers.arxiv_2607_11592

open TauCeti TauCeti.Lie TauCeti.Manifold
open scoped Papers.arxiv_2607_11592

/-! ### 1. PMP Hamiltonian, Lie--Poisson Bracket, and Vertical Euler--Arnold System -/

/-- The PMP Hamiltonian $H(h) = \frac{1}{2}(-h_1^2 + h_2^2 + h_3^2)$. -/
def pmpHamiltonian (h : Fin 3 → ℝ) : ℝ := (-(h 0) ^ 2 + (h 1) ^ 2 + (h 2) ^ 2) / 2
/-- Definitional unfolding of `pmpHamiltonian`. -/
@[simp] theorem pmpHamiltonian_def (h : Fin 3 → ℝ) :
    pmpHamiltonian h = (-(h 0) ^ 2 + (h 1) ^ 2 + (h 2) ^ 2) / 2 := by rw [pmpHamiltonian]

/-- The Lie--Poisson bracket $\{f, g\}(h) = \langle h, [\nabla f(h), \nabla g(h)]\rangle$. -/
def su2PoissonBracket (f g : (Fin 3 → ℝ) → ℝ) (h : Fin 3 → ℝ) : ℝ :=
  h ⬝ᵥ ((fun i : Fin 3 ↦ fderiv ℝ f h (Pi.single i 1)) ⨯₃
    (fun i : Fin 3 ↦ fderiv ℝ g h (Pi.single i 1)))
/-- Definitional unfolding of `su2PoissonBracket`. -/
theorem su2PoissonBracket_def (f g : (Fin 3 → ℝ) → ℝ) (h : Fin 3 → ℝ) :
    su2PoissonBracket f g h = h ⬝ᵥ ((fun i : Fin 3 ↦ fderiv ℝ f h (Pi.single i 1)) ⨯₃
      (fun i : Fin 3 ↦ fderiv ℝ g h (Pi.single i 1))) := by rw [su2PoissonBracket]
/-- Skew-symmetry of `su2PoissonBracket`. -/
theorem su2PoissonBracket_skew (f g : (Fin 3 → ℝ) → ℝ) (h : Fin 3 → ℝ) :
    su2PoissonBracket f g h = -su2PoissonBracket g f h := by
  rw [su2PoissonBracket_def, su2PoissonBracket_def, ← cross_anticomm, dotProduct_neg]
/-- Vanishing of `su2PoissonBracket f f`. -/
@[simp] theorem su2PoissonBracket_self (f : (Fin 3 → ℝ) → ℝ) (h : Fin 3 → ℝ) :
    su2PoissonBracket f f h = 0 := by rw [su2PoissonBracket_def, cross_self, dotProduct_zero]

private theorem fderiv_coord_single (i j : Fin 3) (h : Fin 3 → ℝ) :
    fderiv ℝ (fun x : Fin 3 → ℝ ↦ x i) h (Pi.single j 1) = (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j := by
  change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) h
    (Pi.single j 1) = _
  rw [ContinuousLinearMap.fderiv]; simp [ContinuousLinearMap.proj_apply, Pi.single_apply, eq_comm]

/-- Coordinate Lie--Poisson bracket $\{h_i, h_j\} = \langle h, e_i \times e_j \rangle$. -/
theorem su2PoissonBracket_coord (i j : Fin 3) (h : Fin 3 → ℝ) :
    su2PoissonBracket (fun x ↦ x i) (fun x ↦ x j) h =
      h ⬝ᵥ ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) ⨯₃ (Pi.single j (1 : ℝ) : Fin 3 → ℝ)) := by
  have hc (m : Fin 3) : (fun k : Fin 3 ↦ fderiv ℝ (fun x : Fin 3 → ℝ ↦ x m) h (Pi.single k 1)) =
      Pi.single m (1 : ℝ) := funext fun k ↦ fderiv_coord_single m k h
  rw [su2PoissonBracket_def, hc i, hc j]
/-- Lie--Poisson relation $\{h_1, h_2\} = h_3$. -/
@[simp] theorem su2PoissonBracket_coord_zero_one (h : Fin 3 → ℝ) :
    su2PoissonBracket (fun x ↦ x 0) (fun x ↦ x 1) h = h 2 := by
  rw [su2PoissonBracket_coord]; simp [dotProduct, Fin.sum_univ_three, cross_apply]
/-- Lie--Poisson relation $\{h_3, h_1\} = h_2$. -/
@[simp] theorem su2PoissonBracket_coord_two_zero (h : Fin 3 → ℝ) :
    su2PoissonBracket (fun x ↦ x 2) (fun x ↦ x 0) h = h 1 := by
  rw [su2PoissonBracket_coord]; simp [dotProduct, Fin.sum_univ_three, cross_apply]
/-- Lie--Poisson relation $\{h_2, h_3\} = h_1$. -/
@[simp] theorem su2PoissonBracket_coord_one_two (h : Fin 3 → ℝ) :
    su2PoissonBracket (fun x ↦ x 1) (fun x ↦ x 2) h = h 0 := by
  rw [su2PoissonBracket_coord]; simp [dotProduct, Fin.sum_univ_three, cross_apply]

/-- Right-hand side $(0, -2 h_1 h_3, 2 h_1 h_2)$ of the vertical Euler--Arnold ODE. -/
def verticalEulerArnoldRHS (h : Fin 3 → ℝ) : Fin 3 → ℝ := ![0, -2 * h 0 * h 2, 2 * h 0 * h 1]
/-- Definitional unfolding of `verticalEulerArnoldRHS`. -/
@[simp] theorem verticalEulerArnoldRHS_def (h : Fin 3 → ℝ) :
    verticalEulerArnoldRHS h = ![0, -2 * h 0 * h 2, 2 * h 0 * h 1] := by rw [verticalEulerArnoldRHS]

private theorem hasFDerivAt_pmpHamiltonian (h : Fin 3 → ℝ) :
    HasFDerivAt pmpHamiltonian (∑ i : Fin 3, (if i = 0 then -h 0 else h i) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) h := by
  have hc (i : Fin 3) : HasFDerivAt (fun x : Fin 3 → ℝ ↦ (x i) ^ 2)
      ((2 * h i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) h := by
    simpa [ContinuousLinearMap.proj_apply, smul_smul, mul_comm] using
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.pow 2)
  refine ((((hc 0).neg.add (hc 1)).add (hc 2)).const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [pmpHamiltonian]; ring) |>.congr_fderiv
    (by ext v; simp [Fin.sum_univ_three]; ring)

/-- The Lie--Poisson bracket $\{H, h_i\}$ equals `verticalEulerArnoldRHS h i`. -/
theorem su2PoissonBracket_pmpHamiltonian_eq_verticalRHS (i : Fin 3) (h : Fin 3 → ℝ) :
    su2PoissonBracket pmpHamiltonian (fun x ↦ x i) h = verticalEulerArnoldRHS h i := by
  rw [su2PoissonBracket_def, (hasFDerivAt_pmpHamiltonian h).fderiv]
  have hL : (fun j : Fin 3 ↦ (∑ k : Fin 3, (if k = 0 then -h 0 else h k) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k) (Pi.single j 1)) =
      ![-h 0, h 1, h 2] := by ext j; fin_cases j <;> simp [Fin.sum_univ_three]
  have hR : (fun k : Fin 3 ↦ fderiv ℝ (fun x : Fin 3 → ℝ ↦ x i) h (Pi.single k 1)) =
      Pi.single i (1 : ℝ) := funext fun k ↦ fderiv_coord_single i k h
  rw [hL, hR]; fin_cases i <;>
    simp [verticalEulerArnoldRHS, dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

/-- Predicate asserting that $h : \mathbb{R} \to \mathbb{R}^3$ solves the vertical Euler--Arnold
Hamiltonian ODE $\dot h = (0, -2 h_1 h_3, 2 h_1 h_2)$. -/
def IsVerticalExtremal (h : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt h (verticalEulerArnoldRHS (h t)) t
/-- Definitional unfolding of `IsVerticalExtremal`. -/
theorem isVerticalExtremal_def (h : ℝ → Fin 3 → ℝ) :
    IsVerticalExtremal h ↔ ∀ t : ℝ, HasDerivAt h (verticalEulerArnoldRHS (h t)) t := Iff.rfl
/-- Componentwise characterization of `IsVerticalExtremal`. -/
@[simp, grind =] theorem isVerticalExtremal_iff (h : ℝ → Fin 3 → ℝ) :
    IsVerticalExtremal h ↔ ∀ t : ℝ, HasDerivAt (fun s ↦ h s 0) 0 t ∧
      HasDerivAt (fun s ↦ h s 1) (-2 * h t 0 * h t 2) t ∧
      HasDerivAt (fun s ↦ h s 2) (2 * h t 0 * h t 1) t := by
  rw [isVerticalExtremal_def]; refine forall_congr' fun t ↦ ?_; rw [hasDerivAt_pi]
  exact ⟨fun hi ↦ ⟨by simpa using hi 0, by simpa using hi 1, by simpa using hi 2⟩,
    fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> [exact h0; exact h1; exact h2]⟩

/-- Conservation of $h_1(t)$ along a vertical extremal. -/
theorem IsVerticalExtremal.apply_zero_eq {h : ℝ → Fin 3 → ℝ} (hh : IsVerticalExtremal h)
    (t : ℝ) : h t 0 = h 0 0 :=
  is_const_of_deriv_eq_zero (fun s ↦ ((isVerticalExtremal_iff h).mp hh s).1.differentiableAt)
    (fun s ↦ ((isVerticalExtremal_iff h).mp hh s).1.deriv) t 0
/-- Conservation of `pmpHamiltonian (h t)` along a vertical extremal. -/
theorem IsVerticalExtremal.pmpHamiltonian_eq {h : ℝ → Fin 3 → ℝ} (hh : IsVerticalExtremal h)
    (t : ℝ) : pmpHamiltonian (h t) = pmpHamiltonian (h 0) := by
  have hd (s : ℝ) : HasDerivAt (fun r ↦ pmpHamiltonian (h r)) 0 s :=
    ((hasFDerivAt_pmpHamiltonian (h s)).comp_hasDerivAt s (hh s)).congr_deriv
      (by simp [Fin.sum_univ_three, verticalEulerArnoldRHS]; ring)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
/-- Conservation of $h_2(t)^2 + h_3(t)^2$ along a vertical extremal. -/
theorem IsVerticalExtremal.sq_sum_spatial_eq {h : ℝ → Fin 3 → ℝ} (hh : IsVerticalExtremal h)
    (t : ℝ) : (h t 1) ^ 2 + (h t 2) ^ 2 = (h 0 1) ^ 2 + (h 0 2) ^ 2 := by
  have hH := hh.pmpHamiltonian_eq t; have h0 := hh.apply_zero_eq t
  simp only [pmpHamiltonian_def, h0] at hH; linarith

/-- The extremal horizontal control vector $u(h) = (-h_1, h_2, h_3)$. -/
def extremalControl (h : Fin 3 → ℝ) : Fin 3 → ℝ := ![-h 0, h 1, h 2]
/-- Definitional unfolding of `extremalControl`. -/
@[simp] theorem extremalControl_def (h : Fin 3 → ℝ) :
    extremalControl h = ![-h 0, h 1, h 2] := by rw [extremalControl]
/-- First component of `extremalControl`. -/
@[simp] theorem extremalControl_apply_zero (h : Fin 3 → ℝ) :
    extremalControl h 0 = -h 0 := by rw [extremalControl]; rfl
/-- Second component of `extremalControl`. -/
@[simp] theorem extremalControl_apply_one (h : Fin 3 → ℝ) :
    extremalControl h 1 = h 1 := by rw [extremalControl]; rfl
/-- Third component of `extremalControl`. -/
@[simp] theorem extremalControl_apply_two (h : Fin 3 → ℝ) :
    extremalControl h 2 = h 2 := by rw [extremalControl]; rfl
/-- Lorentzian quadratic form of `extremalControl h`. -/
theorem su2LorForm_extremalControl (h : Fin 3 → ℝ) :
    su2LorForm (extremalControl h) (extremalControl h) = 2 * pmpHamiltonian h := by
  simp [su2LorForm_apply]; ring
/-- Characterization of control admissibility for `extremalControl h`. -/
theorem isAdmissibleControlVec_extremalControl_iff (h : Fin 3 → ℝ) :
    IsAdmissibleControlVec (extremalControl h) ↔ h 0 ≤ 0 ∧ pmpHamiltonian h ≤ 0 := by
  rw [isAdmissibleControlVec_iff_nonneg_and_sq]; simp only [extremalControl_apply_zero,
    extremalControl_apply_one, extremalControl_apply_two, pmpHamiltonian_def,
    Left.nonneg_neg_iff, neg_sq]
  exact ⟨fun ⟨h0, hsq⟩ ↦ ⟨h0, by linarith⟩, fun ⟨h0, hH⟩ ↦ ⟨h0, by linarith⟩⟩
/-- Admissibility of `extremalControl h` when $h_1 < 0$ and $H(h) \le 0$. -/
theorem isAdmissibleControlVec_extremalControl {h : Fin 3 → ℝ} (h0 : h 0 < 0)
    (hH : pmpHamiltonian h ≤ 0) : IsAdmissibleControlVec (extremalControl h) :=
  (isAdmissibleControlVec_extremalControl_iff h).mpr ⟨h0.le, hH⟩
/-- Nonvanishing of `extremalControl h` when $h_1 \ne 0$. -/
theorem extremalControl_ne_zero {h : Fin 3 → ℝ} (h0 : h 0 ≠ 0) : extremalControl h ≠ 0 := fun hz ↦
  h0 (by simpa using congrFun hz 0)
/-- Future-causality of `pauliVectorField (extremalControl h) q` when $h_1 < 0, H(h) \le 0$. -/
theorem isFutureCausalVector_pauliVectorField_extremalControl {q : SU2} {h : Fin 3 → ℝ}
    (h0 : h 0 < 0) (hH : pmpHamiltonian h ≤ 0) :
    IsFutureCausalVector su2TimeOrientation q (pauliVectorField (extremalControl h) q) :=
  (isAdmissibleControlVec_iff_isFutureCausal q (extremalControl_ne_zero h0.ne)).mp
    (isAdmissibleControlVec_extremalControl h0 hH)
/-- Future-timelikeness of `pauliVectorField (extremalControl h) q` when $h_1 < 0, H(h) < 0$. -/
theorem isFutureTimelikeVector_pauliVectorField_extremalControl {q : SU2} {h : Fin 3 → ℝ}
    (h0 : h 0 < 0) (hH : pmpHamiltonian h < 0) :
    IsFutureTimelikeVector su2TimeOrientation q (pauliVectorField (extremalControl h) q) := by
  rw [isFutureTimelikeVector_pauliVectorField_iff]
  simp only [extremalControl_apply_zero, extremalControl_apply_one, extremalControl_apply_two,
    pmpHamiltonian_def, neg_sq] at hH ⊢
  exact ⟨neg_pos.mpr h0, by linarith⟩

/-! ### 2. Geodesic Property and Uniqueness of Pauli-Controlled Trajectories -/

private def koszulVec (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(a 1 * b 2 - a 2 * b 1) / 2, -(3 / 2 : ℝ) * a 0 * b 2 - (1 / 2 : ℝ) * a 2 * b 0,
    (3 / 2 : ℝ) * a 0 * b 1 + (1 / 2 : ℝ) * a 1 * b 0]

private theorem pauliFrame_eq_pauliVectorField (j : Fin 3) :
    pauliFrame j = pauliVectorField (Pi.single j 1) := funext fun q ↦ by
  rw [← pauliVectorField_pauliCoordAt q (pauliFrame j q), pauliCoordAt_pauliFrame]

private theorem su2LeviCivita_pauliVectorField (q : SU2) (a b : Fin 3 → ℝ) :
    su2LorentzianMetric.leviCivitaConnection (pauliVectorField b) q (pauliVectorField a q) =
      pauliVectorField (koszulVec a b) q := by
  have hnd : ∀ v w : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q, (∀ d : Fin 3 → ℝ,
      su2LorentzianMetric q v (pauliVectorField d q) =
        su2LorentzianMetric q w (pauliVectorField d q)) → v = w := fun v w h ↦ by
    rw [← sub_eq_zero]; refine (su2LorentzianMetric.nondegenerate q).1 _ fun z ↦ ?_
    rw [← pauliVectorField_pauliCoordAt q z]; simpa [sub_eq_zero] using h (pauliCoordAt q z)
  refine hnd _ _ fun d ↦ ?_
  have hmd (x : Fin 3 → ℝ) := (contMDiff_pauliVectorField x).mdifferentiable (by simp) q
  have hk := su2LorentzianMetric.two_apply_leviCivitaConnection_eq_koszul (hmd a) (hmd b) (hmd d)
  rw [su2LorentzianMetric.koszul_apply] at hk
  have hc (x y : Fin 3 → ℝ) : mvfderiv 𝓘(ℝ, Fin 3 → ℝ)
      (fun r ↦ su2LorentzianMetric r (pauliVectorField x r) (pauliVectorField y r)) q = 0 := by
    have hconst : (fun r ↦ su2LorentzianMetric r (pauliVectorField x r) (pauliVectorField y r)) =
        fun _ ↦ -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 :=
      funext fun r ↦ su2LorentzianMetric_pauliVectorField r x y
    rw [hconst]; exact (hasMFDerivAt_const (I := 𝓘(ℝ, Fin 3 → ℝ)) (I' := 𝓘(ℝ, ℝ))
      (c := -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2) (x := q)).mfderiv
  rw [hc b d, hc d a, hc a b] at hk
  simp only [zero_apply, mlieBracket_pauliVectorField, su2LorentzianMetric_pauliVectorField,
    koszulVec, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hk ⊢
  linarith

/-- Every smooth curve on `SU2` whose velocity is driven by `extremalControl (h t)` for a
vertical extremal `h` is an all-time pseudo-Riemannian geodesic of `su2LorentzianMetric`. -/
theorem isPseudoGeodesicCurveFrom_of_isVerticalExtremal {h : ℝ → Fin 3 → ℝ} {q : ℝ → SU2}
    (hh : IsVerticalExtremal h) (hq_diff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) 2 q)
    (hq_vel : ∀ t : ℝ, curveVelocity 𝓘(ℝ, Fin 3 → ℝ) q t =
      pauliVectorField (extremalControl (h t)) (q t)) :
    su2LorentzianMetric.IsPseudoGeodesicCurveFrom q (q 0)
      (pauliVectorField (extremalControl (h 0)) (q 0)) := by
  rw [ContMDiffNondegenerateMetric.isPseudoGeodesicCurveFrom_def]
  refine ⟨?_, mem_univ 0, by rw [curveVelocityWithin_univ, hq_vel 0]⟩
  rw [ContMDiffNondegenerateMetric.isPseudoGeodesicCurveOn_univ,
    ContMDiffNondegenerateMetric.isPseudoGeodesicCurve_iff]
  refine ⟨hq_diff, fun t ↦ ?_⟩
  change CovariantDerivative.acceleration su2LorentzianMetric.leviCivitaConnection q t = 0
  rw [CovariantDerivative.acceleration_def]
  let u : ℝ → Fin 3 → ℝ := fun r ↦ extremalControl (h r)
  have hvel_eq : curveVelocity 𝓘(ℝ, Fin 3 → ℝ) q =
      fun r ↦ ∑ j : Fin 3, u r j • pauliFrame j (q r) := funext fun r ↦ by
    rw [hq_vel r, pauliVectorField_eq_sum]
  have hq_md := hq_diff.mdifferentiable (by norm_num)
  have hframe_diff (j : Fin 3) (r : ℝ) :=
    differentiableAt_sectionCoord q (fun s ↦ pauliFrame j (q s))
      (((contMDiff_pauliFrame j).mdifferentiable (by simp) (q r)).comp r (hq_md r))
      (FiberBundle.mem_baseSet_trivializationAt _ _ (q r))
  have hu_deriv (j : Fin 3) : HasDerivAt (fun r ↦ u r j)
      ((![0, -2 * h t 0 * h t 2, 2 * h t 0 * h t 1] : Fin 3 → ℝ) j) t := by
    have hhd := (isVerticalExtremal_iff h).mp hh t; fin_cases j
    · exact (hhd.1.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by simp)
    · exact hhd.2.1
    · exact hhd.2.2
  rw [hvel_eq, CovariantDerivative.alongCurve_sum su2LorentzianMetric.leviCivitaConnection q
    Finset.univ _ (fun j _ ↦ by
      have hsmul : (fun r ↦ u r j • pauliFrame j (q r)) =
          (fun r ↦ u r j) • (fun r ↦ pauliFrame j (q r)) := rfl
      rw [hsmul, sectionCoord_smul]
      exact (hu_deriv j).differentiableAt.smul (hframe_diff j t))]
  have hstep (j : Fin 3) : CovariantDerivative.alongCurve su2LorentzianMetric.leviCivitaConnection
      q (fun r ↦ u r j • pauliFrame j (q r)) t =
      (![0, -2 * h t 0 * h t 2, 2 * h t 0 * h t 1] : Fin 3 → ℝ) j • pauliFrame j (q t) +
        u t j • su2LorentzianMetric.leviCivitaConnection (pauliFrame j) (q t)
          (pauliVectorField (u t) (q t)) := by
    rw [CovariantDerivative.alongCurve_smul su2LorentzianMetric.leviCivitaConnection q _
        (fun r ↦ u r j) (hu_deriv j).differentiableAt (hframe_diff j t), (hu_deriv j).deriv,
      CovariantDerivative.alongCurve_pullback su2LorentzianMetric.leviCivitaConnection q
        (pauliFrame j) (hasMFDerivAt_curveVelocity (hq_md t))
        ((contMDiff_pauliFrame j).mdifferentiable (by simp) (q t)), hq_vel t]
  simp_rw [hstep, Finset.sum_add_distrib]
  have hlin (s : Finset (Fin 3)) (c : Fin 3 → ℝ) (w : Fin 3 → Fin 3 → ℝ) :
      (∑ i ∈ s, c i • pauliVectorField (w i) (q t)) =
        pauliVectorField (∑ i ∈ s, c i • w i) (q t) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, pauliVectorField_add, pauliVectorField_smul, ih]
  have h1 : (∑ j : Fin 3,
      (![0, -2 * h t 0 * h t 2, 2 * h t 0 * h t 1] : Fin 3 → ℝ) j • pauliFrame j (q t)) =
      pauliVectorField ![0, -2 * h t 0 * h t 2, 2 * h t 0 * h t 1] (q t) := by
    rw [pauliVectorField_eq_sum]
  have h2 : (∑ j : Fin 3, u t j • su2LorentzianMetric.leviCivitaConnection (pauliFrame j) (q t)
      (pauliVectorField (u t) (q t))) = pauliVectorField (koszulVec (u t) (u t)) (q t) := by
    have hterm (j : Fin 3) : su2LorentzianMetric.leviCivitaConnection (pauliFrame j) (q t)
        (pauliVectorField (u t) (q t)) = pauliVectorField
        (∑ i : Fin 3, u t i • koszulVec (Pi.single i 1) (Pi.single j 1)) (q t) := by
      rw [pauliVectorField_eq_sum (u t) (q t), map_sum]
      simp_rw [map_smul, pauliFrame_eq_pauliVectorField, su2LeviCivita_pauliVectorField]
      exact hlin Finset.univ (u t) _
    have hsum : (∑ j : Fin 3, u t j • ∑ i : Fin 3, u t i • koszulVec (Pi.single i 1)
        (Pi.single j 1)) = koszulVec (u t) (u t) := by
      ext k; fin_cases k <;> simp [koszulVec, Fin.sum_univ_three, Pi.single_apply] <;> ring
    simp_rw [hterm, hlin Finset.univ (u t) _, hsum]
  have hzero : ![0, -2 * h t 0 * h t 2, 2 * h t 0 * h t 1] + koszulVec (u t) (u t) = 0 := by
    ext k; fin_cases k <;> simp [koszulVec, u, extremalControl] <;> ring
  rw [h1, h2, ← pauliVectorField_add, hzero, pauliVectorField_zero]

private theorem hasDerivAt_matrix_mul {A B A' B' : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (hA : ∀ i j : Fin 2, HasDerivAt (fun s ↦ A s i j) (A' t i j) t)
    (hB : ∀ i j : Fin 2, HasDerivAt (fun s ↦ B s i j) (B' t i j) t) :
    ∀ i j : Fin 2, HasDerivAt (fun s ↦ (A s * B s) i j) ((A' t * B t + A t * B' t) i j) t :=
  fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.add_apply]
    exact (HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ (hA i k).mul (hB k j)).congr_deriv
      (by simp only [Finset.sum_add_distrib])

private theorem star_skew_pauli_mul (u : Fin 3 → ℝ) :
    ((-Complex.I / 2) • pauli u) + star ((-Complex.I / 2) • pauli u) = 0 := by
  have hstar : star (pauli u) = pauli u := (isHermitian_pauli u).eq
  ext i j
  have hij : star (pauli u j i) = pauli u i j := by
    simpa [Matrix.star_apply] using congrFun₂ hstar i j
  simp only [Matrix.add_apply, Matrix.star_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply]
  rw [star_mul', hij, show star (-Complex.I / 2 : ℂ) = Complex.I / 2 by simp]; ring

private theorem eq_matrix_of_hasDerivAt_su2_right {Z₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {q₂ : ℝ → SU2} {u : ℝ → Fin 3 → ℝ} (h0 : Z₁ 0 = (q₂ 0).1)
    (hZ₁ : ∀ t : ℝ, ∀ i j : Fin 2,
      HasDerivAt (fun s ↦ Z₁ s i j) (((Z₁ t) * ((-Complex.I / 2) • pauli (u t))) i j) t)
    (hq₂ : ∀ t : ℝ, ∀ i j : Fin 2,
      HasDerivAt (fun s ↦ (q₂ s).1 i j) (((q₂ t).1 * ((-Complex.I / 2) • pauli (u t))) i j) t) :
    ∀ t : ℝ, Z₁ t = (q₂ t).1 := by
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦ Z₁ s * star (q₂ s).1
  have hstar_deriv (t : ℝ) (i j : Fin 2) : HasDerivAt (fun s ↦ (star (q₂ s).1) i j)
      ((star ((-Complex.I / 2) • pauli (u t)) * star (q₂ t).1) i j) t := by
    have hct : star (((q₂ t).1 * ((-Complex.I / 2) • pauli (u t))) j i) =
        (star ((-Complex.I / 2) • pauli (u t)) * star (q₂ t).1) i j := by
      rw [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul]; rfl
    exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hq₂ t j i)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv hct
  have hM_deriv (t : ℝ) (i j : Fin 2) : HasDerivAt (fun s ↦ M s i j) 0 t := by
    refine (hasDerivAt_matrix_mul (A := Z₁) (B := fun s ↦ star (q₂ s).1)
      (A' := fun r ↦ Z₁ r * ((-Complex.I / 2) • pauli (u r)))
      (B' := fun r ↦ star ((-Complex.I / 2) • pauli (u r)) * star (q₂ r).1)
      (hZ₁ t) (hstar_deriv t) i j).congr_deriv ?_
    have hzero : Z₁ t * ((-Complex.I / 2) • pauli (u t)) * star (q₂ t).1 +
        Z₁ t * (star ((-Complex.I / 2) • pauli (u t)) * star (q₂ t).1) = 0 := by
      calc Z₁ t * ((-Complex.I / 2) • pauli (u t)) * star (q₂ t).1 +
            Z₁ t * (star ((-Complex.I / 2) • pauli (u t)) * star (q₂ t).1)
          = Z₁ t * (((-Complex.I / 2) • pauli (u t)) +
              star ((-Complex.I / 2) • pauli (u t))) * star (q₂ t).1 := by noncomm_ring
        _ = 0 := by rw [star_skew_pauli_mul, Matrix.mul_zero, Matrix.zero_mul]
    exact congrFun₂ hzero i j
  have hM_const (t : ℝ) : M t = 1 := by
    have hM0 : M 0 = 1 := by change Z₁ 0 * star (q₂ 0).1 = 1; rw [h0]; exact (q₂ 0).2.1.2
    rw [← hM0]; ext i j
    exact is_const_of_deriv_eq_zero (fun s ↦ (hM_deriv s i j).differentiableAt)
      (fun s ↦ (hM_deriv s i j).deriv) t 0
  intro t
  calc Z₁ t = Z₁ t * (star (q₂ t).1 * (q₂ t).1) := by rw [(q₂ t).2.1.1, Matrix.mul_one]
    _ = M t * (q₂ t).1 := by rw [← Matrix.mul_assoc]
    _ = (q₂ t).1 := by rw [hM_const t, Matrix.one_mul]

/-- Global uniqueness of differentiable curves on `SU2` solving a Pauli control ODE. -/
theorem eq_of_curveVelocity_eq_pauliVectorField {u : ℝ → Fin 3 → ℝ} {q₁ q₂ : ℝ → SU2}
    (hq₁ : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) q₁)
    (hq₂ : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) q₂) (h0 : q₁ 0 = q₂ 0)
    (hv₁ : ∀ t : ℝ, curveVelocity 𝓘(ℝ, Fin 3 → ℝ) q₁ t = pauliVectorField (u t) (q₁ t))
    (hv₂ : ∀ t : ℝ, curveVelocity 𝓘(ℝ, Fin 3 → ℝ) q₂ t = pauliVectorField (u t) (q₂ t)) :
    q₁ = q₂ := by
  funext t; apply Subtype.ext
  exact eq_matrix_of_hasDerivAt_su2_right (congrArg Subtype.val h0)
    (fun s ↦ (curveVelocity_eq_pauliVectorField_iff_hasDerivAt_entries (hq₁ s)).mp (hv₁ s))
    (fun s ↦ (curveVelocity_eq_pauliVectorField_iff_hasDerivAt_entries (hq₂ s)).mp (hv₂ s)) t

/-- Equivalence between the matrix ODE for `su2MatrixOfRealCoords` and the four real-coordinate
ODEs. -/
theorem hasDerivAt_su2MatrixOfRealCoords_iff {x₁ y₁ x₂ y₂ : ℝ → ℝ} {u : Fin 3 → ℝ}
    {t : ℝ} :
    (∀ i j : Fin 2, HasDerivAt (fun s ↦ su2MatrixOfRealCoords (x₁ s) (y₁ s) (x₂ s) (y₂ s) i j)
      ((su2MatrixOfRealCoords (x₁ t) (y₁ t) (x₂ t) (y₂ t) * ((-Complex.I / 2) • pauli u)) i j)
      t) ↔
      HasDerivAt x₁ ((u 2 * y₁ t + u 1 * x₂ t + u 0 * y₂ t) / 2) t ∧
      HasDerivAt y₁ ((-u 2 * x₁ t - u 0 * x₂ t + u 1 * y₂ t) / 2) t ∧
      HasDerivAt x₂ ((-u 1 * x₁ t + u 0 * y₁ t - u 2 * y₂ t) / 2) t ∧
      HasDerivAt y₂ ((-u 0 * x₁ t - u 1 * y₁ t + u 2 * x₂ t) / 2) t := by
  have hre_im {f : ℝ → ℂ} {a b : ℝ} : HasDerivAt f ⟨a, b⟩ t ↔
      HasDerivAt (fun s ↦ (f s).re) a t ∧ HasDerivAt (fun s ↦ (f s).im) b t :=
    ⟨fun hf ↦ ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf,
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf⟩,
      fun ⟨hr, hi⟩ ↦ by
        convert (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr).add
          ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hi).smul_const Complex.I) using 1
        · funext s; exact (Complex.re_add_im (f s)).symm
        · exact Complex.ext (by simp) (by simp)⟩
  let Z := fun s ↦ su2MatrixOfRealCoords (x₁ s) (y₁ s) (x₂ s) (y₂ s)
  have hm00 : (Z t * ((-Complex.I / 2) • pauli u)) 0 0 =
      ⟨(u 2 * y₁ t + u 1 * x₂ t + u 0 * y₂ t) / 2,
        (-u 2 * x₁ t - u 0 * x₂ t + u 1 * y₂ t) / 2⟩ := by
    apply Complex.ext <;> simp [Z, su2MatrixOfRealCoords_def, Matrix.mul_apply, Fin.sum_univ_two,
      pauli_apply, Complex.mul_re, Complex.mul_im] <;> ring
  have hm01 : (Z t * ((-Complex.I / 2) • pauli u)) 0 1 =
      ⟨(-u 1 * x₁ t + u 0 * y₁ t - u 2 * y₂ t) / 2,
        (-u 0 * x₁ t - u 1 * y₁ t + u 2 * x₂ t) / 2⟩ := by
    apply Complex.ext <;> simp [Z, su2MatrixOfRealCoords_def, Matrix.mul_apply, Fin.sum_univ_two,
      pauli_apply, Complex.mul_re, Complex.mul_im] <;> ring
  refine ⟨fun h ↦ let h0 := hre_im.mp (hm00 ▸ h 0 0); let h1 := hre_im.mp (hm01 ▸ h 0 1);
    ⟨by simpa [Z, su2MatrixOfRealCoords_def] using h0.1,
     by simpa [Z, su2MatrixOfRealCoords_def] using h0.2,
     by simpa [Z, su2MatrixOfRealCoords_def] using h1.1,
     by simpa [Z, su2MatrixOfRealCoords_def] using h1.2⟩, fun ⟨hx1, hy1, hx2, hy2⟩ i j ↦ ?_⟩
  have h00 : HasDerivAt (fun s ↦ Z s 0 0) ((Z t * ((-Complex.I / 2) • pauli u)) 0 0) t := by
    rw [hm00, hre_im]; exact ⟨hx1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp [Z, su2MatrixOfRealCoords_def]), hy1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
      by simp [Z, su2MatrixOfRealCoords_def])⟩
  have h01 : HasDerivAt (fun s ↦ Z s 0 1) ((Z t * ((-Complex.I / 2) • pauli u)) 0 1) t := by
    rw [hm01, hre_im]; exact ⟨hx2.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp [Z, su2MatrixOfRealCoords_def]), hy2.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
      by simp [Z, su2MatrixOfRealCoords_def])⟩
  fin_cases i <;> fin_cases j <;> [exact h00; exact h01;
    (convert (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h01).neg using 1
     · funext s; simp [Z, su2MatrixOfRealCoords_def]
     · apply Complex.ext <;> simp [Z, su2MatrixOfRealCoords_def, Matrix.mul_apply,
        Fin.sum_univ_two, pauli_apply, Complex.mul_re, Complex.mul_im, Complex.conj_ofNat] <;>
        ring);
    (convert Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h00 using 1
     · funext s; simp [Z, su2MatrixOfRealCoords_def]
     · apply Complex.ext <;> simp [Z, su2MatrixOfRealCoords_def, Matrix.mul_apply,
        Fin.sum_univ_two, pauli_apply, Complex.mul_re, Complex.mul_im, Complex.conj_ofNat] <;>
        ring)]

/-- Equivalence between the Pauli horizontal ODE driven by `extremalControl` and the complex
entry ODEs for $(z_1, z_2)$. -/
theorem eq_complex_ode_of_pauli {q : ℝ → SU2} {h : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hq : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) q t) :
    curveVelocity 𝓘(ℝ, Fin 3 → ℝ) q t = pauliVectorField (extremalControl (h t)) (q t) ↔
      HasDerivAt (fun s ↦ (q s).1 0 0) (-(Complex.I / 2) * ((q t).1 0 0 * (h t 2 : ℂ) +
        (q t).1 0 1 * (-(h t 0 : ℂ) + Complex.I * (h t 1 : ℂ)))) t ∧
      HasDerivAt (fun s ↦ (q s).1 0 1) (-(Complex.I / 2) * (-(q t).1 0 0 *
        ((h t 0 : ℂ) + Complex.I * (h t 1 : ℂ)) - (q t).1 0 1 * (h t 2 : ℂ))) t := by
  rw [curveVelocity_eq_pauliVectorField_iff_hasDerivAt_entries hq]
  have h10 (s : ℝ) : (q s).1 1 0 = -star ((q s).1 0 1) :=
    (mem_specialUnitaryGroup_iff_entries.mp (q s).2).1
  have h11 (s : ℝ) : (q s).1 1 1 = star ((q s).1 0 0) :=
    (mem_specialUnitaryGroup_iff_entries.mp (q s).2).2.1
  have hm00 : ((q t).1 * ((-Complex.I / 2) • pauli (extremalControl (h t)))) 0 0 =
      -(Complex.I / 2) * ((q t).1 0 0 * (h t 2 : ℂ) +
        (q t).1 0 1 * (-(h t 0 : ℂ) + Complex.I * (h t 1 : ℂ))) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, pauli_apply, extremalControl]; ring
  have hm01 : ((q t).1 * ((-Complex.I / 2) • pauli (extremalControl (h t)))) 0 1 =
      -(Complex.I / 2) * (-(q t).1 0 0 * ((h t 0 : ℂ) + Complex.I * (h t 1 : ℂ)) -
        (q t).1 0 1 * (h t 2 : ℂ)) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, pauli_apply, extremalControl]; ring
  refine ⟨fun hd ↦ ⟨hm00 ▸ hd 0 0, hm01 ▸ hd 0 1⟩, fun ⟨h00, h01⟩ i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> [exact hm00.symm ▸ h00; exact hm01.symm ▸ h01;
    (convert (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h01).neg using 1
     · funext s; exact h10 s
     · apply Complex.ext <;> simp [h10 t, h11 t, Matrix.mul_apply, Fin.sum_univ_two, pauli_apply,
        Complex.mul_re, Complex.mul_im, Complex.conj_ofNat, extremalControl] <;> ring);
    (convert Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h00 using 1
     · funext s; exact h11 s
     · apply Complex.ext <;> simp [h10 t, h11 t, Matrix.mul_apply, Fin.sum_univ_two, pauli_apply,
        Complex.mul_re, Complex.mul_im, Complex.conj_ofNat, extremalControl] <;> ring)]

/-! ### 3. General Rodrigues Exponential and Flow Formula on `SU(2)` -/

section MatrixTopBridge
open scoped Matrix.Norms.Operator
private abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ
private abbrev piMatTop : TopologicalSpace M₂ := inferInstance
private abbrev piMatTopRing : @IsTopologicalRing M₂ piMatTop _ := inferInstance

private theorem matrix_linftyOpTopologicalSpace_eq_pi :
    Matrix.linftyOpTopologicalSpace (m := Fin 2) (n := Fin 2) (α := ℂ) = piMatTop := by
  let e : (Fin 2 → Fin 2 → ℂ) ≃ₗ[ℝ] M₂ :=
    ⟨⟨⟨Matrix.of, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun A i j ↦ A i j, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let T₁ := Matrix.linftyOpTopologicalSpace (m := Fin 2) (n := Fin 2) (α := ℂ)
  have hc1 : @Continuous M₂ M₂ T₁ piMatTop id := by
    let _ : TopologicalSpace M₂ := T₁
    let _ : NormedAddCommGroup M₂ := Matrix.linftyOpNormedAddCommGroup
    let _ : NormedSpace ℝ M₂ := Matrix.linftyOpNormedSpace; let _ := Module.Finite.equiv e
    exact continuous_pi fun i ↦ continuous_pi fun j ↦ LinearMap.continuous_of_finiteDimensional
      ({ toFun := fun A : M₂ ↦ A i j, map_add' := fun _ _ ↦ rfl,
         map_smul' := fun _ _ ↦ rfl } : M₂ →ₗ[ℝ] ℂ)
  have hc2 : @Continuous M₂ M₂ piMatTop T₁ id := by
    let _ : TopologicalSpace M₂ := T₁
    let _ : NormedAddCommGroup M₂ := Matrix.linftyOpNormedAddCommGroup
    let _ : NormedSpace ℝ M₂ := Matrix.linftyOpNormedSpace
    exact LinearMap.continuous_of_finiteDimensional (e.toLinearMap : (Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] M₂)
  exact TopologicalSpace.ext_iff.mpr fun s ↦
    ⟨fun hs ↦ hc2.isOpen_preimage s hs, fun hs ↦ hc1.isOpen_preimage s hs⟩

private theorem matrix_exp_linfty_eq_pi (A : M₂) :
    @NormedSpace.exp M₂ _ (Matrix.linftyOpTopologicalSpace (m := Fin 2) (n := Fin 2) (α := ℂ)) _
      A = @NormedSpace.exp M₂ _ piMatTop piMatTopRing A := by
  have h : ∀ (T₁ : TopologicalSpace M₂) (hR₁ : @IsTopologicalRing M₂ T₁ _),
      T₁ = piMatTop →
      @NormedSpace.exp M₂ _ T₁ hR₁ A = @NormedSpace.exp M₂ _ piMatTop piMatTopRing A := by
    rintro _ _ rfl; rfl
  exact h _ _ matrix_linftyOpTopologicalSpace_eq_pi

private theorem hasDerivAt_lieExp_smul_pauliDeriv (x : Fin 3 → ℝ) (t : ℝ) :
    ∀ i j : Fin 2, HasDerivAt (fun s : ℝ ↦ ((lieExp (s • pauliDeriv x) : SU2) : M₂) i j)
      ((((lieExp (t • pauliDeriv x) : SU2) : M₂) * ((-Complex.I / 2) • pauli x)) i j) t := by
  let _ : TopologicalSpace M₂ := Matrix.linftyOpTopologicalSpace (m := Fin 2) (n := Fin 2) (α := ℂ)
  let _ : NormedRing M₂ := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ M₂ := Matrix.linftyOpNormedAlgebra
  let A : M₂ := (-Complex.I / 2) • pauli x
  let proj : Fin 2 → Fin 2 → M₂ →L[ℝ] ℂ := fun i j ↦
    { toFun := fun B ↦ B i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := by
        change @Continuous M₂ ℂ (Matrix.linftyOpTopologicalSpace (m := Fin 2) (n := Fin 2)
          (α := ℂ)) _ (fun B ↦ B i j)
        rw [matrix_linftyOpTopologicalSpace_eq_pi]
        exact (continuous_apply j).comp (continuous_apply i) }
  have hfn (s : ℝ) : ((lieExp (s • pauliDeriv x) : SU2) : M₂) = NormedSpace.exp (s • A) := by
    rw [coe_lieExp_smul_pauliDeriv, matrix_exp_linfty_eq_pi]
  intro i j; simp_rw [hfn]
  exact (proj i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const A t)
end MatrixTopBridge

/-- General Rodrigues matrix formula for `lieExp (t • pauliDeriv x)` whenever `x ⬝ᵥ x = m ^ 2`
and `m ≠ 0`. -/
theorem coe_lieExp_smul_pauliDeriv_of_dot_eq {x : Fin 3 → ℝ} {m : ℝ} (hm : m ≠ 0)
    (hsq : x ⬝ᵥ x = m ^ 2) (t : ℝ) :
    ((lieExp (t • pauliDeriv x) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      (Real.cos (t * m / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin (t * m / 2) : ℂ) / (m : ℂ)) • pauli x := by
  let _ : TopologicalSpace M₂ := Matrix.linftyOpTopologicalSpace (m := Fin 2) (n := Fin 2) (α := ℂ)
  let _ : NormedRing M₂ := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ M₂ := Matrix.linftyOpNormedAlgebra
  let A : M₂ := (-Complex.I / 2) • pauli x
  let M : ℝ → M₂ := fun s ↦ (Real.cos (s * m / 2) : ℂ) • (1 : M₂) -
    (Complex.I * (Real.sin (s * m / 2) : ℂ) / (m : ℂ)) • pauli x
  have hP2 : pauli x * pauli x = ((m ^ 2 : ℝ) : ℂ) • (1 : M₂) := by rw [pauli_mul_self, hsq]
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hM_mul (s₁ s₂ : ℝ) : M s₁ * M s₂ = M (s₁ + s₂) := by
    dsimp only [M]; rw [sub_mul, mul_sub, mul_sub]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Matrix.one_mul,
      Matrix.mul_one, hP2]
    rw [show (s₁ + s₂) * m / 2 = s₁ * m / 2 + s₂ * m / 2 by ring, Real.cos_add, Real.sin_add]
    generalize Real.cos (s₁ * m / 2) = c₁; generalize Real.sin (s₁ * m / 2) = s₁'
    generalize Real.cos (s₂ * m / 2) = c₂; generalize Real.sin (s₂ * m / 2) = s₂'
    ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_mul]
    rw [Complex.ofReal_pow]; field_simp [hmC]; ring_nf; rw [Complex.I_sq]; ring
  have hM_zero : M 0 = 1 := by simp [M]
  have hM_comm (s : ℝ) : M s * A = A * M s := by
    dsimp only [M, A]; simp only [sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul, Matrix.one_mul, Matrix.mul_one]
    ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hM_deriv (s : ℝ) (i j : Fin 2) : HasDerivAt (fun r ↦ M r i j) ((M s * A) i j) s := by
    have harg : HasDerivAt (fun r : ℝ ↦ r * m / 2) (m / 2) s := by
      simpa using ((hasDerivAt_id s).mul_const m).div_const 2
    have hcos : HasDerivAt (fun r : ℝ ↦ (Real.cos (r * m / 2) : ℂ))
        (-((Real.sin (s * m / 2) * (m / 2) : ℝ) : ℂ)) s := by
      refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
        ((Real.hasDerivAt_cos (s * m / 2)).comp s harg)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_ofNat, Complex.ofReal_neg]; ring
    have hsin : HasDerivAt (fun r : ℝ ↦ Complex.I * (Real.sin (r * m / 2) : ℂ) / (m : ℂ))
        (Complex.I * ((Real.cos (s * m / 2) * (m / 2) : ℝ) : ℂ) / (m : ℂ)) s := by
      refine (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
        ((Real.hasDerivAt_sin (s * m / 2)).comp s harg)).const_mul Complex.I).div_const
        (m : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_ofNat]
    have hMA : M s * A =
        (-((Real.sin (s * m / 2) * (m / 2) : ℝ) : ℂ)) • (1 : M₂) -
          (Complex.I * ((Real.cos (s * m / 2) * (m / 2) : ℝ) : ℂ) / (m : ℂ)) • pauli x := by
      dsimp only [M, A]; simp only [sub_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        smul_smul, Matrix.one_mul, hP2]
      generalize Real.cos (s * m / 2) = cs; generalize Real.sin (s * m / 2) = sn
      ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
        Complex.ofReal_div, Complex.ofReal_ofNat]
      rw [Complex.ofReal_pow]; field_simp [hmC]; ring_nf; rw [Complex.I_sq]; ring
    have hMij : (fun r ↦ M r i j) = fun r ↦ (Real.cos (r * m / 2) : ℂ) * (1 : M₂) i j -
        (Complex.I * (Real.sin (r * m / 2) : ℂ) / (m : ℂ)) * pauli x i j := by funext r; simp [M]
    rw [hMij, hMA]
    exact ((hcos.mul_const ((1 : M₂) i j)).sub (hsin.mul_const (pauli x i j))).congr_deriv
      (by simp)
  have hF_deriv (s : ℝ) (i j : Fin 2) :
      HasDerivAt (fun r ↦ (NormedSpace.exp (r • A) * M (-r)) i j) 0 s := by
    have h1 := hasDerivAt_lieExp_smul_pauliDeriv x s
    have hfn (r : ℝ) : ((lieExp (r • pauliDeriv x) : SU2) : M₂) = NormedSpace.exp (r • A) := by
      rw [coe_lieExp_smul_pauliDeriv, matrix_exp_linfty_eq_pi]
    simp_rw [hfn] at h1
    have h2 (a b : Fin 2) : HasDerivAt (fun r ↦ M (-r) a b) ((-(M (-s) * A)) a b) s :=
      (((hM_deriv (-s) a b).scomp s (hasDerivAt_neg s)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
    refine (hasDerivAt_matrix_mul (A := fun r ↦ NormedSpace.exp (r • A)) (B := fun r ↦ M (-r))
      (A' := fun r ↦ NormedSpace.exp (r • A) * A) (B' := fun _ ↦ -(M (-s) * A))
      h1 h2 i j).congr_deriv ?_
    have hz : NormedSpace.exp (s • A) * A * M (-s) +
        NormedSpace.exp (s • A) * (-(M (-s) * A)) = 0 := by rw [hM_comm (-s)]; noncomm_ring
    exact congrFun₂ hz i j
  have hFt : NormedSpace.exp (t • A) * M (-t) = 1 := by
    have h0 : NormedSpace.exp ((0 : ℝ) • A) * M (-0) = 1 := by simp [hM_zero]
    rw [← h0]; ext i j
    exact is_const_of_deriv_eq_zero (fun s ↦ (hF_deriv s i j).differentiableAt)
      (fun s ↦ (hF_deriv s i j).deriv) t 0
  rw [coe_lieExp_smul_pauliDeriv, ← matrix_exp_linfty_eq_pi]
  calc NormedSpace.exp (t • A) = NormedSpace.exp (t • A) * 1 := (Matrix.mul_one _).symm
    _ = (NormedSpace.exp (t • A) * M (-t)) * M t := by
      rw [Matrix.mul_assoc, hM_mul, neg_add_cancel, hM_zero]
    _ = M t := by rw [hFt, Matrix.one_mul]

/-- Auxiliary trigonometric product $\alpha_1(t) = \cos(h_1 t) \cos(\frac{t}{2} m)$. -/
def extremalAlpha1 (h₁ m t : ℝ) : ℝ := Real.cos (h₁ * t) * Real.cos (t / 2 * m)
/-- Auxiliary trigonometric product $\alpha_2(t) = \sin(h_1 t) \sin(\frac{t}{2} m)$. -/
def extremalAlpha2 (h₁ m t : ℝ) : ℝ := Real.sin (h₁ * t) * Real.sin (t / 2 * m)
/-- Auxiliary trigonometric product $\alpha_3(t) = \cos(h_1 t) \sin(\frac{t}{2} m)$. -/
def extremalAlpha3 (h₁ m t : ℝ) : ℝ := Real.cos (h₁ * t) * Real.sin (t / 2 * m)
/-- Auxiliary trigonometric product $\alpha_4(t) = \sin(h_1 t) \cos(\frac{t}{2} m)$. -/
def extremalAlpha4 (h₁ m t : ℝ) : ℝ := Real.sin (h₁ * t) * Real.cos (t / 2 * m)
/-- Definitional unfolding of `extremalAlpha1`. -/
theorem extremalAlpha1_def (h₁ m t : ℝ) :
    extremalAlpha1 h₁ m t = Real.cos (h₁ * t) * Real.cos (t / 2 * m) := by rw [extremalAlpha1]
/-- Definitional unfolding of `extremalAlpha2`. -/
theorem extremalAlpha2_def (h₁ m t : ℝ) :
    extremalAlpha2 h₁ m t = Real.sin (h₁ * t) * Real.sin (t / 2 * m) := by rw [extremalAlpha2]
/-- Definitional unfolding of `extremalAlpha3`. -/
theorem extremalAlpha3_def (h₁ m t : ℝ) :
    extremalAlpha3 h₁ m t = Real.cos (h₁ * t) * Real.sin (t / 2 * m) := by rw [extremalAlpha3]
/-- Definitional unfolding of `extremalAlpha4`. -/
theorem extremalAlpha4_def (h₁ m t : ℝ) :
    extremalAlpha4 h₁ m t = Real.sin (h₁ * t) * Real.cos (t / 2 * m) := by rw [extremalAlpha4]

/-- The $2 \times 2$ right-factor matrix $B(t)$ arising from $e^{-tf} \circ e^{t(f + g)}$. -/
def extremalFactorMatrix (h₁ a c m t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let α₁ := extremalAlpha1 h₁ m t; let α₂ := extremalAlpha2 h₁ m t
  let α₃ := extremalAlpha3 h₁ m t; let α₄ := extremalAlpha4 h₁ m t
  su2MatrixOfPair ⟨α₁ + (h₁ / m) * α₂, -((a / m) * α₃ + (c / m) * α₂)⟩
    ⟨(a / m) * α₂ - (c / m) * α₃, α₄ - (h₁ / m) * α₃⟩
/-- Definitional unfolding of `extremalFactorMatrix`. -/
theorem extremalFactorMatrix_def (h₁ a c m t : ℝ) :
    extremalFactorMatrix h₁ a c m t =
      let α₁ := extremalAlpha1 h₁ m t; let α₂ := extremalAlpha2 h₁ m t
      let α₃ := extremalAlpha3 h₁ m t; let α₄ := extremalAlpha4 h₁ m t
      su2MatrixOfPair ⟨α₁ + (h₁ / m) * α₂, -((a / m) * α₃ + (c / m) * α₂)⟩
        ⟨(a / m) * α₂ - (c / m) * α₃, α₄ - (h₁ / m) * α₃⟩ := by rw [extremalFactorMatrix]
/-- Membership of `extremalFactorMatrix h₁ a c m t` in `Matrix.specialUnitaryGroup (Fin 2) ℂ`. -/
theorem extremalFactorMatrix_mem_specialUnitaryGroup {h₁ a c m : ℝ} (hm : m ≠ 0)
    (hsq : h₁ ^ 2 + a ^ 2 + c ^ 2 = m ^ 2) (t : ℝ) :
    extremalFactorMatrix h₁ a c m t ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [extremalFactorMatrix_def, mem_specialUnitaryGroup_iff_exists_pair]; refine ⟨_, _, ?_, rfl⟩
  simp only [Complex.normSq_mk, extremalAlpha1_def, extremalAlpha2_def, extremalAlpha3_def,
    extremalAlpha4_def]
  set c₁ := Real.cos (h₁ * t); set s₁ := Real.sin (h₁ * t)
  set c₂ := Real.cos (t / 2 * m); set s₂ := Real.sin (t / 2 * m)
  have h1 : c₁ ^ 2 + s₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have h2 : c₂ ^ 2 + s₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  field_simp [hm]
  linear_combination (s₁ ^ 2 * s₂ ^ 2 + c₁ ^ 2 * s₂ ^ 2) * hsq +
    m ^ 2 * ((c₂ ^ 2 + s₂ ^ 2) * h1 + h2)

/-- Real coordinates $(x_1(t), y_1(t), x_2(t), y_2(t))$ generated by $(h_1, a, c, m)$. -/
def extremalRealCoordsOfParams (h₁ a c m t x₁₀ y₁₀ x₂₀ y₂₀ : ℝ) : Fin 4 → ℝ :=
  let α₁ := extremalAlpha1 h₁ m t; let α₂ := extremalAlpha2 h₁ m t
  let α₃ := extremalAlpha3 h₁ m t; let α₄ := extremalAlpha4 h₁ m t
  ![x₁₀ * (α₁ + (h₁ / m) * α₂) + y₁₀ * ((a / m) * α₃ + (c / m) * α₂) +
      x₂₀ * ((c / m) * α₃ - (a / m) * α₂) + y₂₀ * ((h₁ / m) * α₃ - α₄),
    -x₁₀ * ((a / m) * α₃ + (c / m) * α₂) + y₁₀ * (α₁ + (h₁ / m) * α₂) +
      x₂₀ * (-(h₁ / m) * α₃ + α₄) + y₂₀ * ((c / m) * α₃ - (a / m) * α₂),
    x₁₀ * ((a / m) * α₂ - (c / m) * α₃) + y₁₀ * (-α₄ + (h₁ / m) * α₃) +
      x₂₀ * ((h₁ / m) * α₂ + α₁) + y₂₀ * (-(c / m) * α₂ - (a / m) * α₃),
    x₁₀ * (α₄ - (h₁ / m) * α₃) + y₁₀ * ((a / m) * α₂ - (c / m) * α₃) +
      x₂₀ * ((c / m) * α₂ + (a / m) * α₃) + y₂₀ * ((h₁ / m) * α₂ + α₁)]
/-- Definitional unfolding of `extremalRealCoordsOfParams`. -/
theorem extremalRealCoordsOfParams_def (h₁ a c m t x₁₀ y₁₀ x₂₀ y₂₀ : ℝ) :
    extremalRealCoordsOfParams h₁ a c m t x₁₀ y₁₀ x₂₀ y₂₀ =
      let α₁ := extremalAlpha1 h₁ m t; let α₂ := extremalAlpha2 h₁ m t
      let α₃ := extremalAlpha3 h₁ m t; let α₄ := extremalAlpha4 h₁ m t
      ![x₁₀ * (α₁ + (h₁ / m) * α₂) + y₁₀ * ((a / m) * α₃ + (c / m) * α₂) +
          x₂₀ * ((c / m) * α₃ - (a / m) * α₂) + y₂₀ * ((h₁ / m) * α₃ - α₄),
        -x₁₀ * ((a / m) * α₃ + (c / m) * α₂) + y₁₀ * (α₁ + (h₁ / m) * α₂) +
          x₂₀ * (-(h₁ / m) * α₃ + α₄) + y₂₀ * ((c / m) * α₃ - (a / m) * α₂),
        x₁₀ * ((a / m) * α₂ - (c / m) * α₃) + y₁₀ * (-α₄ + (h₁ / m) * α₃) +
          x₂₀ * ((h₁ / m) * α₂ + α₁) + y₂₀ * (-(c / m) * α₂ - (a / m) * α₃),
        x₁₀ * (α₄ - (h₁ / m) * α₃) + y₁₀ * ((a / m) * α₂ - (c / m) * α₃) +
          x₂₀ * ((c / m) * α₂ + (a / m) * α₃) + y₂₀ * ((h₁ / m) * α₂ + α₁)] := by
  rw [extremalRealCoordsOfParams]

private theorem lieExp_x1_axis (h₁ t : ℝ) :
    ((lieExp ((-t) • pauliDeriv ![2 * h₁, 0, 0]) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![(Real.cos (h₁ * t) : ℂ), Complex.I * Real.sin (h₁ * t)],
        ![Complex.I * Real.sin (h₁ * t), (Real.cos (h₁ * t) : ℂ)]] := by
  have hsmul : (-t) • pauliDeriv ![2 * h₁, 0, 0] = (-2 * h₁ * t) • pauliDeriv ![1, 0, 0] := by
    rw [← map_smul, ← map_smul]; congr 1; ext i; fin_cases i <;> simp [mul_comm, mul_left_comm]
  have hdot : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = (1 : ℝ) ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [hsmul, coe_lieExp_smul_pauliDeriv_of_dot_eq (m := 1) one_ne_zero hdot (-2 * h₁ * t),
    show (-2 * h₁ * t) * 1 / 2 = -(h₁ * t) by ring, Real.cos_neg, Real.sin_neg]
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli_apply]

private theorem extremalFactorMatrix_eq_lieExp {h₁ a c m : ℝ} (hm : m ≠ 0)
    (hsq : h₁ ^ 2 + a ^ 2 + c ^ 2 = m ^ 2) (t : ℝ) :
    ((lieExp (t • pauliDeriv ![h₁, c, a]) *
        lieExp ((-t) • pauliDeriv ![2 * h₁, 0, 0]) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      extremalFactorMatrix h₁ a c m t := by
  have hdot1 : (![h₁, c, a] : Fin 3 → ℝ) ⬝ᵥ ![h₁, c, a] = m ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; linarith [hsq]
  have hE1 := coe_lieExp_smul_pauliDeriv_of_dot_eq hm hdot1 t
  change ((lieExp (t • pauliDeriv ![h₁, c, a]) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
    ((lieExp ((-t) • pauliDeriv ![2 * h₁, 0, 0]) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = _
  rw [hE1, lieExp_x1_axis, show t * m / 2 = t / 2 * m by ring]
  simp only [extremalFactorMatrix, extremalAlpha1, extremalAlpha2, extremalAlpha3, extremalAlpha4]
  generalize Real.cos (h₁ * t) = c₁; generalize Real.sin (h₁ * t) = s₁
  generalize Real.cos (t / 2 * m) = c₂; generalize Real.sin (t / 2 * m) = s₂
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [su2MatrixOfPair_apply_zero_zero, su2MatrixOfPair_apply_zero_one,
      su2MatrixOfPair_apply_one_zero, su2MatrixOfPair_apply_one_one, pauli_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
  all_goals field_simp [hm]
  all_goals ring

/-- Real coordinates of `q₀.1 * extremalFactorMatrix h₁ a c m t` equal
`extremalRealCoordsOfParams`. -/
theorem mul_extremalFactorMatrix_realCoords (q₀ : SU2) (h₁ a c m t : ℝ) :
    let qM := q₀.1 * extremalFactorMatrix h₁ a c m t
    ![(qM 0 0).re, (qM 0 0).im, (qM 0 1).re, (qM 0 1).im] =
      extremalRealCoordsOfParams h₁ a c m t
        (q₀.1 0 0).re (q₀.1 0 0).im (q₀.1 0 1).re (q₀.1 0 1).im := by
  ext k; fin_cases k <;>
    simp [extremalFactorMatrix, extremalRealCoordsOfParams, su2MatrixOfPair_apply_zero_zero,
      su2MatrixOfPair_apply_zero_one, su2MatrixOfPair_apply_one_zero,
      su2MatrixOfPair_apply_one_one, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re,
      Complex.mul_im] <;> ring

private theorem rotX1_conj (h₁ c a t : ℝ) :
    let E₂ := ((lieExp ((-t) • pauliDeriv ![2 * h₁, 0, 0]) : SU2) : Matrix (Fin 2) (Fin 2) ℂ)
    ((-Complex.I / 2) • pauli ![-h₁, c, a]) * E₂ =
      E₂ * ((-Complex.I / 2) • pauli ![-h₁, c * Real.cos (2 * h₁ * t) - a * Real.sin (2 * h₁ * t),
        a * Real.cos (2 * h₁ * t) + c * Real.sin (2 * h₁ * t)]) := by
  dsimp only; rw [lieExp_x1_axis]
  have hc2 : Real.cos (2 * h₁ * t) = Real.cos (h₁ * t) ^ 2 - Real.sin (h₁ * t) ^ 2 := by
    rw [show 2 * h₁ * t = 2 * (h₁ * t) by ring, Real.cos_two_mul, ← Real.cos_sq_add_sin_sq (h₁ * t)]
    ring
  have hs2 : Real.sin (2 * h₁ * t) = 2 * Real.sin (h₁ * t) * Real.cos (h₁ * t) := by
    rw [show 2 * h₁ * t = 2 * (h₁ * t) by ring, Real.sin_two_mul]
  have hcs : Real.cos (h₁ * t) ^ 2 + Real.sin (h₁ * t) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  rw [hc2, hs2]
  generalize Real.cos (h₁ * t) = ch at hcs ⊢; generalize Real.sin (h₁ * t) = sh at hcs ⊢
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp only [pauli_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
      Matrix.cons_val_zero, Complex.ofReal_neg, Matrix.cons_val_one, Matrix.smul_of,
      Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, mul_neg, Nat.succ_eq_add_one,
      Nat.reduceAdd, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Fin.sum_univ_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.re_ofNat, Complex.im_ofNat, sq] <;>
    (first
      | ring1
      | linear_combination (a * ch + c * sh) / 2 * hcs
      | linear_combination (-a * sh + c * ch) / 2 * hcs
      | linear_combination (-c * ch + a * sh) / 2 * hcs
      | linear_combination (-c * sh - a * ch) / 2 * hcs)

/-- General factorized Lie-exponential extremal flow
$t \mapsto q_0 \exp(t(h_1 X_1 + c X_2 + a X_3)) \exp(-2 t h_1 X_1)$ on `SU2`. -/
def extremalFlow (h₁ c a : ℝ) (q₀ : SU2) (t : ℝ) : SU2 :=
  q₀ * lieExp (t • pauliDeriv ![h₁, c, a]) * lieExp ((-t) • pauliDeriv ![2 * h₁, 0, 0])
/-- Definitional unfolding of `extremalFlow`. -/
theorem extremalFlow_def (h₁ c a : ℝ) (q₀ : SU2) (t : ℝ) :
    extremalFlow h₁ c a q₀ t =
      q₀ * lieExp (t • pauliDeriv ![h₁, c, a]) * lieExp ((-t) • pauliDeriv ![2 * h₁, 0, 0]) := by
  rw [extremalFlow]
/-- Value of `extremalFlow` at $t = 0$. -/
@[simp] theorem extremalFlow_zero (h₁ c a : ℝ) (q₀ : SU2) : extremalFlow h₁ c a q₀ 0 = q₀ := by
  simp [extremalFlow]

/-- Matrix representation of `extremalFlow` when $h_1^2 + a^2 + c^2 = m^2$ and $m \ne 0$. -/
theorem coe_extremalFlow {h₁ a c m : ℝ} (hm : m ≠ 0) (hsq : h₁ ^ 2 + a ^ 2 + c ^ 2 = m ^ 2)
    (q₀ : SU2) (t : ℝ) :
    ((extremalFlow h₁ c a q₀ t : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      q₀.1 * extremalFactorMatrix h₁ a c m t := by
  rw [extremalFlow_def, mul_assoc]
  calc ((q₀ * (lieExp (t • pauliDeriv ![h₁, c, a]) *
        lieExp ((-t) • pauliDeriv ![2 * h₁, 0, 0])) : SU2) : M₂)
      = q₀.1 * ((lieExp (t • pauliDeriv ![h₁, c, a]) *
          lieExp ((-t) • pauliDeriv ![2 * h₁, 0, 0]) : SU2) : M₂) := rfl
    _ = q₀.1 * extremalFactorMatrix h₁ a c m t := by rw [extremalFactorMatrix_eq_lieExp hm hsq t]

/-- Smoothness of `extremalFlow h₁ c a q₀` on `ℝ`. -/
theorem contMDiff_extremalFlow (h₁ c a : ℝ) (q₀ : SU2) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ (extremalFlow h₁ c a q₀) := by
  have hfn : extremalFlow h₁ c a q₀ = fun t ↦ q₀ * lieExp (t • pauliDeriv ![h₁, c, a]) *
      lieExp ((-t) • pauliDeriv ![2 * h₁, 0, 0]) := funext fun t ↦ extremalFlow_def h₁ c a q₀ t
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun t : ℝ ↦ lieExp (t • pauliDeriv ![h₁, c, a])) := by
    simpa only [oneParameterSubgroup_apply] using
      contMDiff_oneParameterSubgroup (pauliDeriv ![h₁, c, a])
  have h2_eq : (fun t : ℝ ↦ lieExp ((-t) • pauliDeriv ![2 * h₁, 0, 0])) =
      (fun t : ℝ ↦ oneParameterSubgroup (pauliDeriv ![2 * h₁, 0, 0]) (Multiplicative.ofAdd t)) ∘
        (fun t : ℝ ↦ -t) := funext fun t ↦ (oneParameterSubgroup_apply _ _).symm
  have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun t : ℝ ↦ lieExp ((-t) • pauliDeriv ![2 * h₁, 0, 0])) := by
    rw [h2_eq]; exact (contMDiff_oneParameterSubgroup _).comp
      (contDiff_neg.contMDiff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ ↦ -t))
  rw [hfn]; exact (contMDiff_const.mul h1).mul h2

/-- Velocity ODE satisfied by `extremalFlow h₁ c a q₀`. -/
theorem curveVelocity_extremalFlow (h₁ c a : ℝ) (q₀ : SU2) (t : ℝ) :
    curveVelocity 𝓘(ℝ, Fin 3 → ℝ) (extremalFlow h₁ c a q₀) t =
      pauliVectorField
        ![-h₁, c * Real.cos (2 * h₁ * t) - a * Real.sin (2 * h₁ * t),
          a * Real.cos (2 * h₁ * t) + c * Real.sin (2 * h₁ * t)] (extremalFlow h₁ c a q₀ t) := by
  have hfn : extremalFlow h₁ c a q₀ = fun s ↦ q₀ * lieExp (s • pauliDeriv ![h₁, c, a]) *
      lieExp ((-s) • pauliDeriv ![2 * h₁, 0, 0]) := funext fun s ↦ extremalFlow_def h₁ c a q₀ s
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (extremalFlow h₁ c a q₀) t :=
    ((contMDiff_extremalFlow h₁ c a q₀).mdifferentiable (by simp)).mdifferentiableAt
  rw [curveVelocity_eq_pauliVectorField_iff_hasDerivAt_entries hmd]
  let E₁ : ℝ → M₂ := fun s ↦ ((lieExp (s • pauliDeriv ![h₁, c, a]) : SU2) : M₂)
  let E₂ : ℝ → M₂ := fun s ↦ ((lieExp ((-s) • pauliDeriv ![2 * h₁, 0, 0]) : SU2) : M₂)
  have hE₁ := hasDerivAt_lieExp_smul_pauliDeriv ![h₁, c, a] t
  have hE₂ (i j : Fin 2) : HasDerivAt (fun s ↦ E₂ s i j)
      ((-(E₂ t * ((-Complex.I / 2) • pauli ![2 * h₁, 0, 0]))) i j) t :=
    ((hasDerivAt_lieExp_smul_pauliDeriv ![2 * h₁, 0, 0] (-t) i j).scomp t
      (hasDerivAt_neg t)).congr_deriv (by simp [E₂])
  have hqE₁ (i j : Fin 2) : HasDerivAt (fun s ↦ (q₀.1 * E₁ s) i j)
      ((q₀.1 * (E₁ t * ((-Complex.I / 2) • pauli ![h₁, c, a]))) i j) t := by
    have hsum := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
      (hasDerivAt_const t (q₀.1 i k)).mul (hE₁ k j)
    refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp [Matrix.mul_apply, E₁]) |>.congr_deriv ?_
    dsimp only [E₁]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  intro i j
  refine ((hasDerivAt_matrix_mul (A := fun s ↦ q₀.1 * E₁ s) (B := E₂)
      (A' := fun s ↦ q₀.1 * (E₁ s * ((-Complex.I / 2) • pauli ![h₁, c, a])))
      (B' := fun s ↦ -(E₂ s * ((-Complex.I / 2) • pauli ![2 * h₁, 0, 0])))
      hqE₁ hE₂ i j).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        rw [hfn]; rfl)).congr_deriv ?_
  have hE2_comm : E₂ t * ((-Complex.I / 2) • pauli ![2 * h₁, 0, 0]) =
      ((-Complex.I / 2) • pauli ![2 * h₁, 0, 0]) * E₂ t := by
    have hfn' : E₂ t = NormedSpace.exp ((-t) • ((-Complex.I / 2) • pauli ![2 * h₁, 0, 0])) :=
      coe_lieExp_smul_pauliDeriv (-t) ![2 * h₁, 0, 0]
    let _ : TopologicalSpace M₂ :=
      Matrix.linftyOpTopologicalSpace (m := Fin 2) (n := Fin 2) (α := ℂ)
    let _ : NormedRing M₂ := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℝ M₂ := Matrix.linftyOpNormedAlgebra
    rw [hfn', ← matrix_exp_linfty_eq_pi]
    exact Commute.exp_left ((Commute.refl ((-Complex.I / 2) • pauli ![2 * h₁, 0, 0])).smul_left
      (-t))
  have hsub : ((-Complex.I / 2) • pauli ![h₁, c, a]) -
      ((-Complex.I / 2) • pauli ![2 * h₁, 0, 0]) = (-Complex.I / 2) • pauli ![-h₁, c, a] := by
    rw [← smul_sub, ← map_sub]; congr 2; ext k; fin_cases k <;> simp; ring
  have hcoe : (extremalFlow h₁ c a q₀ t).1 = q₀.1 * E₁ t * E₂ t := by rw [hfn]; rfl
  have halg :
      q₀.1 * (E₁ t * ((-Complex.I / 2) • pauli ![h₁, c, a])) * E₂ t +
        (q₀.1 * E₁ t) * (-(E₂ t * ((-Complex.I / 2) • pauli ![2 * h₁, 0, 0]))) =
      (extremalFlow h₁ c a q₀ t).1 * ((-Complex.I / 2) • pauli
        ![-h₁, c * Real.cos (2 * h₁ * t) - a * Real.sin (2 * h₁ * t),
          a * Real.cos (2 * h₁ * t) + c * Real.sin (2 * h₁ * t)]) := by
    rw [hcoe]
    calc q₀.1 * (E₁ t * ((-Complex.I / 2) • pauli ![h₁, c, a])) * E₂ t +
          (q₀.1 * E₁ t) * (-(E₂ t * ((-Complex.I / 2) • pauli ![2 * h₁, 0, 0])))
        = q₀.1 * E₁ t * (((-Complex.I / 2) • pauli ![h₁, c, a]) * E₂ t -
            (E₂ t * ((-Complex.I / 2) • pauli ![2 * h₁, 0, 0]))) := by noncomm_ring
      _ = q₀.1 * E₁ t * ((((-Complex.I / 2) • pauli ![h₁, c, a]) -
            ((-Complex.I / 2) • pauli ![2 * h₁, 0, 0])) * E₂ t) := by rw [hE2_comm, sub_mul]
      _ = q₀.1 * E₁ t * (((-Complex.I / 2) • pauli ![-h₁, c, a]) * E₂ t) := by rw [hsub]
      _ = (q₀.1 * E₁ t * E₂ t) * ((-Complex.I / 2) • pauli
            ![-h₁, c * Real.cos (2 * h₁ * t) - a * Real.sin (2 * h₁ * t),
              a * Real.cos (2 * h₁ * t) + c * Real.sin (2 * h₁ * t)]) := by
        dsimp only [E₂]; rw [rotX1_conj h₁ c a t, ← Matrix.mul_assoc, Matrix.mul_assoc]
  exact congrFun₂ halg i j

/-- Global uniqueness of four real-coordinate functions solving the horizontal Pauli ODE
from initial data matching `q₀ : SU2`. -/
theorem eq_realCoords_of_hasDerivAt_su2 {x₁ y₁ x₂ y₂ : ℝ → ℝ}
    {q₂ : ℝ → SU2} {u : ℝ → Fin 3 → ℝ} {q₀ : SU2} (hq₂0 : q₂ 0 = q₀)
    (hx10 : x₁ 0 = (q₀.1 0 0).re) (hy10 : y₁ 0 = (q₀.1 0 0).im)
    (hx20 : x₂ 0 = (q₀.1 0 1).re) (hy20 : y₂ 0 = (q₀.1 0 1).im)
    (hq₂_md : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) q₂)
    (hq₂_vel : ∀ s : ℝ, curveVelocity 𝓘(ℝ, Fin 3 → ℝ) q₂ s = pauliVectorField (u s) (q₂ s))
    (hZ1 : ∀ s : ℝ, ∀ i j : Fin 2, HasDerivAt
      (fun r ↦ su2MatrixOfRealCoords (x₁ r) (y₁ r) (x₂ r) (y₂ r) i j)
      ((su2MatrixOfRealCoords (x₁ s) (y₁ s) (x₂ s) (y₂ s) *
        ((-Complex.I / 2) • pauli (u s))) i j) s) (t : ℝ) :
    ![x₁ t, y₁ t, x₂ t, y₂ t] =
      ![((q₂ t).1 0 0).re, ((q₂ t).1 0 0).im, ((q₂ t).1 0 1).re, ((q₂ t).1 0 1).im] := by
  let Z₁ : ℝ → M₂ := fun s ↦ su2MatrixOfRealCoords (x₁ s) (y₁ s) (x₂ s) (y₂ s)
  have hZ0 : Z₁ 0 = (q₂ 0).1 := by
    rw [hq₂0]; have hq₀ := mem_specialUnitaryGroup_iff_entries.mp q₀.2
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Z₁, su2MatrixOfRealCoords_def, hx10, hy10, hx20, hy20, hq₀.1, hq₀.2.1]
  have hq2 (s : ℝ) : ∀ i j : Fin 2, HasDerivAt (fun r ↦ (q₂ r).1 i j)
      (((q₂ s).1 * ((-Complex.I / 2) • pauli (u s))) i j) s :=
    (curveVelocity_eq_pauliVectorField_iff_hasDerivAt_entries (hq₂_md s)).mp (hq₂_vel s)
  have hmat := eq_matrix_of_hasDerivAt_su2_right hZ0 hZ1 hq2 t
  have h00 := congrArg (fun M : M₂ ↦ M 0 0) hmat
  have h01 := congrArg (fun M : M₂ ↦ M 0 1) hmat
  ext k; fin_cases k
  · simpa [Z₁, su2MatrixOfRealCoords_def] using congrArg Complex.re h00
  · simpa [Z₁, su2MatrixOfRealCoords_def] using congrArg Complex.im h00
  · simpa [Z₁, su2MatrixOfRealCoords_def] using congrArg Complex.re h01
  · simpa [Z₁, su2MatrixOfRealCoords_def] using congrArg Complex.im h01


end Papers.arxiv_2607_11592

end
