module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, David Simmons, "Well and
   badly approximable sets, and rapid winning", arXiv:2608.25349v2,
   https://arxiv.org/abs/2608.25349v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UnimodularLattice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Data.Int.GCD

/-!
# $\mathrm{SL}_2(\mathbb{R})$ Flows, Unimodular Lattices, and Unimodular Grids

Foundational definitions and algebraic/dynamical API for Section 3 (`\label{sec:grids}`) of
Mumtaz Hussain and David Simmons, *Well and badly approximable sets, and rapid winning*
(`arXiv:2608.25349`): 2D vectors and the $\mathrm{SL}_2(\mathbb{R})$-invariant wedge product
(`vec2`, `intVec2`, `wedge2`), the diagonal flow `diagFlow` ($g_t$) and horocycle subgroup
`horocycle` ($u_x$), unimodular lattices `UnimodularLattice2` ($X$) and grids `UnimodularGrid`
($Y$), compact/avoidance loci (`InHomCompact`, `InGridAvoidance`), wedge separation (`wedgeSep`),
primitive vectors (`IsPrimitiveLatticeVec`), unimodular basis completion, and the Subsection 3.2
ball-grid correspondence (`ballFlowTime`, `ballHomState`, `ballInhomState`).

## Main declarations

- `vec2`, `intVec2`, `wedge2`, `wedge2_mulVec_sl2`, `abs_wedge2_le`, `eq_wedge2_smul_add`
- `sl2_mulVec_mul`, `sl2_inv_mulVec`, `sl2_mulVec_inv`, `diagFlow`, `horocycle`,
  `diagFlow_mul_horocycle`, `game_transition_matrix`
- `UnimodularLattice2`, `memLattice`, `homLattice`, `UnimodularGrid`, `mkGrid`, `gridProj`,
  `memGrid`, `inhomGrid`, `inhomGridCircle`
- `InHomCompact`, `InGridAvoidance`, `wedgeSep`, `IsPrimitiveLatticeVec`,
  `exists_primitive_dvd_of_memLattice`, `IsPrimitiveLatticeVec.exists_unimodular_basis`
- `ballFlowTime`, `ballHomState`, `ballInhomState`, `ballHomState_transition`,
  `ballInhomState_transition`, `closedBall_shift_subset_iff`

## Source correspondence

- Subsection 3.1 (`arXiv:2608.25349`): $G, \Gamma, X, Y, \pi, g_t, u_x, \Lambda_x,
  \Lambda_x^\gamma, \mathcal{K}_\delta, \mathcal{F}_\delta$, and $\Delta_a$.
- Subsection 3.2 (`\label{subsec:grid-states}`): ball-grid correspondence (`ballFlowTime`,
  `ballHomState`, `ballInhomState`, `ballHomState_transition`, `ballInhomState_transition`,
  `closedBall_shift_subset_iff`).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped MatrixGroups Pointwise

namespace Papers.arxiv_2608_25349

/-! ### 2D Vectors and Wedge Product -/

section Vec2AndWedge

/-- Construct a vector $(x, y) \in \mathbb{R}^2$ indexed by `Fin 2`. -/
def vec2 (x y : ℝ) : Fin 2 → ℝ := fun i ↦ if i = 0 then x else y
/-- Definitional equality unfolding `vec2`. -/
theorem vec2_def (x y : ℝ) : vec2 x y = fun i ↦ if i = 0 then x else y := by rfl
/-- First coordinate of `vec2 x y`. -/
@[simp] theorem vec2_zero (x y : ℝ) : vec2 x y 0 = x := by rfl
/-- Second coordinate of `vec2 x y`. -/
@[simp] theorem vec2_one (x y : ℝ) : vec2 x y 1 = y := by rfl
/-- Reconstruction of any vector $v \in \mathbb{R}^2$ from its coordinates. -/
theorem vec2_eta (v : Fin 2 → ℝ) : vec2 (v 0) (v 1) = v := by ext i; fin_cases i <;> rfl
/-- Vanishing characterization for `vec2 x y`. -/
@[simp] theorem vec2_eq_zero_iff {x y : ℝ} : vec2 x y = 0 ↔ x = 0 ∧ y = 0 :=
  ⟨fun h ↦ ⟨congr_fun h 0, congr_fun h 1⟩, fun ⟨hx, hy⟩ ↦ by ext i; fin_cases i <;> simp [hx, hy]⟩
/-- Addition of `vec2` vectors. -/
theorem vec2_add (x₁ y₁ x₂ y₂ : ℝ) : vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> rfl
/-- Subtraction of `vec2` vectors. -/
theorem vec2_sub (x₁ y₁ x₂ y₂ : ℝ) : vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by
  ext i; fin_cases i <;> rfl
/-- Negation of a `vec2` vector. -/
theorem vec2_neg (x y : ℝ) : -vec2 x y = vec2 (-x) (-y) := by ext i; fin_cases i <;> rfl
/-- Scalar multiplication of a `vec2` vector. -/
theorem smul_vec2 (c x y : ℝ) : c • vec2 x y = vec2 (c * x) (c * y) := by
  ext i; fin_cases i <;> rfl
/-- The sup norm on `Fin 2 → ℝ` evaluated on `vec2 x y` equals $\max(|x|, |y|)$. -/
@[simp] theorem norm_vec2 (x y : ℝ) : ‖vec2 x y‖ = max |x| |y| := by
  rw [Pi.norm_def, Fin.univ_succ, Finset.sup_cons, Finset.univ_unique, Finset.map_singleton,
    Finset.sup_singleton]
  simp [NNReal.coe_max, Real.norm_eq_abs]
/-- The sup norm of any vector $v : \mathrm{Fin}\ 2 \to \mathbb{R}$ is $\max(|v_0|, |v_1|)$. -/
theorem norm_eq_max_abs (v : Fin 2 → ℝ) : ‖v‖ = max |v 0| |v 1| := by
  conv_lhs => rw [← vec2_eta v]
  exact norm_vec2 (v 0) (v 1)

/-- Construct an integer vector $(p, q) \in \mathbb{Z}^2$ indexed by `Fin 2`. -/
def intVec2 (p q : ℤ) : Fin 2 → ℤ := fun i ↦ if i = 0 then p else q
/-- Definitional equality unfolding `intVec2`. -/
theorem intVec2_def (p q : ℤ) : intVec2 p q = fun i ↦ if i = 0 then p else q := by rfl
/-- First coordinate of `intVec2 p q`. -/
@[simp] theorem intVec2_zero (p q : ℤ) : intVec2 p q 0 = p := by rfl
/-- Second coordinate of `intVec2 p q`. -/
@[simp] theorem intVec2_one (p q : ℤ) : intVec2 p q 1 = q := by rfl
/-- Vanishing characterization for `intVec2 p q`. -/
@[simp] theorem intVec2_eq_zero_iff {p q : ℤ} : intVec2 p q = 0 ↔ p = 0 ∧ q = 0 :=
  ⟨fun h ↦ ⟨congr_fun h 0, congr_fun h 1⟩, fun ⟨hp, hq⟩ ↦ by ext i; fin_cases i <;> simp [hp, hq]⟩
/-- Coordinatewise cast of `intVec2 p q` to `ℝ` equals `vec2 (p : ℝ) (q : ℝ)`. -/
theorem cast_intVec2 (p q : ℤ) : (fun i ↦ (intVec2 p q i : ℝ)) = vec2 (p : ℝ) (q : ℝ) := by
  ext i; fin_cases i <;> rfl

/-- The symplectic wedge product $a \wedge b = a_0 b_1 - a_1 b_0$ on $\mathbb{R}^2$. -/
def wedge2 (a b : Fin 2 → ℝ) : ℝ := a 0 * b 1 - a 1 * b 0
/-- Definitional equality unfolding `wedge2`. -/
theorem wedge2_def (a b : Fin 2 → ℝ) : wedge2 a b = a 0 * b 1 - a 1 * b 0 := by rfl
/-- Self-wedge vanishes. -/
@[simp] theorem wedge2_self (a : Fin 2 → ℝ) : wedge2 a a = 0 := by simp [wedge2, mul_comm]
/-- Antisymmetry of `wedge2`. -/
theorem wedge2_antisymm (a b : Fin 2 → ℝ) : wedge2 a b = -wedge2 b a := by simp only [wedge2]; ring
/-- Evaluation of `wedge2` on `vec2` vectors. -/
theorem wedge2_vec2 (x₁ y₁ x₂ y₂ : ℝ) : wedge2 (vec2 x₁ y₁) (vec2 x₂ y₂) = x₁ * y₂ - y₁ * x₂ := by
  rfl
/-- Left additivity of `wedge2`. -/
theorem wedge2_add_left (a₁ a₂ b : Fin 2 → ℝ) :
    wedge2 (a₁ + a₂) b = wedge2 a₁ b + wedge2 a₂ b := by simp only [wedge2, Pi.add_apply]; ring
/-- Right additivity of `wedge2`. -/
theorem wedge2_add_right (a b₁ b₂ : Fin 2 → ℝ) :
    wedge2 a (b₁ + b₂) = wedge2 a b₁ + wedge2 a b₂ := by simp only [wedge2, Pi.add_apply]; ring
/-- Left scalar linearity of `wedge2`. -/
theorem wedge2_smul_left (c : ℝ) (a b : Fin 2 → ℝ) : wedge2 (c • a) b = c * wedge2 a b := by
  simp only [wedge2, Pi.smul_apply, smul_eq_mul]; ring
/-- Right scalar linearity of `wedge2`. -/
theorem wedge2_smul_right (c : ℝ) (a b : Fin 2 → ℝ) : wedge2 a (c • b) = c * wedge2 a b := by
  simp only [wedge2, Pi.smul_apply, smul_eq_mul]; ring
/-- Invariance of `wedge2` under the action of $\mathrm{SL}_2(\mathbb{R})$. -/
theorem wedge2_mulVec_sl2 (g : SL(2, ℝ)) (a b : Fin 2 → ℝ) :
    wedge2 (g.1.mulVec a) (g.1.mulVec b) = wedge2 a b := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2
  simp only [wedge2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (a 0 * b 1 - a 1 * b 0) * hdet
/-- Sup-norm upper bound $|a \wedge b| \le 2 \|a\|_\infty \|b\|_\infty$. -/
theorem abs_wedge2_le (a b : Fin 2 → ℝ) : |wedge2 a b| ≤ 2 * ‖a‖ * ‖b‖ := by
  have ha0 : |a 0| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm a 0
  have ha1 : |a 1| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm a 1
  have hb0 : |b 0| ≤ ‖b‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm b 0
  have hb1 : |b 1| ≤ ‖b‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm b 1
  calc |wedge2 a b| = |a 0 * b 1 - a 1 * b 0| := rfl
    _ ≤ |a 0 * b 1| + |a 1 * b 0| := abs_sub _ _
    _ = |a 0| * |b 1| + |a 1| * |b 0| := by rw [abs_mul, abs_mul]
    _ ≤ ‖a‖ * ‖b‖ + ‖a‖ * ‖b‖ := by
        nlinarith [abs_nonneg (a 0), abs_nonneg (a 1), abs_nonneg (b 0), abs_nonneg (b 1)]
    _ = 2 * ‖a‖ * ‖b‖ := by ring
/-- Two non-collinear integer vectors in $\mathbb{Z}^2$ have wedge product of magnitude $\ge 1$. -/
theorem one_le_abs_wedge2_intVec2 {z₁ z₂ : Fin 2 → ℤ}
    (h : wedge2 (fun i ↦ (z₁ i : ℝ)) (fun i ↦ (z₂ i : ℝ)) ≠ 0) :
    (1 : ℝ) ≤ |wedge2 (fun i ↦ (z₁ i : ℝ)) (fun i ↦ (z₂ i : ℝ))| := by
  let k : ℤ := z₁ 0 * z₂ 1 - z₁ 1 * z₂ 0
  have hcast : wedge2 (fun i ↦ (z₁ i : ℝ)) (fun i ↦ (z₂ i : ℝ)) = (k : ℝ) := by simp [wedge2, k]
  rw [hcast] at h ⊢
  exact_mod_cast Int.one_le_abs (show k ≠ 0 from fun hk ↦ h (by simp [hk]))
/-- Cramer-rule expansion in a unimodular basis $(v, w)$ with $v \wedge w = 1$. -/
theorem eq_wedge2_smul_add {v w : Fin 2 → ℝ} (hvw : wedge2 v w = 1) (u : Fin 2 → ℝ) :
    u = wedge2 u w • v + wedge2 v u • w := by
  have hvw' : v 0 * w 1 - v 1 * w 0 = 1 := hvw
  ext i; fin_cases i
  · change u 0 = wedge2 u w * v 0 + wedge2 v u * w 0; simp only [wedge2]
    linear_combination -u 0 * hvw'
  · change u 1 = wedge2 u w * v 1 + wedge2 v u * w 1; simp only [wedge2]
    linear_combination -u 1 * hvw'

end Vec2AndWedge

/-! ### $\mathrm{SL}_2$ Matrix Action Helpers, Diagonal Flow, and Horocycle Subgroup -/

section SL2Flows

/-- Matrix-vector associativity for products in $\mathrm{SL}_2(\mathbb{R})$. -/
theorem sl2_mulVec_mul (g h : SL(2, ℝ)) (v : Fin 2 → ℝ) :
    (g * h).1.mulVec v = g.1.mulVec (h.1.mulVec v) := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]
/-- Left-inverse cancellation for $\mathrm{SL}_2(\mathbb{R})$ matrix-vector multiplication. -/
theorem sl2_inv_mulVec (g : SL(2, ℝ)) (v : Fin 2 → ℝ) : g⁻¹.1.mulVec (g.1.mulVec v) = v := by
  rw [← sl2_mulVec_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
/-- Right-inverse cancellation for $\mathrm{SL}_2(\mathbb{R})$ matrix-vector multiplication. -/
theorem sl2_mulVec_inv (g : SL(2, ℝ)) (v : Fin 2 → ℝ) : g.1.mulVec (g⁻¹.1.mulVec v) = v := by
  rw [← sl2_mulVec_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

private lemma sl2_int_mulVec_cast (γ : SL(2, ℤ)) (z : Fin 2 → ℤ) :
    (fun i ↦ ((γ.1.mulVec z i : ℤ) : ℝ)) =
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1.mulVec (fun i ↦ (z i : ℝ)) := by
  ext i; simp [Matrix.mulVec, dotProduct]

private lemma sl2_int_neg_mulVec_cast (γ : SL(2, ℤ)) (m : Fin 2 → ℤ) :
    (fun i ↦ (((-(γ.1.mulVec m)) i : ℤ) : ℝ)) =
      -((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1.mulVec (fun i ↦ (m i : ℝ))) := by
  ext i; simpa using congrArg Neg.neg (congr_fun (sl2_int_mulVec_cast γ m) i)

/-- The diagonal flow matrix $g_t = \mathrm{diag}(e^t, e^{-t}) \in \mathrm{SL}_2(\mathbb{R})$. -/
noncomputable def diagFlow (t : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then Real.exp t else if i = 1 ∧ j = 1 then Real.exp (-t) else 0,
    by rw [Matrix.det_fin_two]; simp [← Real.exp_add]⟩
/-- $(0, 0)$ entry of `diagFlow t`. -/
@[simp] theorem diagFlow_apply_zero_zero (t : ℝ) : (diagFlow t).1 0 0 = Real.exp t := by rfl
/-- $(0, 1)$ entry of `diagFlow t`. -/
@[simp] theorem diagFlow_apply_zero_one (t : ℝ) : (diagFlow t).1 0 1 = 0 := by rfl
/-- $(1, 0)$ entry of `diagFlow t`. -/
@[simp] theorem diagFlow_apply_one_zero (t : ℝ) : (diagFlow t).1 1 0 = 0 := by rfl
/-- $(1, 1)$ entry of `diagFlow t`. -/
@[simp] theorem diagFlow_apply_one_one (t : ℝ) : (diagFlow t).1 1 1 = Real.exp (-t) := by rfl
/-- At $t = 0$, $g_0 = I$. -/
@[simp] theorem diagFlow_zero : diagFlow 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp
/-- One-parameter group law $g_{t + s} = g_t g_s$. -/
theorem diagFlow_add (t s : ℝ) : diagFlow (t + s) = diagFlow t * diagFlow s := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add, neg_add_rev, add_comm]
/-- Inverse law $g_{-t} = g_t^{-1}$. -/
theorem diagFlow_neg (t : ℝ) : diagFlow (-t) = (diagFlow t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← diagFlow_add, neg_add_cancel, diagFlow_zero])

/-- The unipotent horocycle matrix
$u_x = \begin{pmatrix} 1 & -x \\ 0 & 1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{R})$. -/
def horocycle (x : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then -x
    else if i = 1 ∧ j = 1 then 1 else 0, by rw [Matrix.det_fin_two]; simp⟩
/-- $(0, 0)$ entry of `horocycle x`. -/
@[simp] theorem horocycle_apply_zero_zero (x : ℝ) : (horocycle x).1 0 0 = 1 := by rfl
/-- $(0, 1)$ entry of `horocycle x`. -/
@[simp] theorem horocycle_apply_zero_one (x : ℝ) : (horocycle x).1 0 1 = -x := by rfl
/-- $(1, 0)$ entry of `horocycle x`. -/
@[simp] theorem horocycle_apply_one_zero (x : ℝ) : (horocycle x).1 1 0 = 0 := by rfl
/-- $(1, 1)$ entry of `horocycle x`. -/
@[simp] theorem horocycle_apply_one_one (x : ℝ) : (horocycle x).1 1 1 = 1 := by rfl
/-- At $x = 0$, $u_0 = I$. -/
@[simp] theorem horocycle_zero : horocycle 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Additive horocycle group law $u_{x + y} = u_x u_y$. -/
theorem horocycle_add (x y : ℝ) : horocycle (x + y) = horocycle x * horocycle y := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, neg_add_rev, add_comm]
/-- Inverse horocycle law $u_{-x} = u_x^{-1}$. -/
theorem horocycle_neg (x : ℝ) : horocycle (-x) = (horocycle x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← horocycle_add, neg_add_cancel, horocycle_zero])
/-- Conjugation relation $g_t u_x = u_{e^{2t} x} g_t$. -/
theorem diagFlow_mul_horocycle (t x : ℝ) :
    diagFlow t * horocycle x = horocycle (Real.exp (2 * t) * x) * diagFlow t := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two, diagFlow_apply_zero_zero, diagFlow_apply_zero_one,
      diagFlow_apply_one_one, horocycle_apply_zero_zero, horocycle_apply_zero_one,
      horocycle_apply_one_one, mul_neg, neg_mul, mul_zero, zero_mul, add_zero, zero_add]
    rw [neg_inj, mul_right_comm, ← Real.exp_add]
    congr 2; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
/-- Two-step game transition identity $g_{t + s} u_{x_0 + e^{-2t} z} = g_s u_z (g_t u_{x_0})$. -/
theorem game_transition_matrix (t s x₀ z : ℝ) :
    diagFlow (t + s) * horocycle (x₀ + Real.exp (-2 * t) * z) =
      diagFlow s * horocycle z * (diagFlow t * horocycle x₀) := by
  have hexp : Real.exp (2 * t) * (Real.exp (-2 * t) * z) = z := by
    rw [← mul_assoc, ← Real.exp_add, show 2 * t + -2 * t = 0 by ring, Real.exp_zero, one_mul]
  calc diagFlow (t + s) * horocycle (x₀ + Real.exp (-2 * t) * z)
      = diagFlow (s + t) * horocycle (Real.exp (-2 * t) * z + x₀) := by ring_nf
    _ = (diagFlow s * diagFlow t) * (horocycle (Real.exp (-2 * t) * z) * horocycle x₀) := by
        rw [diagFlow_add, horocycle_add]
    _ = diagFlow s * (diagFlow t * horocycle (Real.exp (-2 * t) * z)) * horocycle x₀ := by
        simp only [mul_assoc]
    _ = diagFlow s * (horocycle (Real.exp (2 * t) * (Real.exp (-2 * t) * z)) * diagFlow t) *
          horocycle x₀ := by rw [diagFlow_mul_horocycle]
    _ = diagFlow s * horocycle z * (diagFlow t * horocycle x₀) := by
        rw [hexp]; simp only [mul_assoc]
/-- Action of `diagFlow t` on a vector in $\mathbb{R}^2$. -/
theorem diagFlow_mulVec (t : ℝ) (v : Fin 2 → ℝ) :
    (diagFlow t).1.mulVec v = vec2 (Real.exp t * v 0) (Real.exp (-t) * v 1) := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- Action of `horocycle x` on a vector in $\mathbb{R}^2$. -/
theorem horocycle_mulVec (x : ℝ) (v : Fin 2 → ℝ) :
    (horocycle x).1.mulVec v = vec2 (v 0 - x * v 1) (v 1) := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

end SL2Flows

/-! ### Space of Unimodular Lattices $X$ and Unimodular Grids $Y$ -/

section LatticesAndGrids

/-- The homogeneous space $X = \mathrm{SL}_2(\mathbb{R}) / \mathrm{SL}_2(\mathbb{Z})$. -/
abbrev UnimodularLattice2 : Type := SL(2, ℝ) ⧸ Dynamics.specialLinearIntSubgroup 2

/-- Membership $v \in \Lambda$ of $v \in \mathbb{R}^2$ in a unimodular lattice $\Lambda \in X$. -/
def memLattice (Λ : UnimodularLattice2) (v : Fin 2 → ℝ) : Prop :=
  Quotient.liftOn' Λ
    (fun g : SL(2, ℝ) ↦ ∃ z : Fin 2 → ℤ, g.1.mulVec (fun i ↦ (z i : ℝ)) = v)
    fun a b hab ↦ by
      obtain ⟨γ, hγ⟩ :=
        (Dynamics.mem_specialLinearIntSubgroup_iff _).mp (QuotientGroup.leftRel_apply.mp hab)
      have hb : b = a * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ := by
        rw [hγ, mul_inv_cancel_left]
      subst hb; apply propext
      refine ⟨fun ⟨z, hz⟩ ↦ ⟨γ⁻¹.1.mulVec z, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨γ.1.mulVec z, ?_⟩⟩
      · rw [sl2_int_mulVec_cast, sl2_mulVec_mul, map_inv, sl2_mulVec_inv, hz]
      · rw [sl2_int_mulVec_cast, ← sl2_mulVec_mul, hz]
/-- Membership in a coset lattice `QuotientGroup.mk g` unfolds to $v \in g \mathbb{Z}^2$. -/
@[simp] theorem memLattice_mk (g : SL(2, ℝ)) (v : Fin 2 → ℝ) :
    memLattice (QuotientGroup.mk g) v ↔ ∃ z : Fin 2 → ℤ, g.1.mulVec (fun i ↦ (z i : ℝ)) = v := by
  rfl
/-- Representative-based characterization unfolding `memLattice`. -/
theorem memLattice_def (Λ : UnimodularLattice2) (v : Fin 2 → ℝ) :
    memLattice Λ v ↔
      ∃ (g : SL(2, ℝ)) (z : Fin 2 → ℤ),
        QuotientGroup.mk g = Λ ∧ g.1.mulVec (fun i ↦ (z i : ℝ)) = v := by
  induction Λ using QuotientGroup.induction_on with | H g =>
  rw [memLattice_mk]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨g, z, rfl, hz⟩, fun ⟨g', z, hg', hz⟩ ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := (Dynamics.mem_specialLinearIntSubgroup_iff _).mp (QuotientGroup.eq.mp hg'.symm)
  have hg'_eq : g' = g * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ := by
    rw [hγ, mul_inv_cancel_left]
  exact ⟨γ.1.mulVec z, by rw [sl2_int_mulVec_cast, ← sl2_mulVec_mul, ← hg'_eq, hz]⟩
/-- Bridge between `memLattice` and `Dynamics.unimodularLatticeOfCoset`. -/
theorem memLattice_iff_mem_unimodularLatticeOfCoset (Λ : UnimodularLattice2) (v : Fin 2 → ℝ) :
    memLattice Λ v ↔ WithLp.toLp 2 v ∈ Dynamics.unimodularLatticeOfCoset Λ := by
  induction Λ using QuotientGroup.induction_on with | H g =>
  rw [memLattice_mk, Dynamics.unimodularLatticeOfCoset_mk,
    Dynamics.mem_unimodularLatticeOfMatrix_iff]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, congrArg (WithLp.toLp 2) hz⟩,
    fun ⟨z, hz⟩ ↦ ⟨z, congrArg WithLp.ofLp hz⟩⟩
/-- Equivariance of lattice membership under left action by $h \in \mathrm{SL}_2(\mathbb{R})$. -/
theorem memLattice_smul_iff (h : SL(2, ℝ)) (Λ : UnimodularLattice2) (v : Fin 2 → ℝ) :
    memLattice (h • Λ) (h.1.mulVec v) ↔ memLattice Λ v := by
  induction Λ using QuotientGroup.induction_on with | H g =>
  change memLattice (QuotientGroup.mk (h * g)) (h.1.mulVec v) ↔ memLattice (QuotientGroup.mk g) v
  simp only [memLattice_mk, sl2_mulVec_mul]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, by simpa only [sl2_inv_mulVec] using congrArg h⁻¹.1.mulVec hz⟩,
    fun ⟨z, hz⟩ ↦ ⟨z, by rw [hz]⟩⟩
/-- Inverse lattice membership under `h • Λ`: $v \in h \Lambda \iff h^{-1} v \in \Lambda$. -/
theorem memLattice_smul_iff_inv (h : SL(2, ℝ)) (Λ : UnimodularLattice2) (v : Fin 2 → ℝ) :
    memLattice (h • Λ) v ↔ memLattice Λ (h⁻¹.1.mulVec v) := by
  conv_lhs => rw [← sl2_mulVec_inv h v]
  exact memLattice_smul_iff h Λ (h⁻¹.1.mulVec v)
/-- Every unimodular lattice contains $0$. -/
theorem memLattice_zero (Λ : UnimodularLattice2) : memLattice Λ 0 := by
  induction Λ using QuotientGroup.induction_on with | H g =>
  exact ⟨0, by ext i; simp [Matrix.mulVec]⟩
/-- Unimodular lattices are closed under addition. -/
theorem memLattice_add {Λ : UnimodularLattice2} {u v : Fin 2 → ℝ}
    (hu : memLattice Λ u) (hv : memLattice Λ v) : memLattice Λ (u + v) := by
  induction Λ using QuotientGroup.induction_on with | H g =>
  obtain ⟨z₁, rfl⟩ := hu; obtain ⟨z₂, rfl⟩ := hv
  exact ⟨z₁ + z₂, by rw [← Matrix.mulVec_add]; congr 1; ext i; simp⟩
/-- Unimodular lattices are closed under subtraction. -/
theorem memLattice_sub {Λ : UnimodularLattice2} {u v : Fin 2 → ℝ}
    (hu : memLattice Λ u) (hv : memLattice Λ v) : memLattice Λ (u - v) := by
  induction Λ using QuotientGroup.induction_on with | H g =>
  obtain ⟨z₁, rfl⟩ := hu; obtain ⟨z₂, rfl⟩ := hv
  exact ⟨z₁ - z₂, by rw [← Matrix.mulVec_sub]; congr 1; ext i; simp⟩
/-- Unimodular lattices are closed under integer scalar multiplication. -/
theorem memLattice_zsmul {Λ : UnimodularLattice2} {v : Fin 2 → ℝ} (m : ℤ)
    (hv : memLattice Λ v) : memLattice Λ ((m : ℝ) • v) := by
  induction Λ using QuotientGroup.induction_on with | H g =>
  obtain ⟨z, rfl⟩ := hv
  exact ⟨m • z, by rw [← Matrix.mulVec_smul]; congr 1; ext i; simp [smul_eq_mul]⟩

/-- The homogeneous lattice $\Lambda_x = u_x \mathbb{Z}^2 \in X$ attached to $x \in \mathbb{R}$. -/
def homLattice (x : ℝ) : UnimodularLattice2 := QuotientGroup.mk (horocycle x)
/-- Definitional equality unfolding `homLattice`. -/
theorem homLattice_def (x : ℝ) : homLattice x = QuotientGroup.mk (horocycle x) := by rfl
/-- Horocycle shift of a homogeneous lattice: $u_y \Lambda_x = \Lambda_{x + y}$. -/
theorem horocycle_smul_homLattice (y x : ℝ) : horocycle y • homLattice x = homLattice (x + y) := by
  change QuotientGroup.mk (horocycle y * horocycle x) = QuotientGroup.mk (horocycle (x + y))
  rw [← horocycle_add, add_comm]
/-- Membership in $\Lambda_x = u_x \mathbb{Z}^2$: points have the form $(p - qx, q)$. -/
theorem memLattice_homLattice_iff (x : ℝ) (v : Fin 2 → ℝ) :
    memLattice (homLattice x) v ↔ ∃ p q : ℤ, vec2 ((p : ℝ) - (q : ℝ) * x) (q : ℝ) = v := by
  rw [homLattice, memLattice_mk]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z 0, z 1, ?_⟩, fun ⟨p, q, hpq⟩ ↦ ⟨intVec2 p q, ?_⟩⟩
  · simpa [horocycle_mulVec, mul_comm x] using hz
  · simpa [cast_intVec2, horocycle_mulVec, mul_comm x] using hpq

/-- Right-$\mathrm{SL}_2(\mathbb{Z}) \ltimes \mathbb{Z}^2$ equivalence relation defining unimodular
grids $g(\mathbb{Z}^2 + w)$. -/
def gridRel (p₁ p₂ : SL(2, ℝ) × (Fin 2 → ℝ)) : Prop :=
  ∃ (γ : SL(2, ℤ)) (m : Fin 2 → ℤ),
    p₂.1 = p₁.1 * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ ∧
    p₁.2 = (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1.mulVec p₂.2 +
      fun i ↦ (m i : ℝ)

private theorem gridRel_refl (p : SL(2, ℝ) × (Fin 2 → ℝ)) : gridRel p p :=
  ⟨1, 0, by simp, by
    rw [map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]; ext i; simp⟩

private theorem gridRel_symm {p₁ p₂ : SL(2, ℝ) × (Fin 2 → ℝ)} (h : gridRel p₁ p₂) :
    gridRel p₂ p₁ := by
  obtain ⟨γ, m, hg, hw⟩ := h
  refine ⟨γ⁻¹, -(γ⁻¹.1.mulVec m), ?_, ?_⟩
  · rw [hg, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  · rw [hw, Matrix.mulVec_add, sl2_int_neg_mulVec_cast, map_inv, sl2_inv_mulVec,
      add_neg_cancel_right]

private theorem gridRel_trans {p₁ p₂ p₃ : SL(2, ℝ) × (Fin 2 → ℝ)}
    (h₁₂ : gridRel p₁ p₂) (h₂₃ : gridRel p₂ p₃) : gridRel p₁ p₃ := by
  obtain ⟨γ₁, m₁, hg₁, hw₁⟩ := h₁₂; obtain ⟨γ₂, m₂, hg₂, hw₂⟩ := h₂₃
  refine ⟨γ₁ * γ₂, γ₁.1.mulVec m₂ + m₁, by rw [hg₂, hg₁, mul_assoc, map_mul], ?_⟩
  have hcast : (fun i ↦ (((γ₁.1.mulVec m₂ + m₁) i : ℤ) : ℝ)) =
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ₁).1.mulVec (fun i ↦ (m₂ i : ℝ)) +
        fun i ↦ (m₁ i : ℝ) := by
    ext i; simpa using congrArg (· + (m₁ i : ℝ)) (congr_fun (sl2_int_mulVec_cast γ₁ m₂) i)
  rw [hw₁, hw₂, Matrix.mulVec_add, map_mul, sl2_mulVec_mul, hcast, add_assoc]

/-- Setoid on $\mathrm{SL}_2(\mathbb{R}) \times \mathbb{R}^2$ defining the grid space $Y$. -/
@[expose] def gridSetoid : Setoid (SL(2, ℝ) × (Fin 2 → ℝ)) where
  r := gridRel
  iseqv := by exact ⟨gridRel_refl, gridRel_symm, gridRel_trans⟩
/-- The space $Y = \{\Lambda + r : \Lambda \in X,\ r \in \mathbb{R}^2 / \Lambda\}$ of unimodular
grids in $\mathbb{R}^2$. -/
abbrev UnimodularGrid : Type := Quotient gridSetoid
/-- Representative constructor $\llbracket(g, w)\rrbracket \in Y$. -/
def mkGrid (g : SL(2, ℝ)) (w : Fin 2 → ℝ) : UnimodularGrid := Quotient.mk'' (g, w)
/-- Definitional equality unfolding `mkGrid`. -/
theorem mkGrid_def (g : SL(2, ℝ)) (w : Fin 2 → ℝ) : mkGrid g w = Quotient.mk'' (g, w) := by rfl
/-- Induction principle on `UnimodularGrid` via `mkGrid`. -/
@[elab_as_elim]
theorem UnimodularGrid.induction_on {motive : UnimodularGrid → Prop} (H : UnimodularGrid)
    (h : ∀ g w, motive (mkGrid g w)) : motive H :=
  Quotient.inductionOn' H fun p ↦ h p.1 p.2
/-- Natural projection $\pi : Y \to X$, $\pi(\Lambda + r) = \Lambda$. -/
def gridProj : UnimodularGrid → UnimodularLattice2 :=
  Quotient.lift (fun p ↦ QuotientGroup.mk p.1) fun p₁ p₂ ⟨γ, _, hg, _⟩ ↦ by
    rw [hg, QuotientGroup.eq, inv_mul_cancel_left]
    exact (Dynamics.mem_specialLinearIntSubgroup_iff _).mpr ⟨γ, rfl⟩
/-- Evaluation of `gridProj` on a representative `mkGrid g w`. -/
@[simp] theorem gridProj_mk (g : SL(2, ℝ)) (w : Fin 2 → ℝ) :
    gridProj (mkGrid g w) = QuotientGroup.mk g := by rfl
/-- Left action of $\mathrm{SL}_2(\mathbb{R})$ on unimodular grids $Y$. -/
instance instSMulSL2UnimodularGrid : SMul SL(2, ℝ) UnimodularGrid where
  smul h H := Quotient.liftOn' H (fun p ↦ Quotient.mk'' (h * p.1, p.2)) fun _ _ hab ↦ by
    obtain ⟨γ, m, hg, hw⟩ := hab
    exact Quotient.sound' ⟨γ, m, by rw [hg, mul_assoc], hw⟩
/-- Action of `SL(2, ℝ)` on a representative `mkGrid g w`. -/
@[simp] theorem smul_mkGrid (h g : SL(2, ℝ)) (w : Fin 2 → ℝ) :
    h • mkGrid g w = mkGrid (h * g) w := by rfl
/-- Multiplicative action instance for $\mathrm{SL}_2(\mathbb{R})$ on `UnimodularGrid`. -/
instance instMulActionSL2UnimodularGrid : MulAction SL(2, ℝ) UnimodularGrid where
  one_smul H := by
    induction H using UnimodularGrid.induction_on with | h g w => rw [smul_mkGrid, one_mul]
  mul_smul g₁ g₂ H := by
    induction H using UnimodularGrid.induction_on with | h g w =>
    simp only [smul_mkGrid, mul_assoc]
/-- The projection $\pi : Y \to X$ is $\mathrm{SL}_2(\mathbb{R})$-equivariant. -/
theorem gridProj_smul (h : SL(2, ℝ)) (H : UnimodularGrid) :
    gridProj (h • H) = h • gridProj H := by
  induction H using UnimodularGrid.induction_on with | h g w => rfl

/-- Membership $v \in H$ of a vector $v \in \mathbb{R}^2$ in a unimodular grid $H \in Y$. -/
def memGrid (H : UnimodularGrid) (v : Fin 2 → ℝ) : Prop :=
  Quotient.liftOn' H
    (fun p : SL(2, ℝ) × (Fin 2 → ℝ) ↦
      ∃ z : Fin 2 → ℤ, p.1.1.mulVec ((fun i ↦ (z i : ℝ)) + p.2) = v)
    fun p₁ p₂ ⟨γ, m, hg, hw⟩ ↦ by
      apply propext
      refine ⟨fun ⟨z, hz⟩ ↦ ⟨γ⁻¹.1.mulVec (z + m), ?_⟩, fun ⟨z', hz'⟩ ↦ ⟨γ.1.mulVec z' - m, ?_⟩⟩
      · have hcast : (fun i ↦ ((γ⁻¹.1.mulVec (z + m) i : ℤ) : ℝ)) =
            (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ⁻¹).1.mulVec
              ((fun i ↦ (z i : ℝ)) + fun i ↦ (m i : ℝ)) := by
          rw [sl2_int_mulVec_cast]; congr 1; ext i; simp
        rw [hg, sl2_mulVec_mul, Matrix.mulVec_add, hcast, map_inv, sl2_mulVec_inv, add_assoc,
          add_comm (fun i ↦ (m i : ℝ)), ← add_assoc, add_assoc (fun i ↦ (z i : ℝ)), ← hw, hz]
      · have hcast : (fun i ↦ (((γ.1.mulVec z' - m) i : ℤ) : ℝ)) =
            (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1.mulVec (fun i ↦ (z' i : ℝ)) -
              fun i ↦ (m i : ℝ) := by
          ext i; simpa using congrArg (· - (m i : ℝ)) (congr_fun (sl2_int_mulVec_cast γ z') i)
        rw [hcast, hw, sub_add_add_cancel, ← Matrix.mulVec_add, ← sl2_mulVec_mul, ← hg, hz']
/-- Membership in a representative grid `mkGrid g w` unfolds to $v \in g(\mathbb{Z}^2 + w)$. -/
@[simp] theorem memGrid_mk (g : SL(2, ℝ)) (w v : Fin 2 → ℝ) :
    memGrid (mkGrid g w) v ↔ ∃ z : Fin 2 → ℤ, g.1.mulVec ((fun i ↦ (z i : ℝ)) + w) = v := by rfl
/-- Representative-based characterization unfolding `memGrid`. -/
theorem memGrid_def (H : UnimodularGrid) (v : Fin 2 → ℝ) :
    memGrid H v ↔
      ∃ (g : SL(2, ℝ)) (w : Fin 2 → ℝ) (z : Fin 2 → ℤ),
        mkGrid g w = H ∧ g.1.mulVec ((fun i ↦ (z i : ℝ)) + w) = v := by
  induction H using UnimodularGrid.induction_on with | h g₀ w₀ =>
  rw [memGrid_mk]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨g₀, w₀, z, rfl, hz⟩, fun ⟨g, w, z, hgw, hz⟩ ↦ ?_⟩
  obtain ⟨γ, m, hg, hw⟩ := Quotient.exact' hgw
  change g₀ = g * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ at hg
  change w = (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1.mulVec w₀ +
    fun i ↦ (m i : ℝ) at hw
  refine ⟨γ⁻¹.1.mulVec (z + m), ?_⟩
  have hcast : (fun i ↦ ((γ⁻¹.1.mulVec (z + m) i : ℤ) : ℝ)) =
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ⁻¹).1.mulVec
        ((fun i ↦ (z i : ℝ)) + fun i ↦ (m i : ℝ)) := by
    rw [sl2_int_mulVec_cast]; congr 1; ext i; simp
  rw [hg, sl2_mulVec_mul, Matrix.mulVec_add, hcast, map_inv, sl2_mulVec_inv, add_assoc,
    add_comm (fun i ↦ (m i : ℝ)), ← add_assoc, add_assoc (fun i ↦ (z i : ℝ)), ← hw, hz]
/-- Equivariance of grid membership under $\mathrm{SL}_2(\mathbb{R})$:
$h v \in h H \iff v \in H$. -/
theorem memGrid_smul_iff (h : SL(2, ℝ)) (H : UnimodularGrid) (v : Fin 2 → ℝ) :
    memGrid (h • H) (h.1.mulVec v) ↔ memGrid H v := by
  induction H using UnimodularGrid.induction_on with | h g w =>
  rw [smul_mkGrid, memGrid_mk, memGrid_mk]
  simp only [sl2_mulVec_mul]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, by simpa only [sl2_inv_mulVec] using congrArg h⁻¹.1.mulVec hz⟩,
    fun ⟨z, hz⟩ ↦ ⟨z, by rw [hz]⟩⟩
/-- Inverse form of grid membership under `h • H`: $v \in h H \iff h^{-1} v \in H$. -/
theorem memGrid_smul_iff_inv (h : SL(2, ℝ)) (H : UnimodularGrid) (v : Fin 2 → ℝ) :
    memGrid (h • H) v ↔ memGrid H (h⁻¹.1.mulVec v) := by
  conv_lhs => rw [← sl2_mulVec_inv h v]
  exact memGrid_smul_iff h H (h⁻¹.1.mulVec v)
/-- The difference of any two points in a grid $H$ belongs to its underlying lattice $\pi(H)$. -/
theorem sub_memLattice_of_memGrid {H : UnimodularGrid} {v₁ v₂ : Fin 2 → ℝ}
    (hv₁ : memGrid H v₁) (hv₂ : memGrid H v₂) : memLattice (gridProj H) (v₁ - v₂) := by
  induction H using UnimodularGrid.induction_on with | h g w =>
  rw [memGrid_mk] at hv₁ hv₂; obtain ⟨z₁, rfl⟩ := hv₁; obtain ⟨z₂, rfl⟩ := hv₂
  rw [gridProj_mk, memLattice_mk]
  exact ⟨z₁ - z₂, by rw [← Matrix.mulVec_sub]; congr 1; ext i; simp⟩
/-- Translating a point of $H$ by a vector of $\pi(H)$ remains in $H$. -/
theorem add_memGrid_of_memLattice {H : UnimodularGrid} {u v : Fin 2 → ℝ}
    (hu : memLattice (gridProj H) u) (hv : memGrid H v) : memGrid H (u + v) := by
  induction H using UnimodularGrid.induction_on with | h g w =>
  rw [gridProj_mk, memLattice_mk] at hu; rw [memGrid_mk] at hv ⊢
  obtain ⟨z₁, rfl⟩ := hu; obtain ⟨z₂, rfl⟩ := hv
  exact ⟨z₁ + z₂, by rw [← Matrix.mulVec_add]; congr 1; ext i; simp [add_assoc]⟩
/-- Every unimodular grid is nonempty. -/
theorem memGrid_nonempty (H : UnimodularGrid) : ∃ v, memGrid H v := by
  induction H using UnimodularGrid.induction_on with | h g w =>
  exact ⟨g.1.mulVec w, 0, by congr 1; ext i; simp⟩

/-- The inhomogeneous grid $\Lambda_x^\gamma = u_x(\mathbb{Z}^2 + (\gamma, 0)) \in Y$. -/
def inhomGrid (x γ : ℝ) : UnimodularGrid := mkGrid (horocycle x) (vec2 γ 0)
/-- Definitional equality unfolding `inhomGrid`. -/
theorem inhomGrid_def (x γ : ℝ) : inhomGrid x γ = mkGrid (horocycle x) (vec2 γ 0) := by rfl
/-- The homogeneous part of $\Lambda_x^\gamma$ is $\Lambda_x$. -/
theorem gridProj_inhomGrid (x γ : ℝ) : gridProj (inhomGrid x γ) = homLattice x := by rfl
/-- Horocycle shift of an inhomogeneous grid: $u_y \Lambda_x^\gamma = \Lambda_{x + y}^\gamma$. -/
theorem horocycle_smul_inhomGrid (y x γ : ℝ) :
    horocycle y • inhomGrid x γ = inhomGrid (x + y) γ := by
  rw [inhomGrid_def, inhomGrid_def, smul_mkGrid, ← horocycle_add, add_comm]
/-- Membership in $\Lambda_x^\gamma$: points have the form $(p + \gamma - qx, q)$. -/
theorem memGrid_inhomGrid_iff (x γ : ℝ) (v : Fin 2 → ℝ) :
    memGrid (inhomGrid x γ) v ↔ ∃ p q : ℤ, vec2 ((p : ℝ) + γ - (q : ℝ) * x) (q : ℝ) = v := by
  rw [inhomGrid_def, memGrid_mk]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z 0, z 1, ?_⟩, fun ⟨p, q, hpq⟩ ↦ ⟨intVec2 p q, ?_⟩⟩
  · have hsum : (fun i ↦ (z i : ℝ)) + vec2 γ 0 = vec2 ((z 0 : ℝ) + γ) (z 1 : ℝ) := by
      ext i; fin_cases i <;> simp
    rw [hsum, horocycle_mulVec] at hz; simpa [mul_comm x] using hz
  · have hsum : (fun i ↦ (intVec2 p q i : ℝ)) + vec2 γ 0 = vec2 ((p : ℝ) + γ) (q : ℝ) := by
      ext i; fin_cases i <;> simp
    rw [hsum, horocycle_mulVec]; simpa [mul_comm x] using hpq
/-- Integer-shift invariance $\Lambda_x^{\gamma + m} = \Lambda_x^\gamma$ for $m \in \mathbb{Z}$. -/
theorem inhomGrid_add_intCast (x γ : ℝ) (m : ℤ) : inhomGrid x (γ + (m : ℝ)) = inhomGrid x γ := by
  apply Quotient.sound'
  refine ⟨1, intVec2 m 0, by simp, ?_⟩
  rw [map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  ext i; fin_cases i <;> simp
/-- The inhomogeneous unimodular grid $\Lambda_x^\gamma \in Y$ indexed by `UnitAddCircle`. -/
def inhomGridCircle (x : ℝ) (γ : UnitAddCircle) : UnimodularGrid :=
  Quotient.liftOn' γ (inhomGrid x) fun a b hab ↦ by
    rw [QuotientAddGroup.leftRel_apply] at hab
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hab
    have hb : b = a + (k : ℝ) := by
      have hk' : (k : ℝ) = -a + b := by simpa [zsmul_eq_mul] using hk
      linarith
    rw [hb, inhomGrid_add_intCast]
/-- Evaluation of `inhomGridCircle` at a representative $\gamma \in \mathbb{R}$. -/
@[simp] theorem inhomGridCircle_coe (x γ : ℝ) :
    inhomGridCircle x (γ : UnitAddCircle) = inhomGrid x γ := by rfl
/-- The homogeneous part of `inhomGridCircle x γ` is $\Lambda_x$. -/
theorem gridProj_inhomGridCircle (x : ℝ) (γ : UnitAddCircle) :
    gridProj (inhomGridCircle x γ) = homLattice x :=
  Quotient.inductionOn' γ fun _ ↦ rfl

end LatticesAndGrids

/-! ### Compact Loci $\mathcal{K}_\delta$, Avoidance Sets $\mathcal{F}_\delta$, Wedge Separation -/

section CompactAvoidanceAndPrimitive

/-- The compact subset $\mathcal{K}_\delta = \{\Lambda \in X : \lambda_1(\Lambda) \ge \delta\}$. -/
def InHomCompact (δ : ℝ) : Set UnimodularLattice2 :=
  {Λ | ∀ v, memLattice Λ v → v ≠ 0 → δ ≤ ‖v‖}
/-- Definitional equality unfolding `InHomCompact`. -/
theorem InHomCompact_def (δ : ℝ) :
    InHomCompact δ = {Λ | ∀ v, memLattice Λ v → v ≠ 0 → δ ≤ ‖v‖} := by rfl
/-- Membership characterization for `InHomCompact`. -/
theorem mem_inHomCompact_iff {δ : ℝ} {Λ : UnimodularLattice2} :
    Λ ∈ InHomCompact δ ↔ ∀ v, memLattice Λ v → v ≠ 0 → δ ≤ ‖v‖ := by rfl
/-- Antitonicity of $\mathcal{K}_\delta$ in $\delta$. -/
theorem inHomCompact_anti {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    InHomCompact δ₂ ⊆ InHomCompact δ₁ := fun _ hΛ v hv hv0 ↦ hδ.trans (hΛ v hv hv0)

/-- The avoidance locus
$\mathcal{F}_\delta = \{H \in Y : \inf_{v \in H} \|v\|_\infty \ge \delta\}$. -/
def InGridAvoidance (δ : ℝ) : Set UnimodularGrid := {H | ∀ v, memGrid H v → δ ≤ ‖v‖}
/-- Definitional equality unfolding `InGridAvoidance`. -/
theorem InGridAvoidance_def (δ : ℝ) :
    InGridAvoidance δ = {H | ∀ v, memGrid H v → δ ≤ ‖v‖} := by rfl
/-- Membership characterization for `InGridAvoidance`. -/
theorem mem_inGridAvoidance_iff {δ : ℝ} {H : UnimodularGrid} :
    H ∈ InGridAvoidance δ ↔ ∀ v, memGrid H v → δ ≤ ‖v‖ := by rfl
/-- Antitonicity of $\mathcal{F}_\delta$ in $\delta$. -/
theorem inGridAvoidance_anti {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    InGridAvoidance δ₂ ⊆ InGridAvoidance δ₁ := fun _ hH v hv ↦ hδ.trans (hH v hv)

/-- The wedge-separation quantity $\Delta_a(H) = \inf_{b \in H} |a \wedge b|$. -/
noncomputable def wedgeSep (a : Fin 2 → ℝ) (H : UnimodularGrid) : ℝ :=
  sInf {y : ℝ | ∃ b, memGrid H b ∧ y = |wedge2 a b|}
/-- Definitional equality unfolding `wedgeSep`. -/
theorem wedgeSep_def (a : Fin 2 → ℝ) (H : UnimodularGrid) :
    wedgeSep a H = sInf {y : ℝ | ∃ b, memGrid H b ∧ y = |wedge2 a b|} := by rfl
/-- Nonnegativity of `wedgeSep a H`. -/
theorem wedgeSep_nonneg (a : Fin 2 → ℝ) (H : UnimodularGrid) : 0 ≤ wedgeSep a H :=
  Real.sInf_nonneg <| by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _
/-- Every grid vector $b \in H$ bounds $\Delta_a(H)$ from above by $|a \wedge b|$. -/
theorem wedgeSep_le_abs_wedge2 (a : Fin 2 → ℝ) {H : UnimodularGrid} {b : Fin 2 → ℝ}
    (hb : memGrid H b) : wedgeSep a H ≤ |wedge2 a b| :=
  csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _⟩ ⟨b, hb, rfl⟩
/-- A uniform lower bound $c \le |a \wedge b|$ for all $b \in H$ implies $c \le \Delta_a(H)$. -/
theorem le_wedgeSep {a : Fin 2 → ℝ} {H : UnimodularGrid} {c : ℝ}
    (hc : ∀ b, memGrid H b → c ≤ |wedge2 a b|) : c ≤ wedgeSep a H := by
  obtain ⟨b₀, hb₀⟩ := memGrid_nonempty H
  exact le_csInf ⟨|wedge2 a b₀|, b₀, hb₀, rfl⟩ (by rintro _ ⟨b, hb, rfl⟩; exact hc b hb)
/-- Invariance of wedge separation: $\Delta_{h a}(h H) = \Delta_a(H)$. -/
theorem wedgeSep_smul (h : SL(2, ℝ)) (a : Fin 2 → ℝ) (H : UnimodularGrid) :
    wedgeSep (h.1.mulVec a) (h • H) = wedgeSep a H := by
  apply le_antisymm
  · refine le_wedgeSep fun b hb ↦ ?_
    simpa [wedge2_mulVec_sl2] using
      wedgeSep_le_abs_wedge2 (h.1.mulVec a) ((memGrid_smul_iff h H b).mpr hb)
  · refine le_wedgeSep fun b' hb' ↦ ?_
    have hb : memGrid H (h⁻¹.1.mulVec b') := (memGrid_smul_iff_inv h H b').mp hb'
    have hwedge : |wedge2 a (h⁻¹.1.mulVec b')| = |wedge2 (h.1.mulVec a) b'| := by
      rw [← wedge2_mulVec_sl2 h a (h⁻¹.1.mulVec b'), sl2_mulVec_inv]
    exact hwedge ▸ wedgeSep_le_abs_wedge2 a hb

/-- Predicate stating that $a \in \mathbb{R}^2$ is a primitive vector of $\Lambda \in X$. -/
def IsPrimitiveLatticeVec (Λ : UnimodularLattice2) (a : Fin 2 → ℝ) : Prop :=
  ∃ (g : SL(2, ℝ)) (z : Fin 2 → ℤ),
    QuotientGroup.mk g = Λ ∧
    Nat.Coprime (z 0).natAbs (z 1).natAbs ∧
    g.1.mulVec (fun i ↦ (z i : ℝ)) = a
/-- Definitional equality unfolding `IsPrimitiveLatticeVec`. -/
theorem IsPrimitiveLatticeVec_def (Λ : UnimodularLattice2) (a : Fin 2 → ℝ) :
    IsPrimitiveLatticeVec Λ a ↔
      ∃ (g : SL(2, ℝ)) (z : Fin 2 → ℤ),
        QuotientGroup.mk g = Λ ∧
        Nat.Coprime (z 0).natAbs (z 1).natAbs ∧
        g.1.mulVec (fun i ↦ (z i : ℝ)) = a := by rfl
/-- Every primitive vector of $\Lambda$ belongs to $\Lambda$. -/
theorem IsPrimitiveLatticeVec.memLattice {Λ : UnimodularLattice2} {a : Fin 2 → ℝ}
    (ha : IsPrimitiveLatticeVec Λ a) : memLattice Λ a := by
  obtain ⟨g, z, rfl, _, hza⟩ := ha; exact ⟨z, hza⟩
/-- Every primitive lattice vector is nonzero. -/
theorem IsPrimitiveLatticeVec.ne_zero {Λ : UnimodularLattice2} {a : Fin 2 → ℝ}
    (ha : IsPrimitiveLatticeVec Λ a) : a ≠ 0 := by
  obtain ⟨g, z, _, hcop, hza⟩ := ha
  intro ha0
  have hz0 : z = 0 := by
    have hinv := congrArg g⁻¹.1.mulVec (hza.trans ha0)
    simp only [sl2_inv_mulVec, Matrix.mulVec_zero] at hinv
    ext i; exact Int.cast_injective (α := ℝ) (by simpa using congr_fun hinv i)
  simp [hz0] at hcop
/-- Left action by $h \in \mathrm{SL}_2(\mathbb{R})$ preserves primitive lattice vectors. -/
theorem IsPrimitiveLatticeVec.smul {Λ : UnimodularLattice2} {a : Fin 2 → ℝ} (h : SL(2, ℝ))
    (ha : IsPrimitiveLatticeVec Λ a) : IsPrimitiveLatticeVec (h • Λ) (h.1.mulVec a) := by
  obtain ⟨g, z, rfl, hcop, hza⟩ := ha
  exact ⟨h * g, z, rfl, hcop, by rw [sl2_mulVec_mul, hza]⟩
/-- Every nonzero vector $v \in \Lambda$ is a positive integer multiple of a primitive vector. -/
theorem exists_primitive_dvd_of_memLattice {Λ : UnimodularLattice2} {v : Fin 2 → ℝ}
    (hv : memLattice Λ v) (hv0 : v ≠ 0) :
    ∃ (a : Fin 2 → ℝ) (d : ℕ), 0 < d ∧ IsPrimitiveLatticeVec Λ a ∧ v = (d : ℝ) • a := by
  induction Λ using QuotientGroup.induction_on with | H g =>
  obtain ⟨z, rfl⟩ := hv
  have hz0 : z ≠ 0 := fun h ↦ hv0 (by ext i; simp [h, Matrix.mulVec])
  let d : ℕ := Nat.gcd (z 0).natAbs (z 1).natAbs
  have hd_pos : 0 < d := by
    rw [Nat.pos_iff_ne_zero, ne_eq, Nat.gcd_eq_zero_iff, Int.natAbs_eq_zero, Int.natAbs_eq_zero]
    intro ⟨h0, h1⟩; exact hz0 (by ext i; fin_cases i <;> simp [h0, h1])
  let z' : Fin 2 → ℤ := fun i ↦ z i / (d : ℤ)
  have hz_eq : ∀ i : Fin 2, z i = (d : ℤ) * z' i := fun i ↦ by
    fin_cases i
    · exact (Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))).symm
    · exact (Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _))).symm
  have hcop : Nat.Coprime (z' 0).natAbs (z' 1).natAbs := by
    have hdiv : ∀ i : Fin 2, (z' i).natAbs = (z i).natAbs / d := fun i ↦ by
      have := congrArg Int.natAbs (hz_eq i)
      rw [Int.natAbs_mul, Int.natAbs_natCast] at this
      exact Nat.eq_div_of_mul_eq_right hd_pos.ne' this.symm
    rw [hdiv 0, hdiv 1]; exact Nat.coprime_div_gcd_div_gcd hd_pos
  refine ⟨g.1.mulVec (fun i ↦ (z' i : ℝ)), d, hd_pos, ⟨g, z', rfl, hcop, rfl⟩, ?_⟩
  rw [← Matrix.mulVec_smul]; congr 1; ext i
  simpa [smul_eq_mul] using congrArg (Int.cast : ℤ → ℝ) (hz_eq i)
/-- Any non-collinear lattice vectors $a, b \in \Lambda$ satisfy $|a \wedge b| \ge 1$. -/
theorem one_le_abs_wedge2_of_memLattice {Λ : UnimodularLattice2} {a b : Fin 2 → ℝ}
    (ha : memLattice Λ a) (hb : memLattice Λ b) (hlin : wedge2 a b ≠ 0) :
    (1 : ℝ) ≤ |wedge2 a b| := by
  induction Λ using QuotientGroup.induction_on with | H g =>
  obtain ⟨z₁, rfl⟩ := ha; obtain ⟨z₂, rfl⟩ := hb
  rw [wedge2_mulVec_sl2] at hlin ⊢; exact one_le_abs_wedge2_intVec2 hlin
/-- Unimodular basis completion: every primitive $v \in \Lambda$ extends to a unimodular basis
$(v, w)$ of $\Lambda$ with $v \wedge w = 1$ generating $\Lambda$ over $\mathbb{Z}$. -/
theorem IsPrimitiveLatticeVec.exists_unimodular_basis {Λ : UnimodularLattice2} {v : Fin 2 → ℝ}
    (hv : IsPrimitiveLatticeVec Λ v) :
    ∃ w : Fin 2 → ℝ, Papers.arxiv_2608_25349.memLattice Λ w ∧ wedge2 v w = 1 ∧
      ∀ u : Fin 2 → ℝ, Papers.arxiv_2608_25349.memLattice Λ u ↔
        ∃ m n : ℤ, u = (m : ℝ) • v + (n : ℝ) • w := by
  obtain ⟨g, z, rfl, hcop, rfl⟩ := hv
  let z' : Fin 2 → ℤ := intVec2 (-Int.gcdB (z 0) (z 1)) (Int.gcdA (z 0) (z 1))
  have hdet_int : z 0 * z' 1 - z 1 * z' 0 = 1 := by
    have hbez := Int.gcd_eq_gcd_ab (z 0) (z 1)
    have hgcd1 : Int.gcd (z 0) (z 1) = 1 := hcop
    simp only [z', intVec2_zero, intVec2_one, mul_neg, sub_neg_eq_add]
    linarith [hbez, congrArg Int.ofNat hgcd1]
  let w : Fin 2 → ℝ := g.1.mulVec (fun i ↦ (z' i : ℝ))
  have hvw : wedge2 (g.1.mulVec (fun i ↦ (z i : ℝ))) w = 1 := by
    rw [wedge2_mulVec_sl2]
    have hcast : ((z 0 * z' 1 - z 1 * z' 0 : ℤ) : ℝ) = (1 : ℝ) := by exact_mod_cast hdet_int
    simpa [wedge2] using hcast
  have hv_mem : Papers.arxiv_2608_25349.memLattice (QuotientGroup.mk g)
      (g.1.mulVec (fun i ↦ (z i : ℝ))) := (memLattice_mk g _).mpr ⟨z, rfl⟩
  have hw_mem : Papers.arxiv_2608_25349.memLattice (QuotientGroup.mk g) w :=
    (memLattice_mk g _).mpr ⟨z', rfl⟩
  refine ⟨w, hw_mem, hvw, fun u ↦ ⟨fun hu ↦ ?_, ?_⟩⟩
  · obtain ⟨zu, rfl⟩ := (memLattice_mk g u).mp hu
    refine ⟨zu 0 * z' 1 - zu 1 * z' 0, z 0 * zu 1 - z 1 * zu 0, ?_⟩
    have hexp := eq_wedge2_smul_add hvw (g.1.mulVec (fun i ↦ (zu i : ℝ)))
    rw [wedge2_mulVec_sl2, wedge2_mulVec_sl2] at hexp; simpa [wedge2] using hexp
  · rintro ⟨m, n, rfl⟩
    exact memLattice_add (memLattice_zsmul m hv_mem) (memLattice_zsmul n hw_mem)

end CompactAvoidanceAndPrimitive

/-! ### Subsection 3.2: Game Balls and Grid States -/

section BallGridCorrespondence

/-- The diagonal flow time $t(\rho) = -\frac{1}{2} \log \rho$ attached to radius $\rho > 0$. -/
noncomputable def ballFlowTime (ρ : ℝ) : ℝ := -(1 / 2 : ℝ) * Real.log ρ
/-- Definitional equality unfolding `ballFlowTime`. -/
theorem ballFlowTime_def (ρ : ℝ) : ballFlowTime ρ = -(1 / 2 : ℝ) * Real.log ρ := by rfl
/-- Additivity of `ballFlowTime`: $t(\alpha \rho) = t(\rho) + t(\alpha)$ for $\alpha, \rho > 0$. -/
theorem ballFlowTime_mul {α ρ : ℝ} (hα : 0 < α) (hρ : 0 < ρ) :
    ballFlowTime (α * ρ) = ballFlowTime ρ + ballFlowTime α := by
  simp only [ballFlowTime, Real.log_mul hα.ne' hρ.ne']; ring
/-- Exponential recovery identity $e^{-2 t(\rho)} = \rho$ for $\rho > 0$. -/
theorem exp_neg_two_mul_ballFlowTime {ρ : ℝ} (hρ : 0 < ρ) :
    Real.exp (-2 * ballFlowTime ρ) = ρ := by
  rw [ballFlowTime, show -2 * (-(1 / 2 : ℝ) * Real.log ρ) = Real.log ρ by ring, Real.exp_log hρ]
/-- Square-root scaling identity $e^{t(\rho)} = \rho^{-1/2}$ for $\rho > 0$. -/
theorem exp_ballFlowTime {ρ : ℝ} (hρ : 0 < ρ) :
    Real.exp (ballFlowTime ρ) = ρ ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_def_of_pos hρ, ballFlowTime, mul_comm]
/-- Negative-time scaling identity $e^{-t(\rho)} = \rho^{1/2}$ for $\rho > 0$. -/
theorem exp_neg_ballFlowTime {ρ : ℝ} (hρ : 0 < ρ) :
    Real.exp (-ballFlowTime ρ) = ρ ^ (1 / 2 : ℝ) := by
  rw [Real.rpow_def_of_pos hρ, ballFlowTime]; congr 1; ring
/-- The homogeneous lattice state $g_{t(\rho)} \Lambda_{x_0} \in X$ for a ball $B(x_0, \rho)$. -/
noncomputable def ballHomState (x₀ ρ : ℝ) : UnimodularLattice2 :=
  diagFlow (ballFlowTime ρ) • homLattice x₀
/-- Definitional equality unfolding `ballHomState`. -/
theorem ballHomState_def (x₀ ρ : ℝ) :
    ballHomState x₀ ρ = diagFlow (ballFlowTime ρ) • homLattice x₀ := by rfl
/-- The inhomogeneous grid state $g_{t(\rho)} \Lambda_{x_0}^\gamma \in Y$ for $B(x_0, \rho)$. -/
noncomputable def ballInhomState (γ x₀ ρ : ℝ) : UnimodularGrid :=
  diagFlow (ballFlowTime ρ) • inhomGrid x₀ γ
/-- Definitional equality unfolding `ballInhomState`. -/
theorem ballInhomState_def (γ x₀ ρ : ℝ) :
    ballInhomState γ x₀ ρ = diagFlow (ballFlowTime ρ) • inhomGrid x₀ γ := by rfl
/-- Projection compatibility $\pi(g_{t(\rho)} \Lambda_{x_0}^\gamma) = g_{t(\rho)} \Lambda_{x_0}$. -/
theorem gridProj_ballInhomState (γ x₀ ρ : ℝ) :
    gridProj (ballInhomState γ x₀ ρ) = ballHomState x₀ ρ := by
  rw [ballInhomState_def, ballHomState_def, gridProj_smul, gridProj_inhomGrid]
/-- Homogeneous ball-to-lattice transition: for $y = x_0 + \rho z$ ($\rho, \alpha > 0$),
$g_{t(\alpha \rho)} \Lambda_y = g_{t(\alpha)} u_z (g_{t(\rho)} \Lambda_{x_0})$. -/
theorem ballHomState_transition {x₀ ρ α z : ℝ} (hρ : 0 < ρ) (hα : 0 < α) :
    ballHomState (x₀ + ρ * z) (α * ρ) =
      (diagFlow (ballFlowTime α) * horocycle z) • ballHomState x₀ ρ := by
  rw [ballHomState_def, ballHomState_def, homLattice_def, homLattice_def, ballFlowTime_mul hα hρ]
  have hmat := game_transition_matrix (ballFlowTime ρ) (ballFlowTime α) x₀ z
  rw [exp_neg_two_mul_ballFlowTime hρ] at hmat
  change QuotientGroup.mk (diagFlow (ballFlowTime ρ + ballFlowTime α) * horocycle (x₀ + ρ * z)) =
    QuotientGroup.mk
      (diagFlow (ballFlowTime α) * horocycle z * (diagFlow (ballFlowTime ρ) * horocycle x₀))
  rw [hmat]
/-- Inhomogeneous ball-to-grid transition: for $y = x_0 + \rho z$ ($\rho, \alpha > 0$),
$g_{t(\alpha \rho)} \Lambda_y^\gamma = g_{t(\alpha)} u_z (g_{t(\rho)} \Lambda_{x_0}^\gamma)$. -/
theorem ballInhomState_transition {γ x₀ ρ α z : ℝ} (hρ : 0 < ρ) (hα : 0 < α) :
    ballInhomState γ (x₀ + ρ * z) (α * ρ) =
      (diagFlow (ballFlowTime α) * horocycle z) • ballInhomState γ x₀ ρ := by
  rw [ballInhomState_def, ballInhomState_def, inhomGrid_def, inhomGrid_def, smul_mkGrid,
    smul_mkGrid, smul_mkGrid, ballFlowTime_mul hα hρ]
  have hmat := game_transition_matrix (ballFlowTime ρ) (ballFlowTime α) x₀ z
  rw [exp_neg_two_mul_ballFlowTime hρ] at hmat
  rw [hmat]
/-- Legality characterization for rescaled balls in $\mathbb{R}$: for $\rho, \alpha > 0$,
$B(x_0 + \rho z, \alpha \rho) \subseteq B(x_0, \rho)$ iff $|z| + \alpha \le 1$. -/
theorem closedBall_shift_subset_iff {x₀ ρ α z : ℝ} (hρ : 0 < ρ) (hα : 0 < α) :
    Metric.closedBall (x₀ + ρ * z) (α * ρ) ⊆ Metric.closedBall x₀ ρ ↔ |z| + α ≤ 1 := by
  constructor
  · intro hsub
    by_cases hz : 0 ≤ z
    · have hmem := hsub (show x₀ + ρ * z + α * ρ ∈ Metric.closedBall (x₀ + ρ * z) (α * ρ) by
        rw [Metric.mem_closedBall, Real.dist_eq]; simp [abs_of_pos (mul_pos hα hρ)])
      rw [Metric.mem_closedBall, Real.dist_eq, show x₀ + ρ * z + α * ρ - x₀ = ρ * (z + α) by ring,
        abs_mul, abs_of_pos hρ, abs_of_nonneg (by linarith)] at hmem
      rw [abs_of_nonneg hz]; exact le_of_mul_le_mul_left (by linarith) hρ
    · push Not at hz
      have hmem := hsub (show x₀ + ρ * z - α * ρ ∈ Metric.closedBall (x₀ + ρ * z) (α * ρ) by
        rw [Metric.mem_closedBall, Real.dist_eq]; simp [abs_of_pos (mul_pos hα hρ)])
      rw [Metric.mem_closedBall, Real.dist_eq,
        show x₀ + ρ * z - α * ρ - x₀ = -(ρ * (-z + α)) by ring, abs_neg, abs_mul,
        abs_of_pos hρ, abs_of_nonneg (by linarith)] at hmem
      rw [abs_of_neg hz]; exact le_of_mul_le_mul_left (by linarith) hρ
  · intro hle y hy
    rw [Metric.mem_closedBall, Real.dist_eq] at hy ⊢
    calc |y - x₀| = |(y - (x₀ + ρ * z)) + ρ * z| := by ring_nf
      _ ≤ |y - (x₀ + ρ * z)| + |ρ * z| := abs_add_le _ _
      _ ≤ α * ρ + ρ * |z| := by rw [abs_mul, abs_of_pos hρ]; linarith
      _ = ρ * (|z| + α) := by ring
      _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hle hρ.le
      _ = ρ := mul_one ρ

end BallGridCorrespondence

end Papers.arxiv_2608_25349
