module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Weiwei Yang, Margaret Capetz,
   Baosen Zhang, "GridSFM: A Foundation Model for Solving AC Optimal Power Flow",
   arXiv:2609.30173 (v1), https://arxiv.org/abs/2609.30173. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2609_30173.Formulation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2609_30173.ExactPenalty

/-!
# Explicit AC Power-Flow Hessians and Second-Order Lagrange Taylor Expansion

Exact second-order derivatives of the lifted AC power-flow equality constraints `tildeG` and
pairwise quadratic-form bounds for `arXiv:2609.30173v2`, proved under standard Lean axioms:

1. **Explicit Hessian matrices**: symmetric rank-1 self-admittance Hessians `selfActiveHessian`,
   `selfReactiveHessian`, pairwise branch Hessians `pairActiveHessian`, `pairReactiveHessian`,
   and full equality-constraint Hessians `tildeGHessian`.
2. **Directional Lagrange Taylor expansion**: `exists_taylor_tildeG_on_segment`, expressing
   `g̃_j(ζ) = g̃_j(ξ) + ⟪∇g̃_j(ξ), ζ - ξ⟫ + (1 / 2) ⟪ζ - ξ, ∇^2 g̃_j(z_j) (ζ - ξ)⟫` for an
   intermediate point `z_j ∈ segment ℝ ξ ζ`.
3. **Pairwise quadratic-form bounds**: `abs_inner_pairActiveHessian_le` and
   `abs_inner_pairReactiveHessian_le` via `4 × 4` block Frobenius-norm estimates (`(A29)`–`(A30)`).

## Main declarations

- `Papers.arxiv_2609_30173.ACOPFGrid.selfActiveHessian`, `selfReactiveHessian`,
  `pairActiveHessian`, `pairReactiveHessian`, `tildeGHessian`, `isSymm_tildeGHessian`
- `Papers.arxiv_2609_30173.ACOPFGrid.exists_taylor_tildeG_on_segment`
- `Papers.arxiv_2609_30173.ACOPFGrid.abs_inner_pairActiveHessian_le`,
  `abs_inner_pairReactiveHessian_le`

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.30173v2`):

- Appendix A.3 (`main.tex:1981-2055`), `\label{eq:cross-quad}`: `selfActiveHessian`,
  `selfReactiveHessian`, `pairActiveHessian`, `pairReactiveHessian`, `tildeGHessian`,
  `exists_taylor_tildeG_on_segment`, `abs_inner_pairActiveHessian_le`,
  `abs_inner_pairReactiveHessian_le`.

## Formalization Notes

None in this module; see `Papers/arxiv_2609_30173/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2609_30173

open scoped BigOperators Gradient InnerProductSpace Matrix

/-! ### Private Calculus, Outer-Product, and 4×4 Block Helpers -/

section PrivateHelpers

private theorem hasDerivAt_line_coord {n_b n_g n_ℓ : ℕ} (ξ d : LiftedState n_b n_g n_ℓ)
    (v : LiftedVar n_b n_g n_ℓ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (ξ + s • d) v) (d v) t := by
  have h : (fun s : ℝ ↦ (ξ + s • d) v) = fun s : ℝ ↦ ξ v + s * d v := by
    ext s; simp
  rw [h]
  simpa using ((hasDerivAt_id t).mul_const (d v)).const_add (ξ v)

private theorem busAngle_add_smul {n_b n_g n_ℓ : ℕ} (ξ d : LiftedState n_b n_g n_ℓ)
    (t : ℝ) (i : Fin (n_b + 1)) :
    busAngle (ξ + t • d) i = busAngle ξ i + t * busAngle d i := by
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

private theorem inner_gradient_eq_deriv_zero {n_b n_g n_ℓ : ℕ}
    {f : LiftedState n_b n_g n_ℓ → ℝ} {ξ d : LiftedState n_b n_g n_ℓ} {c : ℝ}
    (hf : DifferentiableAt ℝ f ξ)
    (hφ : HasDerivAt (fun t : ℝ ↦ f (ξ + t • d)) c 0) :
    ⟪∇ f ξ, d⟫_ℝ = c := by
  have hγ : HasDerivAt (fun t : ℝ ↦ ξ + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add ξ
  have hf_at : HasFDerivAt f (fderiv ℝ f ξ) (ξ + (0 : ℝ) • d) := by
    simpa using hf.hasFDerivAt
  have hf0 : HasDerivAt (fun t : ℝ ↦ f (ξ + t • d)) (fderiv ℝ f ξ d) 0 :=
    hf_at.comp_hasDerivAt (0 : ℝ) hγ
  rw [inner_gradient_left]
  exact hf0.unique hφ

private theorem exists_lagrange_taylor_two {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, φ 1 = φ 0 + φ' 0 + (1 / 2 : ℝ) * φ'' c := by
  let g : ℝ → ℝ := fun t ↦ φ 1 - φ t - (1 - t) * φ' t
  let h : ℝ → ℝ := fun t ↦ (1 - t) ^ 2
  have hφ_cont : Continuous φ :=
    (show Differentiable ℝ φ from fun t ↦ (hφ t).differentiableAt).continuous
  have hφ'_cont : Continuous φ' :=
    (show Differentiable ℝ φ' from fun t ↦ (hφ' t).differentiableAt).continuous
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by fun_prop
  have hh_cont : ContinuousOn h (Set.Icc 0 1) := by fun_prop
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (-(1 - t) * φ'' t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hmul : HasDerivAt (fun s : ℝ ↦ (1 - s) * φ' s) ((-1) * φ' t + (1 - t) * φ'' t) t :=
      h1.mul (hφ' t)
    have hsub : HasDerivAt g (0 - φ' t - ((-1) * φ' t + (1 - t) * φ'' t)) t :=
      ((hasDerivAt_const t (φ 1)).sub (hφ t)).sub hmul
    exact hsub.congr_deriv (by ring)
  have hh_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h (-2 * (1 - t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    exact (h1.pow 2).congr_deriv (by ring)
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g (fun t ↦ -(1 - t) * φ'' t)
    zero_lt_one hg_cont hg_deriv h (fun t ↦ -2 * (1 - t)) hh_cont hh_deriv
  refine ⟨c, hc, ?_⟩
  have hc1 : 1 - c ≠ 0 := sub_ne_zero.mpr hc.2.ne'
  have hlin : (1 - c) * (2 * (φ 1 - φ 0 - φ' 0) - φ'' c) = 0 := by
    dsimp only [g, h] at hratio
    linarith
  rcases mul_eq_zero.mp hlin with hbad | hok
  · exact absurd hbad hc1
  · linarith

private theorem add_smul_sub_mem_segment {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ξ ζ : E) {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    ξ + c • (ζ - ξ) ∈ segment ℝ ξ ζ := by
  rw [segment_eq_image']
  exact ⟨c, Set.Ioo_subset_Icc_self hc, rfl⟩

private noncomputable def voltVec {n_b n_g n_ℓ : ℕ} (i : Fin (n_b + 1)) :
    LiftedState n_b n_g n_ℓ :=
  EuclideanSpace.single (.v i) 1

private noncomputable def angleVec {n_b n_g n_ℓ : ℕ} (i : Fin (n_b + 1)) :
    LiftedState n_b n_g n_ℓ :=
  Fin.cases 0 (fun j ↦ EuclideanSpace.single (.theta j) 1) i

private noncomputable def angleDiffVec {n_b n_g n_ℓ : ℕ} (i k : Fin (n_b + 1)) :
    LiftedState n_b n_g n_ℓ :=
  angleVec i - angleVec k

private theorem inner_voltVec {n_b n_g n_ℓ : ℕ} (i : Fin (n_b + 1))
    (u : LiftedState n_b n_g n_ℓ) :
    ⟪voltVec i, u⟫_ℝ = u (.v i) := by
  simp only [voltVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem inner_angleVec {n_b n_g n_ℓ : ℕ} (i : Fin (n_b + 1))
    (u : LiftedState n_b n_g n_ℓ) :
    ⟪angleVec i, u⟫_ℝ = busAngle u i := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [angleVec]
  · simp only [angleVec, Fin.cases_succ, busAngle_succ, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]

private theorem inner_angleDiffVec {n_b n_g n_ℓ : ℕ} (i k : Fin (n_b + 1))
    (u : LiftedState n_b n_g n_ℓ) :
    ⟪angleDiffVec i k, u⟫_ℝ = busAngle u i - busAngle u k := by
  rw [angleDiffVec, inner_sub_left, inner_angleVec, inner_angleVec]

private def outerMat {ι : Type*} (p q : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun r s ↦ p r * q s

private def symOuterMat {ι : Type*} (p q : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  outerMat p q + outerMat q p

private theorem isSymm_outerMat_self {ι : Type*} (p : EuclideanSpace ℝ ι) :
    (outerMat p p).IsSymm := by
  ext r s
  simp [outerMat, mul_comm]

private theorem isSymm_symOuterMat {ι : Type*} (p q : EuclideanSpace ℝ ι) :
    (symOuterMat p q).IsSymm := by
  ext r s
  simp [symOuterMat, outerMat, mul_comm, add_comm]

private theorem inner_outerMat_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q u w : EuclideanSpace ℝ ι) :
    ⟪u, (outerMat p q).toEuclideanLin w⟫_ℝ = ⟪p, u⟫_ℝ * ⟪q, w⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hcoord : ∀ r : ι, ((outerMat p q).toEuclideanLin w) r = p r * ∑ s : ι, q s * w s := by
    intro r
    change (outerMat p q *ᵥ w.ofLp) r = p r * ∑ s : ι, q s * w s
    simp only [Matrix.mulVec, dotProduct, outerMat, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
  simp_rw [hcoord]
  calc
    ∑ r : ι, (p r * ∑ s : ι, q s * w s) * u r
        = ∑ r : ι, ∑ s : ι, p r * u r * (q s * w s) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            ring
    _ = (∑ r : ι, p r * u r) * (∑ s : ι, q s * w s) := by rw [Finset.sum_mul_sum]
    _ = (∑ r : ι, u r * p r) * (∑ s : ι, w s * q s) := by
          congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem inner_symOuterMat_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q u : EuclideanSpace ℝ ι) :
    ⟪u, (symOuterMat p q).toEuclideanLin u⟫_ℝ = 2 * ⟪p, u⟫_ℝ * ⟪q, u⟫_ℝ := by
  rw [symOuterMat, map_add, LinearMap.add_apply, inner_add_right,
    inner_outerMat_toEuclideanLin, inner_outerMat_toEuclideanLin]
  ring

private noncomputable def trigC {n_b n_g n_ℓ : ℕ} (a b : ℝ) (i k : Fin (n_b + 1))
    (z : LiftedState n_b n_g n_ℓ) : ℝ :=
  a * Real.cos (busAngle z i - busAngle z k) + b * Real.sin (busAngle z i - busAngle z k)

private noncomputable def trigS {n_b n_g n_ℓ : ℕ} (a b : ℝ) (i k : Fin (n_b + 1))
    (z : LiftedState n_b n_g n_ℓ) : ℝ :=
  -a * Real.sin (busAngle z i - busAngle z k) + b * Real.cos (busAngle z i - busAngle z k)

private theorem sq_trigC_add_sq_trigS {n_b n_g n_ℓ : ℕ} (a b : ℝ) (i k : Fin (n_b + 1))
    (z : LiftedState n_b n_g n_ℓ) :
    trigC a b i k z ^ 2 + trigS a b i k z ^ 2 = a ^ 2 + b ^ 2 := by
  have hcs := Real.cos_sq_add_sin_sq (busAngle z i - busAngle z k)
  calc
    trigC a b i k z ^ 2 + trigS a b i k z ^ 2
        = (a ^ 2 + b ^ 2) *
            (Real.cos (busAngle z i - busAngle z k) ^ 2 +
              Real.sin (busAngle z i - busAngle z k) ^ 2) := by
          dsimp only [trigC, trigS]; ring
    _ = a ^ 2 + b ^ 2 := by rw [hcs, mul_one]

private noncomputable def trigPairHessian {n_b n_g n_ℓ : ℕ} (a b : ℝ) (i k : Fin (n_b + 1))
    (z : LiftedState n_b n_g n_ℓ) :
    Matrix (LiftedVar n_b n_g n_ℓ) (LiftedVar n_b n_g n_ℓ) ℝ :=
  trigC a b i k z • symOuterMat (voltVec i) (voltVec k) +
    (z (.v k) * trigS a b i k z) • symOuterMat (voltVec i) (angleDiffVec i k) +
    (z (.v i) * trigS a b i k z) • symOuterMat (voltVec k) (angleDiffVec i k) -
    (z (.v i) * z (.v k) * trigC a b i k z) • outerMat (angleDiffVec i k) (angleDiffVec i k)

private theorem isSymm_trigPairHessian {n_b n_g n_ℓ : ℕ} (a b : ℝ) (i k : Fin (n_b + 1))
    (z : LiftedState n_b n_g n_ℓ) :
    (trigPairHessian a b i k z).IsSymm := by
  dsimp only [trigPairHessian]
  exact ((((isSymm_symOuterMat _ _).smul _).add ((isSymm_symOuterMat _ _).smul _)).add
    ((isSymm_symOuterMat _ _).smul _)).sub ((isSymm_outerMat_self _).smul _)

private theorem trigPairHessian_self {n_b n_g n_ℓ : ℕ} (a b : ℝ) (i : Fin (n_b + 1))
    (z : LiftedState n_b n_g n_ℓ) :
    trigPairHessian a b i i z = (2 * a) • outerMat (voltVec i) (voltVec i) := by
  ext r s
  simp [trigPairHessian, trigC, trigS, angleDiffVec, symOuterMat, outerMat]
  ring

private theorem inner_trigPairHessian_apply {n_b n_g n_ℓ : ℕ} (a b : ℝ) (i k : Fin (n_b + 1))
    (z u : LiftedState n_b n_g n_ℓ) :
    ⟪u, (trigPairHessian a b i k z).toEuclideanLin u⟫_ℝ =
      2 * trigC a b i k z * u (.v i) * u (.v k) +
        2 * z (.v k) * trigS a b i k z * u (.v i) * (busAngle u i - busAngle u k) +
        2 * z (.v i) * trigS a b i k z * u (.v k) * (busAngle u i - busAngle u k) -
        z (.v i) * z (.v k) * trigC a b i k z * (busAngle u i - busAngle u k) ^ 2 := by
  dsimp only [trigPairHessian]
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, inner_sub_right, inner_add_right, inner_smul_right,
    inner_symOuterMat_toEuclideanLin, inner_outerMat_toEuclideanLin,
    inner_voltVec, inner_angleDiffVec]
  ring

private noncomputable def trigPairVal {n_b n_g n_ℓ : ℕ} (a b : ℝ) (i k : Fin (n_b + 1))
    (z : LiftedState n_b n_g n_ℓ) : ℝ :=
  z (.v i) * z (.v k) * trigC a b i k z

private noncomputable def trigPairDeriv1 {n_b n_g n_ℓ : ℕ} (a b : ℝ) (i k : Fin (n_b + 1))
    (z d : LiftedState n_b n_g n_ℓ) : ℝ :=
  (d (.v i) * z (.v k) + z (.v i) * d (.v k)) * trigC a b i k z +
    z (.v i) * z (.v k) * trigS a b i k z * (busAngle d i - busAngle d k)

private theorem hasDerivAt_trigC_line {n_b n_g n_ℓ : ℕ} (a b : ℝ) (i k : Fin (n_b + 1))
    (ξ d : LiftedState n_b n_g n_ℓ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ trigC a b i k (ξ + s • d))
      (trigS a b i k (ξ + t • d) * (busAngle d i - busAngle d k)) t := by
  let φ₀ : ℝ := busAngle ξ i - busAngle ξ k
  let dφ : ℝ := busAngle d i - busAngle d k
  have hangle : ∀ s : ℝ, busAngle (ξ + s • d) i - busAngle (ξ + s • d) k = φ₀ + s * dφ := by
    intro s
    simp only [φ₀, dφ, busAngle_add_smul]
    ring
  have hφ : HasDerivAt (fun s : ℝ ↦ φ₀ + s * dφ) dφ t := by
    simpa using ((hasDerivAt_id t).mul_const dφ).const_add φ₀
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (φ₀ + s * dφ))
      (-Real.sin (φ₀ + t * dφ) * dφ) t := (Real.hasDerivAt_cos _).comp t hφ
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (φ₀ + s * dφ))
      (Real.cos (φ₀ + t * dφ) * dφ) t := (Real.hasDerivAt_sin _).comp t hφ
  have hcomb := (hcos.const_mul a).add (hsin.const_mul b)
  have hfun : (fun s : ℝ ↦ trigC a b i k (ξ + s • d)) =
      fun s : ℝ ↦ a * Real.cos (φ₀ + s * dφ) + b * Real.sin (φ₀ + s * dφ) := by
    ext s; simp only [trigC, hangle]
  rw [hfun]
  refine hcomb.congr_deriv ?_
  simp only [trigS, hangle, dφ]
  ring

private theorem hasDerivAt_trigS_line {n_b n_g n_ℓ : ℕ} (a b : ℝ) (i k : Fin (n_b + 1))
    (ξ d : LiftedState n_b n_g n_ℓ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ trigS a b i k (ξ + s • d))
      (-trigC a b i k (ξ + t • d) * (busAngle d i - busAngle d k)) t := by
  let φ₀ : ℝ := busAngle ξ i - busAngle ξ k
  let dφ : ℝ := busAngle d i - busAngle d k
  have hangle : ∀ s : ℝ, busAngle (ξ + s • d) i - busAngle (ξ + s • d) k = φ₀ + s * dφ := by
    intro s
    simp only [φ₀, dφ, busAngle_add_smul]
    ring
  have hφ : HasDerivAt (fun s : ℝ ↦ φ₀ + s * dφ) dφ t := by
    simpa using ((hasDerivAt_id t).mul_const dφ).const_add φ₀
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (φ₀ + s * dφ))
      (Real.cos (φ₀ + t * dφ) * dφ) t := (Real.hasDerivAt_sin _).comp t hφ
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (φ₀ + s * dφ))
      (-Real.sin (φ₀ + t * dφ) * dφ) t := (Real.hasDerivAt_cos _).comp t hφ
  have hcomb := (hsin.const_mul (-a)).add (hcos.const_mul b)
  have hfun : (fun s : ℝ ↦ trigS a b i k (ξ + s • d)) =
      fun s : ℝ ↦ -a * Real.sin (φ₀ + s * dφ) + b * Real.cos (φ₀ + s * dφ) := by
    ext s; simp only [trigS, hangle]
  rw [hfun]
  refine hcomb.congr_deriv ?_
  simp only [trigC, hangle, dφ]
  ring

private theorem hasDerivAt_trigPairVal_line {n_b n_g n_ℓ : ℕ} (a b : ℝ) (i k : Fin (n_b + 1))
    (ξ d : LiftedState n_b n_g n_ℓ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ trigPairVal a b i k (ξ + s • d))
      (trigPairDeriv1 a b i k (ξ + t • d) d) t := by
  have hvi := hasDerivAt_line_coord ξ d (.v i) t
  have hvk := hasDerivAt_line_coord ξ d (.v k) t
  have hC := hasDerivAt_trigC_line a b i k ξ d t
  exact ((hvi.mul hvk).mul hC).congr_deriv (by simp only [Pi.mul_apply, trigPairDeriv1]; ring)

private theorem hasDerivAt_trigPairDeriv1_line {n_b n_g n_ℓ : ℕ} (a b : ℝ) (i k : Fin (n_b + 1))
    (ξ d : LiftedState n_b n_g n_ℓ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ trigPairDeriv1 a b i k (ξ + s • d) d)
      ⟪d, (trigPairHessian a b i k (ξ + t • d)).toEuclideanLin d⟫_ℝ t := by
  have hvi := hasDerivAt_line_coord ξ d (.v i) t
  have hvk := hasDerivAt_line_coord ξ d (.v k) t
  have hC := hasDerivAt_trigC_line a b i k ξ d t
  have hS := hasDerivAt_trigS_line a b i k ξ d t
  have hlin : HasDerivAt
      (fun s : ℝ ↦ d (.v i) * (ξ + s • d) (.v k) + (ξ + s • d) (.v i) * d (.v k))
      (d (.v i) * d (.v k) + d (.v i) * d (.v k)) t :=
    (hvk.const_mul (d (.v i))).add (hvi.mul_const (d (.v k)))
  have hterm1 := hlin.mul hC
  have hterm2 := ((hvi.mul hvk).mul hS).mul_const (busAngle d i - busAngle d k)
  refine (hterm1.add hterm2).congr_deriv ?_
  simp only [Pi.mul_apply, inner_trigPairHessian_apply]
  ring

private def block4Matrix (c s vi vk : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r m ↦
    match r, m with
    | 0, 0 => 0
    | 0, 1 => c
    | 0, 2 => vk * s
    | 0, 3 => -(vk * s)
    | 1, 0 => c
    | 1, 1 => 0
    | 1, 2 => vi * s
    | 1, 3 => -(vi * s)
    | 2, 0 => vk * s
    | 2, 1 => vi * s
    | 2, 2 => -(vi * vk * c)
    | 2, 3 => vi * vk * c
    | 3, 0 => -(vk * s)
    | 3, 1 => -(vi * s)
    | 3, 2 => vi * vk * c
    | 3, 3 => -(vi * vk * c)

private noncomputable def block4Vec {n_b n_g n_ℓ : ℕ} (i k : Fin (n_b + 1))
    (u : LiftedState n_b n_g n_ℓ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![u (.v i), u (.v k), busAngle u i, busAngle u k]

private theorem norm_sq_block4Vec {n_b n_g n_ℓ : ℕ} (i k : Fin (n_b + 1))
    (u : LiftedState n_b n_g n_ℓ) :
    ‖block4Vec i k u‖ ^ 2 =
      u (.v i) ^ 2 + busAngle u i ^ 2 + u (.v k) ^ 2 + busAngle u k ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [block4Vec, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private theorem inner_trigPairHessian_eq_block4 {n_b n_g n_ℓ : ℕ} (a b : ℝ)
    (i k : Fin (n_b + 1)) (z u : LiftedState n_b n_g n_ℓ) :
    ⟪u, (trigPairHessian a b i k z).toEuclideanLin u⟫_ℝ =
      ⟪block4Vec i k u,
        (block4Matrix (trigC a b i k z) (trigS a b i k z) (z (.v i)) (z (.v k))).toEuclideanLin
          (block4Vec i k u)⟫_ℝ := by
  let B := block4Matrix (trigC a b i k z) (trigS a b i k z) (z (.v i)) (z (.v k))
  have hcoord : ∀ r : Fin 4,
      (B.toEuclideanLin (block4Vec i k u)).ofLp r =
        ∑ m : Fin 4, B r m * (block4Vec i k u).ofLp m := by
    intro r
    change (B *ᵥ (block4Vec i k u).ofLp) r = _
    simp [Matrix.mulVec, dotProduct]
  rw [inner_trigPairHessian_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change _ =
    ∑ r : Fin 4, (B.toEuclideanLin (block4Vec i k u)).ofLp r * (block4Vec i k u).ofLp r
  simp_rw [hcoord]
  simp only [Fin.sum_univ_four, B, block4Matrix, block4Vec, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

open scoped Matrix.Norms.Frobenius in
private theorem frobenius_sq_block4Matrix (c s vi vk : ℝ) :
    ‖block4Matrix c s vi vk‖ ^ 2 =
      2 * c ^ 2 + 4 * (vi ^ 2 + vk ^ 2) * s ^ 2 + 4 * vi ^ 2 * vk ^ 2 * c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_four, block4Matrix, Matrix.of_apply]
  ring

private theorem abs_inner_trigPairHessian_le {n_b n_g n_ℓ : ℕ} (a b : ℝ) (i k : Fin (n_b + 1))
    {z : LiftedState n_b n_g n_ℓ} {V : ℝ} (_hV0 : 0 ≤ V) (hvi : |z (.v i)| ≤ V)
    (hvk : |z (.v k)| ≤ V) (u : LiftedState n_b n_g n_ℓ) :
    |⟪u, (trigPairHessian a b i k z).toEuclideanLin u⟫_ℝ| ≤
      2 * (1 + V ^ 2) * Real.sqrt (a ^ 2 + b ^ 2) *
        (u (.v i) ^ 2 + busAngle u i ^ 2 + u (.v k) ^ 2 + busAngle u k ^ 2) := by
  let c := trigC a b i k z
  let s := trigS a b i k z
  let B := block4Matrix c s (z (.v i)) (z (.v k))
  let w := block4Vec i k u
  have hvi2 : z (.v i) ^ 2 ≤ V ^ 2 := by
    rw [← sq_abs (z (.v i))]
    exact pow_le_pow_left₀ (abs_nonneg _) hvi 2
  have hvk2 : z (.v k) ^ 2 ≤ V ^ 2 := by
    rw [← sq_abs (z (.v k))]
    exact pow_le_pow_left₀ (abs_nonneg _) hvk 2
  have hcs : c ^ 2 + s ^ 2 = a ^ 2 + b ^ 2 := sq_trigC_add_sq_trigS a b i k z
  have hspec : Matrix.spectralNorm B ≤ 2 * (1 + V ^ 2) * Real.sqrt (a ^ 2 + b ^ 2) := by
    open scoped Matrix.Norms.Frobenius in
    have hF : ‖B‖ ^ 2 ≤ (2 * (1 + V ^ 2) * Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by
      rw [frobenius_sq_block4Matrix, mul_pow, Real.sq_sqrt (by positivity), ← hcs]
      have hmul : z (.v i) ^ 2 * z (.v k) ^ 2 ≤ V ^ 2 * V ^ 2 :=
        mul_le_mul hvi2 hvk2 (sq_nonneg _) (sq_nonneg _)
      nlinarith [sq_nonneg c, sq_nonneg s, sq_nonneg V]
    open scoped Matrix.Norms.Frobenius in
    exact (Matrix.spectralNorm_le_frobenius_norm B).trans
      ((sq_le_sq₀ (norm_nonneg B) (by positivity)).mp hF)
  rw [inner_trigPairHessian_eq_block4]
  calc
    |⟪w, B.toEuclideanLin w⟫_ℝ|
        ≤ ‖w‖ * ‖B.toEuclideanLin w‖ := abs_real_inner_le_norm w (B.toEuclideanLin w)
    _ ≤ ‖w‖ * (Matrix.spectralNorm B * ‖w‖) :=
        mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm B w) (norm_nonneg w)
    _ = Matrix.spectralNorm B * ‖w‖ ^ 2 := by ring
    _ ≤ 2 * (1 + V ^ 2) * Real.sqrt (a ^ 2 + b ^ 2) * ‖w‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hspec (sq_nonneg _)
    _ = 2 * (1 + V ^ 2) * Real.sqrt (a ^ 2 + b ^ 2) *
          (u (.v i) ^ 2 + busAngle u i ^ 2 + u (.v k) ^ 2 + busAngle u k ^ 2) := by
        rw [norm_sq_block4Vec]

end PrivateHelpers

/-! ### 1. Explicit Power-Flow Hessians -/

namespace ACOPFGrid

section Hessians
variable {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)

/-- Rank-1 Hessian `∇^2(G_{ii} v_i^2)` of the active nodal self-admittance term at bus `i`, with
single nonzero entry `2 G_{ii}` in coordinate `(.v i, .v i)`. -/
noncomputable def selfActiveHessian (i : Fin (n_b + 1)) :
    Matrix (LiftedVar n_b n_g n_ℓ) (LiftedVar n_b n_g n_ℓ) ℝ :=
  (2 * grid.G i i) • outerMat (voltVec i) (voltVec i)

/-- Definitional unfolding of `ACOPFGrid.selfActiveHessian` on matrix entries. -/
theorem selfActiveHessian_def (i : Fin (n_b + 1))
    (r s : LiftedVar n_b n_g n_ℓ) :
    grid.selfActiveHessian i r s =
      if r = .v i ∧ s = .v i then 2 * grid.G i i else 0 := by
  simp only [selfActiveHessian, outerMat, voltVec, Matrix.smul_apply, Matrix.of_apply,
    PiLp.single_apply, smul_eq_mul]
  by_cases hr : r = .v i <;> by_cases hs : s = .v i <;> simp [hr, hs]

/-- Symmetry of `selfActiveHessian`. -/
theorem isSymm_selfActiveHessian (i : Fin (n_b + 1)) :
    (grid.selfActiveHessian i).IsSymm := by
  exact (isSymm_outerMat_self _).smul _

/-- Quadratic form of `selfActiveHessian`: `⟪u, (selfActiveHessian i) u⟫ = 2 G_{ii} u_{v_i}^2`. -/
@[simp]
theorem inner_selfActiveHessian_apply (i : Fin (n_b + 1))
    (u : LiftedState n_b n_g n_ℓ) :
    ⟪u, (grid.selfActiveHessian i).toEuclideanLin u⟫_ℝ = 2 * grid.G i i * u (.v i) ^ 2 := by
  rw [selfActiveHessian, map_smul, LinearMap.smul_apply, inner_smul_right,
    inner_outerMat_toEuclideanLin, inner_voltVec]
  ring

/-- Rank-1 Hessian `∇^2(-B_{ii} v_i^2)` of the reactive nodal self-admittance term at bus `i`,
with single nonzero entry `-2 B_{ii}` in coordinate `(.v i, .v i)`. -/
noncomputable def selfReactiveHessian (i : Fin (n_b + 1)) :
    Matrix (LiftedVar n_b n_g n_ℓ) (LiftedVar n_b n_g n_ℓ) ℝ :=
  (-2 * grid.B i i) • outerMat (voltVec i) (voltVec i)

/-- Definitional unfolding of `ACOPFGrid.selfReactiveHessian` on matrix entries. -/
theorem selfReactiveHessian_def (i : Fin (n_b + 1))
    (r s : LiftedVar n_b n_g n_ℓ) :
    grid.selfReactiveHessian i r s =
      if r = .v i ∧ s = .v i then -2 * grid.B i i else 0 := by
  simp only [selfReactiveHessian, outerMat, voltVec, Matrix.smul_apply, Matrix.of_apply,
    PiLp.single_apply, smul_eq_mul]
  by_cases hr : r = .v i <;> by_cases hs : s = .v i <;> simp [hr, hs]

/-- Symmetry of `selfReactiveHessian`. -/
theorem isSymm_selfReactiveHessian (i : Fin (n_b + 1)) :
    (grid.selfReactiveHessian i).IsSymm := by
  exact (isSymm_outerMat_self _).smul _

/-- Quadratic form of `selfReactiveHessian`:
`⟪u, (selfReactiveHessian i) u⟫ = -2 B_{ii} u_{v_i}^2`. -/
@[simp]
theorem inner_selfReactiveHessian_apply (i : Fin (n_b + 1))
    (u : LiftedState n_b n_g n_ℓ) :
    ⟪u, (grid.selfReactiveHessian i).toEuclideanLin u⟫_ℝ = -2 * grid.B i i * u (.v i) ^ 2 := by
  rw [selfReactiveHessian, map_smul, LinearMap.smul_apply, inner_smul_right,
    inner_outerMat_toEuclideanLin, inner_voltVec]
  ring

/-- Symmetric Hessian matrix of the pairwise active power-flow term
`v_i v_k (G_{ik} cos θ_{ik} + B_{ik} sin θ_{ik})` at lifted state `z`. -/
noncomputable def pairActiveHessian (i k : Fin (n_b + 1)) (z : LiftedState n_b n_g n_ℓ) :
    Matrix (LiftedVar n_b n_g n_ℓ) (LiftedVar n_b n_g n_ℓ) ℝ :=
  trigPairHessian (grid.G i k) (grid.B i k) i k z

/-- Symmetry of `pairActiveHessian`. -/
theorem isSymm_pairActiveHessian (i k : Fin (n_b + 1)) (z : LiftedState n_b n_g n_ℓ) :
    (grid.pairActiveHessian i k z).IsSymm := by
  exact isSymm_trigPairHessian _ _ i k z

@[simp]
theorem pairActiveHessian_self (i : Fin (n_b + 1)) (z : LiftedState n_b n_g n_ℓ) :
    grid.pairActiveHessian i i z = grid.selfActiveHessian i := by
  exact trigPairHessian_self (grid.G i i) (grid.B i i) i z

/-- Symmetric Hessian matrix of the pairwise reactive power-flow term
`v_i v_k (G_{ik} sin θ_{ik} - B_{ik} cos θ_{ik})` at lifted state `z`. -/
noncomputable def pairReactiveHessian (i k : Fin (n_b + 1)) (z : LiftedState n_b n_g n_ℓ) :
    Matrix (LiftedVar n_b n_g n_ℓ) (LiftedVar n_b n_g n_ℓ) ℝ :=
  trigPairHessian (-grid.B i k) (grid.G i k) i k z

/-- Symmetry of `pairReactiveHessian`. -/
theorem isSymm_pairReactiveHessian (i k : Fin (n_b + 1)) (z : LiftedState n_b n_g n_ℓ) :
    (grid.pairReactiveHessian i k z).IsSymm := by
  exact isSymm_trigPairHessian _ _ i k z

@[simp]
theorem pairReactiveHessian_self (i : Fin (n_b + 1)) (z : LiftedState n_b n_g n_ℓ) :
    grid.pairReactiveHessian i i z = grid.selfReactiveHessian i := by
  rw [pairReactiveHessian, trigPairHessian_self, selfReactiveHessian]
  ring_nf

/-- Explicit symmetric Hessian matrix `∇^2 g̃_j(z)` of the `j`-th lifted equality constraint at
state `z`, decomposed into diagonal self-terms and off-diagonal branch cross-terms. -/
noncomputable def tildeGHessian (j : EqConIdx n_b n_ℓ) (z : LiftedState n_b n_g n_ℓ) :
    Matrix (LiftedVar n_b n_g n_ℓ) (LiftedVar n_b n_g n_ℓ) ℝ :=
  match j with
  | .pFlowDef ℓ => -grid.pairActiveHessian (grid.branchSrc ℓ) (grid.branchDst ℓ) z
  | .qFlowDef ℓ => -grid.pairReactiveHessian (grid.branchSrc ℓ) (grid.branchDst ℓ) z
  | .pBalance i =>
      -(grid.selfActiveHessian i + ∑ k ∈ Finset.univ.erase i, grid.pairActiveHessian i k z)
  | .qBalance i =>
      -(grid.selfReactiveHessian i + ∑ k ∈ Finset.univ.erase i, grid.pairReactiveHessian i k z)

@[simp]
theorem tildeGHessian_pFlowDef (ℓ : Fin n_ℓ) (z : LiftedState n_b n_g n_ℓ) :
    grid.tildeGHessian (.pFlowDef ℓ) z =
      -grid.pairActiveHessian (grid.branchSrc ℓ) (grid.branchDst ℓ) z := by rfl

@[simp]
theorem tildeGHessian_qFlowDef (ℓ : Fin n_ℓ) (z : LiftedState n_b n_g n_ℓ) :
    grid.tildeGHessian (.qFlowDef ℓ) z =
      -grid.pairReactiveHessian (grid.branchSrc ℓ) (grid.branchDst ℓ) z := by rfl

@[simp]
theorem tildeGHessian_pBalance (i : Fin (n_b + 1)) (z : LiftedState n_b n_g n_ℓ) :
    grid.tildeGHessian (.pBalance i) z =
      -(grid.selfActiveHessian i + ∑ k ∈ Finset.univ.erase i, grid.pairActiveHessian i k z) := by
  rfl

@[simp]
theorem tildeGHessian_qBalance (i : Fin (n_b + 1)) (z : LiftedState n_b n_g n_ℓ) :
    grid.tildeGHessian (.qBalance i) z =
      -(grid.selfReactiveHessian i +
        ∑ k ∈ Finset.univ.erase i, grid.pairReactiveHessian i k z) := by rfl

/-- Symmetry of the Hessian matrix `∇^2 g̃_j(z)` for every equality constraint `j`. -/
theorem isSymm_tildeGHessian (j : EqConIdx n_b n_ℓ) (z : LiftedState n_b n_g n_ℓ) :
    (grid.tildeGHessian j z).IsSymm := by
  cases j with
  | pFlowDef ℓ => exact (grid.isSymm_pairActiveHessian _ _ z).neg
  | qFlowDef ℓ => exact (grid.isSymm_pairReactiveHessian _ _ z).neg
  | pBalance i =>
      refine Matrix.IsSymm.neg ((grid.isSymm_selfActiveHessian i).add ?_)
      rw [Matrix.IsSymm, Matrix.transpose_sum]
      exact Finset.sum_congr rfl fun k _ ↦ grid.isSymm_pairActiveHessian i k z
  | qBalance i =>
      refine Matrix.IsSymm.neg ((grid.isSymm_selfReactiveHessian i).add ?_)
      rw [Matrix.IsSymm, Matrix.transpose_sum]
      exact Finset.sum_congr rfl fun k _ ↦ grid.isSymm_pairReactiveHessian i k z

/-! ### 2. Second-Order Directional Lagrange Taylor Expansion and Pairwise Bounds -/

private theorem pairActiveFlow_eq_trigPairVal (i k : Fin (n_b + 1))
    (z : LiftedState n_b n_g n_ℓ) :
    grid.pairActiveFlow (fun m ↦ z (.v m)) (busAngle z) i k =
      trigPairVal (grid.G i k) (grid.B i k) i k z := by
  rw [pairActiveFlow_def, trigPairVal, trigC]

private theorem pairReactiveFlow_eq_trigPairVal (i k : Fin (n_b + 1))
    (z : LiftedState n_b n_g n_ℓ) :
    grid.pairReactiveFlow (fun m ↦ z (.v m)) (busAngle z) i k =
      trigPairVal (-grid.B i k) (grid.G i k) i k z := by
  rw [pairReactiveFlow_def, trigPairVal, trigC]
  ring

/-- Second-order directional Taylor expansion with Lagrange remainder for each lifted equality
constraint `g̃_j`: for any `ξ, ζ ∈ LiftedState n_b n_g n_ℓ`, there exists a point
`z_j ∈ segment ℝ ξ ζ` such that
`g̃_j(ζ) = g̃_j(ξ) + ⟪∇g̃_j(ξ), ζ - ξ⟫ + (1 / 2) ⟪ζ - ξ, ∇^2 g̃_j(z_j) (ζ - ξ)⟫`. -/
theorem exists_taylor_tildeG_on_segment (j : EqConIdx n_b n_ℓ)
    (ξ ζ : LiftedState n_b n_g n_ℓ) :
    ∃ z ∈ segment ℝ ξ ζ,
      grid.tildeG j ζ =
        grid.tildeG j ξ + ⟪∇ (grid.tildeG j) ξ, ζ - ξ⟫_ℝ +
          (1 / 2 : ℝ) * ⟪ζ - ξ, (grid.tildeGHessian j z).toEuclideanLin (ζ - ξ)⟫_ℝ := by
  let d := ζ - ξ
  let φ : ℝ → ℝ := fun t ↦ grid.tildeG j (ξ + t • d)
  have hφ0 : φ 0 = grid.tildeG j ξ := by simp [φ]
  have hφ1 : φ 1 = grid.tildeG j ζ := by simp [φ, d]
  have hdiffG := (grid.differentiable_tildeG j) ξ
  have hex : ∃ φ' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt φ (φ' t) t) ∧
      (∀ t : ℝ, HasDerivAt φ'
        ⟪d, (grid.tildeGHessian j (ξ + t • d)).toEuclideanLin d⟫_ℝ t) := by
    cases j with
    | pFlowDef ℓ =>
        let s0 := grid.branchSrc ℓ
        let d0 := grid.branchDst ℓ
        refine ⟨fun t ↦ d (.pFlow ℓ) -
            trigPairDeriv1 (grid.G s0 d0) (grid.B s0 d0) s0 d0 (ξ + t • d) d, ?_, ?_⟩
        · intro t
          have hfun : φ = fun s ↦ (ξ + s • d) (.pFlow ℓ) -
              trigPairVal (grid.G s0 d0) (grid.B s0 d0) s0 d0 (ξ + s • d) := by
            ext s
            dsimp only [φ, s0, d0]
            rw [tildeG_pFlowDef, branchActiveFlow_def, grid.pairActiveFlow_eq_trigPairVal]
          rw [hfun]
          exact (hasDerivAt_line_coord ξ d (.pFlow ℓ) t).sub
            (hasDerivAt_trigPairVal_line _ _ s0 d0 ξ d t)
        · intro t
          have h2 := (hasDerivAt_const t (d (.pFlow ℓ))).sub
            (hasDerivAt_trigPairDeriv1_line (grid.G s0 d0) (grid.B s0 d0) s0 d0 ξ d t)
          refine h2.congr_deriv ?_
          rw [tildeGHessian_pFlowDef, pairActiveHessian, map_neg, LinearMap.neg_apply,
            inner_neg_right, zero_sub]
    | qFlowDef ℓ =>
        let s0 := grid.branchSrc ℓ
        let d0 := grid.branchDst ℓ
        refine ⟨fun t ↦ d (.qFlow ℓ) -
            trigPairDeriv1 (-grid.B s0 d0) (grid.G s0 d0) s0 d0 (ξ + t • d) d, ?_, ?_⟩
        · intro t
          have hfun : φ = fun s ↦ (ξ + s • d) (.qFlow ℓ) -
              trigPairVal (-grid.B s0 d0) (grid.G s0 d0) s0 d0 (ξ + s • d) := by
            ext s
            dsimp only [φ, s0, d0]
            rw [tildeG_qFlowDef, branchReactiveFlow_def, grid.pairReactiveFlow_eq_trigPairVal]
          rw [hfun]
          exact (hasDerivAt_line_coord ξ d (.qFlow ℓ) t).sub
            (hasDerivAt_trigPairVal_line _ _ s0 d0 ξ d t)
        · intro t
          have h2 := (hasDerivAt_const t (d (.qFlow ℓ))).sub
            (hasDerivAt_trigPairDeriv1_line (-grid.B s0 d0) (grid.G s0 d0) s0 d0 ξ d t)
          refine h2.congr_deriv ?_
          rw [tildeGHessian_qFlowDef, pairReactiveHessian, map_neg, LinearMap.neg_apply,
            inner_neg_right, zero_sub]
    | pBalance i =>
        let cGen : ℝ := grid.busGenSum (fun g ↦ d (.pGen g)) i
        refine ⟨fun t ↦ cGen -
            ∑ k : Fin (n_b + 1),
              trigPairDeriv1 (grid.G i k) (grid.B i k) i k (ξ + t • d) d, ?_, ?_⟩
        · intro t
          have hfun : φ = fun s ↦
              (grid.busGenSum (fun g ↦ ξ (.pGen g)) i + s * cGen - grid.pDemand i) -
                ∑ k : Fin (n_b + 1),
                  trigPairVal (grid.G i k) (grid.B i k) i k (ξ + s • d) := by
            ext s
            dsimp only [φ]
            rw [tildeG_pBalance, nodalActiveInjection_def]
            simp_rw [grid.pairActiveFlow_eq_trigPairVal]
            simp only [busGenSum_def, cGen, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              Finset.mul_sum]
            have hite : ∀ g : Fin n_g,
                (if grid.genBus g = i then ξ (.pGen g) + s * d (.pGen g) else 0) =
                  (if grid.genBus g = i then ξ (.pGen g) else 0) +
                    s * (if grid.genBus g = i then d (.pGen g) else 0) := by
              intro g; split_ifs <;> ring
            simp only [hite, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hfun]
          have hlin : HasDerivAt
              (fun s : ℝ ↦ grid.busGenSum (fun g ↦ ξ (.pGen g)) i + s * cGen - grid.pDemand i)
              cGen t := by
            simpa using (((hasDerivAt_id t).mul_const cGen).const_add
              (grid.busGenSum (fun g ↦ ξ (.pGen g)) i)).sub_const (grid.pDemand i)
          have hsum := HasDerivAt.sum fun k (_ : k ∈ (Finset.univ : Finset (Fin (n_b + 1)))) ↦
            hasDerivAt_trigPairVal_line (grid.G i k) (grid.B i k) i k ξ d t
          have hsum' : HasDerivAt
              (fun s : ℝ ↦
                ∑ k : Fin (n_b + 1), trigPairVal (grid.G i k) (grid.B i k) i k (ξ + s • d))
              (∑ k : Fin (n_b + 1),
                trigPairDeriv1 (grid.G i k) (grid.B i k) i k (ξ + t • d) d) t := by
            rw [show (fun s : ℝ ↦ ∑ k : Fin (n_b + 1),
                trigPairVal (grid.G i k) (grid.B i k) i k (ξ + s • d)) =
                ∑ k : Fin (n_b + 1), fun s : ℝ ↦
                  trigPairVal (grid.G i k) (grid.B i k) i k (ξ + s • d) from by
              ext s; simp only [Finset.sum_apply]]
            exact hsum
          exact hlin.sub hsum'
        · intro t
          have hsum := HasDerivAt.sum fun k (_ : k ∈ (Finset.univ : Finset (Fin (n_b + 1)))) ↦
            hasDerivAt_trigPairDeriv1_line (grid.G i k) (grid.B i k) i k ξ d t
          have hsum' : HasDerivAt
              (fun s : ℝ ↦
                ∑ k : Fin (n_b + 1), trigPairDeriv1 (grid.G i k) (grid.B i k) i k (ξ + s • d) d)
              (∑ k : Fin (n_b + 1),
                ⟪d, (trigPairHessian (grid.G i k) (grid.B i k) i k (ξ + t • d)).toEuclideanLin
                  d⟫_ℝ) t := by
            rw [show (fun s : ℝ ↦ ∑ k : Fin (n_b + 1),
                trigPairDeriv1 (grid.G i k) (grid.B i k) i k (ξ + s • d) d) =
                ∑ k : Fin (n_b + 1), fun s : ℝ ↦
                  trigPairDeriv1 (grid.G i k) (grid.B i k) i k (ξ + s • d) d from by
              ext s; simp only [Finset.sum_apply]]
            exact hsum
          have h2 := (hasDerivAt_const t cGen).sub hsum'
          refine h2.congr_deriv ?_
          have hsum_eq :
              grid.selfActiveHessian i +
                (∑ k ∈ Finset.univ.erase i, grid.pairActiveHessian i k (ξ + t • d)) =
                ∑ k : Fin (n_b + 1), grid.pairActiveHessian i k (ξ + t • d) := by
            rw [← grid.pairActiveHessian_self i (ξ + t • d)]
            exact Finset.add_sum_erase Finset.univ
              (fun k ↦ grid.pairActiveHessian i k (ξ + t • d)) (Finset.mem_univ i)
          rw [tildeGHessian_pBalance, hsum_eq, map_neg, map_sum, LinearMap.neg_apply,
            LinearMap.sum_apply, inner_neg_right, inner_sum, zero_sub]
          rfl
    | qBalance i =>
        let cGen : ℝ := grid.busGenSum (fun g ↦ d (.qGen g)) i
        refine ⟨fun t ↦ cGen -
            ∑ k : Fin (n_b + 1),
              trigPairDeriv1 (-grid.B i k) (grid.G i k) i k (ξ + t • d) d, ?_, ?_⟩
        · intro t
          have hfun : φ = fun s ↦
              (grid.busGenSum (fun g ↦ ξ (.qGen g)) i + s * cGen - grid.qDemand i) -
                ∑ k : Fin (n_b + 1),
                  trigPairVal (-grid.B i k) (grid.G i k) i k (ξ + s • d) := by
            ext s
            dsimp only [φ]
            rw [tildeG_qBalance, nodalReactiveInjection_def]
            simp_rw [grid.pairReactiveFlow_eq_trigPairVal]
            simp only [busGenSum_def, cGen, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              Finset.mul_sum]
            have hite : ∀ g : Fin n_g,
                (if grid.genBus g = i then ξ (.qGen g) + s * d (.qGen g) else 0) =
                  (if grid.genBus g = i then ξ (.qGen g) else 0) +
                    s * (if grid.genBus g = i then d (.qGen g) else 0) := by
              intro g; split_ifs <;> ring
            simp only [hite, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hfun]
          have hlin : HasDerivAt
              (fun s : ℝ ↦ grid.busGenSum (fun g ↦ ξ (.qGen g)) i + s * cGen - grid.qDemand i)
              cGen t := by
            simpa using (((hasDerivAt_id t).mul_const cGen).const_add
              (grid.busGenSum (fun g ↦ ξ (.qGen g)) i)).sub_const (grid.qDemand i)
          have hsum := HasDerivAt.sum fun k (_ : k ∈ (Finset.univ : Finset (Fin (n_b + 1)))) ↦
            hasDerivAt_trigPairVal_line (-grid.B i k) (grid.G i k) i k ξ d t
          have hsum' : HasDerivAt
              (fun s : ℝ ↦
                ∑ k : Fin (n_b + 1), trigPairVal (-grid.B i k) (grid.G i k) i k (ξ + s • d))
              (∑ k : Fin (n_b + 1),
                trigPairDeriv1 (-grid.B i k) (grid.G i k) i k (ξ + t • d) d) t := by
            rw [show (fun s : ℝ ↦ ∑ k : Fin (n_b + 1),
                trigPairVal (-grid.B i k) (grid.G i k) i k (ξ + s • d)) =
                ∑ k : Fin (n_b + 1), fun s : ℝ ↦
                  trigPairVal (-grid.B i k) (grid.G i k) i k (ξ + s • d) from by
              ext s; simp only [Finset.sum_apply]]
            exact hsum
          exact hlin.sub hsum'
        · intro t
          have hsum := HasDerivAt.sum fun k (_ : k ∈ (Finset.univ : Finset (Fin (n_b + 1)))) ↦
            hasDerivAt_trigPairDeriv1_line (-grid.B i k) (grid.G i k) i k ξ d t
          have hsum' : HasDerivAt
              (fun s : ℝ ↦
                ∑ k : Fin (n_b + 1), trigPairDeriv1 (-grid.B i k) (grid.G i k) i k (ξ + s • d) d)
              (∑ k : Fin (n_b + 1),
                ⟪d, (trigPairHessian (-grid.B i k) (grid.G i k) i k (ξ + t • d)).toEuclideanLin
                  d⟫_ℝ) t := by
            rw [show (fun s : ℝ ↦ ∑ k : Fin (n_b + 1),
                trigPairDeriv1 (-grid.B i k) (grid.G i k) i k (ξ + s • d) d) =
                ∑ k : Fin (n_b + 1), fun s : ℝ ↦
                  trigPairDeriv1 (-grid.B i k) (grid.G i k) i k (ξ + s • d) d from by
              ext s; simp only [Finset.sum_apply]]
            exact hsum
          have h2 := (hasDerivAt_const t cGen).sub hsum'
          refine h2.congr_deriv ?_
          have hsum_eq :
              grid.selfReactiveHessian i +
                (∑ k ∈ Finset.univ.erase i, grid.pairReactiveHessian i k (ξ + t • d)) =
                ∑ k : Fin (n_b + 1), grid.pairReactiveHessian i k (ξ + t • d) := by
            rw [← grid.pairReactiveHessian_self i (ξ + t • d)]
            exact Finset.add_sum_erase Finset.univ
              (fun k ↦ grid.pairReactiveHessian i k (ξ + t • d)) (Finset.mem_univ i)
          rw [tildeGHessian_qBalance, hsum_eq, map_neg, map_sum, LinearMap.neg_apply,
            LinearMap.sum_apply, inner_neg_right, inner_sum, zero_sub]
          rfl
  rcases hex with ⟨φ', hφ, hφ'⟩
  obtain ⟨c, hc, htaylor⟩ := exists_lagrange_taylor_two hφ hφ'
  refine ⟨ξ + c • d, add_smul_sub_mem_segment ξ ζ hc, ?_⟩
  have hgrad0 : ⟪∇ (grid.tildeG j) ξ, d⟫_ℝ = φ' 0 :=
    inner_gradient_eq_deriv_zero hdiffG (hφ 0)
  rw [← hφ1, ← hφ0, hgrad0]
  exact htaylor

/-- Quadratic-form bound for the active pairwise Hessian `pairActiveHessian i k z` whenever
`|z (.v i)| ≤ grid.vUpperMax` and `|z (.v k)| ≤ grid.vUpperMax`. -/
theorem abs_inner_pairActiveHessian_le {i k : Fin (n_b + 1)} {z : LiftedState n_b n_g n_ℓ}
    (hvi : |z (.v i)| ≤ grid.vUpperMax) (hvk : |z (.v k)| ≤ grid.vUpperMax)
    (u : LiftedState n_b n_g n_ℓ) :
    |⟪u, (grid.pairActiveHessian i k z).toEuclideanLin u⟫_ℝ| ≤
      2 * (1 + grid.vUpperMax ^ 2) * grid.admittanceMag i k *
        (u (.v i) ^ 2 + busAngle u i ^ 2 + u (.v k) ^ 2 + busAngle u k ^ 2) := by
  simpa only [pairActiveHessian, admittanceMag_def] using
    abs_inner_trigPairHessian_le (grid.G i k) (grid.B i k) i k grid.vUpperMax_nonneg hvi hvk u

/-- Quadratic-form bound for the reactive pairwise Hessian `pairReactiveHessian i k z` whenever
`|z (.v i)| ≤ grid.vUpperMax` and `|z (.v k)| ≤ grid.vUpperMax`. -/
theorem abs_inner_pairReactiveHessian_le {i k : Fin (n_b + 1)} {z : LiftedState n_b n_g n_ℓ}
    (hvi : |z (.v i)| ≤ grid.vUpperMax) (hvk : |z (.v k)| ≤ grid.vUpperMax)
    (u : LiftedState n_b n_g n_ℓ) :
    |⟪u, (grid.pairReactiveHessian i k z).toEuclideanLin u⟫_ℝ| ≤
      2 * (1 + grid.vUpperMax ^ 2) * grid.admittanceMag i k *
        (u (.v i) ^ 2 + busAngle u i ^ 2 + u (.v k) ^ 2 + busAngle u k ^ 2) := by
  have hmag : Real.sqrt ((-grid.B i k) ^ 2 + grid.G i k ^ 2) = grid.admittanceMag i k := by
    rw [admittanceMag_def]; congr 1; ring
  simpa only [pairReactiveHessian, hmag] using
    abs_inner_trigPairHessian_le (-grid.B i k) (grid.G i k) i k grid.vUpperMax_nonneg hvi hvk u

end Hessians

end ACOPFGrid

end Papers.arxiv_2609_30173
