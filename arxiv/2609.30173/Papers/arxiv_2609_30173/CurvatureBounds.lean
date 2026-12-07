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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2609_30173.PowerFlowTaylor

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Papers.arxiv_2609_30173.ExactPenalty

/-!
# Convexity of Lifted Inequalities and Weighted Hessian Curvature Bounds

Second-order geometry and curvature estimates for the lifted AC-OPF constraints in
`arXiv:2609.30173v2`:

1. **Convexity of lifted inequalities `tildeH`**: global convexity of every component `h̃_k`,
   first-order gradient inequality `⟪∇h̃_k(ξ), ζ - ξ⟫ ≤ h̃_k(ζ) - h̃_k(ξ)`, and nonpositivity under
   complementary slackness at feasible points.
2. **Voltage box bounds and branch-to-bus admittance regrouping**: voltage magnitude bounds along
   line segments between feasible states, exact undirected branch-to-bus admittance summation, and
   Euclidean norm dominance over `(v, θ)` coordinates.
3. **Pairwise and self Hessian bounds**: spectral-norm bounds for pairwise branch Hessians
   `pairActiveHessian` / `pairReactiveHessian` and quadratic-form bounds for self-admittance terms.
4. **Weighted Hessian operator-norm bounds**: sharp arbitrary-`v̄` curvature bound
   `sharpCurvatureBound`, diagonal shunt dominance criteria, and operator-norm bounds with
   `curvatureBound` (for `v̄ ≤ 2` and off-diagonal dominance) and
   `kappaFactor * maxFullAdmittanceSum` (for `v̄ ≤ 2` and arbitrary diagonal shunts).

## Main declarations

- `Papers.arxiv_2609_30173.ACOPFGrid.convexOn_tildeH`, `inner_gradient_tildeH_le_sub`,
  `inner_gradient_tildeH_nonpos_of_compl`
- `Papers.arxiv_2609_30173.ACOPFGrid.voltage_bounds_of_mem_feasibleSet`,
  `voltage_bounds_on_segment`, `sum_branchAdmittanceMag_mul_add`,
  `Papers.arxiv_2609_30173.sum_v_sq_add_busAngle_sq_le_norm_sq`
- `Papers.arxiv_2609_30173.ACOPFGrid.spectralNorm_pairActiveHessian_le`,
  `spectralNorm_pairReactiveHessian_le`, `abs_inner_selfActiveHessian_le`,
  `abs_inner_selfReactiveHessian_le`, `abs_weighted_selfHessian_le`
- `Papers.arxiv_2609_30173.ACOPFGrid.admittanceMag_self_le_of_zero`,
  `admittanceMag_self_le_of_zero_shunt`,
  `abs_inner_sum_tildeGHessian_le_sharpCurvatureBound`,
  `spectralNorm_sum_tildeGHessian_le_sharpCurvatureBound`,
  `abs_inner_sum_tildeGHessian_le_kappa_fullAdmittance`,
  `spectralNorm_sum_tildeGHessian_le_kappa_fullAdmittance`,
  `abs_inner_sum_tildeGHessian_le_curvatureBound`,
  `spectralNorm_sum_tildeGHessian_le_curvatureBound`

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.30173v2`):

- `\label{sec:theoretical}` (convexity of `h̃`) and Appendix A.3 (`main.tex:1977-1980`):
  `convexOn_tildeH`, `inner_gradient_tildeH_le_sub`, `inner_gradient_tildeH_nonpos_of_compl`.
- Appendix A.3 (`main.tex:2041-2083`), and `\label{eq:Mdelta}`:
  `spectralNorm_pairActiveHessian_le`, `spectralNorm_pairReactiveHessian_le`,
  `abs_inner_selfActiveHessian_le`, `abs_inner_selfReactiveHessian_le`,
  `sum_branchAdmittanceMag_mul_add`, `abs_inner_sum_tildeGHessian_le_sharpCurvatureBound`,
  `spectralNorm_sum_tildeGHessian_le_sharpCurvatureBound`,
  `abs_inner_sum_tildeGHessian_le_kappa_fullAdmittance`,
  `spectralNorm_sum_tildeGHessian_le_kappa_fullAdmittance`,
  `abs_inner_sum_tildeGHessian_le_curvatureBound`,
  `spectralNorm_sum_tildeGHessian_le_curvatureBound`.

## Formalization Notes

See `Papers/arxiv_2609_30173/README.md` (`## Formalization Notes`) regarding the explicit
voltage cap `vUpperMax ≤ 2` and diagonal self-admittance dominance in `curvatureBound`.
-/

public section

namespace Papers.arxiv_2609_30173

open scoped BigOperators Gradient InnerProductSpace Matrix

/-! ### Private Calculus, Spectral-Norm, and Numerical Comparison Helpers -/

section PrivateHelpers

private theorem hasDerivAt_line_coord {n_b n_g n_ℓ : ℕ} (ξ d : LiftedState n_b n_g n_ℓ)
    (v : LiftedVar n_b n_g n_ℓ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (ξ + s • d) v) (d v) t := by
  have h : (fun s : ℝ ↦ (ξ + s • d) v) = fun s : ℝ ↦ ξ v + s * d v := by
    ext s; simp
  rw [h]
  simpa using ((hasDerivAt_id t).mul_const (d v)).const_add (ξ v)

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

private theorem spectralNorm_le_of_isSymm_abs_inner_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} {C : ℝ} (hSymm : H.IsSymm) (hC : 0 ≤ C)
    (hQuad : ∀ u : EuclideanSpace ℝ ι, |⟪u, H.toEuclideanLin u⟫_ℝ| ≤ C * ‖u‖ ^ 2) :
    Matrix.spectralNorm H ≤ C := by
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    LinearMap.toContinuousLinearMap H.toEuclideanLin
  have hTsym : T.IsSymmetric := by
    intro x y
    have hconj : Hᴴ = H := by
      ext r s
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hSymm r) s
    change ⟪H.toEuclideanLin x, y⟫_ℝ = ⟪x, H.toEuclideanLin y⟫_ℝ
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hconj]
  rw [Matrix.spectralNorm_def]
  change ‖T‖ ≤ C
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient (𝕜 := ℝ) (T := T) hTsym]
  refine ciSup_le fun x ↦ ?_
  by_cases hx : 0 < ‖x‖ ^ 2
  · rw [ContinuousLinearMap.rayleighQuotient, abs_div, abs_of_pos hx, div_le_iff₀ hx]
    have hinner : T.reApplyInnerSelf x = ⟪x, H.toEuclideanLin x⟫_ℝ := by
      simp [ContinuousLinearMap.reApplyInnerSelf_apply, T, real_inner_comm]
    rw [hinner]
    exact hQuad x
  · have hx0 : x = 0 := by
      by_contra hne
      exact hx (pow_pos (norm_pos_iff.mpr hne) 2)
    simpa [hx0] using hC

private theorem sq_convex_comb_le {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
  have hdiff : 0 ≤ a * b * (u - v) ^ 2 := by positivity
  have hid : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 =
      (1 - (a + b)) * (a * u ^ 2 + b * v ^ 2) + a * b * (u - v) ^ 2 := by ring
  rw [hab, sub_self, zero_mul, zero_add] at hid
  linarith

private theorem two_mul_sqrt_six_mul_one_add_sq_add_two_le {v : ℝ} (hv0 : 0 ≤ v) (hv2 : v ≤ 2) :
    2 * Real.sqrt 6 * (1 + v ^ 2) + 2 ≤ 10 * (1 + v) := by
  have hsqrt : Real.sqrt 6 ≤ 5 / 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have h1 : 0 ≤ 1 + v ^ 2 := by positivity
  have h2 : 0 ≤ v * (2 - v) := mul_nonneg hv0 (by linarith)
  nlinarith

private theorem two_mul_sqrt_six_mul_one_add_sq_le {v : ℝ} (hv0 : 0 ≤ v) (hv2 : v ≤ 2) :
    2 * Real.sqrt 6 * (1 + v ^ 2) ≤ 10 * (1 + v) := by
  linarith [two_mul_sqrt_six_mul_one_add_sq_add_two_le hv0 hv2]

end PrivateHelpers

/-! ### 1. Convexity and First-Order Gradient Bounds for `tildeH` -/

namespace ACOPFGrid

section ConvexIneq
variable {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)

/-- Every component `h̃_k` of the lifted inequality constraint vector is globally convex on
`LiftedState n_b n_g n_ℓ`. -/
theorem convexOn_tildeH (k : IneqConIdx n_b n_g n_ℓ) :
    ConvexOn ℝ Set.univ (grid.tildeH k) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  cases k with
  | pGenLower g =>
      simp only [tildeH_pGenLower, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hc : a * grid.pGenMin g + b * grid.pGenMin g = grid.pGenMin g := by
        rw [← add_mul, hab, one_mul]
      linarith
  | pGenUpper g =>
      simp only [tildeH_pGenUpper, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hc : a * grid.pGenMax g + b * grid.pGenMax g = grid.pGenMax g := by
        rw [← add_mul, hab, one_mul]
      linarith
  | qGenLower g =>
      simp only [tildeH_qGenLower, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hc : a * grid.qGenMin g + b * grid.qGenMin g = grid.qGenMin g := by
        rw [← add_mul, hab, one_mul]
      linarith
  | qGenUpper g =>
      simp only [tildeH_qGenUpper, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hc : a * grid.qGenMax g + b * grid.qGenMax g = grid.qGenMax g := by
        rw [← add_mul, hab, one_mul]
      linarith
  | vLower i =>
      simp only [tildeH_vLower, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hc : a * grid.vMin i + b * grid.vMin i = grid.vMin i := by
        rw [← add_mul, hab, one_mul]
      linarith
  | vUpper i =>
      simp only [tildeH_vUpper, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hc : a * grid.vMax i + b * grid.vMax i = grid.vMax i := by
        rw [← add_mul, hab, one_mul]
      linarith
  | branchApparent ℓ =>
      simp only [tildeH_branchApparent, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hp := sq_convex_comb_le ha hb hab (u := x (.pFlow ℓ)) (v := y (.pFlow ℓ))
      have hq := sq_convex_comb_le ha hb hab (u := x (.qFlow ℓ)) (v := y (.qFlow ℓ))
      have hs : a * grid.sMax ℓ ^ 2 + b * grid.sMax ℓ ^ 2 = grid.sMax ℓ ^ 2 := by
        rw [← add_mul, hab, one_mul]
      linarith

private theorem hasDerivAt_const_sub_line_coord {n_b n_g n_ℓ : ℕ}
    (ξ d : LiftedState n_b n_g n_ℓ) (v : LiftedVar n_b n_g n_ℓ) (c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c - (ξ + t • d) v) (-d v) 0 := by
  have hfun : (fun t : ℝ ↦ c - (ξ + t • d) v) = fun t : ℝ ↦ (c - ξ v) + t * (-d v) := by
    ext t; simp; ring
  rw [hfun]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (-d v)).const_add (c - ξ v)

private theorem hasDerivAt_line_coord_sub_const {n_b n_g n_ℓ : ℕ}
    (ξ d : LiftedState n_b n_g n_ℓ) (v : LiftedVar n_b n_g n_ℓ) (c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (ξ + t • d) v - c) (d v) 0 := by
  have hfun : (fun t : ℝ ↦ (ξ + t • d) v - c) = fun t : ℝ ↦ (ξ v - c) + t * d v := by
    ext t; simp; ring
  rw [hfun]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d v)).const_add (ξ v - c)

/-- First-order gradient inequality for the convex lifted inequality constraints:
`⟪∇h̃_k(ξ), ζ - ξ⟫ ≤ h̃_k(ζ) - h̃_k(ξ)`. -/
theorem inner_gradient_tildeH_le_sub (k : IneqConIdx n_b n_g n_ℓ)
    (ξ ζ : LiftedState n_b n_g n_ℓ) :
    ⟪∇ (grid.tildeH k) ξ, ζ - ξ⟫_ℝ ≤ grid.tildeH k ζ - grid.tildeH k ξ := by
  let d := ζ - ξ
  have hf := (grid.differentiable_tildeH k) ξ
  cases k with
  | pGenLower g =>
      have hd : HasDerivAt (fun t : ℝ ↦ grid.tildeH (.pGenLower g) (ξ + t • d))
          (-d (.pGen g)) 0 := by
        simpa only [tildeH_pGenLower] using
          hasDerivAt_const_sub_line_coord ξ d (.pGen g) (grid.pGenMin g)
      rw [inner_gradient_eq_deriv_zero hf hd, tildeH_pGenLower, tildeH_pGenLower]
      simp only [d, PiLp.sub_apply]; linarith
  | pGenUpper g =>
      have hd : HasDerivAt (fun t : ℝ ↦ grid.tildeH (.pGenUpper g) (ξ + t • d))
          (d (.pGen g)) 0 := by
        simpa only [tildeH_pGenUpper] using
          hasDerivAt_line_coord_sub_const ξ d (.pGen g) (grid.pGenMax g)
      rw [inner_gradient_eq_deriv_zero hf hd, tildeH_pGenUpper, tildeH_pGenUpper]
      simp only [d, PiLp.sub_apply]; linarith
  | qGenLower g =>
      have hd : HasDerivAt (fun t : ℝ ↦ grid.tildeH (.qGenLower g) (ξ + t • d))
          (-d (.qGen g)) 0 := by
        simpa only [tildeH_qGenLower] using
          hasDerivAt_const_sub_line_coord ξ d (.qGen g) (grid.qGenMin g)
      rw [inner_gradient_eq_deriv_zero hf hd, tildeH_qGenLower, tildeH_qGenLower]
      simp only [d, PiLp.sub_apply]; linarith
  | qGenUpper g =>
      have hd : HasDerivAt (fun t : ℝ ↦ grid.tildeH (.qGenUpper g) (ξ + t • d))
          (d (.qGen g)) 0 := by
        simpa only [tildeH_qGenUpper] using
          hasDerivAt_line_coord_sub_const ξ d (.qGen g) (grid.qGenMax g)
      rw [inner_gradient_eq_deriv_zero hf hd, tildeH_qGenUpper, tildeH_qGenUpper]
      simp only [d, PiLp.sub_apply]; linarith
  | vLower i =>
      have hd : HasDerivAt (fun t : ℝ ↦ grid.tildeH (.vLower i) (ξ + t • d))
          (-d (.v i)) 0 := by
        simpa only [tildeH_vLower] using
          hasDerivAt_const_sub_line_coord ξ d (.v i) (grid.vMin i)
      rw [inner_gradient_eq_deriv_zero hf hd, tildeH_vLower, tildeH_vLower]
      simp only [d, PiLp.sub_apply]; linarith
  | vUpper i =>
      have hd : HasDerivAt (fun t : ℝ ↦ grid.tildeH (.vUpper i) (ξ + t • d))
          (d (.v i)) 0 := by
        simpa only [tildeH_vUpper] using
          hasDerivAt_line_coord_sub_const ξ d (.v i) (grid.vMax i)
      rw [inner_gradient_eq_deriv_zero hf hd, tildeH_vUpper, tildeH_vUpper]
      simp only [d, PiLp.sub_apply]; linarith
  | branchApparent ℓ =>
      let c0 : ℝ := ξ (.pFlow ℓ) ^ 2 + ξ (.qFlow ℓ) ^ 2 - grid.sMax ℓ ^ 2
      let c1 : ℝ := 2 * ξ (.pFlow ℓ) * d (.pFlow ℓ) + 2 * ξ (.qFlow ℓ) * d (.qFlow ℓ)
      let c2 : ℝ := d (.pFlow ℓ) ^ 2 + d (.qFlow ℓ) ^ 2
      have hd : HasDerivAt (fun t : ℝ ↦ grid.tildeH (.branchApparent ℓ) (ξ + t • d)) c1 0 := by
        have hfun : (fun t : ℝ ↦ grid.tildeH (.branchApparent ℓ) (ξ + t • d)) =
            fun t : ℝ ↦ c0 + (c1 * t + c2 * t ^ 2) := by
          ext t; simp [tildeH_branchApparent, c0, c1, c2]; ring
        rw [hfun]
        have hd1 : HasDerivAt (fun t : ℝ ↦ c1 * t) c1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul c1
        have hd2 : HasDerivAt (fun t : ℝ ↦ c2 * t ^ 2) 0 0 := by
          simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul c2
        simpa [c1] using (hd1.add hd2).const_add c0
      rw [inner_gradient_eq_deriv_zero hf hd, tildeH_branchApparent, tildeH_branchApparent]
      simp only [c1, d, PiLp.sub_apply]
      nlinarith [sq_nonneg (ζ (.pFlow ℓ) - ξ (.pFlow ℓ)), sq_nonneg (ζ (.qFlow ℓ) - ξ (.qFlow ℓ))]

/-- Under complementary slackness `μ_k h̃_k(ξ) = 0`, multiplier nonnegativity `0 ≤ μ_k`, and
feasibility `ζ ∈ F`, the weighted directional term `μ_k ⟪∇h̃_k(ξ), ζ - ξ⟫` is nonpositive. -/
theorem inner_gradient_tildeH_nonpos_of_compl {k : IneqConIdx n_b n_g n_ℓ}
    {ξ ζ : LiftedState n_b n_g n_ℓ} {mu_k : ℝ} (hζ : ζ ∈ grid.feasibleSet)
    (hmu : 0 ≤ mu_k) (hcompl : mu_k * grid.tildeH k ξ = 0) :
    mu_k * ⟪∇ (grid.tildeH k) ξ, ζ - ξ⟫_ℝ ≤ 0 := by
  have hζk : grid.tildeH k ζ ≤ 0 := (grid.mem_feasibleSet_iff.mp hζ).2 k
  have hsub := mul_le_mul_of_nonneg_left (grid.inner_gradient_tildeH_le_sub k ξ ζ) hmu
  have hprod : mu_k * grid.tildeH k ζ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmu hζk
  linarith

end ConvexIneq

/-! ### 2. Voltage Box Convexity and Branch-to-Bus Admittance Regrouping -/

section VoltageAndRegrouping
variable {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)

/-- Any feasible lifted state `x ∈ F` satisfies `0 ≤ x (.v i) ≤ grid.vUpperMax` at every bus `i`. -/
theorem voltage_bounds_of_mem_feasibleSet {x : LiftedState n_b n_g n_ℓ}
    (hx : x ∈ grid.feasibleSet) (i : Fin (n_b + 1)) :
    0 ≤ x (.v i) ∧ x (.v i) ≤ grid.vUpperMax := by
  have hIneq := (grid.mem_feasibleSet_iff.mp hx).2
  have hlow := hIneq (.vLower i)
  have hhigh := hIneq (.vUpper i)
  rw [tildeH_vLower] at hlow
  rw [tildeH_vUpper] at hhigh
  have hvmin : 0 ≤ grid.vMin i := grid.vMin_nonneg i
  have hvmax : grid.vMax i ≤ grid.vUpperMax := grid.le_vUpperMax i
  exact ⟨by linarith, by linarith⟩

/-- Convexity of the voltage box bounds along any segment `[ξ, ζ]` joining two feasible states
`ξ, ζ ∈ F`: every `z ∈ segment ℝ ξ ζ` satisfies `0 ≤ z (.v i) ≤ grid.vUpperMax`,
`|z (.v i)| ≤ grid.vUpperMax`, and `z (.v i) ^ 2 ≤ grid.vUpperMax ^ 2`. -/
theorem voltage_bounds_on_segment {ξ ζ z : LiftedState n_b n_g n_ℓ}
    (hξ : ξ ∈ grid.feasibleSet) (hζ : ζ ∈ grid.feasibleSet) (hz : z ∈ segment ℝ ξ ζ)
    (i : Fin (n_b + 1)) :
    0 ≤ z (.v i) ∧ z (.v i) ≤ grid.vUpperMax ∧
      |z (.v i)| ≤ grid.vUpperMax ∧ z (.v i) ^ 2 ≤ grid.vUpperMax ^ 2 := by
  obtain ⟨hξ0, hξmax⟩ := grid.voltage_bounds_of_mem_feasibleSet hξ i
  obtain ⟨hζ0, hζmax⟩ := grid.voltage_bounds_of_mem_feasibleSet hζ i
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hz0 : 0 ≤ a * ξ (.v i) + b * ζ (.v i) := by positivity
  have hzmax : a * ξ (.v i) + b * ζ (.v i) ≤ grid.vUpperMax := by
    calc
      a * ξ (.v i) + b * ζ (.v i)
          ≤ a * grid.vUpperMax + b * grid.vUpperMax :=
            add_le_add (mul_le_mul_of_nonneg_left hξmax ha) (mul_le_mul_of_nonneg_left hζmax hb)
      _ = (a + b) * grid.vUpperMax := by ring
      _ = grid.vUpperMax := by rw [hab, one_mul]
  have habs : |a * ξ (.v i) + b * ζ (.v i)| ≤ grid.vUpperMax := by
    rwa [abs_of_nonneg hz0]
  have hsq : (a * ξ (.v i) + b * ζ (.v i)) ^ 2 ≤ grid.vUpperMax ^ 2 :=
    pow_le_pow_left₀ hz0 hzmax 2
  exact ⟨hz0, hzmax, habs, hsq⟩

private def branchConnects (ℓ : Fin n_ℓ) (i k : Fin (n_b + 1)) : Prop :=
  (grid.branchSrc ℓ = i ∧ grid.branchDst ℓ = k) ∨ (grid.branchSrc ℓ = k ∧ grid.branchDst ℓ = i)

private instance instDecidableBranchConnects (ℓ : Fin n_ℓ) (i k : Fin (n_b + 1)) :
    Decidable (grid.branchConnects ℓ i k) := by
  unfold branchConnects
  infer_instance

private theorem branchConnects_unique {ℓ₁ ℓ₂ : Fin n_ℓ} {i k : Fin (n_b + 1)}
    (h₁ : grid.branchConnects ℓ₁ i k) (h₂ : grid.branchConnects ℓ₂ i k) : ℓ₁ = ℓ₂ := by
  apply grid.branch_undirected_inj
  have hset₁ : ({grid.branchSrc ℓ₁, grid.branchDst ℓ₁} : Finset (Fin (n_b + 1))) = {i, k} := by
    rcases h₁ with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> simp [h1a, h1b, Finset.pair_comm]
  have hset₂ : ({grid.branchSrc ℓ₂, grid.branchDst ℓ₂} : Finset (Fin (n_b + 1))) = {i, k} := by
    rcases h₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> simp [h2a, h2b, Finset.pair_comm]
  exact hset₁.trans hset₂.symm

private theorem admittanceMag_eq_sum_branchConnects {i k : Fin (n_b + 1)} (hik : i ≠ k) :
    grid.admittanceMag i k =
      ∑ ℓ : Fin n_ℓ, if grid.branchConnects ℓ i k then grid.branchAdmittanceMag ℓ else 0 := by
  by_cases hex : ∃ ℓ : Fin n_ℓ, grid.branchConnects ℓ i k
  · rcases hex with ⟨ℓ₀, hℓ₀⟩
    rw [Finset.sum_eq_single ℓ₀]
    · simp only [hℓ₀, ↓reduceIte, branchAdmittanceMag_def]
      rcases hℓ₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact grid.admittanceMag_symm _ _
    · intro ℓ _ hne
      simp only [ite_eq_right_iff]
      intro hℓ
      exact absurd (grid.branchConnects_unique hℓ hℓ₀) hne
    · intro hmem
      exact absurd (Finset.mem_univ ℓ₀) hmem
  · push Not at hex
    have hzero := grid.offDiag_zero_of_no_branch i k hik hex
    rw [admittanceMag_def, hzero.1, hzero.2]
    have hsum0 : (∑ ℓ : Fin n_ℓ,
        if grid.branchConnects ℓ i k then grid.branchAdmittanceMag ℓ else 0) = 0 :=
      Finset.sum_eq_zero fun ℓ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hex ℓ)
    rw [hsum0]
    simp

private theorem sum_offDiag_admittanceMag_mul (f : Fin (n_b + 1) → Fin (n_b + 1) → ℝ) :
    ∑ i : Fin (n_b + 1), ∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k * f i k =
      ∑ ℓ : Fin n_ℓ,
        grid.branchAdmittanceMag ℓ *
          (f (grid.branchSrc ℓ) (grid.branchDst ℓ) +
            f (grid.branchDst ℓ) (grid.branchSrc ℓ)) := by
  have hlhs :
      ∑ i : Fin (n_b + 1), ∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k * f i k =
        ∑ i : Fin (n_b + 1), ∑ k : Fin (n_b + 1),
          ∑ ℓ : Fin n_ℓ,
            if grid.branchConnects ℓ i k then grid.branchAdmittanceMag ℓ * f i k else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have herase :
        ∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k * f i k =
          ∑ k ∈ Finset.univ.erase i,
            ∑ ℓ : Fin n_ℓ,
              if grid.branchConnects ℓ i k then grid.branchAdmittanceMag ℓ * f i k else 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
      rw [grid.admittanceMag_eq_sum_branchConnects hik, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      split_ifs <;> ring
    rw [herase]
    refine Finset.sum_subset (Finset.erase_subset i Finset.univ) fun k _ hk ↦ ?_
    have hki : k = i := by simpa using hk
    subst hki
    refine Finset.sum_eq_zero fun ℓ _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim <| by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact grid.branch_ne ℓ (h1.trans h2.symm)
  rw [hlhs]
  trans ∑ ℓ : Fin n_ℓ, ∑ i : Fin (n_b + 1), ∑ k : Fin (n_b + 1),
      if grid.branchConnects ℓ i k then grid.branchAdmittanceMag ℓ * f i k else 0
  · trans ∑ i : Fin (n_b + 1), ∑ ℓ : Fin n_ℓ, ∑ k : Fin (n_b + 1),
        if grid.branchConnects ℓ i k then grid.branchAdmittanceMag ℓ * f i k else 0
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    · exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hne : grid.branchSrc ℓ ≠ grid.branchDst ℓ := grid.branch_ne ℓ
    have hinner : ∀ i : Fin (n_b + 1),
        (∑ k : Fin (n_b + 1),
          if grid.branchConnects ℓ i k then grid.branchAdmittanceMag ℓ * f i k else 0) =
          (if i = grid.branchSrc ℓ then
            grid.branchAdmittanceMag ℓ * f (grid.branchSrc ℓ) (grid.branchDst ℓ) else 0) +
          (if i = grid.branchDst ℓ then
            grid.branchAdmittanceMag ℓ * f (grid.branchDst ℓ) (grid.branchSrc ℓ) else 0) := by
      intro i
      by_cases his : i = grid.branchSrc ℓ
      · subst his
        rw [Finset.sum_eq_single (grid.branchDst ℓ)]
        · have hc : grid.branchConnects ℓ (grid.branchSrc ℓ) (grid.branchDst ℓ) := Or.inl ⟨rfl, rfl⟩
          simp [hc, hne]
        · intro k _ hkd
          refine ite_eq_right_iff.mpr fun h ↦ False.elim <| by
            rcases h with ⟨_, rfl⟩ | ⟨_, h2⟩
            · exact hkd rfl
            · exact hne h2.symm
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · by_cases hid : i = grid.branchDst ℓ
        · subst hid
          rw [Finset.sum_eq_single (grid.branchSrc ℓ)]
          · have hc : grid.branchConnects ℓ (grid.branchDst ℓ) (grid.branchSrc ℓ) :=
              Or.inr ⟨rfl, rfl⟩
            simp [hc, his]
          · intro k _ hks
            refine ite_eq_right_iff.mpr fun h ↦ False.elim <| by
              rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hne h1
              · exact hks h1.symm
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp only [his, hid, ↓reduceIte, add_zero]
          refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim <| by
            rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact his h1.symm
            · exact hid h2.symm
    simp only [hinner, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

/-- Undirected branch-to-bus admittance regrouping identity: summing `|Y_ℓ| (w(src ℓ) + w(dst ℓ))`
over all branches `ℓ ∈ L` equals summing `(∑_{k ≠ i} |Y_{ik}|) w(i)` over all buses `i ∈ N_0`. -/
theorem sum_branchAdmittanceMag_mul_add (w : Fin (n_b + 1) → ℝ) :
    ∑ ℓ : Fin n_ℓ, grid.branchAdmittanceMag ℓ * (w (grid.branchSrc ℓ) + w (grid.branchDst ℓ)) =
      ∑ i : Fin (n_b + 1), (∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k) * w i := by
  rw [← grid.sum_offDiag_admittanceMag_mul (fun i _ ↦ w i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]

end VoltageAndRegrouping

end ACOPFGrid

/-- Sum of squared voltage magnitudes and bus angles across all buses is bounded by the squared
Euclidean norm `‖u‖ ^ 2` of the lifted state `u`. -/
theorem sum_v_sq_add_busAngle_sq_le_norm_sq {n_b n_g n_ℓ : ℕ}
    (u : LiftedState n_b n_g n_ℓ) :
    ∑ i : Fin (n_b + 1), (u (.v i) ^ 2 + busAngle u i ^ 2) ≤ ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, sum_liftedVar, Finset.sum_add_distrib,
    Fin.sum_univ_succ (f := fun i ↦ busAngle u i ^ 2)]
  simp only [busAngle_zero, zero_pow two_ne_zero, zero_add, busAngle_succ, Real.norm_eq_abs,
    sq_abs]
  have h1 : 0 ≤ ∑ g : Fin n_g, u (.pGen g) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ g : Fin n_g, u (.qGen g) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∑ ℓ : Fin n_ℓ, u (.pFlow ℓ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h4 : 0 ≤ ∑ ℓ : Fin n_ℓ, u (.qFlow ℓ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-! ### 3. Pairwise Spectral-Norm and Self-Admittance Hessian Bounds -/

namespace ACOPFGrid

section Hessians
variable {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)

private theorem four_coord_sq_le_norm_sq {i k : Fin (n_b + 1)} (hik : i ≠ k)
    (u : LiftedState n_b n_g n_ℓ) :
    u (.v i) ^ 2 + busAngle u i ^ 2 + u (.v k) ^ 2 + busAngle u k ^ 2 ≤ ‖u‖ ^ 2 := by
  have hpair :
      (u (.v i) ^ 2 + busAngle u i ^ 2) + (u (.v k) ^ 2 + busAngle u k ^ 2) ≤
        ∑ m : Fin (n_b + 1), (u (.v m) ^ 2 + busAngle u m ^ 2) := by
    have hsub : ({i, k} : Finset (Fin (n_b + 1))) ⊆ Finset.univ := Finset.subset_univ _
    have hle :
        (∑ m ∈ ({i, k} : Finset (Fin (n_b + 1))), (u (.v m) ^ 2 + busAngle u m ^ 2)) ≤
          ∑ m : Fin (n_b + 1), (u (.v m) ^ 2 + busAngle u m ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    rwa [Finset.sum_pair hik] at hle
  linarith [sum_v_sq_add_busAngle_sq_le_norm_sq u]

/-- Spectral-norm bound for an off-diagonal active pairwise Hessian `pairActiveHessian i k z`
(`i ≠ k`). -/
theorem spectralNorm_pairActiveHessian_le {i k : Fin (n_b + 1)} (hik : i ≠ k)
    {z : LiftedState n_b n_g n_ℓ} (hvi : |z (.v i)| ≤ grid.vUpperMax)
    (hvk : |z (.v k)| ≤ grid.vUpperMax) :
    Matrix.spectralNorm (grid.pairActiveHessian i k z) ≤
      2 * (1 + grid.vUpperMax ^ 2) * grid.admittanceMag i k := by
  have hC : 0 ≤ 2 * (1 + grid.vUpperMax ^ 2) * grid.admittanceMag i k := by
    have := grid.admittanceMag_nonneg i k; positivity
  refine spectralNorm_le_of_isSymm_abs_inner_le (grid.isSymm_pairActiveHessian i k z) hC fun u ↦ ?_
  exact (grid.abs_inner_pairActiveHessian_le hvi hvk u).trans
    (mul_le_mul_of_nonneg_left (four_coord_sq_le_norm_sq hik u) hC)

/-- Spectral-norm bound for an off-diagonal reactive pairwise Hessian `pairReactiveHessian i k z`
(`i ≠ k`). -/
theorem spectralNorm_pairReactiveHessian_le {i k : Fin (n_b + 1)} (hik : i ≠ k)
    {z : LiftedState n_b n_g n_ℓ} (hvi : |z (.v i)| ≤ grid.vUpperMax)
    (hvk : |z (.v k)| ≤ grid.vUpperMax) :
    Matrix.spectralNorm (grid.pairReactiveHessian i k z) ≤
      2 * (1 + grid.vUpperMax ^ 2) * grid.admittanceMag i k := by
  have hC : 0 ≤ 2 * (1 + grid.vUpperMax ^ 2) * grid.admittanceMag i k := by
    have := grid.admittanceMag_nonneg i k; positivity
  refine spectralNorm_le_of_isSymm_abs_inner_le (grid.isSymm_pairReactiveHessian i k z) hC
    fun u ↦ ?_
  exact (grid.abs_inner_pairReactiveHessian_le hvi hvk u).trans
    (mul_le_mul_of_nonneg_left (four_coord_sq_le_norm_sq hik u) hC)

/-- Self-term quadratic-form bound for active nodal self-admittance:
`|⟪u, ∇^2(G_{ii} v_i^2) u⟫| ≤ 2 |Y_{ii}| u_{v_i}^2`. -/
theorem abs_inner_selfActiveHessian_le (i : Fin (n_b + 1)) (u : LiftedState n_b n_g n_ℓ) :
    |⟪u, (grid.selfActiveHessian i).toEuclideanLin u⟫_ℝ| ≤
      2 * grid.admittanceMag i i * u (.v i) ^ 2 := by
  rw [inner_selfActiveHessian_apply, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
    abs_of_nonneg (sq_nonneg (u (.v i)))]
  have hG : |grid.G i i| ≤ grid.admittanceMag i i := by
    rw [admittanceMag_def, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (grid.B i i)])
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by positivity)) (sq_nonneg _)

/-- Self-term quadratic-form bound for reactive nodal self-admittance:
`|⟪u, ∇^2(-B_{ii} v_i^2) u⟫| ≤ 2 |Y_{ii}| u_{v_i}^2`. -/
theorem abs_inner_selfReactiveHessian_le (i : Fin (n_b + 1)) (u : LiftedState n_b n_g n_ℓ) :
    |⟪u, (grid.selfReactiveHessian i).toEuclideanLin u⟫_ℝ| ≤
      2 * grid.admittanceMag i i * u (.v i) ^ 2 := by
  rw [inner_selfReactiveHessian_apply]
  have habs : |-2 * grid.B i i * u (.v i) ^ 2| = 2 * |grid.B i i| * u (.v i) ^ 2 := by
    have h1 : -2 * grid.B i i * u (.v i) ^ 2 = -(2 * grid.B i i * u (.v i) ^ 2) := by ring
    rw [h1, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
      abs_of_nonneg (sq_nonneg (u (.v i)))]
  rw [habs]
  have hB : |grid.B i i| ≤ grid.admittanceMag i i := by
    rw [admittanceMag_def, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (grid.G i i)])
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by positivity)) (sq_nonneg _)

/-- Joint Cauchy-Schwarz bound for the active and reactive self-admittance Hessian terms at bus `i`
weighted by multipliers `(λ_p, λ_q)`. -/
theorem abs_weighted_selfHessian_le (i : Fin (n_b + 1)) (lamP lamQ : ℝ)
    (u : LiftedState n_b n_g n_ℓ) :
    |(-2 * grid.G i i * lamP + 2 * grid.B i i * lamQ) * u (.v i) ^ 2| ≤
      2 * grid.admittanceMag i i * Real.sqrt (lamP ^ 2 + lamQ ^ 2) * u (.v i) ^ 2 := by
  have hlin : |(-2 * grid.G i i * lamP + 2 * grid.B i i * lamQ)| ≤
      2 * grid.admittanceMag i i * Real.sqrt (lamP ^ 2 + lamQ ^ 2) := by
    refine (sq_le_sq₀ (abs_nonneg _) (by have := grid.admittanceMag_nonneg i i; positivity)).mp ?_
    rw [sq_abs, mul_pow, mul_pow, grid.sq_admittanceMag i i, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (grid.G i i * lamQ + grid.B i i * lamP)]
  rw [abs_mul, abs_of_nonneg (sq_nonneg (u (.v i)))]
  exact mul_le_mul_of_nonneg_right hlin (sq_nonneg _)

end Hessians

/-! ### 4. Weighted Hessian Operator-Norm Bounds -/

section WeightedCurvature
variable {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)

/-- Vanishing diagonal self-admittance `G_{ii} = 0 ∧ B_{ii} = 0` implies off-diagonal admittance
dominance `|Y_{ii}| ≤ ∑_{k ≠ i} |Y_{ik}|`. -/
theorem admittanceMag_self_le_of_zero {i : Fin (n_b + 1)}
    (hG : grid.G i i = 0) (hB : grid.B i i = 0) :
    grid.admittanceMag i i ≤ ∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k := by
  have h0 : grid.admittanceMag i i = 0 := by simp [admittanceMag_def, hG, hB]
  rw [h0]
  exact Finset.sum_nonneg fun k _ ↦ grid.admittanceMag_nonneg i k

private theorem sqrt_sum_sq_le_sum_sqrt {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    Real.sqrt ((∑ k ∈ s, a k) ^ 2 + (∑ k ∈ s, b k) ^ 2) ≤
      ∑ k ∈ s, Real.sqrt (a k ^ 2 + b k ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      simp only [Finset.sum_insert hx]
      let A := ∑ k ∈ s, a k
      let B := ∑ k ∈ s, b k
      have hstep :
          Real.sqrt ((a x + A) ^ 2 + (b x + B) ^ 2) ≤
            Real.sqrt (a x ^ 2 + b x ^ 2) + Real.sqrt (A ^ 2 + B ^ 2) := by
        refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
        have hpos1 : 0 ≤ a x ^ 2 + b x ^ 2 := by positivity
        have hpos2 : 0 ≤ A ^ 2 + B ^ 2 := by positivity
        rw [Real.sq_sqrt (by positivity), add_sq (Real.sqrt (a x ^ 2 + b x ^ 2)),
          Real.sq_sqrt hpos1, Real.sq_sqrt hpos2]
        have hcs : a x * A + b x * B ≤
            Real.sqrt (a x ^ 2 + b x ^ 2) * Real.sqrt (A ^ 2 + B ^ 2) := by
          by_cases hneg : a x * A + b x * B ≤ 0
          · exact hneg.trans (by positivity)
          · push Not at hneg
            refine (sq_le_sq₀ hneg.le (by positivity)).mp ?_
            rw [mul_pow, Real.sq_sqrt hpos1, Real.sq_sqrt hpos2]
            nlinarith [sq_nonneg (a x * B - b x * A)]
        have hexp : (a x + A) ^ 2 + (b x + B) ^ 2 =
            (a x ^ 2 + b x ^ 2) + 2 * (a x * A + b x * B) + (A ^ 2 + B ^ 2) := by ring
        linarith
      exact hstep.trans (add_le_add_right ih _)

/-- Passive zero-shunt admittance cancellation `Y_{ii} = -∑_{k ≠ i} Y_{ik}` implies off-diagonal
admittance dominance `|Y_{ii}| ≤ ∑_{k ≠ i} |Y_{ik}|`. -/
theorem admittanceMag_self_le_of_zero_shunt {i : Fin (n_b + 1)}
    (hG : grid.G i i = -∑ k ∈ Finset.univ.erase i, grid.G i k)
    (hB : grid.B i i = -∑ k ∈ Finset.univ.erase i, grid.B i k) :
    grid.admittanceMag i i ≤ ∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k := by
  rw [admittanceMag_def, hG, hB, neg_sq, neg_sq]
  simpa only [admittanceMag_def] using
    sqrt_sum_sq_le_sum_sqrt (Finset.univ.erase i) (fun k ↦ grid.G i k) (fun k ↦ grid.B i k)

private theorem six_branch_multipliers_le_sqrt_six (lam : EqConIdx n_b n_ℓ → ℝ) (ℓ : Fin n_ℓ) :
    |lam (.pFlowDef ℓ)| + |lam (.qFlowDef ℓ)| +
        |lam (.pBalance (grid.branchSrc ℓ))| + |lam (.qBalance (grid.branchSrc ℓ))| +
        |lam (.pBalance (grid.branchDst ℓ))| + |lam (.qBalance (grid.branchDst ℓ))| ≤
      Real.sqrt 6 * Real.sqrt (∑ j : EqConIdx n_b n_ℓ, lam j ^ 2) := by
  let S : Finset (EqConIdx n_b n_ℓ) :=
    {.pFlowDef ℓ, .qFlowDef ℓ,
      .pBalance (grid.branchSrc ℓ), .qBalance (grid.branchSrc ℓ),
      .pBalance (grid.branchDst ℓ), .qBalance (grid.branchDst ℓ)}
  have hne : grid.branchSrc ℓ ≠ grid.branchDst ℓ := grid.branch_ne ℓ
  have hsum_abs :
      |lam (.pFlowDef ℓ)| + |lam (.qFlowDef ℓ)| +
          |lam (.pBalance (grid.branchSrc ℓ))| + |lam (.qBalance (grid.branchSrc ℓ))| +
          |lam (.pBalance (grid.branchDst ℓ))| + |lam (.qBalance (grid.branchDst ℓ))| =
        ∑ j ∈ S, |lam j| := by
    simp only [S]
    repeat rw [Finset.sum_insert (by simp [hne])]
    rw [Finset.sum_singleton]
    ring
  have hcard : (S.card : ℝ) ≤ 6 := by
    norm_cast
    exact (Finset.card_insert_le _ _).trans <| Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans <| Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans <| Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans <| Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (by simp)) 1) 1) 1) 1
  rw [hsum_abs]
  refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)).mp ?_
  calc
    (∑ j ∈ S, |lam j|) ^ 2
        = (∑ j ∈ S, (1 : ℝ) * |lam j|) ^ 2 := by simp
    _ ≤ (∑ _ ∈ S, (1 : ℝ) ^ 2) * (∑ j ∈ S, |lam j| ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ 1) (fun j ↦ |lam j|)
    _ = (S.card : ℝ) * ∑ j ∈ S, lam j ^ 2 := by simp [sq_abs]
    _ ≤ 6 * ∑ j : EqConIdx n_b n_ℓ, lam j ^ 2 := by
        refine mul_le_mul hcard ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        have hsub :
            (∑ j ∈ S, lam j ^ 2) ≤ ∑ j : EqConIdx n_b n_ℓ, lam j ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ sq_nonneg _
        exact hsub
    _ = (Real.sqrt 6 * Real.sqrt (∑ j : EqConIdx n_b n_ℓ, lam j ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

private theorem two_bus_multipliers_sq_le (lam : EqConIdx n_b n_ℓ → ℝ) (i : Fin (n_b + 1)) :
    Real.sqrt (lam (.pBalance i) ^ 2 + lam (.qBalance i) ^ 2) ≤
      Real.sqrt (∑ j : EqConIdx n_b n_ℓ, lam j ^ 2) := by
  refine Real.sqrt_le_sqrt ?_
  have hne : (EqConIdx.pBalance i : EqConIdx n_b n_ℓ) ≠ .qBalance i := by simp
  have hsub : ({.pBalance i, .qBalance i} : Finset (EqConIdx n_b n_ℓ)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hle :
      (∑ j ∈ ({.pBalance i, .qBalance i} : Finset (EqConIdx n_b n_ℓ)), lam j ^ 2) ≤
        ∑ j : EqConIdx n_b n_ℓ, lam j ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  rwa [Finset.sum_pair hne] at hle

private theorem isSymm_sum_tildeGHessian (lam : EqConIdx n_b n_ℓ → ℝ)
    (z : EqConIdx n_b n_ℓ → LiftedState n_b n_g n_ℓ) :
    (∑ j : EqConIdx n_b n_ℓ, lam j • grid.tildeGHessian j (z j)).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_smul]
  exact congrArg (lam j • ·) (grid.isSymm_tildeGHessian j (z j))

private theorem abs_inner_sum_tildeGHessian_le_bus_sum (lam : EqConIdx n_b n_ℓ → ℝ)
    {z : EqConIdx n_b n_ℓ → LiftedState n_b n_g n_ℓ}
    (hz : ∀ j : EqConIdx n_b n_ℓ, ∀ i : Fin (n_b + 1), |z j (.v i)| ≤ grid.vUpperMax)
    (u : LiftedState n_b n_g n_ℓ) :
    |⟪u, (∑ j : EqConIdx n_b n_ℓ, lam j • grid.tildeGHessian j (z j)).toEuclideanLin u⟫_ℝ| ≤
      Real.sqrt (∑ j : EqConIdx n_b n_ℓ, lam j ^ 2) *
        ∑ i : Fin (n_b + 1),
          (grid.quadKappaFactor * (∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k) +
            2 * grid.admittanceMag i i) *
            (u (.v i) ^ 2 + busAngle u i ^ 2) := by
  let w : Fin (n_b + 1) → ℝ := fun i ↦ u (.v i) ^ 2 + busAngle u i ^ 2
  let C : ℝ := 2 * (1 + grid.vUpperMax ^ 2)
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ by dsimp only [w]; positivity
  have hexpand :
      ⟪u, (∑ j : EqConIdx n_b n_ℓ, lam j • grid.tildeGHessian j (z j)).toEuclideanLin u⟫_ℝ =
        (∑ ℓ : Fin n_ℓ, lam (.pFlowDef ℓ) *
          ⟪u, (grid.tildeGHessian (.pFlowDef ℓ) (z (.pFlowDef ℓ))).toEuclideanLin u⟫_ℝ) +
        (∑ ℓ : Fin n_ℓ, lam (.qFlowDef ℓ) *
          ⟪u, (grid.tildeGHessian (.qFlowDef ℓ) (z (.qFlowDef ℓ))).toEuclideanLin u⟫_ℝ) +
        (∑ i : Fin (n_b + 1),
          (-2 * grid.G i i * lam (.pBalance i) + 2 * grid.B i i * lam (.qBalance i)) *
            u (.v i) ^ 2) -
        (∑ i : Fin (n_b + 1), ∑ k ∈ Finset.univ.erase i,
          lam (.pBalance i) *
            ⟪u, (grid.pairActiveHessian i k (z (.pBalance i))).toEuclideanLin u⟫_ℝ) -
        (∑ i : Fin (n_b + 1), ∑ k ∈ Finset.univ.erase i,
          lam (.qBalance i) *
            ⟪u, (grid.pairReactiveHessian i k (z (.qBalance i))).toEuclideanLin u⟫_ℝ) := by
    rw [map_sum, LinearMap.sum_apply, inner_sum]
    simp_rw [map_smul, LinearMap.smul_apply, inner_smul_right]
    rw [sum_eqConIdx]
    have hp : ∀ i : Fin (n_b + 1),
        lam (.pBalance i) *
          ⟪u, (grid.tildeGHessian (.pBalance i) (z (.pBalance i))).toEuclideanLin u⟫_ℝ =
          (-2 * grid.G i i * lam (.pBalance i)) * u (.v i) ^ 2 -
            ∑ k ∈ Finset.univ.erase i,
              lam (.pBalance i) *
                ⟪u, (grid.pairActiveHessian i k (z (.pBalance i))).toEuclideanLin u⟫_ℝ := by
      intro i
      rw [tildeGHessian_pBalance, map_neg, map_add, map_sum, LinearMap.neg_apply,
        LinearMap.add_apply, LinearMap.sum_apply, inner_neg_right, inner_add_right,
        inner_selfActiveHessian_apply, inner_sum, neg_add, mul_add, mul_neg, mul_neg,
        Finset.mul_sum]
      ring
    have hq : ∀ i : Fin (n_b + 1),
        lam (.qBalance i) *
          ⟪u, (grid.tildeGHessian (.qBalance i) (z (.qBalance i))).toEuclideanLin u⟫_ℝ =
          (2 * grid.B i i * lam (.qBalance i)) * u (.v i) ^ 2 -
            ∑ k ∈ Finset.univ.erase i,
              lam (.qBalance i) *
                ⟪u, (grid.pairReactiveHessian i k (z (.qBalance i))).toEuclideanLin u⟫_ℝ := by
      intro i
      rw [tildeGHessian_qBalance, map_neg, map_add, map_sum, LinearMap.neg_apply,
        LinearMap.add_apply, LinearMap.sum_apply, inner_neg_right, inner_add_right,
        inner_selfReactiveHessian_apply, inner_sum, neg_add, mul_add, mul_neg, mul_neg,
        Finset.mul_sum]
      ring
    simp_rw [hp, hq, Finset.sum_sub_distrib]
    have hself_combine :
        (∑ i : Fin (n_b + 1), (-2 * grid.G i i * lam (.pBalance i)) * u (.v i) ^ 2) +
          (∑ i : Fin (n_b + 1), (2 * grid.B i i * lam (.qBalance i)) * u (.v i) ^ 2) =
          ∑ i : Fin (n_b + 1),
            (-2 * grid.G i i * lam (.pBalance i) + 2 * grid.B i i * lam (.qBalance i)) *
              u (.v i) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hpFlow :
      |∑ ℓ : Fin n_ℓ, lam (.pFlowDef ℓ) *
          ⟪u, (grid.tildeGHessian (.pFlowDef ℓ) (z (.pFlowDef ℓ))).toEuclideanLin u⟫_ℝ| ≤
        ∑ ℓ : Fin n_ℓ,
          |lam (.pFlowDef ℓ)| * (C * grid.branchAdmittanceMag ℓ *
            (w (grid.branchSrc ℓ) + w (grid.branchDst ℓ))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
    rw [abs_mul, tildeGHessian_pFlowDef, map_neg, LinearMap.neg_apply, inner_neg_right, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa only [C, w, branchAdmittanceMag_def, add_assoc] using
      grid.abs_inner_pairActiveHessian_le (hz _ _) (hz _ _) u
  have hqFlow :
      |∑ ℓ : Fin n_ℓ, lam (.qFlowDef ℓ) *
          ⟪u, (grid.tildeGHessian (.qFlowDef ℓ) (z (.qFlowDef ℓ))).toEuclideanLin u⟫_ℝ| ≤
        ∑ ℓ : Fin n_ℓ,
          |lam (.qFlowDef ℓ)| * (C * grid.branchAdmittanceMag ℓ *
            (w (grid.branchSrc ℓ) + w (grid.branchDst ℓ))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
    rw [abs_mul, tildeGHessian_qFlowDef, map_neg, LinearMap.neg_apply, inner_neg_right, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa only [C, w, branchAdmittanceMag_def, add_assoc] using
      grid.abs_inner_pairReactiveHessian_le (hz _ _) (hz _ _) u
  have hpBal :
      |∑ i : Fin (n_b + 1), ∑ k ∈ Finset.univ.erase i,
          lam (.pBalance i) *
            ⟪u, (grid.pairActiveHessian i k (z (.pBalance i))).toEuclideanLin u⟫_ℝ| ≤
        ∑ ℓ : Fin n_ℓ,
          (|lam (.pBalance (grid.branchSrc ℓ))| + |lam (.pBalance (grid.branchDst ℓ))|) *
            (C * grid.branchAdmittanceMag ℓ *
              (w (grid.branchSrc ℓ) + w (grid.branchDst ℓ))) := by
    have hstep1 :
        |∑ i : Fin (n_b + 1), ∑ k ∈ Finset.univ.erase i,
            lam (.pBalance i) *
              ⟪u, (grid.pairActiveHessian i k (z (.pBalance i))).toEuclideanLin u⟫_ℝ| ≤
          ∑ i : Fin (n_b + 1), ∑ k ∈ Finset.univ.erase i,
            grid.admittanceMag i k * (|lam (.pBalance i)| * C * (w i + w k)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul]
      have hq : |⟪u, (grid.pairActiveHessian i k (z (.pBalance i))).toEuclideanLin u⟫_ℝ| ≤
          C * grid.admittanceMag i k * (w i + w k) := by
        simpa only [C, w, add_assoc] using grid.abs_inner_pairActiveHessian_le (hz _ _) (hz _ _) u
      exact (mul_le_mul_of_nonneg_left hq (abs_nonneg _)).trans_eq (by ring)
    refine hstep1.trans_eq ?_
    rw [grid.sum_offDiag_admittanceMag_mul (fun i k ↦ |lam (.pBalance i)| * C * (w i + w k))]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
  have hqBal :
      |∑ i : Fin (n_b + 1), ∑ k ∈ Finset.univ.erase i,
          lam (.qBalance i) *
            ⟪u, (grid.pairReactiveHessian i k (z (.qBalance i))).toEuclideanLin u⟫_ℝ| ≤
        ∑ ℓ : Fin n_ℓ,
          (|lam (.qBalance (grid.branchSrc ℓ))| + |lam (.qBalance (grid.branchDst ℓ))|) *
            (C * grid.branchAdmittanceMag ℓ *
              (w (grid.branchSrc ℓ) + w (grid.branchDst ℓ))) := by
    have hstep1 :
        |∑ i : Fin (n_b + 1), ∑ k ∈ Finset.univ.erase i,
            lam (.qBalance i) *
              ⟪u, (grid.pairReactiveHessian i k (z (.qBalance i))).toEuclideanLin u⟫_ℝ| ≤
          ∑ i : Fin (n_b + 1), ∑ k ∈ Finset.univ.erase i,
            grid.admittanceMag i k * (|lam (.qBalance i)| * C * (w i + w k)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul]
      have hq : |⟪u, (grid.pairReactiveHessian i k (z (.qBalance i))).toEuclideanLin u⟫_ℝ| ≤
          C * grid.admittanceMag i k * (w i + w k) := by
        simpa only [C, w, add_assoc] using
          grid.abs_inner_pairReactiveHessian_le (hz _ _) (hz _ _) u
      exact (mul_le_mul_of_nonneg_left hq (abs_nonneg _)).trans_eq (by ring)
    refine hstep1.trans_eq ?_
    rw [grid.sum_offDiag_admittanceMag_mul (fun i k ↦ |lam (.qBalance i)| * C * (w i + w k))]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
  let L2 : ℝ := Real.sqrt (∑ j : EqConIdx n_b n_ℓ, lam j ^ 2)
  have hcross :
      |∑ ℓ : Fin n_ℓ, lam (.pFlowDef ℓ) *
          ⟪u, (grid.tildeGHessian (.pFlowDef ℓ) (z (.pFlowDef ℓ))).toEuclideanLin u⟫_ℝ| +
      |∑ ℓ : Fin n_ℓ, lam (.qFlowDef ℓ) *
          ⟪u, (grid.tildeGHessian (.qFlowDef ℓ) (z (.qFlowDef ℓ))).toEuclideanLin u⟫_ℝ| +
      |∑ i : Fin (n_b + 1), ∑ k ∈ Finset.univ.erase i,
          lam (.pBalance i) *
            ⟪u, (grid.pairActiveHessian i k (z (.pBalance i))).toEuclideanLin u⟫_ℝ| +
      |∑ i : Fin (n_b + 1), ∑ k ∈ Finset.univ.erase i,
          lam (.qBalance i) *
            ⟪u, (grid.pairReactiveHessian i k (z (.qBalance i))).toEuclideanLin u⟫_ℝ| ≤
        L2 * ∑ i : Fin (n_b + 1),
          (grid.quadKappaFactor * (∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k)) * w i := by
    have hcomb :
        (∑ ℓ : Fin n_ℓ, |lam (.pFlowDef ℓ)| * (C * grid.branchAdmittanceMag ℓ *
            (w (grid.branchSrc ℓ) + w (grid.branchDst ℓ)))) +
        (∑ ℓ : Fin n_ℓ, |lam (.qFlowDef ℓ)| * (C * grid.branchAdmittanceMag ℓ *
            (w (grid.branchSrc ℓ) + w (grid.branchDst ℓ)))) +
        (∑ ℓ : Fin n_ℓ, (|lam (.pBalance (grid.branchSrc ℓ))| +
            |lam (.pBalance (grid.branchDst ℓ))|) *
            (C * grid.branchAdmittanceMag ℓ *
              (w (grid.branchSrc ℓ) + w (grid.branchDst ℓ)))) +
        (∑ ℓ : Fin n_ℓ, (|lam (.qBalance (grid.branchSrc ℓ))| +
            |lam (.qBalance (grid.branchDst ℓ))|) *
            (C * grid.branchAdmittanceMag ℓ *
              (w (grid.branchSrc ℓ) + w (grid.branchDst ℓ)))) =
          ∑ ℓ : Fin n_ℓ,
            (|lam (.pFlowDef ℓ)| + |lam (.qFlowDef ℓ)| +
              |lam (.pBalance (grid.branchSrc ℓ))| + |lam (.qBalance (grid.branchSrc ℓ))| +
              |lam (.pBalance (grid.branchDst ℓ))| + |lam (.qBalance (grid.branchDst ℓ))|) *
              (C * grid.branchAdmittanceMag ℓ *
                (w (grid.branchSrc ℓ) + w (grid.branchDst ℓ))) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
    have hsix :
        (∑ ℓ : Fin n_ℓ,
          (|lam (.pFlowDef ℓ)| + |lam (.qFlowDef ℓ)| +
            |lam (.pBalance (grid.branchSrc ℓ))| + |lam (.qBalance (grid.branchSrc ℓ))| +
            |lam (.pBalance (grid.branchDst ℓ))| + |lam (.qBalance (grid.branchDst ℓ))|) *
            (C * grid.branchAdmittanceMag ℓ *
              (w (grid.branchSrc ℓ) + w (grid.branchDst ℓ)))) ≤
          ∑ ℓ : Fin n_ℓ,
            (Real.sqrt 6 * L2) *
              (C * grid.branchAdmittanceMag ℓ *
                (w (grid.branchSrc ℓ) + w (grid.branchDst ℓ))) := by
      refine Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_right
        (grid.six_branch_multipliers_le_sqrt_six lam ℓ) ?_
      have hm := grid.admittanceMag_nonneg (grid.branchSrc ℓ) (grid.branchDst ℓ)
      have hws := hw0 (grid.branchSrc ℓ)
      have hwd := hw0 (grid.branchDst ℓ)
      rw [branchAdmittanceMag_def]
      positivity
    have hfac :
        (∑ ℓ : Fin n_ℓ, (Real.sqrt 6 * L2) *
            (C * grid.branchAdmittanceMag ℓ *
              (w (grid.branchSrc ℓ) + w (grid.branchDst ℓ)))) =
          L2 * ∑ i : Fin (n_b + 1),
            (grid.quadKappaFactor * (∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k)) *
              w i := by
      have hquad : Real.sqrt 6 * C = grid.quadKappaFactor := by
        dsimp only [C]; rw [quadKappaFactor_def]; ring
      calc
        (∑ ℓ : Fin n_ℓ, (Real.sqrt 6 * L2) *
            (C * grid.branchAdmittanceMag ℓ *
              (w (grid.branchSrc ℓ) + w (grid.branchDst ℓ))))
            = (L2 * grid.quadKappaFactor) *
                ∑ ℓ : Fin n_ℓ, grid.branchAdmittanceMag ℓ *
                  (w (grid.branchSrc ℓ) + w (grid.branchDst ℓ)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
                rw [← hquad]; ring
        _ = (L2 * grid.quadKappaFactor) *
                ∑ i : Fin (n_b + 1),
                  (∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k) * w i := by
                rw [grid.sum_branchAdmittanceMag_mul_add w]
        _ = L2 * ∑ i : Fin (n_b + 1),
                (grid.quadKappaFactor *
                  (∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k)) * w i := by
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hself :
      |∑ i : Fin (n_b + 1),
          (-2 * grid.G i i * lam (.pBalance i) + 2 * grid.B i i * lam (.qBalance i)) *
            u (.v i) ^ 2| ≤
        L2 * ∑ i : Fin (n_b + 1), (2 * grid.admittanceMag i i) * w i := by
    calc
      |∑ i : Fin (n_b + 1),
          (-2 * grid.G i i * lam (.pBalance i) + 2 * grid.B i i * lam (.qBalance i)) *
            u (.v i) ^ 2|
          ≤ ∑ i : Fin (n_b + 1),
              |(-2 * grid.G i i * lam (.pBalance i) + 2 * grid.B i i * lam (.qBalance i)) *
                u (.v i) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (n_b + 1),
              2 * grid.admittanceMag i i *
                Real.sqrt (lam (.pBalance i) ^ 2 + lam (.qBalance i) ^ 2) * u (.v i) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦
              grid.abs_weighted_selfHessian_le i (lam (.pBalance i)) (lam (.qBalance i)) u
      _ ≤ ∑ i : Fin (n_b + 1), L2 * ((2 * grid.admittanceMag i i) * w i) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hl := two_bus_multipliers_sq_le lam i
            have huw : u (.v i) ^ 2 ≤ w i := by dsimp only [w]; linarith [sq_nonneg (busAngle u i)]
            have hm := grid.admittanceMag_nonneg i i
            have h1 := mul_le_mul_of_nonneg_left hl
              (by positivity : 0 ≤ 2 * grid.admittanceMag i i)
            have h2 := mul_le_mul h1 huw (sq_nonneg _) (by positivity)
            exact h2.trans_eq (by ring)
      _ = L2 * ∑ i : Fin (n_b + 1), (2 * grid.admittanceMag i i) * w i := by
            rw [← Finset.mul_sum]
  have htri :
      |⟪u, (∑ j : EqConIdx n_b n_ℓ, lam j • grid.tildeGHessian j (z j)).toEuclideanLin u⟫_ℝ| ≤
        |∑ ℓ : Fin n_ℓ, lam (.pFlowDef ℓ) *
            ⟪u, (grid.tildeGHessian (.pFlowDef ℓ) (z (.pFlowDef ℓ))).toEuclideanLin u⟫_ℝ| +
        |∑ ℓ : Fin n_ℓ, lam (.qFlowDef ℓ) *
            ⟪u, (grid.tildeGHessian (.qFlowDef ℓ) (z (.qFlowDef ℓ))).toEuclideanLin u⟫_ℝ| +
        |∑ i : Fin (n_b + 1),
            (-2 * grid.G i i * lam (.pBalance i) + 2 * grid.B i i * lam (.qBalance i)) *
              u (.v i) ^ 2| +
        |∑ i : Fin (n_b + 1), ∑ k ∈ Finset.univ.erase i,
            lam (.pBalance i) *
              ⟪u, (grid.pairActiveHessian i k (z (.pBalance i))).toEuclideanLin u⟫_ℝ| +
        |∑ i : Fin (n_b + 1), ∑ k ∈ Finset.univ.erase i,
            lam (.qBalance i) *
              ⟪u, (grid.pairReactiveHessian i k (z (.qBalance i))).toEuclideanLin u⟫_ℝ| := by
    let a := ∑ ℓ : Fin n_ℓ, lam (.pFlowDef ℓ) *
      ⟪u, (grid.tildeGHessian (.pFlowDef ℓ) (z (.pFlowDef ℓ))).toEuclideanLin u⟫_ℝ
    let b := ∑ ℓ : Fin n_ℓ, lam (.qFlowDef ℓ) *
      ⟪u, (grid.tildeGHessian (.qFlowDef ℓ) (z (.qFlowDef ℓ))).toEuclideanLin u⟫_ℝ
    let c := ∑ i : Fin (n_b + 1),
      (-2 * grid.G i i * lam (.pBalance i) + 2 * grid.B i i * lam (.qBalance i)) *
        u (.v i) ^ 2
    let d := ∑ i : Fin (n_b + 1), ∑ k ∈ Finset.univ.erase i,
      lam (.pBalance i) *
        ⟪u, (grid.pairActiveHessian i k (z (.pBalance i))).toEuclideanLin u⟫_ℝ
    let e := ∑ i : Fin (n_b + 1), ∑ k ∈ Finset.univ.erase i,
      lam (.qBalance i) *
        ⟪u, (grid.pairReactiveHessian i k (z (.qBalance i))).toEuclideanLin u⟫_ℝ
    rw [hexpand]
    have hsub : ∀ p q : ℝ, |p - q| ≤ |p| + |q| := fun p q ↦ by
      rw [sub_eq_add_neg]
      exact (abs_add_le p (-q)).trans_eq (by rw [abs_neg])
    change |a + b + c - d - e| ≤ |a| + |b| + |c| + |d| + |e|
    linarith [hsub (a + b + c - d) e, hsub (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
  have hsum_rhs :
      L2 * (∑ i : Fin (n_b + 1),
          (grid.quadKappaFactor * (∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k)) * w i) +
        L2 * (∑ i : Fin (n_b + 1), (2 * grid.admittanceMag i i) * w i) =
        L2 * ∑ i : Fin (n_b + 1),
          (grid.quadKappaFactor * (∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k) +
            2 * grid.admittanceMag i i) * w i := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  exact htri.trans (by linarith)

private theorem two_le_quadKappaFactor : 2 ≤ grid.quadKappaFactor := by
  have hsqrt : (1 : ℝ) ≤ Real.sqrt 6 := by
    rw [Real.le_sqrt (by positivity) (by positivity)]; norm_num
  have hv2 : (0 : ℝ) ≤ grid.vUpperMax ^ 2 := sq_nonneg _
  rw [quadKappaFactor_def]
  nlinarith

private theorem two_le_kappaFactor : 2 ≤ grid.kappaFactor := by
  have hv := grid.vUpperMax_nonneg
  rw [kappaFactor_def]
  linarith

private theorem rowFullAdmittance_le_max (i : Fin (n_b + 1)) :
    ∑ k : Fin (n_b + 1), grid.admittanceMag i k ≤ grid.maxFullAdmittanceSum := by
  rw [maxFullAdmittanceSum_def]
  exact Finset.le_sup' (fun m : Fin (n_b + 1) ↦ ∑ k : Fin (n_b + 1), grid.admittanceMag m k)
    (Finset.mem_univ i)

private theorem rowOffDiagAdmittance_le_max (i : Fin (n_b + 1)) :
    ∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k ≤ grid.maxOffDiagAdmittanceSum := by
  rw [maxOffDiagAdmittanceSum_def]
  exact Finset.le_sup'
    (fun m : Fin (n_b + 1) ↦ ∑ k ∈ Finset.univ.erase m, grid.admittanceMag m k)
    (Finset.mem_univ i)

private theorem maxFullAdmittanceSum_nonneg : 0 ≤ grid.maxFullAdmittanceSum :=
  (Finset.sum_nonneg fun k _ ↦ grid.admittanceMag_nonneg 0 k).trans
    (grid.rowFullAdmittance_le_max 0)

private theorem maxOffDiagAdmittanceSum_nonneg : 0 ≤ grid.maxOffDiagAdmittanceSum :=
  (Finset.sum_nonneg fun k _ ↦ grid.admittanceMag_nonneg 0 k).trans
    (grid.rowOffDiagAdmittance_le_max 0)

private theorem sharpCurvatureBound_nonneg : 0 ≤ grid.sharpCurvatureBound := by
  rw [sharpCurvatureBound_def]
  exact mul_nonneg grid.quadKappaFactor_pos.le grid.maxFullAdmittanceSum_nonneg

private theorem curvatureBound_nonneg : 0 ≤ grid.curvatureBound := by
  rw [curvatureBound_def]
  exact mul_nonneg grid.kappaFactor_pos.le grid.maxOffDiagAdmittanceSum_nonneg

/-- Sharp arbitrary-`v̄` quadratic-form bound for the weighted Hessian sum
`A = ∑_j λ_j ∇^2 g̃_j(z_j)`: `|⟪u, A u⟫| ≤ sharpCurvatureBound * ‖λ‖_2 * ‖u‖^2`. -/
theorem abs_inner_sum_tildeGHessian_le_sharpCurvatureBound (lam : EqConIdx n_b n_ℓ → ℝ)
    {z : EqConIdx n_b n_ℓ → LiftedState n_b n_g n_ℓ}
    (hz : ∀ j : EqConIdx n_b n_ℓ, ∀ i : Fin (n_b + 1), |z j (.v i)| ≤ grid.vUpperMax)
    (u : LiftedState n_b n_g n_ℓ) :
    |⟪u, (∑ j : EqConIdx n_b n_ℓ, lam j • grid.tildeGHessian j (z j)).toEuclideanLin u⟫_ℝ| ≤
      grid.sharpCurvatureBound * Real.sqrt (∑ j : EqConIdx n_b n_ℓ, lam j ^ 2) * ‖u‖ ^ 2 := by
  have hbus := grid.abs_inner_sum_tildeGHessian_le_bus_sum lam hz u
  have hcoef : ∀ i : Fin (n_b + 1),
      grid.quadKappaFactor * (∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k) +
        2 * grid.admittanceMag i i ≤ grid.sharpCurvatureBound := by
    intro i
    have h2 : 2 * grid.admittanceMag i i ≤ grid.quadKappaFactor * grid.admittanceMag i i :=
      mul_le_mul_of_nonneg_right grid.two_le_quadKappaFactor (grid.admittanceMag_nonneg i i)
    have hadd :
        grid.admittanceMag i i + ∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k =
          ∑ k : Fin (n_b + 1), grid.admittanceMag i k :=
      Finset.add_sum_erase Finset.univ (fun k ↦ grid.admittanceMag i k) (Finset.mem_univ i)
    have hmul :
        grid.quadKappaFactor * (∑ k : Fin (n_b + 1), grid.admittanceMag i k) ≤
          grid.sharpCurvatureBound := by
      rw [sharpCurvatureBound_def]
      exact mul_le_mul_of_nonneg_left (grid.rowFullAdmittance_le_max i) grid.quadKappaFactor_pos.le
    rw [← hadd, mul_add] at hmul
    linarith
  have hsum :
      ∑ i : Fin (n_b + 1),
          (grid.quadKappaFactor * (∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k) +
            2 * grid.admittanceMag i i) *
            (u (.v i) ^ 2 + busAngle u i ^ 2) ≤
        grid.sharpCurvatureBound * ‖u‖ ^ 2 := by
    calc
      ∑ i : Fin (n_b + 1),
          (grid.quadKappaFactor * (∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k) +
            2 * grid.admittanceMag i i) *
            (u (.v i) ^ 2 + busAngle u i ^ 2)
          ≤ ∑ i : Fin (n_b + 1), grid.sharpCurvatureBound * (u (.v i) ^ 2 + busAngle u i ^ 2) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (hcoef i) (by positivity)
      _ = grid.sharpCurvatureBound * ∑ i : Fin (n_b + 1), (u (.v i) ^ 2 + busAngle u i ^ 2) := by
            rw [← Finset.mul_sum]
      _ ≤ grid.sharpCurvatureBound * ‖u‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_v_sq_add_busAngle_sq_le_norm_sq u)
              grid.sharpCurvatureBound_nonneg
  exact hbus.trans ((mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)).trans_eq (by ring))

/-- Sharp arbitrary-`v̄` spectral-norm bound for the weighted Hessian sum
`A = ∑_j λ_j ∇^2 g̃_j(z_j)`: `‖A‖ ≤ sharpCurvatureBound * ‖λ‖_2`. -/
theorem spectralNorm_sum_tildeGHessian_le_sharpCurvatureBound (lam : EqConIdx n_b n_ℓ → ℝ)
    {z : EqConIdx n_b n_ℓ → LiftedState n_b n_g n_ℓ}
    (hz : ∀ j : EqConIdx n_b n_ℓ, ∀ i : Fin (n_b + 1), |z j (.v i)| ≤ grid.vUpperMax) :
    Matrix.spectralNorm (∑ j : EqConIdx n_b n_ℓ, lam j • grid.tildeGHessian j (z j)) ≤
      grid.sharpCurvatureBound * Real.sqrt (∑ j : EqConIdx n_b n_ℓ, lam j ^ 2) :=
  spectralNorm_le_of_isSymm_abs_inner_le (grid.isSymm_sum_tildeGHessian lam z)
    (mul_nonneg grid.sharpCurvatureBound_nonneg (Real.sqrt_nonneg _))
    (fun u ↦ grid.abs_inner_sum_tildeGHessian_le_sharpCurvatureBound lam hz u)

/-- Full-admittance quadratic-form bound under per-unit voltage cap `vUpperMax ≤ 2`:
`|⟪u, A u⟫| ≤ kappaFactor * maxFullAdmittanceSum * ‖λ‖_2 * ‖u‖^2`. -/
theorem abs_inner_sum_tildeGHessian_le_kappa_fullAdmittance (hv2 : grid.vUpperMax ≤ 2)
    (lam : EqConIdx n_b n_ℓ → ℝ) {z : EqConIdx n_b n_ℓ → LiftedState n_b n_g n_ℓ}
    (hz : ∀ j : EqConIdx n_b n_ℓ, ∀ i : Fin (n_b + 1), |z j (.v i)| ≤ grid.vUpperMax)
    (u : LiftedState n_b n_g n_ℓ) :
    |⟪u, (∑ j : EqConIdx n_b n_ℓ, lam j • grid.tildeGHessian j (z j)).toEuclideanLin u⟫_ℝ| ≤
      grid.kappaFactor * grid.maxFullAdmittanceSum *
        Real.sqrt (∑ j : EqConIdx n_b n_ℓ, lam j ^ 2) * ‖u‖ ^ 2 := by
  have hbus := grid.abs_inner_sum_tildeGHessian_le_bus_sum lam hz u
  have hqk : grid.quadKappaFactor ≤ grid.kappaFactor := by
    rw [quadKappaFactor_def, kappaFactor_def]
    exact two_mul_sqrt_six_mul_one_add_sq_le grid.vUpperMax_nonneg hv2
  have hM : 0 ≤ grid.kappaFactor * grid.maxFullAdmittanceSum :=
    mul_nonneg grid.kappaFactor_pos.le grid.maxFullAdmittanceSum_nonneg
  have hcoef : ∀ i : Fin (n_b + 1),
      grid.quadKappaFactor * (∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k) +
        2 * grid.admittanceMag i i ≤ grid.kappaFactor * grid.maxFullAdmittanceSum := by
    intro i
    have hoff : 0 ≤ ∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k :=
      Finset.sum_nonneg fun k _ ↦ grid.admittanceMag_nonneg i k
    have h1 := mul_le_mul_of_nonneg_right hqk hoff
    have h2 := mul_le_mul_of_nonneg_right grid.two_le_kappaFactor (grid.admittanceMag_nonneg i i)
    have hadd :
        grid.admittanceMag i i + ∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k =
          ∑ k : Fin (n_b + 1), grid.admittanceMag i k :=
      Finset.add_sum_erase Finset.univ (fun k ↦ grid.admittanceMag i k) (Finset.mem_univ i)
    have hmul := mul_le_mul_of_nonneg_left (grid.rowFullAdmittance_le_max i) grid.kappaFactor_pos.le
    rw [← hadd, mul_add] at hmul
    linarith
  have hsum :
      ∑ i : Fin (n_b + 1),
          (grid.quadKappaFactor * (∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k) +
            2 * grid.admittanceMag i i) *
            (u (.v i) ^ 2 + busAngle u i ^ 2) ≤
        (grid.kappaFactor * grid.maxFullAdmittanceSum) * ‖u‖ ^ 2 := by
    calc
      ∑ i : Fin (n_b + 1),
          (grid.quadKappaFactor * (∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k) +
            2 * grid.admittanceMag i i) *
            (u (.v i) ^ 2 + busAngle u i ^ 2)
          ≤ ∑ i : Fin (n_b + 1),
              (grid.kappaFactor * grid.maxFullAdmittanceSum) *
                (u (.v i) ^ 2 + busAngle u i ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hcoef i) (by positivity)
      _ = (grid.kappaFactor * grid.maxFullAdmittanceSum) *
            ∑ i : Fin (n_b + 1), (u (.v i) ^ 2 + busAngle u i ^ 2) := by
            rw [← Finset.mul_sum]
      _ ≤ (grid.kappaFactor * grid.maxFullAdmittanceSum) * ‖u‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_v_sq_add_busAngle_sq_le_norm_sq u) hM
  exact hbus.trans ((mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)).trans_eq (by ring))

/-- Full-admittance spectral-norm bound under per-unit voltage cap `vUpperMax ≤ 2`:
`‖A‖ ≤ kappaFactor * maxFullAdmittanceSum * ‖λ‖_2`. -/
theorem spectralNorm_sum_tildeGHessian_le_kappa_fullAdmittance (hv2 : grid.vUpperMax ≤ 2)
    (lam : EqConIdx n_b n_ℓ → ℝ) {z : EqConIdx n_b n_ℓ → LiftedState n_b n_g n_ℓ}
    (hz : ∀ j : EqConIdx n_b n_ℓ, ∀ i : Fin (n_b + 1), |z j (.v i)| ≤ grid.vUpperMax) :
    Matrix.spectralNorm (∑ j : EqConIdx n_b n_ℓ, lam j • grid.tildeGHessian j (z j)) ≤
      grid.kappaFactor * grid.maxFullAdmittanceSum *
        Real.sqrt (∑ j : EqConIdx n_b n_ℓ, lam j ^ 2) :=
  spectralNorm_le_of_isSymm_abs_inner_le (grid.isSymm_sum_tildeGHessian lam z)
    (mul_nonneg (mul_nonneg grid.kappaFactor_pos.le grid.maxFullAdmittanceSum_nonneg)
      (Real.sqrt_nonneg _))
    (fun u ↦ grid.abs_inner_sum_tildeGHessian_le_kappa_fullAdmittance hv2 lam hz u)

/-- Exact Assumption-1 curvature quadratic-form bound `|⟪u, A u⟫| ≤ curvatureBound * ‖λ‖_2 * ‖u‖^2`
under per-unit voltage cap `vUpperMax ≤ 2` and off-diagonal self-admittance dominance. -/
theorem abs_inner_sum_tildeGHessian_le_curvatureBound (hv2 : grid.vUpperMax ≤ 2)
    (hdiag : ∀ i : Fin (n_b + 1),
      grid.admittanceMag i i ≤ ∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k)
    (lam : EqConIdx n_b n_ℓ → ℝ) {z : EqConIdx n_b n_ℓ → LiftedState n_b n_g n_ℓ}
    (hz : ∀ j : EqConIdx n_b n_ℓ, ∀ i : Fin (n_b + 1), |z j (.v i)| ≤ grid.vUpperMax)
    (u : LiftedState n_b n_g n_ℓ) :
    |⟪u, (∑ j : EqConIdx n_b n_ℓ, lam j • grid.tildeGHessian j (z j)).toEuclideanLin u⟫_ℝ| ≤
      grid.curvatureBound * Real.sqrt (∑ j : EqConIdx n_b n_ℓ, lam j ^ 2) * ‖u‖ ^ 2 := by
  have hbus := grid.abs_inner_sum_tildeGHessian_le_bus_sum lam hz u
  have hnum : grid.quadKappaFactor + 2 ≤ grid.kappaFactor := by
    rw [quadKappaFactor_def, kappaFactor_def]
    exact two_mul_sqrt_six_mul_one_add_sq_add_two_le grid.vUpperMax_nonneg hv2
  have hcoef : ∀ i : Fin (n_b + 1),
      grid.quadKappaFactor * (∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k) +
        2 * grid.admittanceMag i i ≤ grid.curvatureBound := by
    intro i
    let S : ℝ := ∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ grid.admittanceMag_nonneg i k
    have hdiag_i : 2 * grid.admittanceMag i i ≤ 2 * S := by linarith [hdiag i]
    have hadd : grid.quadKappaFactor * S + 2 * S ≤ grid.kappaFactor * S := by
      have := mul_le_mul_of_nonneg_right hnum hS0
      linarith
    have hmul : grid.kappaFactor * S ≤ grid.curvatureBound := by
      rw [curvatureBound_def]
      exact mul_le_mul_of_nonneg_left (grid.rowOffDiagAdmittance_le_max i) grid.kappaFactor_pos.le
    exact (add_le_add_right hdiag_i _).trans (hadd.trans hmul)
  have hsum :
      ∑ i : Fin (n_b + 1),
          (grid.quadKappaFactor * (∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k) +
            2 * grid.admittanceMag i i) *
            (u (.v i) ^ 2 + busAngle u i ^ 2) ≤
        grid.curvatureBound * ‖u‖ ^ 2 := by
    calc
      ∑ i : Fin (n_b + 1),
          (grid.quadKappaFactor * (∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k) +
            2 * grid.admittanceMag i i) *
            (u (.v i) ^ 2 + busAngle u i ^ 2)
          ≤ ∑ i : Fin (n_b + 1), grid.curvatureBound * (u (.v i) ^ 2 + busAngle u i ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hcoef i) (by positivity)
      _ = grid.curvatureBound * ∑ i : Fin (n_b + 1), (u (.v i) ^ 2 + busAngle u i ^ 2) := by
            rw [← Finset.mul_sum]
      _ ≤ grid.curvatureBound * ‖u‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_v_sq_add_busAngle_sq_le_norm_sq u)
              grid.curvatureBound_nonneg
  exact hbus.trans ((mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)).trans_eq (by ring))

/-- Exact Assumption-1 curvature spectral-norm bound `‖A‖ ≤ curvatureBound * ‖λ‖_2` under per-unit
voltage cap `vUpperMax ≤ 2` and off-diagonal self-admittance dominance. -/
theorem spectralNorm_sum_tildeGHessian_le_curvatureBound (hv2 : grid.vUpperMax ≤ 2)
    (hdiag : ∀ i : Fin (n_b + 1),
      grid.admittanceMag i i ≤ ∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k)
    (lam : EqConIdx n_b n_ℓ → ℝ) {z : EqConIdx n_b n_ℓ → LiftedState n_b n_g n_ℓ}
    (hz : ∀ j : EqConIdx n_b n_ℓ, ∀ i : Fin (n_b + 1), |z j (.v i)| ≤ grid.vUpperMax) :
    Matrix.spectralNorm (∑ j : EqConIdx n_b n_ℓ, lam j • grid.tildeGHessian j (z j)) ≤
      grid.curvatureBound * Real.sqrt (∑ j : EqConIdx n_b n_ℓ, lam j ^ 2) :=
  spectralNorm_le_of_isSymm_abs_inner_le (grid.isSymm_sum_tildeGHessian lam z)
    (mul_nonneg grid.curvatureBound_nonneg (Real.sqrt_nonneg _))
    (fun u ↦ grid.abs_inner_sum_tildeGHessian_le_curvatureBound hv2 hdiag lam hz u)

end WeightedCurvature

end ACOPFGrid

end Papers.arxiv_2609_30173
