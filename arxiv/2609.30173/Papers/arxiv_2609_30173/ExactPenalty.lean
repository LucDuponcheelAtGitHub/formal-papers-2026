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

public import Papers.arxiv_2609_30173.Formulation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2609_30173.ElasticTopology
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Constraint Smoothness, Active-Jacobian Singular Values, KKT Projection, and Local Exactness

Smoothness of lifted AC-OPF constraints, active-constraint Jacobian singular-value lower bounds,
KKT characterization of Euclidean feasibility projection, and local exactness of the logarithmic
elastic AC-OPF relaxation under standard Lean axioms:
1. **Smoothness and total violation**: `C^n` smoothness (`n : WithTop ℕ∞`) of `tildeG` and `tildeH`,
   nonnegativity of `totalViolation`, and zero-violation feasibility equivalence.
2. **Smallest row singular value and KKT projection bridge**: bidirectional coercivity of
   `minSingularValue`, transpose action of `activeJacobian`, LICQ for `liftedProgram` and
   `projectionProgram`, KKT stationarity at nearest feasible points, and `ℓ_2` multiplier bounds.
3. **Local exactness of elastic AC-OPF**: slack elimination to `reducedElasticObjective`,
   nearest-point cost Lipschitz bound, logarithmic secant bound, compact-ball Taylor remainder
   bound, linearized violation lower bound, and local optimality when `L_c / σMin < min ρG ρH`.

## Main declarations
- `Papers.arxiv_2609_30173.minSingularValue_mul_norm_le_norm_transpose`,
  `le_minSingularValue_of_forall_norm_le`, `le_minSingularValue_iff`
- `Papers.arxiv_2609_30173.ACOPFGrid.contDiff_tildeG`, `contDiff_tildeH`,
  `activeJacobian_transpose_mulVec`, `hasLICQ_of_minSingularValue_pos`,
  `isProjStationaryPoint_of_mem_nearestPts`, `projStationaryPoint_multiplier_bound`
- `Papers.arxiv_2609_30173.ACOPFGrid.reducedElasticObjective_le_elasticObjective`,
  `exists_taylor_totalViolation_lower_bound`, `linearizedViolation_ge_of_mem_nearestPts`,
  `localExactness_of_licq_bound`, `localExactness_at_target`

## Source correspondence
`main.tex` (`arXiv:2609.30173v2`): `\label{assumption:main}`, `\label{eq:penfinal}`.

## Formalization Notes
None in this module; see `Papers/arxiv_2609_30173/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2609_30173

open Optimization VariationalAnalysis
open scoped BigOperators Gradient InnerProductSpace Matrix Topology

/-! ### 1. Matrix Smallest Row Singular Value and Scalar Auxiliary Bounds -/

private theorem contDiff_liftedCoord {n_b n_g n_ℓ : ℕ} {n : WithTop ℕ∞}
    (v : LiftedVar n_b n_g n_ℓ) : ContDiff ℝ n (fun x : LiftedState n_b n_g n_ℓ ↦ x v) :=
  (EuclideanSpace.proj (𝕜 := ℝ) v).contDiff

private theorem contDiff_busAngle_coord {n_b n_g n_ℓ : ℕ} {n : WithTop ℕ∞} (i : Fin (n_b + 1)) :
    ContDiff ℝ n (fun x : LiftedState n_b n_g n_ℓ ↦ busAngle x i) := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [funext fun x ↦ busAngle_zero x]; exact contDiff_const
  · rw [funext fun x ↦ busAngle_succ x j]; exact contDiff_liftedCoord (.theta j)

/-- Coercivity lower bound of `Jᵀ` in terms of the smallest row singular value `σ_{min}(J)`. -/
theorem minSingularValue_mul_norm_le_norm_transpose {m n : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] [Fintype n] [DecidableEq n] (J : Matrix m n ℝ) (w : EuclideanSpace ℝ m) :
    minSingularValue J * ‖w‖ ≤ ‖Jᵀ.toEuclideanLin w‖ := by
  rw [minSingularValue_eq_singularValue, ← J.singularValue_transpose, Matrix.singularValue_def]
  refine Jᵀ.toEuclideanLin.singularValues_mul_norm_le_norm_apply
    (Jᵀ.toEuclideanLin.rightSingularBasis.mem_spanIndices_iff.mpr fun i hi ↦ False.elim ?_)
  have hi' : (i : ℕ) < Fintype.card m := by simpa [finrank_euclideanSpace] using i.2
  have hm : 1 ≤ Fintype.card m := Fintype.card_pos
  exact hi (by simp only [Set.mem_ofPred_eq]; omega)

/-- Existence of a unit vector in `EuclideanSpace ℝ m` attaining `‖Jᵀ w‖ = minSingularValue J`. -/
theorem exists_unit_norm_transpose_eq_minSingularValue {m n : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] [Fintype n] [DecidableEq n] (J : Matrix m n ℝ) :
    ∃ w : EuclideanSpace ℝ m, ‖w‖ = 1 ∧ ‖Jᵀ.toEuclideanLin w‖ = minSingularValue J := by
  have hm : Fintype.card m - 1 < Module.finrank ℝ (EuclideanSpace ℝ m) := by
    rw [finrank_euclideanSpace]; have := Fintype.card_pos (α := m); omega
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ m)) := ⟨Fintype.card m - 1, hm⟩
  refine ⟨Jᵀ.toEuclideanLin.rightSingularBasis idx,
    Jᵀ.toEuclideanLin.rightSingularBasis.orthonormal.1 idx, ?_⟩
  rw [Jᵀ.toEuclideanLin.norm_apply_rightSingularBasis idx, minSingularValue_eq_singularValue,
    ← J.singularValue_transpose, Matrix.singularValue_def]

/-- Variational lower-bound criterion for `c ≤ minSingularValue J` via `Jᵀ` coercivity. -/
theorem le_minSingularValue_of_forall_norm_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] [Fintype n] [DecidableEq n] {J : Matrix m n ℝ} {c : ℝ}
    (h : ∀ w : EuclideanSpace ℝ m, c * ‖w‖ ≤ ‖Jᵀ.toEuclideanLin w‖) : c ≤ minSingularValue J := by
  obtain ⟨w, hw1, hJw⟩ := exists_unit_norm_transpose_eq_minSingularValue J
  have hw := h w; rwa [hw1, mul_one, hJw] at hw

/-- Exact variational equivalence between `c ≤ minSingularValue J` and uniform `Jᵀ` coercivity. -/
theorem le_minSingularValue_iff {m n : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    [Fintype n] [DecidableEq n] {J : Matrix m n ℝ} {c : ℝ} :
    c ≤ minSingularValue J ↔ ∀ w : EuclideanSpace ℝ m, c * ‖w‖ ≤ ‖Jᵀ.toEuclideanLin w‖ := by
  refine ⟨fun hc w ↦ (mul_le_mul_of_nonneg_right hc (norm_nonneg w)).trans
    (minSingularValue_mul_norm_le_norm_transpose J w), le_minSingularValue_of_forall_norm_le⟩

/-- Concavity secant lower bound `s / (1 + η) ≤ log(1 + s)` for `0 ≤ s ≤ η`. -/
private theorem div_one_add_le_log_one_add {η s : ℝ} (hs0 : 0 ≤ s) (hsη : s ≤ η) :
    s / (1 + η) ≤ Real.log (1 + s) := by
  have hs1 : 0 < 1 + s := by linarith
  calc s / (1 + η) ≤ s / (1 + s) := div_le_div_of_nonneg_left hs0 hs1 (by linarith)
    _ = 1 - (1 + s)⁻¹ := by field_simp; ring
    _ ≤ Real.log (1 + s) := Real.one_sub_inv_le_log_of_pos hs1

private theorem abs_sub_linear_le_half_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} {S : Set E} {M : ℝ}
    (hS : Convex ℝ S) (hφ : ContDiff ℝ 2 φ) (hM : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M)
    {xBar x : E} (hxBar : xBar ∈ S) (hx : x ∈ S) :
    |φ x - φ xBar - ⟪∇ φ xBar, x - xBar⟫_ℝ| ≤ (M / 2) * ‖x - xBar‖ ^ 2 := by
  let d : E := x - xBar
  have hφ1 : Differentiable ℝ φ := (hφ.of_le one_le_two).differentiable one_ne_zero
  have hφ2 : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  let g : ℝ → ℝ := fun t ↦ φ (xBar + t • d) - φ xBar - t • (fderiv ℝ φ xBar d)
  let g' : ℝ → ℝ := fun t ↦ fderiv ℝ φ (xBar + t • d) d - fderiv ℝ φ xBar d
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ xBar + s • d) d t := by
      simpa [one_smul] using ((hasDerivAt_id t).smul_const d).const_add xBar
    have hlin : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ φ xBar d) (fderiv ℝ φ xBar d) t := by
      simpa [one_smul] using (hasDerivAt_id t).smul_const (fderiv ℝ φ xBar d)
    exact ((HasFDerivAt.comp_hasDerivAt t (hφ1 (xBar + t • d)).hasFDerivAt hline).sub_const
      (φ xBar)).sub hlin
  have hh_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := fun t ↦ by
    simpa using hasDerivAt_pow 2 t
  obtain ⟨c, ⟨hc0, hc1⟩, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (f := g) (f' := g')
    (g := fun s : ℝ ↦ s ^ 2) (g' := fun s : ℝ ↦ 2 * s) zero_lt_one
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hg_deriv t)
    (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hh_deriv t)
  have hc_mem : xBar + c • d ∈ S := by
    convert hS hxBar hx (a := 1 - c) (b := c) (by linarith) hc0.le (by ring) using 1; module
  have hmvt := hS.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hφ2 z) hM hxBar hc_mem
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hc0] at hmvt
  have heval : |g' c| ≤ ‖fderiv ℝ φ (xBar + c • d) - fderiv ℝ φ xBar‖ * ‖d‖ := by
    simpa [Real.norm_eq_abs] using (fderiv ℝ φ (xBar + c • d) - fderiv ℝ φ xBar).le_opNorm d
  have hg'c : |g' c| ≤ (M / 2 * ‖d‖ ^ 2) * (2 * c) :=
    (heval.trans (mul_le_mul_of_nonneg_right hmvt (norm_nonneg d))).trans_eq (by ring)
  have h1 : g' c = (φ x - φ xBar - ⟪∇ φ xBar, d⟫_ℝ) * (2 * c) := by
    simpa [g, d, inner_gradient_left] using hc_eq
  have hrel : |φ x - φ xBar - ⟪∇ φ xBar, d⟫_ℝ| * (2 * c) = |g' c| := by
    rw [h1, abs_mul, abs_of_pos (by linarith : 0 < 2 * c)]
  exact le_of_mul_le_mul_right (hrel.trans_le hg'c) (by positivity)

private theorem posPart_sub_abs_le_posPart (a b : ℝ) : posPart a - |b| ≤ posPart (a + b) := by
  rw [posPart_def, posPart_def]
  linarith [max_le (show a ≤ max (a + b) 0 + |b| by linarith [le_max_left (a + b) 0, neg_le_abs b])
    (add_nonneg (le_max_right (a + b) 0) (abs_nonneg b))]

namespace ACOPFGrid

variable {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)

/-! ### 2. Smoothness of Lifted Constraints and Closedness of the Feasible Set -/

private theorem contDiff_pairActiveFlow_lifted {n : WithTop ℕ∞} (i k : Fin (n_b + 1)) :
    ContDiff ℝ n (fun x : LiftedState n_b n_g n_ℓ ↦
      grid.pairActiveFlow (fun m ↦ x (.v m)) (busAngle x) i k) := by
  rw [funext fun x ↦ grid.pairActiveFlow_def (fun m ↦ x (.v m)) (busAngle x) i k]
  have hθ : ContDiff ℝ n (fun x : LiftedState n_b n_g n_ℓ ↦ busAngle x i - busAngle x k) :=
    (contDiff_busAngle_coord i).sub (contDiff_busAngle_coord k)
  exact ((contDiff_liftedCoord (.v i)).mul (contDiff_liftedCoord (.v k))).mul
    ((contDiff_const.mul (Real.contDiff_cos.comp hθ)).add
      (contDiff_const.mul (Real.contDiff_sin.comp hθ)))

private theorem contDiff_pairReactiveFlow_lifted {n : WithTop ℕ∞} (i k : Fin (n_b + 1)) :
    ContDiff ℝ n (fun x : LiftedState n_b n_g n_ℓ ↦
      grid.pairReactiveFlow (fun m ↦ x (.v m)) (busAngle x) i k) := by
  rw [funext fun x ↦ grid.pairReactiveFlow_def (fun m ↦ x (.v m)) (busAngle x) i k]
  have hθ : ContDiff ℝ n (fun x : LiftedState n_b n_g n_ℓ ↦ busAngle x i - busAngle x k) :=
    (contDiff_busAngle_coord i).sub (contDiff_busAngle_coord k)
  exact ((contDiff_liftedCoord (.v i)).mul (contDiff_liftedCoord (.v k))).mul
    ((contDiff_const.mul (Real.contDiff_sin.comp hθ)).sub
      (contDiff_const.mul (Real.contDiff_cos.comp hθ)))

/-- Every lifted equality constraint `g̃_j` is `C^n` smooth for arbitrary smoothness order `n`. -/
theorem contDiff_tildeG {n : WithTop ℕ∞} (j : EqConIdx n_b n_ℓ) :
    ContDiff ℝ n (grid.tildeG j) := by
  cases j with
  | pFlowDef ℓ =>
    rw [funext (grid.tildeG_pFlowDef ℓ)]; simp only [branchActiveFlow_def]
    exact (contDiff_liftedCoord _).sub (grid.contDiff_pairActiveFlow_lifted _ _)
  | qFlowDef ℓ =>
    rw [funext (grid.tildeG_qFlowDef ℓ)]; simp only [branchReactiveFlow_def]
    exact (contDiff_liftedCoord _).sub (grid.contDiff_pairReactiveFlow_lifted _ _)
  | pBalance i =>
    rw [funext (grid.tildeG_pBalance i)]; simp only [busGenSum_def, nodalActiveInjection_def]
    refine ((ContDiff.sum fun g _ ↦ ?_).sub contDiff_const).sub
      (ContDiff.sum fun k _ ↦ grid.contDiff_pairActiveFlow_lifted i k)
    split_ifs <;> [exact contDiff_liftedCoord (.pGen g); exact contDiff_const]
  | qBalance i =>
    rw [funext (grid.tildeG_qBalance i)]; simp only [busGenSum_def, nodalReactiveInjection_def]
    refine ((ContDiff.sum fun g _ ↦ ?_).sub contDiff_const).sub
      (ContDiff.sum fun k _ ↦ grid.contDiff_pairReactiveFlow_lifted i k)
    split_ifs <;> [exact contDiff_liftedCoord (.qGen g); exact contDiff_const]

/-- Every lifted inequality constraint `h̃_k` is `C^n` smooth for arbitrary smoothness order `n`. -/
theorem contDiff_tildeH {n : WithTop ℕ∞} (k : IneqConIdx n_b n_g n_ℓ) :
    ContDiff ℝ n (grid.tildeH k) := by
  have hc := @contDiff_liftedCoord n_b n_g n_ℓ n
  cases k with
  | pGenLower g => rw [funext (grid.tildeH_pGenLower g)]; exact contDiff_const.sub (hc _)
  | pGenUpper g => rw [funext (grid.tildeH_pGenUpper g)]; exact (hc _).sub contDiff_const
  | qGenLower g => rw [funext (grid.tildeH_qGenLower g)]; exact contDiff_const.sub (hc _)
  | qGenUpper g => rw [funext (grid.tildeH_qGenUpper g)]; exact (hc _).sub contDiff_const
  | vLower i => rw [funext (grid.tildeH_vLower i)]; exact contDiff_const.sub (hc _)
  | vUpper i => rw [funext (grid.tildeH_vUpper i)]; exact (hc _).sub contDiff_const
  | branchApparent ℓ =>
    rw [funext (grid.tildeH_branchApparent ℓ)]
    exact (((hc _).pow 2).add ((hc _).pow 2)).sub contDiff_const

/-- Every lifted equality constraint `g̃_j` is differentiable on `LiftedState`. -/
theorem differentiable_tildeG (j : EqConIdx n_b n_ℓ) : Differentiable ℝ (grid.tildeG j) := by
  exact (grid.contDiff_tildeG (n := 1) j).differentiable one_ne_zero

/-- Every lifted inequality constraint `h̃_k` is differentiable on `LiftedState`. -/
theorem differentiable_tildeH (k : IneqConIdx n_b n_g n_ℓ) : Differentiable ℝ (grid.tildeH k) := by
  exact (grid.contDiff_tildeH (n := 1) k).differentiable one_ne_zero

/-- The total constraint violation `ε(x)` is nonnegative everywhere. -/
theorem totalViolation_nonneg (x : LiftedState n_b n_g n_ℓ) : 0 ≤ grid.totalViolation x := by
  rw [totalViolation_def]; simp only [posPart_def]; positivity

/-- The total constraint violation vanishes if and only if `x` is feasible. -/
@[simp] theorem totalViolation_eq_zero_iff {x : LiftedState n_b n_g n_ℓ} :
    grid.totalViolation x = 0 ↔ x ∈ grid.feasibleSet := by
  rw [totalViolation_def, mem_feasibleSet_iff,
    add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ posPart_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ posPart_nonneg _]; simp

/-! ### 3. Active-Jacobian Transpose Action, LICQ, and Projection KKT Bridge -/

/-- Packs equality and active inequality multipliers into `EuclideanSpace` on `ActiveConIdx x`. -/
def packActiveMultipliers (x : LiftedState n_b n_g n_ℓ) (lam : EqConIdx n_b n_ℓ → ℝ)
    (mu : IneqConIdx n_b n_g n_ℓ → ℝ) : EuclideanSpace ℝ (grid.ActiveConIdx x) :=
  WithLp.toLp 2 (Sum.elim lam fun k ↦ mu k.1)

@[simp] theorem packActiveMultipliers_inl (x : LiftedState n_b n_g n_ℓ)
    (lam : EqConIdx n_b n_ℓ → ℝ) (mu : IneqConIdx n_b n_g n_ℓ → ℝ) (j : EqConIdx n_b n_ℓ) :
    grid.packActiveMultipliers x lam mu (.inl j) = lam j := by rfl

@[simp] theorem packActiveMultipliers_inr (x : LiftedState n_b n_g n_ℓ)
    (lam : EqConIdx n_b n_ℓ → ℝ) (mu : IneqConIdx n_b n_g n_ℓ → ℝ)
    (k : {k : IneqConIdx n_b n_g n_ℓ // grid.tildeH k x = 0}) :
    grid.packActiveMultipliers x lam mu (.inr k) = mu k.1 := by rfl

/-- Squared Euclidean norm of `packActiveMultipliers` when inactive multipliers vanish. -/
theorem norm_sq_packActiveMultipliers (x : LiftedState n_b n_g n_ℓ) (lam : EqConIdx n_b n_ℓ → ℝ)
    (mu : IneqConIdx n_b n_g n_ℓ → ℝ) (hmu : ∀ k, grid.tildeH k x ≠ 0 → mu k = 0) :
    ‖grid.packActiveMultipliers x lam mu‖ ^ 2 = (∑ j, lam j ^ 2) + (∑ k, mu k ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  · simp only [packActiveMultipliers_inr, Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_subtype (Finset.univ.filter fun k ↦ grid.tildeH k x = 0) (by simp)
      (fun k ↦ mu k ^ 2)]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ by
      simp [hmu k (by simpa using hk)]

/-- Euclidean norm of `packActiveMultipliers` when inactive multipliers vanish. -/
theorem norm_packActiveMultipliers (x : LiftedState n_b n_g n_ℓ) (lam : EqConIdx n_b n_ℓ → ℝ)
    (mu : IneqConIdx n_b n_g n_ℓ → ℝ) (hmu : ∀ k, grid.tildeH k x ≠ 0 → mu k = 0) :
    ‖grid.packActiveMultipliers x lam mu‖ = Real.sqrt ((∑ j, lam j ^ 2) + (∑ k, mu k ^ 2)) := by
  rw [← Real.sqrt_sq (norm_nonneg _), grid.norm_sq_packActiveMultipliers x lam mu hmu]

/-- Action of `J(x)ᵀ` on packed active multipliers equals the active gradient linear combination. -/
theorem activeJacobian_transpose_mulVec (x : LiftedState n_b n_g n_ℓ) (lam : EqConIdx n_b n_ℓ → ℝ)
    (mu : IneqConIdx n_b n_g n_ℓ → ℝ) (hmu : ∀ k, grid.tildeH k x ≠ 0 → mu k = 0) :
    (grid.activeJacobian x)ᵀ.toEuclideanLin (grid.packActiveMultipliers x lam mu) =
      (∑ j, lam j • ∇ (grid.tildeG j) x) + (∑ k, mu k • ∇ (grid.tildeH k) x) := by
  ext v; change ((grid.activeJacobian x)ᵀ *ᵥ (grid.packActiveMultipliers x lam mu).ofLp) v = _
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    activeJacobian_inl, activeJacobian_inr, packActiveMultipliers_inl, packActiveMultipliers_inr,
    WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul]; congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · rw [← Finset.sum_subset (Finset.filter_subset (fun k ↦ grid.tildeH k x = 0) Finset.univ)
      fun k _ hk ↦ by simp [hmu k (by simpa using hk)]]
    rw [Finset.sum_subtype (p := fun k ↦ grid.tildeH k x = 0) _ (fun _ ↦ by simp)
      (fun k ↦ mu k * (∇ (grid.tildeH k) x).ofLp v)]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Norm lower bound on active constraint gradient combinations from `σMin ≤ minSingularValue`. -/
theorem minSingularValue_mul_sqrt_le_norm_gradient_sum {x : LiftedState n_b n_g n_ℓ} {σMin : ℝ}
    (hσ : σMin ≤ minSingularValue (grid.activeJacobian x)) (lam : EqConIdx n_b n_ℓ → ℝ)
    (mu : IneqConIdx n_b n_g n_ℓ → ℝ) (hmu : ∀ k, grid.tildeH k x ≠ 0 → mu k = 0) :
    σMin * Real.sqrt ((∑ j, lam j ^ 2) + (∑ k, mu k ^ 2)) ≤
      ‖(∑ j, lam j • ∇ (grid.tildeG j) x) + (∑ k, mu k • ∇ (grid.tildeH k) x)‖ := by
  rw [← grid.norm_packActiveMultipliers x lam mu hmu,
    ← grid.activeJacobian_transpose_mulVec x lam mu hmu]
  exact (mul_le_mul_of_nonneg_right hσ (norm_nonneg _)).trans
    (minSingularValue_mul_norm_le_norm_transpose (grid.activeJacobian x) _)

private theorem hasLICQ_of_minSingularValue_pos_aux {x : LiftedState n_b n_g n_ℓ}
    {P : NonlinearProgram (LiftedState n_b n_g n_ℓ) (EqConIdx n_b n_ℓ) (IneqConIdx n_b n_g n_ℓ)}
    (hEq : ∀ j, P.eqCon j = grid.tildeG j) (hIneq : ∀ k y, P.ineqCon k y = -grid.tildeH k y)
    (hσ : 0 < minSingularValue (grid.activeJacobian x)) : P.HasLICQ x := by
  rw [P.hasLICQ_iff_forall_sum_eq_zero]; intro lam mu hact hsum
  have hmu0 : ∀ k, grid.tildeH k x ≠ 0 → (-mu k) = 0 := fun k hk ↦ by
    have hkact : k ∉ P.activeSet x := by simp [NonlinearProgram.mem_activeSet_iff, hIneq k x, hk]
    simp [hact k hkact]
  have hgrad0 : (∑ j, lam j • ∇ (grid.tildeG j) x) + (∑ k, (-mu k) • ∇ (grid.tildeH k) x) = 0 := by
    apply (InnerProductSpace.toDual ℝ (LiftedState n_b n_g n_ℓ)).injective
    have hIneqF : ∀ k, fderiv ℝ (P.ineqCon k) x = -fderiv ℝ (grid.tildeH k) x := fun k ↦ by
      rw [show P.ineqCon k = -grid.tildeH k from funext (hIneq k), fderiv_neg]
    simpa [map_add, map_sum, map_smul, hEq, hIneqF] using hsum
  have hle := grid.minSingularValue_mul_sqrt_le_norm_gradient_sum le_rfl lam (fun k ↦ -mu k) hmu0
  rw [hgrad0, norm_zero] at hle
  have hsq0 : 0 ≤ (∑ j, lam j ^ 2) + (∑ k, (-mu k) ^ 2) :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hZero := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp ((Real.sqrt_eq_zero hsq0).mp
      (le_antisymm (nonpos_of_mul_nonpos_right hle hσ) (Real.sqrt_nonneg _)))
  have hlam0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hZero.1
  have hmu0' := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hZero.2
  exact ⟨funext fun j ↦ sq_eq_zero_iff.mp (hlam0 j (Finset.mem_univ j)),
    funext fun k ↦ neg_eq_zero.mp (sq_eq_zero_iff.mp (hmu0' k (Finset.mem_univ k)))⟩

/-- Strict positivity of `minSingularValue (grid.activeJacobian x)` implies LICQ for both the
lifted AC-OPF program and the Euclidean feasibility projection program. -/
theorem hasLICQ_of_minSingularValue_pos {x : LiftedState n_b n_g n_ℓ}
    (xHat : LiftedState n_b n_g n_ℓ) (hσ : 0 < minSingularValue (grid.activeJacobian x)) :
    grid.liftedProgram.HasLICQ x ∧ (grid.projectionProgram xHat).HasLICQ x := by
  exact ⟨grid.hasLICQ_of_minSingularValue_pos_aux grid.liftedProgram_eqCon
      grid.liftedProgram_ineqCon hσ,
    grid.hasLICQ_of_minSingularValue_pos_aux (grid.projectionProgram_eqCon xHat)
      (fun k y ↦ grid.projectionProgram_ineqCon xHat y k) hσ⟩

private theorem gradient_projectionObj (xHat ξ : LiftedState n_b n_g n_ℓ) :
    DifferentiableAt ℝ (grid.projectionProgram xHat).obj ξ ∧
      ∇ (grid.projectionProgram xHat).obj ξ = ξ - xHat := by
  rw [show (grid.projectionProgram xHat).obj =
    ((1 / 2 : ℝ) • fun y : LiftedState n_b n_g n_ℓ ↦ ‖y - xHat‖ ^ 2) from
    funext (grid.projectionProgram_obj xHat)]
  refine ⟨(TauCeti.hasGradientAt_norm_sq_sub xHat ξ).differentiableAt.const_smul (1 / 2 : ℝ), ?_⟩
  rw [TauCeti.gradient_const_smul, TauCeti.gradient_norm_sq_sub, RCLike.conj_to_real, smul_smul]
  norm_num

/-- Feasible local minimizers of the projection objective with positive active-Jacobian minimum
singular value satisfy `grid.IsProjStationaryPoint xHat ξ`. -/
theorem isProjStationaryPoint_of_isLocalMinOn {xHat ξ : LiftedState n_b n_g n_ℓ}
    (hfeas : ξ ∈ grid.feasibleSet)
    (hmin : IsLocalMinOn (grid.projectionProgram xHat).obj grid.feasibleSet ξ)
    (hσ : 0 < minSingularValue (grid.activeJacobian ξ)) : grid.IsProjStationaryPoint xHat ξ := by
  have hPfeas : (grid.projectionProgram xHat).IsFeasible ξ := by
    rwa [← NonlinearProgram.mem_feasibleSet_iff, projectionProgram_feasibleSet]
  have hPmin : IsLocalMinOn (grid.projectionProgram xHat).obj
      (grid.projectionProgram xHat).feasibleSet ξ := by simpa [projectionProgram_feasibleSet]
  obtain ⟨hObjDiff, hObjGrad⟩ := grid.gradient_projectionObj xHat ξ
  have hEqDiff : ∀ j, ContDiffAt ℝ 1 ((grid.projectionProgram xHat).eqCon j) ξ := fun j ↦ by
    rw [grid.projectionProgram_eqCon xHat j]; exact (grid.contDiff_tildeG (n := 1) j).contDiffAt
  have hIneqEq : ∀ k, (grid.projectionProgram xHat).ineqCon k = -grid.tildeH k := fun k ↦
    funext fun y ↦ grid.projectionProgram_ineqCon xHat y k
  have hIneqDiff : ∀ k, ContDiffAt ℝ 1 ((grid.projectionProgram xHat).ineqCon k) ξ := fun k ↦ by
    rw [hIneqEq k]; exact (grid.contDiff_tildeH (n := 1) k).neg.contDiffAt
  obtain ⟨μ, lam, hkkt⟩ :=
    (grid.projectionProgram xHat).exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
      hPfeas hPmin hObjDiff hEqDiff hIneqDiff (grid.hasLICQ_of_minSingularValue_pos xHat hσ).2
  rcases (NonlinearProgram.isKKTPoint_iff_gradient _ _ _ _).mp hkkt with ⟨_, hlam0, hcompl, hstat⟩
  rw [hObjGrad] at hstat; rw [grid.isProjStationaryPoint_iff]
  refine ⟨hfeas, fun j ↦ -μ j, lam, hlam0, fun k ↦ ?_, ?_⟩
  · have hc := hcompl k; rwa [projectionProgram_ineqCon, mul_neg, neg_eq_zero] at hc
  · have hIG : ∀ k, ∇ ((grid.projectionProgram xHat).ineqCon k) ξ = -∇ (grid.tildeH k) ξ :=
      fun k ↦ by rw [hIneqEq k]; exact TauCeti.gradient_neg
    simp only [projectionProgram_eqCon, hIG, smul_neg, neg_smul, Finset.sum_neg_distrib,
      sub_neg_eq_add] at hstat ⊢
    calc xHat - ξ = -((ξ - xHat) - (∑ j, μ j • ∇ (grid.tildeG j) ξ) +
          (∑ k, lam k • ∇ (grid.tildeH k) ξ)) +
          (-(∑ j, μ j • ∇ (grid.tildeG j) ξ) + (∑ k, lam k • ∇ (grid.tildeH k) ξ)) := by abel
      _ = _ := by rw [hstat, neg_zero, zero_add]

/-- Every Euclidean nearest feasible point `ξ ∈ nearestPts grid.feasibleSet xHat` with
`0 < minSingularValue (grid.activeJacobian ξ)` is a KKT projection stationary point. -/
theorem isProjStationaryPoint_of_mem_nearestPts {xHat ξ : LiftedState n_b n_g n_ℓ}
    (hξ : ξ ∈ nearestPts grid.feasibleSet xHat)
    (hσ : 0 < minSingularValue (grid.activeJacobian ξ)) : grid.IsProjStationaryPoint xHat ξ := by
  rcases mem_nearestPts_iff.mp hξ with ⟨hfeas, hdist⟩
  refine grid.isProjStationaryPoint_of_isLocalMinOn hfeas (IsMinOn.isLocalMinOn fun y hy ↦ ?_) hσ
  change (grid.projectionProgram xHat).obj ξ ≤ (grid.projectionProgram xHat).obj y
  rw [projectionProgram_obj, projectionProgram_obj]
  have hd : ‖ξ - xHat‖ ≤ ‖y - xHat‖ := by simpa [dist_comm xHat, dist_eq_norm] using hdist y hy
  linarith [pow_le_pow_left₀ (norm_nonneg _) hd 2]

/-- Explicit `ℓ_2` multiplier bounds for any projection KKT multiplier pair `(lam, mu)`. -/
theorem projStationaryPoint_multiplier_bound {xHat ξ : LiftedState n_b n_g n_ℓ}
    {lam : EqConIdx n_b n_ℓ → ℝ} {mu : IneqConIdx n_b n_g n_ℓ → ℝ} {σMin : ℝ}
    (hcompl : ∀ k, mu k * grid.tildeH k ξ = 0)
    (hstat : xHat - ξ = (∑ j, lam j • ∇ (grid.tildeG j) ξ) + (∑ k, mu k • ∇ (grid.tildeH k) ξ))
    (hσ_pos : 0 < σMin) (hσ : σMin ≤ minSingularValue (grid.activeJacobian ξ)) :
    Real.sqrt (∑ j, lam j ^ 2) ≤ ‖xHat - ξ‖ / σMin ∧
      Real.sqrt ((∑ j, lam j ^ 2) + (∑ k, mu k ^ 2)) ≤ ‖xHat - ξ‖ / σMin := by
  have hle := grid.minSingularValue_mul_sqrt_le_norm_gradient_sum hσ lam mu fun k hk ↦
    (mul_eq_zero.mp (hcompl k)).resolve_right hk
  rw [← hstat] at hle; have hfull := (le_div_iff₀' hσ_pos).mpr hle
  exact ⟨(Real.sqrt_le_sqrt (le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).trans hfull, hfull⟩

/-! ### 4. Local Exactness of the Logarithmic Elastic AC-OPF Relaxation -/

/-- Eliminating slacks in `Ω` via `s^{g̃} = |g̃(x)|` and `s^{h̃} = [h̃(x)]_+` never increases the
elastic objective when `0 ≤ ρG` and `0 ≤ ρH`. -/
theorem reducedElasticObjective_le_elasticObjective {ρG ρH : ℝ} (hρG : 0 ≤ ρG) (hρH : 0 ≤ ρH)
    {z : ElasticState n_b n_g n_ℓ} (hz : z ∈ grid.elasticFeasibleSet) :
    grid.reducedElasticObjective ρG ρH z.1 ≤ grid.elasticObjective ρG ρH z := by
  rcases grid.mem_elasticFeasibleSet_iff.mp hz with ⟨hG, hH⟩
  rw [reducedElasticObjective_def, elasticObjective_def]
  have hsumG : (∑ j, Real.log (1 + |grid.tildeG j z.1|)) ≤ ∑ j, Real.log (1 + z.2.1 j) :=
    Finset.sum_le_sum fun j _ ↦ Real.log_le_log (by positivity) (by linarith [hG j])
  have hsumH : (∑ k, Real.log (1 + posPart (grid.tildeH k z.1))) ≤ ∑ k, Real.log (1 + z.2.2 k) :=
    Finset.sum_le_sum fun k _ ↦ Real.log_le_log
      (by linarith [posPart_nonneg (grid.tildeH k z.1)]) (by linarith [hH k])
  linarith [mul_le_mul_of_nonneg_left hsumG hρG, mul_le_mul_of_nonneg_left hsumH hρH]

/-- On the feasible set `F`, `reducedElasticObjective` coincides with `liftedCost`. -/
theorem reducedElasticObjective_eq_liftedCost_of_mem_feasibleSet (ρG ρH : ℝ)
    {x : LiftedState n_b n_g n_ℓ} (hx : x ∈ grid.feasibleSet) :
    grid.reducedElasticObjective ρG ρH x = grid.liftedCost x := by
  rcases grid.mem_feasibleSet_iff.mp hx with ⟨hG, hH⟩
  have hH0 : ∀ k, posPart (grid.tildeH k x) = 0 := fun k ↦ (posPart_eq_zero_iff _).mpr (hH k)
  simp [reducedElasticObjective_def, hG, hH0]

/-- Local optimality of `xStar ∈ F` for `reducedElasticObjective` implies constrained local
optimality of `(xStar, 0, 0)` for `elasticObjective` over `Ω`. -/
theorem isLocalMinOn_elasticObjective_of_isLocalMin_reduced {ρG ρH : ℝ} (hρG : 0 ≤ ρG)
    (hρH : 0 ≤ ρH) {xStar : LiftedState n_b n_g n_ℓ} (hxStar : xStar ∈ grid.feasibleSet)
    (hmin : IsLocalMin (grid.reducedElasticObjective ρG ρH) xStar) :
    IsLocalMinOn (grid.elasticObjective ρG ρH) grid.elasticFeasibleSet (xStar, 0, 0) := by
  have hpre : (fun z : ElasticState n_b n_g n_ℓ ↦ z.1) ⁻¹'
      {x | grid.reducedElasticObjective ρG ρH xStar ≤ grid.reducedElasticObjective ρG ρH x} ∈
      𝓝 (xStar, (0 : EqSlack n_b n_ℓ), 0) := continuous_fst.continuousAt.preimage_mem_nhds hmin
  filter_upwards [nhdsWithin_le_nhds hpre, self_mem_nhdsWithin] with z hz1 hzΩ
  change grid.elasticObjective ρG ρH (xStar, 0, 0) ≤ grid.elasticObjective ρG ρH z
  rw [elasticObjective_zero_slack, ← grid.reducedElasticObjective_eq_liftedCost_of_mem_feasibleSet
    ρG ρH hxStar]
  exact hz1.trans (grid.reducedElasticObjective_le_elasticObjective hρG hρH hzΩ)

/-- Nearest-point Lipschitz lower bound on `liftedCost` around a feasible local minimizer. -/
theorem liftedCost_lower_bound_of_mem_nearestPts {xStar x xBar : LiftedState n_b n_g n_ℓ}
    {R₀ r₀ L_c : ℝ} (hxStar : xStar ∈ grid.feasibleSet) (hr₀_le : r₀ ≤ R₀)
    (hmin_r₀ : ∀ ξ ∈ grid.feasibleSet ∩ Metric.closedBall xStar r₀,
      grid.liftedCost xStar ≤ grid.liftedCost ξ)
    (hCostDiff : ∀ y ∈ Metric.closedBall xStar R₀, DifferentiableAt ℝ grid.liftedCost y)
    (hCostGrad : ∀ y ∈ Metric.closedBall xStar R₀, ‖∇ grid.liftedCost y‖ ≤ L_c)
    (hx_ball : ‖x - xStar‖ ≤ r₀ / 2) (hxBar : xBar ∈ nearestPts grid.feasibleSet x) :
    grid.liftedCost xStar - L_c * ‖x - xBar‖ ≤ grid.liftedCost x ∧
      xBar ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀ ∧
      x ∈ Metric.closedBall xStar R₀ ∧ ‖x - xBar‖ ≤ ‖x - xStar‖ := by
  rcases mem_nearestPts_iff.mp hxBar with ⟨hxBar_feas, hxBar_dist⟩
  have hd_le : ‖x - xBar‖ ≤ ‖x - xStar‖ := by simpa [dist_eq_norm] using hxBar_dist xStar hxStar
  have hr₀_nonneg : 0 ≤ r₀ := by linarith [norm_nonneg (x - xStar)]
  have hx_in_R₀ : x ∈ Metric.closedBall xStar R₀ := by
    rw [Metric.mem_closedBall, dist_eq_norm]; linarith
  have hxBar_in_r₀ : xBar ∈ Metric.closedBall xStar r₀ := by
    rw [Metric.mem_closedBall, dist_eq_norm]; have htri := dist_triangle xBar x xStar
    rw [dist_comm xBar x] at htri; simp only [dist_eq_norm] at htri; linarith
  have hxBar_in_R₀ := Metric.closedBall_subset_closedBall hr₀_le hxBar_in_r₀
  have hFDeriv : ∀ y ∈ Metric.closedBall xStar R₀, ‖fderiv ℝ grid.liftedCost y‖ ≤ L_c := fun y hy ↦
    (TauCeti.norm_gradient_eq_norm_fderiv _ _).symm.trans_le (hCostGrad y hy)
  have hLip := (convex_closedBall xStar R₀).norm_image_sub_le_of_norm_fderiv_le hCostDiff hFDeriv
    hxBar_in_R₀ hx_in_R₀
  rw [Real.norm_eq_abs] at hLip
  exact ⟨by linarith [(abs_le.mp hLip).1, hmin_r₀ xBar ⟨hxBar_feas, hxBar_in_r₀⟩],
    ⟨hxBar_feas, hxBar_in_R₀⟩, hx_in_R₀, hd_le⟩

/-- Logarithmic penalty lower bound in terms of `totalViolation` when `totalViolation x ≤ η`. -/
theorem penalty_lower_bound_of_totalViolation_le {ρG ρH η : ℝ} (hMin : 0 ≤ min ρG ρH)
    {x : LiftedState n_b n_g n_ℓ} (hViol : grid.totalViolation x ≤ η) :
    min ρG ρH / (1 + η) * grid.totalViolation x ≤
      ρG * (∑ j, Real.log (1 + |grid.tildeG j x|)) +
        ρH * (∑ k, Real.log (1 + posPart (grid.tildeH k x))) := by
  have hG_le : ∀ j, |grid.tildeG j x| ≤ η := fun j ↦ by
    have hj := Finset.single_le_sum (fun j' _ ↦ abs_nonneg (grid.tildeG j' x)) (Finset.mem_univ j)
    have hH0 : 0 ≤ ∑ k, posPart (grid.tildeH k x) := Finset.sum_nonneg fun _ _ ↦ posPart_nonneg _
    rw [totalViolation_def] at hViol; linarith
  have hH_le : ∀ k, posPart (grid.tildeH k x) ≤ η := fun k ↦ by
    have hk := Finset.single_le_sum (fun k' _ ↦ posPart_nonneg (grid.tildeH k' x))
      (Finset.mem_univ k)
    have hG0 : 0 ≤ ∑ j, |grid.tildeG j x| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [totalViolation_def] at hViol; linarith
  have hLogG : (∑ j, |grid.tildeG j x| / (1 + η)) ≤ ∑ j, Real.log (1 + |grid.tildeG j x|) :=
    Finset.sum_le_sum fun j _ ↦ div_one_add_le_log_one_add (abs_nonneg _) (hG_le j)
  have hLogH : (∑ k, posPart (grid.tildeH k x) / (1 + η)) ≤
      ∑ k, Real.log (1 + posPart (grid.tildeH k x)) :=
    Finset.sum_le_sum fun k _ ↦ div_one_add_le_log_one_add (posPart_nonneg _) (hH_le k)
  have hLG0 : 0 ≤ ∑ j, Real.log (1 + |grid.tildeG j x|) :=
    Finset.sum_nonneg fun j _ ↦ Real.log_nonneg (by linarith [abs_nonneg (grid.tildeG j x)])
  have hLH0 : 0 ≤ ∑ k, Real.log (1 + posPart (grid.tildeH k x)) :=
    Finset.sum_nonneg fun k _ ↦ Real.log_nonneg (by linarith [posPart_nonneg (grid.tildeH k x)])
  calc min ρG ρH / (1 + η) * grid.totalViolation x
      = min ρG ρH * ((∑ j, |grid.tildeG j x| / (1 + η)) +
          (∑ k, posPart (grid.tildeH k x) / (1 + η))) := by
        rw [totalViolation_def, ← Finset.sum_div, ← Finset.sum_div]; ring
    _ ≤ min ρG ρH * ((∑ j, Real.log (1 + |grid.tildeG j x|)) +
          (∑ k, Real.log (1 + posPart (grid.tildeH k x)))) :=
        mul_le_mul_of_nonneg_left (add_le_add hLogG hLogH) hMin
    _ ≤ ρG * (∑ j, Real.log (1 + |grid.tildeG j x|)) +
          ρH * (∑ k, Real.log (1 + posPart (grid.tildeH k x))) := by
        rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hLG0)
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hLH0)

/-- First-order linearized constraint violation `ε^∇(x)` around a reference point `xBar`. -/
noncomputable def linearizedViolation (xBar x : LiftedState n_b n_g n_ℓ) : ℝ :=
  (∑ j : EqConIdx n_b n_ℓ, |⟪∇ (grid.tildeG j) xBar, x - xBar⟫_ℝ|) +
    (∑ k ∈ Finset.univ.filter (fun k : IneqConIdx n_b n_g n_ℓ ↦ grid.tildeH k xBar = 0),
      posPart ⟪∇ (grid.tildeH k) xBar, x - xBar⟫_ℝ)

/-- Definitional unfolding of `ACOPFGrid.linearizedViolation`. -/
theorem linearizedViolation_def (xBar x : LiftedState n_b n_g n_ℓ) :
    grid.linearizedViolation xBar x = (∑ j, |⟪∇ (grid.tildeG j) xBar, x - xBar⟫_ℝ|) +
      (∑ k ∈ Finset.univ.filter (fun k ↦ grid.tildeH k xBar = 0),
        posPart ⟪∇ (grid.tildeH k) xBar, x - xBar⟫_ℝ) := by rfl

/-- The linearized constraint violation `ε^∇` is nonnegative. -/
theorem linearizedViolation_nonneg (xBar x : LiftedState n_b n_g n_ℓ) :
    0 ≤ grid.linearizedViolation xBar x := by
  rw [linearizedViolation_def]; simp only [posPart_def]; positivity

/-- Second-order Taylor lower bound on `totalViolation` over `Metric.closedBall xStar R₀`. -/
theorem exists_taylor_totalViolation_lower_bound (xStar : LiftedState n_b n_g n_ℓ) (R₀ : ℝ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ xBar ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀,
      ∀ x ∈ Metric.closedBall xStar R₀,
        grid.linearizedViolation xBar x - (Λ / 2) * ‖x - xBar‖ ^ 2 ≤ grid.totalViolation x := by
  let S : Set (LiftedState n_b n_g n_ℓ) := Metric.closedBall xStar R₀
  have hS_comp : IsCompact S := isCompact_closedBall xStar R₀
  have hS_conv : Convex ℝ S := convex_closedBall xStar R₀
  have hbnd : ∀ φ : LiftedState n_b n_g n_ℓ → ℝ, ContDiff ℝ 2 φ →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M := fun φ hφ ↦ by
    have hcont : Continuous fun z ↦ ‖fderiv ℝ (fderiv ℝ φ) z‖ :=
      ((hφ.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) le_rfl).continuous.norm
    obtain ⟨C, hC⟩ := hS_comp.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨max C 0, le_max_right _ _,
      fun z hz ↦ (Real.le_norm_self _).trans ((hC z hz).trans (le_max_left _ _))⟩
  choose MG hMG0 hMG using fun j ↦ hbnd _ (grid.contDiff_tildeG (n := 2) j)
  choose MH hMH0 hMH using fun k ↦ hbnd _ (grid.contDiff_tildeH (n := 2) k)
  refine ⟨(∑ j, MG j) + (∑ k, MH k),
    add_nonneg (Finset.sum_nonneg fun j _ ↦ hMG0 j) (Finset.sum_nonneg fun k _ ↦ hMH0 k), ?_⟩
  rintro xBar ⟨hxBar_feas, hxBar_S⟩ x hx_S; rw [mem_feasibleSet_iff] at hxBar_feas
  have hG_each : ∀ j, |⟪∇ (grid.tildeG j) xBar, x - xBar⟫_ℝ| - (MG j / 2) * ‖x - xBar‖ ^ 2 ≤
      |grid.tildeG j x| := fun j ↦ by
    have hrem := abs_sub_linear_le_half_mul_norm_sq hS_conv (grid.contDiff_tildeG (n := 2) j)
      (hMG j) hxBar_S hx_S
    rw [hxBar_feas.1 j, sub_zero, abs_sub_comm] at hrem
    linarith [abs_sub_abs_le_abs_sub ⟪∇ (grid.tildeG j) xBar, x - xBar⟫_ℝ (grid.tildeG j x)]
  have hH_each : ∀ k, (if grid.tildeH k xBar = 0 then posPart ⟪∇ (grid.tildeH k) xBar, x - xBar⟫_ℝ
      else 0) - (MH k / 2) * ‖x - xBar‖ ^ 2 ≤ posPart (grid.tildeH k x) := fun k ↦ by
    by_cases hk : grid.tildeH k xBar = 0
    · simp only [hk, ↓reduceIte]
      have hrem := abs_sub_linear_le_half_mul_norm_sq hS_conv (grid.contDiff_tildeH (n := 2) k)
        (hMH k) hxBar_S hx_S
      have hp := posPart_sub_abs_le_posPart ⟪∇ (grid.tildeH k) xBar, x - xBar⟫_ℝ
        (grid.tildeH k x - ⟪∇ (grid.tildeH k) xBar, x - xBar⟫_ℝ)
      rw [hk, sub_zero] at hrem; rw [add_sub_cancel] at hp; linarith
    · simp only [hk, ↓reduceIte, zero_sub]
      linarith [mul_nonneg (div_nonneg (hMH0 k) zero_le_two) (sq_nonneg ‖x - xBar‖),
        posPart_nonneg (grid.tildeH k x)]
  have hsumG := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hG_each j
  have hsumH := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hH_each k
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div] at hsumG
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_mul, ← Finset.sum_div] at hsumH
  rw [linearizedViolation_def, totalViolation_def]; linarith

/-- Linearized violation lower bound `σMin * ‖x - xBar‖ ≤ linearizedViolation xBar x` at any KKT
projection stationary point `xBar` with `σMin ≤ minSingularValue (grid.activeJacobian xBar)`. -/
theorem linearizedViolation_ge_of_isProjStationaryPoint {x xBar : LiftedState n_b n_g n_ℓ}
    {σMin : ℝ} (hstat : grid.IsProjStationaryPoint x xBar) (hσ_pos : 0 < σMin)
    (hσ : σMin ≤ minSingularValue (grid.activeJacobian xBar)) :
    σMin * ‖x - xBar‖ ≤ grid.linearizedViolation xBar x := by
  rcases (grid.isProjStationaryPoint_iff x xBar).mp hstat with ⟨_, lam, mu, hmu0, hcompl, hgrad⟩
  by_cases hd0 : ‖x - xBar‖ = 0
  · rw [hd0, mul_zero]; exact grid.linearizedViolation_nonneg xBar x
  have hd_pos : 0 < ‖x - xBar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
  let W := Real.sqrt ((∑ j, lam j ^ 2) + (∑ k, mu k ^ 2))
  have hW_bound := (grid.projStationaryPoint_multiplier_bound hcompl hgrad hσ_pos hσ).2
  have hlam_W : ∀ j, |lam j| ≤ W := fun j ↦ by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt ((Finset.single_le_sum
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  have hmu_W : ∀ k, mu k ≤ W := fun k ↦ by
    rw [← abs_of_nonneg (hmu0 k), ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt
      ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  have hinner : ‖x - xBar‖ ^ 2 = (∑ j, lam j * ⟪∇ (grid.tildeG j) xBar, x - xBar⟫_ℝ) +
      (∑ k, mu k * ⟪∇ (grid.tildeH k) xBar, x - xBar⟫_ℝ) := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 1 [hgrad]; rw [inner_add_left, sum_inner, sum_inner]; simp [inner_smul_left]
  have hsumG : (∑ j, lam j * ⟪∇ (grid.tildeG j) xBar, x - xBar⟫_ℝ) ≤
      W * ∑ j, |⟪∇ (grid.tildeG j) xBar, x - xBar⟫_ℝ| := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hlam_W j) (abs_nonneg _)
  have hsumH : (∑ k, mu k * ⟪∇ (grid.tildeH k) xBar, x - xBar⟫_ℝ) ≤
      W * ∑ k ∈ Finset.univ.filter (fun k ↦ grid.tildeH k xBar = 0),
        posPart ⟪∇ (grid.tildeH k) xBar, x - xBar⟫_ℝ := by
    rw [Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hk : grid.tildeH k xBar = 0
    · simp only [hk, ↓reduceIte]; exact (mul_le_mul_of_nonneg_left (le_posPart_self _)
        (hmu0 k)).trans (mul_le_mul_of_nonneg_right (hmu_W k) (posPart_nonneg _))
    · simp [hk, (mul_eq_zero.mp (hcompl k)).resolve_right hk]
  have hprod : ‖x - xBar‖ ^ 2 ≤ (‖x - xBar‖ / σMin) * grid.linearizedViolation xBar x := by
    refine (show ‖x - xBar‖ ^ 2 ≤ W * grid.linearizedViolation xBar x from ?_).trans
      (mul_le_mul_of_nonneg_right hW_bound (grid.linearizedViolation_nonneg xBar x))
    rw [hinner, linearizedViolation_def, mul_add]; exact add_le_add hsumG hsumH
  have hmul : (σMin * ‖x - xBar‖) * ‖x - xBar‖ ≤ grid.linearizedViolation xBar x * ‖x - xBar‖ := by
    have h1 := mul_le_mul_of_nonneg_left hprod hσ_pos.le
    have h2 : σMin * (‖x - xBar‖ / σMin * grid.linearizedViolation xBar x) =
        grid.linearizedViolation xBar x * ‖x - xBar‖ := by field_simp [hσ_pos.ne']
    linarith [show (σMin * ‖x - xBar‖) * ‖x - xBar‖ = σMin * ‖x - xBar‖ ^ 2 by ring]
  exact le_of_mul_le_mul_right hmul hd_pos

/-- Linearized violation lower bound at any nearest feasible point `xBar`. -/
theorem linearizedViolation_ge_of_mem_nearestPts {x xBar : LiftedState n_b n_g n_ℓ} {σMin : ℝ}
    (hxBar : xBar ∈ nearestPts grid.feasibleSet x) (hσ_pos : 0 < σMin)
    (hσ : σMin ≤ minSingularValue (grid.activeJacobian xBar)) :
    σMin * ‖x - xBar‖ ≤ grid.linearizedViolation xBar x := by
  exact grid.linearizedViolation_ge_of_isProjStationaryPoint
    (grid.isProjStationaryPoint_of_mem_nearestPts hxBar (hσ_pos.trans_le hσ)) hσ_pos hσ

/-- Local exactness of the logarithmic elastic AC-OPF relaxation under uniform LICQ on
`F ∩ closedBall xStar R₀` and penalty threshold `L_c / σMin < min ρG ρH`. -/
theorem localExactness_of_licq_bound {xStar : LiftedState n_b n_g n_ℓ} {R₀ σMin L_c ρG ρH : ℝ}
    (hxStar : xStar ∈ grid.feasibleSet)
    (hLocalMin : IsLocalMinOn grid.liftedCost grid.feasibleSet xStar) (hR₀ : 0 < R₀)
    (hσMin : 0 < σMin) (hLICQ : ∀ x ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀,
      σMin ≤ minSingularValue (grid.activeJacobian x))
    (hCostDiff : ∀ x ∈ Metric.closedBall xStar R₀, ContDiffAt ℝ 1 grid.liftedCost x)
    (hLc : 0 < L_c) (hCostGrad : ∀ x ∈ Metric.closedBall xStar R₀, ‖∇ grid.liftedCost x‖ ≤ L_c)
    (hRho : L_c / σMin < min ρG ρH) :
    IsLocalMin (grid.reducedElasticObjective ρG ρH) xStar ∧
      IsLocalMinOn (grid.elasticObjective ρG ρH) grid.elasticFeasibleSet (xStar, 0, 0) := by
  set ρMin : ℝ := min ρG ρH; have hρMin_pos : 0 < ρMin := (div_pos hLc hσMin).trans hRho
  have hdiv_lt : L_c / ρMin < σMin :=
    (div_lt_iff₀ hρMin_pos).mpr (by linarith [(div_lt_iff₀ hσMin).mp hRho])
  set σ : ℝ := (L_c / ρMin + σMin) / 2 with hσ_def
  have hσ_pos : 0 < σ := by linarith [div_pos hLc hρMin_pos]
  have hρσ_gt : L_c < ρMin * σ := by
    linarith [(div_lt_iff₀ hρMin_pos).mp (show L_c / ρMin < σ by linarith)]
  set η : ℝ := ρMin * σ / L_c - 1 with hη_def
  have hη_pos : 0 < η := by linarith [(one_lt_div hLc).mpr hρσ_gt]
  obtain ⟨r₁, hr₁_pos, hr₁_min⟩ := Metric.mem_nhdsWithin_iff.mp hLocalMin
  set r₀ : ℝ := min (r₁ / 2) R₀
  have hmin_r₀ : ∀ ξ ∈ grid.feasibleSet ∩ Metric.closedBall xStar r₀,
      grid.liftedCost xStar ≤ grid.liftedCost ξ := fun ξ ⟨hξF, hξB⟩ ↦
    hr₁_min ⟨Metric.mem_ball.mpr (by
      linarith [(Metric.mem_closedBall.mp hξB).trans (min_le_left (r₁ / 2) R₀)]), hξF⟩
  obtain ⟨r₂, hr₂_pos, hr₂_viol⟩ :=
    Metric.continuousAt_iff.mp grid.continuous_totalViolation.continuousAt η hη_pos
  obtain ⟨Λ, hΛ0, hTaylor⟩ := grid.exists_taylor_totalViolation_lower_bound xStar R₀
  set Λ' : ℝ := Λ + 1; have hΛ'_pos : 0 < Λ' := by linarith
  set r : ℝ := min (r₀ / 2) (min (r₂ / 2) (2 * (σMin - σ) / Λ'))
  have hr_pos : 0 < r := lt_min (half_pos (lt_min (half_pos hr₁_pos) hR₀))
    (lt_min (half_pos hr₂_pos) (div_pos (by linarith) hΛ'_pos))
  have hRedMin : IsLocalMin (grid.reducedElasticObjective ρG ρH) xStar := by
    filter_upwards [Metric.closedBall_mem_nhds xStar hr_pos] with x hx
    change grid.reducedElasticObjective ρG ρH xStar ≤ grid.reducedElasticObjective ρG ρH x
    have hx_dist : ‖x - xStar‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    obtain ⟨xBar, hxBar_near⟩ :=
      nonempty_nearestPts_of_isClosed ⟨xStar, hxStar⟩ grid.isClosed_feasibleSet x
    obtain ⟨hCost_lb, hxBar_FR₀, hx_R₀, hd_le⟩ :=
      grid.liftedCost_lower_bound_of_mem_nearestPts hxStar (min_le_right _ _) hmin_r₀
        (fun y hy ↦ (hCostDiff y hy).differentiableAt one_ne_zero) hCostGrad
        (hx_dist.trans (min_le_left _ _)) hxBar_near
    have hLin_lb := grid.linearizedViolation_ge_of_mem_nearestPts hxBar_near hσMin
      (hLICQ xBar hxBar_FR₀)
    have hTay_lb := hTaylor xBar hxBar_FR₀ x hx_R₀
    have hd_Λ : (Λ / 2) * ‖x - xBar‖ ≤ σMin - σ := by
      have hd_r : ‖x - xBar‖ ≤ 2 * (σMin - σ) / Λ' :=
        hd_le.trans (hx_dist.trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h3 : (Λ' / 2) * (2 * (σMin - σ) / Λ') = σMin - σ := by field_simp [hΛ'_pos.ne']
      have hle_Λ : (Λ / 2) * ‖x - xBar‖ ≤ (Λ' / 2) * ‖x - xBar‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      linarith [mul_le_mul_of_nonneg_left hd_r (by positivity : 0 ≤ Λ' / 2)]
    have hViol_lb : σ * ‖x - xBar‖ ≤ grid.totalViolation x := by
      have hquad : (Λ / 2) * ‖x - xBar‖ ^ 2 ≤ (σMin - σ) * ‖x - xBar‖ := by
        rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hd_Λ (norm_nonneg _)
      linarith
    have hViol_le_η : grid.totalViolation x ≤ η := by
      have hlt := hr₂_viol (by
        rw [dist_eq_norm]; linarith [hx_dist.trans ((min_le_right _ _).trans (min_le_left _ _))])
      rw [grid.totalViolation_eq_zero_iff.mpr hxStar, Real.dist_eq, sub_zero,
        abs_of_nonneg (grid.totalViolation_nonneg x)] at hlt; exact hlt.le
    have hPen_lb := grid.penalty_lower_bound_of_totalViolation_le hρMin_pos.le hViol_le_η
    have hCoeff : ρMin / (1 + η) = L_c / σ := by
      rw [show 1 + η = ρMin * σ / L_c by rw [hη_def]; ring]
      field_simp [hρMin_pos.ne', hLc.ne', hσ_pos.ne']
    have hPen_final : L_c * ‖x - xBar‖ ≤ ρG * (∑ j, Real.log (1 + |grid.tildeG j x|)) +
        ρH * (∑ k, Real.log (1 + posPart (grid.tildeH k x))) := by
      calc L_c * ‖x - xBar‖ = (L_c / σ) * (σ * ‖x - xBar‖) := by field_simp [hσ_pos.ne']
        _ ≤ (L_c / σ) * grid.totalViolation x :=
          mul_le_mul_of_nonneg_left hViol_lb (div_nonneg hLc.le hσ_pos.le)
        _ ≤ _ := by rwa [← hCoeff]
    rw [grid.reducedElasticObjective_eq_liftedCost_of_mem_feasibleSet ρG ρH hxStar,
      reducedElasticObjective_def]; linarith
  exact ⟨hRedMin, grid.isLocalMinOn_elasticObjective_of_isLocalMin_reduced
    (hρMin_pos.le.trans (min_le_left _ _)) (hρMin_pos.le.trans (min_le_right _ _)) hxStar hRedMin⟩

/-- Local exactness at the target local minimizer `xStar` under `MainAssumption`, continuous
differentiability of `liftedCost` with gradient bound `L_c` on `closedBall xStar R₀`, and
`L_c / σMin < min ρG ρH`. -/
theorem localExactness_at_target {xStar : LiftedState n_b n_g n_ℓ} {R₀ σMin L_c ρG ρH : ℝ}
    (hAssump : grid.MainAssumption xStar R₀ σMin)
    (hCostDiff : ∀ x ∈ Metric.closedBall xStar R₀, ContDiffAt ℝ 1 grid.liftedCost x)
    (hLc : 0 < L_c) (hCostGrad : ∀ x ∈ Metric.closedBall xStar R₀, ‖∇ grid.liftedCost x‖ ≤ L_c)
    (hRho : L_c / σMin < min ρG ρH) :
    IsLocalMin (grid.reducedElasticObjective ρG ρH) xStar ∧
      IsLocalMinOn (grid.elasticObjective ρG ρH) grid.elasticFeasibleSet (xStar, 0, 0) := by
  exact grid.localExactness_of_licq_bound hAssump.xStar_feasible hAssump.xStar_localMin
    hAssump.R₀_pos hAssump.σMin_pos hAssump.licq_bound hCostDiff hLc hCostGrad hRho

end ACOPFGrid

end Papers.arxiv_2609_30173
