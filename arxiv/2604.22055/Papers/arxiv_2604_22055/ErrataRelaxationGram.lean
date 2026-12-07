module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, "A Replica
   Exchange Markov Chain Monte Carlo Method for Disconnected Implicit Manifolds via Tubular
   Relaxation", arXiv:2604.22055 (v1), https://arxiv.org/abs/2604.22055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2604_22055.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Counterexample on the Gram Jacobian Factor in Tubular Relaxation (`arXiv:2604.22055v1`)

Formal counterexample under standard Lean axioms showing why the weak limit of
`relaxedMeasure V ξ ε` in Theorem 4.2 of `arXiv:2604.22055v1`
carries the Gram Jacobian weight `(det G(q))⁻¹/²` and differs from `targetMeasure V ξ` when
`det G(q)` varies on `M`:

- On the compact unit circle `M = S¹ ⊆ ℝ²` defined by `ξ(x) = (2 + sin(x₀))(‖x‖² - 1)` with
  quadratic potential `V(x) = ‖x‖²`, `ConstraintAssumptions ξ`, `AmbientHessianAssumptions ξ`,
  exterior coercivity off `T_r(M)`, and `PotentialAssumptions V` all hold, yet
  `(det G(q))⁻¹/² = 1 / (2 (2 + sin(q₀)))` strictly favors `{q₀ < 0}` over `{q₀ > 0}` while
  `targetMeasure V ξ` assigns equal mass to both semicircles.

## Main declarations

- `Papers.arxiv_2604_22055.ce2cConstraint`, `Papers.arxiv_2604_22055.ce2cPotential`,
  `Papers.arxiv_2604_22055.ce2c_implicitManifold_eq`,
  `Papers.arxiv_2604_22055.ce2c_constraintAssumptions`,
  `Papers.arxiv_2604_22055.ce2c_ambientHessianAssumptions`,
  `Papers.arxiv_2604_22055.ce2c_exterior_coercive`,
  `Papers.arxiv_2604_22055.ce2c_potentialAssumptions`,
  `Papers.arxiv_2604_22055.ce2c_det_gramMatrix_eq`,
  `Papers.arxiv_2604_22055.ce2c_gramWeighted_ne_targetMeasure`.

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`
  (`arXiv:2604.22055v1`), Section 3 Eq. (1) and Theorem 4.2.

## Formalization Notes

Documents the missing `(det G(q))⁻¹/²` Gram factor in Theorem 4.2 of `arXiv:2604.22055v1`;
see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2604_22055

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped ENNReal NNReal InnerProductSpace Real Matrix

section Helpers

private lemma eucl2_sq_norm (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma eucl2_ext_inner {p q : EuclideanSpace ℝ (Fin 2)} :
    ⟪p, q⟫_ℝ = p 0 * q 0 + p 1 * q 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp; ring

private lemma eucl1_norm_sq (v : EuclideanSpace ℝ (Fin 1)) :
    ‖v‖ ^ 2 = v 0 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, sq_abs]

private noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1

@[simp]
private lemma vec2_zero (x y : ℝ) : vec2 x y 0 = x := by
  simp [vec2]

@[simp]
private lemma vec2_one (x y : ℝ) : vec2 x y 1 = y := by
  simp [vec2]

private lemma norm_vec2_sq (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [eucl2_sq_norm, vec2_zero, vec2_one]

private lemma norm_vec2 (x y : ℝ) : ‖vec2 x y‖ = √(x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_vec2_sq]

private lemma hasFDerivAt_eucl2_coord0 (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p :=
  (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt

private lemma hasFDerivAt_norm_sq_eucl2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((2 : ℝ) • x)) x := by
  simpa using hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub 0 x)

private lemma normalGrad_fin1_apply
    {ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)}
    {q : EuclideanSpace ℝ (Fin 2)} (hξ : DifferentiableAt ℝ ξ q)
    (v : EuclideanSpace ℝ (Fin 1)) :
    normalGrad ξ q v = v 0 • gradient (coordConstraint ξ 0) q := by
  rw [normalGrad_apply_eq_sum hξ v, Fin.sum_univ_one]

private noncomputable def e2Equiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma e2Equiv_measurePreserving :
    MeasurePreserving e2Equiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (MeasureTheory.volume_preserving_finTwoArrow ℝ)

private lemma e2Equiv_symm_zero (p : ℝ × ℝ) : e2Equiv.symm p 0 = p.1 := by
  rfl

private lemma e2Equiv_symm_one (p : ℝ × ℝ) : e2Equiv.symm p 1 = p.2 := by
  rfl

private lemma norm_e2Equiv_symm_sq (p : ℝ × ℝ) :
    ‖e2Equiv.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [eucl2_sq_norm, e2Equiv_symm_zero, e2Equiv_symm_one]

private lemma contDiff_norm_sq_eucl2 :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) = fun x ↦ x 0 ^ 2 + x 1 ^ 2 :=
    funext eucl2_sq_norm
  rw [heq]
  exact (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).pow 2).add
    (((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).pow 2)

end Helpers

section Counterexample2c

/-- Smooth non-constant-gradient constraint `ξ(x) = (2 + sin(x₀))(‖x‖² - 1)` on `ℝ²` whose zero
level set is the compact unit circle `S¹` and whose Gram determinant varies along `S¹`. -/
noncomputable def ce2cConstraint (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  ((2 + Real.sin (x 0)) * (‖x‖ ^ 2 - 1)) • EuclideanSpace.single 0 1

lemma ce2cConstraint_def (x : EuclideanSpace ℝ (Fin 2)) :
    ce2cConstraint x =
      ((2 + Real.sin (x 0)) * (‖x‖ ^ 2 - 1)) • EuclideanSpace.single 0 1 := by
  rfl

lemma ce2c_coordConstraint_apply (x : EuclideanSpace ℝ (Fin 2)) :
    coordConstraint ce2cConstraint 0 x = (2 + Real.sin (x 0)) * (‖x‖ ^ 2 - 1) := by
  simp [coordConstraint_apply, ce2cConstraint_def]

private lemma one_le_two_add_sin (t : ℝ) : 1 ≤ 2 + Real.sin t := by
  linarith [Real.neg_one_le_sin t]

theorem ce2c_implicitManifold_eq :
    implicitManifold ce2cConstraint = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext x
  rw [mem_implicitManifold_iff, ce2cConstraint_def, smul_eq_zero]
  have hne : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp at h0
  have hw_ne : 2 + Real.sin (x 0) ≠ 0 := (zero_lt_one.trans_le (one_le_two_add_sin (x 0))).ne'
  rw [or_iff_left hne, mul_eq_zero, or_iff_right hw_ne, sub_eq_zero,
    Metric.mem_sphere, dist_zero_right]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg x], fun h ↦ by rw [h, one_pow]⟩

/-- Radially symmetric quadratic potential `V(x) = ‖x‖²` on `ℝ²`, constant on `S¹`. -/
noncomputable def ce2cPotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x‖ ^ 2

lemma ce2cPotential_def (x : EuclideanSpace ℝ (Fin 2)) :
    ce2cPotential x = ‖x‖ ^ 2 := by
  rfl

private lemma ce2c_coord_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) (coordConstraint ce2cConstraint 0) := by
  have heq : coordConstraint ce2cConstraint 0 =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 + Real.sin (x 0)) * (‖x‖ ^ 2 - 1) :=
    funext ce2c_coordConstraint_apply
  rw [heq]
  have hp0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  exact (contDiff_const.add (Real.contDiff_sin.comp hp0)).mul
    (contDiff_norm_sq_eucl2.sub contDiff_const)

private lemma ce2c_contDiff : ContDiff ℝ (⊤ : ℕ∞) ce2cConstraint := by
  have heq : ce2cConstraint =
      fun x ↦ coordConstraint ce2cConstraint 0 x • EuclideanSpace.single 0 1 := by
    ext x i
    simp [ce2cConstraint_def]
  rw [heq]
  exact ce2c_coord_contDiff.smul contDiff_const

private lemma hasGradientAt_ce2c_coord (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (coordConstraint ce2cConstraint 0)
      (((‖x‖ ^ 2 - 1) * Real.cos (x 0)) • EuclideanSpace.single 0 1 +
        (2 * (2 + Real.sin (x 0))) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hs : HasFDerivAt (Real.sin ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (Real.cos (x 0) •
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x :=
    (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x (hasFDerivAt_eucl2_coord0 x)
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 + Real.sin (y 0))
      (Real.cos (x 0) •
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x :=
    hs.const_add (2 : ℝ)
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 - 1)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((2 : ℝ) • x)) x :=
    (hasFDerivAt_norm_sq_eucl2 x).sub_const (1 : ℝ)
  have hmul := h1.mul h2
  have hce : ((fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 + Real.sin (y 0)) *
      (fun y ↦ ‖y‖ ^ 2 - 1)) = coordConstraint ce2cConstraint 0 :=
    funext fun y ↦ (ce2c_coordConstraint_apply y).symm
  rw [hce] at hmul
  refine hmul.congr_fderiv ?_
  ext h
  simp [eucl2_ext_inner]
  ring

private lemma gradient_ce2c_on_sphere {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    gradient (coordConstraint ce2cConstraint 0) q = (2 * (2 + Real.sin (q 0))) • q := by
  rw [Metric.mem_sphere, dist_zero_right] at hq
  rw [(hasGradientAt_ce2c_coord q).gradient, hq]
  simp

private lemma ce2c_hessian_bound_on_closedBall (R : ℝ) :
    ∃ C > 0, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      ‖fderiv ℝ (gradient (coordConstraint ce2cConstraint 0)) x‖ ≤ C := by
  have hcont : Continuous
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ‖fderiv ℝ (gradient (coordConstraint ce2cConstraint 0)) x‖) := by
    refine continuous_norm.comp (continuous_iff_continuousAt.mpr fun x ↦ ?_)
    exact (ce2c_coord_contDiff.contDiffAt).continuousAt_fderiv_gradient (by simp)
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) hcont.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right C 1), fun x hx ↦ ?_⟩
  have hx_norm := hC x hx
  rw [Real.norm_eq_abs, abs_norm] at hx_norm
  exact hx_norm.trans (le_max_left C 1)

theorem ce2c_constraintAssumptions : ConstraintAssumptions ce2cConstraint where
  smooth := ce2c_contDiff
  exists_gram_lower_bound := by
    refine ⟨4, by norm_num, fun q hq v ↦ ?_⟩
    rw [ce2c_implicitManifold_eq] at hq
    have hq_norm : ‖q‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hq
    have hdiff : DifferentiableAt ℝ ce2cConstraint q := ce2c_contDiff.differentiable (by simp) q
    rw [normalGrad_fin1_apply hdiff v, gradient_ce2c_on_sphere hq, norm_smul, norm_smul,
      hq_norm, mul_one, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      eucl1_norm_sq, mul_comm (v 0 ^ 2)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [one_le_two_add_sin (q 0)]
  exists_hessian_bound := by
    obtain ⟨C, hC, hb⟩ := ce2c_hessian_bound_on_closedBall 1
    refine ⟨C, hC, fun q hq i ↦ ?_⟩
    fin_cases i
    rw [ce2c_implicitManifold_eq] at hq
    exact hb q (sphere_subset_closedBall hq)

theorem ce2c_ambientHessianAssumptions : AmbientHessianAssumptions ce2cConstraint where
  exists_tube_hessian_bound := by
    obtain ⟨C, hC, hb⟩ := ce2c_hessian_bound_on_closedBall 2
    refine ⟨1, one_pos, C, hC, fun x hx i ↦ ?_⟩
    fin_cases i
    rw [mem_tubularDomain_iff, ce2c_implicitManifold_eq] at hx
    have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
      ⟨vec2 1 0, by simp [norm_vec2]⟩
    obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff hne).mp hx
    have hy_norm : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy
    have hx_ball : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
      rw [mem_closedBall, dist_zero_right]
      calc ‖x‖ = dist x 0 := (dist_zero_right x).symm
        _ ≤ dist x y + dist y 0 := dist_triangle x y 0
        _ ≤ 2 := by rw [dist_zero_right, hy_norm]; linarith
    exact hb x hx_ball

theorem ce2c_exterior_coercive {r : ℝ} (hr : 0 < r) :
    ∃ α > 0, ∀ x ∉ tubularDomain (implicitManifold ce2cConstraint) r,
      α ≤ ‖ce2cConstraint x‖ ^ 2 := by
  refine ⟨r ^ 2, sq_pos_of_pos hr, fun x hx ↦ ?_⟩
  rw [mem_tubularDomain_iff, ce2c_implicitManifold_eq, not_lt] at hx
  have hdist_le : infDist x (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≤ |‖x‖ - 1| := by
    by_cases hx0 : x = 0
    · subst hx0
      have he0 : vec2 1 0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        simp [norm_vec2]
      calc infDist (0 : EuclideanSpace ℝ (Fin 2)) (Metric.sphere 0 1)
        _ ≤ dist 0 (vec2 1 0) := infDist_le_dist_of_mem he0
        _ = |‖(0 : EuclideanSpace ℝ (Fin 2))‖ - 1| := by simp [norm_vec2]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hunit : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hxn), inv_mul_cancel₀ hxn.ne']
      calc infDist x (Metric.sphere 0 1)
        _ ≤ dist x (‖x‖⁻¹ • x) := infDist_le_dist_of_mem hunit
        _ = ‖(1 - ‖x‖⁻¹) • x‖ := by rw [dist_eq_norm, sub_smul, one_smul]
        _ = |1 - ‖x‖⁻¹| * |‖x‖| := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hxn]
        _ = |(1 - ‖x‖⁻¹) * ‖x‖| := (abs_mul _ _).symm
        _ = |‖x‖ - 1| := by congr 1; field_simp [hxn.ne']
  have hr_abs : r ≤ |‖x‖ - 1| := hx.trans hdist_le
  have hr_sq1 : r ≤ |‖x‖ ^ 2 - 1| := by
    have hfac : |‖x‖ ^ 2 - 1| = |‖x‖ - 1| * (‖x‖ + 1) := by
      rw [show ‖x‖ ^ 2 - 1 = (‖x‖ - 1) * (‖x‖ + 1) by ring, abs_mul,
        abs_of_pos (by positivity : 0 < ‖x‖ + 1)]
    rw [hfac]
    exact hr_abs.trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith [norm_nonneg x]))
  have hnorm_ge : r ≤ ‖ce2cConstraint x‖ := by
    rw [ce2cConstraint_def, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_mul, abs_of_pos (zero_lt_one.trans_le (one_le_two_add_sin (x 0)))]
    exact hr_sq1.trans (le_mul_of_one_le_left (abs_nonneg _) (one_le_two_add_sin (x 0)))
  exact pow_le_pow_left₀ hr.le hnorm_ge 2

theorem ce2c_potentialAssumptions : PotentialAssumptions ce2cPotential where
  smooth := contDiff_norm_sq_eucl2
  bounded_below := ⟨0, fun x ↦ sq_nonneg ‖x‖⟩
  coercive := by
    rw [Filter.tendsto_atTop]
    intro B
    rw [Filter.eventually_iff, Filter.mem_cocompact]
    refine ⟨closedBall 0 (√(max B 0) + 1), isCompact_closedBall _ _, fun x hx ↦ ?_⟩
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
    change B ≤ ce2cPotential x
    rw [ce2cPotential_def]
    calc B ≤ max B 0 := le_max_left B 0
      _ = (√(max B 0)) ^ 2 := (Real.sq_sqrt (le_max_right B 0)).symm
      _ ≤ ‖x‖ ^ 2 := by nlinarith [Real.sqrt_nonneg (max B 0), hx]
  integrable_exp := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-ce2cPotential x)) :=
      Real.continuous_exp.comp (continuous_norm.pow 2).neg
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    rw [← e2Equiv_measurePreserving.symm.lintegral_comp_emb e2Equiv.symm.measurableEmbedding,
      Measure.volume_eq_prod]
    have hfac : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-ce2cPotential (e2Equiv.symm p)))) =
        fun p ↦ ENNReal.ofReal (Real.exp (-(1 : ℝ) * p.1 ^ 2)) *
          ENNReal.ofReal (Real.exp (-(1 : ℝ) * p.2 ^ 2)) := by
      ext p
      rw [ce2cPotential_def, norm_e2Equiv_symm_sq, neg_add, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
      ring_nf
    rw [hfac, lintegral_prod_mul
      (f := fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-(1 : ℝ) * t ^ 2)))
      (g := fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-(1 : ℝ) * t ^ 2)))
      (by fun_prop) (by fun_prop)]
    have hg : ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(1 : ℝ) * t ^ 2)) ∂volume =
        ENNReal.ofReal √π := by
      have hi := integrable_exp_neg_mul_sq one_pos
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), integral_gaussian, div_one]
    rw [hg]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Explicit Gram determinant `(gramMatrix ce2cConstraint q).det = 4 (2 + sin(q₀))²` on `S¹`. -/
theorem ce2c_det_gramMatrix_eq {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ implicitManifold ce2cConstraint) :
    (gramMatrix ce2cConstraint q).det = (2 * (2 + Real.sin (q 0))) ^ 2 := by
  rw [det_gramMatrix_eq]
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let c : ℝ := gramOp ce2cConstraint q e₀ 0
  have hlin : (gramOp ce2cConstraint q).toLinearMap =
      c • (LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) := by
    ext v i
    fin_cases i
    have hv : v = v 0 • e₀ := by
      ext j; fin_cases j; simp [e₀]
    conv_lhs => rw [hv]
    simp [c]; ring
  rw [hlin, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, pow_one, mul_one]
  have hc_inner : c = ⟪e₀, gramOp ce2cConstraint q e₀⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp [c, e₀]
  rw [hc_inner, inner_gramOp_self]
  rw [ce2c_implicitManifold_eq] at hq
  have hq_norm : ‖q‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hq
  have hdiff : DifferentiableAt ℝ ce2cConstraint q := ce2c_contDiff.differentiable (by simp) q
  rw [normalGrad_fin1_apply hdiff e₀, gradient_ce2c_on_sphere hq]
  have he0 : e₀ 0 = 1 := by simp [e₀]
  rw [he0, one_smul, norm_smul, hq_norm, mul_one, Real.norm_eq_abs, sq_abs]

private lemma euclideanHausdorffMeasure_one_singleton (p : EuclideanSpace ℝ (Fin 2)) :
    (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) {p} = 0 := by
  rcases Measure.euclideanHausdorffMeasure_zero_or_top zero_lt_one ({p} : Set _) with h | h
  · exact h
  · exfalso
    rw [Measure.euclideanHausdorffMeasure_zero, Measure.hausdorffMeasure_zero_singleton] at h
    exact ENNReal.one_ne_top h

/-- Even when `ConstraintAssumptions`, `AmbientHessianAssumptions`, exterior coercivity, and
`PotentialAssumptions` all hold on compact `M = S¹`, the Gram-weighted tubular limit measure
differs from `targetMeasure ce2cPotential ce2cConstraint`. -/
theorem ce2c_gramWeighted_ne_targetMeasure :
    normalizedDensityMeasure (surfaceMeasure 2 1 (implicitManifold ce2cConstraint))
      (fun q ↦ ENNReal.ofReal
        (Real.exp (-ce2cPotential q) / √(gramMatrix ce2cConstraint q).det)) ≠
      targetMeasure ce2cPotential ce2cConstraint := by
  let S1 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1
  let μ1 : Measure (EuclideanSpace ℝ (Fin 2)) := μHE[1]
  let σ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    surfaceMeasure 2 1 (implicitManifold ce2cConstraint)
  let Hpos : Set (EuclideanSpace ℝ (Fin 2)) := {q | 0 < q 0}
  let Hneg : Set (EuclideanSpace ℝ (Fin 2)) := {q | q 0 < 0}
  have hHpos_meas : MeasurableSet Hpos :=
    isOpen_lt continuous_const
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
      |>.measurableSet
  have hHneg_meas : MeasurableSet Hneg :=
    isOpen_lt
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
      continuous_const |>.measurableSet
  have hσ_eq : σ = μ1.restrict S1 := by
    dsimp [σ, S1, μ1]
    rw [surfaceMeasure_def, ce2c_implicitManifold_eq]
  have hS1_vol : μ1 S1 = ENNReal.ofReal (TauCeti.roundSphereVolume 1) :=
    TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume
      (n := 1) finrank_euclideanSpace_fin
  have hS1_pos : 0 < μ1 S1 := by
    rw [hS1_vol]
    exact ENNReal.ofReal_pos.mpr (TauCeti.roundSphereVolume_pos 1)
  have hS1_lt_top : μ1 S1 < ⊤ := by
    rw [hS1_vol]
    exact ENNReal.ofReal_lt_top
  have hσ_univ_pos : 0 < σ univ := by
    rw [hσ_eq, Measure.restrict_apply_univ]
    exact hS1_pos
  have hσ_univ_lt_top : σ univ < ⊤ := by
    rw [hσ_eq, Measure.restrict_apply_univ]
    exact hS1_lt_top
  have hσ_symm : σ Hneg = σ Hpos := by
    rw [hσ_eq, Measure.restrict_apply hHneg_meas, Measure.restrict_apply hHpos_meas]
    have himg : (fun q : EuclideanSpace ℝ (Fin 2) ↦ -q) '' (Hpos ∩ S1) = Hneg ∩ S1 := by
      ext q
      constructor
      · rintro ⟨p, ⟨hp0, hpS⟩, rfl⟩
        refine ⟨by simpa [Hpos, Hneg] using hp0, ?_⟩
        simpa [S1, Metric.mem_sphere, dist_zero_right] using hpS
      · rintro ⟨hq0, hqS⟩
        refine ⟨-q, ⟨by simpa [Hpos, Hneg] using hq0, ?_⟩, neg_neg q⟩
        simpa [S1, Metric.mem_sphere, dist_zero_right] using hqS
    dsimp [μ1]
    rw [← himg, isometry_neg.euclideanHausdorffMeasure_image]
  have hσ_pos : σ Hpos ≠ 0 := by
    intro h0
    have hcov : S1 ⊆ (Hpos ∩ S1) ∪ (Hneg ∩ S1) ∪ {vec2 0 1} ∪ {vec2 0 (-1)} := by
      intro q hq
      rcases lt_trichotomy (q 0) 0 with hlt | heq | hgt
      · exact Or.inl (Or.inl (Or.inr ⟨hlt, hq⟩))
      · have hq1 : q 1 ^ 2 = 1 := by
          have hn : ‖q‖ ^ 2 = 1 := by
            have : ‖q‖ = 1 := by simpa [S1, Metric.mem_sphere, dist_zero_right] using hq
            rw [this, one_pow]
          rw [eucl2_sq_norm, heq] at hn
          linarith
        rcases sq_eq_one_iff.mp hq1 with h1 | h1
        · refine Or.inl (Or.inr ?_)
          ext i; fin_cases i <;> simp [heq, h1]
        · refine Or.inr ?_
          ext i; fin_cases i <;> simp [heq, h1]
      · exact Or.inl (Or.inl (Or.inl ⟨hgt, hq⟩))
    have hpos_inter : μ1 (Hpos ∩ S1) = 0 := by
      rwa [hσ_eq, Measure.restrict_apply hHpos_meas] at h0
    have hneg_inter : μ1 (Hneg ∩ S1) = 0 := by
      have h0' : σ Hneg = 0 := hσ_symm.trans h0
      rwa [hσ_eq, Measure.restrict_apply hHneg_meas] at h0'
    have hs1 : μ1 {vec2 0 1} = 0 := euclideanHausdorffMeasure_one_singleton _
    have hs2 : μ1 {vec2 0 (-1)} = 0 := euclideanHausdorffMeasure_one_singleton _
    have hzero : μ1 S1 ≤ 0 := by
      calc μ1 S1
        _ ≤ μ1 ((Hpos ∩ S1) ∪ (Hneg ∩ S1) ∪ {vec2 0 1} ∪ {vec2 0 (-1)}) := measure_mono hcov
        _ ≤ μ1 ((Hpos ∩ S1) ∪ (Hneg ∩ S1) ∪ {vec2 0 1}) + μ1 {vec2 0 (-1)} :=
          measure_union_le _ _
        _ ≤ (μ1 ((Hpos ∩ S1) ∪ (Hneg ∩ S1)) + μ1 {vec2 0 1}) + μ1 {vec2 0 (-1)} :=
          add_le_add (measure_union_le _ _) le_rfl
        _ ≤ ((μ1 (Hpos ∩ S1) + μ1 (Hneg ∩ S1)) + μ1 {vec2 0 1}) + μ1 {vec2 0 (-1)} :=
          add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
        _ = 0 := by simp [hpos_inter, hneg_inter, hs1, hs2]
    exact hS1_pos.ne' (le_antisymm hzero zero_le)
  let wGram : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (Real.exp (-ce2cPotential q) / √(gramMatrix ce2cConstraint q).det)
  let wExp : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (Real.exp (-1) / (2 * (2 + Real.sin (q 0))))
  have hw_ae : wGram =ᵐ[σ] wExp := by
    rw [hσ_eq]
    filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with q hq
    have hq_mem : q ∈ implicitManifold ce2cConstraint := by rwa [ce2c_implicitManifold_eq]
    have hq_norm : ‖q‖ = 1 := by simpa [S1, Metric.mem_sphere, dist_zero_right] using hq
    have hpos_g : 0 ≤ 2 * (2 + Real.sin (q 0)) := by linarith [one_le_two_add_sin (q 0)]
    dsimp [wGram, wExp]
    rw [ce2cPotential_def, hq_norm, one_pow, ce2c_det_gramMatrix_eq hq_mem,
      Real.sqrt_sq hpos_g]
  have hwExp_meas : Measurable wExp := by
    have hp0 : Measurable (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.measurable
    fun_prop
  have hZ_eq : ∫⁻ q, wGram q ∂σ = ∫⁻ q, wExp q ∂σ := lintegral_congr_ae hw_ae
  have hZ_pos : 0 < ∫⁻ q, wGram q ∂σ := by
    rw [hZ_eq]
    have hlb : ∀ q, ENNReal.ofReal (Real.exp (-1) / 6) ≤ wExp q := fun q ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le
        (by linarith [one_le_two_add_sin (q 0)])
        (by linarith [Real.sin_le_one (q 0)])
    calc 0 < ENNReal.ofReal (Real.exp (-1) / 6) * σ univ :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hσ_univ_pos.ne'
      _ = ∫⁻ _, ENNReal.ofReal (Real.exp (-1) / 6) ∂σ := (lintegral_const _).symm
      _ ≤ ∫⁻ q, wExp q ∂σ := lintegral_mono hlb
  have hZ_lt_top : ∫⁻ q, wGram q ∂σ < ⊤ := by
    rw [hZ_eq]
    have hub : ∀ q, wExp q ≤ ENNReal.ofReal (Real.exp (-1) / 2) := fun q ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le two_pos
        (by linarith [one_le_two_add_sin (q 0)])
    calc ∫⁻ q, wExp q ∂σ
      _ ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (-1) / 2) ∂σ := lintegral_mono hub
      _ = ENNReal.ofReal (Real.exp (-1) / 2) * σ univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hσ_univ_lt_top
  let c4 : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-1) / 4)
  have hlt_pos : ∫⁻ q in Hpos, wExp q ∂σ < ∫⁻ _ in Hpos, c4 ∂σ := by
    refine setLIntegral_strict_mono hHpos_meas hσ_pos measurable_const
      ((setLIntegral_le_lintegral _ _).trans_lt (hZ_eq ▸ hZ_lt_top)).ne ?_
    rw [hσ_eq]
    filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with q hq hq_pos
    have hq_le1 : q 0 ≤ 1 := by
      have hq_norm : ‖q‖ = 1 := by simpa [S1, Metric.mem_sphere, dist_zero_right] using hq
      have hsq : q 0 ^ 2 ≤ 1 := by
        have := eucl2_sq_norm q
        rw [hq_norm] at this
        nlinarith [sq_nonneg (q 1)]
      nlinarith
    have hsin_pos : 0 < Real.sin (q 0) :=
      Real.sin_pos_of_mem_Ioo ⟨hq_pos, lt_of_le_of_lt hq_le1 (by linarith [Real.two_le_pi])⟩
    dsimp [wExp, c4]
    refine ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ?_
    exact div_lt_div_of_pos_left (Real.exp_pos _) (by norm_num) (by linarith)
  have hlt_neg : ∫⁻ _ in Hneg, c4 ∂σ < ∫⁻ q in Hneg, wExp q ∂σ := by
    have hc4_fin : ∫⁻ _ in Hneg, c4 ∂σ ≠ ⊤ := by
      rw [setLIntegral_const]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((measure_mono (subset_univ _)).trans_lt hσ_univ_lt_top)).ne
    refine setLIntegral_strict_mono hHneg_meas (hσ_symm.symm ▸ hσ_pos) hwExp_meas hc4_fin ?_
    rw [hσ_eq]
    filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with q hq hq_neg
    have hnq_le1 : -q 0 ≤ 1 := by
      have hq_norm : ‖q‖ = 1 := by simpa [S1, Metric.mem_sphere, dist_zero_right] using hq
      have hsq : q 0 ^ 2 ≤ 1 := by
        have := eucl2_sq_norm q
        rw [hq_norm] at this
        nlinarith [sq_nonneg (q 1)]
      nlinarith
    have hsin_neg : Real.sin (q 0) < 0 := by
      have hpos : 0 < Real.sin (-q 0) :=
        Real.sin_pos_of_mem_Ioo ⟨neg_pos.mpr hq_neg,
          lt_of_le_of_lt hnq_le1 (by linarith [Real.two_le_pi])⟩
      rwa [Real.sin_neg, Left.neg_pos_iff] at hpos
    dsimp [wExp, c4]
    refine ENNReal.ofReal_lt_ofReal_iff
      (div_pos (Real.exp_pos _) (by linarith [one_le_two_add_sin (q 0)])) |>.mpr ?_
    exact div_lt_div_of_pos_left (Real.exp_pos _)
      (by linarith [one_le_two_add_sin (q 0)]) (by linarith)
  have hgram_lt :
      normalizedDensityMeasure σ wGram Hpos < normalizedDensityMeasure σ wGram Hneg := by
    rw [normalizedDensityMeasure_apply _ _ hHpos_meas,
      normalizedDensityMeasure_apply _ _ hHneg_meas,
      lintegral_congr_ae (hw_ae.restrict), lintegral_congr_ae (hw_ae.restrict)]
    have hmid : ∫⁻ _ in Hpos, c4 ∂σ = ∫⁻ _ in Hneg, c4 ∂σ := by
      rw [setLIntegral_const, setLIntegral_const, hσ_symm]
    have hstrict : ∫⁻ q in Hpos, wExp q ∂σ < ∫⁻ q in Hneg, wExp q ∂σ :=
      hlt_pos.trans (hmid ▸ hlt_neg)
    rw [mul_comm _ (∫⁻ q in Hpos, wExp q ∂σ), mul_comm _ (∫⁻ q in Hneg, wExp q ∂σ)]
    exact ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr hZ_lt_top.ne)
      (ENNReal.inv_ne_top.mpr hZ_pos.ne') hstrict
  have htgt_eq :
      targetMeasure ce2cPotential ce2cConstraint Hpos =
        targetMeasure ce2cPotential ce2cConstraint Hneg := by
    have htw_ae : targetWeight ce2cPotential =ᵐ[σ] fun _ ↦ ENNReal.ofReal (Real.exp (-1)) := by
      rw [hσ_eq]
      filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with q hq
      have hq_norm : ‖q‖ = 1 := by simpa [S1, Metric.mem_sphere, dist_zero_right] using hq
      rw [targetWeight_def, ce2cPotential_def, hq_norm, one_pow]
    rw [targetMeasure_def, normalizedDensityMeasure_apply _ _ hHpos_meas,
      normalizedDensityMeasure_apply _ _ hHneg_meas,
      lintegral_congr_ae (htw_ae.restrict), lintegral_congr_ae (htw_ae.restrict),
      setLIntegral_const, setLIntegral_const, hσ_symm]
  intro heq
  have h1 := congrArg (fun ν : Measure _ ↦ ν Hpos) heq
  have h2 := congrArg (fun ν : Measure _ ↦ ν Hneg) heq
  exact (hgram_lt.trans_eq (h2.trans htgt_eq.symm)).ne h1

end Counterexample2c

end Papers.arxiv_2604_22055
