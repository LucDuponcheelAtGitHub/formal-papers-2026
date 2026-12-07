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

public import Papers.arxiv_2604_22055.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Calculus.Gradient

/-!
# Counterexamples on Compactness and Exterior Coercivity in `arXiv:2604.22055v1`

Formal counterexamples under standard Lean axioms showing why compactness (or surface
integrability) and exterior coercivity off a tubular neighborhood are required in Theorem 4.2 of
`arXiv:2604.22055v1` (see
`Papers/arxiv_2604_22055/ErrataRelaxationGram.lean` for the companion Gram-determinant
counterexample `ce2c*`):

1. **Non-compact surface non-integrability (`ce2a*`)**: On `M = ℝ × {0} ⊆ ℝ²` with
   `ξ(q₁, q₂) = q₂` and `V(q₁, q₂) = log(log(10 + q₁²)) + (1 + q₁²)² q₂²`,
   `ConstraintAssumptions ξ`, `AmbientHessianAssumptions ξ`, exterior coercivity off `T_r(M)`,
   and `PotentialAssumptions V` all hold, yet `∫⁻ q, targetWeight V q ∂σ_M = ⊤`.
2. **Mass escape without exterior coercivity (`ce2b*`)**: On compact `M = S¹ ⊆ ℝ²` with
   `ξ(x) = (‖x‖² - 1) exp(-‖x‖²)` and `V(x) = 2 log(1 + ‖x‖²)`, `ConstraintAssumptions ξ`,
   `AmbientHessianAssumptions ξ` (with globally bounded Hessian), and `PotentialAssumptions V`
   all hold, yet `relaxedMeasure V ξ ε (ball 0 R) → 0` as `ε → 0⁺` for every `R > 0`.

## Main declarations

- `Papers.arxiv_2604_22055.ce2aConstraint`, `Papers.arxiv_2604_22055.ce2aPotential`,
  `Papers.arxiv_2604_22055.ce2a_constraintAssumptions`,
  `Papers.arxiv_2604_22055.ce2a_ambientHessianAssumptions`,
  `Papers.arxiv_2604_22055.ce2a_exterior_coercive`,
  `Papers.arxiv_2604_22055.ce2a_potentialAssumptions`,
  `Papers.arxiv_2604_22055.ce2a_target_integral_eq_top`.
- `Papers.arxiv_2604_22055.ce2bConstraint`, `Papers.arxiv_2604_22055.ce2bPotential`,
  `Papers.arxiv_2604_22055.ce2b_constraintAssumptions`,
  `Papers.arxiv_2604_22055.ce2b_ambientHessianAssumptions`,
  `Papers.arxiv_2604_22055.ce2b_potentialAssumptions`,
  `Papers.arxiv_2604_22055.ce2b_mass_escapes`.

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`
  (`arXiv:2604.22055v1`), Section 3 Eq. (1) and Theorem 4.2.

## Formalization Notes

Documents the non-compact surface-integrability and exterior-coercivity discrepancies in
Theorem 4.2 of `arXiv:2604.22055v1`; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2604_22055

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped ENNReal NNReal InnerProductSpace Real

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

private lemma hasFDerivAt_eucl2_coord1 (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p :=
  (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt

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

private lemma norm_polarCoord_e2Equiv_symm {p : ℝ × ℝ} (hp : 0 < p.1) :
    ‖e2Equiv.symm (polarCoord.symm p)‖ = p.1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_e2Equiv_symm_sq, polarCoord_symm_apply]
  have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
    calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
      _ = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
      _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hsq, Real.sqrt_sq hp.le]

private lemma contDiff_norm_sq_eucl2 :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) = fun x ↦ x 0 ^ 2 + x 1 ^ 2 :=
    funext eucl2_sq_norm
  rw [heq]
  exact (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).pow 2).add
    (((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).pow 2)

end Helpers

section Counterexample2a

/-- Hyperplane constraint `ξ(q₁, q₂) = q₂` on `ℝ²` defining the line `M = ℝ × {0}`. -/
noncomputable def ce2aConstraint (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  q 1 • EuclideanSpace.single 0 1

lemma ce2aConstraint_def (q : EuclideanSpace ℝ (Fin 2)) :
    ce2aConstraint q = q 1 • EuclideanSpace.single 0 1 := by
  rfl

theorem ce2a_implicitManifold_eq :
    implicitManifold ce2aConstraint = {q : EuclideanSpace ℝ (Fin 2) | q 1 = 0} := by
  ext q
  simp [mem_implicitManifold_iff, ce2aConstraint_def]

/-- Coercive smooth potential `V(q₁, q₂) = log(log(10 + q₁²)) + (1 + q₁²)² q₂²` whose ambient
Boltzmann factor `exp(-V)` is integrable on `ℝ²` while its restriction to `ℝ × {0}` is not. -/
noncomputable def ce2aPotential (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.log (Real.log (10 + q 0 ^ 2)) + (1 + q 0 ^ 2) ^ 2 * q 1 ^ 2

lemma ce2aPotential_def (q : EuclideanSpace ℝ (Fin 2)) :
    ce2aPotential q =
      Real.log (Real.log (10 + q 0 ^ 2)) + (1 + q 0 ^ 2) ^ 2 * q 1 ^ 2 := by
  rfl

private lemma one_lt_log_ten_add_sq (x : ℝ) : 1 < Real.log (10 + x ^ 2) := by
  have hexp : Real.exp 1 < 10 + x ^ 2 := by
    linarith [Real.exp_one_lt_d9, sq_nonneg x]
  exact (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp

private lemma ce2a_clm_eq :
    ce2aConstraint =
      ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
  ext q i
  simp [ce2aConstraint_def]

private lemma ce2a_gradient_eq :
    gradient (coordConstraint ce2aConstraint 0) =
      fun _ : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.single 1 1 := by
  ext1 p
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfad : HasFDerivAt (coordConstraint ce2aConstraint 0)
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p := by
    convert hasFDerivAt_eucl2_coord1 p using 1
    ext r
    simp [coordConstraint_apply, ce2aConstraint_def]
  refine hfad.congr_fderiv ?_
  ext h
  simp [eucl2_ext_inner]

theorem ce2a_constraintAssumptions : ConstraintAssumptions ce2aConstraint where
  smooth := by
    rw [ce2a_clm_eq]
    exact ContinuousLinearMap.contDiff _
  exists_gram_lower_bound := by
    refine ⟨1, one_pos, fun q _ v ↦ ?_⟩
    have hdiff : DifferentiableAt ℝ ce2aConstraint q := by
      rw [ce2a_clm_eq]
      exact (ContinuousLinearMap.differentiable _) q
    rw [normalGrad_fin1_apply hdiff v, congrFun ce2a_gradient_eq q, norm_smul, PiLp.norm_single,
      norm_one, mul_one, Real.norm_eq_abs, sq_abs, eucl1_norm_sq, one_mul]
  exists_hessian_bound := by
    refine ⟨1, one_pos, fun q _ i ↦ ?_⟩
    rw [Subsingleton.elim i 0, ce2a_gradient_eq, fderiv_const_apply]
    simp

theorem ce2a_ambientHessianAssumptions : AmbientHessianAssumptions ce2aConstraint where
  exists_tube_hessian_bound := by
    refine ⟨1, one_pos, 1, one_pos, fun x _ i ↦ ?_⟩
    rw [Subsingleton.elim i 0, ce2a_gradient_eq, fderiv_const_apply]
    simp

theorem ce2a_exterior_coercive {r : ℝ} (hr : 0 < r) :
    ∃ α > 0, ∀ x ∉ tubularDomain (implicitManifold ce2aConstraint) r,
      α ≤ ‖ce2aConstraint x‖ ^ 2 := by
  refine ⟨r ^ 2, sq_pos_of_pos hr, fun x hx ↦ ?_⟩
  rw [mem_tubularDomain_iff, not_lt] at hx
  have hmem : vec2 (x 0) 0 ∈ implicitManifold ce2aConstraint := by
    rw [ce2a_implicitManifold_eq]; simp
  have hdist : infDist x (implicitManifold ce2aConstraint) ≤ |x 1| := by
    calc infDist x (implicitManifold ce2aConstraint)
      _ ≤ dist x (vec2 (x 0) 0) := infDist_le_dist_of_mem hmem
      _ = |x 1| := by
        rw [dist_eq_norm, show x - vec2 (x 0) 0 = vec2 0 (x 1) by
          ext i; fin_cases i <;> simp, norm_vec2]
        simp [Real.sqrt_sq_eq_abs]
  have h1 : r ≤ |x 1| := hx.trans hdist
  have hsq : r ^ 2 ≤ x 1 ^ 2 := by
    rw [← sq_abs (x 1)]
    exact pow_le_pow_left₀ hr.le h1 2
  simpa [ce2aConstraint_def, norm_smul, PiLp.norm_single, mul_pow, sq_abs] using hsq

theorem ce2a_potentialAssumptions : PotentialAssumptions ce2aPotential where
  smooth := by
    have hp0 : ContDiff ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    have hinner : ContDiff ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin 2) ↦ 10 + q 0 ^ 2) :=
      contDiff_const.add (hp0.pow 2)
    have hlog1 : ContDiff ℝ (⊤ : ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.log (10 + q 0 ^ 2)) :=
      hinner.log fun q ↦ by positivity
    have hlog2 : ContDiff ℝ (⊤ : ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.log (Real.log (10 + q 0 ^ 2))) :=
      hlog1.log fun q ↦ (zero_lt_one.trans (one_lt_log_ten_add_sq (q 0))).ne'
    have hpoly : ContDiff ℝ (⊤ : ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ (1 + q 0 ^ 2) ^ 2 * q 1 ^ 2) :=
      ((contDiff_const.add (hp0.pow 2)).pow 2).mul (hp1.pow 2)
    exact hlog2.add hpoly
  bounded_below := by
    refine ⟨0, fun q ↦ ?_⟩
    rw [ce2aPotential_def]
    have h1 : 0 ≤ Real.log (Real.log (10 + q 0 ^ 2)) :=
      Real.log_nonneg (one_lt_log_ten_add_sq (q 0)).le
    have h2 : 0 ≤ (1 + q 0 ^ 2) ^ 2 * q 1 ^ 2 := by positivity
    linarith
  coercive := by
    rw [Filter.tendsto_atTop]
    intro B
    rw [Filter.eventually_iff, Filter.mem_cocompact]
    obtain ⟨R₁, hR₁⟩ :=
      (Filter.Tendsto.eventually_ge_atTop
        (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop) B).exists_forall_of_atTop
    let R : ℝ := √(max R₁ 0 + max B 0) + 1
    refine ⟨closedBall 0 R, isCompact_closedBall _ _, fun q hq ↦ ?_⟩
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hq
    change B ≤ ce2aPotential q
    have hsum_nn : 0 ≤ max R₁ 0 + max B 0 :=
      add_nonneg (le_max_right R₁ 0) (le_max_right B 0)
    have hq_sq : max R₁ 0 + max B 0 < q 0 ^ 2 + q 1 ^ 2 := by
      rw [← eucl2_sq_norm]
      have h1 : max R₁ 0 + max B 0 < R ^ 2 := by
        have hs : √(max R₁ 0 + max B 0) < R := by simp [R]
        calc max R₁ 0 + max B 0
          _ = (√(max R₁ 0 + max B 0)) ^ 2 := (Real.sq_sqrt hsum_nn).symm
          _ < R ^ 2 := by nlinarith [Real.sqrt_nonneg (max R₁ 0 + max B 0)]
      exact h1.trans (sq_lt_sq' (by linarith [Real.sqrt_nonneg (max R₁ 0 + max B 0)]) hq)
    rw [ce2aPotential_def]
    have hlog_nonneg : 0 ≤ Real.log (Real.log (10 + q 0 ^ 2)) :=
      Real.log_nonneg (one_lt_log_ten_add_sq (q 0)).le
    have hquad_nonneg : 0 ≤ (1 + q 0 ^ 2) ^ 2 * q 1 ^ 2 := by positivity
    by_cases h0 : R₁ ≤ 10 + q 0 ^ 2
    · exact le_add_of_le_of_nonneg (hR₁ _ h0) hquad_nonneg
    · have h0' : q 0 ^ 2 < max R₁ 0 := by
        have := le_max_left R₁ 0
        linarith
      have hq1_sq : max B 0 ≤ q 1 ^ 2 := by linarith
      have hquad : B ≤ (1 + q 0 ^ 2) ^ 2 * q 1 ^ 2 := by
        have h1 : 1 ≤ (1 + q 0 ^ 2) ^ 2 := by nlinarith [sq_nonneg (q 0)]
        calc B ≤ max B 0 := le_max_left B 0
          _ ≤ q 1 ^ 2 := hq1_sq
          _ ≤ (1 + q 0 ^ 2) ^ 2 * q 1 ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h1
      linarith
  integrable_exp := by
    have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-ce2aPotential q)) := by
      have hp0 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) :=
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
      have hp1 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) :=
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
      refine Real.continuous_exp.comp (Continuous.neg ?_)
      have h1 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.log (10 + q 0 ^ 2)) :=
        Continuous.log (continuous_const.add (hp0.pow 2)) fun q ↦ by positivity
      exact (h1.log fun q ↦ (zero_lt_one.trans (one_lt_log_ten_add_sq (q 0))).ne').add
        (((continuous_const.add (hp0.pow 2)).pow 2).mul (hp1.pow 2))
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    have hlint : ∫⁻ q : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (Real.exp (-ce2aPotential q)) ∂volume ≤
        ENNReal.ofReal (√π * π) := by
      rw [← e2Equiv_measurePreserving.symm.lintegral_comp_emb e2Equiv.symm.measurableEmbedding]
      rw [Measure.volume_eq_prod]
      have hm : Measurable (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (Real.exp (-ce2aPotential (e2Equiv.symm p)))) :=
        (hcont.measurable.comp e2Equiv.symm.measurable).ennreal_ofReal
      rw [lintegral_prod _ hm.aemeasurable]
      have hinner_eq : ∀ x : ℝ, (∫⁻ y : ℝ, ENNReal.ofReal
          (Real.exp (-ce2aPotential (e2Equiv.symm (x, y)))) ∂volume) =
          ENNReal.ofReal ((Real.log (10 + x ^ 2))⁻¹) *
            ENNReal.ofReal (√π / (1 + x ^ 2)) := fun x ↦ by
        have hfac : ∀ y : ℝ, ENNReal.ofReal (Real.exp (-ce2aPotential (e2Equiv.symm (x, y)))) =
            ENNReal.ofReal ((Real.log (10 + x ^ 2))⁻¹) *
              ENNReal.ofReal (Real.exp (-(1 + x ^ 2) ^ 2 * y ^ 2)) := fun y ↦ by
          rw [ce2aPotential_def, e2Equiv_symm_zero, e2Equiv_symm_one, neg_add, Real.exp_add,
            Real.exp_neg, Real.exp_log (zero_lt_one.trans (one_lt_log_ten_add_sq x)), ← neg_mul,
            ENNReal.ofReal_mul (inv_nonneg.mpr (zero_lt_one.trans
              (one_lt_log_ten_add_sq x)).le)]
        simp_rw [hfac]
        rw [lintegral_const_mul _ (by fun_prop)]
        congr 1
        have hg := integrable_exp_neg_mul_sq (by positivity : 0 < (1 + x ^ 2) ^ 2)
        rw [← ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall fun _ ↦
          (Real.exp_pos _).le), integral_gaussian]
        congr 1
        have hpos : 0 < 1 + x ^ 2 := by positivity
        rw [Real.sqrt_div (Real.pi_pos.le), Real.sqrt_sq hpos.le]
      simp_rw [hinner_eq]
      have hle : ∀ x : ℝ, ENNReal.ofReal ((Real.log (10 + x ^ 2))⁻¹) *
          ENNReal.ofReal (√π / (1 + x ^ 2)) ≤ ENNReal.ofReal (√π * (1 + x ^ 2)⁻¹) := fun x ↦ by
        have hinv : (Real.log (10 + x ^ 2))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (one_lt_log_ten_add_sq x).le
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (zero_lt_one.trans
          (one_lt_log_ten_add_sq x)).le)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (by positivity) hinv
      calc ∫⁻ x : ℝ, ENNReal.ofReal ((Real.log (10 + x ^ 2))⁻¹) *
            ENNReal.ofReal (√π / (1 + x ^ 2)) ∂volume
        _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal (√π * (1 + x ^ 2)⁻¹) ∂volume := lintegral_mono hle
        _ = ENNReal.ofReal (∫ x : ℝ, √π * (1 + x ^ 2)⁻¹ ∂volume) := by
          rw [ofReal_integral_eq_lintegral_ofReal (integrable_inv_one_add_sq.const_mul √π)
            (Filter.Eventually.of_forall fun _ ↦ by positivity)]
        _ = ENNReal.ofReal (√π * π) := by
          rw [integral_const_mul, integral_univ_inv_one_add_sq]
    exact hlint.trans_lt ENNReal.ofReal_lt_top

theorem ce2a_target_integral_eq_top :
    ∫⁻ q, targetWeight ce2aPotential q
      ∂surfaceMeasure 2 1 (implicitManifold ce2aConstraint) = ⊤ := by
  let iotaX : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ vec2 t 0
  have hiota_iso : Isometry iotaX := by
    intro t₁ t₂
    rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq,
      show iotaX t₁ - iotaX t₂ = vec2 (t₁ - t₂) 0 by ext i; fin_cases i <;> simp [iotaX],
      norm_vec2]
    simp [Real.sqrt_sq_eq_abs]
  have hiota_range : Set.range iotaX = implicitManifold ce2aConstraint := by
    ext q
    rw [ce2a_implicitManifold_eq]
    constructor
    · rintro ⟨t, rfl⟩; simp [iotaX]
    · intro hq
      change q 1 = 0 at hq
      refine ⟨q 0, ?_⟩
      ext i
      fin_cases i
      · simp [iotaX]
      · simp [iotaX, hq]
  have hsurf : surfaceMeasure 2 1 (implicitManifold ce2aConstraint) =
      (volume : Measure ℝ).map iotaX := by
    rw [surfaceMeasure_def, show (2 - 1 : ℕ) = 1 from rfl, ← hiota_range]
    ext s hs
    rw [Measure.restrict_apply hs, Measure.map_apply hiota_iso.continuous.measurable hs,
      ← hiota_iso.euclideanHausdorffMeasure_preimage,
      show (1 : ℕ) = Module.finrank ℝ ℝ from (Module.finrank_self ℝ).symm,
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  have htw_meas : Measurable (targetWeight ce2aPotential) := by
    have htw_eq : targetWeight ce2aPotential =
        fun q ↦ ENNReal.ofReal (Real.exp (-ce2aPotential q)) :=
      funext (targetWeight_def ce2aPotential)
    rw [htw_eq]
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ce2a_potentialAssumptions.smooth.continuous.neg.measurable)
  rw [hsurf, lintegral_map htw_meas hiota_iso.continuous.measurable]
  have hlog_bound : ∀ t : ℝ, 1 ≤ t → Real.log (10 + t ^ 2) ≤ 8 * t := fun t ht ↦ by
    have h1 : 10 + t ^ 2 ≤ (4 * t) ^ 2 := by nlinarith
    calc Real.log (10 + t ^ 2)
      _ ≤ Real.log ((4 * t) ^ 2) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log (4 * t) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * (4 * t) := by
        gcongr
        exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      _ = 8 * t := by ring
  by_contra hne
  have hlt : ∫⁻ t : ℝ, targetWeight ce2aPotential (iotaX t) ∂volume < ⊤ :=
    lt_top_iff_ne_top.mpr hne
  have hIoi : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal ((8 * t)⁻¹) ∂volume < ⊤ := by
    calc ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal ((8 * t)⁻¹) ∂volume
      _ ≤ ∫⁻ t in Ioi (1 : ℝ), targetWeight ce2aPotential (iotaX t) ∂volume := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
        rw [targetWeight_def, ce2aPotential_def]
        simp only [iotaX, vec2_zero, vec2_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero, add_zero]
        rw [Real.exp_neg, Real.exp_log (zero_lt_one.trans (one_lt_log_ten_add_sq t))]
        refine ENNReal.ofReal_le_ofReal ?_
        exact inv_anti₀ (zero_lt_one.trans (one_lt_log_ten_add_sq t)) (hlog_bound t ht.le)
      _ ≤ ∫⁻ t : ℝ, targetWeight ce2aPotential (iotaX t) ∂volume :=
        setLIntegral_le_lintegral _ _
      _ < ⊤ := hlt
  have hinv_lt : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-1 : ℝ)) ∂volume < ⊤ := by
    have hmul : ENNReal.ofReal (8⁻¹ : ℝ) *
        ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-1 : ℝ)) ∂volume =
        ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal ((8 * t)⁻¹) ∂volume := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [Real.rpow_neg_one, ← ENNReal.ofReal_mul (by positivity)]
      ring_nf
    have h8 : ENNReal.ofReal (8⁻¹ : ℝ) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    by_contra hnot_lt
    rw [not_lt_top_iff] at hnot_lt
    rw [hnot_lt, ENNReal.mul_top h8] at hmul
    exact hIoi.ne hmul.symm
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioi (1 : ℝ)) := by
    refine ⟨(measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable.restrict, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      Real.rpow_nonneg (by linarith [mem_Ioi.mp ht]) _)]
    exact hinv_lt
  have hnot := (integrableOn_Ioi_rpow_iff (s := (-1 : ℝ)) (t := 1) zero_lt_one).mp hint
  norm_num at hnot

end Counterexample2a

section Counterexample2b

/-- Smooth constraint `ξ(x) = (‖x‖² - 1) exp(-‖x‖²)` on `ℝ²` defining the unit circle `S¹`
with globally bounded Hessian, but decaying to `0` at infinity. -/
noncomputable def ce2bConstraint (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  ((‖x‖ ^ 2 - 1) * Real.exp (-‖x‖ ^ 2)) • EuclideanSpace.single 0 1

lemma ce2bConstraint_def (x : EuclideanSpace ℝ (Fin 2)) :
    ce2bConstraint x = ((‖x‖ ^ 2 - 1) * Real.exp (-‖x‖ ^ 2)) • EuclideanSpace.single 0 1 := by
  rfl

lemma ce2b_coordConstraint_apply (x : EuclideanSpace ℝ (Fin 2)) :
    coordConstraint ce2bConstraint 0 x = (‖x‖ ^ 2 - 1) * Real.exp (-‖x‖ ^ 2) := by
  simp [coordConstraint_apply, ce2bConstraint_def]

theorem ce2b_implicitManifold_eq :
    implicitManifold ce2bConstraint = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext x
  rw [mem_implicitManifold_iff, ce2bConstraint_def, smul_eq_zero]
  have hne : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp at h0
  rw [or_iff_left hne, mul_eq_zero, or_iff_left (Real.exp_pos _).ne', sub_eq_zero,
    Metric.mem_sphere, dist_zero_right]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg x], fun h ↦ by rw [h, one_pow]⟩

/-- Logarithmic coercive potential `V(x) = 2 log(1 + ‖x‖²)` on `ℝ²` with integrable `exp(-V)`. -/
noncomputable def ce2bPotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * Real.log (1 + ‖x‖ ^ 2)

lemma ce2bPotential_def (x : EuclideanSpace ℝ (Fin 2)) :
    ce2bPotential x = 2 * Real.log (1 + ‖x‖ ^ 2) := by
  rfl

private lemma ce2b_contDiff : ContDiff ℝ (⊤ : ℕ∞) ce2bConstraint := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (‖x‖ ^ 2 - 1) * Real.exp (-‖x‖ ^ 2)) :=
    (contDiff_norm_sq_eucl2.sub contDiff_const).mul (contDiff_norm_sq_eucl2.neg.exp)
  exact h1.smul contDiff_const

private noncomputable def ce2bPhi (r : ℝ) : ℝ :=
  2 * (2 - r) * Real.exp (-r)

private noncomputable def ce2bPhiDeriv (r : ℝ) : ℝ :=
  2 * (r - 3) * Real.exp (-r)

private lemma hasDerivAt_ce2bPhi (r : ℝ) :
    HasDerivAt ce2bPhi (ce2bPhiDeriv r) r := by
  have heq : ce2bPhi = fun t : ℝ ↦ (2 * (2 - t)) * Real.exp (-t) := by rfl
  have hd : ce2bPhiDeriv r =
      (-2) * Real.exp (-r) + (2 * (2 - r)) * (-Real.exp (-r)) := by
    dsimp [ce2bPhiDeriv]; ring
  rw [heq, hd]
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * (2 - t)) (-2) r := by
    simpa using ((hasDerivAt_const r (2 : ℝ)).sub (hasDerivAt_id r)).const_mul 2
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-r)) r := by
    simpa using ((hasDerivAt_id r).neg).exp
  exact h1.mul h2

private lemma hasGradientAt_ce2b_coord (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (coordConstraint ce2bConstraint 0) (ce2bPhi (‖x‖ ^ 2) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hns := hasFDerivAt_norm_sq_eucl2 x
  let ψ : ℝ → ℝ := fun r ↦ (r - 1) * Real.exp (-r)
  have hψ : HasDerivAt ψ ((2 - ‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2)) (‖x‖ ^ 2) := by
    have ha : HasDerivAt (fun r : ℝ ↦ r - 1) 1 (‖x‖ ^ 2) := (hasDerivAt_id (‖x‖ ^ 2)).sub_const 1
    have hb : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-‖x‖ ^ 2)) (‖x‖ ^ 2) := by
      simpa using ((hasDerivAt_id (‖x‖ ^ 2)).neg).exp
    convert ha.mul hb using 1
    ring
  have hcomp := hψ.comp_hasFDerivAt x hns
  have hce : (ψ ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) =
      coordConstraint ce2bConstraint 0 := by
    ext y
    exact (ce2b_coordConstraint_apply y).symm
  rw [hce] at hcomp
  refine hcomp.congr_fderiv ?_
  ext h
  simp [ce2bPhi]
  ring

theorem ce2b_hessian_globally_bounded :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖fderiv ℝ (gradient (coordConstraint ce2bConstraint 0)) x‖ ≤ C := by
  refine ⟨40, by norm_num, fun x ↦ ?_⟩
  have hgrad : gradient (coordConstraint ce2bConstraint 0) =
      fun y ↦ ce2bPhi (‖y‖ ^ 2) • y :=
    funext fun y ↦ (hasGradientAt_ce2b_coord y).gradient
  have hns := hasFDerivAt_norm_sq_eucl2 x
  have hφ : HasFDerivAt (ce2bPhi ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      (ce2bPhiDeriv (‖x‖ ^ 2) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((2 : ℝ) • x)) x :=
    (hasDerivAt_ce2bPhi (‖x‖ ^ 2)).comp_hasFDerivAt x hns
  have htot : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ce2bPhi (‖y‖ ^ 2) • y) _ x :=
    hφ.smul (hasFDerivAt_id x)
  rw [hgrad, htot.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h ↦ ?_
  have hu : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
  have hexp1 : ‖x‖ ^ 2 ≤ Real.exp (‖x‖ ^ 2) := by
    have := Real.sum_le_exp_of_nonneg hu 2
    simp [Finset.sum_range_succ] at this
    linarith
  have hexp2 : ‖x‖ ^ 2 ^ 2 / 2 ≤ Real.exp (‖x‖ ^ 2) := by
    have := Real.sum_le_exp_of_nonneg hu 3
    simp [Finset.sum_range_succ] at this
    nlinarith
  have he_neg1 : Real.exp (-‖x‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he_neg2 : ‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact hexp1
  have he_neg3 : (‖x‖ ^ 2) ^ 2 * Real.exp (-‖x‖ ^ 2) ≤ 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [hexp2]
  have hphi_bound : |ce2bPhi (‖x‖ ^ 2)| ≤ 6 := by
    rw [ce2bPhi, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (Real.exp_pos _)]
    calc 2 * |2 - ‖x‖ ^ 2| * Real.exp (-‖x‖ ^ 2)
      _ ≤ 2 * (2 + ‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2) := by
        gcongr; rw [abs_le]; constructor <;> linarith [sq_nonneg ‖x‖]
      _ = 4 * Real.exp (-‖x‖ ^ 2) + 2 * (‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2)) := by ring
      _ ≤ 4 * 1 + 2 * 1 := by gcongr
      _ = 6 := by norm_num
  have hphiD_bound : 2 * |ce2bPhiDeriv (‖x‖ ^ 2)| * ‖x‖ ^ 2 ≤ 34 := by
    rw [ce2bPhiDeriv, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (Real.exp_pos _)]
    calc 2 * (2 * |‖x‖ ^ 2 - 3| * Real.exp (-‖x‖ ^ 2)) * ‖x‖ ^ 2
      _ ≤ 2 * (2 * (‖x‖ ^ 2 + 3) * Real.exp (-‖x‖ ^ 2)) * ‖x‖ ^ 2 := by
        gcongr; rw [abs_le]; constructor <;> linarith [sq_nonneg ‖x‖]
      _ = 4 * ((‖x‖ ^ 2) ^ 2 * Real.exp (-‖x‖ ^ 2)) +
          12 * (‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2)) := by ring
      _ ≤ 4 * 2 + 12 * 1 := by gcongr
      _ ≤ 34 := by norm_num
  have happly : (ce2bPhi (‖x‖ ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
      (ce2bPhiDeriv (‖x‖ ^ 2) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((2 : ℝ) • x)).smulRight x) h =
      ce2bPhi (‖x‖ ^ 2) • h + (ce2bPhiDeriv (‖x‖ ^ 2) * (2 * ⟪x, h⟫_ℝ)) • x := by
    simp
  dsimp only [Function.comp_apply]
  rw [happly]
  calc ‖ce2bPhi (‖x‖ ^ 2) • h + (ce2bPhiDeriv (‖x‖ ^ 2) * (2 * ⟪x, h⟫_ℝ)) • x‖
    _ ≤ ‖ce2bPhi (‖x‖ ^ 2) • h‖ + ‖(ce2bPhiDeriv (‖x‖ ^ 2) * (2 * ⟪x, h⟫_ℝ)) • x‖ :=
      norm_add_le _ _
    _ = |ce2bPhi (‖x‖ ^ 2)| * ‖h‖ + |ce2bPhiDeriv (‖x‖ ^ 2) * (2 * ⟪x, h⟫_ℝ)| * ‖x‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ 6 * ‖h‖ + (2 * |ce2bPhiDeriv (‖x‖ ^ 2)| * ‖x‖ ^ 2) * ‖h‖ := by
      refine add_le_add (mul_le_mul_of_nonneg_right hphi_bound (norm_nonneg h)) ?_
      rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      calc |ce2bPhiDeriv (‖x‖ ^ 2)| * (2 * |⟪x, h⟫_ℝ|) * ‖x‖
        _ ≤ |ce2bPhiDeriv (‖x‖ ^ 2)| * (2 * (‖x‖ * ‖h‖)) * ‖x‖ := by
          gcongr; exact abs_real_inner_le_norm x h
        _ = (2 * |ce2bPhiDeriv (‖x‖ ^ 2)| * ‖x‖ ^ 2) * ‖h‖ := by ring
    _ ≤ 6 * ‖h‖ + 34 * ‖h‖ := by gcongr
    _ = 40 * ‖h‖ := by ring

theorem ce2b_constraintAssumptions : ConstraintAssumptions ce2bConstraint where
  smooth := ce2b_contDiff
  exists_gram_lower_bound := by
    refine ⟨4 * Real.exp (-2), by positivity, fun q hq v ↦ ?_⟩
    rw [ce2b_implicitManifold_eq, Metric.mem_sphere, dist_zero_right] at hq
    have hdiff : DifferentiableAt ℝ ce2bConstraint q := ce2b_contDiff.differentiable (by simp) q
    rw [normalGrad_fin1_apply hdiff v, (hasGradientAt_ce2b_coord q).gradient, norm_smul, norm_smul,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hq, one_pow,
      eucl1_norm_sq]
    simp only [ce2bPhi]
    have hexp : Real.exp (-2 : ℝ) = Real.exp (-1 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp]
    ring_nf
    exact le_rfl
  exists_hessian_bound := by
    obtain ⟨C, hC, hb⟩ := ce2b_hessian_globally_bounded
    exact ⟨C, hC, fun q _ i ↦ by fin_cases i; exact hb q⟩

theorem ce2b_ambientHessianAssumptions : AmbientHessianAssumptions ce2bConstraint where
  exists_tube_hessian_bound := by
    obtain ⟨C, hC, hb⟩ := ce2b_hessian_globally_bounded
    exact ⟨1, one_pos, C, hC, fun x _ i ↦ by fin_cases i; exact hb x⟩

theorem ce2b_potentialAssumptions : PotentialAssumptions ce2bPotential where
  smooth := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖x‖ ^ 2) :=
      contDiff_const.add contDiff_norm_sq_eucl2
    have heq : ce2bPotential = fun x ↦ 2 * Real.log (1 + ‖x‖ ^ 2) := funext ce2bPotential_def
    rw [heq]
    exact contDiff_const.mul (h1.log fun x ↦ by positivity)
  bounded_below := by
    refine ⟨0, fun x ↦ ?_⟩
    rw [ce2bPotential_def]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [sq_nonneg ‖x‖]))
  coercive := by
    rw [Filter.tendsto_atTop]
    intro B
    rw [Filter.eventually_iff, Filter.mem_cocompact]
    obtain ⟨R₁, hR₁⟩ :=
      (Filter.Tendsto.eventually_ge_atTop
        (Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)) B)
        |>.exists_forall_of_atTop
    refine ⟨closedBall 0 (√(max R₁ 0) + 1), isCompact_closedBall _ _, fun x hx ↦ ?_⟩
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
    change B ≤ ce2bPotential x
    have hsq : R₁ ≤ 1 + ‖x‖ ^ 2 := by
      have h1 : max R₁ 0 < ‖x‖ ^ 2 := by
        calc max R₁ 0 = (√(max R₁ 0)) ^ 2 := (Real.sq_sqrt (le_max_right _ _)).symm
          _ < ‖x‖ ^ 2 := by nlinarith [Real.sqrt_nonneg (max R₁ 0), hx]
      linarith [le_max_left R₁ 0]
    exact hR₁ _ hsq
  integrable_exp := by
    have hpos_one_sq : ∀ x : EuclideanSpace ℝ (Fin 2), 0 < 1 + ‖x‖ ^ 2 := fun x ↦
      add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖x‖)
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-ce2bPotential x)) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-ce2bPotential x)) =
          fun x ↦ Real.exp (-(2 * Real.log (1 + ‖x‖ ^ 2))) := by
        ext x; rw [ce2bPotential_def]
      rw [heq]
      exact Real.continuous_exp.comp (Continuous.neg (continuous_const.mul
        ((continuous_const.add (continuous_norm.pow 2)).log fun x ↦ (hpos_one_sq x).ne')))
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    have hle : ∀ x : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (Real.exp (-ce2bPotential x)) ≤
          ENNReal.ofReal ((1 + x 0 ^ 2)⁻¹ * (1 + x 1 ^ 2)⁻¹) := fun x ↦ by
      rw [ce2bPotential_def, show (2 : ℝ) * Real.log (1 + ‖x‖ ^ 2) =
        Real.log ((1 + ‖x‖ ^ 2) ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num, Real.exp_neg,
        Real.exp_log (pow_pos (hpos_one_sq x) 2)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : (1 + x 0 ^ 2) * (1 + x 1 ^ 2) ≤ (1 + ‖x‖ ^ 2) ^ 2 := by
        rw [eucl2_sq_norm]
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      rw [← mul_inv]
      exact inv_anti₀ (by positivity) hsq
    have hprod : ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal ((1 + x 0 ^ 2)⁻¹ * (1 + x 1 ^ 2)⁻¹) ∂volume < ⊤ := by
      rw [← e2Equiv_measurePreserving.symm.lintegral_comp_emb e2Equiv.symm.measurableEmbedding,
        Measure.volume_eq_prod]
      have hfac : (fun p : ℝ × ℝ ↦
          ENNReal.ofReal
            ((1 + (e2Equiv.symm p) 0 ^ 2)⁻¹ * (1 + (e2Equiv.symm p) 1 ^ 2)⁻¹)) =
          fun p ↦ ENNReal.ofReal ((1 + p.1 ^ 2)⁻¹) * ENNReal.ofReal ((1 + p.2 ^ 2)⁻¹) := by
        ext p
        rw [e2Equiv_symm_zero, e2Equiv_symm_one, ENNReal.ofReal_mul (by positivity)]
      rw [hfac, lintegral_prod_mul (f := fun t : ℝ ↦ ENNReal.ofReal ((1 + t ^ 2)⁻¹))
        (g := fun t : ℝ ↦ ENNReal.ofReal ((1 + t ^ 2)⁻¹)) (by fun_prop) (by fun_prop)]
      have hpi : ∫⁻ t : ℝ, ENNReal.ofReal ((1 + t ^ 2)⁻¹) ∂volume = ENNReal.ofReal π := by
        rw [← ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq
          (Filter.Eventually.of_forall fun _ ↦ by positivity), integral_univ_inv_one_add_sq]
      rw [hpi]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    exact (lintegral_mono hle).trans_lt hprod

private lemma ce2b_norm_sq_ge_on_ball
    {R : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.ball 0 R) :
    Real.exp (-2 * R ^ 2) * (‖x‖ - 1) ^ 2 ≤ ‖ce2bConstraint x‖ ^ 2 := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  rw [ce2bConstraint_def, norm_smul, PiLp.norm_single, norm_one, mul_one,
    Real.norm_eq_abs, sq_abs, mul_pow, ← Real.exp_nat_mul]
  have he : Real.exp (-2 * R ^ 2) ≤ Real.exp ((2 : ℕ) * (-‖x‖ ^ 2)) := by
    rw [Real.exp_le_exp]
    have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
    norm_num; linarith
  have hfac : (‖x‖ - 1) ^ 2 ≤ (‖x‖ ^ 2 - 1) ^ 2 := by
    have h1 : (‖x‖ ^ 2 - 1) ^ 2 = (‖x‖ - 1) ^ 2 * (‖x‖ + 1) ^ 2 := by ring
    rw [h1]
    exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [norm_nonneg x])
  calc Real.exp (-2 * R ^ 2) * (‖x‖ - 1) ^ 2
    _ ≤ Real.exp ((2 : ℕ) * (-‖x‖ ^ 2)) * (‖x‖ - 1) ^ 2 :=
      mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ ≤ Real.exp ((2 : ℕ) * (-‖x‖ ^ 2)) * (‖x‖ ^ 2 - 1) ^ 2 :=
      mul_le_mul_of_nonneg_left hfac (Real.exp_pos _).le
    _ = (‖x‖ ^ 2 - 1) ^ 2 * Real.exp ((2 : ℕ) * (-‖x‖ ^ 2)) := mul_comm _ _

private lemma ce2b_numerator_bound {R : ℝ} (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      relaxedWeight ce2bPotential ce2bConstraint ε x ∂volume ≤
      ENNReal.ofReal (2 * π * R * √π * Real.exp (R ^ 2) * √ε) := by
  let aR : ℝ := Real.exp (-R ^ 2)
  have haR_pos : 0 < aR := Real.exp_pos _
  have haR_sq : aR ^ 2 = Real.exp (-2 * R ^ 2) := by
    rw [← Real.exp_nat_mul]; norm_num [aR]
  have hpt : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      relaxedWeight ce2bPotential ce2bConstraint ε x ≤
        ENNReal.ofReal (Real.exp (-(aR ^ 2 / ε) * (‖x‖ - 1) ^ 2)) := fun x hx ↦ by
    rw [relaxedWeight_def]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hV : 0 ≤ ce2bPotential x := by
      rw [ce2bPotential_def]
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [sq_nonneg ‖x‖]))
    have hξ := ce2b_norm_sq_ge_on_ball hx
    rw [← haR_sq] at hξ
    have hdiv : aR ^ 2 * (‖x‖ - 1) ^ 2 / ε ≤ ‖ce2bConstraint x‖ ^ 2 / ε :=
      div_le_div_of_nonneg_right hξ hε.le
    linarith [show -(aR ^ 2 / ε) * (‖x‖ - 1) ^ 2 = -(aR ^ 2 * (‖x‖ - 1) ^ 2 / ε) by ring]
  have h1 : ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      relaxedWeight ce2bPotential ce2bConstraint ε x ∂volume ≤
      ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
          (fun y ↦ ENNReal.ofReal (Real.exp (-(aR ^ 2 / ε) * (‖y‖ - 1) ^ 2))) x ∂volume := by
    rw [lintegral_indicator measurableSet_ball]
    exact setLIntegral_mono' measurableSet_ball hpt
  rw [← e2Equiv_measurePreserving.symm.lintegral_comp_emb e2Equiv.symm.measurableEmbedding,
    ← lintegral_comp_polarCoord_symm] at h1
  have h2 : ∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 • (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
        (fun y ↦ ENNReal.ofReal (Real.exp (-(aR ^ 2 / ε) * (‖y‖ - 1) ^ 2)))
        (e2Equiv.symm (polarCoord.symm p)) ≤
      ∫⁻ p in Ioo 0 R ×ˢ Ioo (-π) π,
        ENNReal.ofReal R * ENNReal.ofReal (Real.exp (-(aR ^ 2 / ε) * (p.1 - 1) ^ 2)) := by
    have hsub : Ioo 0 R ×ˢ Ioo (-π) π ⊆ polarCoord.target := fun p hp ↦ ⟨hp.1.1, hp.2⟩
    have hzero : ∀ p ∈ polarCoord.target, p ∉ Ioo 0 R ×ˢ Ioo (-π) π →
        ENNReal.ofReal p.1 • (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
          (fun y ↦ ENNReal.ofReal (Real.exp (-(aR ^ 2 / ε) * (‖y‖ - 1) ^ 2)))
          (e2Equiv.symm (polarCoord.symm p)) = 0 := by
      intro p hp hpnot
      have hp_not_lt : ¬ p.1 < R := fun hlt ↦ hpnot ⟨⟨hp.1, hlt⟩, hp.2⟩
      have hnot_ball : e2Equiv.symm (polarCoord.symm p) ∉
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
        rw [Metric.mem_ball, dist_zero_right, norm_polarCoord_e2Equiv_symm hp.1]
        exact hp_not_lt
      rw [indicator_of_notMem hnot_ball, smul_zero]
    have hcongr : ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 • (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
          (fun y ↦ ENNReal.ofReal (Real.exp (-(aR ^ 2 / ε) * (‖y‖ - 1) ^ 2)))
          (e2Equiv.symm (polarCoord.symm p)) =
        ∫⁻ p in polarCoord.target,
          if p ∈ Ioo 0 R ×ˢ Ioo (-π) π then
            ENNReal.ofReal p.1 • (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
              (fun y ↦ ENNReal.ofReal (Real.exp (-(aR ^ 2 / ε) * (‖y‖ - 1) ^ 2)))
              (e2Equiv.symm (polarCoord.symm p))
          else 0 := by
      refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ ?_
      split_ifs with hmem
      · rfl
      · exact hzero p hp hmem
    rw [hcongr, ← lintegral_indicator polarCoord.open_target.measurableSet]
    have hind_eq : (polarCoord.target).indicator (fun p ↦
        if p ∈ Ioo 0 R ×ˢ Ioo (-π) π then
          ENNReal.ofReal p.1 • (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
            (fun y ↦ ENNReal.ofReal (Real.exp (-(aR ^ 2 / ε) * (‖y‖ - 1) ^ 2)))
            (e2Equiv.symm (polarCoord.symm p))
        else 0) ≤
        (Ioo 0 R ×ˢ Ioo (-π) π).indicator (fun p ↦
          ENNReal.ofReal R * ENNReal.ofReal (Real.exp (-(aR ^ 2 / ε) * (p.1 - 1) ^ 2))) := by
      intro p
      by_cases hp : p ∈ Ioo 0 R ×ˢ Ioo (-π) π
      · have hptgt : p ∈ polarCoord.target := hsub hp
        have hball : e2Equiv.symm (polarCoord.symm p) ∈
            Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
          rw [Metric.mem_ball, dist_zero_right, norm_polarCoord_e2Equiv_symm hp.1.1]
          exact hp.1.2
        rw [indicator_of_mem hptgt, indicator_of_mem hp]
        simp only [hp, ↓reduceIte, indicator_of_mem hball,
          norm_polarCoord_e2Equiv_symm hp.1.1, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hp.1.2.le) zero_le
      · by_cases hptgt : p ∈ polarCoord.target
        · rw [indicator_of_mem hptgt, indicator_of_notMem hp]
          simp only [hp, ↓reduceIte, le_refl]
        · rw [indicator_of_notMem hptgt, indicator_of_notMem hp]
    calc ∫⁻ p, (polarCoord.target).indicator (fun p ↦
          if p ∈ Ioo 0 R ×ˢ Ioo (-π) π then
            ENNReal.ofReal p.1 • (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
              (fun y ↦ ENNReal.ofReal (Real.exp (-(aR ^ 2 / ε) * (‖y‖ - 1) ^ 2)))
              (e2Equiv.symm (polarCoord.symm p))
          else 0) p
      _ ≤ ∫⁻ p, (Ioo 0 R ×ˢ Ioo (-π) π).indicator (fun p ↦
            ENNReal.ofReal R * ENNReal.ofReal (Real.exp (-(aR ^ 2 / ε) * (p.1 - 1) ^ 2))) p :=
          lintegral_mono hind_eq
      _ = _ := lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo) _
  have h3 : ∫⁻ p in Ioo 0 R ×ˢ Ioo (-π) π,
      ENNReal.ofReal R * ENNReal.ofReal (Real.exp (-(aR ^ 2 / ε) * (p.1 - 1) ^ 2)) ≤
      ENNReal.ofReal (2 * π * R * √π * Real.exp (R ^ 2) * √ε) := by
    have hθ : ∫⁻ _ in Ioo (-π) π, (1 : ℝ≥0∞) ∂volume = ENNReal.ofReal (2 * π) := by
      rw [setLIntegral_const, one_mul, Real.volume_Ioo]
      congr 1; ring
    have hr_le : ∫⁻ r in Ioo 0 R,
        ENNReal.ofReal R * ENNReal.ofReal (Real.exp (-(aR ^ 2 / ε) * (r - 1) ^ 2)) ≤
        ENNReal.ofReal (R * √(π / (aR ^ 2 / ε))) := by
      rw [lintegral_const_mul _ (by fun_prop)]
      have hg : ∫⁻ r : ℝ, ENNReal.ofReal (Real.exp (-(aR ^ 2 / ε) * (r - 1) ^ 2)) =
          ENNReal.ofReal (√(π / (aR ^ 2 / ε))) := by
        rw [← lintegral_add_right_eq_self (fun r : ℝ ↦
          ENNReal.ofReal (Real.exp (-(aR ^ 2 / ε) * (r - 1) ^ 2))) 1]
        simp only [add_sub_cancel_right]
        have hi := integrable_exp_neg_mul_sq (by positivity : 0 < aR ^ 2 / ε)
        rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ ↦
          (Real.exp_pos _).le), integral_gaussian]
      calc ENNReal.ofReal R *
            ∫⁻ r in Ioo 0 R, ENNReal.ofReal (Real.exp (-(aR ^ 2 / ε) * (r - 1) ^ 2))
        _ ≤ ENNReal.ofReal R *
              ∫⁻ r : ℝ, ENNReal.ofReal (Real.exp (-(aR ^ 2 / ε) * (r - 1) ^ 2)) :=
            mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le
        _ = ENNReal.ofReal (R * √(π / (aR ^ 2 / ε))) := by
            rw [hg, ← ENNReal.ofReal_mul hR.le]
    have hsimp : R * √(π / (aR ^ 2 / ε)) * (2 * π) =
        2 * π * R * √π * Real.exp (R ^ 2) * √ε := by
      have hsq : √(π / (aR ^ 2 / ε)) = √π * Real.exp (R ^ 2) * √ε := by
        rw [div_div_eq_mul_div, Real.sqrt_div (by positivity : 0 ≤ π * ε),
          Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq haR_pos.le, div_eq_mul_inv,
          show aR⁻¹ = Real.exp (R ^ 2) by simp [aR, Real.exp_neg]]
        ring
      rw [hsq]; ring
    have hprod_eq : ∫⁻ p : ℝ × ℝ in Ioo 0 R ×ˢ Ioo (-π) π,
        ENNReal.ofReal R * ENNReal.ofReal (Real.exp (-(aR ^ 2 / ε) * (p.1 - 1) ^ 2)) =
        (∫⁻ r in Ioo 0 R,
          ENNReal.ofReal R * ENNReal.ofReal (Real.exp (-(aR ^ 2 / ε) * (r - 1) ^ 2))) *
          ∫⁻ _ in Ioo (-π) π, (1 : ℝ≥0∞) ∂volume := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      have hmul := lintegral_prod_mul
        (μ := (volume : Measure ℝ).restrict (Ioo 0 R))
        (ν := (volume : Measure ℝ).restrict (Ioo (-π) π))
        (f := fun r ↦ ENNReal.ofReal R *
          ENNReal.ofReal (Real.exp (-(aR ^ 2 / ε) * (r - 1) ^ 2)))
        (g := fun _ ↦ (1 : ℝ≥0∞)) (by fun_prop) aemeasurable_const
      simpa only [mul_one] using hmul
    rw [hprod_eq, hθ]
    calc (∫⁻ r in Ioo 0 R,
            ENNReal.ofReal R * ENNReal.ofReal (Real.exp (-(aR ^ 2 / ε) * (r - 1) ^ 2))) *
          ENNReal.ofReal (2 * π)
      _ ≤ ENNReal.ofReal (R * √(π / (aR ^ 2 / ε))) * ENNReal.ofReal (2 * π) :=
        mul_le_mul_of_nonneg_right hr_le zero_le
      _ = ENNReal.ofReal (2 * π * R * √π * Real.exp (R ^ 2) * √ε) := by
        rw [← ENNReal.ofReal_mul (by positivity), hsimp]
  exact h1.trans (h2.trans h3)

private lemma ce2b_denominator_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (2 * π * Real.exp (-1) / (25 * max 1 (Real.log (2 / ε)))) ≤
      ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        relaxedWeight ce2bPotential ce2bConstraint ε x ∂volume := by
  let M : ℝ := max 1 (Real.log (2 / ε))
  let r₀ : ℝ := √M
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hM_pos
  have hr₀_sq : r₀ ^ 2 = M := Real.sq_sqrt hM_pos.le
  have htail : ∀ x : EuclideanSpace ℝ (Fin 2), M ≤ ‖x‖ ^ 2 →
      ENNReal.ofReal (Real.exp (-1) * (1 + ‖x‖ ^ 2)⁻¹ ^ 2) ≤
        relaxedWeight ce2bPotential ce2bConstraint ε x := fun x hx ↦ by
    have hu : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
    have hsum := Real.sum_le_exp_of_nonneg hu 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    have hpow2 : (‖x‖ ^ 2) ^ 2 ≤ 2 * Real.exp (‖x‖ ^ 2) := by linarith
    have hξ_sq : ‖ce2bConstraint x‖ ^ 2 ≤ 2 * Real.exp (-‖x‖ ^ 2) := by
      rw [ce2bConstraint_def, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_eq_abs, sq_abs, mul_pow, ← Real.exp_nat_mul]
      have h1 : (‖x‖ ^ 2 - 1) ^ 2 ≤ (‖x‖ ^ 2) ^ 2 := by
        have : 1 ≤ ‖x‖ ^ 2 := hM1.trans hx
        nlinarith
      calc (‖x‖ ^ 2 - 1) ^ 2 * Real.exp ((2 : ℕ) * (-‖x‖ ^ 2))
        _ ≤ (‖x‖ ^ 2) ^ 2 * Real.exp (-2 * ‖x‖ ^ 2) := by
          rw [show ((2 : ℕ) : ℝ) * (-‖x‖ ^ 2) = -2 * ‖x‖ ^ 2 by push_cast; ring]
          exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = ((‖x‖ ^ 2) ^ 2 * Real.exp (-‖x‖ ^ 2)) * Real.exp (-‖x‖ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ 2 * Real.exp (-‖x‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          exact hpow2
    have hξ_le_eps : ‖ce2bConstraint x‖ ^ 2 ≤ ε := by
      have hlog : Real.log (2 / ε) ≤ ‖x‖ ^ 2 := (le_max_right 1 _).trans hx
      have hexp : Real.exp (-‖x‖ ^ 2) ≤ ε / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity),
          ← Real.log_le_iff_le_exp (by positivity)]
        simpa [one_div, inv_div] using hlog
      linarith
    have hdiv : ‖ce2bConstraint x‖ ^ 2 / ε ≤ 1 := (div_le_one hε).mpr hξ_le_eps
    rw [relaxedWeight_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have hV : Real.exp (-ce2bPotential x) = (1 + ‖x‖ ^ 2)⁻¹ ^ 2 := by
      rw [ce2bPotential_def, show (2 : ℝ) * Real.log (1 + ‖x‖ ^ 2) =
        Real.log ((1 + ‖x‖ ^ 2) ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num, Real.exp_neg,
        Real.exp_log (by positivity), inv_pow]
    calc Real.exp (-1) * (1 + ‖x‖ ^ 2)⁻¹ ^ 2
      _ = Real.exp (-ce2bPotential x - 1) := by rw [sub_eq_add_neg, Real.exp_add, hV]; ring
      _ ≤ Real.exp (-ce2bPotential x - ‖ce2bConstraint x‖ ^ 2 / ε) :=
        Real.exp_le_exp.mpr (by linarith)
  rw [← e2Equiv_measurePreserving.symm.lintegral_comp_emb e2Equiv.symm.measurableEmbedding,
    ← lintegral_comp_polarCoord_symm]
  have hsub : Ioo r₀ (2 * r₀) ×ˢ Ioo (-π) π ⊆ polarCoord.target := fun p hp ↦
    ⟨hr₀_pos.trans hp.1.1, hp.2⟩
  have hlower_box :
      ENNReal.ofReal (2 * π * M / (25 * M ^ 2) * Real.exp (-1)) ≤
        ∫⁻ p in Ioo r₀ (2 * r₀) ×ˢ Ioo (-π) π,
          ENNReal.ofReal p.1 • relaxedWeight ce2bPotential ce2bConstraint ε
            (e2Equiv.symm (polarCoord.symm p)) := by
    have hpt : ∀ p ∈ Ioo r₀ (2 * r₀) ×ˢ Ioo (-π) π,
        ENNReal.ofReal (r₀ * Real.exp (-1) / (25 * M ^ 2)) ≤
          ENNReal.ofReal p.1 • relaxedWeight ce2bPotential ce2bConstraint ε
            (e2Equiv.symm (polarCoord.symm p)) := fun p hp ↦ by
      have hp1 : 0 < p.1 := hr₀_pos.trans hp.1.1
      have hnorm : ‖e2Equiv.symm (polarCoord.symm p)‖ = p.1 := norm_polarCoord_e2Equiv_symm hp1
      have hM_le : M ≤ ‖e2Equiv.symm (polarCoord.symm p)‖ ^ 2 := by
        rw [hnorm, ← hr₀_sq]
        nlinarith [hp.1.1, hr₀_pos]
      have h1r : 1 + p.1 ^ 2 ≤ 5 * M := by
        have : p.1 ^ 2 ≤ 4 * M := by
          rw [← hr₀_sq]
          nlinarith [hp.1.2, hr₀_pos]
        linarith
      have htail_p := htail _ hM_le
      rw [hnorm] at htail_p
      have hconst : ENNReal.ofReal (r₀ * Real.exp (-1) / (25 * M ^ 2)) ≤
          ENNReal.ofReal p.1 * ENNReal.ofReal (Real.exp (-1) * (1 + p.1 ^ 2)⁻¹ ^ 2) := by
        rw [← ENNReal.ofReal_mul hp1.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hinv : (25 * M ^ 2)⁻¹ ≤ (1 + p.1 ^ 2)⁻¹ ^ 2 := by
          rw [show (25 * M ^ 2 : ℝ) = (5 * M) ^ 2 by ring, ← inv_pow]
          exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) h1r) 2
        calc r₀ * Real.exp (-1) / (25 * M ^ 2)
          _ = r₀ * (Real.exp (-1) * (25 * M ^ 2)⁻¹) := by ring
          _ ≤ p.1 * (Real.exp (-1) * (1 + p.1 ^ 2)⁻¹ ^ 2) := by
            gcongr; exact hp.1.1.le
      rw [smul_eq_mul]
      exact hconst.trans (mul_le_mul_of_nonneg_left htail_p zero_le)
    have hconst_int : ∫⁻ _ in Ioo r₀ (2 * r₀) ×ˢ Ioo (-π) π,
        ENNReal.ofReal (r₀ * Real.exp (-1) / (25 * M ^ 2)) ∂volume =
        ENNReal.ofReal (2 * π * M / (25 * M ^ 2) * Real.exp (-1)) := by
      have hr : 2 * r₀ - r₀ = r₀ := by ring
      have hpi : π - -π = 2 * π := by ring
      rw [setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_Ioo, Real.volume_Ioo, hr, hpi,
        ← ENNReal.ofReal_mul hr₀_pos.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      calc r₀ * Real.exp (-1) / (25 * M ^ 2) * (r₀ * (2 * π))
        _ = 2 * π * (r₀ ^ 2) / (25 * M ^ 2) * Real.exp (-1) := by ring
        _ = 2 * π * M / (25 * M ^ 2) * Real.exp (-1) := by rw [hr₀_sq]
    rw [← hconst_int]
    exact setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) hpt
  have hsimpl : 2 * π * Real.exp (-1) / (25 * M) = 2 * π * M / (25 * M ^ 2) * Real.exp (-1) := by
    have hMne : M ≠ 0 := hM_pos.ne'
    field_simp
  rw [hsimpl]
  exact hlower_box.trans (lintegral_mono_set hsub)

theorem ce2b_mass_escapes (R : ℝ) (hR : 0 < R) :
    Tendsto (fun ε ↦ (relaxedMeasure ce2bPotential ce2bConstraint ε
      (Metric.ball 0 R)).toReal) (𝓝[>] 0) (𝓝 0) := by
  let A : ℝ := 2 * π * R * √π * Real.exp (R ^ 2)
  let B : ℝ := 2 * π * Real.exp (-1) / 25
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  have hcont_upper : Continuous (fun ε : ℝ ↦ (A / B) * (4 * √(√(2 * ε)))) := by fun_prop
  have htend_upper : Tendsto (fun ε : ℝ ↦ (A / B) * (4 * √(√(2 * ε)))) (𝓝[>] 0) (𝓝 0) := by
    have h0 := hcont_upper.tendsto 0
    simp only [mul_zero, Real.sqrt_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_upper
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  have hmem : Ioo (0 : ℝ) 2 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT two_pos
  filter_upwards [hmem] with ε hε
  rcases hε with ⟨hε0, hε2⟩
  let M : ℝ := max 1 (Real.log (2 / ε))
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hden_lt_top : ∫⁻ x : EuclideanSpace ℝ (Fin 2),
      relaxedWeight ce2bPotential ce2bConstraint ε x ∂volume < ⊤ := by
    have hle : ∀ x : EuclideanSpace ℝ (Fin 2),
        relaxedWeight ce2bPotential ce2bConstraint ε x ≤
          ENNReal.ofReal (Real.exp (-ce2bPotential x)) := fun x ↦ by
      rw [relaxedWeight_def]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (by linarith [div_nonneg (sq_nonneg ‖ce2bConstraint x‖) hε0.le]))
    have hint : ∫⁻ x, ENNReal.ofReal (Real.exp (-ce2bPotential x)) ∂volume < ⊤ :=
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦
        (Real.exp_pos _).le)).mp ce2b_potentialAssumptions.integrable_exp.hasFiniteIntegral
    exact (lintegral_mono hle).trans_lt hint
  have hnum := ce2b_numerator_bound hR hε0
  have hden := ce2b_denominator_lower_bound hε0
  have hBM : B / M = 2 * π * Real.exp (-1) / (25 * M) := by
    dsimp [B]; ring
  rw [← hBM] at hden
  have hden_real : B / M ≤ (∫⁻ x, relaxedWeight ce2bPotential ce2bConstraint ε x ∂volume).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hden_lt_top.ne).mp hden
  have hnum_real : (∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      relaxedWeight ce2bPotential ce2bConstraint ε x ∂volume).toReal ≤ A * √ε := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnum
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hmeas_eq : (relaxedMeasure ce2bPotential ce2bConstraint ε (Metric.ball 0 R)).toReal =
      (∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        relaxedWeight ce2bPotential ce2bConstraint ε x ∂volume).toReal /
      (∫⁻ x, relaxedWeight ce2bPotential ce2bConstraint ε x ∂volume).toReal := by
    rw [relaxedMeasure_def, normalizedDensityMeasure_apply _ _ measurableSet_ball,
      ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]
  have hratio : (relaxedMeasure ce2bPotential ce2bConstraint ε (Metric.ball 0 R)).toReal ≤
      (A / B) * (√ε * M) := by
    rw [hmeas_eq]
    calc (∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
            relaxedWeight ce2bPotential ce2bConstraint ε x ∂volume).toReal /
          (∫⁻ x, relaxedWeight ce2bPotential ce2bConstraint ε x ∂volume).toReal
      _ ≤ (A * √ε) / (B / M) :=
        div_le_div₀ (by positivity) hnum_real (div_pos hB_pos hM_pos) hden_real
      _ = (A / B) * (√ε * M) := by
        have hBne : B ≠ 0 := hB_pos.ne'
        have hMne : M ≠ 0 := hM_pos.ne'
        field_simp
  let u : ℝ := √(√(2 / ε))
  have h2ε_ge : 1 ≤ 2 / ε := (one_le_div hε0).mpr hε2.le
  have hu_ge : 1 ≤ u := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr h2ε_ge)
  have hu_pos : 0 < u := lt_of_lt_of_le one_pos hu_ge
  have hu4 : u ^ 4 = 2 / ε := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (√(2 / ε)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = 2 / ε := Real.sq_sqrt (by positivity)
  have hlog_le : Real.log (2 / ε) ≤ 4 * u := by
    rw [← hu4, Real.log_pow]
    have hlu : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
    norm_num
    linarith
  have hM_le : M ≤ 4 * u := max_le (by linarith) hlog_le
  have hprod_eq : √ε * u = √(√(2 * ε)) := by
    have hε_eq : √ε = √(√(ε ^ 2)) := by rw [Real.sqrt_sq hε0.le]
    rw [hε_eq, ← Real.sqrt_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (sq_nonneg _)]
    congr 2
    field_simp [hε0.ne']
  calc (relaxedMeasure ce2bPotential ce2bConstraint ε (Metric.ball 0 R)).toReal
    _ ≤ (A / B) * (√ε * M) := hratio
    _ ≤ (A / B) * (√ε * (4 * u)) := by gcongr
    _ = (A / B) * (4 * (√ε * u)) := by ring
    _ = (A / B) * (4 * √(√(2 * ε))) := by rw [hprod_eq]

end Counterexample2b

end Papers.arxiv_2604_22055
