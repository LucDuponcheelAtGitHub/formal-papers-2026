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

public import Papers.arxiv_2604_22055.CaseStudiesSynthetic
public import Papers.arxiv_2604_22055.ErrataRelaxationGram
public import Papers.arxiv_2604_22055.ReplicaExchangeNonCompact

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Calculus.Gradient

/-!
# End-to-End Case Study Synthesis and Gram Limit Bridge (`arXiv:2604.22055v1`)

Connects the Case Study C1 four-ellipse disconnected manifold (`CaseStudiesSynthetic`), the
Counterexample 2c Gram-weighted circle (`ErrataRelaxationGram`), the non-compact hyperplane witness
`ℝ × {0} ⊆ ℝ²`, and the repaired replica-exchange ergodicity and Gram-bias theorems
(`TubularConvergence`, `ReplicaExchangeHarris`, `ReplicaExchangeMarkov`,
`ReplicaExchangeNonCompact`):

1. **`c1ManifoldComponents` and `c1_joint_replica_exchange_end_to_end`**: Jointly instantiates
   Proposition 4.1 (`exists_admissible_tube_radius`, `uniform_global_tubular_domain_of_isCompact`),
   repaired Theorem 4.2(i)–(ii) (`tubular_convergence_second_moment`, `tubular_convergence_weak`),
   repaired Theorem 4.3(ii) (`gram_approximation_expected_error`), repaired Theorem 4.4
   (`isDoeblinMinorized_replicaExchangeKernel_sq`, `replicaExchangeKernel_tvDist_tendsto`,
   `isIrreducible_replicaExchangeKernel`, `replicaExchangeKernel_invariant`,
   `symmetrizedReplicaExchangeKernel_isReversible`), and repaired Theorem 4.5
   (`gramReplicaExchange_tvDist_bias_le`) on the concrete four-ellipse manifold
   paired with the component-trapped cold kernel `componentResetKernel` and hot kernel
   `resetMixtureKernel`.
2. **`ce2c_relaxedLimitMeasure_ne_targetMeasure` and
   `ce2c_relaxedMeasure_tendsto_relaxedLimitMeasure`**: Proves directly that the tubular relaxation
   `relaxedMeasure ce2cPotential ce2cConstraint ε` converges weakly as `ε → 0⁺` to
   `relaxedLimitMeasure ce2cPotential ce2cConstraint ≠ targetMeasure ce2cPotential ce2cConstraint`.
3. **`nc_noncompact_tubular_convergence_and_gram_witness`**: Proves non-compactness together with
   repaired Theorems 4.2(i)–(ii) and 4.3(ii) on `ℝ × {0} ⊆ ℝ²`.
4. **`c1_gaussian_rwmh_replicaExchange_witness`**: Pairs `c1ColdKernel` on the disconnected
   four-ellipse manifold with the unbounded-state-space Gaussian RWMH kernel
   `gaussianRwmhHotKernel`, proving `LocalSamplerAssumptions`, full Theorem 4.4 Harris recurrence /
   irreducibility / aperiodicity / TV convergence / uniqueness, and the impossibility of global
   1-step Doeblin minorization (`HotSamplerAssumptions`) on `ℝ²`.
5. **`nc_noncompact_replicaExchange_witness`**: Instantiates `ColdDriftSamplerAssumptions`,
   non-trivial `HotDriftSamplerAssumptions` (`W x = ‖x‖²`), exchange drift compatibility, and all
   non-compact Theorem 4.4 conclusions (`ReplicaExchangeNonCompact`) on `ℝ × {0} ⊆ ℝ²` without
   `IsCompact (implicitManifold ξ)`.

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`
  (`arXiv:2604.22055v1`), Section 5.1 (Case Study C1).
-/

public section

namespace Papers.arxiv_2604_22055

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace Real

section FourEllipsesJointInstantiation

/-- The four ellipse connected components lifted to the subtype manifold
`↥(implicitManifold c1Constraint)`. -/
def c1ManifoldComponents (k : Fin 4) : Set ↥(implicitManifold c1Constraint) :=
  Subtype.val ⁻¹' c1EllipseComponent k

lemma c1ManifoldComponents_def (k : Fin 4) :
    c1ManifoldComponents k = Subtype.val ⁻¹' c1EllipseComponent k := by
  rfl

@[simp]
lemma mem_c1ManifoldComponents_iff {k : Fin 4} {q : ↥(implicitManifold c1Constraint)} :
    q ∈ c1ManifoldComponents k ↔ (q : EuclideanSpace ℝ (Fin 2)) ∈ c1EllipseComponent k := by
  rfl

theorem c1ManifoldComponents_measurable (k : Fin 4) :
    MeasurableSet (c1ManifoldComponents k) :=
  (c1_ellipseComponent_isClosed k).measurableSet.preimage measurable_subtype_coe

theorem c1ManifoldComponents_disjoint :
    Pairwise (Disjoint on c1ManifoldComponents) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun q hqi hqj ↦
    Set.disjoint_left.mp (c1_pairwise_disjoint_components hij) hqi hqj

theorem c1ManifoldComponents_cover :
    (⋃ k : Fin 4, c1ManifoldComponents k) = univ := by
  ext q
  simp only [mem_iUnion, mem_c1ManifoldComponents_iff, mem_univ, iff_true]
  exact mem_iUnion.mp (c1_implicitManifold_eq_iUnion.subset q.2)

theorem c1ManifoldComponents_pos (k : Fin 4) :
    0 < manifoldTargetMeasure c1Potential c1Constraint (c1ManifoldComponents k) := by
  rw [manifoldTargetMeasure_apply c1_constraintAssumptions.smooth.continuous]
  have himg : (Subtype.val : ↥(implicitManifold c1Constraint) → EuclideanSpace ℝ (Fin 2)) ''
      c1ManifoldComponents k = c1EllipseComponent k := by
    rw [c1ManifoldComponents_def, Subtype.image_preimage_coe, inter_eq_right.mpr]
    intro q hq
    rw [c1_implicitManifold_eq_iUnion]
    exact mem_iUnion.mpr ⟨k, hq⟩
  rw [himg]
  exact c1_targetMeasure_component_pos k

/-- `ExteriorCoercive c1Constraint` packaged in the `TubularConvergence` predicate. -/
theorem c1_exteriorCoercive : ExteriorCoercive c1Constraint :=
  (exteriorCoercive_def c1Constraint).mpr c1_exterior_coercive

/-- Concrete component-trapped cold kernel on the four-ellipse manifold. -/
noncomputable def c1ColdKernel :
    Kernel ↥(implicitManifold c1Constraint) ↥(implicitManifold c1Constraint) :=
  componentResetKernel (manifoldTargetMeasure c1Potential c1Constraint) c1ManifoldComponents
    c1ManifoldComponents_measurable

lemma c1ColdKernel_def :
    c1ColdKernel =
      componentResetKernel (manifoldTargetMeasure c1Potential c1Constraint) c1ManifoldComponents
        c1ManifoldComponents_measurable := by
  rfl

/-- Concrete ambient hot kernel targeting `relaxedMeasure c1Potential c1Constraint ε`. -/
noncomputable def c1HotKernel (ε : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  resetMixtureKernel (1 / 2) (relaxedMeasure c1Potential c1Constraint ε)

lemma c1HotKernel_def (ε : ℝ) :
    c1HotKernel ε = resetMixtureKernel (1 / 2) (relaxedMeasure c1Potential c1Constraint ε) := by
  rfl

/-- **Joint end-to-end non-vacuous instantiation on Case Study C1**:
for every exchange period `K ≥ 1`, the concrete four-ellipse constraint `c1Constraint`, coercive
zero-on-`M` potential `c1Potential`, component-trapped cold kernel `c1ColdKernel`, and ambient hot
kernel `c1HotKernel` simultaneously satisfy Proposition 4.1 (`uniform_global_tubular_domain`),
repaired Theorems 4.2(i)–(ii), 4.3(ii), 4.4 (2-step uniform Doeblin ergodicity, irreducibility,
`Π`-invariance, symmetrized `Π`-reversibility), and 4.5 (`O(√ε)` Gram bias). -/
theorem c1_joint_replica_exchange_end_to_end {K : ℕ} (hK : 1 ≤ K) :
    ∃ τ ε₀ C_mom C_err C_bias : ℝ,
      0 < τ ∧ 0 < ε₀ ∧ 0 < C_mom ∧ 0 < C_err ∧ 0 < C_bias ∧
      ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold c1Constraint) ∧
      (∀ (k : ℕ) (i : Fin 4) (q : ↥(implicitManifold c1Constraint)),
        q ∈ c1ManifoldComponents i →
        (c1ColdKernel ^ k) q (c1ManifoldComponents i)ᶜ = 0) ∧
      (∀ φ : EuclideanSpace ℝ (Fin 2) →ᵇ ℝ,
        Tendsto (fun ε : ℝ ↦ ∫ x, φ x ∂(relaxedMeasure c1Potential c1Constraint ε))
          (𝓝[>] 0) (𝓝 (∫ q, φ q ∂(relaxedLimitMeasure c1Potential c1Constraint)))) ∧
      ∀ ε ∈ Ioc 0 ε₀,
        let P := replicaExchangeKernel c1Potential c1Constraint τ ε c1ColdKernel
          (c1HotKernel ε) K
        let P_sym := symmetrizedReplicaExchangeKernel c1Potential c1Constraint τ ε
          c1ColdKernel (c1HotKernel ε) K
        let P_hat := gramReplicaExchangeKernel c1Potential c1Constraint τ ε c1ColdKernel
          (c1HotKernel ε) K
        let πJoint := jointTargetMeasure c1Potential c1Constraint ε
        (∫ x in tubularDomain (implicitManifold c1Constraint) τ,
          ‖tubularNormalCoord c1Constraint x‖ ^ 2
          ∂(relaxedMeasure c1Potential c1Constraint ε)) ≤ C_mom * ε ∧
        (relaxedMeasure c1Potential c1Constraint ε).real
          (tubularDomain (implicitManifold c1Constraint) τ)ᶜ ≤ C_mom * ε ∧
        (∫ z in involutiveTube c1Constraint τ,
          |gramExchangeJac c1Constraint z - exactExchangeJac c1Constraint z|
          ∂((targetMeasure c1Potential c1Constraint).prod
            (relaxedMeasure c1Potential c1Constraint ε))) ≤ C_err * Real.sqrt ε ∧
        SamplerAssumptions c1Potential c1Constraint ε c1ColdKernel (c1HotKernel ε) K
          c1ManifoldComponents (1 / 2) (1 / 2) ∧
        P.Invariant πJoint ∧
        P_sym.IsReversible πJoint ∧
        Kernel.IsIrreducible πJoint P ∧
        (∃ δ_star : ℝ, 0 < δ_star ∧ IsDoeblinMinorized (P ^ 2) δ_star πJoint) ∧
        (∀ z : StateSpace c1Constraint,
          Tendsto (fun N : ℕ ↦ tvDist ((P ^ N) ∘ₘ Measure.dirac z) πJoint) atTop (𝓝 0)) ∧
        (∃ π_hat : Measure (StateSpace c1Constraint),
          IsProbabilityMeasure π_hat ∧
          P_hat.Invariant π_hat ∧
          (∀ z : StateSpace c1Constraint,
            Tendsto (fun N : ℕ ↦ tvDist ((P_hat ^ N) ∘ₘ Measure.dirac z) π_hat) atTop (𝓝 0)) ∧
          tvDist π_hat πJoint ≤ C_bias * Real.sqrt ε) := by
  have : IsProbabilityMeasure (manifoldTargetMeasure c1Potential c1Constraint) :=
    isProbabilityMeasure_manifoldTargetMeasure_of_isCompact c1_constraintAssumptions
      c1_nonempty_implicitManifold c1_isCompact_implicitManifold
      c1_potentialAssumptions.smooth.continuous
  obtain ⟨τ, hτ, hreach, hadm⟩ := exists_admissible_tube_radius c1_constraintAssumptions
    c1_ambientHessianAssumptions c1_nonempty_implicitManifold
  have hE_bd : ∀ q ∈ implicitManifold c1Constraint, ∀ v : EuclideanSpace ℝ (Fin 1),
      ‖normalGrad c1Constraint q v‖ < τ → ‖tangentHessianOp c1Constraint q v‖ ≤ 1 / 2 :=
    fun q hq v hv ↦ (hadm q hq v hv).1
  have hjac : ∀ q ∈ implicitManifold c1Constraint, ∀ v : EuclideanSpace ℝ (Fin 1),
      ‖normalGrad c1Constraint q v‖ < τ → 0 < tubularJac c1Constraint q v :=
    fun q hq v hv ↦ (hadm q hq v hv).2
  obtain ⟨ε₁, C_mom, hε₁, hC_mom, hmom⟩ := tubular_convergence_second_moment_of_isCompact
    c1_constraintAssumptions c1_nonempty_implicitManifold c1_isCompact_implicitManifold
    c1_potentialAssumptions c1_exteriorCoercive hτ hreach
  obtain ⟨ε₂, C_err, hε₂, hC_err, herr⟩ := gram_approximation_expected_error_of_isCompact
    c1_constraintAssumptions c1_nonempty_implicitManifold c1_isCompact_implicitManifold
    c1_potentialAssumptions c1_exteriorCoercive hτ hreach hE_bd
  have hcold : ColdSamplerAssumptions c1Potential c1Constraint c1ColdKernel K
      c1ManifoldComponents (1 / 2) :=
    coldSamplerAssumptions_componentResetKernel c1_constraintAssumptions
      c1_nonempty_implicitManifold c1_isCompact_implicitManifold c1_potentialAssumptions hK
      c1ManifoldComponents c1ManifoldComponents_measurable c1ManifoldComponents_disjoint
      c1ManifoldComponents_cover c1ManifoldComponents_pos
  have hhot : ∀ ε ∈ Ioc 0 (1 : ℝ),
      HotSamplerAssumptions c1Potential c1Constraint ε (c1HotKernel ε) K (1 / 2) :=
    fun ε hε ↦ hotSamplerAssumptions_resetMixtureKernel c1_constraintAssumptions
      c1_potentialAssumptions hε.1 hK
  have := hcold.cold_isMarkov
  obtain ⟨ε₃, C_bias, hε₃, hC_bias, hbias⟩ := gramReplicaExchange_tvDist_bias_le
    c1_constraintAssumptions c1_nonempty_implicitManifold c1_isCompact_implicitManifold
    c1_potentialAssumptions c1_exteriorCoercive hτ hreach hE_bd hcold.cold_reversible.invariant
    zero_lt_one hhot
  let ε₀ : ℝ := min (min ε₁ ε₂) (min ε₃ 1)
  have hε₀ : 0 < ε₀ := lt_min (lt_min hε₁ hε₂) (lt_min hε₃ zero_lt_one)
  refine ⟨τ, ε₀, C_mom, C_err, C_bias, hτ, hε₀, hC_mom, hC_err, hC_bias, hreach, ?_, ?_, ?_⟩
  · intro k i q hq
    exact componentResetKernel_pow_compl_eq_zero _ c1ManifoldComponents
      c1ManifoldComponents_measurable c1ManifoldComponents_disjoint c1ManifoldComponents_cover
      c1ManifoldComponents_pos hq k
  · intro φ
    exact tubular_convergence_weak_of_isCompact c1_constraintAssumptions
      c1_nonempty_implicitManifold c1_isCompact_implicitManifold c1_potentialAssumptions
      c1_exteriorCoercive φ
  · intro ε hε
    have hε_1 : ε ∈ Ioc 0 ε₁ := ⟨hε.1, hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hε_2 : ε ∈ Ioc 0 ε₂ := ⟨hε.1, hε.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
    have hε_3 : ε ∈ Ioc 0 ε₃ := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hε_hot : ε ∈ Ioc 0 (1 : ℝ) :=
      ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    have hsamp : SamplerAssumptions c1Potential c1Constraint ε c1ColdKernel (c1HotKernel ε) K
        c1ManifoldComponents (1 / 2) (1 / 2) := ⟨hcold, hhot ε hε_hot⟩
    have := hcold.cold_isMarkov
    have := (hhot ε hε_hot).hot_isMarkov
    obtain ⟨hmom_in, hmom_out⟩ := hmom ε hε_1
    obtain ⟨π_hat, hπ_hat_prob, hπ_hat_inv, _, hπ_hat_conv, hπ_hat_tv⟩ := hbias ε hε_3
    exact ⟨hmom_in, hmom_out, herr ε hε_2, hsamp,
      replicaExchangeKernel_invariant c1_constraintAssumptions c1_nonempty_implicitManifold
        c1_potentialAssumptions
        (integrable_exp_neg_of_isCompact c1_constraintAssumptions c1_nonempty_implicitManifold
          c1_isCompact_implicitManifold c1_potentialAssumptions.smooth.continuous)
        hε.1 hτ hreach hjac K hcold.cold_reversible.invariant
        (hhot ε hε_hot).hot_reversible.invariant,
      symmetrizedReplicaExchangeKernel_isReversible c1_constraintAssumptions
        c1_nonempty_implicitManifold c1_isCompact_implicitManifold c1_potentialAssumptions hε.1 hτ
        hreach hjac K hcold.cold_reversible (hhot ε hε_hot).hot_reversible,
      isIrreducible_replicaExchangeKernel c1_constraintAssumptions c1_nonempty_implicitManifold
        c1_isCompact_implicitManifold c1_potentialAssumptions hε.1 hτ hreach hjac
        hcold.cold_reversible.invariant
        ((hhot ε hε_hot).toHotLocalSamplerAssumptions hε.1 c1_potentialAssumptions
          c1_constraintAssumptions.smooth.continuous),
      isDoeblinMinorized_replicaExchangeKernel_sq c1_constraintAssumptions
        c1_nonempty_implicitManifold c1_isCompact_implicitManifold c1_potentialAssumptions hε.1 hτ
        hreach hjac hcold.cold_reversible.invariant (hhot ε hε_hot),
      replicaExchangeKernel_tvDist_tendsto c1_constraintAssumptions c1_nonempty_implicitManifold
        c1_isCompact_implicitManifold c1_potentialAssumptions hε.1 hτ hreach hjac
        hcold.cold_reversible.invariant
        ((hhot ε hε_hot).toHotLocalSamplerAssumptions hε.1 c1_potentialAssumptions
          c1_constraintAssumptions.smooth.continuous),
      ⟨π_hat, hπ_hat_prob, hπ_hat_inv, hπ_hat_conv, hπ_hat_tv⟩⟩

end FourEllipsesJointInstantiation

section GramLimitBridge

/-- Compactness of `implicitManifold ce2cConstraint = sphere 0 1`. -/
theorem ce2c_isCompact_implicitManifold : IsCompact (implicitManifold ce2cConstraint) := by
  rw [ce2c_implicitManifold_eq]
  exact isCompact_sphere 0 1

/-- Nonemptiness of `implicitManifold ce2cConstraint = sphere 0 1`. -/
theorem ce2c_nonempty_implicitManifold : (implicitManifold ce2cConstraint).Nonempty := by
  rw [ce2c_implicitManifold_eq]
  exact NormedSpace.sphere_nonempty.mpr zero_le_one

/-- `ExteriorCoercive ce2cConstraint` packaged in the `TubularConvergence` predicate. -/
theorem ce2c_exteriorCoercive : ExteriorCoercive ce2cConstraint :=
  (exteriorCoercive_def ce2cConstraint).mpr fun _ hr ↦ ce2c_exterior_coercive hr

/-- The Gram-weighted weak limit `relaxedLimitMeasure ce2cPotential ce2cConstraint` differs
strictly from `targetMeasure ce2cPotential ce2cConstraint`. -/
theorem ce2c_relaxedLimitMeasure_ne_targetMeasure :
    relaxedLimitMeasure ce2cPotential ce2cConstraint ≠
      targetMeasure ce2cPotential ce2cConstraint := by
  rw [relaxedLimitMeasure_def]
  have hwt : relaxedLimitWeight ce2cPotential ce2cConstraint =
      fun q ↦ ENNReal.ofReal (Real.exp (-ce2cPotential q) /
        Real.sqrt (gramMatrix ce2cConstraint q).det) :=
    funext (relaxedLimitWeight_def ce2cPotential ce2cConstraint)
  rw [hwt]
  exact ce2c_gramWeighted_ne_targetMeasure

/-- Weak convergence of `relaxedMeasure ce2cPotential ce2cConstraint ε` as `ε → 0⁺` to
`relaxedLimitMeasure ce2cPotential ce2cConstraint` (which differs strictly from
`targetMeasure ce2cPotential ce2cConstraint`). -/
theorem ce2c_relaxedMeasure_tendsto_relaxedLimitMeasure
    (φ : EuclideanSpace ℝ (Fin 2) →ᵇ ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ x, φ x ∂(relaxedMeasure ce2cPotential ce2cConstraint ε))
      (𝓝[>] 0) (𝓝 (∫ q, φ q ∂(relaxedLimitMeasure ce2cPotential ce2cConstraint))) :=
  tubular_convergence_weak_of_isCompact ce2c_constraintAssumptions ce2c_nonempty_implicitManifold
    ce2c_isCompact_implicitManifold ce2c_potentialAssumptions ce2c_exteriorCoercive φ

end GramLimitBridge

section NonCompactTubularWitness

private lemma nc_eucl2_sq (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  simpa [Fin.sum_univ_two] using EuclideanSpace.norm_sq_eq p

private noncomputable def ncVec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1

@[simp]
private lemma ncVec2_zero (x y : ℝ) : ncVec2 x y 0 = x := by
  simp [ncVec2]

@[simp]
private lemma ncVec2_one (x y : ℝ) : ncVec2 x y 1 = y := by
  simp [ncVec2]

private lemma nc_norm_vec2 (x y : ℝ) : ‖ncVec2 x y‖ = √(x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), nc_eucl2_sq, ncVec2_zero, ncVec2_one]

/-- Linear hyperplane constraint `ξ(q₁, q₂) = q₂` defining the non-compact line `ℝ × {0} ⊆ ℝ²`.
-/
noncomputable def ncConstraint (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  q 1 • EuclideanSpace.single 0 1

lemma ncConstraint_def (q : EuclideanSpace ℝ (Fin 2)) :
    ncConstraint q = q 1 • EuclideanSpace.single 0 1 := by
  rfl

/-- Coercive quadratic potential `V(x) = ‖x‖²` on `ℝ²`, integrable on `ℝ × {0}` as well as `ℝ²`. -/
noncomputable def ncPotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖x‖ ^ 2

lemma ncPotential_def (x : EuclideanSpace ℝ (Fin 2)) : ncPotential x = ‖x‖ ^ 2 := by
  rfl

theorem nc_implicitManifold_eq :
    implicitManifold ncConstraint = {q : EuclideanSpace ℝ (Fin 2) | q 1 = 0} := by
  ext q
  simp [mem_implicitManifold_iff, ncConstraint_def, smul_eq_zero, PiLp.ext_iff]

theorem nc_nonempty_implicitManifold : (implicitManifold ncConstraint).Nonempty := by
  refine ⟨0, ?_⟩
  rw [nc_implicitManifold_eq]
  simp

theorem nc_not_isCompact_implicitManifold : ¬ IsCompact (implicitManifold ncConstraint) := by
  intro hcomp
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let q : EuclideanSpace ℝ (Fin 2) := ncVec2 (|R| + 1) 0
  have hqM : q ∈ implicitManifold ncConstraint := by
    rw [nc_implicitManifold_eq]; simp [q]
  have hle : ‖q‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hqM
  have hnorm : ‖q‖ = |R| + 1 := by
    dsimp [q]; rw [nc_norm_vec2]; simp [Real.sqrt_sq (by positivity : 0 ≤ |R| + 1)]
  linarith [le_abs_self R]

private lemma nc_clm_eq :
    ncConstraint =
      ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
  ext q i
  simp [ncConstraint_def]

private lemma nc_gradient_eq :
    gradient (coordConstraint ncConstraint 0) =
      fun _ : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.single 1 1 := by
  ext1 p
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfad : HasFDerivAt (coordConstraint ncConstraint 0)
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p := by
    convert (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      using 1
    ext r
    simp [coordConstraint_apply, ncConstraint_def]
  refine hfad.congr_fderiv ?_
  ext h
  simp [EuclideanSpace.inner_eq_star_dotProduct]

theorem nc_constraintAssumptions : ConstraintAssumptions ncConstraint where
  smooth := by rw [nc_clm_eq]; exact ContinuousLinearMap.contDiff _
  exists_gram_lower_bound := by
    refine ⟨1, one_pos, fun q _ v ↦ ?_⟩
    have hdiff : DifferentiableAt ℝ ncConstraint q := by
      rw [nc_clm_eq]; exact (ContinuousLinearMap.differentiable _) q
    rw [normalGrad_apply_eq_sum hdiff v, Fin.sum_univ_one, congrFun nc_gradient_eq q, norm_smul,
      PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs,
      show ‖v‖ ^ 2 = v 0 ^ 2 by simpa [Fin.sum_univ_one] using EuclideanSpace.norm_sq_eq v,
      one_mul]
  exists_hessian_bound := by
    refine ⟨1, one_pos, fun q _ i ↦ ?_⟩
    rw [Subsingleton.elim i 0, nc_gradient_eq, fderiv_const_apply]
    simp

theorem nc_ambientHessianAssumptions : AmbientHessianAssumptions ncConstraint where
  exists_tube_hessian_bound := by
    refine ⟨1, one_pos, 1, one_pos, fun x _ i ↦ ?_⟩
    rw [Subsingleton.elim i 0, nc_gradient_eq, fderiv_const_apply]
    simp

theorem nc_exteriorCoercive : ExteriorCoercive ncConstraint := by
  rw [exteriorCoercive_def]
  intro r hr
  refine ⟨r ^ 2, sq_pos_of_pos hr, fun x hx ↦ ?_⟩
  rw [mem_tubularDomain_iff, not_lt] at hx
  have hmem : ncVec2 (x 0) 0 ∈ implicitManifold ncConstraint := by
    rw [nc_implicitManifold_eq]; simp
  have hdist : infDist x (implicitManifold ncConstraint) ≤ |x 1| := by
    calc infDist x (implicitManifold ncConstraint)
      _ ≤ dist x (ncVec2 (x 0) 0) := infDist_le_dist_of_mem hmem
      _ = |x 1| := by
        rw [dist_eq_norm, show x - ncVec2 (x 0) 0 = ncVec2 0 (x 1) by
          ext i; fin_cases i <;> simp, nc_norm_vec2]
        simp [Real.sqrt_sq_eq_abs]
  have h1 : r ≤ |x 1| := hx.trans hdist
  have hsq : r ^ 2 ≤ x 1 ^ 2 := by
    rw [← sq_abs (x 1)]; exact pow_le_pow_left₀ hr.le h1 2
  simpa [ncConstraint_def, norm_smul, PiLp.norm_single, mul_pow, sq_abs] using hsq

private noncomputable def ncE2Equiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma ncE2Equiv_measurePreserving : MeasurePreserving ncE2Equiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (MeasureTheory.volume_preserving_finTwoArrow ℝ)

theorem nc_potentialAssumptions : PotentialAssumptions ncPotential where
  smooth := by
    have heq : ncPotential = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 + x 1 ^ 2 :=
      funext nc_eucl2_sq
    rw [heq]
    exact (((EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).pow 2).add
      (((EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).pow 2)
  bounded_below := ⟨0, fun _ ↦ sq_nonneg _⟩
  coercive := by
    change Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) (cocompact _) atTop
    exact (tendsto_pow_atTop (two_ne_zero)).comp tendsto_norm_cocompact_atTop
  integrable_exp := by
    have h1 : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume := by
      simpa using integrable_exp_neg_mul_sq one_pos
    have hprod : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-p.1 ^ 2) * Real.exp (-p.2 ^ 2))
        (volume.prod volume) := h1.mul_prod h1
    rw [← ncE2Equiv_measurePreserving.symm.integrable_comp_emb
      ncE2Equiv.symm.measurableEmbedding]
    refine hprod.congr (ae_of_all _ fun p ↦ ?_)
    have hsq : ‖ncE2Equiv.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [nc_eucl2_sq]; rfl
    simp [ncPotential_def, hsq, neg_add_rev, Real.exp_add, mul_comm]

theorem nc_tubularSurfaceAssumptions : TubularSurfaceAssumptions ncPotential ncConstraint where
  gradient_bound := by
    refine ⟨‖fderiv ℝ ncConstraint 0‖ + 1, by positivity, fun q _ ↦ ?_⟩
    have hclm : fderiv ℝ ncConstraint q = fderiv ℝ ncConstraint 0 := by
      rw [nc_clm_eq, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
    rw [hclm]
    linarith
  normal_exp_dominated := by
    let iotaX : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ncVec2 t 0
    have hiota_iso : Isometry iotaX := by
      intro t₁ t₂
      rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq,
        show iotaX t₁ - iotaX t₂ = ncVec2 (t₁ - t₂) 0 by ext i; fin_cases i <;> simp [iotaX],
        nc_norm_vec2]
      simp [Real.sqrt_sq_eq_abs]
    have hiota_range : Set.range iotaX = implicitManifold ncConstraint := by
      ext q
      rw [nc_implicitManifold_eq]
      constructor
      · rintro ⟨t, rfl⟩; simp [iotaX]
      · intro hq
        change q 1 = 0 at hq
        refine ⟨q 0, ?_⟩
        ext i; fin_cases i <;> simp [iotaX, hq]
    have hsurf : surfaceMeasure 2 1 (implicitManifold ncConstraint) =
        (volume : Measure ℝ).map iotaX := by
      rw [surfaceMeasure_def, show (2 - 1 : ℕ) = 1 from rfl, ← hiota_range]
      ext s hs
      rw [Measure.restrict_apply hs, Measure.map_apply hiota_iso.continuous.measurable hs,
        ← hiota_iso.euclideanHausdorffMeasure_preimage,
        show (1 : ℕ) = Module.finrank ℝ ℝ from (Module.finrank_self ℝ).symm,
        InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    let g_dom : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ Real.exp (-q 0 ^ 2)
    have hg_cont : Continuous g_dom :=
      Real.continuous_exp.comp (continuous_neg.comp ((EuclideanSpace.proj 0).continuous.pow 2))
    have hg_int : Integrable g_dom (surfaceMeasure 2 1 (implicitManifold ncConstraint)) := by
      rw [hsurf, integrable_map_measure hg_cont.aestronglyMeasurable
        hiota_iso.continuous.aemeasurable]
      have h1 : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume := by
        simpa using integrable_exp_neg_mul_sq one_pos
      simpa [Function.comp_def, g_dom, iotaX] using h1
    refine ⟨1, one_pos, g_dom, hg_int, fun q _ v _ ↦ ?_⟩
    have hdiff : DifferentiableAt ℝ ncConstraint q := by
      rw [nc_clm_eq]; exact (ContinuousLinearMap.differentiable _) q
    have hng : normalGrad ncConstraint q v = v 0 • EuclideanSpace.single 1 1 := by
      rw [normalGrad_apply_eq_sum hdiff v, Fin.sum_univ_one, congrFun nc_gradient_eq q]
    have h0 : normalBundleInv ncConstraint (q, v) 0 = q 0 := by
      rw [normalBundleInv_def]; simp [hng]
    refine Real.exp_le_exp.mpr ?_
    rw [ncPotential_def, nc_eucl2_sq, h0]
    nlinarith [sq_nonneg (normalBundleInv ncConstraint (q, v) 1)]

/-- **Non-compact witness for Theorems 4.2(i)–(ii) and 4.3(ii)**:
`implicitManifold ncConstraint = ℝ × {0} ⊆ ℝ²` is non-compact, yet satisfies repaired
Theorems 4.2(i)–(ii) and 4.3(ii) (`tubular_convergence_second_moment`,
`tubular_convergence_weak`, `gram_approximation_expected_error`) via
`AmbientHessianAssumptions` and `TubularSurfaceAssumptions`. -/
theorem nc_noncompact_tubular_convergence_and_gram_witness :
    ¬ IsCompact (implicitManifold ncConstraint) ∧
    (∃ τ : ℝ, 0 < τ ∧
      ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ncConstraint) ∧
      (∃ ε₀ C_mom : ℝ, 0 < ε₀ ∧ 0 < C_mom ∧ ∀ ε ∈ Ioc 0 ε₀,
        (∫ x in tubularDomain (implicitManifold ncConstraint) τ,
          ‖tubularNormalCoord ncConstraint x‖ ^ 2
          ∂(relaxedMeasure ncPotential ncConstraint ε)) ≤ C_mom * ε ∧
        (relaxedMeasure ncPotential ncConstraint ε).real
          (tubularDomain (implicitManifold ncConstraint) τ)ᶜ ≤ C_mom * ε) ∧
      (∃ ε₀ C_err : ℝ, 0 < ε₀ ∧ 0 < C_err ∧ ∀ ε ∈ Ioc 0 ε₀,
        ∫ z in involutiveTube ncConstraint τ,
          |gramExchangeJac ncConstraint z - exactExchangeJac ncConstraint z|
          ∂((targetMeasure ncPotential ncConstraint).prod
            (relaxedMeasure ncPotential ncConstraint ε)) ≤ C_err * Real.sqrt ε)) ∧
    (∀ φ : EuclideanSpace ℝ (Fin 2) →ᵇ ℝ,
      Tendsto (fun ε : ℝ ↦ ∫ x, φ x ∂(relaxedMeasure ncPotential ncConstraint ε))
        (𝓝[>] 0) (𝓝 (∫ q, φ q ∂(relaxedLimitMeasure ncPotential ncConstraint)))) := by
  obtain ⟨τ, hτ, hreach, hrad⟩ := exists_admissible_tube_radius
    nc_constraintAssumptions nc_ambientHessianAssumptions nc_nonempty_implicitManifold
  refine ⟨nc_not_isCompact_implicitManifold, ⟨τ, hτ, hreach, ?_, ?_⟩, ?_⟩
  · exact tubular_convergence_second_moment nc_constraintAssumptions
      nc_ambientHessianAssumptions nc_nonempty_implicitManifold nc_potentialAssumptions
      nc_tubularSurfaceAssumptions nc_exteriorCoercive hτ hreach
  · exact gram_approximation_expected_error nc_constraintAssumptions
      nc_ambientHessianAssumptions nc_nonempty_implicitManifold nc_potentialAssumptions
      nc_tubularSurfaceAssumptions nc_exteriorCoercive hτ hreach
      (fun q hq v hv ↦ (hrad q hq v hv).1)
  · exact tubular_convergence_weak nc_constraintAssumptions nc_ambientHessianAssumptions
      nc_nonempty_implicitManifold nc_potentialAssumptions nc_tubularSurfaceAssumptions
      nc_exteriorCoercive

end NonCompactTubularWitness

section GaussianRwmhReplicaExchangeWitness

/-- **Concrete non-globally-Doeblin replica-exchange witness on Case Study C1**:
pairing the component-trapped cold kernel `c1ColdKernel` on the four disconnected ellipses with the
unbounded-state-space Gaussian Random-Walk Metropolis–Hastings hot kernel
`gaussianRwmhHotKernel c1Potential c1Constraint ε` (`K = 1`):
1. satisfies `LocalSamplerAssumptions` (Harris recurrence + local closed-ball minorization),
2. provably violates global 1-step Doeblin minorization (`HotSamplerAssumptions`) on `ℝ²`,
3. keeps `c1ColdKernel` strictly trapped inside each ellipse component, and
4. satisfies all conclusions of repaired Theorem 4.4 (`Π`-invariance, `Π`-Harris recurrence,
   `Π`-irreducibility, aperiodicity, TV convergence `‖P^N(z, ·) - Π‖_TV → 0` for every `z`, and
   uniqueness of `Π`). -/
theorem c1_gaussian_rwmh_replicaExchange_witness {ε : ℝ} (hε : 0 < ε) :
    LocalSamplerAssumptions c1Potential c1Constraint ε c1ColdKernel
      (gaussianRwmhHotKernel c1Potential c1Constraint ε) 1 c1ManifoldComponents (1 / 2) ∧
    (¬ ∃ δ_h : ℝ, 0 < δ_h ∧
      HotSamplerAssumptions c1Potential c1Constraint ε
        (gaussianRwmhHotKernel c1Potential c1Constraint ε) 1 δ_h) ∧
    (∀ (k : ℕ) (i : Fin 4) (q : ↥(implicitManifold c1Constraint)),
      q ∈ c1ManifoldComponents i → (c1ColdKernel ^ k) q (c1ManifoldComponents i)ᶜ = 0) ∧
    ∃ τ : ℝ, 0 < τ ∧
      ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold c1Constraint) ∧
      IsMarkovKernel (replicaExchangeKernel c1Potential c1Constraint τ ε c1ColdKernel
        (gaussianRwmhHotKernel c1Potential c1Constraint ε) 1) ∧
      (replicaExchangeKernel c1Potential c1Constraint τ ε c1ColdKernel
        (gaussianRwmhHotKernel c1Potential c1Constraint ε) 1).Invariant
          (jointTargetMeasure c1Potential c1Constraint ε) ∧
      (∀ (hmk : IsMarkovKernel (replicaExchangeKernel c1Potential c1Constraint τ ε c1ColdKernel
          (gaussianRwmhHotKernel c1Potential c1Constraint ε) 1)),
        @Kernel.IsHarrisRecurrent _ _
          (replicaExchangeKernel c1Potential c1Constraint τ ε c1ColdKernel
            (gaussianRwmhHotKernel c1Potential c1Constraint ε) 1)
          hmk (jointTargetMeasure c1Potential c1Constraint ε)) ∧
      Kernel.IsIrreducible (jointTargetMeasure c1Potential c1Constraint ε)
        (replicaExchangeKernel c1Potential c1Constraint τ ε c1ColdKernel
          (gaussianRwmhHotKernel c1Potential c1Constraint ε) 1) ∧
      (replicaExchangeKernel c1Potential c1Constraint τ ε c1ColdKernel
        (gaussianRwmhHotKernel c1Potential c1Constraint ε) 1).IsAperiodicGeneral ∧
      (∀ z : StateSpace c1Constraint,
        Tendsto (fun N : ℕ ↦
          tvDist (((replicaExchangeKernel c1Potential c1Constraint τ ε c1ColdKernel
              (gaussianRwmhHotKernel c1Potential c1Constraint ε) 1 ^ N :
              Kernel (StateSpace c1Constraint) (StateSpace c1Constraint))) ∘ₘ Measure.dirac z)
            (jointTargetMeasure c1Potential c1Constraint ε)) atTop (𝓝 0)) ∧
      (∀ π' : Measure (StateSpace c1Constraint), IsProbabilityMeasure π' →
        (replicaExchangeKernel c1Potential c1Constraint τ ε c1ColdKernel
          (gaussianRwmhHotKernel c1Potential c1Constraint ε) 1).Invariant π' →
        π' = jointTargetMeasure c1Potential c1Constraint ε) := by
  have : IsProbabilityMeasure (manifoldTargetMeasure c1Potential c1Constraint) :=
    isProbabilityMeasure_manifoldTargetMeasure_of_isCompact c1_constraintAssumptions
      c1_nonempty_implicitManifold c1_isCompact_implicitManifold
      c1_potentialAssumptions.smooth.continuous
  have hcold : ColdSamplerAssumptions c1Potential c1Constraint c1ColdKernel 1
      c1ManifoldComponents (1 / 2) :=
    coldSamplerAssumptions_componentResetKernel c1_constraintAssumptions
      c1_nonempty_implicitManifold c1_isCompact_implicitManifold c1_potentialAssumptions
      (le_refl 1) c1ManifoldComponents c1ManifoldComponents_measurable
      c1ManifoldComponents_disjoint c1ManifoldComponents_cover c1ManifoldComponents_pos
  have hhot : HotLocalSamplerAssumptions c1Potential c1Constraint ε
      (gaussianRwmhHotKernel c1Potential c1Constraint ε) 1 :=
    hotLocalSamplerAssumptions_gaussianRwmhHotKernel c1_potentialAssumptions
      c1_constraintAssumptions.smooth.continuous hε
  have hsamp : LocalSamplerAssumptions c1Potential c1Constraint ε c1ColdKernel
      (gaussianRwmhHotKernel c1Potential c1Constraint ε) 1 c1ManifoldComponents (1 / 2) :=
    ⟨hcold, hhot⟩
  refine ⟨hsamp, ?_, ?_, ?_⟩
  · rintro ⟨δ_h, hδ_h, hhs⟩
    exact not_isDoeblinMinorized_gaussianRwmhHotKernel (by omega : 1 ≤ 2)
      c1_potentialAssumptions c1_constraintAssumptions.smooth.continuous hε
      ⟨δ_h, hδ_h, hhs.hot_minorized⟩
  · intro k i q hq
    exact componentResetKernel_pow_compl_eq_zero _ c1ManifoldComponents
      c1ManifoldComponents_measurable c1ManifoldComponents_disjoint c1ManifoldComponents_cover
      c1ManifoldComponents_pos hq k
  · obtain ⟨τ, hτ, hreach, hadm⟩ := exists_admissible_tube_radius c1_constraintAssumptions
      c1_ambientHessianAssumptions c1_nonempty_implicitManifold
    have hjac : ∀ q ∈ implicitManifold c1Constraint, ∀ v : EuclideanSpace ℝ (Fin 1),
        ‖normalGrad c1Constraint q v‖ < τ → 0 < tubularJac c1Constraint q v :=
      fun q hq v hv ↦ (hadm q hq v hv).2
    have := hcold.cold_isMarkov
    have := hhot.hot_isMarkov
    have hmk : IsMarkovKernel (replicaExchangeKernel c1Potential c1Constraint τ ε c1ColdKernel
        (gaussianRwmhHotKernel c1Potential c1Constraint ε) 1) :=
      isMarkovKernel_replicaExchangeKernel c1_constraintAssumptions c1_nonempty_implicitManifold
        c1_potentialAssumptions.smooth.continuous ε hτ hreach hjac c1ColdKernel
        (gaussianRwmhHotKernel c1Potential c1Constraint ε) 1
    refine ⟨τ, hτ, hreach, hmk, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact replicaExchangeKernel_invariant c1_constraintAssumptions c1_nonempty_implicitManifold
        c1_potentialAssumptions
        (integrable_exp_neg_of_isCompact c1_constraintAssumptions c1_nonempty_implicitManifold
          c1_isCompact_implicitManifold c1_potentialAssumptions.smooth.continuous)
        hε hτ hreach hjac 1 hcold.cold_reversible.invariant hhot.hot_reversible.invariant
    · intro _
      exact isHarrisRecurrent_replicaExchangeKernel c1_constraintAssumptions
        c1_nonempty_implicitManifold c1_isCompact_implicitManifold c1_potentialAssumptions
        hε hτ hreach hjac hcold.cold_reversible.invariant hhot
    · exact isIrreducible_replicaExchangeKernel c1_constraintAssumptions
        c1_nonempty_implicitManifold c1_isCompact_implicitManifold c1_potentialAssumptions
        hε hτ hreach hjac hcold.cold_reversible.invariant hhot
    · exact isAperiodicGeneral_replicaExchangeKernel c1_constraintAssumptions
        c1_nonempty_implicitManifold c1_isCompact_implicitManifold c1_potentialAssumptions
        hε hτ hreach hjac hcold.cold_reversible.invariant hhot
    · exact replicaExchangeKernel_tvDist_tendsto c1_constraintAssumptions
        c1_nonempty_implicitManifold c1_isCompact_implicitManifold c1_potentialAssumptions
        hε hτ hreach hjac hcold.cold_reversible.invariant hhot
    · intro π' hπ'_prob hπ'
      have := hπ'_prob
      exact replicaExchangeKernel_invariant_unique c1_constraintAssumptions
        c1_nonempty_implicitManifold c1_isCompact_implicitManifold c1_potentialAssumptions
        hε hτ hreach hjac hcold.cold_reversible.invariant hhot hπ'

end GaussianRwmhReplicaExchangeWitness

section NonCompactReplicaExchangeWitness

private lemma nc_sq_mul_exp_neg_sq_le (u : ℝ) :
    u ^ 2 * Real.exp (-u ^ 2) ≤ 2 * Real.exp (-u ^ 2 / 2) := by
  have h1 : u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (u ^ 2 / 2)]
  have h2 : u ^ 2 ≤ 2 * Real.exp (u ^ 2 / 2) := by linarith
  calc
    u ^ 2 * Real.exp (-u ^ 2) ≤ 2 * Real.exp (u ^ 2 / 2) * Real.exp (-u ^ 2) := by
      gcongr
    _ = 2 * Real.exp (-u ^ 2 / 2) := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf

private lemma nc_differentiableAt (q : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ ncConstraint q := by
  rw [nc_clm_eq]
  exact (ContinuousLinearMap.differentiable _) q

private lemma nc_coord1_eq_zero_of_mem {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ implicitManifold ncConstraint) : q 1 = 0 := by
  rw [nc_implicitManifold_eq] at hq
  exact hq

private lemma nc_norm_sq_manifoldTargetMeasure_integrable :
    Integrable (fun q : ↥(implicitManifold ncConstraint) ↦ ‖q.1‖ ^ 2)
      (manifoldTargetMeasure ncPotential ncConstraint) := by
  have hint : Integrable (fun q ↦ Real.exp (-ncPotential q))
      (surfaceMeasure 2 1 (implicitManifold ncConstraint)) :=
    nc_tubularSurfaceAssumptions.integrable_exp nc_constraintAssumptions
      nc_potentialAssumptions.smooth.continuous
  let iotaX : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ncVec2 t 0
  have hiota_iso : Isometry iotaX := by
    intro t₁ t₂
    rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq,
      show iotaX t₁ - iotaX t₂ = ncVec2 (t₁ - t₂) 0 by ext i; fin_cases i <;> simp [iotaX],
      nc_norm_vec2]
    simp [Real.sqrt_sq_eq_abs]
  have hiota_range : Set.range iotaX = implicitManifold ncConstraint := by
    ext q
    rw [nc_implicitManifold_eq]
    constructor
    · rintro ⟨t, rfl⟩; simp [iotaX]
    · intro hq
      change q 1 = 0 at hq
      refine ⟨q 0, ?_⟩
      ext i; fin_cases i <;> simp [iotaX, hq]
  have hsurf : surfaceMeasure 2 1 (implicitManifold ncConstraint) =
      (volume : Measure ℝ).map iotaX := by
    rw [surfaceMeasure_def, show (2 - 1 : ℕ) = 1 from rfl, ← hiota_range]
    ext s hs
    rw [Measure.restrict_apply hs, Measure.map_apply hiota_iso.continuous.measurable hs,
      ← hiota_iso.euclideanHausdorffMeasure_preimage,
      show (1 : ℕ) = Module.finrank ℝ ℝ from (Module.finrank_self ℝ).symm,
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  have hw_meas : Measurable (targetWeight ncPotential) := by
    rw [show targetWeight ncPotential = fun q ↦ ENNReal.ofReal (Real.exp (-ncPotential q)) from
      funext (targetWeight_def ncPotential)]
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp nc_potentialAssumptions.smooth.continuous.measurable.neg)
  have hpos_t : 0 < ∫⁻ q, targetWeight ncPotential q
      ∂(surfaceMeasure 2 1 (implicitManifold ncConstraint)) := by
    rw [hsurf, lintegral_map hw_meas hiota_iso.continuous.measurable]
    change 0 < ∫⁻ t : ℝ, (targetWeight ncPotential ∘ iotaX) t ∂volume
    rw [lintegral_pos_iff_support (hw_meas.comp hiota_iso.continuous.measurable)]
    have hsupp : Function.support (targetWeight ncPotential ∘ iotaX) = univ := by
      ext t; simp [(targetWeight_pos ncPotential _).ne']
    rw [hsupp]
    exact (Metric.measure_ball_pos volume (0 : ℝ) one_pos).trans_le (measure_mono (subset_univ _))
  have htop_t : ∫⁻ q, targetWeight ncPotential q
      ∂(surfaceMeasure 2 1 (implicitManifold ncConstraint)) ≠ ⊤ := by
    have hfin := hint.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)] at hfin
    simpa only [targetWeight_def] using hfin.ne
  have h1 : Integrable (fun t : ℝ ↦ 2 * Real.exp (-t ^ 2 / 2)) volume := by
    simpa [div_eq_mul_inv, mul_comm, neg_mul] using
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
  have hdom : Integrable (fun q : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.exp (-‖q‖ ^ 2 / 2))
      (surfaceMeasure 2 1 (implicitManifold ncConstraint)) := by
    have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.exp (-‖q‖ ^ 2 / 2)) :=
      continuous_const.mul (Real.continuous_exp.comp
        ((continuous_norm.pow 2).neg.div_const 2))
    rw [hsurf, integrable_map_measure hcont.aestronglyMeasurable hiota_iso.continuous.aemeasurable]
    refine h1.congr (ae_of_all _ fun t ↦ ?_)
    have hnorm : ‖iotaX t‖ ^ 2 = t ^ 2 := by
      dsimp [iotaX]; rw [nc_eucl2_sq, ncVec2_zero, ncVec2_one]; ring
    simp [hnorm]
  have hf_int : Integrable (fun q : EuclideanSpace ℝ (Fin 2) ↦ ‖q‖ ^ 2)
      (targetMeasure ncPotential ncConstraint) := by
    rw [targetMeasure_def, integrable_normalizedDensityMeasure_iff hw_meas hpos_t htop_t]
    have haesm : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ (targetWeight ncPotential q).toReal * ‖q‖ ^ 2)
        (surfaceMeasure 2 1 (implicitManifold ncConstraint)) := by
      have hcont : Continuous
          (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-ncPotential q) * ‖q‖ ^ 2) :=
        (Real.continuous_exp.comp nc_potentialAssumptions.smooth.continuous.neg).mul
          (continuous_norm.pow 2)
      refine hcont.aestronglyMeasurable.congr (ae_of_all _ fun q ↦ ?_)
      dsimp
      rw [targetWeight_def, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    refine hdom.mono haesm (ae_of_all _ fun q ↦ ?_)
    have heq : (targetWeight ncPotential q).toReal * ‖q‖ ^ 2 =
        ‖q‖ ^ 2 * Real.exp (-‖q‖ ^ 2) := by
      rw [targetWeight_def, ENNReal.toReal_ofReal (Real.exp_pos _).le, ncPotential_def, mul_comm]
    rw [heq, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),
      Real.norm_of_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le)]
    exact nc_sq_mul_exp_neg_sq_le ‖q‖
  have hmeas_q : Measurable (fun q : ↥(implicitManifold ncConstraint) ↦ ‖q.1‖ ^ 2) :=
    ((continuous_norm.comp continuous_subtype_val).pow 2).measurable
  have hfin : HasFiniteIntegral (fun q : ↥(implicitManifold ncConstraint) ↦ ‖q.1‖ ^ 2)
      (manifoldTargetMeasure ncPotential ncConstraint) := by
    have heq : ∫⁻ q : ↥(implicitManifold ncConstraint),
        ENNReal.ofReal (‖q.1‖ ^ 2) ∂(manifoldTargetMeasure ncPotential ncConstraint) =
        ∫⁻ q, ENNReal.ofReal (‖q‖ ^ 2) ∂(targetMeasure ncPotential ncConstraint) :=
      lintegral_manifoldTargetMeasure nc_constraintAssumptions.smooth.continuous
        (ENNReal.measurable_ofReal.comp ((continuous_norm.pow 2).measurable))
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _), heq]
    have hlt := hf_int.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)] at hlt
    exact hlt
  exact ⟨hmeas_q.aestronglyMeasurable, hfin⟩

private lemma nc_relaxedWeight_integral_pos {ε : ℝ} :
    0 < ∫⁻ x, relaxedWeight ncPotential ncConstraint ε x ∂volume := by
  rw [lintegral_pos_iff_support (measurable_relaxedWeight ε
    nc_potentialAssumptions.smooth.continuous nc_constraintAssumptions.smooth.continuous)]
  have hsupp : Function.support (relaxedWeight ncPotential ncConstraint ε) = univ := by
    ext x
    simp only [Function.mem_support, ne_eq, mem_univ, iff_true]
    exact (relaxedWeight_pos _ _ _ _).ne'
  rw [hsupp]
  exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) one_pos).trans_le
    (measure_mono (subset_univ _))

private lemma nc_relaxedWeight_integral_ne_top {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ x, relaxedWeight ncPotential ncConstraint ε x ∂volume ≠ ⊤ := by
  have hle : ∀ x, relaxedWeight ncPotential ncConstraint ε x ≤
      ENNReal.ofReal (Real.exp (-ncPotential x)) := fun x ↦ by
    rw [relaxedWeight_def]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
      linarith [div_nonneg (sq_nonneg ‖ncConstraint x‖) hε.le]))
  have hint := (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦
    (Real.exp_pos _).le)).mp nc_potentialAssumptions.integrable_exp.hasFiniteIntegral
  exact ((lintegral_mono hle).trans_lt hint).ne

private lemma nc_norm_sq_relaxedMeasure_integrable {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)
      (relaxedMeasure ncPotential ncConstraint ε) := by
  have hpos_r : 0 < ∫⁻ x, relaxedWeight ncPotential ncConstraint ε x ∂volume :=
    nc_relaxedWeight_integral_pos
  have htop_r : ∫⁻ x, relaxedWeight ncPotential ncConstraint ε x ∂volume ≠ ⊤ :=
    nc_relaxedWeight_integral_ne_top hε
  have h1 : Integrable (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.exp (-‖x‖ ^ 2 / 2))
      volume := by
    have hprod : Integrable
        (fun p : ℝ × ℝ ↦ 2 * (Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2))) (volume.prod volume) :=
      (h1.mul_prod h1).const_mul 2
    rw [← ncE2Equiv_measurePreserving.symm.integrable_comp_emb ncE2Equiv.symm.measurableEmbedding]
    refine hprod.congr (ae_of_all _ fun p ↦ ?_)
    have hsq : ‖ncE2Equiv.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by rw [nc_eucl2_sq]; rfl
    dsimp [Function.comp_def]
    rw [hsq, ← Real.exp_add]
    ring_nf
  rw [relaxedMeasure_def, integrable_normalizedDensityMeasure_iff
    (measurable_relaxedWeight ε nc_potentialAssumptions.smooth.continuous
      nc_constraintAssumptions.smooth.continuous) hpos_r htop_r]
  have haesm : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (relaxedWeight ncPotential ncConstraint ε x).toReal * ‖x‖ ^ 2) volume := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-ncPotential x - ‖ncConstraint x‖ ^ 2 / ε) * ‖x‖ ^ 2) :=
      (Real.continuous_exp.comp (nc_potentialAssumptions.smooth.continuous.neg.sub
        ((nc_constraintAssumptions.smooth.continuous.norm.pow 2).div_const ε))).mul
          (continuous_norm.pow 2)
    refine hcont.aestronglyMeasurable.congr (ae_of_all _ fun x ↦ ?_)
    dsimp
    rw [relaxedWeight_def, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  refine hdom.mono haesm (ae_of_all _ fun x ↦ ?_)
  have heq : (relaxedWeight ncPotential ncConstraint ε x).toReal * ‖x‖ ^ 2 =
      ‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2 - ‖ncConstraint x‖ ^ 2 / ε) := by
    rw [relaxedWeight_def, ENNReal.toReal_ofReal (Real.exp_pos _).le, ncPotential_def, mul_comm]
  rw [heq, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),
    Real.norm_of_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le)]
  have hmono : Real.exp (-‖x‖ ^ 2 - ‖ncConstraint x‖ ^ 2 / ε) ≤ Real.exp (-‖x‖ ^ 2) :=
    Real.exp_le_exp.mpr (by linarith [div_nonneg (sq_nonneg ‖ncConstraint x‖) hε.le])
  exact (mul_le_mul_of_nonneg_left hmono (sq_nonneg _)).trans (nc_sq_mul_exp_neg_sq_le ‖x‖)

private lemma nc_exchange_drift_eq {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ncConstraint))
    {z : StateSpace ncConstraint} (hz : z ∈ manifoldInvolutiveTube ncConstraint τ) :
    ‖(manifoldExchangeMap ncConstraint τ z).1.1‖ ^ 2 +
        ‖(manifoldExchangeMap ncConstraint τ z).2‖ ^ 2 =
      ‖z.1.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  have hz_tube : (z.1.1, z.2) ∈ involutiveTube ncConstraint τ :=
    (mem_manifoldInvolutiveTube_iff).mp hz
  have hproj_mem : ncVec2 (z.2 0) 0 ∈ metricProjSet (implicitManifold ncConstraint) z.2 := by
    have hm : ncVec2 (z.2 0) 0 ∈ implicitManifold ncConstraint := by
      rw [mem_implicitManifold_iff, ncConstraint_def]
      simp
    rw [Metric.mem_metricProjSet_iff]
    refine ⟨hm, fun q hq ↦ ?_⟩
    have hq1 : q 1 = 0 := nc_coord1_eq_zero_of_mem hq
    rw [dist_eq_norm, dist_eq_norm, ← abs_of_nonneg (norm_nonneg (z.2 - ncVec2 (z.2 0) 0)),
      ← abs_of_nonneg (norm_nonneg (z.2 - q)), ← sq_le_sq]
    rw [nc_eucl2_sq, nc_eucl2_sq]
    simp [hq1, sq_nonneg]
  have hproj_uniq : ∀ q ∈ metricProjSet (implicitManifold ncConstraint) z.2,
      q = ncVec2 (z.2 0) 0 := by
    intro q hq
    rw [Metric.mem_metricProjSet_iff] at hq
    rcases hq with ⟨hqM, hmin⟩
    have hq1 : q 1 = 0 := nc_coord1_eq_zero_of_mem hqM
    have hle : dist z.2 q ≤ dist z.2 (ncVec2 (z.2 0) 0) :=
      hmin _ (Metric.mem_metricProjSet_iff.mp hproj_mem).1
    have hsq : ‖z.2 - q‖ ^ 2 ≤ ‖z.2 - ncVec2 (z.2 0) 0‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact pow_le_pow_left₀ dist_nonneg hle 2
    rw [nc_eucl2_sq, nc_eucl2_sq] at hsq
    have h0 : q 0 = z.2 0 := by
      have hdiff0 : (z.2 0 - q 0) ^ 2 ≤ 0 := by
        simp only [PiLp.sub_apply, hq1, ncVec2_zero, ncVec2_one] at hsq
        linarith
      linarith [sq_eq_zero_iff.mp (le_antisymm hdiff0 (sq_nonneg _))]
    ext i; fin_cases i <;> simp [h0, hq1]
  have hx_unp : z.2 ∈ unpSet (implicitManifold ncConstraint) := by
    rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff]
    exact ⟨ncVec2 (z.2 0) 0, hproj_mem, hproj_uniq⟩
  have hq_proj : tubularProj ncConstraint z.2 = ncVec2 (z.2 0) 0 := by
    rw [tubularProj_def]
    exact hproj_uniq _ (Metric.nearestPointProj_mem_metricProjSet ⟨_, hproj_mem⟩)
  have hnorm_mem : z.2 - tubularProj ncConstraint z.2 ∈
      normalSpace ncConstraint (tubularProj ncConstraint z.2) := by
    rw [hq_proj, mem_normalSpace_iff]
    refine ⟨(z.2 1) • EuclideanSpace.single 0 1, ?_⟩
    rw [normalGrad_apply_eq_sum (nc_differentiableAt _), Fin.sum_univ_one, congrFun nc_gradient_eq]
    ext i; fin_cases i <;> simp
  have hng : normalGrad ncConstraint (tubularProj ncConstraint z.2)
      (tubularNormalCoord ncConstraint z.2) = z.2 - tubularProj ncConstraint z.2 :=
    normalGrad_tubularNormalCoord_eq nc_constraintAssumptions hx_unp hnorm_mem
  have hcoord : tubularNormalCoord ncConstraint z.2 0 = z.2 1 := by
    have hng_val : normalGrad ncConstraint (tubularProj ncConstraint z.2)
        (tubularNormalCoord ncConstraint z.2) =
        tubularNormalCoord ncConstraint z.2 0 • EuclideanSpace.single 1 1 := by
      rw [normalGrad_apply_eq_sum (nc_differentiableAt _), Fin.sum_univ_one,
        congrFun nc_gradient_eq]
    have h1 := congrFun (congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u : Fin 2 → ℝ))
      (hng_val.symm.trans hng)) 1
    simpa [hq_proj] using h1
  have hex_coe := coe_manifoldExchangeMap nc_constraintAssumptions nc_nonempty_implicitManifold
    hτ hreach z
  rw [exchangeMap_of_mem hz_tube] at hex_coe
  have hfst : (manifoldExchangeMap ncConstraint τ z).1.1 = ncVec2 (z.2 0) 0 := by
    have := congrArg Prod.fst hex_coe
    rwa [hq_proj] at this
  have hsnd : (manifoldExchangeMap ncConstraint τ z).2 = ncVec2 (z.1.1 0) (z.2 1) := by
    have hsnd0 := congrArg Prod.snd hex_coe
    have hng_z1 : normalGrad ncConstraint z.1.1 (tubularNormalCoord ncConstraint z.2) =
        z.2 1 • EuclideanSpace.single 1 1 := by
      rw [normalGrad_apply_eq_sum (nc_differentiableAt _), Fin.sum_univ_one,
        congrFun nc_gradient_eq, hcoord]
    have hz1_mem : z.1.1 1 = 0 := nc_coord1_eq_zero_of_mem z.1.2
    rw [hsnd0, normalBundleInv_def, hng_z1]
    ext i; fin_cases i <;> simp [hz1_mem]
  have hz1_mem : z.1.1 1 = 0 := nc_coord1_eq_zero_of_mem z.1.2
  rw [hfst, hsnd, nc_eucl2_sq, nc_eucl2_sq, nc_eucl2_sq, nc_eucl2_sq]
  simp [hz1_mem]
  ring

/-- **Non-compact Theorem 4.4 witness (`ReplicaExchangeNonCompact`)**:
on the non-compact line `implicitManifold ncConstraint = ℝ × {0} ⊆ ℝ²` with quadratic potential
`ncPotential x = ‖x‖²` and reset-mixture samplers `P_cold` and `P_hot` (with `W_c q = ‖q.1‖²` and
non-trivial `W x = ‖x‖²`):
1. `implicitManifold ncConstraint` is non-compact, while `exp (-V)` is `surfaceMeasure`-integrable,
2. `P_cold` satisfies `ColdDriftSamplerAssumptions` and `P_hot` satisfies sublevel
   `HotDriftSamplerAssumptions` for all `R_s ≥ 1`, and
3. all conclusions of non-compact Theorem 4.4 hold (`IsHarrisRecurrent`, `IsIrreducible`,
   `IsAperiodicGeneral`, `‖P^N(z, ·) - Π‖_TV → 0` for every `z`, and uniqueness of `Π`). -/
theorem nc_noncompact_replicaExchange_witness {ε : ℝ} (hε : 0 < ε) :
    let P_cold := resetMixtureKernel (1 / 2) (manifoldTargetMeasure ncPotential ncConstraint)
    let P_hot := resetMixtureKernel (1 / 2) (relaxedMeasure ncPotential ncConstraint ε)
    let W_c : ↥(implicitManifold ncConstraint) → ℝ := fun q ↦ ‖q.1‖ ^ 2
    let W : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    ¬ IsCompact (implicitManifold ncConstraint) ∧
    (∃ b_c b_h : ℝ,
      ColdDriftSamplerAssumptions ncPotential ncConstraint P_cold 1 W_c (1 / 2) b_c ∧
      (∀ R_min : ℝ, 0 < R_min →
        ∃ R_s δ_s : ℝ, R_min ≤ R_s ∧
          HotDriftSamplerAssumptions ncPotential ncConstraint ε P_hot 1 W (1 / 2) b_h R_s δ_s)) ∧
    ∃ τ : ℝ, 0 < τ ∧
      ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ncConstraint) ∧
      IsMarkovKernel (replicaExchangeKernel ncPotential ncConstraint τ ε P_cold P_hot 1) ∧
      (∀ (hmk : IsMarkovKernel (replicaExchangeKernel ncPotential ncConstraint τ ε
          P_cold P_hot 1)),
        @Kernel.IsHarrisRecurrent _ _
          (replicaExchangeKernel ncPotential ncConstraint τ ε P_cold P_hot 1)
          hmk (jointTargetMeasure ncPotential ncConstraint ε)) ∧
      Kernel.IsIrreducible (jointTargetMeasure ncPotential ncConstraint ε)
        (replicaExchangeKernel ncPotential ncConstraint τ ε P_cold P_hot 1) ∧
      (replicaExchangeKernel ncPotential ncConstraint τ ε P_cold P_hot 1).IsAperiodicGeneral ∧
      (∀ z : StateSpace ncConstraint,
        Tendsto (fun N : ℕ ↦
          tvDist (((replicaExchangeKernel ncPotential ncConstraint τ ε P_cold P_hot 1 ^ N :
              Kernel (StateSpace ncConstraint) (StateSpace ncConstraint))) ∘ₘ Measure.dirac z)
            (jointTargetMeasure ncPotential ncConstraint ε)) atTop (𝓝 0)) ∧
      (∀ π' : Measure (StateSpace ncConstraint), IsProbabilityMeasure π' →
        (replicaExchangeKernel ncPotential ncConstraint τ ε P_cold P_hot 1).Invariant π' →
        π' = jointTargetMeasure ncPotential ncConstraint ε) := by
  intro P_cold P_hot W_c W
  have hint_surf : Integrable (fun q ↦ Real.exp (-ncPotential q))
      (surfaceMeasure 2 1 (implicitManifold ncConstraint)) :=
    nc_tubularSurfaceAssumptions.integrable_exp nc_constraintAssumptions
      nc_potentialAssumptions.smooth.continuous
  have : IsProbabilityMeasure (manifoldTargetMeasure ncPotential ncConstraint) :=
    isProbabilityMeasure_manifoldTargetMeasure nc_constraintAssumptions nc_nonempty_implicitManifold
      nc_potentialAssumptions.smooth.continuous hint_surf
  have : IsProbabilityMeasure (relaxedMeasure ncPotential ncConstraint ε) :=
    isProbabilityMeasure_relaxedMeasure nc_potentialAssumptions
      nc_constraintAssumptions.smooth.continuous hε
  have hmk_cold : IsMarkovKernel P_cold :=
    isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) _
  have hmk_hot : IsMarkovKernel P_hot :=
    isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) _
  have hWc_int : Integrable W_c (manifoldTargetMeasure ncPotential ncConstraint) :=
    nc_norm_sq_manifoldTargetMeasure_integrable
  have hW_int : Integrable W (relaxedMeasure ncPotential ncConstraint ε) :=
    nc_norm_sq_relaxedMeasure_integrable hε
  let b_c : ℝ := (1 / 2) * ∫ q', W_c q' ∂(manifoldTargetMeasure ncPotential ncConstraint)
  let b_h : ℝ := (1 / 2) * ∫ y, W y ∂(relaxedMeasure ncPotential ncConstraint ε)
  have hbc0 : 0 ≤ b_c := mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hbh0 : 0 ≤ b_h := mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hcold : ColdDriftSamplerAssumptions ncPotential ncConstraint P_cold 1 W_c (1 / 2) b_c :=
    { cold_isMarkov := hmk_cold
      cold_reversible := isReversible_resetMixtureKernel _
      W_c_measurable := ((continuous_norm.comp continuous_subtype_val).pow 2).measurable
      W_c_nonneg := fun _ ↦ sq_nonneg _
      W_c_coercive := fun R hR ↦ ⟨Real.sqrt R, Real.sqrt_nonneg R, fun q hq ↦
        (Real.le_sqrt_of_sq_le hq)⟩
      gamma_c_nonneg := by norm_num
      gamma_c_lt_one := by norm_num
      b_c_nonneg := hbc0
      cold_drift := fun q ↦ by
        rw [pow_one]
        have heq_m : P_cold q = ENNReal.ofReal (1 / 2) • Measure.dirac q +
            ENNReal.ofReal (1 / 2) • manifoldTargetMeasure ncPotential ncConstraint := by
          dsimp [P_cold]
          rw [resetMixtureKernel_apply]
          norm_num
        have hint_q : Integrable W_c (P_cold q) := by
          rw [heq_m]
          exact ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure
            (hWc_int.smul_measure ENNReal.ofReal_ne_top)
        refine ⟨hint_q, ?_⟩
        rw [heq_m, integral_add_measure
          ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
          (hWc_int.smul_measure ENNReal.ofReal_ne_top),
          integral_smul_measure, integral_smul_measure, integral_dirac,
          ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul] }
  have hhot_drift : ∀ R_min : ℝ, 0 < R_min →
      ∃ R_s δ_s : ℝ, R_min ≤ R_s ∧
        HotDriftSamplerAssumptions ncPotential ncConstraint ε P_hot 1 W (1 / 2) b_h R_s δ_s := by
    intro R_min hR_min
    let R_s : ℝ := max R_min 1
    refine ⟨R_s, 1 / 2, le_max_left _ _, ?_⟩
    have hRs_pos : 0 < R_s := lt_of_lt_of_le hR_min (le_max_left _ _)
    have hRs1 : 1 ≤ R_s := le_max_right _ _
    have hsub_pos : 0 < relaxedMeasure ncPotential ncConstraint ε {y | W y ≤ R_s} := by
      have hsub_ball : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ {y | W y ≤ R_s} := by
        intro y hy
        rw [mem_ball_zero_iff] at hy
        exact (pow_le_one₀ (norm_nonneg y) hy.le).trans hRs1
      have htop_r : ∫⁻ x, relaxedWeight ncPotential ncConstraint ε x ∂volume ≠ ⊤ :=
        nc_relaxedWeight_integral_ne_top hε
      have hball_pos : 0 < relaxedMeasure ncPotential ncConstraint ε
          (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
        rw [relaxedMeasure_def, normalizedDensityMeasure_apply volume _ measurableSet_ball]
        refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr htop_r) ?_
        have hl : 0 < ∫⁻ _ in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            ENNReal.ofReal (Real.exp (-1 - ‖fderiv ℝ ncConstraint 0‖ ^ 2 / ε)) ∂volume := by
          rw [setLIntegral_const, ENNReal.mul_pos_iff]
          refine ⟨ENNReal.ofReal_pos.mpr (Real.exp_pos _),
            Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) one_pos⟩
        have hle_int : 0 < ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            relaxedWeight ncPotential ncConstraint ε x ∂volume :=
          hl.trans_le (setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_)
        · exact hle_int.ne'
        · rw [mem_ball_zero_iff] at hx
          rw [relaxedWeight_def]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hV_le : ncPotential x ≤ 1 := by
            rw [ncPotential_def]
            exact pow_le_one₀ (norm_nonneg x) hx.le
          have hξ_eq : ncConstraint x = (fderiv ℝ ncConstraint 0) x := by
            rw [nc_clm_eq]; simp
          have hξ_le : ‖ncConstraint x‖ ^ 2 ≤ ‖fderiv ℝ ncConstraint 0‖ ^ 2 := by
            rw [hξ_eq]
            calc ‖(fderiv ℝ ncConstraint 0) x‖ ^ 2 ≤
                  (‖fderiv ℝ ncConstraint 0‖ * ‖x‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ ncConstraint 0).le_opNorm x) 2
              _ ≤ (‖fderiv ℝ ncConstraint 0‖ * 1) ^ 2 := by
                gcongr
              _ = ‖fderiv ℝ ncConstraint 0‖ ^ 2 := by ring
          linarith [div_le_div_of_nonneg_right hξ_le hε.le]
      exact hball_pos.trans_le (measure_mono hsub_ball)
    refine
      { hot_isMarkov := hmk_hot
        hot_reversible := isReversible_resetMixtureKernel _
        W_measurable := (continuous_norm.pow 2).measurable
        W_nonneg := fun _ ↦ sq_nonneg _
        W_integrable := hW_int
        gamma_nonneg := by norm_num
        gamma_lt_one := by norm_num
        b_nonneg := hbh0
        hot_drift := fun x ↦ by
          rw [pow_one]
          have heq_m : P_hot x = ENNReal.ofReal (1 / 2) • Measure.dirac x +
              ENNReal.ofReal (1 / 2) • relaxedMeasure ncPotential ncConstraint ε := by
            dsimp [P_hot]
            rw [resetMixtureKernel_apply]
            norm_num
          have hint_x : Integrable W (P_hot x) := by
            rw [heq_m]
            exact ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure
              (hW_int.smul_measure ENNReal.ofReal_ne_top)
          refine ⟨hint_x, ?_⟩
          rw [heq_m, integral_add_measure
            ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
            (hW_int.smul_measure ENNReal.ofReal_ne_top),
            integral_smul_measure, integral_smul_measure, integral_dirac,
            ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul]
        R_s_pos := hRs_pos
        delta_s_pos := by norm_num
        sublevel_pos := hsub_pos
        hot_sublevel_minorized := fun x _ B hB ↦ by
          rw [pow_one]
          calc
            ENNReal.ofReal (1 / 2) *
                ((relaxedMeasure ncPotential ncConstraint ε).restrict {y | W y ≤ R_s}) B
              ≤ ENNReal.ofReal (1 / 2) * relaxedMeasure ncPotential ncConstraint ε B :=
                  mul_le_mul_right (Measure.restrict_le_self B) _
            _ ≤ P_hot x B :=
                  (isDoeblinMinorized_resetMixtureKernel (by norm_num) _).le_apply x hB }
  obtain ⟨τ, hτ, hreach, hrad⟩ := exists_admissible_tube_radius
    nc_constraintAssumptions nc_ambientHessianAssumptions nc_nonempty_implicitManifold
  have hjac : ∀ q ∈ implicitManifold ncConstraint, ∀ v : EuclideanSpace ℝ (Fin 1),
      ‖normalGrad ncConstraint q v‖ < τ → 0 < tubularJac ncConstraint q v :=
    fun q hq v hv ↦ (hrad q hq v hv).2
  have hW_loc : ∀ R : ℝ, 0 ≤ R → ∃ M_W : ℝ, 0 ≤ M_W ∧ ∀ x ∈ closedBall 0 R, W x ≤ M_W :=
    fun R hR ↦ ⟨R ^ 2, sq_nonneg R, fun x hx ↦ by
      rw [mem_closedBall_zero_iff] at hx
      exact pow_le_pow_left₀ (norm_nonneg x) hx 2⟩
  have hW_ex : ∀ z ∈ manifoldInvolutiveTube ncConstraint τ,
      W_c (manifoldExchangeMap ncConstraint τ z).1 + W (manifoldExchangeMap ncConstraint τ z).2 ≤
        1 * (W_c z.1 + W z.2) + 0 := fun z hz ↦ by
    dsimp [W_c, W]
    rw [nc_exchange_drift_eq hτ hreach hz]
    linarith
  have hmk_re : IsMarkovKernel
      (replicaExchangeKernel ncPotential ncConstraint τ ε P_cold P_hot 1) :=
    isMarkovKernel_replicaExchangeKernel nc_constraintAssumptions nc_nonempty_implicitManifold
      nc_potentialAssumptions.smooth.continuous ε hτ hreach hjac P_cold P_hot 1
  refine ⟨nc_not_isCompact_implicitManifold, ⟨b_c, b_h, hcold, hhot_drift⟩,
    τ, hτ, hreach, hmk_re, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    exact isHarrisRecurrent_replicaExchangeKernel_of_drift nc_constraintAssumptions
      nc_nonempty_implicitManifold hint_surf nc_potentialAssumptions hε hτ hreach hjac
      hcold hW_loc (le_refl 1) (le_refl 0) (by norm_num) hW_ex hhot_drift
  · exact isIrreducible_replicaExchangeKernel_of_drift nc_constraintAssumptions
      nc_nonempty_implicitManifold hint_surf nc_potentialAssumptions hε hτ hreach hjac
      hcold hW_loc (le_refl 1) (le_refl 0) (by norm_num) hW_ex hhot_drift
  · exact isAperiodicGeneral_replicaExchangeKernel_of_drift nc_constraintAssumptions
      nc_nonempty_implicitManifold hint_surf nc_potentialAssumptions hε hτ hreach hjac
      hcold hW_loc (le_refl 1) (le_refl 0) (by norm_num) hW_ex hhot_drift
  · exact replicaExchangeKernel_tvDist_tendsto_of_drift nc_constraintAssumptions
      nc_nonempty_implicitManifold hint_surf nc_potentialAssumptions hε hτ hreach hjac
      hcold hW_loc (le_refl 1) (le_refl 0) (by norm_num) hW_ex hhot_drift
  · intro π' hπ'_prob hπ'
    exact replicaExchangeKernel_invariant_unique_of_drift nc_constraintAssumptions
      nc_nonempty_implicitManifold hint_surf nc_potentialAssumptions hε hτ hreach hjac
      hcold hW_loc (le_refl 1) (le_refl 0) (by norm_num) hW_ex hhot_drift hπ'

end NonCompactReplicaExchangeWitness

end Papers.arxiv_2604_22055
