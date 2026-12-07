/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Piersanti, "On the feasible set of a
   membrane shell under confinement. Smooth inactive admissible displacements are dense",
   arXiv:2609.09570v1, https://arxiv.org/abs/2609.09570v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09570.ProblemSetup

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Papers.arxiv_2609_09570.BoundaryCutoffDensity
import Papers.arxiv_2609_09570.MollificationDensity

/-!
# Main Density Theorem for Confined Linearly Elastic Elliptic Membrane Shells

Combines Parts `(i)`–`(vi)` of Paolo Piersanti's *On the feasible set of a membrane shell under
confinement. Smooth inactive admissible displacements are dense* (`arXiv:2609.09570v2`) to prove
the main density theorem: on any bounded Lipschitz domain $\omega \subseteq \mathbb{R}^2$ and for
any $\bm{\theta} \in \mathcal{C}^3(\overline{\omega}; \mathbb{E}^3)$ immersion satisfying
$\min_{y \in \overline{\omega}} (\bm{\theta}(y) \cdot \bm{q}) > 0$, the set of smooth inactive
admissible displacements $\bm{U}_M^{(3)}(\omega)$ (contained in
$\bm{U}_M(\omega) \cap \bm{\mathcal{D}}(\omega)$) is dense in $\bm{U}_M(\omega)$ with respect to
the $H^1_0(\omega) \times H^1_0(\omega) \times L^2(\omega)$ norm.

Also provides a joint non-degenerate intended-domain witness (`witness_tiltedParabolicCap`) on the
tilted parabolic cap `unitDiscTiltMap` over `unitDisc`, verifying all geometric, regularity,
positive-height, negative-normal-component, elasticity-coercivity, nontrivial smooth inactive
inhabitation, Problem $\mathcal{P}_M$ solvability, and density assertions simultaneously.

## Main declarations

- `Papers.arxiv_2609_09570.dense_smoothInactive_in_admissibleSet`:
  $\bm{U}_M(\omega) \subseteq \overline{\bm{U}_M^{(3)}(\omega)}$ in `MembraneDispSpace ω`.
- `Papers.arxiv_2609_09570.dense_smoothAdmissible_in_admissibleSet`:
  $\bm{U}_M(\omega) \subseteq \overline{\bm{U}_M(\omega) \cap \bm{\mathcal{D}}(\omega)}$ in
  `MembraneDispSpace ω`.
- `Papers.arxiv_2609_09570.exists_tendsto_smoothInactive_of_mem_admissibleSet`:
  every $\bm{\eta} \in \bm{U}_M(\omega)$ is the limit of a sequence in $\bm{U}_M^{(3)}(\omega)$.
- `Papers.arxiv_2609_09570.exists_testFunctionTriple_norm_sub_lt_of_mem_admissibleSet`:
  explicit $\varepsilon$-approximation of any $\bm{\eta} \in \bm{U}_M(\omega)$ by a test-function
  triple in $\bm{U}_M^{(3)}(\omega)$.
- `Papers.arxiv_2609_09570.witness_tiltedParabolicCap`:
  joint intended-domain witness on `unitDiscTiltMap` over `unitDisc`.

## Source correspondence

Corresponds to Theorem 1.1 (lines 52--59) and its concluding combination of Parts `(i)`--`(vi)`
(line 385) of `paper.tex` (`arXiv:2609.09570v2`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Distributions InnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2609_09570

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Main Density Theorem -/

section MainDensity

/-- **Main Density Theorem (smooth inactive set)**: if `ω ⊆ ℝ²` is a bounded Lipschitz domain and
`θ` is a $C^3$ immersion on `closure ω` satisfying `0 < ⟪θ y, q⟫_ℝ` on `closure ω`, then
`admissibleSet θ ω q` is contained in the closure of `smoothInactiveSet θ ω q` in
`MembraneDispSpace ω`. -/
theorem dense_smoothInactive_in_admissibleSet {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {q : ℝ³}
    (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ 3 θ (closure (ω : Set ℝ²)))
    (himm : IsImmersionOn θ (closure (ω : Set ℝ²)))
    (hpos : ∀ y ∈ closure (ω : Set ℝ²), 0 < ⟪θ y, q⟫_ℝ) :
    admissibleSet θ ω q ⊆ closure (smoothInactiveSet θ ω q) := by
  have h1 : admissibleSet θ ω q ⊆ closure (strictlyPositiveSet θ ω q) :=
    admissibleSet_subset_closure_strictlyPositiveSet (isBoundedLipschitzDomain_iff.mp hω).1
      hθ.continuousOn hpos
  have h2 : strictlyPositiveSet θ ω q ⊆ closure (compactSupportAdmissibleSet θ ω q) :=
    strictlyPositiveSet_subset_closure_compactSupportAdmissibleSet hω hθ.continuousOn hpos
  have h3 : compactSupportAdmissibleSet θ ω q ⊆ closure (smoothInactiveSet θ ω q) :=
    compactSupportAdmissibleSet_subset_closure_smoothInactiveSet hω hθ himm hpos
  have h23 : strictlyPositiveSet θ ω q ⊆ closure (smoothInactiveSet θ ω q) :=
    h2.trans ((closure_mono h3).trans_eq closure_closure)
  exact h1.trans ((closure_mono h23).trans_eq closure_closure)

/-- **Main Density Theorem (smooth admissible set)**: under the same hypotheses,
`admissibleSet θ ω q` is contained in the closure of `smoothAdmissibleSet θ ω q` in
`MembraneDispSpace ω`. -/
theorem dense_smoothAdmissible_in_admissibleSet {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {q : ℝ³}
    (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ 3 θ (closure (ω : Set ℝ²)))
    (himm : IsImmersionOn θ (closure (ω : Set ℝ²)))
    (hpos : ∀ y ∈ closure (ω : Set ℝ²), 0 < ⟪θ y, q⟫_ℝ) :
    admissibleSet θ ω q ⊆ closure (smoothAdmissibleSet θ ω q) :=
  (dense_smoothInactive_in_admissibleSet hω hθ himm hpos).trans
    (closure_mono (smoothInactiveSet_subset_smoothAdmissibleSet θ ω q))

/-- **Sequential Main Density Theorem**: every admissible displacement `η ∈ admissibleSet θ ω q`
is the `MembraneDispSpace ω`-limit of a sequence in `smoothInactiveSet θ ω q`. -/
theorem exists_tendsto_smoothInactive_of_mem_admissibleSet {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {q : ℝ³}
    (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ 3 θ (closure (ω : Set ℝ²)))
    (himm : IsImmersionOn θ (closure (ω : Set ℝ²)))
    (hpos : ∀ y ∈ closure (ω : Set ℝ²), 0 < ⟪θ y, q⟫_ℝ)
    {η : MembraneDispSpace ω} (hη : η ∈ admissibleSet θ ω q) :
    ∃ ηSeq : ℕ → MembraneDispSpace ω,
      (∀ k, ηSeq k ∈ smoothInactiveSet θ ω q) ∧ Tendsto ηSeq atTop (𝓝 η) :=
  mem_closure_iff_seq_limit.mp (dense_smoothInactive_in_admissibleSet hω hθ himm hpos hη)

/-- **Componentwise ε-approximation**: every admissible displacement `η ∈ admissibleSet θ ω q`
can be approximated within any `ε > 0` in both tangential `H¹₀(ω)` components and the normal
`L²(ω)` component by a test-function triple `ofTestFunctionTriple ω φ ∈ smoothInactiveSet θ ω q`. -/
theorem exists_testFunctionTriple_norm_sub_lt_of_mem_admissibleSet {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {q : ℝ³}
    (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ 3 θ (closure (ω : Set ℝ²)))
    (himm : IsImmersionOn θ (closure (ω : Set ℝ²)))
    (hpos : ∀ y ∈ closure (ω : Set ℝ²), 0 < ⟪θ y, q⟫_ℝ)
    {η : MembraneDispSpace ω} (hη : η ∈ admissibleSet θ ω q) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓓(ω, ℝ) × 𝓓(ω, ℝ) × 𝓓(ω, ℝ),
      ofTestFunctionTriple ω φ ∈ smoothInactiveSet θ ω q ∧
        ‖(ofTestFunctionTriple ω φ).1 - η.1‖ < ε ∧
        ‖(ofTestFunctionTriple ω φ).2.1 - η.2.1‖ < ε ∧
        ‖(ofTestFunctionTriple ω φ).2.2 - η.2.2‖ < ε := by
  have hex := exists_tendsto_smoothInactive_of_mem_admissibleSet hω hθ himm hpos hη
  have hnorms := tendsto_membraneDispSpace_iff_norms.mp hex.choose_spec.2
  have hex1 := Filter.eventually_atTop.mp (hnorms.1.eventually (gt_mem_nhds hε))
  have hex2 := Filter.eventually_atTop.mp (hnorms.2.1.eventually (gt_mem_nhds hε))
  have hex3 := Filter.eventually_atTop.mp (hnorms.2.2.eventually (gt_mem_nhds hε))
  let k : ℕ := max hex1.choose (max hex2.choose hex3.choose)
  have h1 : ‖(hex.choose k).1 - η.1‖ < ε := hex1.choose_spec k (le_max_left _ _)
  have h2 : ‖(hex.choose k).2.1 - η.2.1‖ < ε :=
    hex2.choose_spec k ((le_max_left _ _).trans (le_max_right _ _))
  have h3 : ‖(hex.choose k).2.2 - η.2.2‖ < ε :=
    hex3.choose_spec k ((le_max_right _ _).trans (le_max_right _ _))
  have hmemk := hex.choose_spec.1 k
  have hrange := (mem_smoothInactiveSet.mp hmemk).2
  let φ := hrange.choose
  have hφ : ofTestFunctionTriple ω φ = hex.choose k := hrange.choose_spec
  exact ⟨φ, hφ.symm ▸ hmemk, hφ.symm ▸ h1, hφ.symm ▸ h2, hφ.symm ▸ h3⟩

end MainDensity

/-! ### 2. Non-degenerate intended-domain witness -/

section Witness

private def witnessNormalBump : ContDiffBump (0 : ℝ²) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private def witnessNormalTestFun : 𝓓(⟨unitDisc, isOpen_ball⟩, ℝ) :=
  (1 / 2 : ℝ) •
    ⟨witnessNormalBump, witnessNormalBump.contDiff, witnessNormalBump.hasCompactSupport, by
      change tsupport (witnessNormalBump : ℝ² → ℝ) ⊆ unitDisc
      rw [witnessNormalBump.tsupport_eq, unitDisc_def]
      exact closedBall_subset_ball (by change (1 / 2 : ℝ) < 1; norm_num)⟩

private lemma witnessNormalTestFun_apply (y : ℝ²) :
    witnessNormalTestFun y = (1 / 2 : ℝ) * witnessNormalBump y := rfl

private lemma witnessNormalTestFun_nonneg (y : ℝ²) :
    0 ≤ witnessNormalTestFun y := by
  rw [witnessNormalTestFun_apply]
  exact mul_nonneg (by norm_num) (witnessNormalBump.nonneg' y)

private lemma witnessNormalTestFun_le_half (y : ℝ²) :
    witnessNormalTestFun y ≤ 1 / 2 := by
  rw [witnessNormalTestFun_apply]
  simpa using mul_le_mul_of_nonneg_left (witnessNormalBump.le_one (x := y))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)

private lemma witnessNormalTestFun_ne_zero : witnessNormalTestFun ≠ 0 := by
  intro h0
  have hval : witnessNormalTestFun (0 : ℝ²) = 0 := by rw [h0]; rfl
  have h1 : witnessNormalBump (0 : ℝ²) = 1 :=
    witnessNormalBump.one_of_mem_closedBall (mem_closedBall_self witnessNormalBump.rIn_pos.le)
  rw [witnessNormalTestFun_apply, h1, mul_one] at hval
  norm_num at hval

/-- Joint intended-domain witness on the tilted parabolic cap `unitDiscTiltMap` over `unitDisc`
with confining unit vector `q₀ = EuclideanSpace.single 0 1`, demonstrating non-vacuity of all
hypotheses and conclusions of the main density theorem and Problem $\mathcal{P}_M$ even where
`⟪a₃, q₀⟫_ℝ < 0`. -/
theorem witness_tiltedParabolicCap :
    let ω₀ : TopologicalSpace.Opens ℝ² := ⟨unitDisc, isOpen_ball⟩
    let q₀ : ℝ³ := EuclideanSpace.single (0 : Fin 3) 1
    ‖q₀‖ = 1 ∧
      IsBoundedLipschitzDomain (ω₀ : Set ℝ²) ∧
      ContDiffOn ℝ 3 unitDiscTiltMap (closure (ω₀ : Set ℝ²)) ∧
      IsImmersionOn unitDiscTiltMap (closure (ω₀ : Set ℝ²)) ∧
      (∀ y ∈ closure (ω₀ : Set ℝ²), 0 < ⟪unitDiscTiltMap y, q₀⟫_ℝ) ∧
      ⟪covariantNormal unitDiscTiltMap ω₀ !₂[1 / 2, 0], q₀⟫_ℝ < 0 ∧
      0 < ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        shellElasticityTensor 1 1 unitDiscTiltMap ω₀ 0 α β σ τ *
          (1 : Matrix (Fin 2) (Fin 2) ℝ) α β * (1 : Matrix (Fin 2) (Fin 2) ℝ) σ τ ∧
      (∃ η₀ ∈ smoothInactiveSet unitDiscTiltMap ω₀ q₀, η₀ ≠ 0) ∧
      IsProblemPMSolution 1 1 unitDiscTiltMap ω₀ q₀ 0 0 ∧
      (admissibleSet unitDiscTiltMap ω₀ q₀ ⊆ closure (smoothInactiveSet unitDiscTiltMap ω₀ q₀) ∧
        admissibleSet unitDiscTiltMap ω₀ q₀ ⊆
          closure (smoothAdmissibleSet unitDiscTiltMap ω₀ q₀)) := by
  intro ω₀ q₀
  have hq0_norm : ‖q₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one 0
  have hω0 : IsBoundedLipschitzDomain (ω₀ : Set ℝ²) := isBoundedLipschitzDomain_unitDisc
  have hθ0 : ContDiffOn ℝ 3 unitDiscTiltMap (closure (ω₀ : Set ℝ²)) :=
    contDiffOn_unitDiscTiltMap
  have himm0 : IsImmersionOn unitDiscTiltMap (closure (ω₀ : Set ℝ²)) :=
    isImmersionOn_unitDiscTiltMap
  have hpos0 : ∀ y ∈ closure (ω₀ : Set ℝ²), 0 < ⟪unitDiscTiltMap y, q₀⟫_ℝ := fun y hy ↦
    lt_of_lt_of_le zero_lt_one (one_le_inner_unitDiscTiltMap_closure y hy)
  have hneg_norm : ⟪covariantNormal unitDiscTiltMap ω₀ !₂[1 / 2, 0], q₀⟫_ℝ < 0 :=
    inner_covariantNormal_unitDiscTiltMap_lt_zero
  have helast :
      0 < ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        shellElasticityTensor 1 1 unitDiscTiltMap ω₀ 0 α β σ τ *
          (1 : Matrix (Fin 2) (Fin 2) ℝ) α β * (1 : Matrix (Fin 2) (Fin 2) ℝ) σ τ := by
    have h0_mem : (0 : ℝ²) ∈ closure (ω₀ : Set ℝ²) := by
      refine subset_closure ?_
      change (0 : ℝ²) ∈ unitDisc
      rw [unitDisc_def]
      exact mem_ball_self zero_lt_one
    have hli0 : LinearIndependent ℝ (covariantTangent unitDiscTiltMap ω₀ 0) :=
      (isImmersionOn_closure_iff unitDiscTiltMap ω₀).mp himm0 0 h0_mem
    exact shellElasticityTensor_quad_pos zero_le_one zero_lt_one hli0 Matrix.isSymm_one one_ne_zero
  let φ₀ : 𝓓(ω₀, ℝ) × 𝓓(ω₀, ℝ) × 𝓓(ω₀, ℝ) := (0, 0, witnessNormalTestFun)
  let η₀ : MembraneDispSpace ω₀ := ofTestFunctionTriple ω₀ φ₀
  have hη0_mem : η₀ ∈ smoothInactiveSet unitDiscTiltMap ω₀ q₀ := by
    refine mem_smoothInactiveSet_iff_exists_testFunctionTriple.mpr
      ⟨φ₀, rfl, 1 / 2, by norm_num, ?_⟩
    filter_upwards [ae_restrict_mem ω₀.isOpen.measurableSet] with y hyω
    have hli : LinearIndependent ℝ (covariantTangent unitDiscTiltMap ω₀ y) :=
      (isImmersionOn_closure_iff unitDiscTiltMap ω₀).mp himm0 y (subset_closure hyω)
    have ha3_norm : ‖covariantNormal unitDiscTiltMap ω₀ y‖ = 1 := norm_covariantNormal hli
    have hlow_theta : (1 : ℝ) ≤ ⟪unitDiscTiltMap y, q₀⟫_ℝ :=
      one_le_inner_unitDiscTiltMap_closure y (subset_closure hyω)
    have h0_fun : (0 : 𝓓(ω₀, ℝ)) y = 0 := rfl
    have hbound_n : -(1 / 2 : ℝ) ≤
        witnessNormalTestFun y * ⟪covariantNormal unitDiscTiltMap ω₀ y, q₀⟫_ℝ := by
      have habs_n : |witnessNormalTestFun y| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [witnessNormalTestFun_nonneg y], witnessNormalTestFun_le_half y⟩
      have habs_in : |⟪covariantNormal unitDiscTiltMap ω₀ y, q₀⟫_ℝ| ≤ 1 := by
        calc |⟪covariantNormal unitDiscTiltMap ω₀ y, q₀⟫_ℝ|
            ≤ ‖covariantNormal unitDiscTiltMap ω₀ y‖ * ‖q₀‖ := abs_real_inner_le_norm _ _
          _ = 1 := by rw [ha3_norm, hq0_norm, mul_one]
      have habs_prod :
          |witnessNormalTestFun y * ⟪covariantNormal unitDiscTiltMap ω₀ y, q₀⟫_ℝ| ≤ 1 / 2 := by
        rw [abs_mul]
        calc |witnessNormalTestFun y| * |⟪covariantNormal unitDiscTiltMap ω₀ y, q₀⟫_ℝ|
            ≤ (1 / 2) * 1 :=
              mul_le_mul habs_n habs_in (abs_nonneg _) (by norm_num)
          _ = 1 / 2 := mul_one _
      exact (abs_le.mp habs_prod).1
    have hid : ⟪unitDiscTiltMap y +
          (φ₀.1 y • contravariantBasis unitDiscTiltMap ω₀ y 0 +
            φ₀.2.1 y • contravariantBasis unitDiscTiltMap ω₀ y 1 +
            φ₀.2.2 y • contravariantBasis unitDiscTiltMap ω₀ y 2), q₀⟫_ℝ =
        ⟪unitDiscTiltMap y, q₀⟫_ℝ +
          witnessNormalTestFun y * ⟪covariantNormal unitDiscTiltMap ω₀ y, q₀⟫_ℝ := by
      simp only [φ₀, h0_fun, zero_smul, zero_add, contravariantBasis_two, inner_add_left,
        real_inner_smul_left]
    rw [hid]
    linarith
  have hη0_ne : η₀ ≠ 0 := by
    intro hzero
    have hφ_ne : φ₀ ≠ 0 := fun h ↦ witnessNormalTestFun_ne_zero (congrArg (fun x ↦ x.2.2) h)
    have heq : ofTestFunctionTriple ω₀ φ₀ = ofTestFunctionTriple ω₀ 0 := by
      simpa [η₀, map_zero] using hzero
    exact hφ_ne (ofTestFunctionTriple_injective ω₀ heq)
  have hnonneg : ∀ᵐ y ∂volume.restrict (ω₀ : Set ℝ²), 0 ≤ ⟪unitDiscTiltMap y, q₀⟫_ℝ := by
    filter_upwards [ae_restrict_mem ω₀.isOpen.measurableSet] with y hyω
    exact (hpos0 y (subset_closure hyω)).le
  exact ⟨hq0_norm, hω0, hθ0, himm0, hpos0, hneg_norm, helast, ⟨η₀, hη0_mem, hη0_ne⟩,
    isProblemPMSolution_zero_of_zero_force 1 1 hnonneg,
    dense_smoothInactive_in_admissibleSet hω0 hθ0 himm0 hpos0,
    dense_smoothAdmissible_in_admissibleSet hω0 hθ0 himm0 hpos0⟩

end Witness

end Papers.arxiv_2609_09570

end
