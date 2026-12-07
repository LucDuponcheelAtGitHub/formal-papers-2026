module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. N. Mooij, M. Baudena, A. S. von der
   Heydt, L. Miele, I. Kryven, "A dynamic mechanism for prevalence of triangles in competitive
   networks", arXiv:2603.17584 (v2), https://arxiv.org/abs/2603.17584. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2603_17584.LotkaVolterra
public import Papers.arxiv_2603_17584.UniversalBounds

import Mathlib.Analysis.Asymptotics.TVS
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Topology.Instances.Matrix

/-!
# Computational Methods, Source Discrepancy Witnesses, and Ecological Network Witnesses

This module formalizes the computational and empirical methodology of Section 4, the compiled-source
errata counterexamples, the 14-vertex disjoint-clique witness, and a 5-species ecological
degree-matched witness from `arXiv:2603.17584v2` under standard Lean axioms.

## Main declarations

- **Metropolis–Hastings acceptance probability (Section 4.1)**: `mhAcceptProb`,
  `mhAcceptProb_def`, `mhAcceptProb_pos`, `mhAcceptProb_le_one`, `mhAcceptProb_eq_one_iff`,
  `mhAcceptProb_mono_left`, `mhAcceptProb_mono_right_of_nonpos`.
- **Newton iteration for critical coupling (Section 4.2)**: `newtonCriticalCouplingStep`,
  `newtonCriticalCouplingStep_def`, `hasDerivAt_inv_one_add_smul`,
  `hasDerivAt_prod_lvEquilibrium`, `newtonCriticalCouplingStep_eq_sub_div`.
- **Pianka niche overlap and thresholded interaction graphs (Section 4.3)**: `piankaOverlap`,
  `piankaOverlap_def`, `piankaOverlap_symm`, `piankaOverlap_self_eq_one`, `piankaOverlap_nonneg`,
  `piankaOverlap_le_one`, `thresholdInteractionGraph`, `thresholdInteractionGraph_def`,
  `thresholdInteractionGraph_adj`, `thresholdInteractionGraph_adj_of_symm`,
  `thresholdInteractionGraph_anti`.
- **Compiled-source discrepancy counterexamples**: `k2DisjointK1`, `k2DisjointK1_def`,
  `k2DisjointK1_adj`, `k2DisjointK1_edgeFinset_nonempty`, `k2DisjointK1_maxDegree`,
  `not_connected_k2DisjointK1`, `criticalCoupling_k2DisjointK1`,
  `exists_component_card_lt_two_k2DisjointK1`, `empty_zero_set_top_fin_three`,
  `criticalCoupling_top_fin_three`.
- **Disjoint-clique schematic witness and 5-species ecological witness**: `schematicCliqueGraph`,
  `schematicCliqueGraph_def`, `schematicCliqueGraph_adj`,
  `schematicCliqueGraph_edgeFinset_card`, `criticalCoupling_schematicCliqueGraph`,
  `ecologicalClusteredGraph`, `ecologicalClusteredGraph_def`, `ecologicalClusteredGraph_adj`,
  `ecologicalNullGraph`, `ecologicalNullGraph_def`, `ecologicalNullGraph_adj`,
  `connected_ecologicalClusteredGraph`, `maxDegree_ecologicalClusteredGraph`,
  `degree_eq_ecologicalNullGraph`, `localClusteringCoeff_ecologicalClusteredGraph`,
  `localClusteringCoeff_ecologicalNullGraph`, `criticalCoupling_ecologicalClusteredGraph`,
  `criticalCoupling_ecologicalNullGraph_lt`.

## Source correspondence

Formalizes Section 4 (Metropolis–Hastings acceptance, Newton critical-coupling step, Pianka niche
overlap, and thresholded interaction networks), the counterexamples for Lemma 3
(`\label{lem:critical_coupling_upper}`) and Equation (5), Figure 4 (`\label{fig:schematic}`), and
the degree-matched clustering and stability comparison of Section 2.3
(`\label{sec:real_world_networks}`) of M. N. Mooij, M. Baudena, A. S. von der Heydt, L. Miele,
and I. Kryven, "A dynamic mechanism for prevalence of triangles in competitive networks",
`arXiv:2603.17584v2`.
-/

@[expose] public section

open scoped Matrix Topology

namespace Papers.arxiv_2603_17584

open scoped Papers.arxiv_2603_17584

/-! ### 1. Metropolis–Hastings Acceptance Probability -/

section MetropolisHastings

/-- Metropolis–Hastings acceptance probability for objective change `δ : ℝ` at temperature `T : ℝ`:
`1` when `0 ≤ δ`, and `Real.exp (δ / T)` when `δ < 0`. -/
noncomputable def mhAcceptProb (δ T : ℝ) : ℝ :=
  if 0 ≤ δ then 1 else Real.exp (δ / T)

/-- Definitional expansion of `mhAcceptProb`. -/
theorem mhAcceptProb_def (δ T : ℝ) :
    mhAcceptProb δ T = if 0 ≤ δ then 1 else Real.exp (δ / T) :=
  rfl

/-- The Metropolis–Hastings acceptance probability is strictly positive for all `δ` and `T`. -/
theorem mhAcceptProb_pos (δ T : ℝ) : 0 < mhAcceptProb δ T := by
  rw [mhAcceptProb_def]
  split_ifs
  · exact zero_lt_one
  · exact Real.exp_pos _

/-- At positive temperature `T > 0`, the Metropolis–Hastings acceptance probability is at most `1`.
-/
theorem mhAcceptProb_le_one (δ : ℝ) {T : ℝ} (hT : 0 < T) : mhAcceptProb δ T ≤ 1 := by
  rw [mhAcceptProb_def]
  split_ifs with h
  · exact le_rfl
  · exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (not_le.mp h).le hT.le)

/-- At positive temperature `T > 0`, `mhAcceptProb δ T = 1` if and only if `0 ≤ δ`. -/
theorem mhAcceptProb_eq_one_iff (δ : ℝ) {T : ℝ} (hT : 0 < T) :
    mhAcceptProb δ T = 1 ↔ 0 ≤ δ := by
  rw [mhAcceptProb_def]
  split_ifs with h
  · simp [h]
  · simp [h, Real.exp_eq_one_iff, div_eq_zero_iff, hT.ne', (not_le.mp h).ne]

/-- At positive temperature `T > 0`, `mhAcceptProb · T` is monotone in the objective change `δ`.
-/
theorem mhAcceptProb_mono_left {δ₁ δ₂ T : ℝ} (hT : 0 < T) (hδ : δ₁ ≤ δ₂) :
    mhAcceptProb δ₁ T ≤ mhAcceptProb δ₂ T := by
  rw [mhAcceptProb_def, mhAcceptProb_def]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact False.elim (h2 (h1.trans hδ))
  · exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (not_le.mp h1).le hT.le)
  · exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hδ hT.le)

/-- For nonpositive objective changes `δ ≤ 0`, `mhAcceptProb δ ·` is monotone in temperature
`0 < T₁ ≤ T₂`. -/
theorem mhAcceptProb_mono_right_of_nonpos {δ T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂)
    (hδ : δ ≤ 0) :
    mhAcceptProb δ T₁ ≤ mhAcceptProb δ T₂ := by
  rw [mhAcceptProb_def, mhAcceptProb_def]
  split_ifs with h
  · exact le_rfl
  · refine Real.exp_le_exp.mpr ?_
    rw [← neg_le_neg_iff, ← neg_div, ← neg_div]
    exact div_le_div_of_nonneg_left (neg_nonneg.mpr hδ) hT₁ hT

end MetropolisHastings

/-! ### 2. Newton Iteration for Critical Coupling -/

section NewtonIteration

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One step of the Newton iteration for locating the vanishing point of the product of
equilibrium abundances `∏ i, lvEquilibrium G τ i`. -/
noncomputable def newtonCriticalCouplingStep (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : ℝ) : ℝ :=
  let M := 1 + τ • G.adjMatrix ℝ
  τ - (∏ i : V, lvEquilibrium G τ i) /
    ∑ j : V, ((-(M⁻¹ * G.adjMatrix ℝ * M⁻¹) *ᵥ (fun _ ↦ 1)) j) *
      ∏ i ∈ Finset.univ.erase j, lvEquilibrium G τ i

/-- Definitional expansion of `newtonCriticalCouplingStep`. -/
theorem newtonCriticalCouplingStep_def (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) :
    newtonCriticalCouplingStep G τ =
      τ - (∏ i : V, lvEquilibrium G τ i) /
        ∑ j : V,
          ((-((1 + τ • G.adjMatrix ℝ)⁻¹ * G.adjMatrix ℝ * (1 + τ • G.adjMatrix ℝ)⁻¹) *ᵥ
            (fun _ ↦ 1)) j) *
          ∏ i ∈ Finset.univ.erase j, lvEquilibrium G τ i :=
  rfl

private lemma hasDerivAt_of_tendsto_slope_tvs {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {f : ℝ → F} {f' : F}
    {τ : ℝ}
    (hlim : Filter.Tendsto (fun t : ℝ ↦ (t - τ)⁻¹ • (f t - f τ)) (𝓝[≠] τ) (𝓝 f')) :
    HasDerivAt f f' τ := by
  rw [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS,
    Filter.prod_pure, Asymptotics.isLittleOTVS_map]
  refine (Asymptotics.isLittleOTVS_iff_tendsto_inv_smul ?_).mpr ?_
  · refine Filter.Eventually.of_forall fun t ht ↦ ?_
    dsimp only [Function.comp_def] at ht ⊢
    rw [sub_eq_zero.mp ht]
    simp
  · rw [← tendsto_inf_principal_nhds_iff_of_forall_eq (s := {τ}ᶜ) (fun t ht ↦ ?_)]
    · refine (tendsto_sub_nhds_zero_iff.mpr hlim).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t - τ ≠ 0 := sub_ne_zero.mpr ht
      simp [smul_sub, inv_smul_smul₀ ht']
    · have hτ : t = τ := by simpa using ht
      subst hτ
      simp

private lemma tendsto_slope_inv_one_add_smul (G : SimpleGraph V) [DecidableRel G.Adj] {τ : ℝ}
    (hU : IsUnit (1 + τ • G.adjMatrix ℝ)) :
    Filter.Tendsto
      (fun t : ℝ ↦ (t - τ)⁻¹ • ((1 + t • G.adjMatrix ℝ)⁻¹ - (1 + τ • G.adjMatrix ℝ)⁻¹))
      (𝓝[≠] τ)
      (𝓝 (-(1 + τ • G.adjMatrix ℝ)⁻¹ * G.adjMatrix ℝ * (1 + τ • G.adjMatrix ℝ)⁻¹)) := by
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  let M : ℝ → Matrix V V ℝ := fun t ↦ 1 + t • A
  have hdet_ne : (M τ).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hU).ne_zero
  have hcontM : Continuous M :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont_det : Continuous (fun t : ℝ ↦ (M t).det) := hcontM.matrix_det
  have hcont_adj : Continuous (fun t : ℝ ↦ (M t).adjugate) := hcontM.matrix_adjugate
  have hdet_ev : ∀ᶠ t in 𝓝 τ, (M t).det ≠ 0 :=
    hcont_det.continuousAt.eventually_ne hdet_ne
  have hcont_cramer : ContinuousAt (fun t : ℝ ↦ (M t).det⁻¹ • (M t).adjugate) τ :=
    (hcont_det.continuousAt.inv₀ hdet_ne).smul hcont_adj.continuousAt
  have hinv_eq_cramer : ∀ t : ℝ, (M t).det ≠ 0 → (M t)⁻¹ = (M t).det⁻¹ • (M t).adjugate := by
    intro t ht
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ ht, one_smul]
  have hcont_inv : ContinuousAt (fun t : ℝ ↦ (M t)⁻¹) τ :=
    hcont_cramer.congr_of_eventuallyEq
      (hdet_ev.mono fun t ht ↦ hinv_eq_cramer t ht)
  have hlim : Filter.Tendsto (fun t : ℝ ↦ -(M t)⁻¹ * A * (M τ)⁻¹) (𝓝[≠] τ)
      (𝓝 (-(M τ)⁻¹ * A * (M τ)⁻¹)) :=
    ((hcont_inv.continuousWithinAt.neg.mul tendsto_const_nhds).mul tendsto_const_nhds)
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hdet_ev, self_mem_nhdsWithin] with t ht ht_ne
  have ht_ne' : t ≠ τ := ht_ne
  have h1 : (M t)⁻¹ * M t = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht)
  have h2 : M τ * (M τ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne)
  have hdiff : M τ - M t = -((t - τ) • A) := by
    ext i j
    simp [M]
    ring
  have hsub : (M t)⁻¹ - (M τ)⁻¹ = (t - τ) • (-(M t)⁻¹ * A * (M τ)⁻¹) := by
    calc (M t)⁻¹ - (M τ)⁻¹
        = (M t)⁻¹ * 1 - 1 * (M τ)⁻¹ := by rw [Matrix.mul_one, Matrix.one_mul]
      _ = (M t)⁻¹ * (M τ * (M τ)⁻¹) - ((M t)⁻¹ * M t) * (M τ)⁻¹ := by rw [h2, h1]
      _ = (M t)⁻¹ * M τ * (M τ)⁻¹ - (M t)⁻¹ * M t * (M τ)⁻¹ := by
          rw [← Matrix.mul_assoc]
      _ = (M t)⁻¹ * (M τ - M t) * (M τ)⁻¹ := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = (M t)⁻¹ * (-((t - τ) • A)) * (M τ)⁻¹ := by rw [hdiff]
      _ = -((t - τ) • ((M t)⁻¹ * A * (M τ)⁻¹)) := by
          rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = (t - τ) • (-(M t)⁻¹ * A * (M τ)⁻¹) := by
          rw [← smul_neg, ← Matrix.neg_mul, ← Matrix.neg_mul]
  rw [hsub, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr ht_ne'), one_smul]

/-- Derivative of the matrix inverse curve `t ↦ (1 + t • G.adjMatrix ℝ)⁻¹` at any coupling `τ`
where `1 + τ • G.adjMatrix ℝ` is invertible. -/
theorem hasDerivAt_inv_one_add_smul (G : SimpleGraph V) [DecidableRel G.Adj] {τ : ℝ}
    (hU : IsUnit (1 + τ • G.adjMatrix ℝ)) :
    HasDerivAt (fun t : ℝ ↦ (1 + t • G.adjMatrix ℝ)⁻¹)
      (-(1 + τ • G.adjMatrix ℝ)⁻¹ * G.adjMatrix ℝ * (1 + τ • G.adjMatrix ℝ)⁻¹) τ :=
  hasDerivAt_of_tendsto_slope_tvs (tendsto_slope_inv_one_add_smul G hU)

/-- Derivative of the product of equilibrium abundances `t ↦ ∏ i : V, lvEquilibrium G t i` at
any coupling `τ` where `1 + τ • G.adjMatrix ℝ` is invertible. -/
theorem hasDerivAt_prod_lvEquilibrium (G : SimpleGraph V) [DecidableRel G.Adj] {τ : ℝ}
    (hU : IsUnit (1 + τ • G.adjMatrix ℝ)) :
    HasDerivAt (fun t : ℝ ↦ ∏ i : V, lvEquilibrium G t i)
      (∑ j : V,
        ((-((1 + τ • G.adjMatrix ℝ)⁻¹ * G.adjMatrix ℝ * (1 + τ • G.adjMatrix ℝ)⁻¹) *ᵥ
          (fun _ ↦ 1)) j) *
        ∏ i ∈ Finset.univ.erase j, lvEquilibrium G τ i) τ := by
  have hneg :
      -(1 + τ • G.adjMatrix ℝ)⁻¹ * G.adjMatrix ℝ * (1 + τ • G.adjMatrix ℝ)⁻¹ =
        -((1 + τ • G.adjMatrix ℝ)⁻¹ * G.adjMatrix ℝ * (1 + τ • G.adjMatrix ℝ)⁻¹) := by
    rw [Matrix.neg_mul, Matrix.neg_mul]
  have hij : ∀ i j : V,
      HasDerivAt (fun t : ℝ ↦ (1 + t • G.adjMatrix ℝ)⁻¹ i j)
        ((-((1 + τ • G.adjMatrix ℝ)⁻¹ * G.adjMatrix ℝ * (1 + τ • G.adjMatrix ℝ)⁻¹)) i j) τ := by
    intro i j
    have hev : Continuous (fun X : Matrix V V ℝ ↦ X i j) :=
      continuous_pi_iff.mp (continuous_pi_iff.mp continuous_id i) j
    have hlim := hev.continuousAt.tendsto.comp (tendsto_slope_inv_one_add_smul G hU)
    rw [hneg] at hlim
    have hlim' :
        Filter.Tendsto
          (fun t : ℝ ↦
            (t - τ)⁻¹ * ((1 + t • G.adjMatrix ℝ)⁻¹ i j - (1 + τ • G.adjMatrix ℝ)⁻¹ i j))
          (𝓝[≠] τ)
          (𝓝 ((-((1 + τ • G.adjMatrix ℝ)⁻¹ * G.adjMatrix ℝ *
            (1 + τ • G.adjMatrix ℝ)⁻¹)) i j)) := by
      simpa [Function.comp_def, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] using hlim
    exact hasDerivAt_of_tendsto_slope_tvs hlim'
  have hcoord : ∀ i : V,
      HasDerivAt (fun t : ℝ ↦ lvEquilibrium G t i)
        ((-((1 + τ • G.adjMatrix ℝ)⁻¹ * G.adjMatrix ℝ * (1 + τ • G.adjMatrix ℝ)⁻¹) *ᵥ
          (fun _ ↦ 1)) i) τ := by
    intro i
    have hsum : HasDerivAt (fun t : ℝ ↦ ∑ j : V, (1 + t • G.adjMatrix ℝ)⁻¹ i j)
        (∑ j : V,
          (-((1 + τ • G.adjMatrix ℝ)⁻¹ * G.adjMatrix ℝ * (1 + τ • G.adjMatrix ℝ)⁻¹)) i j) τ :=
      HasDerivAt.fun_sum fun j _ ↦ hij i j
    have hfun : (fun t : ℝ ↦ ∑ j : V, (1 + t • G.adjMatrix ℝ)⁻¹ i j) =
        (fun t : ℝ ↦ lvEquilibrium G t i) := by
      ext t
      rw [lvEquilibrium_apply]
    have hval :
        (∑ j : V,
          (-((1 + τ • G.adjMatrix ℝ)⁻¹ * G.adjMatrix ℝ * (1 + τ • G.adjMatrix ℝ)⁻¹)) i j) =
        (-((1 + τ • G.adjMatrix ℝ)⁻¹ * G.adjMatrix ℝ * (1 + τ • G.adjMatrix ℝ)⁻¹) *ᵥ
          (fun _ ↦ 1)) i := by
      simp [Matrix.mulVec, dotProduct]
    rwa [hfun, hval] at hsum
  have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ ↦ hcoord i
  simpa only [smul_eq_mul, mul_comm (∏ i ∈ Finset.univ.erase _, lvEquilibrium G τ i)] using hprod

/-- At any coupling `τ` where `1 + τ • G.adjMatrix ℝ` is invertible,
`newtonCriticalCouplingStep G τ` equals the Newton quotient `τ - f τ / deriv f τ` for
`f t = ∏ i : V, lvEquilibrium G t i`. -/
theorem newtonCriticalCouplingStep_eq_sub_div (G : SimpleGraph V) [DecidableRel G.Adj] {τ : ℝ}
    (hU : IsUnit (1 + τ • G.adjMatrix ℝ)) :
    newtonCriticalCouplingStep G τ =
      τ - (∏ i : V, lvEquilibrium G τ i) /
        deriv (fun t : ℝ ↦ ∏ i : V, lvEquilibrium G t i) τ := by
  rw [newtonCriticalCouplingStep_def, (hasDerivAt_prod_lvEquilibrium G hU).deriv]

end NewtonIteration

/-! ### 3. Pianka Niche Overlap Index and Thresholded Interaction Graph -/

section PiankaOverlap

/-- The Pianka niche overlap index between two resource-utilization functions `f g : Ω → ℝ` with
respect to a measure `μ`. -/
noncomputable def piankaOverlap {Ω : Type*} [MeasurableSpace Ω] (f g : Ω → ℝ)
    (μ : MeasureTheory.Measure Ω) : ℝ :=
  (∫ x, f x * g x ∂μ) / Real.sqrt ((∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ))

/-- Definitional expansion of `piankaOverlap`. -/
theorem piankaOverlap_def {Ω : Type*} [MeasurableSpace Ω] (f g : Ω → ℝ)
    (μ : MeasureTheory.Measure Ω) :
    piankaOverlap f g μ =
      (∫ x, f x * g x ∂μ) / Real.sqrt ((∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ)) :=
  rfl

/-- Symmetry of the Pianka niche overlap index. -/
theorem piankaOverlap_symm {Ω : Type*} [MeasurableSpace Ω] (f g : Ω → ℝ)
    (μ : MeasureTheory.Measure Ω) :
    piankaOverlap f g μ = piankaOverlap g f μ := by
  simp only [piankaOverlap_def, mul_comm]

/-- Self-overlap equals `1` whenever `0 < ∫ x, f x ^ 2 ∂μ`. -/
theorem piankaOverlap_self_eq_one {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    {μ : MeasureTheory.Measure Ω} (hf : 0 < ∫ x, f x ^ 2 ∂μ) :
    piankaOverlap f f μ = 1 := by
  rw [piankaOverlap_def]
  have hsq : (fun x ↦ f x * f x) = (fun x ↦ f x ^ 2) := by
    ext x
    ring
  rw [hsq, ← sq, Real.sqrt_sq hf.le, div_self hf.ne']

/-- Nonnegativity of `piankaOverlap` when `f` and `g` are `μ`-almost everywhere nonnegative. -/
theorem piankaOverlap_nonneg {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    {μ : MeasureTheory.Measure Ω} (hf : 0 ≤ᵐ[μ] f) (hg : 0 ≤ᵐ[μ] g) :
    0 ≤ piankaOverlap f g μ := by
  rw [piankaOverlap_def]
  refine div_nonneg (MeasureTheory.integral_nonneg_of_ae ?_) (Real.sqrt_nonneg _)
  filter_upwards [hf, hg] with x hfx hgx
  exact mul_nonneg hfx hgx

/-- Cauchy–Schwarz upper bound: `piankaOverlap f g μ ≤ 1` for all `f, g ∈ L²(μ)`. -/
theorem piankaOverlap_le_one {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    {μ : MeasureTheory.Measure Ω} (hf : MeasureTheory.MemLp f 2 μ)
    (hg : MeasureTheory.MemLp g 2 μ) :
    piankaOverlap f g μ ≤ 1 := by
  have hpq : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hholder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq hpq (h2 ▸ hf) (h2 ▸ hg)
  have hint_fg : MeasureTheory.Integrable (fun x ↦ f x * g x) μ := hf.integrable_mul hg
  have hint_norm : MeasureTheory.Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ :=
    hf.norm.integrable_mul hg.norm
  have hle_abs : ∫ x, f x * g x ∂μ ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ :=
    MeasureTheory.integral_mono hint_fg hint_norm fun x ↦
      (le_abs_self (f x * g x)).trans (by rw [abs_mul]; rfl)
  have hnorm_sq : ∀ h : Ω → ℝ, (fun x ↦ ‖h x‖ ^ (2 : ℝ)) = fun x ↦ h x ^ 2 := fun h ↦
    funext fun x ↦ by simp
  rw [hnorm_sq f, hnorm_sq g, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)] at hholder
  rw [piankaOverlap_def]
  exact div_le_one_of_le₀ (hle_abs.trans hholder) (Real.sqrt_nonneg _)

/-- Thresholded unweighted simple interaction graph constructed from pairwise overlap scores
`overlap : V → V → ℝ` and threshold `θ : ℝ`. -/
def thresholdInteractionGraph {V : Type*} (overlap : V → V → ℝ) (θ : ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ θ ≤ max (overlap u v) (overlap v u)
  symm := ⟨fun {_ _} ⟨hne, hle⟩ ↦ ⟨hne.symm, by rwa [max_comm]⟩⟩
  loopless := ⟨fun {_} ⟨hne, _⟩ ↦ hne rfl⟩

/-- Noncomputable decidable adjacency instance for `thresholdInteractionGraph overlap θ`. -/
noncomputable instance instDecidableRelThresholdInteractionGraphAdj {V : Type*}
    (overlap : V → V → ℝ) (θ : ℝ) :
    DecidableRel (thresholdInteractionGraph overlap θ).Adj :=
  let _ := Classical.decEq V
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ θ ≤ max (overlap u v) (overlap v u)))

/-- Definitional expansion of `thresholdInteractionGraph`. -/
theorem thresholdInteractionGraph_def {V : Type*} (overlap : V → V → ℝ) (θ : ℝ) :
    thresholdInteractionGraph overlap θ =
      { Adj := fun u v ↦ u ≠ v ∧ θ ≤ max (overlap u v) (overlap v u)
        symm := (thresholdInteractionGraph overlap θ).symm
        loopless := (thresholdInteractionGraph overlap θ).loopless } :=
  rfl

/-- Adjacency characterization for `thresholdInteractionGraph`. -/
@[simp, grind =]
theorem thresholdInteractionGraph_adj {V : Type*} (overlap : V → V → ℝ) (θ : ℝ) (u v : V) :
    (thresholdInteractionGraph overlap θ).Adj u v ↔
      u ≠ v ∧ θ ≤ max (overlap u v) (overlap v u) :=
  Iff.rfl

/-- Simplified adjacency characterization when `overlap` is symmetric. -/
theorem thresholdInteractionGraph_adj_of_symm {V : Type*} {overlap : V → V → ℝ}
    (hsymm : ∀ u v : V, overlap u v = overlap v u) (θ : ℝ) (u v : V) :
    (thresholdInteractionGraph overlap θ).Adj u v ↔ u ≠ v ∧ θ ≤ overlap u v := by
  rw [thresholdInteractionGraph_adj, hsymm v u, max_self]

/-- Increasing the overlap threshold `θ` removes edges: `thresholdInteractionGraph overlap` is
antitone in `θ`. -/
theorem thresholdInteractionGraph_anti {V : Type*} (overlap : V → V → ℝ) {θ₁ θ₂ : ℝ}
    (hθ : θ₁ ≤ θ₂) :
    thresholdInteractionGraph overlap θ₂ ≤ thresholdInteractionGraph overlap θ₁ := by
  intro u v huv
  rw [thresholdInteractionGraph_adj] at huv ⊢
  exact ⟨huv.1, hθ.trans huv.2⟩

end PiankaOverlap

/-! ### 4. Compiled-Source Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- Adjacency relation for the disjoint union `K_2 ⊔ K_1` on `Fin 3` (edge `0 ~ 1` and isolated
vertex `2`). -/
@[reducible]
def k2DisjointK1Adj (u v : Fin 3) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)

/-- Disjoint union `K_2 ⊔ K_1` on `Fin 3`, with single edge `0 ~ 1` and isolated vertex `2`. -/
def k2DisjointK1 : SimpleGraph (Fin 3) where
  Adj := k2DisjointK1Adj
  symm := ⟨fun {u v} h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩⟩
  loopless := ⟨fun {u} h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩

instance : DecidableRel k2DisjointK1.Adj := fun u v ↦
  inferInstanceAs (Decidable (k2DisjointK1Adj u v))

/-- Definitional expansion of `k2DisjointK1`. -/
theorem k2DisjointK1_def :
    k2DisjointK1 =
      { Adj := k2DisjointK1Adj
        symm := k2DisjointK1.symm
        loopless := k2DisjointK1.loopless } :=
  rfl

/-- Adjacency characterization for `k2DisjointK1`. -/
@[simp, grind =]
theorem k2DisjointK1_adj (u v : Fin 3) :
    k2DisjointK1.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) :=
  Iff.rfl

/-- `k2DisjointK1` has at least one edge. -/
theorem k2DisjointK1_edgeFinset_nonempty : k2DisjointK1.edgeFinset.Nonempty :=
  ⟨s(0, 1), k2DisjointK1.mem_edgeFinset.mpr (Or.inl ⟨rfl, rfl⟩)⟩

private lemma k2DisjointK1_neighborFinset_zero :
    k2DisjointK1.neighborFinset 0 = ({1} : Finset (Fin 3)) := by
  ext v
  fin_cases v <;> simp [SimpleGraph.mem_neighborFinset]

private lemma k2DisjointK1_neighborFinset_one :
    k2DisjointK1.neighborFinset 1 = ({0} : Finset (Fin 3)) := by
  ext v
  fin_cases v <;> simp [SimpleGraph.mem_neighborFinset]

private lemma k2DisjointK1_neighborFinset_two :
    k2DisjointK1.neighborFinset 2 = (∅ : Finset (Fin 3)) := by
  ext v
  fin_cases v <;> simp [SimpleGraph.mem_neighborFinset]

/-- The maximum degree of `k2DisjointK1` is `1`. -/
theorem k2DisjointK1_maxDegree : k2DisjointK1.maxDegree = 1 := by
  have hdeg0 : k2DisjointK1.degree 0 = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, k2DisjointK1_neighborFinset_zero]
    decide
  refine le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun u ↦ ?_) ?_
  · fin_cases u <;> dsimp
    · rw [← SimpleGraph.card_neighborFinset_eq_degree, k2DisjointK1_neighborFinset_zero]
      decide
    · rw [← SimpleGraph.card_neighborFinset_eq_degree, k2DisjointK1_neighborFinset_one]
      decide
    · rw [← SimpleGraph.card_neighborFinset_eq_degree, k2DisjointK1_neighborFinset_two]
      decide
  · simpa [hdeg0] using k2DisjointK1.degree_le_maxDegree 0

/-- `k2DisjointK1` is not connected. -/
theorem not_connected_k2DisjointK1 : ¬ k2DisjointK1.Connected := by
  intro hconn
  obtain ⟨w⟩ := hconn 2 0
  cases w with
  | cons hadj _ => rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h

/-- `k2DisjointK1` attains critical coupling `1`. -/
theorem criticalCoupling_k2DisjointK1 : criticalCoupling k2DisjointK1 = 1 := by
  refine le_antisymm (criticalCoupling_le_one k2DisjointK1_edgeFinset_nonempty) ?_
  have hge := criticalCoupling_ge_inv_maxDegree k2DisjointK1
  rwa [k2DisjointK1_maxDegree, Nat.cast_one, inv_one] at hge

private lemma eq_two_of_walk_two {u : Fin 3} (w : k2DisjointK1.Walk 2 u) : u = 2 := by
  rcases w with _ | ⟨hadj, _⟩
  · rfl
  · rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h

/-- `k2DisjointK1` has a connected component of cardinality strictly less than `2` (namely the
isolated vertex `{2}`). -/
theorem exists_component_card_lt_two_k2DisjointK1 :
    ∃ c : k2DisjointK1.ConnectedComponent, Fintype.card c.supp < 2 := by
  refine ⟨k2DisjointK1.connectedComponentMk 2, ?_⟩
  have hsub : Subsingleton (k2DisjointK1.connectedComponentMk 2).supp := by
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
    obtain ⟨wx⟩ := SimpleGraph.ConnectedComponent.eq.mp hx
    obtain ⟨wy⟩ := SimpleGraph.ConnectedComponent.eq.mp hy
    have hx2 : x = 2 := eq_two_of_walk_two wx.reverse
    have hy2 : y = 2 := eq_two_of_walk_two wy.reverse
    subst hx2 hy2
    rfl
  exact Nat.lt_succ_of_le (Fintype.card_le_one_iff_subsingleton.mpr hsub)

private lemma top_fin_three_mulVec_eq_one {τ : ℝ} (hτ : 0 ≤ τ) :
    (1 + τ • (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) *ᵥ
      (fun _ : Fin 3 ↦ (1 + 2 * τ)⁻¹) = (fun _ ↦ 1) := by
  have hne : 1 + 2 * τ ≠ 0 := by positivity
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  ext i
  fin_cases i <;>
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj]
      norm_num
      field_simp
      ring

/-- On `⊤ : SimpleGraph (Fin 3)`, for every `τ ≥ 0` where
`1 + τ • (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ` is invertible, every coordinate of
`lvEquilibrium (⊤ : SimpleGraph (Fin 3)) τ` is strictly positive. -/
theorem lvEquilibrium_top_fin_three_pos {τ : ℝ} (hτ : 0 ≤ τ)
    (hU : IsUnit (1 + τ • (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ)) (i : Fin 3) :
    0 < lvEquilibrium (⊤ : SimpleGraph (Fin 3)) τ i := by
  have heq := congrFun
    (eq_lvEquilibrium_of_mulVec_eq_one (⊤ : SimpleGraph (Fin 3)) hU
      (top_fin_three_mulVec_eq_one hτ)) i
  rw [← heq]
  positivity

/-- On `⊤ : SimpleGraph (Fin 3)`, no positive coupling `τ > 0` on the invertible locus has a
vanishing coordinate in `lvEquilibrium`. -/
theorem empty_zero_set_top_fin_three :
    {τ : ℝ | 0 < τ ∧ IsUnit (1 + τ • (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) ∧
      ∃ i : Fin 3, lvEquilibrium (⊤ : SimpleGraph (Fin 3)) τ i = 0} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro τ ⟨hτ, hU, i, hi0⟩
  exact (lvEquilibrium_top_fin_three_pos hτ.le hU i).ne' hi0

/-- The critical coupling of `⊤ : SimpleGraph (Fin 3)` is `1`. -/
theorem criticalCoupling_top_fin_three : criticalCoupling (⊤ : SimpleGraph (Fin 3)) = 1 :=
  criticalCoupling_top (by decide)

end ErrataCounterexamples

/-! ### 5. Disjoint-Clique Schematic Witness and 5-Species Ecological Witness -/

section Witnesses

/-- Clique-block assignment on `Fin 14` partitioning vertices into blocks of sizes `2, 3, 4, 5`. -/
def schematicBlock (v : Fin 14) : Fin 4 :=
  if v.val < 2 then 0
  else if v.val < 5 then 1
  else if v.val < 9 then 2
  else 3

/-- Disjoint union `K_2 ⊔ K_3 ⊔ K_4 ⊔ K_5` on `14` vertices with `20` edges. -/
def schematicCliqueGraph : SimpleGraph (Fin 14) where
  Adj u v := u ≠ v ∧ schematicBlock u = schematicBlock v
  symm := ⟨fun {_ _} ⟨hne, hblk⟩ ↦ ⟨hne.symm, hblk.symm⟩⟩
  loopless := ⟨fun {_} ⟨hne, _⟩ ↦ hne rfl⟩

instance : DecidableRel schematicCliqueGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ schematicBlock u = schematicBlock v))

/-- Definitional expansion of `schematicCliqueGraph`. -/
theorem schematicCliqueGraph_def :
    schematicCliqueGraph =
      { Adj := fun u v ↦ u ≠ v ∧ schematicBlock u = schematicBlock v
        symm := schematicCliqueGraph.symm
        loopless := schematicCliqueGraph.loopless } :=
  rfl

/-- Adjacency characterization for `schematicCliqueGraph`. -/
@[simp, grind =]
theorem schematicCliqueGraph_adj (u v : Fin 14) :
    schematicCliqueGraph.Adj u v ↔ u ≠ v ∧ schematicBlock u = schematicBlock v :=
  Iff.rfl

/-- `schematicCliqueGraph` has `20` edges (`1 + 3 + 6 + 10 = 20`). -/
theorem schematicCliqueGraph_edgeFinset_card : schematicCliqueGraph.edgeFinset.card = 20 := by
  decide

private lemma schematicBlock_eq_of_walk {u v : Fin 14} (w : schematicCliqueGraph.Walk u v) :
    schematicBlock u = schematicBlock v := by
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact hadj.2.trans ih

/-- Every connected component of `schematicCliqueGraph` is complete, so
`criticalCoupling schematicCliqueGraph = 1`. -/
theorem criticalCoupling_schematicCliqueGraph : criticalCoupling schematicCliqueGraph = 1 := by
  have hE : schematicCliqueGraph.edgeFinset.Nonempty :=
    Finset.card_pos.mp (by rw [schematicCliqueGraph_edgeFinset_card]; decide)
  refine (criticalCoupling_eq_one_iff hE).mpr fun c ↦ ?_
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [SimpleGraph.induce_adj, schematicCliqueGraph_adj, SimpleGraph.top_adj, ne_eq,
    Subtype.mk.injEq]
  refine ⟨fun h ↦ h.1, fun huv ↦ ⟨huv, ?_⟩⟩
  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.mp (hu.trans hv.symm)
  exact schematicBlock_eq_of_walk w

/-- Adjacency relation for the 5-species clustered ecological network (triangle `{0, 1, 2}` with
tail `2 - 3 - 4`). -/
@[reducible]
def ecologicalClusteredAdj (u v : Fin 5) : Prop :=
  (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
  (u = 1 ∧ (v = 0 ∨ v = 2)) ∨
  (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 3)) ∨
  (u = 3 ∧ (v = 2 ∨ v = 4)) ∨
  (u = 4 ∧ v = 3)

/-- 5-species clustered ecological network on `Fin 5` with edges
`{0,1}, {1,2}, {0,2}, {2,3}, {3,4}`. -/
def ecologicalClusteredGraph : SimpleGraph (Fin 5) where
  Adj := ecologicalClusteredAdj
  symm := ⟨fun {u v} h ↦ by
    rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ecologicalClusteredAdj]⟩
  loopless := ⟨fun {u} h ↦ by
    rcases h with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ | ⟨rfl, h | h | h⟩ | ⟨rfl, h | h⟩ | ⟨rfl, h⟩ <;>
      cases h⟩

instance : DecidableRel ecologicalClusteredGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (ecologicalClusteredAdj u v))

/-- Definitional expansion of `ecologicalClusteredGraph`. -/
theorem ecologicalClusteredGraph_def :
    ecologicalClusteredGraph =
      { Adj := ecologicalClusteredAdj
        symm := ecologicalClusteredGraph.symm
        loopless := ecologicalClusteredGraph.loopless } :=
  rfl

/-- Adjacency characterization for `ecologicalClusteredGraph`. -/
@[simp, grind =]
theorem ecologicalClusteredGraph_adj (u v : Fin 5) :
    ecologicalClusteredGraph.Adj u v ↔ ecologicalClusteredAdj u v :=
  Iff.rfl

/-- Adjacency relation for the degree-matched 5-species triangle-free null network (4-cycle
`0 - 1 - 2 - 3 - 0` with pendant edge `2 - 4`). -/
@[reducible]
def ecologicalNullAdj (u v : Fin 5) : Prop :=
  (u = 0 ∧ (v = 1 ∨ v = 3)) ∨
  (u = 1 ∧ (v = 0 ∨ v = 2)) ∨
  (u = 2 ∧ (v = 1 ∨ v = 3 ∨ v = 4)) ∨
  (u = 3 ∧ (v = 0 ∨ v = 2)) ∨
  (u = 4 ∧ v = 2)

/-- Degree-matched 5-species triangle-free null network on `Fin 5` with edges
`{0,1}, {1,2}, {2,3}, {0,3}, {2,4}`. -/
def ecologicalNullGraph : SimpleGraph (Fin 5) where
  Adj := ecologicalNullAdj
  symm := ⟨fun {u v} h ↦ by
    rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ecologicalNullAdj]⟩
  loopless := ⟨fun {u} h ↦ by
    rcases h with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ | ⟨rfl, h | h | h⟩ | ⟨rfl, h | h⟩ | ⟨rfl, h⟩ <;>
      cases h⟩

instance : DecidableRel ecologicalNullGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (ecologicalNullAdj u v))

/-- Definitional expansion of `ecologicalNullGraph`. -/
theorem ecologicalNullGraph_def :
    ecologicalNullGraph =
      { Adj := ecologicalNullAdj
        symm := ecologicalNullGraph.symm
        loopless := ecologicalNullGraph.loopless } :=
  rfl

/-- Adjacency characterization for `ecologicalNullGraph`. -/
@[simp, grind =]
theorem ecologicalNullGraph_adj (u v : Fin 5) :
    ecologicalNullGraph.Adj u v ↔ ecologicalNullAdj u v :=
  Iff.rfl

private lemma ecologicalClusteredGraph_reachable_two (u : Fin 5) :
    ecologicalClusteredGraph.Reachable u 2 := by
  fin_cases u
  · exact SimpleGraph.Adj.reachable (by decide : ecologicalClusteredGraph.Adj 0 2)
  · exact SimpleGraph.Adj.reachable (by decide : ecologicalClusteredGraph.Adj 1 2)
  · exact SimpleGraph.Reachable.refl 2
  · exact SimpleGraph.Adj.reachable (by decide : ecologicalClusteredGraph.Adj 3 2)
  · exact SimpleGraph.Walk.reachable
      (SimpleGraph.Walk.cons (by decide : ecologicalClusteredGraph.Adj 4 3)
        (SimpleGraph.Walk.cons (by decide : ecologicalClusteredGraph.Adj 3 2) SimpleGraph.Walk.nil))

/-- `ecologicalClusteredGraph` is connected. -/
theorem connected_ecologicalClusteredGraph : ecologicalClusteredGraph.Connected :=
  ⟨fun u v ↦
    (ecologicalClusteredGraph_reachable_two u).trans
      (ecologicalClusteredGraph_reachable_two v).symm⟩

private lemma ecologicalClustered_neighborFinset_0 :
    ecologicalClusteredGraph.neighborFinset 0 = ({1, 2} : Finset (Fin 5)) := by
  ext v
  fin_cases v <;> simp [SimpleGraph.mem_neighborFinset, ecologicalClusteredAdj]

private lemma ecologicalClustered_neighborFinset_1 :
    ecologicalClusteredGraph.neighborFinset 1 = ({0, 2} : Finset (Fin 5)) := by
  ext v
  fin_cases v <;> simp [SimpleGraph.mem_neighborFinset, ecologicalClusteredAdj]

private lemma ecologicalClustered_neighborFinset_2 :
    ecologicalClusteredGraph.neighborFinset 2 = ({0, 1, 3} : Finset (Fin 5)) := by
  ext v
  fin_cases v <;> simp [SimpleGraph.mem_neighborFinset, ecologicalClusteredAdj]

private lemma ecologicalClustered_neighborFinset_3 :
    ecologicalClusteredGraph.neighborFinset 3 = ({2, 4} : Finset (Fin 5)) := by
  ext v
  fin_cases v <;> simp [SimpleGraph.mem_neighborFinset, ecologicalClusteredAdj]

private lemma ecologicalClustered_neighborFinset_4 :
    ecologicalClusteredGraph.neighborFinset 4 = ({3} : Finset (Fin 5)) := by
  ext v
  fin_cases v <;> simp [SimpleGraph.mem_neighborFinset, ecologicalClusteredAdj]

private lemma ecologicalNull_neighborFinset_0 :
    ecologicalNullGraph.neighborFinset 0 = ({1, 3} : Finset (Fin 5)) := by
  ext v
  fin_cases v <;> simp [SimpleGraph.mem_neighborFinset, ecologicalNullAdj]

private lemma ecologicalNull_neighborFinset_1 :
    ecologicalNullGraph.neighborFinset 1 = ({0, 2} : Finset (Fin 5)) := by
  ext v
  fin_cases v <;> simp [SimpleGraph.mem_neighborFinset, ecologicalNullAdj]

private lemma ecologicalNull_neighborFinset_2 :
    ecologicalNullGraph.neighborFinset 2 = ({1, 3, 4} : Finset (Fin 5)) := by
  ext v
  fin_cases v <;> simp [SimpleGraph.mem_neighborFinset, ecologicalNullAdj]

private lemma ecologicalNull_neighborFinset_3 :
    ecologicalNullGraph.neighborFinset 3 = ({0, 2} : Finset (Fin 5)) := by
  ext v
  fin_cases v <;> simp [SimpleGraph.mem_neighborFinset, ecologicalNullAdj]

private lemma ecologicalNull_neighborFinset_4 :
    ecologicalNullGraph.neighborFinset 4 = ({2} : Finset (Fin 5)) := by
  ext v
  fin_cases v <;> simp [SimpleGraph.mem_neighborFinset, ecologicalNullAdj]

/-- The maximum degree of `ecologicalClusteredGraph` is `3`. -/
theorem maxDegree_ecologicalClusteredGraph : ecologicalClusteredGraph.maxDegree = 3 := by
  have hdeg2 : ecologicalClusteredGraph.degree 2 = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ecologicalClustered_neighborFinset_2]
    decide
  refine le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun u ↦ ?_) ?_
  · fin_cases u <;> dsimp
    · rw [← SimpleGraph.card_neighborFinset_eq_degree, ecologicalClustered_neighborFinset_0]
      decide
    · rw [← SimpleGraph.card_neighborFinset_eq_degree, ecologicalClustered_neighborFinset_1]
      decide
    · rw [← SimpleGraph.card_neighborFinset_eq_degree, ecologicalClustered_neighborFinset_2]
      decide
    · rw [← SimpleGraph.card_neighborFinset_eq_degree, ecologicalClustered_neighborFinset_3]
      decide
    · rw [← SimpleGraph.card_neighborFinset_eq_degree, ecologicalClustered_neighborFinset_4]
      decide
  · simpa [hdeg2] using ecologicalClusteredGraph.degree_le_maxDegree 2

/-- `ecologicalNullGraph` has the exact same vertex degrees as `ecologicalClusteredGraph`. -/
theorem degree_eq_ecologicalNullGraph (v : Fin 5) :
    ecologicalNullGraph.degree v = ecologicalClusteredGraph.degree v := by
  fin_cases v <;> dsimp
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, ecologicalNull_neighborFinset_0,
      ← SimpleGraph.card_neighborFinset_eq_degree, ecologicalClustered_neighborFinset_0]
    decide
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, ecologicalNull_neighborFinset_1,
      ← SimpleGraph.card_neighborFinset_eq_degree, ecologicalClustered_neighborFinset_1]
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, ecologicalNull_neighborFinset_2,
      ← SimpleGraph.card_neighborFinset_eq_degree, ecologicalClustered_neighborFinset_2]
    decide
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, ecologicalNull_neighborFinset_3,
      ← SimpleGraph.card_neighborFinset_eq_degree, ecologicalClustered_neighborFinset_3]
    decide
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, ecologicalNull_neighborFinset_4,
      ← SimpleGraph.card_neighborFinset_eq_degree, ecologicalClustered_neighborFinset_4]
    decide

/-- The average local clustering coefficient of `ecologicalClusteredGraph` is `7 / 15`. -/
theorem localClusteringCoeff_ecologicalClusteredGraph :
    ecologicalClusteredGraph.localClusteringCoeff = 7 / 15 := by
  have ht0 : ecologicalClusteredGraph.triangleCountAt 0 = 2 := by decide
  have ht1 : ecologicalClusteredGraph.triangleCountAt 1 = 2 := by decide
  have ht2 : ecologicalClusteredGraph.triangleCountAt 2 = 2 := by decide
  have ht3 : ecologicalClusteredGraph.triangleCountAt 3 = 0 := by decide
  have ht4 : ecologicalClusteredGraph.triangleCountAt 4 = 0 := by decide
  have hd0 : ecologicalClusteredGraph.degree 0 = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ecologicalClustered_neighborFinset_0]
    decide
  have hd1 : ecologicalClusteredGraph.degree 1 = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ecologicalClustered_neighborFinset_1]
    decide
  have hd2 : ecologicalClusteredGraph.degree 2 = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ecologicalClustered_neighborFinset_2]
    decide
  have hd3 : ecologicalClusteredGraph.degree 3 = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ecologicalClustered_neighborFinset_3]
    decide
  have hd4 : ecologicalClusteredGraph.degree 4 = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ecologicalClustered_neighborFinset_4]
    decide
  rw [SimpleGraph.localClusteringCoeff_def]
  simp_rw [SimpleGraph.vertexClusteringCoeff_def]
  rw [Fin.sum_univ_five, ht0, ht1, ht2, ht3, ht4, hd0, hd1, hd2, hd3, hd4, Fintype.card_fin]
  norm_num

/-- The average local clustering coefficient of `ecologicalNullGraph` is `0`. -/
theorem localClusteringCoeff_ecologicalNullGraph :
    ecologicalNullGraph.localClusteringCoeff = 0 := by
  have ht0 : ecologicalNullGraph.triangleCountAt 0 = 0 := by decide
  have ht1 : ecologicalNullGraph.triangleCountAt 1 = 0 := by decide
  have ht2 : ecologicalNullGraph.triangleCountAt 2 = 0 := by decide
  have ht3 : ecologicalNullGraph.triangleCountAt 3 = 0 := by decide
  have ht4 : ecologicalNullGraph.triangleCountAt 4 = 0 := by decide
  rw [SimpleGraph.localClusteringCoeff_def]
  simp_rw [SimpleGraph.vertexClusteringCoeff_def]
  rw [Fin.sum_univ_five, ht0, ht1, ht2, ht3, ht4]
  simp

private lemma posDef_one_add_half_ecologicalClusteredGraph :
    (1 + (1 / 2 : ℝ) • ecologicalClusteredGraph.adjMatrix ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_one_add_smul_adjMatrix ecologicalClusteredGraph (1 / 2)))
    fun v hv ↦ ?_
  have hquad : v ⬝ᵥ ((1 + (1 / 2 : ℝ) • ecologicalClusteredGraph.adjMatrix ℝ) *ᵥ v) =
      (v 0 + (1 / 2 : ℝ) * v 1 + (1 / 2 : ℝ) * v 2) ^ 2 +
      (3 / 4 : ℝ) * (v 1 + (1 / 3 : ℝ) * v 2) ^ 2 +
      (1 / 3 : ℝ) * (v 2) ^ 2 +
      (3 / 4 : ℝ) * (v 3 + (2 / 3 : ℝ) * v 2) ^ 2 +
      (v 4 + (1 / 2 : ℝ) * v 3) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_five, SimpleGraph.adjMatrix_apply,
      ecologicalClusteredGraph_adj, ecologicalClusteredAdj]
    norm_num
    ring
  rw [star_trivial, hquad]
  by_contra! hle
  have h0 : (v 0 + (1 / 2 : ℝ) * v 1 + (1 / 2 : ℝ) * v 2) ^ 2 ≥ 0 := sq_nonneg _
  have h1 : (v 1 + (1 / 3 : ℝ) * v 2) ^ 2 ≥ 0 := sq_nonneg _
  have h2 : (v 2) ^ 2 ≥ 0 := sq_nonneg _
  have h3 : (v 3 + (2 / 3 : ℝ) * v 2) ^ 2 ≥ 0 := sq_nonneg _
  have h4 : (v 4 + (1 / 2 : ℝ) * v 3) ^ 2 ≥ 0 := sq_nonneg _
  have hv2_sq : (v 2) ^ 2 = 0 := by linarith
  have hv2 : v 2 = 0 := sq_eq_zero_iff.mp hv2_sq
  have hv1_sq : (v 1 + (1 / 3 : ℝ) * v 2) ^ 2 = 0 := by linarith
  have hv1 : v 1 = 0 := by
    have h := sq_eq_zero_iff.mp hv1_sq
    linarith
  have hv0_sq : (v 0 + (1 / 2 : ℝ) * v 1 + (1 / 2 : ℝ) * v 2) ^ 2 = 0 := by linarith
  have hv0 : v 0 = 0 := by
    have h := sq_eq_zero_iff.mp hv0_sq
    linarith
  have hv3_sq : (v 3 + (2 / 3 : ℝ) * v 2) ^ 2 = 0 := by linarith
  have hv3 : v 3 = 0 := by
    have h := sq_eq_zero_iff.mp hv3_sq
    linarith
  have hv4_sq : (v 4 + (1 / 2 : ℝ) * v 3) ^ 2 = 0 := by linarith
  have hv4 : v 4 = 0 := by
    have h := sq_eq_zero_iff.mp hv4_sq
    linarith
  apply hv
  ext i
  fin_cases i <;> assumption

private lemma posDef_ecologicalClusteredGraph_of_le_half {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ 1 / 2) :
    (1 + τ • ecologicalClusteredGraph.adjMatrix ℝ).PosDef := by
  rcases hτ0.eq_or_lt with rfl | hτ_pos
  · simpa using (Matrix.PosDef.one : (1 : Matrix (Fin 5) (Fin 5) ℝ).PosDef)
  · have hα_pos : 0 < 2 * τ := by linarith
    have h1_nn : 0 ≤ 1 - 2 * τ := by linarith
    have hdecomp : 1 + τ • ecologicalClusteredGraph.adjMatrix ℝ =
        (1 - 2 * τ) • (1 : Matrix (Fin 5) (Fin 5) ℝ) +
          (2 * τ) • (1 + (1 / 2 : ℝ) • ecologicalClusteredGraph.adjMatrix ℝ) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [hdecomp]
    exact (posDef_one_add_half_ecologicalClusteredGraph.smul hα_pos).posSemidef_add
      ((Matrix.PosSemidef.one : (1 : Matrix (Fin 5) (Fin 5) ℝ).PosSemidef).smul h1_nn)

private lemma ecologicalClusteredGraph_mulVec_eq_one {τ : ℝ}
    (hden : (1 + τ) * (1 - 4 * τ ^ 2 + 2 * τ ^ 3) ≠ 0) :
    let Q := (1 + τ) * (1 - 4 * τ ^ 2 + 2 * τ ^ 3)
    let x : Fin 5 → ℝ := ![
      (1 - τ - τ ^ 2) / Q,
      (1 - τ - τ ^ 2) / Q,
      (1 + τ) * (1 - τ) * (1 - 2 * τ) / Q,
      (1 - τ) * (1 - 2 * τ ^ 2) / Q,
      (1 - 3 * τ ^ 2) / Q]
    (1 + τ • ecologicalClusteredGraph.adjMatrix ℝ) *ᵥ x = (fun _ ↦ 1) := by
  intro Q x
  have hQ : Q ≠ 0 := hden
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  ext i
  fin_cases i <;>
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_five, SimpleGraph.adjMatrix_apply, ecologicalClusteredGraph_adj,
        ecologicalClusteredAdj, x]
      norm_num
      field_simp [hQ]
      ring

/-- The critical coupling of `ecologicalClusteredGraph` is `1 / 2` (strictly between `1 / 3`
and `1`). -/
theorem criticalCoupling_ecologicalClusteredGraph :
    criticalCoupling ecologicalClusteredGraph = 1 / 2 := by
  have hQ_pos : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 / 2 →
      0 < (1 + τ) * (1 - 4 * τ ^ 2 + 2 * τ ^ 3) := by
    intro τ hτ0 hτ
    have hpoly : 1 - 4 * τ ^ 2 + 2 * τ ^ 3 =
        (1 - 2 * τ) ^ 2 + 4 * τ * (1 - 2 * τ) + 2 * τ ^ 3 := by ring
    have h1 : 0 ≤ (1 - 2 * τ) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 4 * τ * (1 - 2 * τ) := by nlinarith
    have h3 : 0 ≤ 2 * τ ^ 3 := by positivity
    have hpos2 : 0 < 1 - 4 * τ ^ 2 + 2 * τ ^ 3 := by
      rcases eq_or_lt_of_le hτ with rfl | hlt
      · norm_num
      · have hsq : 0 < (1 - 2 * τ) ^ 2 := sq_pos_of_pos (by linarith)
        linarith
    exact mul_pos (by linarith) hpos2
  have hcoex : ∀ τ : ℝ, 0 ≤ τ → τ < 1 / 2 → IsCoexistenceCoupling ecologicalClusteredGraph τ := by
    intro τ hτ0 hτ
    have hpd := posDef_ecologicalClusteredGraph_of_le_half hτ0 hτ.le
    have hQ := hQ_pos τ hτ0 hτ.le
    refine ⟨hpd, fun i ↦ ?_⟩
    have heq := congrFun
      (eq_lvEquilibrium_of_mulVec_eq_one ecologicalClusteredGraph hpd.isUnit
        (ecologicalClusteredGraph_mulVec_eq_one hQ.ne')) i
    rw [← heq]
    fin_cases i <;> dsimp
    · exact div_pos (by nlinarith) hQ
    · exact div_pos (by nlinarith) hQ
    · exact div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) hQ
    · exact div_pos (mul_pos (by linarith) (by nlinarith)) hQ
    · exact div_pos (by nlinarith) hQ
  have hnot : ¬ IsCoexistenceCoupling ecologicalClusteredGraph (1 / 2) := by
    intro hcoex_half
    have hQ := hQ_pos (1 / 2) (by norm_num) le_rfl
    have heq := congrFun
      (eq_lvEquilibrium_of_mulVec_eq_one ecologicalClusteredGraph hcoex_half.1.isUnit
        (ecologicalClusteredGraph_mulVec_eq_one hQ.ne')) 2
    have h2 : lvEquilibrium ecologicalClusteredGraph (1 / 2) 2 = 0 := by
      rw [← heq]
      norm_num
    exact (hcoex_half.2 2).ne' h2
  have hle : criticalCoupling ecologicalClusteredGraph ≤ 1 / 2 :=
    csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨by norm_num, hnot⟩
  have hge : 1 / 2 ≤ criticalCoupling ecologicalClusteredGraph := by
    rw [criticalCoupling_def]
    refine le_csInf ⟨1 / 2, by norm_num, hnot⟩ fun τ ⟨hτ0, hnotτ⟩ ↦ ?_
    exact not_lt.mp fun hlt ↦ hnotτ (hcoex τ hτ0.le hlt)
  exact le_antisymm hle hge

/-- The critical coupling of the degree-matched null network `ecologicalNullGraph` is strictly less
than `1 / 2` (in fact at most `61 / 128`). -/
theorem criticalCoupling_ecologicalNullGraph_lt :
    criticalCoupling ecologicalNullGraph < 1 / 2 := by
  have hE : ecologicalNullGraph.edgeFinset.Nonempty :=
    ⟨s(0, 1), ecologicalNullGraph.mem_edgeFinset.mpr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
  let z : Fin 5 → ℝ := ![3, -4, 4, -4, -2]
  have hzz : z ⬝ᵥ z = 61 := by
    simp only [dotProduct, Fin.sum_univ_five, z]
    norm_num
  have hzAz : z ⬝ᵥ (ecologicalNullGraph.adjMatrix ℝ *ᵥ z) = -128 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, SimpleGraph.adjMatrix_apply,
      ecologicalNullGraph_adj, ecologicalNullAdj, z]
    norm_num
  have hray := (ecologicalNullGraph.isSymm_adjMatrix (α := ℝ)).minEigenvalue_mul_dotProduct_le z
  rw [hzz, hzAz] at hray
  have hle_eig := criticalCoupling_le_neg_inv_minEigenvalue hE
  have hneg_ge : (128 / 61 : ℝ) ≤
      -((ecologicalNullGraph.isSymm_adjMatrix (α := ℝ)).minEigenvalue) := by
    linarith
  have hinv_le :
      -((ecologicalNullGraph.isSymm_adjMatrix (α := ℝ)).minEigenvalue)⁻¹ ≤ 61 / 128 := by
    rw [← inv_neg]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 128 / 61) hneg_ge).trans_eq (by norm_num)
  linarith

end Witnesses

end Papers.arxiv_2603_17584
