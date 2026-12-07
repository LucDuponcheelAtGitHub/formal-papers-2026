

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Zhu, Robert W. Heath Jr., Aritra
   Mitra, "High-Probability Convergence of SGD via Batched Updates", arXiv:2609.12765,
   https://arxiv.org/abs/2609.12765. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.NormSubgaussianVector.SumConcentration
public import Papers.arxiv_2609_12765.Descent

/-!
# High-Probability Convergence of `Batched SGD`

High-probability variance reduction for averages of independent zero-mean norm-sub-Gaussian
vectors, batch-noise definition and simultaneous high-probability norm-squared concentration,
one-step-recurrence horizon bound, and final high-probability convergence rates for `Batched SGD`
in both the strongly convex and smooth non-convex regimes from Feng Zhu, Robert W. Heath Jr.,
and Aritra Mitra, *High-Probability Convergence of SGD via Batched Updates* (`arXiv:2609.12765v1`,
`main_v4.tex`).

## Main declarations

* **Variance reduction for norm-sub-Gaussian averages**:
  `Optimization.variance_reduced_normSubgaussian`.
* **`Batched SGD` batch noise and measurability**: `Optimization.batchedSgdNoise`,
  `Optimization.batchedSgdNoise_def`, `Optimization.batchedSgdNoise_zero`,
  `Optimization.batchedSgdNoise_eq_avg`, `Optimization.measurable_batchedSgdNoise`.
* **Simultaneous high-probability noise bound**:
  `Optimization.batchedSgd_noise_sq_norm_high_prob`.
* **Strongly convex and non-convex convergence rates**:
  `Optimization.batchedSgd_stronglyConvex_horizon_bound`,
  `Optimization.batchedSgd_stronglyConvex_convergence`,
  `Optimization.batchedSgd_nonconvex_convergence`.

## Source correspondence

From `main_v4.tex` (`arXiv:2609.12765v1`):

* Lemma 4 / Eq. (17) (`main_v4.tex:473–478`):
  `Optimization.variance_reduced_normSubgaussian`.
* Lemma 5 / Eq. (18) (`main_v4.tex:481–488`):
  `Optimization.batchedSgdNoise`, `Optimization.batchedSgdNoise_def`,
  `Optimization.batchedSgdNoise_zero`, `Optimization.batchedSgdNoise_eq_avg`,
  `Optimization.measurable_batchedSgdNoise`, `Optimization.batchedSgd_noise_sq_norm_high_prob`.
* Lemma 3 / Eq. (15) (`main_v4.tex:436–442`):
  `Optimization.batchedSgd_stronglyConvex_horizon_bound`.
* Theorem 1 / Eq. (16) (`main_v4.tex:452–460`):
  `Optimization.batchedSgd_stronglyConvex_convergence`.
* Theorem 2 / Eq. (26) (`main_v4.tex:552–568`):
  `Optimization.batchedSgd_nonconvex_convergence`.

## Formalization notes

* Theorem 2 (`arXiv:2609.12765v1`, `main_v4.tex:552–568`): statement discrepancy in the step-size
  hypothesis. The theorem statement writes `α ≤ 1 / (2 * L)` for `K = √T`, whereas line 563 of
  the proof explicitly selects `α = 1 / (2 * L)` to replace `4 * r^{(0)} / (α * K)` by
  `8 * L * r^{(0)} / K` (see `Optimization.not_batchedSgd_nonconvex_le_stepsize` in
  `Papers/arxiv_2609_12765/Errata.lean`). `Optimization.batchedSgd_nonconvex_convergence`
  formalizes the repaired theorem under `α = 1 / (2 * L)`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2609_12765.Optimization

/-! ### Variance reduction for norm-sub-Gaussian random vectors -/

section VarianceReduction

/-- Variance-reduced empirical-average concentration for mutually independent, a.e. strongly
measurable, zero-mean `σ`-norm-sub-Gaussian random vectors in `EuclideanSpace ℝ (Fin d)`: for
`1 ≤ d`, `1 ≤ n`, and `δ ∈ (0, 1)`, the empirical average norm is at most
`c * √((σ ^ 2 / n) * log (2 * d / δ))` with probability at least `1 - δ` for `c = 12`. -/
theorem variance_reduced_normSubgaussian :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} {d n : ℕ} [MeasurableSpace Ω] {P : Measure Ω}
        {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {σ δ : ℝ},
        iIndepFun X P → (∀ i, AEStronglyMeasurable (X i) P) →
        (∀ i, ∫ ω, X i ω ∂P = 0) → (∀ i, HasNormSubgaussian (X i) σ P) →
        1 ≤ d → 1 ≤ n → 0 < δ → δ < 1 →
        1 - δ ≤ P.real {ω | ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖ ≤
          c * Real.sqrt ((σ ^ 2 / (n : ℝ)) * Real.log (2 * (d : ℝ) / δ))} := by
  refine ⟨12, by norm_num, ?_⟩
  intro Ω d n _ P X σ δ h_indep h_meas h_mean h_nsg hd hn hδ0 hδ1
  have hs : 1 ≤ #(Finset.univ : Finset (Fin n)) := by simpa using hn
  have hconc := h_indep.measureReal_norm_avg_le_euclidean_of_hasNormSubgaussian
    (s := Finset.univ) (fun i _ ↦ h_meas i) (fun i _ ↦ h_mean i) (fun i _ ↦ h_nsg i)
    hd hs hδ0 hδ1
  simpa using hconc

end VarianceReduction

/-! ### Batch gradient noise and measurability -/

section NoiseDefinitions

/-- Batch gradient noise of `Batched SGD` at batch index `k`:
`n_k = batchedRefinedGrad g ξ H (x^{(k)}) k ω - gradF (x^{(k)})`. -/
@[expose] def batchedSgdNoise {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (gradF : E → E) (g : E → Ξ → E) (ξ : ℕ → Ω → Ξ)
    (α : ℝ) (H : ℕ) (x₀ : E) (k : ℕ) (ω : Ω) : E :=
  batchedRefinedGrad g ξ H (batchedSgdIter g ξ α H x₀ k ω) k ω -
    gradF (batchedSgdIter g ξ α H x₀ k ω)

/-- Defining formula for `Optimization.batchedSgdNoise`. -/
theorem batchedSgdNoise_def {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (gradF : E → E) (g : E → Ξ → E) (ξ : ℕ → Ω → Ξ)
    (α : ℝ) (H : ℕ) (x₀ : E) (k : ℕ) (ω : Ω) :
    batchedSgdNoise gradF g ξ α H x₀ k ω =
      batchedRefinedGrad g ξ H (batchedSgdIter g ξ α H x₀ k ω) k ω -
        gradF (batchedSgdIter g ξ α H x₀ k ω) := rfl

/-- Initial batch gradient noise `batchedSgdNoise gradF g ξ α H x₀ 0 ω` reduces to
`batchedRefinedGrad g ξ H x₀ 0 ω - gradF x₀`. -/
@[simp, grind =]
theorem batchedSgdNoise_zero {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (gradF : E → E) (g : E → Ξ → E) (ξ : ℕ → Ω → Ξ)
    (α : ℝ) (H : ℕ) (x₀ : E) (ω : Ω) :
    batchedSgdNoise gradF g ξ α H x₀ 0 ω = batchedRefinedGrad g ξ H x₀ 0 ω - gradF x₀ := by
  simp [batchedSgdNoise_def]

/-- When `1 ≤ H`, `batchedSgdNoise` equals the empirical average of the sample gradient noises
`g (x^{(k)}) (ξ (k * H + ℓ) ω) - gradF (x^{(k)})` over `ℓ : Fin H`. -/
theorem batchedSgdNoise_eq_avg {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (gradF : E → E) (g : E → Ξ → E) (ξ : ℕ → Ω → Ξ)
    (α : ℝ) {H : ℕ} (hH : 1 ≤ H) (x₀ : E) (k : ℕ) (ω : Ω) :
    batchedSgdNoise gradF g ξ α H x₀ k ω =
      (H : ℝ)⁻¹ • ∑ ℓ : Fin H,
        (g (batchedSgdIter g ξ α H x₀ k ω) (ξ (k * H + ℓ) ω) -
          gradF (batchedSgdIter g ξ α H x₀ k ω)) := by
  have hH0 : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [batchedSgdNoise_def, batchedRefinedGrad_def, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ H, smul_smul,
    inv_mul_cancel₀ hH0, one_smul]

/-- Measurability of `batchedSgdNoise gradF g ξ α H x₀ k` when `gradF`, `Function.uncurry g`, and
every `ξ t` are measurable. -/
theorem measurable_batchedSgdNoise {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] [MeasurableSpace Ξ] [MeasurableSpace Ω]
    [MeasurableAdd₂ E] [MeasurableSub₂ E] [MeasurableConstSMul ℝ E]
    {gradF : E → E} {g : E → Ξ → E} {ξ : ℕ → Ω → Ξ} (α : ℝ) (H : ℕ) (x₀ : E)
    (hgradF : Measurable gradF) (hg : Measurable (Function.uncurry g))
    (hξ : ∀ t, Measurable (ξ t)) (k : ℕ) :
    Measurable (batchedSgdNoise gradF g ξ α H x₀ k) := by
  have hxk : Measurable (batchedSgdIter g ξ α H x₀ k) :=
    measurable_batchedSgdIter α H x₀ hg hξ k
  have hsum : Measurable fun ω ↦
      ∑ ℓ : Fin H, g (batchedSgdIter g ξ α H x₀ k ω) (ξ (k * H + ℓ) ω) :=
    Finset.measurable_sum Finset.univ fun ℓ _ ↦ hg.comp (hxk.prodMk (hξ (k * H + ℓ)))
  have hfn : batchedSgdNoise gradF g ξ α H x₀ k = fun ω ↦
      (H : ℝ)⁻¹ • ∑ ℓ : Fin H, g (batchedSgdIter g ξ α H x₀ k ω) (ξ (k * H + ℓ) ω) -
        gradF (batchedSgdIter g ξ α H x₀ k ω) := by
    ext ω
    rw [batchedSgdNoise_def, batchedRefinedGrad_def]
  rw [hfn]
  exact (hsum.const_smul (H : ℝ)⁻¹).sub (hgradF.comp hxk)

end NoiseDefinitions

/-! ### High-probability noise concentration and convergence rates -/

section HighProbabilityBounds

private lemma batchedSgd_noise_single_tail
    {Ξ Ω : Type*} {d H : ℕ} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Ω → Ξ} {σ δ' α c : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hH : 1 ≤ H) (hgradF : Measurable gradF)
    (hg : Measurable (Function.uncurry g)) (hξ_meas : ∀ t, Measurable (ξ t))
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ t, IdentDistrib (ξ t) (ξ 0) P P)
    (hunbiased : ∀ x, ∫ ω, g x (ξ 0 ω) ∂P = gradF x)
    (hnsg : ∀ x, HasNormSubgaussian (fun ω ↦ g x (ξ 0 ω) - gradF x) σ P)
    (hvr : ∀ {X : Fin H → Ω → EuclideanSpace ℝ (Fin d)},
      iIndepFun X P → (∀ i, AEStronglyMeasurable (X i) P) →
      (∀ i, ∫ ω, X i ω ∂P = 0) → (∀ i, HasNormSubgaussian (X i) σ P) →
      1 - δ' ≤ P.real {ω | ‖(H : ℝ)⁻¹ • ∑ i : Fin H, X i ω‖ ≤
        c * Real.sqrt ((σ ^ 2 / (H : ℝ)) * Real.log (2 * (d : ℝ) / δ'))})
    (k : ℕ) :
    P.real {ω | c * Real.sqrt ((σ ^ 2 / (H : ℝ)) * Real.log (2 * (d : ℝ) / δ')) <
      ‖batchedSgdNoise gradF g ξ α H x₀ k ω‖} ≤ δ' := by
  let S : Finset ℕ := Finset.range (k * H)
  let Tset : Finset ℕ := Finset.Ico (k * H) (k * H + H)
  have hST : Disjoint S Tset := by
    rw [Finset.disjoint_left]
    intro i hiS hiT
    simp only [S, Finset.mem_range] at hiS
    simp only [Tset, Finset.mem_Ico] at hiT
    omega
  let U : Ω → (Fin (k * H) → Ξ) := fun ω i ↦ ξ i.1 ω
  let V : Ω → (Fin H → Ξ) := fun ω ℓ ↦ ξ (k * H + ℓ.1) ω
  have hU_meas : Measurable U := measurable_pi_iff.mpr fun i ↦ hξ_meas i.1
  have hV_meas : Measurable V := measurable_pi_iff.mpr fun ℓ ↦ hξ_meas (k * H + ℓ.1)
  have hUV : IndepFun U V P := by
    let φ : (↥S → Ξ) → (Fin (k * H) → Ξ) := fun u i ↦ u ⟨i.1, Finset.mem_range.mpr i.2⟩
    let ψ : (↥Tset → Ξ) → (Fin H → Ξ) := fun v ℓ ↦
      v ⟨k * H + ℓ.1, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ℓ.2 _⟩⟩
    have hφ : Measurable φ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
    have hψ : Measurable ψ := measurable_pi_iff.mpr fun ℓ ↦ measurable_pi_apply _
    exact (hξ_indep.indepFun_finset S Tset hST hξ_meas).comp hφ hψ
  let R : ℝ := c * Real.sqrt ((σ ^ 2 / (H : ℝ)) * Real.log (2 * (d : ℝ) / δ'))
  let errMap : (Fin (k * H) → Ξ) × (Fin H → Ξ) → ℝ := fun p ↦
    ‖(H : ℝ)⁻¹ • ∑ ℓ : Fin H,
      (g (batchedSgdTraj g α H x₀ k p.1) (p.2 ℓ) -
        gradF (batchedSgdTraj g α H x₀ k p.1))‖
  have herr_meas : Measurable errMap := by
    have htraj : Measurable fun p : (Fin (k * H) → Ξ) × (Fin H → Ξ) ↦
        batchedSgdTraj g α H x₀ k p.1 :=
      (measurable_batchedSgdTraj α H x₀ hg k).comp measurable_fst
    have hsum : Measurable fun p : (Fin (k * H) → Ξ) × (Fin H → Ξ) ↦
        ∑ ℓ : Fin H,
          (g (batchedSgdTraj g α H x₀ k p.1) (p.2 ℓ) -
            gradF (batchedSgdTraj g α H x₀ k p.1)) :=
      Finset.measurable_sum Finset.univ fun ℓ _ ↦
        (hg.comp (htraj.prodMk ((measurable_pi_apply ℓ).comp measurable_snd))).sub
          (hgradF.comp htraj)
    exact continuous_norm.measurable.comp (hsum.const_smul (H : ℝ)⁻¹)
  let E : Set ((Fin (k * H) → Ξ) × (Fin H → Ξ)) := {p | R < errMap p}
  have hE_meas : MeasurableSet E := measurableSet_Ioi.preimage herr_meas
  have h_slice : ∀ a : Fin (k * H) → Ξ, P.real {ω | (a, V ω) ∈ E} ≤ δ' := by
    intro a
    let x : EuclideanSpace ℝ (Fin d) := batchedSgdTraj g α H x₀ k a
    let Z : Fin H → Ω → EuclideanSpace ℝ (Fin d) := fun ℓ ω ↦ g x (ξ (k * H + ℓ.1) ω) - gradF x
    have hf_inj : Function.Injective (fun ℓ : Fin H ↦ k * H + ℓ.1) := by
      intro ℓ₁ ℓ₂ h
      exact Fin.ext (add_left_cancel h)
    have hg_x : Measurable fun z : Ξ ↦ g x z - gradF x :=
      (hg.comp (measurable_const.prodMk measurable_id)).sub_const (gradF x)
    have hZ_indep : iIndepFun Z P :=
      (hξ_indep.precomp hf_inj).comp (fun _ z ↦ g x z - gradF x) (fun _ ↦ hg_x)
    have hZ_meas : ∀ ℓ, Measurable (Z ℓ) := fun ℓ ↦ hg_x.comp (hξ_meas (k * H + ℓ.1))
    have hZ_aem : ∀ ℓ, AEStronglyMeasurable (Z ℓ) P := fun ℓ ↦ (hZ_meas ℓ).aestronglyMeasurable
    have hZ0_meas : AEStronglyMeasurable (fun ω ↦ g x (ξ 0 ω) - gradF x) P :=
      (hg_x.comp (hξ_meas 0)).aestronglyMeasurable
    have hZ0_int : Integrable (fun ω ↦ g x (ξ 0 ω) - gradF x) P :=
      (hnsg x).integrable hZ0_meas
    have hg0_int : Integrable (fun ω ↦ g x (ξ 0 ω)) P :=
      (hZ0_int.add (integrable_const (gradF x))).congr
        (Eventually.of_forall fun ω ↦ sub_add_cancel _ _)
    have hZ_id : ∀ ℓ, IdentDistrib (Z ℓ) (fun ω ↦ g x (ξ 0 ω) - gradF x) P P := fun ℓ ↦
      (hξ_id (k * H + ℓ.1)).comp hg_x
    have hZ_mean : ∀ ℓ, ∫ ω, Z ℓ ω ∂P = 0 := fun ℓ ↦ by
      rw [(hZ_id ℓ).integral_eq,
        integral_sub hg0_int (integrable_const (gradF x)), hunbiased x,
        integral_const, probReal_univ, one_smul, sub_self]
    have hZ_nsg : ∀ ℓ, HasNormSubgaussian (Z ℓ) σ P := fun ℓ ↦
      (hnsg x).identDistrib (hZ_id ℓ).symm
    have hgood := hvr hZ_indep hZ_aem hZ_mean hZ_nsg
    let A : Set Ω := {ω | ‖(H : ℝ)⁻¹ • ∑ ℓ : Fin H, Z ℓ ω‖ ≤ R}
    have hA_meas : MeasurableSet A := by
      have havg_meas : Measurable fun ω ↦ ‖(H : ℝ)⁻¹ • ∑ ℓ : Fin H, Z ℓ ω‖ :=
        continuous_norm.measurable.comp
          ((Finset.measurable_sum Finset.univ fun ℓ _ ↦ hZ_meas ℓ).const_smul (H : ℝ)⁻¹)
      exact measurableSet_Iic.preimage havg_meas
    have hslice_eq : {ω | (a, V ω) ∈ E} = Aᶜ := by
      ext ω
      simp [E, A, errMap, x, Z, V]
    rw [hslice_eq, probReal_compl_eq_one_sub hA_meas]
    linarith
  have hpair := hUV.measureReal_pair_mem_le hU_meas hV_meas hE_meas h_slice
  have heq : {ω | R < ‖batchedSgdNoise gradF g ξ α H x₀ k ω‖} =
      {ω | (U ω, V ω) ∈ E} := by
    ext ω
    simp only [Set.mem_ofPred_eq, E, errMap, U, V]
    rw [batchedSgdNoise_eq_avg gradF g ξ α hH x₀ k ω, batchedSgdIter_eq_traj]
  rw [heq]
  exact hpair

/-- Simultaneous high-probability bound on `‖batchedSgdNoise gradF g ξ α H x₀ k ω‖ ^ 2` across
all batches `k < K` in `Batched SGD`. -/
theorem batchedSgd_noise_sq_norm_high_prob :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ξ Ω : Type*} {d T K H : ℕ} [MeasurableSpace Ξ] [MeasurableSpace Ω]
        {P : Measure Ω} [IsProbabilityMeasure P]
        {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        {g : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
        {ξ : ℕ → Ω → Ξ} {σ δ α : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)},
        1 ≤ d → 1 ≤ K → 1 ≤ H → T = K * H →
        Measurable gradF → Measurable (Function.uncurry g) → (∀ t, Measurable (ξ t)) →
        iIndepFun ξ P → (∀ t, IdentDistrib (ξ t) (ξ 0) P P) →
        (∀ x, ∫ ω, g x (ξ 0 ω) ∂P = gradF x) →
        (∀ x, HasNormSubgaussian (fun ω ↦ g x (ξ 0 ω) - gradF x) σ P) →
        0 < δ → δ < 1 →
        1 - δ ≤ P.real {ω | ∀ k < K,
          ‖batchedSgdNoise gradF g ξ α H x₀ k ω‖ ^ 2 ≤
            c ^ 2 * σ ^ 2 / (H : ℝ) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ)} := by
  obtain ⟨c, hc, hvr⟩ := variance_reduced_normSubgaussian
  refine ⟨c, hc, ?_⟩
  intro Ξ Ω d T K H _ _ P _ gradF g ξ σ δ α x₀
    hd hK hH hT hgradF hg hξ_meas hξ_indep hξ_id hunbiased hnsg hδ0 hδ1
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKge : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hKT : (K : ℝ) ≤ (T : ℝ) := by
    rw [hT, Nat.cast_mul]
    exact le_mul_of_one_le_right hKpos.le (by exact_mod_cast hH)
  let δ' : ℝ := δ / (K : ℝ)
  have hδ'0 : 0 < δ' := div_pos hδ0 hKpos
  have hδ'1 : δ' < 1 := (div_le_self hδ0.le hKge).trans_lt hδ1
  let R : ℝ := c * Real.sqrt ((σ ^ 2 / (H : ℝ)) * Real.log (2 * (d : ℝ) / δ'))
  let R_T : ℝ := c ^ 2 * σ ^ 2 / (H : ℝ) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ)
  have hlog_le : Real.log (2 * (d : ℝ) / δ') ≤ Real.log (2 * (d : ℝ) * (T : ℝ) / δ) := by
    refine Real.log_le_log (by positivity) ?_
    have harg : 2 * (d : ℝ) / δ' = 2 * (d : ℝ) * (K : ℝ) / δ := by
      dsimp only [δ']
      field_simp
    rw [harg]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hKT (by positivity)) hδ0.le
  have hlog_nonneg : 0 ≤ Real.log (2 * (d : ℝ) / δ') := by
    refine Real.log_nonneg ?_
    rw [one_le_div hδ'0]
    nlinarith
  have hR_sq_le : R ^ 2 ≤ R_T := by
    dsimp only [R, R_T]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hcoeff_nn : 0 ≤ c ^ 2 * σ ^ 2 / (H : ℝ) := by positivity
    calc c ^ 2 * (σ ^ 2 / (H : ℝ) * Real.log (2 * (d : ℝ) / δ'))
        = (c ^ 2 * σ ^ 2 / (H : ℝ)) * Real.log (2 * (d : ℝ) / δ') := by ring
      _ ≤ (c ^ 2 * σ ^ 2 / (H : ℝ)) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ) :=
          mul_le_mul_of_nonneg_left hlog_le hcoeff_nn
  have hk_tail : ∀ k < K,
      P.real {ω | R_T < ‖batchedSgdNoise gradF g ξ α H x₀ k ω‖ ^ 2} ≤ δ' := by
    intro k _
    have hsub : {ω | R_T < ‖batchedSgdNoise gradF g ξ α H x₀ k ω‖ ^ 2} ⊆
        {ω | R < ‖batchedSgdNoise gradF g ξ α H x₀ k ω‖} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hsq : R ^ 2 < ‖batchedSgdNoise gradF g ξ α H x₀ k ω‖ ^ 2 := hR_sq_le.trans_lt hω
      nlinarith [norm_nonneg (batchedSgdNoise gradF g ξ α H x₀ k ω)]
    have hsingle := batchedSgd_noise_single_tail (α := α) (x₀ := x₀) hH hgradF hg
      hξ_meas hξ_indep hξ_id hunbiased hnsg
      (fun h_ind h_m h_mn h_ns ↦ hvr h_ind h_m h_mn h_ns hd hH hδ'0 hδ'1) k
    exact (measureReal_mono hsub).trans hsingle
  let G : Set Ω := {ω | ∀ k < K, ‖batchedSgdNoise gradF g ξ α H x₀ k ω‖ ^ 2 ≤ R_T}
  have hGc_eq : Gᶜ =
      ⋃ k ∈ Finset.range K, {ω | R_T < ‖batchedSgdNoise gradF g ξ α H x₀ k ω‖ ^ 2} := by
    ext ω
    simp [G]
  have hGc_le : P.real Gᶜ ≤ δ := by
    rw [hGc_eq]
    calc P.real (⋃ k ∈ Finset.range K,
            {ω | R_T < ‖batchedSgdNoise gradF g ξ α H x₀ k ω‖ ^ 2})
        ≤ ∑ k ∈ Finset.range K,
            P.real {ω | R_T < ‖batchedSgdNoise gradF g ξ α H x₀ k ω‖ ^ 2} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.range K, δ' :=
          Finset.sum_le_sum fun k hk ↦ hk_tail k (Finset.mem_range.mp hk)
      _ = (K : ℝ) * δ' := by simp [nsmul_eq_mul]
      _ = δ := by dsimp only [δ']; field_simp [hKpos.ne']
  have huniv : (1 : ℝ) ≤ P.real G + P.real Gᶜ := by
    calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
      _ = P.real (G ∪ Gᶜ) := by rw [Set.union_compl_self]
      _ ≤ P.real G + P.real Gᶜ := measureReal_union_le G Gᶜ
  linarith

private lemma nontrivial_euclideanSpace_of_one_le {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  refine ⟨⟨e, 0, fun h ↦ ?_⟩⟩
  have h0 := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ (x : Fin d → ℝ)) h) ⟨0, hd⟩
  simp [e] at h0

private lemma log_two_mul_div_nonneg {d T : ℕ} {δ : ℝ}
    (hd : 1 ≤ d) (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 ≤ Real.log (2 * (d : ℝ) * (T : ℝ) / δ) := by
  refine Real.log_nonneg ?_
  rw [one_le_div hδ0]
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hT_ge : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  nlinarith

/-- High-probability last-iterate suboptimality bound for `Batched SGD` on strongly convex,
`L`-smooth objectives after `K` batches of size `H` (`T = K * H`) with `0 ≤ α ≤ 1 / (2 * L)`. -/
theorem batchedSgd_stronglyConvex_horizon_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ξ Ω : Type*} {d T K H : ℕ} [MeasurableSpace Ξ] [MeasurableSpace Ω]
        {P : Measure Ω} [IsProbabilityMeasure P]
        {f : EuclideanSpace ℝ (Fin d) → ℝ}
        {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        {g : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
        {ξ : ℕ → Ω → Ξ} {L μ σ δ α : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin d)},
        1 ≤ d → 1 ≤ K → 1 ≤ H → T = K * H → 0 < L → 0 < μ →
        TauCeti.HasLipschitzGrad L f gradF → StrongConvexOn Set.univ μ f →
        IsMinOn f Set.univ xStar →
        Measurable (Function.uncurry g) → (∀ t, Measurable (ξ t)) →
        iIndepFun ξ P → (∀ t, IdentDistrib (ξ t) (ξ 0) P P) →
        (∀ x, ∫ ω, g x (ξ 0 ω) ∂P = gradF x) →
        (∀ x, HasNormSubgaussian (fun ω ↦ g x (ξ 0 ω) - gradF x) σ P) →
        0 < δ → δ < 1 → 0 ≤ α → α ≤ 1 / (2 * L) →
        1 - δ ≤ P.real {ω | f (batchedSgdIter g ξ α H x₀ K ω) - f xStar ≤
          (1 - α * μ / 2) ^ K * (f x₀ - f xStar) +
            4 * c ^ 2 * σ ^ 2 / (μ * (H : ℝ)) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ)} := by
  obtain ⟨c, hc, hnoise_prob⟩ := batchedSgd_noise_sq_norm_high_prob
  refine ⟨c, hc, ?_⟩
  intro Ξ Ω d T K H _ _ P _ f gradF g ξ L μ σ δ α x₀ xStar
    hd hK hH hT hL hμ hsmooth hconv hmin hg hξ_meas hξ_indep hξ_id hunbiased hnsg
    hδ0 hδ1 hα0 hαL
  have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  have hμL : μ ≤ L := hconv.le_of_hasLipschitzGrad hsmooth
  have hgradF : Measurable gradF := hsmooth.continuous_grad.measurable
  have hPL : TauCeti.IsPolyakLojasiewicz μ (f xStar) f gradF :=
    isPolyakLojasiewicz_of_strongConvexOn hμ hconv hsmooth.hasFDerivAt hmin
  have hαL_mul : α * L ≤ 1 / 2 := by
    calc α * L ≤ (1 / (2 * L)) * L := mul_le_mul_of_nonneg_right hαL hL.le
      _ = 1 / 2 := by field_simp [hL.ne']
  have hαμ_mul : α * μ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hμL hα0).trans hαL_mul
  have hT_ge : 1 ≤ T := by
    rw [hT]
    exact Nat.mul_pos (by omega) (by omega)
  let B : ℝ := c ^ 2 * σ ^ 2 / (H : ℝ) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ)
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (by positivity) (log_two_mul_div_nonneg hd hT_ge hδ0 hδ1)
  have hp := hnoise_prob (α := α) (x₀ := x₀) hd hK hH hT hgradF hg hξ_meas hξ_indep hξ_id
    hunbiased hnsg hδ0 hδ1
  refine hp.trans (measureReal_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  let r : ℕ → ℝ := fun k ↦ f (batchedSgdIter g ξ α H x₀ k ω) - f xStar
  have hrec : ∀ k < K, r (k + 1) ≤ (1 - α * μ / 2) * r k + 2 * α * B := by
    intro k hk
    have hdesc := batchedSgd_one_step_descent hsmooth hα0 hαL_mul g ξ H x₀ k ω xStar
    have hdom := (hPL.2 (batchedSgdIter g ξ α H x₀ k ω)).2
    have hnoise_k : ‖batchedRefinedGrad g ξ H (batchedSgdIter g ξ α H x₀ k ω) k ω -
        gradF (batchedSgdIter g ξ α H x₀ k ω)‖ ^ 2 ≤ B := by
      rw [← batchedSgdNoise_def]
      exact hω k hk
    have h1 : (α * μ / 2) * r k ≤ (α / 4) * ‖gradF (batchedSgdIter g ξ α H x₀ k ω)‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hdom (by positivity : 0 ≤ α / 4)
      linarith
    have h2 : 2 * α * ‖batchedRefinedGrad g ξ H (batchedSgdIter g ξ α H x₀ k ω) k ω -
        gradF (batchedSgdIter g ξ α H x₀ k ω)‖ ^ 2 ≤ 2 * α * B :=
      mul_le_mul_of_nonneg_left hnoise_k (by positivity)
    dsimp only [r]
    linarith
  have hbound := strongly_convex_inexact_recursion_bound hμ hα0 hαμ_mul hB_nn hrec
  have hr0 : r 0 = f x₀ - f xStar := by simp [r]
  have hB_eq : (4 / μ) * B =
      4 * c ^ 2 * σ ^ 2 / (μ * (H : ℝ)) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ) := by
    dsimp only [B]
    ring
  simpa [r, hr0, hB_eq] using hbound

/-- High-probability last-iterate convergence rate for strongly convex, `L`-smooth `Batched SGD`
with `K = 4 * (L / μ) * log T` batches and step-size `α = 1 / (2 * L)`. -/
theorem batchedSgd_stronglyConvex_convergence :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ξ Ω : Type*} {d T K H : ℕ} [MeasurableSpace Ξ] [MeasurableSpace Ω]
        {P : Measure Ω} [IsProbabilityMeasure P]
        {f : EuclideanSpace ℝ (Fin d) → ℝ}
        {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        {g : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
        {ξ : ℕ → Ω → Ξ} {L μ σ δ α : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin d)},
        1 ≤ d → 1 ≤ K → 1 ≤ H → T = K * H →
        (K : ℝ) = 4 * (L / μ) * Real.log (T : ℝ) →
        0 < L → 0 < μ →
        TauCeti.HasLipschitzGrad L f gradF → StrongConvexOn Set.univ μ f →
        IsMinOn f Set.univ xStar →
        Measurable (Function.uncurry g) → (∀ t, Measurable (ξ t)) →
        iIndepFun ξ P → (∀ t, IdentDistrib (ξ t) (ξ 0) P P) →
        (∀ x, ∫ ω, g x (ξ 0 ω) ∂P = gradF x) →
        (∀ x, HasNormSubgaussian (fun ω ↦ g x (ξ 0 ω) - gradF x) σ P) →
        0 < δ → δ < 1 → α = 1 / (2 * L) →
        1 - δ ≤ P.real {ω | f (batchedSgdIter g ξ α H x₀ K ω) - f xStar ≤
          (f x₀ - f xStar) / (T : ℝ) +
            16 * c ^ 2 * (L / μ) * σ ^ 2 / (μ * (T : ℝ)) *
              Real.log (T : ℝ) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ)} := by
  obtain ⟨c, hc, hhor⟩ := batchedSgd_stronglyConvex_horizon_bound
  refine ⟨c, hc, ?_⟩
  intro Ξ Ω d T K H _ _ P _ f gradF g ξ L μ σ δ α x₀ xStar
    hd hK hH hT hKT hL hμ hsmooth hconv hmin hg hξ_meas hξ_indep hξ_id hunbiased hnsg
    hδ0 hδ1 hα
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hαL : α ≤ 1 / (2 * L) := by rw [hα]
  have hp := hhor (x₀ := x₀) hd hK hH hT hL hμ hsmooth hconv hmin hg hξ_meas hξ_indep hξ_id
    hunbiased hnsg hδ0 hδ1 hα0 hαL
  have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  have hμL : μ ≤ L := hconv.le_of_hasLipschitzGrad hsmooth
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTpos : (0 : ℝ) < (T : ℝ) := by
    rw [hT]
    exact Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hrho_nn : 0 ≤ 1 - α * μ / 2 := by
    have hmul : α * μ ≤ 1 / 2 := by
      rw [hα]
      calc 1 / (2 * L) * μ ≤ 1 / (2 * L) * L := mul_le_mul_of_nonneg_left hμL (by positivity)
        _ = 1 / 2 := by field_simp [hL.ne']
    linarith
  have hexp_K : (1 - α * μ / 2) ^ K ≤ 1 / (T : ℝ) := by
    have hexp1 : 1 - α * μ / 2 ≤ Real.exp (-(α * μ / 2)) := by
      linarith [Real.add_one_le_exp (-(α * μ / 2))]
    have hexp_pow : (1 - α * μ / 2) ^ K ≤ Real.exp (-(α * μ / 2) * (K : ℝ)) := by
      calc (1 - α * μ / 2) ^ K
          ≤ (Real.exp (-(α * μ / 2))) ^ K := pow_le_pow_left₀ hrho_nn hexp1 K
        _ = Real.exp (-(α * μ / 2) * (K : ℝ)) := by rw [← Real.exp_nat_mul, mul_comm]
    have harg : -(α * μ / 2) * (K : ℝ) = -Real.log (T : ℝ) := by
      rw [hα, hKT]
      have hL0 : L ≠ 0 := hL.ne'
      have hμ0 : μ ≠ 0 := hμ.ne'
      field_simp
      ring
    rw [harg, Real.exp_neg, Real.exp_log hTpos, ← one_div] at hexp_pow
    exact hexp_pow
  have hr0_nn : 0 ≤ f x₀ - f xStar := sub_nonneg.mpr (hmin (mem_univ x₀))
  have hterm1 : (1 - α * μ / 2) ^ K * (f x₀ - f xStar) ≤ (f x₀ - f xStar) / (T : ℝ) := by
    calc (1 - α * μ / 2) ^ K * (f x₀ - f xStar)
        ≤ (1 / (T : ℝ)) * (f x₀ - f xStar) := mul_le_mul_of_nonneg_right hexp_K hr0_nn
      _ = (f x₀ - f xStar) / (T : ℝ) := by ring
  have hterm2 :
      4 * c ^ 2 * σ ^ 2 / (μ * (H : ℝ)) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ) =
        16 * c ^ 2 * (L / μ) * σ ^ 2 / (μ * (T : ℝ)) *
          Real.log (T : ℝ) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ) := by
    have hTH : (T : ℝ) = (K : ℝ) * (H : ℝ) := by exact_mod_cast hT
    have hH0 : (H : ℝ) ≠ 0 := hHpos.ne'
    have hT0 : (T : ℝ) ≠ 0 := hTpos.ne'
    have hμ0 : μ ≠ 0 := hμ.ne'
    have hHK : (H : ℝ)⁻¹ = (K : ℝ) / (T : ℝ) := by
      rw [hTH]
      field_simp [hKpos.ne']
    calc 4 * c ^ 2 * σ ^ 2 / (μ * (H : ℝ)) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ)
        = 4 * c ^ 2 * σ ^ 2 / μ * (H : ℝ)⁻¹ * Real.log (2 * (d : ℝ) * (T : ℝ) / δ) := by ring
      _ = 4 * c ^ 2 * σ ^ 2 / μ * ((4 * (L / μ) * Real.log (T : ℝ)) / (T : ℝ)) *
            Real.log (2 * (d : ℝ) * (T : ℝ) / δ) := by rw [hHK, hKT]
      _ = 16 * c ^ 2 * (L / μ) * σ ^ 2 / (μ * (T : ℝ)) *
            Real.log (T : ℝ) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ) := by
          field_simp
          ring
  refine hp.trans (measureReal_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith

/-- High-probability average squared gradient norm convergence rate for `Batched SGD` on smooth
non-convex objectives with `K = √T` and step-size `α = 1 / (2 * L)`. -/
theorem batchedSgd_nonconvex_convergence :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ξ Ω : Type*} {d T K H : ℕ} [MeasurableSpace Ξ] [MeasurableSpace Ω]
        {P : Measure Ω} [IsProbabilityMeasure P]
        {f : EuclideanSpace ℝ (Fin d) → ℝ}
        {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        {g : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
        {ξ : ℕ → Ω → Ξ} {L σ δ α : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin d)},
        1 ≤ d → 1 ≤ K → 1 ≤ H → T = K * H → (K : ℝ) = Real.sqrt (T : ℝ) → 0 < L →
        TauCeti.HasLipschitzGrad L f gradF → IsMinOn f Set.univ xStar →
        Measurable (Function.uncurry g) → (∀ t, Measurable (ξ t)) →
        iIndepFun ξ P → (∀ t, IdentDistrib (ξ t) (ξ 0) P P) →
        (∀ x, ∫ ω, g x (ξ 0 ω) ∂P = gradF x) →
        (∀ x, HasNormSubgaussian (fun ω ↦ g x (ξ 0 ω) - gradF x) σ P) →
        0 < δ → δ < 1 → α = 1 / (2 * L) →
        1 - δ ≤ P.real {ω | (K : ℝ)⁻¹ * ∑ k : Fin K, ‖gradF (batchedSgdIter g ξ α H x₀ k ω)‖ ^ 2 ≤
          8 * L * (f x₀ - f xStar) / Real.sqrt (T : ℝ) +
            8 * c ^ 2 * σ ^ 2 / Real.sqrt (T : ℝ) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ)} := by
  obtain ⟨c, hc, hnoise_prob⟩ := batchedSgd_noise_sq_norm_high_prob
  refine ⟨c, hc, ?_⟩
  intro Ξ Ω d T K H _ _ P _ f gradF g ξ L σ δ α x₀ xStar
    hd hK hH hT hKT hL hsmooth hmin hg hξ_meas hξ_indep hξ_id hunbiased hnsg hδ0 hδ1 hα
  have hgradF : Measurable gradF := hsmooth.continuous_grad.measurable
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hα_pos : 0 < α := by rw [hα]; positivity
  have hαL_mul : α * L ≤ 1 / 2 := by
    rw [hα]
    have hL0 : L ≠ 0 := hL.ne'
    field_simp
    norm_num
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_nn : (0 : ℝ) ≤ (T : ℝ) := by positivity
  have hHK : (H : ℝ) = Real.sqrt (T : ℝ) := by
    have hsq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hT_nn
    have hTH : (T : ℝ) = (K : ℝ) * (H : ℝ) := by exact_mod_cast hT
    rw [← hKT, hTH] at hsq
    rw [← hKT]
    exact (mul_left_cancel₀ hKpos.ne' hsq).symm
  let B : ℝ := c ^ 2 * σ ^ 2 / (H : ℝ) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ)
  have hp := hnoise_prob (α := α) (x₀ := x₀) hd hK hH hT hgradF hg hξ_meas hξ_indep hξ_id
    hunbiased hnsg hδ0 hδ1
  refine hp.trans (measureReal_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  let r : ℕ → ℝ := fun k ↦ f (batchedSgdIter g ξ α H x₀ k ω) - f xStar
  let gSq : ℕ → ℝ := fun k ↦ ‖gradF (batchedSgdIter g ξ α H x₀ k ω)‖ ^ 2
  have hrK : 0 ≤ r K := sub_nonneg.mpr (hmin (mem_univ _))
  have hrec : ∀ k < K, r (k + 1) ≤ r k - (α / 4) * gSq k + 2 * α * B := by
    intro k hk
    have hdesc := batchedSgd_one_step_descent hsmooth hα0 hαL_mul g ξ H x₀ k ω xStar
    have hnoise_k : ‖batchedRefinedGrad g ξ H (batchedSgdIter g ξ α H x₀ k ω) k ω -
        gradF (batchedSgdIter g ξ α H x₀ k ω)‖ ^ 2 ≤ B := by
      rw [← batchedSgdNoise_def]
      exact hω k hk
    have h2 : 2 * α * ‖batchedRefinedGrad g ξ H (batchedSgdIter g ξ α H x₀ k ω) k ω -
        gradF (batchedSgdIter g ξ α H x₀ k ω)‖ ^ 2 ≤ 2 * α * B :=
      mul_le_mul_of_nonneg_left hnoise_k (by positivity)
    dsimp only [r, gSq]
    linarith
  have htel := nonconvex_inexact_telescoping_bound hK hα_pos hrK hrec
  have hr0 : r 0 = f x₀ - f xStar := by simp [r]
  have hterm1 : 4 * r 0 / (α * (K : ℝ)) = 8 * L * (f x₀ - f xStar) / Real.sqrt (T : ℝ) := by
    rw [hr0, hα, hKT]
    have hL0 : L ≠ 0 := hL.ne'
    have hsq0 : Real.sqrt (T : ℝ) ≠ 0 := by rw [← hKT]; exact hKpos.ne'
    field_simp
    ring
  have hterm2 : 8 * B =
      8 * c ^ 2 * σ ^ 2 / Real.sqrt (T : ℝ) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ) := by
    dsimp only [B]
    rw [hHK]
    ring
  simpa [gSq, hterm1, hterm2] using htel

end HighProbabilityBounds

end Papers.arxiv_2609_12765.Optimization

end

end
