module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nakamura, "The Privacy Subsidy: Kyle's
   $λ$ under Noise-Perturbed Order-Flow Observation", arXiv:2605.15746 (v5),
   https://arxiv.org/abs/2605.15746. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15746.Welfare
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic

/-!
# Applications to Zero-Knowledge Exchange Designs and Numerical Witnesses

This module formalizes the Penumbra-style batched-swap reduction, canonical product-space
witnesses for shielded AMMs with additive Gaussian privacy noise, and probability-space bridges
for the dimensionless and BTC/USDT numerical appendix evaluations, under standard Lean axioms.

## Main declarations

* Penumbra-style batched swaps: `batchedNoiseFlow`, `IsPenumbraBatchPrimitives`,
  `hasLaw_batchedNoiseFlow`, `penumbra_to_noisyKylePrimitives`,
  `penumbra_existsUnique_linearEquilibrium`, `penumbra_isLinearEquilibrium`, `penumbra_eqLambda`,
  `penumbra_eqBeta`, `penumbra_mmProfit_eq_zero`, `penumbra_informedProfit_eq`, and
  `penumbra_noiseProfit_eq`.
* Canonical Penumbra witness: `canonicalPenumbraMeasure`, `canonicalPenumbraPrimitives`, and
  `canonical_penumbra_witness_four`.
* Shielded-AMM and appendix numerical witnesses: `canonical_shielded_amm_example`,
  `canonical_dimensionless_subsidy_witness`, and `canonical_btc_calibration_witness`.

## Source correspondence

* Section "Application to zero-knowledge exchange designs":
  - Subsection "Primary application: shielded AMMs with DP-style noise":
    `canonical_shielded_amm_example` and `canonical_btc_calibration_witness`.
  - Subsection "Mechanisms outside our framework" (Penumbra-style batched swaps):
    `batchedNoiseFlow`, `IsPenumbraBatchPrimitives`, `hasLaw_batchedNoiseFlow`,
    `penumbra_to_noisyKylePrimitives`, `penumbra_existsUnique_linearEquilibrium`,
    `penumbra_isLinearEquilibrium`, `penumbra_mmProfit_eq_zero`, and `canonicalPenumbraPrimitives`.
* Appendix "Numerical illustration": `canonical_dimensionless_subsidy_witness` and
  `canonical_btc_calibration_witness`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Papers.arxiv_2605_15746

/-! ### 1. Penumbra-Style Batched Swaps -/

section PenumbraBatch

variable {Ω : Type*}

/-- Aggregate noise-trader flow `∑ t, u t` across `τ` pooled orders in a batch. -/
@[expose] def batchedNoiseFlow {τ : ℕ} (u : Fin τ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ t : Fin τ, u t ω

/-- Definitional unfolding of `batchedNoiseFlow`. -/
theorem batchedNoiseFlow_def {τ : ℕ} (u : Fin τ → Ω → ℝ) :
    batchedNoiseFlow u = fun ω ↦ ∑ t : Fin τ, u t ω :=
  rfl

/-- Pointwise evaluation of `batchedNoiseFlow`. -/
@[simp, grind =]
theorem batchedNoiseFlow_apply {τ : ℕ} (u : Fin τ → Ω → ℝ) (ω : Ω) :
    batchedNoiseFlow u ω = ∑ t : Fin τ, u t ω :=
  rfl

/-- Measurability of `batchedNoiseFlow` when each noise draw `u t` is measurable. -/
theorem measurable_batchedNoiseFlow [MeasurableSpace Ω] {τ : ℕ} {u : Fin τ → Ω → ℝ}
    (hu : ∀ t, Measurable (u t)) :
    Measurable (batchedNoiseFlow u) := by
  rw [batchedNoiseFlow_def]
  exact Finset.measurable_sum Finset.univ fun t _ ↦ hu t

/-- With zero privacy noise on the batch aggregate, the noisy signal equals total executed batch
order flow. -/
theorem penumbra_noisySignal_eq_totalOrderFlow (x : Ω → ℝ) {τ : ℕ} (u : Fin τ → Ω → ℝ) :
    noisySignal x (batchedNoiseFlow u) (fun _ ↦ 0) =
      totalOrderFlow x (batchedNoiseFlow u) := by
  ext ω
  simp only [noisySignal_apply, totalOrderFlow_apply, add_zero]

/-- Primitives of a Penumbra-style batched-swap period with `τ` i.i.d. `N(0, σu²)` noise draws
`u : Fin τ → Ω → ℝ` independent of the terminal asset value `v ~ N(p₀, σv²)`. -/
@[expose] def IsPenumbraBatchPrimitives [MeasurableSpace Ω] (P : Measure Ω)
    (v : Ω → ℝ) (τ : ℕ) (u : Fin τ → Ω → ℝ) (p₀ σv σu : ℝ) : Prop :=
  0 < τ ∧ 0 < σv ∧ 0 < σu ∧ Measurable v ∧ (∀ t, Measurable (u t)) ∧
    HasLaw v (gaussianReal p₀ (NNReal.mk (σv ^ 2) (sq_nonneg σv))) P ∧
    (∀ t, HasLaw (u t) (gaussianReal 0 (NNReal.mk (σu ^ 2) (sq_nonneg σu))) P) ∧
    iIndepFun u P ∧ IndepFun (fun ω t ↦ u t ω) v P

/-- Definitional unfolding of `IsPenumbraBatchPrimitives`. -/
theorem isPenumbraBatchPrimitives_def [MeasurableSpace Ω] (P : Measure Ω)
    (v : Ω → ℝ) (τ : ℕ) (u : Fin τ → Ω → ℝ) (p₀ σv σu : ℝ) :
    IsPenumbraBatchPrimitives P v τ u p₀ σv σu ↔
      0 < τ ∧ 0 < σv ∧ 0 < σu ∧ Measurable v ∧ (∀ t, Measurable (u t)) ∧
        HasLaw v (gaussianReal p₀ (NNReal.mk (σv ^ 2) (sq_nonneg σv))) P ∧
        (∀ t, HasLaw (u t) (gaussianReal 0 (NNReal.mk (σu ^ 2) (sq_nonneg σu))) P) ∧
        iIndepFun u P ∧ IndepFun (fun ω t ↦ u t ω) v P :=
  Iff.rfl

namespace IsPenumbraBatchPrimitives

variable [MeasurableSpace Ω] {P : Measure Ω} {v : Ω → ℝ} {τ : ℕ}
  {u : Fin τ → Ω → ℝ} {p₀ σv σu : ℝ}

/-- Strict positivity of the batch size `τ`. -/
theorem tau_pos (h : IsPenumbraBatchPrimitives P v τ u p₀ σv σu) : 0 < τ := h.1

/-- Strict positivity of the asset-value standard deviation `σv`. -/
theorem sigmaV_pos (h : IsPenumbraBatchPrimitives P v τ u p₀ σv σu) : 0 < σv := h.2.1

/-- Strict positivity of the per-order noise-trader standard deviation `σu`. -/
theorem sigmaU_pos (h : IsPenumbraBatchPrimitives P v τ u p₀ σv σu) : 0 < σu := h.2.2.1

/-- Measurability of the terminal asset value `v`. -/
theorem measurable_v (h : IsPenumbraBatchPrimitives P v τ u p₀ σv σu) : Measurable v :=
  h.2.2.2.1

/-- Measurability of each per-order noise draw `u t`. -/
theorem measurable_u (h : IsPenumbraBatchPrimitives P v τ u p₀ σv σu) :
    ∀ t, Measurable (u t) :=
  h.2.2.2.2.1

/-- Law `v ~ N(p₀, σv²)` under `P`. -/
theorem hasLaw_v (h : IsPenumbraBatchPrimitives P v τ u p₀ σv σu) :
    HasLaw v (gaussianReal p₀ (NNReal.mk (σv ^ 2) (sq_nonneg σv))) P :=
  h.2.2.2.2.2.1

/-- Law `u t ~ N(0, σu²)` under `P` for each batch component `t`. -/
theorem hasLaw_u (h : IsPenumbraBatchPrimitives P v τ u p₀ σv σu) :
    ∀ t, HasLaw (u t) (gaussianReal 0 (NNReal.mk (σu ^ 2) (sq_nonneg σu))) P :=
  h.2.2.2.2.2.2.1

/-- Mutual independence of the per-order noise draws `u t` under `P`. -/
theorem iIndepFun_u (h : IsPenumbraBatchPrimitives P v τ u p₀ σv σu) : iIndepFun u P :=
  h.2.2.2.2.2.2.2.1

/-- Independence of the noise vector `u` and terminal value `v` under `P`. -/
theorem indepFun_uv (h : IsPenumbraBatchPrimitives P v τ u p₀ σv σu) :
    IndepFun (fun ω t ↦ u t ω) v P :=
  h.2.2.2.2.2.2.2.2

/-- The ambient measure `P` is a probability measure. -/
theorem isProbabilityMeasure (h : IsPenumbraBatchPrimitives P v τ u p₀ σv σu) :
    IsProbabilityMeasure P :=
  h.hasLaw_v.isProbabilityMeasure

end IsPenumbraBatchPrimitives

section BatchReduction

variable [MeasurableSpace Ω] {P : Measure Ω} {v : Ω → ℝ} {τ : ℕ}
  {u : Fin τ → Ω → ℝ} {p₀ σv σu : ℝ}

/-- The batched aggregate noise `batchedNoiseFlow u` has centered Gaussian law
`N(0, (σu * √τ)²)` under `P`. -/
theorem hasLaw_batchedNoiseFlow (h : IsPenumbraBatchPrimitives P v τ u p₀ σv σu) :
    HasLaw (batchedNoiseFlow u)
      (gaussianReal 0 (NNReal.mk ((σu * √(τ : ℝ)) ^ 2) (sq_nonneg _))) P := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hsubset : ∀ S : Finset (Fin τ),
      HasLaw (fun ω ↦ ∑ t ∈ S, u t ω)
        (gaussianReal 0 (NNReal.mk ((S.card : ℝ) * σu ^ 2) (by positivity))) P := by
    intro S
    induction S using Finset.induction with
    | empty =>
      have h0 : NNReal.mk ((((∅ : Finset (Fin τ)).card : ℝ)) * σu ^ 2) (by positivity) = 0 := by
        ext
        simp
      rw [h0, gaussianReal_zero_var]
      simpa using (hasLaw_dirac_of_ae_eq (P := P) (x := (0 : ℝ)) Filter.EventuallyEq.rfl)
    | @insert t S ht ih =>
      have hind : IndepFun (fun ω ↦ ∑ j ∈ S, u j ω) (u t) P := by
        have hraw := h.iIndepFun_u.indepFun_finsetSum_of_notMem h.measurable_u ht
        convert hraw using 1
        ext ω
        simp [Finset.sum_apply]
      have hadd := hind.hasLaw_fun_add ih (h.hasLaw_u t)
      rw [gaussianReal_conv_gaussianReal, zero_add] at hadd
      have hfun : (fun ω ↦ ∑ j ∈ insert t S, u j ω) = fun ω ↦ (∑ j ∈ S, u j ω) + u t ω := by
        ext ω
        rw [Finset.sum_insert ht, add_comm]
      have hvar : NNReal.mk (((insert t S).card : ℝ) * σu ^ 2) (by positivity) =
          NNReal.mk ((S.card : ℝ) * σu ^ 2) (by positivity) +
            NNReal.mk (σu ^ 2) (sq_nonneg σu) := by
        ext
        push_cast
        rw [Finset.card_insert_of_notMem ht]
        push_cast
        ring
      rw [hfun, hvar]
      exact hadd
  have huniv := hsubset Finset.univ
  have hvar : NNReal.mk ((σu * √(τ : ℝ)) ^ 2) (sq_nonneg _) =
      NNReal.mk (((Finset.univ : Finset (Fin τ)).card : ℝ) * σu ^ 2) (by positivity) := by
    ext
    simp only [NNReal.coe_mk, Finset.card_univ, Fintype.card_fin]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg τ)]
    ring
  rw [batchedNoiseFlow_def, hvar]
  exact huniv

/-- Exact reduction of a Penumbra-style batched-swap period to a no-privacy Kyle model with
rescaled aggregate noise standard deviation `σu * √τ` and `σε = 0`. -/
theorem penumbra_to_noisyKylePrimitives (h : IsPenumbraBatchPrimitives P v τ u p₀ σv σu) :
    IsNoisyKylePrimitives P v (batchedNoiseFlow u) (fun _ ↦ 0) p₀ σv (σu * √(τ : ℝ)) 0 := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hσu_batch : 0 < σu * √(τ : ℝ) :=
    mul_pos h.sigmaU_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 h.tau_pos))
  have hzero_law : HasLaw (fun _ : Ω ↦ (0 : ℝ))
      (gaussianReal 0 (NNReal.mk (0 ^ 2) (sq_nonneg 0))) P := by
    have h0 : NNReal.mk ((0 : ℝ) ^ 2) (sq_nonneg 0) = 0 := by
      ext
      simp
    rw [h0, gaussianReal_zero_var]
    exact hasLaw_dirac_of_ae_eq Filter.EventuallyEq.rfl
  have hsum_meas : Measurable (fun g : Fin τ → ℝ ↦ ∑ t : Fin τ, g t) :=
    Finset.measurable_sum Finset.univ fun t _ ↦ measurable_pi_apply t
  have hind_uv : IndepFun (batchedNoiseFlow u) v P := by
    rw [batchedNoiseFlow_def]
    exact h.indepFun_uv.comp hsum_meas measurable_id
  have hind_eps : IndepFun (fun _ : Ω ↦ (0 : ℝ)) (fun ω ↦ (v ω, batchedNoiseFlow u ω)) P :=
    indepFun_const_left (0 : ℝ) (fun ω ↦ (v ω, batchedNoiseFlow u ω))
  exact ⟨h.sigmaV_pos, hσu_batch, le_rfl, h.measurable_v,
    measurable_batchedNoiseFlow h.measurable_u, measurable_const, h.hasLaw_v,
    hasLaw_batchedNoiseFlow h, hzero_law, hind_uv, hind_eps⟩

/-- Closed-form price-impact parameter `λ` for a Penumbra-style batch of size `τ`. -/
theorem penumbra_eqLambda (σv : ℝ) {σu : ℝ} (hσu : 0 < σu) {τ : ℕ} (hτ : 0 < τ) :
    eqLambda σv (σu * √(τ : ℝ)) 0 = σv / (2 * (σu * √(τ : ℝ))) :=
  eqLambda_zero (mul_pos hσu (Real.sqrt_pos.2 (Nat.cast_pos.2 hτ)))

/-- Closed-form informed-trader intensity `β` for a Penumbra-style batch of size `τ`. -/
theorem penumbra_eqBeta (σv : ℝ) {σu : ℝ} (hσu : 0 < σu) {τ : ℕ} (hτ : 0 < τ) :
    eqBeta σv (σu * √(τ : ℝ)) 0 = σu * √(τ : ℝ) / σv :=
  eqBeta_zero (mul_pos hσu (Real.sqrt_pos.2 (Nat.cast_pos.2 hτ)))

/-- Existence and uniqueness of the linear equilibrium in a Penumbra-style batch period. -/
theorem penumbra_existsUnique_linearEquilibrium
    (h : IsPenumbraBatchPrimitives P v τ u p₀ σv σu) :
    ∃! p : ℝ × ℝ, IsLinearEquilibrium P v (batchedNoiseFlow u) (fun _ ↦ 0) p₀ p.1 p.2 :=
  existsUnique_linearEquilibrium (penumbra_to_noisyKylePrimitives h)

/-- The closed-form pair `(σu * √τ / σv, σv / (2 * (σu * √τ)))` is the unique linear equilibrium
of a Penumbra-style batch period. -/
theorem penumbra_isLinearEquilibrium (h : IsPenumbraBatchPrimitives P v τ u p₀ σv σu) :
    IsLinearEquilibrium P v (batchedNoiseFlow u) (fun _ ↦ 0) p₀
      (σu * √(τ : ℝ) / σv) (σv / (2 * (σu * √(τ : ℝ)))) :=
  isLinearEquilibrium_noPrivacy (penumbra_to_noisyKylePrimitives h) rfl

/-- Zero privacy subsidy in a Penumbra-style batch period: the Bayesian market maker earns
exactly zero expected profit. -/
theorem penumbra_mmProfit_eq_zero (h : IsPenumbraBatchPrimitives P v τ u p₀ σv σu) :
    mmProfit P v
        (linearPrice p₀ (σv / (2 * (σu * √(τ : ℝ))))
          (noisySignal (linearStrategy v p₀ (σu * √(τ : ℝ) / σv))
            (batchedNoiseFlow u) (fun _ ↦ 0)))
        (linearStrategy v p₀ (σu * √(τ : ℝ) / σv)) (batchedNoiseFlow u) = 0 := by
  have hk := penumbra_to_noisyKylePrimitives h
  have hm := mmProfit_eq_equilibrium hk
  rw [penumbra_eqLambda σv h.sigmaU_pos h.tau_pos, penumbra_eqBeta σv h.sigmaU_pos h.tau_pos,
    eqMMProfit_zero] at hm
  exact hm

/-- Informed-trader expected profit in a Penumbra-style batch period equals
`(1 / 2) * σv * (σu * √τ)`. -/
theorem penumbra_informedProfit_eq (h : IsPenumbraBatchPrimitives P v τ u p₀ σv σu) :
    informedProfit P v
        (linearPrice p₀ (σv / (2 * (σu * √(τ : ℝ))))
          (noisySignal (linearStrategy v p₀ (σu * √(τ : ℝ) / σv))
            (batchedNoiseFlow u) (fun _ ↦ 0)))
        (linearStrategy v p₀ (σu * √(τ : ℝ) / σv)) =
      (1 / 2) * σv * (σu * √(τ : ℝ)) := by
  have hk := penumbra_to_noisyKylePrimitives h
  have hi := informedProfit_eq_equilibrium hk
  rw [penumbra_eqLambda σv h.sigmaU_pos h.tau_pos, penumbra_eqBeta σv h.sigmaU_pos h.tau_pos,
    eqInformedProfit_zero hk.sigmaU_pos] at hi
  exact hi

/-- Noise-trader aggregate expected P&L in a Penumbra-style batch period equals
`-(σv * (σu * √τ)) / 2`. -/
theorem penumbra_noiseProfit_eq (h : IsPenumbraBatchPrimitives P v τ u p₀ σv σu) :
    noiseProfit P v
        (linearPrice p₀ (σv / (2 * (σu * √(τ : ℝ))))
          (noisySignal (linearStrategy v p₀ (σu * √(τ : ℝ) / σv))
            (batchedNoiseFlow u) (fun _ ↦ 0)))
        (batchedNoiseFlow u) =
      -(σv * (σu * √(τ : ℝ))) / 2 := by
  have hk := penumbra_to_noisyKylePrimitives h
  have hn := noiseProfit_eq_equilibrium hk
  rw [penumbra_eqLambda σv h.sigmaU_pos h.tau_pos, penumbra_eqBeta σv h.sigmaU_pos h.tau_pos,
    eqNoiseProfit_zero hk.sigmaU_pos] at hn
  exact hn

end BatchReduction

/-! ### 2. Canonical Product-Space Penumbra Witness -/

/-- Canonical product probability measure on `ℝ × (Fin τ → ℝ)` supporting independent asset value
`v ~ N(p₀, σv²)` and `τ` i.i.d. batch noise draws `u t ~ N(0, σu²)`. -/
@[expose] def canonicalPenumbraMeasure (p₀ σv σu : ℝ) (τ : ℕ) :
    Measure (ℝ × (Fin τ → ℝ)) :=
  (gaussianReal p₀ (NNReal.mk (σv ^ 2) (sq_nonneg σv))).prod
    (Measure.pi (fun _ : Fin τ ↦ gaussianReal 0 (NNReal.mk (σu ^ 2) (sq_nonneg σu))))

/-- Definitional unfolding of `canonicalPenumbraMeasure`. -/
theorem canonicalPenumbraMeasure_def (p₀ σv σu : ℝ) (τ : ℕ) :
    canonicalPenumbraMeasure p₀ σv σu τ =
      (gaussianReal p₀ (NNReal.mk (σv ^ 2) (sq_nonneg σv))).prod
        (Measure.pi (fun _ : Fin τ ↦ gaussianReal 0 (NNReal.mk (σu ^ 2) (sq_nonneg σu)))) :=
  rfl

/-- The coordinate projections on `(ℝ × (Fin τ → ℝ), canonicalPenumbraMeasure p₀ σv σu τ)`
satisfy `IsPenumbraBatchPrimitives` whenever `0 < σv`, `0 < σu`, and `0 < τ`. -/
theorem canonicalPenumbraPrimitives (p₀ : ℝ) {σv σu : ℝ} (hσv : 0 < σv) (hσu : 0 < σu)
    {τ : ℕ} (hτ : 0 < τ) :
    IsPenumbraBatchPrimitives (canonicalPenumbraMeasure p₀ σv σu τ)
      (fun ω ↦ ω.1) τ (fun t ω ↦ ω.2 t) p₀ σv σu := by
  rw [canonicalPenumbraMeasure_def]
  set μv : Measure ℝ := gaussianReal p₀ (NNReal.mk (σv ^ 2) (sq_nonneg σv))
  set μu : Fin τ → Measure ℝ := fun _ ↦ gaussianReal 0 (NNReal.mk (σu ^ 2) (sq_nonneg σu))
  have hlaw_v : HasLaw (fun ω : ℝ × (Fin τ → ℝ) ↦ ω.1) μv (μv.prod (Measure.pi μu)) :=
    (measurePreserving_fst (μ := μv) (ν := Measure.pi μu)).hasLaw
  have hlaw_u : ∀ t,
      HasLaw (fun ω : ℝ × (Fin τ → ℝ) ↦ ω.2 t) (μu t) (μv.prod (Measure.pi μu)) := fun t ↦
    ((measurePreserving_eval μu t).comp
      (measurePreserving_snd (μ := μv) (ν := Measure.pi μu))).hasLaw
  have hi_u : iIndepFun (fun t (ω : ℝ × (Fin τ → ℝ)) ↦ ω.2 t) (μv.prod (Measure.pi μu)) := by
    refine (iIndepFun_iff_map_fun_eq_pi_map (f := fun t (ω : ℝ × (Fin τ → ℝ)) ↦ ω.2 t)
      (fun t ↦ ((measurable_pi_apply t).comp measurable_snd).aemeasurable)).2 ?_
    have hsnd : (μv.prod (Measure.pi μu)).map (fun ω : ℝ × (Fin τ → ℝ) ↦ fun t ↦ ω.2 t) =
        Measure.pi μu :=
      (measurePreserving_snd (μ := μv) (ν := Measure.pi μu)).map_eq
    rw [hsnd]
    congr 1
    ext t : 1
    exact (hlaw_u t).map_eq.symm
  have hind_uv : IndepFun (fun (ω : ℝ × (Fin τ → ℝ)) t ↦ ω.2 t) (fun ω ↦ ω.1)
      (μv.prod (Measure.pi μu)) :=
    (indepFun_prod (μ := μv) (ν := Measure.pi μu) measurable_id measurable_id).symm
  exact ⟨hτ, hσv, hσu, measurable_fst, fun t ↦ (measurable_pi_apply t).comp measurable_snd,
    hlaw_v, hlaw_u, hi_u, hind_uv⟩

/-- Concrete batched witness on `canonicalPenumbraMeasure 100 3 2 4` (`p₀ = 100`, `σv = 3`,
`σu = 2`, `τ = 4`), verifying `IsPenumbraBatchPrimitives`, unique linear equilibrium
`(4 / 3, 3 / 8)`, and zero expected market-maker profit. -/
theorem canonical_penumbra_witness_four :
    IsPenumbraBatchPrimitives (canonicalPenumbraMeasure 100 3 2 4)
        (fun ω ↦ ω.1) 4 (fun t ω ↦ ω.2 t) 100 3 2 ∧
      (∃! p : ℝ × ℝ, IsLinearEquilibrium (canonicalPenumbraMeasure 100 3 2 4)
        (fun ω ↦ ω.1) (batchedNoiseFlow (fun t ω ↦ ω.2 t)) (fun _ ↦ 0) 100 p.1 p.2) ∧
      IsLinearEquilibrium (canonicalPenumbraMeasure 100 3 2 4)
        (fun ω ↦ ω.1) (batchedNoiseFlow (fun t ω ↦ ω.2 t)) (fun _ ↦ 0) 100 (4 / 3) (3 / 8) ∧
      mmProfit (canonicalPenumbraMeasure 100 3 2 4) (fun ω ↦ ω.1)
        (linearPrice 100 (3 / 8)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 100 (4 / 3))
            (batchedNoiseFlow (fun t ω ↦ ω.2 t)) (fun _ ↦ 0)))
        (linearStrategy (fun ω ↦ ω.1) 100 (4 / 3))
        (batchedNoiseFlow (fun t ω ↦ ω.2 t)) = 0 := by
  have hp := canonicalPenumbraPrimitives 100 (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < 2) (by norm_num : 0 < 4)
  have hsqrt4 : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbeta : (2 : ℝ) * √((4 : ℕ) : ℝ) / 3 = 4 / 3 := by
    rw [hsqrt4]
    norm_num
  have hlam : (3 : ℝ) / (2 * (2 * √((4 : ℕ) : ℝ))) = 3 / 8 := by
    rw [hsqrt4]
    norm_num
  refine ⟨hp, penumbra_existsUnique_linearEquilibrium hp, ?_, ?_⟩
  · simpa only [hbeta, hlam] using penumbra_isLinearEquilibrium hp
  · simpa only [hbeta, hlam] using penumbra_mmProfit_eq_zero hp

end PenumbraBatch

/-! ### 3. Shielded-AMM Concrete Witness and Appendix Numerical Evaluations -/

section NumericalWitnesses

/-- Concrete shielded-AMM witness on `canonicalKyleMeasure 100 3 2 1` (`p₀ = 100`, `σv = 3`,
`σu = 2`, `σε = 1`), establishing `IsNoisyKylePrimitives`, equilibrium uniqueness at
`(√5 / 3, 3 / (2 * √5))`, positive privacy subsidy `3 * √5 / 10`, and total expected volume. -/
theorem canonical_shielded_amm_example :
    IsNoisyKylePrimitives (canonicalKyleMeasure 100 3 2 1)
        (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2) 100 3 2 1 ∧
      (∃! p : ℝ × ℝ, IsLinearEquilibrium (canonicalKyleMeasure 100 3 2 1)
        (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2) 100 p.1 p.2) ∧
      IsLinearEquilibrium (canonicalKyleMeasure 100 3 2 1)
        (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2) 100 (√5 / 3) (3 / (2 * √5)) ∧
      informedProfit (canonicalKyleMeasure 100 3 2 1) (fun ω ↦ ω.1)
        (linearPrice 100 (3 / (2 * √5))
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 100 (√5 / 3))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 100 (√5 / 3)) = 3 * √5 / 2 ∧
      noiseProfit (canonicalKyleMeasure 100 3 2 1) (fun ω ↦ ω.1)
        (linearPrice 100 (3 / (2 * √5))
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 100 (√5 / 3))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (fun ω ↦ ω.2.1) = -(6 * √5 / 5) ∧
      mmProfit (canonicalKyleMeasure 100 3 2 1) (fun ω ↦ ω.1)
        (linearPrice 100 (3 / (2 * √5))
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 100 (√5 / 3))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 100 (√5 / 3))
        (fun ω ↦ ω.2.1) = -(3 * √5 / 10) ∧
      |mmProfit (canonicalKyleMeasure 100 3 2 1) (fun ω ↦ ω.1)
        (linearPrice 100 (3 / (2 * √5))
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 100 (√5 / 3))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 100 (√5 / 3))
        (fun ω ↦ ω.2.1)| = 3 * √5 / 10 ∧
      0 < |mmProfit (canonicalKyleMeasure 100 3 2 1) (fun ω ↦ ω.1)
        (linearPrice 100 (3 / (2 * √5))
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 100 (√5 / 3))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 100 (√5 / 3))
        (fun ω ↦ ω.2.1)| ∧
      totalExpectedVolume (canonicalKyleMeasure 100 3 2 1)
        (linearStrategy (fun ω ↦ ω.1) 100 (√5 / 3)) (fun ω ↦ ω.2.1) =
        √(2 / Real.pi) * (√5 + 2) := by
  have hp := canonicalKylePrimitives 100 (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 1)
  have h5sq : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5ne : √(5 : ℝ) ≠ 0 := by positivity
  have hsqrt : √((2 : ℝ) ^ 2 + 1 ^ 2) = √5 := by norm_num
  have hbeta : eqBeta 3 2 1 = √5 / 3 := by
    rw [eqBeta_def, hsqrt]
  have hlam : eqLambda 3 2 1 = 3 / (2 * √5) := by
    rw [eqLambda_def, hsqrt]
  have hi_val : eqInformedProfit 3 2 1 = 3 * √5 / 2 := by
    rw [eqInformedProfit_def, hsqrt]
    ring
  have hn_val : eqNoiseProfit 3 2 1 = -(6 * √5 / 5) := by
    rw [eqNoiseProfit_def, hsqrt]
    field_simp
    rw [h5sq]
    ring
  have hmm_val : eqMMProfit 3 2 1 = -(3 * √5 / 10) := by
    rw [eqMMProfit_def, hsqrt]
    field_simp
    rw [h5sq]
    ring
  have hi := informedProfit_eq_equilibrium hp
  have hn := noiseProfit_eq_equilibrium hp
  have hmm := mmProfit_eq_equilibrium hp
  have hvol := totalExpectedVolume_eq hp
  rw [hbeta, hlam] at hi hn hmm
  rw [hbeta] at hvol
  rw [hi_val] at hi
  rw [hn_val] at hn
  rw [hmm_val] at hmm
  rw [hsqrt] at hvol
  have habs_pos : 0 < (3 : ℝ) * √5 / 10 := by positivity
  have habs : |mmProfit (canonicalKyleMeasure 100 3 2 1) (fun ω ↦ ω.1)
      (linearPrice 100 (3 / (2 * √5))
        (noisySignal (linearStrategy (fun ω ↦ ω.1) 100 (√5 / 3))
          (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
      (linearStrategy (fun ω ↦ ω.1) 100 (√5 / 3)) (fun ω ↦ ω.2.1)| = 3 * √5 / 10 := by
    rw [hmm, abs_neg, abs_of_pos habs_pos]
  refine ⟨hp, existsUnique_linearEquilibrium hp, ?_, hi, hn, hmm, habs, ?_, hvol⟩
  · simpa only [hbeta, hlam] using isLinearEquilibrium_eq hp
  · linarith

private lemma canonical_dimensionless_row_bridge {s lamVal betaVal subVal : ℝ} (hs : 0 ≤ s)
    (hlam : eqLambda 1 1 s = lamVal) (hbeta : eqBeta 1 1 s = betaVal)
    (hsub : privacySubsidy 1 1 s = subVal) :
    IsLinearEquilibrium (canonicalKyleMeasure 0 1 1 s)
        (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2) 0 betaVal lamVal ∧
      |mmProfit (canonicalKyleMeasure 0 1 1 s) (fun ω ↦ ω.1)
        (linearPrice 0 lamVal
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 0 betaVal)
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 0 betaVal) (fun ω ↦ ω.2.1)| = subVal := by
  have hp := canonicalKylePrimitives 0 zero_lt_one zero_lt_one hs
  have heq := isLinearEquilibrium_eq hp
  have habs := canonical_abs_mmProfit_eq 0 zero_lt_one zero_lt_one hs
  rw [hlam, hbeta] at heq habs
  rw [hsub] at habs
  exact ⟨heq, habs⟩

/-- Bridge between the probability-space model `canonicalKyleMeasure 0 1 1 s` and all seven rows
plus inflection bounds of the dimensionless appendix table (`σv = 1`, `σu = 1`). -/
theorem canonical_dimensionless_subsidy_witness :
    (IsLinearEquilibrium (canonicalKyleMeasure 0 1 1 0)
        (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2) 0 1 (1 / 2) ∧
      |mmProfit (canonicalKyleMeasure 0 1 1 0) (fun ω ↦ ω.1)
        (linearPrice 0 (1 / 2)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 0 1)
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 0 1) (fun ω ↦ ω.2.1)| = 0) ∧
    (IsLinearEquilibrium (canonicalKyleMeasure 0 1 1 (1 / 2))
        (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2) 0 (√5 / 2) (√5 / 5) ∧
      |mmProfit (canonicalKyleMeasure 0 1 1 (1 / 2)) (fun ω ↦ ω.1)
        (linearPrice 0 (√5 / 5)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 0 (√5 / 2))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 0 (√5 / 2)) (fun ω ↦ ω.2.1)| = √5 / 20 ∧
      |eqLambda 1 1 (1 / 2) - 0.447| < 5 / 10000 ∧
      |eqBeta 1 1 (1 / 2) - 1.118| < 5 / 10000 ∧
      |(|mmProfit (canonicalKyleMeasure 0 1 1 (1 / 2)) (fun ω ↦ ω.1)
        (linearPrice 0 (√5 / 5)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 0 (√5 / 2))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 0 (√5 / 2)) (fun ω ↦ ω.2.1)|) - 0.112| < 5 / 10000) ∧
    (IsLinearEquilibrium (canonicalKyleMeasure 0 1 1 1)
        (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2) 0 √2 (√2 / 4) ∧
      |mmProfit (canonicalKyleMeasure 0 1 1 1) (fun ω ↦ ω.1)
        (linearPrice 0 (√2 / 4)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 0 √2)
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 0 √2) (fun ω ↦ ω.2.1)| = √2 / 4 ∧
      |eqLambda 1 1 1 - 0.354| < 5 / 10000 ∧
      |eqBeta 1 1 1 - 1.414| < 5 / 10000 ∧
      |(|mmProfit (canonicalKyleMeasure 0 1 1 1) (fun ω ↦ ω.1)
        (linearPrice 0 (√2 / 4)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 0 √2)
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 0 √2) (fun ω ↦ ω.2.1)|) - 0.354| < 5 / 10000) ∧
    (IsLinearEquilibrium (canonicalKyleMeasure 0 1 1 √2)
        (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2) 0 √3 (√3 / 6) ∧
      |mmProfit (canonicalKyleMeasure 0 1 1 √2) (fun ω ↦ ω.1)
        (linearPrice 0 (√3 / 6)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 0 √3)
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 0 √3) (fun ω ↦ ω.2.1)| = √3 / 3 ∧
      |eqLambda 1 1 √2 - 0.289| < 5 / 10000 ∧
      |eqBeta 1 1 √2 - 1.732| < 5 / 10000 ∧
      |(|mmProfit (canonicalKyleMeasure 0 1 1 √2) (fun ω ↦ ω.1)
        (linearPrice 0 (√3 / 6)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 0 √3)
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 0 √3) (fun ω ↦ ω.2.1)|) - 0.577| < 5 / 10000) ∧
    (IsLinearEquilibrium (canonicalKyleMeasure 0 1 1 2)
        (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2) 0 √5 (√5 / 10) ∧
      |mmProfit (canonicalKyleMeasure 0 1 1 2) (fun ω ↦ ω.1)
        (linearPrice 0 (√5 / 10)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 0 √5)
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 0 √5) (fun ω ↦ ω.2.1)| = 2 * √5 / 5 ∧
      |eqLambda 1 1 2 - 0.224| < 5 / 10000 ∧
      |eqBeta 1 1 2 - 2.236| < 5 / 10000 ∧
      |(|mmProfit (canonicalKyleMeasure 0 1 1 2) (fun ω ↦ ω.1)
        (linearPrice 0 (√5 / 10)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 0 √5)
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 0 √5) (fun ω ↦ ω.2.1)|) - 0.894| < 5 / 10000) ∧
    (IsLinearEquilibrium (canonicalKyleMeasure 0 1 1 3)
        (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2) 0 √10 (√10 / 20) ∧
      |mmProfit (canonicalKyleMeasure 0 1 1 3) (fun ω ↦ ω.1)
        (linearPrice 0 (√10 / 20)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 0 √10)
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 0 √10) (fun ω ↦ ω.2.1)| = 9 * √10 / 20 ∧
      |eqLambda 1 1 3 - 0.158| < 5 / 10000 ∧
      |eqBeta 1 1 3 - 3.162| < 5 / 10000 ∧
      |(|mmProfit (canonicalKyleMeasure 0 1 1 3) (fun ω ↦ ω.1)
        (linearPrice 0 (√10 / 20)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 0 √10)
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 0 √10) (fun ω ↦ ω.2.1)|) - 1.423| < 5 / 10000) ∧
    (IsLinearEquilibrium (canonicalKyleMeasure 0 1 1 5)
        (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2) 0 √26 (√26 / 52) ∧
      |mmProfit (canonicalKyleMeasure 0 1 1 5) (fun ω ↦ ω.1)
        (linearPrice 0 (√26 / 52)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 0 √26)
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 0 √26) (fun ω ↦ ω.2.1)| = 25 * √26 / 52 ∧
      |eqLambda 1 1 5 - 0.098| < 5 / 10000 ∧
      |eqBeta 1 1 5 - 5.099| < 5 / 10000 ∧
      |(|mmProfit (canonicalKyleMeasure 0 1 1 5) (fun ω ↦ ω.1)
        (linearPrice 0 (√26 / 52)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 0 √26)
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 0 √26) (fun ω ↦ ω.2.1)|) - 2.451| < 5 / 10000) ∧
    (1.414 < inflectionThreshold 1 ∧ inflectionThreshold 1 < 1.415) ∧
    (0.577 < |mmProfit (canonicalKyleMeasure 0 1 1 (inflectionThreshold 1)) (fun ω ↦ ω.1)
        (linearPrice 0 (eqLambda 1 1 (inflectionThreshold 1))
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 0 (eqBeta 1 1 (inflectionThreshold 1)))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 0 (eqBeta 1 1 (inflectionThreshold 1)))
        (fun ω ↦ ω.2.1)| ∧
      |mmProfit (canonicalKyleMeasure 0 1 1 (inflectionThreshold 1)) (fun ω ↦ ω.1)
        (linearPrice 0 (eqLambda 1 1 (inflectionThreshold 1))
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 0 (eqBeta 1 1 (inflectionThreshold 1)))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 0 (eqBeta 1 1 (inflectionThreshold 1)))
        (fun ω ↦ ω.2.1)| < 0.578) := by
  rcases dimensionless_table_rows with ⟨h0, hhalf, h1, hrt2, h2, h3, h5, hinf_x, hinf_y⟩
  have br0 := canonical_dimensionless_row_bridge (le_rfl : (0 : ℝ) ≤ 0) h0.1 h0.2.1 h0.2.2
  have br_half := canonical_dimensionless_row_bridge (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hhalf.1 hhalf.2.1 hhalf.2.2.1
  have br1 := canonical_dimensionless_row_bridge (by norm_num : (0 : ℝ) ≤ 1)
    h1.1 h1.2.1 h1.2.2.1
  have br_rt2 := canonical_dimensionless_row_bridge (Real.sqrt_nonneg 2)
    hrt2.1 hrt2.2.1 hrt2.2.2.1
  have br2 := canonical_dimensionless_row_bridge (by norm_num : (0 : ℝ) ≤ 2)
    h2.1 h2.2.1 h2.2.2.1
  have br3 := canonical_dimensionless_row_bridge (by norm_num : (0 : ℝ) ≤ 3)
    h3.1 h3.2.1 h3.2.2.1
  have br5 := canonical_dimensionless_row_bridge (by norm_num : (0 : ℝ) ≤ 5)
    h5.1 h5.2.1 h5.2.2.1
  have hinf_nonneg : 0 ≤ inflectionThreshold 1 := by
    rw [inflectionThreshold_def]
    positivity
  have hinf_mm := canonical_abs_mmProfit_eq 0 zero_lt_one zero_lt_one hinf_nonneg
  refine ⟨br0,
    ⟨br_half.1, br_half.2, hhalf.2.2.2.1, hhalf.2.2.2.2.1, ?_⟩,
    ⟨br1.1, br1.2, h1.2.2.2.1, h1.2.2.2.2.1, ?_⟩,
    ⟨br_rt2.1, br_rt2.2, hrt2.2.2.2.1, hrt2.2.2.2.2.1, ?_⟩,
    ⟨br2.1, br2.2, h2.2.2.2.1, h2.2.2.2.2.1, ?_⟩,
    ⟨br3.1, br3.2, h3.2.2.2.1, h3.2.2.2.2.1, ?_⟩,
    ⟨br5.1, br5.2, h5.2.2.2.1, h5.2.2.2.2.1, ?_⟩,
    hinf_x, ?_⟩
  · rw [br_half.2, ← hhalf.2.2.1]
    exact hhalf.2.2.2.2.2
  · rw [br1.2, ← h1.2.2.1]
    exact h1.2.2.2.2.2
  · rw [br_rt2.2, ← hrt2.2.2.1]
    exact hrt2.2.2.2.2.2
  · rw [br2.2, ← h2.2.2.1]
    exact h2.2.2.2.2.2
  · rw [br3.2, ← h3.2.2.1]
    exact h3.2.2.2.2.2
  · rw [br5.2, ← h5.2.2.1]
    exact h5.2.2.2.2.2
  · rw [hinf_mm]
    exact hinf_y

private lemma canonical_btc_row_bridge {s subVal : ℝ} (hs : 0 ≤ s)
    (hsub : privacySubsidy 3000 1000 s = subVal) :
    IsNoisyKylePrimitives (canonicalKyleMeasure 100000 3000 1000 s)
        (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2) 100000 3000 1000 s ∧
      |mmProfit (canonicalKyleMeasure 100000 3000 1000 s) (fun ω ↦ ω.1)
        (linearPrice 100000 (eqLambda 3000 1000 s)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 s))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 s)) (fun ω ↦ ω.2.1)| =
        subVal := by
  have hp := canonicalKylePrimitives 100000 (by norm_num : (0 : ℝ) < 3000)
    (by norm_num : (0 : ℝ) < 1000) hs
  have habs := canonical_abs_mmProfit_eq 100000 (by norm_num : (0 : ℝ) < 3000)
    (by norm_num : (0 : ℝ) < 1000) hs
  rw [hsub] at habs
  exact ⟨hp, habs⟩

/-- BTC/USDT calibration witness on `canonicalKyleMeasure 100000 3000 1000 s` across all five
rows `s ∈ {100, 500, 1000, √2 * 1000, 2000}`, proving equilibrium uniqueness `(√2 / 3, 3 * √2 / 4)`
at `σε = σu = 1000`, `|mmProfit| = 750000 * √2 > 1000000`, and that `$1,000,000`/day (`0.1%` fee
on `$1B` daily volume) fails to break even. -/
theorem canonical_btc_calibration_witness :
    (IsNoisyKylePrimitives (canonicalKyleMeasure 100000 3000 1000 100)
        (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2) 100000 3000 1000 100 ∧
      |mmProfit (canonicalKyleMeasure 100000 3000 1000 100) (fun ω ↦ ω.1)
        (linearPrice 100000 (eqLambda 3000 1000 100)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 100))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 100)) (fun ω ↦ ω.2.1)| =
        150000 * √101 / 101 ∧
      |(|mmProfit (canonicalKyleMeasure 100000 3000 1000 100) (fun ω ↦ ω.1)
        (linearPrice 100000 (eqLambda 3000 1000 100)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 100))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 100)) (fun ω ↦ ω.2.1)|) -
        15000| < 500 ∧
      |(|mmProfit (canonicalKyleMeasure 100000 3000 1000 100) (fun ω ↦ ω.1)
        (linearPrice 100000 (eqLambda 3000 1000 100)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 100))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 100)) (fun ω ↦ ω.2.1)|) /
        (3000 * 1000) - 0.005| < 5 / 100000) ∧
    (IsNoisyKylePrimitives (canonicalKyleMeasure 100000 3000 1000 500)
        (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2) 100000 3000 1000 500 ∧
      |mmProfit (canonicalKyleMeasure 100000 3000 1000 500) (fun ω ↦ ω.1)
        (linearPrice 100000 (eqLambda 3000 1000 500)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 500))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 500)) (fun ω ↦ ω.2.1)| =
        150000 * √5 ∧
      |(|mmProfit (canonicalKyleMeasure 100000 3000 1000 500) (fun ω ↦ ω.1)
        (linearPrice 100000 (eqLambda 3000 1000 500)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 500))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 500)) (fun ω ↦ ω.2.1)|) -
        335000| < 500 ∧
      |(|mmProfit (canonicalKyleMeasure 100000 3000 1000 500) (fun ω ↦ ω.1)
        (linearPrice 100000 (eqLambda 3000 1000 500)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 500))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 500)) (fun ω ↦ ω.2.1)|) /
        (3000 * 1000) - 0.112| < 5 / 10000) ∧
    (IsNoisyKylePrimitives (canonicalKyleMeasure 100000 3000 1000 1000)
        (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2) 100000 3000 1000 1000 ∧
      (∃! p : ℝ × ℝ, IsLinearEquilibrium (canonicalKyleMeasure 100000 3000 1000 1000)
        (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2) 100000 p.1 p.2) ∧
      IsLinearEquilibrium (canonicalKyleMeasure 100000 3000 1000 1000)
        (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2) 100000 (√2 / 3) (3 * √2 / 4) ∧
      |mmProfit (canonicalKyleMeasure 100000 3000 1000 1000) (fun ω ↦ ω.1)
        (linearPrice 100000 (3 * √2 / 4)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 100000 (√2 / 3))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 100000 (√2 / 3)) (fun ω ↦ ω.2.1)| = 750000 * √2 ∧
      1000000 < |mmProfit (canonicalKyleMeasure 100000 3000 1000 1000) (fun ω ↦ ω.1)
        (linearPrice 100000 (3 * √2 / 4)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 100000 (√2 / 3))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 100000 (√2 / 3)) (fun ω ↦ ω.2.1)| ∧
      ¬ (0 ≤ 1000000 + mmProfit (canonicalKyleMeasure 100000 3000 1000 1000) (fun ω ↦ ω.1)
        (linearPrice 100000 (3 * √2 / 4)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 100000 (√2 / 3))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 100000 (√2 / 3)) (fun ω ↦ ω.2.1)) ∧
      |(|mmProfit (canonicalKyleMeasure 100000 3000 1000 1000) (fun ω ↦ ω.1)
        (linearPrice 100000 (3 * √2 / 4)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 100000 (√2 / 3))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 100000 (√2 / 3)) (fun ω ↦ ω.2.1)|) -
        1060000| < 5000 ∧
      |(|mmProfit (canonicalKyleMeasure 100000 3000 1000 1000) (fun ω ↦ ω.1)
        (linearPrice 100000 (3 * √2 / 4)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 100000 (√2 / 3))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 100000 (√2 / 3)) (fun ω ↦ ω.2.1)|) /
        (3000 * 1000) - 0.354| < 5 / 10000) ∧
    (IsNoisyKylePrimitives (canonicalKyleMeasure 100000 3000 1000 (√2 * 1000))
        (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2) 100000 3000 1000 (√2 * 1000) ∧
      |mmProfit (canonicalKyleMeasure 100000 3000 1000 (√2 * 1000)) (fun ω ↦ ω.1)
        (linearPrice 100000 (eqLambda 3000 1000 (√2 * 1000))
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 (√2 * 1000)))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 (√2 * 1000)))
        (fun ω ↦ ω.2.1)| = 1000000 * √3 ∧
      |(|mmProfit (canonicalKyleMeasure 100000 3000 1000 (√2 * 1000)) (fun ω ↦ ω.1)
        (linearPrice 100000 (eqLambda 3000 1000 (√2 * 1000))
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 (√2 * 1000)))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 (√2 * 1000)))
        (fun ω ↦ ω.2.1)|) - 1730000| < 5000 ∧
      |(|mmProfit (canonicalKyleMeasure 100000 3000 1000 (√2 * 1000)) (fun ω ↦ ω.1)
        (linearPrice 100000 (eqLambda 3000 1000 (√2 * 1000))
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 (√2 * 1000)))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 (√2 * 1000)))
        (fun ω ↦ ω.2.1)|) / (3000 * 1000) - 0.577| < 5 / 10000) ∧
    (IsNoisyKylePrimitives (canonicalKyleMeasure 100000 3000 1000 2000)
        (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2) 100000 3000 1000 2000 ∧
      |mmProfit (canonicalKyleMeasure 100000 3000 1000 2000) (fun ω ↦ ω.1)
        (linearPrice 100000 (eqLambda 3000 1000 2000)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 2000))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 2000)) (fun ω ↦ ω.2.1)| =
        1200000 * √5 ∧
      |(|mmProfit (canonicalKyleMeasure 100000 3000 1000 2000) (fun ω ↦ ω.1)
        (linearPrice 100000 (eqLambda 3000 1000 2000)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 2000))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 2000)) (fun ω ↦ ω.2.1)|) -
        2680000| < 5000 ∧
      |(|mmProfit (canonicalKyleMeasure 100000 3000 1000 2000) (fun ω ↦ ω.1)
        (linearPrice 100000 (eqLambda 3000 1000 2000)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 2000))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 2000)) (fun ω ↦ ω.2.1)|) /
        (3000 * 1000) - 0.894| < 5 / 10000) := by
  rcases btc_calibration_table_rows with ⟨r100, r500, r1000, rrt2, r2000⟩
  have br100 := canonical_btc_row_bridge (by norm_num : (0 : ℝ) ≤ 100) r100.1
  have br500 := canonical_btc_row_bridge (by norm_num : (0 : ℝ) ≤ 500) r500.1
  have br1000 := canonical_btc_row_bridge (by norm_num : (0 : ℝ) ≤ 1000) r1000.1
  have br_rt2 := canonical_btc_row_bridge (by positivity : (0 : ℝ) ≤ √2 * 1000) rrt2.1
  have br2000 := canonical_btc_row_bridge (by norm_num : (0 : ℝ) ≤ 2000) r2000.1
  have hsqrt1000 : √((1000 : ℝ) ^ 2 + 1000 ^ 2) = 1000 * √2 := by
    have h : (1000 : ℝ) ^ 2 + 1000 ^ 2 = 1000 ^ 2 * 2 := by norm_num
    rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hbeta1000 : eqBeta 3000 1000 1000 = √2 / 3 := by
    rw [eqBeta_def, hsqrt1000]
    ring
  have hlam1000 : eqLambda 3000 1000 1000 = 3 * √2 / 4 := by
    rw [eqLambda_def, hsqrt1000]
    have h2ne : √(2 : ℝ) ≠ 0 := by positivity
    have h2sq : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [h2sq]
    ring
  have heq1000 := isLinearEquilibrium_eq br1000.1
  rw [hbeta1000, hlam1000] at heq1000
  have habs1000 := br1000.2
  rw [hbeta1000, hlam1000] at habs1000
  have hnot_be : ¬ (0 ≤ 1000000 + mmProfit (canonicalKyleMeasure 100000 3000 1000 1000)
      (fun ω ↦ ω.1)
      (linearPrice 100000 (3 * √2 / 4)
        (noisySignal (linearStrategy (fun ω ↦ ω.1) 100000 (√2 / 3))
          (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
      (linearStrategy (fun ω ↦ ω.1) 100000 (√2 / 3)) (fun ω ↦ ω.2.1)) := by
    rw [breakEven_fees_iff_of_isLinearEquilibrium br1000.1 heq1000 1000000, habs1000]
    linarith [r1000.1, r1000.2.2.2]
  refine ⟨⟨br100.1, br100.2, ?_, ?_⟩, ⟨br500.1, br500.2, ?_, ?_⟩,
    ⟨br1000.1, existsUnique_linearEquilibrium br1000.1, heq1000, habs1000, ?_, hnot_be, ?_, ?_⟩,
    ⟨br_rt2.1, br_rt2.2, ?_, ?_⟩, ⟨br2000.1, br2000.2, ?_, ?_⟩⟩
  · rw [br100.2, ← r100.1]
    exact r100.2.1
  · rw [br100.2, ← r100.1]
    exact r100.2.2
  · rw [br500.2, ← r500.1]
    exact r500.2.1
  · rw [br500.2, ← r500.1]
    exact r500.2.2
  · rw [habs1000, ← r1000.1]
    exact r1000.2.2.2
  · rw [habs1000, ← r1000.1]
    exact r1000.2.1
  · rw [habs1000, ← r1000.1]
    exact r1000.2.2.1
  · rw [br_rt2.2, ← rrt2.1]
    exact rrt2.2.1
  · rw [br_rt2.2, ← rrt2.1]
    exact rrt2.2.2
  · rw [br2000.2, ← r2000.1]
    exact r2000.2.1
  · rw [br2000.2, ← r2000.1]
    exact r2000.2.2

/-- In the BTC/USDT calibration (`p₀ = 100000`, `σv = 3000`, `σu = 1000`), a `$1,000,000`/day
fee (`0.1%` on `$1B` daily volume) fails to break even for every `σε ≥ 1000`. -/
theorem canonical_btc_not_breakEven_of_ge {s : ℝ} (hs : 1000 ≤ s) :
    ¬ (0 ≤ 1000000 + mmProfit (canonicalKyleMeasure 100000 3000 1000 s) (fun ω ↦ ω.1)
      (linearPrice 100000 (eqLambda 3000 1000 s)
        (noisySignal (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 s))
          (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
      (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 s)) (fun ω ↦ ω.2.1)) := by
  have hs0 : 0 ≤ s := by linarith
  have hp := canonicalKylePrimitives 100000 (by norm_num : (0 : ℝ) < 3000)
    (by norm_num : (0 : ℝ) < 1000) hs0
  rw [breakEven_fees_iff hp 1000000]
  have hmono := (canonical_abs_mmProfit_strictMonoOn 100000
    (by norm_num : (0 : ℝ) < 3000) (by norm_num : (0 : ℝ) < 1000)).monotoneOn
  have hle : |mmProfit (canonicalKyleMeasure 100000 3000 1000 1000) (fun ω ↦ ω.1)
      (linearPrice 100000 (eqLambda 3000 1000 1000)
        (noisySignal (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 1000))
          (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
      (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 1000)) (fun ω ↦ ω.2.1)| ≤
      |mmProfit (canonicalKyleMeasure 100000 3000 1000 s) (fun ω ↦ ω.1)
      (linearPrice 100000 (eqLambda 3000 1000 s)
        (noisySignal (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 s))
          (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
      (linearStrategy (fun ω ↦ ω.1) 100000 (eqBeta 3000 1000 s)) (fun ω ↦ ω.2.1)| :=
    hmono (Set.mem_Ici.2 (by norm_num)) (Set.mem_Ici.2 hs0) hs
  have h1000 := canonical_abs_mmProfit_eq 100000 (by norm_num : (0 : ℝ) < 3000)
    (by norm_num : (0 : ℝ) < 1000) (by norm_num : (0 : ℝ) ≤ 1000)
  have hgt : 1000000 < privacySubsidy 3000 1000 1000 := btc_calibration_table_rows.2.2.1.2.2.2
  linarith

end NumericalWitnesses

end Papers.arxiv_2605_15746

end
