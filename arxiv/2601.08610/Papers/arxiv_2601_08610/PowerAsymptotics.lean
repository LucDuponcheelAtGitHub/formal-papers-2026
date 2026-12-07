module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxuan Guo, Panos Toulis, Yuhao Wang,
   "Finite-sample Valid Permutation Inference under Multi-way Clustering", arXiv:2601.08610
   (v2), https://arxiv.org/abs/2601.08610. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08610.PowerAnalysis

/-!
# Asymptotic Power Theorems for Dyadic Invariant Permutation Tests

This module formalizes the asymptotic power theorems for Procedure 1 combined with Algorithm 1
under both general two-way random effects (Theorem 2) and the cell-only
($\eta = \xi = 0$) specialization (Theorem 3), conditional-in-probability
convergence given $(\mathbf{X}, \mathbf{D})$, non-degenerate Rademacher witnesses, and a
variance-normalization counterexample to Eq. (20) from Guo, Toulis, and Wang (2026),
*Finite-sample Valid Permutation Inference under Multi-way Clustering* (`arXiv:2601.08610v2`).

## Main declarations

* `randomEffectsPermSpace`, `measurePreserving_randomEffectsPermSpace`: Distributional invariance
  of `RandomEffectsSpace n` under two-way cluster and cell permutations.
* `measurable_iptPValue_randomEffects`, `tendsto_cond_prob_zero_of_prod_prob_zero`: Measurability
  of the joint type-II error event and convergence in probability of conditional tail probabilities
  from vanishing product-measure probability.
* `eventually_thm2_typeII_lt_of_abs_trace_le_of_lt_one`,
  `eventually_thm2_typeII_lt_of_abs_trace_le_of_eq_one`,
  `eventually_thm2_typeII_lt_of_lt_one`, `eventually_thm2_typeII_lt_of_eq_one`,
  `thm2_power_lt_one_finite`, `thm2_power_lt_one`, `thm2_power_eq_one_finite`, `thm2_power_eq_one`,
  `thm2_power_subseq_dvd_lt_one`, `thm2_power_subseq_dvd_eq_one`, `thm2_power_cond_lt_one`,
  `thm2_power_cond_eq_one`: Uniform, sequential, divisibility-subsequence, and conditional-on-
  $(\mathbf{X}, \mathbf{D})$ asymptotic power under two-way random effects.
* `eventually_thm3_iid_typeII_lt_of_abs_trace_le_of_lt_one`,
  `eventually_thm3_iid_typeII_lt_of_abs_trace_le_of_eq_one`,
  `thm3_power_iid_lt_one`, `thm3_power_iid_eq_one`, `thm3_power_iid_cond_lt_one`,
  `thm3_power_iid_cond_eq_one`: Improved $n^{-2t/(1+t)}$ and $\omega(n^{-1})$ detection
  thresholds under $\eta = \xi = 0$.
* `nonvacuity_thm2_power_rademacher`, `nonvacuity_thm3_power_iid_rademacher`: Non-degenerate
  Rademacher witnesses for Theorems 2 and 3.
* `not_exists_scale_eq_e_moments_counterexample`: Genuine-carrier counterexample showing the
  simultaneous covariate variance normalization in Eq. (20) is not without loss of
  generality.

## Source correspondence

* Section 4 (lines 410–430): Theorem 2 and Theorem 3.
* Appendix G (lines 1265–1267, 1477–1517): Equation (20), proof of Theorem 2, and
  Appendix G.2 proof of Theorem 3.

## Formalization Notes

* Assumption 4 (lines 397–407) and Theorem 3 (lines 424–430) jointly require
  $0 < \mathbb{E}|\eta_1|^{1+t}$ and $\eta = \xi = 0$ a.s.; `thm3_power_iid_*` replaces the
  contradictory strict positivity on $(\eta, \xi)$ with `IsIidErrorMomentAssumption` under
  $\mu_\eta = \mu_\xi = \delta_0$.
* Appendix G (Eq. (20), lines 1265–1267, and line 1441) claims WLOG simultaneous
  variance normalization $1 \le \mathbb{E}[(\xi_1^e)^2] \le 2$,
  $1 \le \mathbb{E}[(\eta_1^e)^2] < 2$, $1 \le \mathbb{E}[(\zeta_{11}^e)^2] \le 2$;
  `not_exists_scale_eq_e_moments_counterexample` refutes simultaneous rescaling. All theorems here
  hold directly without variance normalization.
-/

public section

namespace Papers.arxiv_2601_08610

open Filter MeasureTheory Matrix ProbabilityTheory Topology TauCeti.Probability
open scoped ENNReal Finset Matrix

/-! ### 1. Two-Way Permutation Invariance, Joint Measurability, and Conditional Convergence -/

/-- Two-way cluster and cell permutation map on `RandomEffectsSpace n`. -/
def randomEffectsPermSpace {n : ℕ} (π σ : Equiv.Perm (Fin n)) (ω : RandomEffectsSpace n) :
    RandomEffectsSpace n :=
  (fun i ↦ ω.1 (π i), fun j ↦ ω.2.1 (σ j), fun p ↦ ω.2.2 (Equiv.prodCongr π σ p))

/-- `randomEffectsPermSpace π σ` preserves `randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ`. -/
theorem measurePreserving_randomEffectsPermSpace {n : ℕ}
    (μ_η μ_ξ μ_ζ : Measure ℝ) [SigmaFinite μ_η] [SigmaFinite μ_ξ] [SigmaFinite μ_ζ]
    (π σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (randomEffectsPermSpace π σ)
      (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)
      (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ) := by
  rw [randomEffectsMeasure_def]
  exact (measurePreserving_pi_comp_perm μ_η π).prod
    ((measurePreserving_pi_comp_perm μ_ξ σ).prod
      (measurePreserving_pi_comp_perm μ_ζ (Equiv.prodCongr π σ)))

/-- Multiplying `randomEffectsVec n ω` by `dyadicPermMat π σ` equals evaluating
`randomEffectsVec n` at `randomEffectsPermSpace π σ ω`. -/
theorem dyadicPermMat_mulVec_randomEffectsVec {n : ℕ} (π σ : Equiv.Perm (Fin n))
    (ω : RandomEffectsSpace n) :
    (dyadicPermMat π σ).mulVec (randomEffectsVec n ω) =
      randomEffectsVec n (randomEffectsPermSpace π σ ω) := by
  ext r
  simp only [dyadicPermMat_mulVec, dyadicPermVec_def, randomEffectsVec_apply,
    dyadicIdxEquiv_symm_dyadicIndexPerm, randomEffectsPermSpace, Equiv.prodCongr_apply]
  rfl

private lemma measureReal_prod_perm_proj_ge_eq {n r : ℕ}
    {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ}
    [IsProbabilityMeasure μ_η] [IsProbabilityMeasure μ_ξ] [IsProbabilityMeasure μ_ζ]
    [IsProbabilityMeasure μ_ηe] [IsProbabilityMeasure μ_ξe] [IsProbabilityMeasure μ_ζe]
    (V : Matrix (Fin (n ^ 2)) (Fin r) ℝ) (π σ : Equiv.Perm (Fin n)) (c : ℝ) :
    ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
      (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)).real
      {q | c ≤ |dotProduct (randomEffectsVec n q.1)
        ((V * Vᵀ * dyadicPermMat π σ).mulVec (randomEffectsVec n q.2))|} =
    ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
      (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)).real
      {q | c ≤ |dotProduct (randomEffectsVec n q.1)
        ((V * Vᵀ).mulVec (randomEffectsVec n q.2))|} := by
  let T : RandomEffectsSpace n × RandomEffectsSpace n →
      RandomEffectsSpace n × RandomEffectsSpace n := Prod.map id (randomEffectsPermSpace π σ)
  have hmp : MeasurePreserving T
      ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
        (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ))
      ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
        (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)) :=
    (MeasurePreserving.id _).prod (measurePreserving_randomEffectsPermSpace μ_η μ_ξ μ_ζ π σ)
  let S : Set (RandomEffectsSpace n × RandomEffectsSpace n) :=
    {q | c ≤ |dotProduct (randomEffectsVec n q.1) ((V * Vᵀ).mulVec (randomEffectsVec n q.2))|}
  have hS : MeasurableSet S := by
    have hv1 : Measurable fun q : RandomEffectsSpace n × RandomEffectsSpace n ↦
        randomEffectsVec n q.1 := (measurable_randomEffectsVec n).comp measurable_fst
    have hv2 : Measurable fun q : RandomEffectsSpace n × RandomEffectsSpace n ↦
        (V * Vᵀ).mulVec (randomEffectsVec n q.2) :=
      (Measurable.of_eval fun s ↦ Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_const.mul (measurable_pi_apply k)).comp
        ((measurable_randomEffectsVec n).comp measurable_snd)
    exact measurableSet_le measurable_const (continuous_abs.measurable.comp
      (Finset.measurable_sum Finset.univ fun s _ ↦
        ((measurable_pi_apply s).comp hv1).mul ((measurable_pi_apply s).comp hv2)))
  have hpre : T ⁻¹' S = {q : RandomEffectsSpace n × RandomEffectsSpace n |
      c ≤ |dotProduct (randomEffectsVec n q.1)
        ((V * Vᵀ * dyadicPermMat π σ).mulVec (randomEffectsVec n q.2))|} := by
    ext q
    change c ≤ |dotProduct (randomEffectsVec n q.1)
      ((V * Vᵀ).mulVec (randomEffectsVec n (randomEffectsPermSpace π σ q.2)))| ↔ _
    rw [← dyadicPermMat_mulVec_randomEffectsVec, Matrix.mulVec_mulVec]; rfl
  rw [← hpre, measureReal_def, hmp.measure_preimage hS.nullMeasurableSet, ← measureReal_def]

/-- Measurability of the joint `iptPValue` map on `(RandomEffectsSpace n) × (RandomEffectsSpace n)`
when $\mathbf{D} = \mathbf{X}\beta^D + e$ and $\mathbf{y} = \mathbf{X}\gamma + \mathbf{D}b +
\boldsymbol{\varepsilon}$. -/
theorem measurable_iptPValue_randomEffects {n p r K : ℕ} [NeZero K]
    (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) (β_D γ : Fin p → ℝ) (b : ℝ)
    (V : Fin K → Matrix (Fin (n ^ 2)) (Fin r) ℝ)
    (P : Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ) :
    Measurable fun q : RandomEffectsSpace n × RandomEffectsSpace n ↦
      iptPValue (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) V P
        (dyadicOutcomeVec X (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) γ (fun _ ↦ b)
          (randomEffectsVec n q.2)) := by
  have he : Measurable fun q : RandomEffectsSpace n × RandomEffectsSpace n ↦
      randomEffectsVec n q.1 := (measurable_randomEffectsVec n).comp measurable_fst
  have hε : Measurable fun q : RandomEffectsSpace n × RandomEffectsSpace n ↦
      randomEffectsVec n q.2 := (measurable_randomEffectsVec n).comp measurable_snd
  have hD0 : ∀ s : Fin (n ^ 2), Measurable fun q : RandomEffectsSpace n × RandomEffectsSpace n ↦
      dyadicTreatmentMat X β_D (randomEffectsVec n q.1) s 0 := fun s ↦ by
    have hfun : (fun q : RandomEffectsSpace n × RandomEffectsSpace n ↦
        dyadicTreatmentMat X β_D (randomEffectsVec n q.1) s 0) =
        fun q ↦ X.mulVec β_D s + randomEffectsVec n q.1 s :=
      funext fun q ↦ dyadicTreatmentMat_apply _ _ _ _ _
    rw [hfun]; exact measurable_const.add ((measurable_pi_apply s).comp he)
  have hy : ∀ s : Fin (n ^ 2), Measurable fun q : RandomEffectsSpace n × RandomEffectsSpace n ↦
      dyadicOutcomeVec X (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) γ (fun _ ↦ b)
        (randomEffectsVec n q.2) s := fun s ↦ by
    have hfun : (fun q : RandomEffectsSpace n × RandomEffectsSpace n ↦
        dyadicOutcomeVec X (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) γ (fun _ ↦ b)
          (randomEffectsVec n q.2) s) =
        fun q ↦ X.mulVec γ s +
          dyadicTreatmentMat X β_D (randomEffectsVec n q.1) s 0 * b +
          randomEffectsVec n q.2 s := funext fun q ↦ by
      simp [dyadicOutcomeVec_apply, Matrix.mulVec, dotProduct]
    rw [hfun]
    exact (measurable_const.add ((hD0 s).mul measurable_const)).add
      ((measurable_pi_apply s).comp hε)
  have hstat : ∀ (j : Fin K) (M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ),
      Measurable fun q : RandomEffectsSpace n × RandomEffectsSpace n ↦
        partiallingStat (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) (V j)
          (M.mulVec (dyadicOutcomeVec X (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) γ
            (fun _ ↦ b) (randomEffectsVec n q.2))) := fun j M ↦ by
    have hfun : (fun q : RandomEffectsSpace n × RandomEffectsSpace n ↦
        partiallingStat (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) (V j)
          (M.mulVec (dyadicOutcomeVec X (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) γ
            (fun _ ↦ b) (randomEffectsVec n q.2)))) = fun q ↦
        |∑ l : Fin r, (∑ i : Fin (n ^ 2),
            (V j)ᵀ l i * dyadicTreatmentMat X β_D (randomEffectsVec n q.1) i 0) *
          (∑ i : Fin (n ^ 2), (V j)ᵀ l i * ∑ m : Fin (n ^ 2),
            M i m * dyadicOutcomeVec X (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) γ
              (fun _ ↦ b) (randomEffectsVec n q.2) m)| :=
      funext fun q ↦ by
        rw [partiallingStat_fin_one]
        simp only [Matrix.mulVec, dotProduct]
    rw [hfun]
    refine continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun l _ ↦ ?_)
    have h1 : Measurable fun q : RandomEffectsSpace n × RandomEffectsSpace n ↦
        ∑ i : Fin (n ^ 2),
          (V j)ᵀ l i * dyadicTreatmentMat X β_D (randomEffectsVec n q.1) i 0 :=
      Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (hD0 i)
    have h2 : Measurable fun q : RandomEffectsSpace n × RandomEffectsSpace n ↦
        ∑ i : Fin (n ^ 2), (V j)ᵀ l i * ∑ m : Fin (n ^ 2),
          M i m * dyadicOutcomeVec X (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) γ
            (fun _ ↦ b) (randomEffectsVec n q.2) m :=
      Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul
        (Finset.measurable_sum Finset.univ fun m _ ↦ measurable_const.mul (hy m))
    exact h1.mul h2
  have hmin : Measurable fun q : RandomEffectsSpace n × RandomEffectsSpace n ↦
      minorizedStat (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) V
        (dyadicOutcomeVec X (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) γ (fun _ ↦ b)
          (randomEffectsVec n q.2)) := by
    have heq : (fun q : RandomEffectsSpace n × RandomEffectsSpace n ↦
        minorizedStat (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) V
          (dyadicOutcomeVec X (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) γ (fun _ ↦ b)
            (randomEffectsVec n q.2))) = fun q ↦ Finset.univ.inf' Finset.univ_nonempty fun j ↦
          partiallingStat (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) (V j)
            (dyadicOutcomeVec X (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) γ
              (fun _ ↦ b) (randomEffectsVec n q.2)) :=
      funext fun q ↦ minorizedStat_def _ _ _
    rw [heq]
    exact measurable_finset_inf' Finset.univ_nonempty fun j _ ↦ by
      simpa only [Matrix.one_mulVec] using hstat j 1
  have hpval : (fun q : RandomEffectsSpace n × RandomEffectsSpace n ↦
      iptPValue (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) V P
        (dyadicOutcomeVec X (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) γ (fun _ ↦ b)
          (randomEffectsVec n q.2))) = fun q ↦ (1 + ∑ k : Fin K,
        if minorizedStat (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) V
            (dyadicOutcomeVec X (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) γ (fun _ ↦ b)
              (randomEffectsVec n q.2)) ≤
          partiallingStat (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) (V k)
            ((P k).mulVec (dyadicOutcomeVec X (dyadicTreatmentMat X β_D (randomEffectsVec n q.1))
              γ (fun _ ↦ b) (randomEffectsVec n q.2))) then (1 : ℝ) else 0) /
        ((K + 1 : ℕ) : ℝ) := by
    ext q; rw [iptPValue_def]
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hpval]
  refine (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)).div_const _
  exact Measurable.ite (measurableSet_le hmin (hstat k (P k))) measurable_const measurable_const

/-- Convergence in probability of conditional tail probabilities on $\Omega_1$ whenever the joint
product-measure probability vanishes: if $(\mu_{1,n} \times \mu_{2,n})(A_n) \to 0$, then for every
$\delta > 0$, $\mu_{1,n}(\{\omega_1 : \delta \le \mu_{2,n}(A_n(\omega_1))\}) \to 0$. -/
theorem tendsto_cond_prob_zero_of_prod_prob_zero
    {Ω₁ Ω₂ : ℕ → Type*} [∀ n, MeasurableSpace (Ω₁ n)] [∀ n, MeasurableSpace (Ω₂ n)]
    (μ₁ : ∀ n, Measure (Ω₁ n)) (μ₂ : ∀ n, Measure (Ω₂ n))
    [∀ n, IsProbabilityMeasure (μ₁ n)] [∀ n, IsProbabilityMeasure (μ₂ n)]
    {A : ∀ n, Set (Ω₁ n × Ω₂ n)} (hA : ∀ n, MeasurableSet (A n))
    (hprod : Tendsto (fun n ↦ ((μ₁ n).prod (μ₂ n)).real (A n)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ (μ₁ n).real {ω₁ : Ω₁ n | δ ≤ (μ₂ n).real (Prod.mk ω₁ ⁻¹' A n)})
      atTop (𝓝 0) := by
  have hle : ∀ n : ℕ, (μ₁ n).real {ω₁ : Ω₁ n | δ ≤ (μ₂ n).real (Prod.mk ω₁ ⁻¹' A n)} ≤
      ((μ₁ n).prod (μ₂ n)).real (A n) / δ := fun n ↦ by
    let f : Ω₁ n → ℝ := fun ω₁ ↦ (μ₂ n).real (Prod.mk ω₁ ⁻¹' A n)
    have hf_meas : Measurable f := (measurable_measure_prodMk_left (hA n)).ennreal_toReal
    have hf_le1 : ∀ ω₁, ‖f ω₁‖ ≤ 1 := fun ω₁ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    have hf_int : Integrable f (μ₁ n) := Integrable.of_bound hf_meas.aestronglyMeasurable 1
      (Eventually.of_forall hf_le1)
    have hmarkov := measureReal_abs_ge_le_integral_abs_div hf_meas hf_int hδ
    have hf_abs : (fun ω₁ ↦ |f ω₁|) = f := funext fun _ ↦ abs_of_nonneg measureReal_nonneg
    have hset_eq : {ω : Ω₁ n | δ ≤ |f ω|} = {ω₁ : Ω₁ n | δ ≤ f ω₁} := by
      ext ω₁; simp only [Set.mem_ofPred_eq]; rw [abs_of_nonneg measureReal_nonneg]
    have hint_eq : (∫ ω₁, f ω₁ ∂(μ₁ n)) = ((μ₁ n).prod (μ₂ n)).real (A n) := by
      have henn : ENNReal.ofReal (∫ ω₁, f ω₁ ∂(μ₁ n)) = ((μ₁ n).prod (μ₂ n)) (A n) := by
        rw [Measure.prod_apply (hA n),
          ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall fun _ ↦
            measureReal_nonneg)]
        refine lintegral_congr fun ω₁ ↦ ?_
        dsimp [f]; rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (μ₂ n) _)]
      have h1 := congrArg ENNReal.toReal henn
      rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg),
        ← measureReal_def] at h1
    rw [hf_abs, hint_eq, hset_eq] at hmarkov
    exact hmarkov
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) hle ?_
  simpa [zero_div] using hprod.div_const δ

/-! ### 2. Type-II Error Union Reduction and Uniform Power Bounds (Theorem 2) -/

private lemma typeII_bad_eq_empty_or_subset_gap {n p r K : ℕ} [NeZero K]
    (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) (β_D γ : Fin p → ℝ) {b : ℝ} (hb : b ≠ 0)
    (P : Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ)
    (V : Fin K → Matrix (Fin (n ^ 2)) (Fin r) ℝ)
    (hV : ∀ k : Fin K, IsPartiallingOutMatrix X (P k * X) (V k))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hn : 1 ≤ n)
    {thr : ℝ} (hthr : thr ≤ (c₀ / 3) * |b| * (n : ℝ) ^ 2) :
    {q : RandomEffectsSpace n × RandomEffectsSpace n |
      1 / ((K + 1 : ℕ) : ℝ) < iptPValue (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) V P
        (dyadicOutcomeVec X (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) γ (fun _ ↦ b)
          (randomEffectsVec n q.2))} ⊆
      (Prod.fst ⁻¹' {ω_e : RandomEffectsSpace n | ∃ j k : Fin K,
        (dotProduct (randomEffectsVec n ω_e)
            ((V j * (V j)ᵀ).mulVec (randomEffectsVec n ω_e)) -
          dotProduct (randomEffectsVec n ω_e)
            ((V k * (V k)ᵀ * P k).mulVec (randomEffectsVec n ω_e))) / ((n : ℝ) ^ 2) < c₀ ∨
        (dotProduct (randomEffectsVec n ω_e)
            ((V j * (V j)ᵀ).mulVec (randomEffectsVec n ω_e)) +
          dotProduct (randomEffectsVec n ω_e)
            ((V k * (V k)ᵀ * P k).mulVec (randomEffectsVec n ω_e))) / ((n : ℝ) ^ 2) < c₀}) ∪
      (⋃ k : Fin K, {q : RandomEffectsSpace n × RandomEffectsSpace n |
        thr ≤ |dotProduct (randomEffectsVec n q.1)
          ((V k * (V k)ᵀ).mulVec (randomEffectsVec n q.2))|}) ∪
      (⋃ k : Fin K, {q : RandomEffectsSpace n × RandomEffectsSpace n |
        thr ≤ |dotProduct (randomEffectsVec n q.1)
          ((V k * (V k)ᵀ * P k).mulVec (randomEffectsVec n q.2))|}) := by
  intro q hq
  by_contra hnot
  simp only [Set.mem_union, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, not_or,
    not_exists, not_le] at hnot
  rcases hnot with ⟨⟨hlow, hu⟩, hp⟩
  have hn_pos : 0 < (n : ℝ) ^ 2 := by positivity
  have hsub : ∀ j k : Fin K, c₀ * (n : ℝ) ^ 2 ≤
      dotProduct (randomEffectsVec n q.1) ((V j * (V j)ᵀ).mulVec (randomEffectsVec n q.1)) -
      dotProduct (randomEffectsVec n q.1)
        ((V k * (V k)ᵀ * P k).mulVec (randomEffectsVec n q.1)) := fun j k ↦
    (le_div_iff₀ hn_pos).mp (le_of_not_gt (hlow j k).1)
  have hadd : ∀ j k : Fin K, c₀ * (n : ℝ) ^ 2 ≤
      dotProduct (randomEffectsVec n q.1) ((V j * (V j)ᵀ).mulVec (randomEffectsVec n q.1)) +
      dotProduct (randomEffectsVec n q.1)
        ((V k * (V k)ᵀ * P k).mulVec (randomEffectsVec n q.1)) := fun j k ↦
    (le_div_iff₀ hn_pos).mp (le_of_not_gt (hlow j k).2)
  exact not_inv_succ_lt_iptPValue_of_gap X β_D γ hb (randomEffectsVec n q.1)
    (randomEffectsVec n q.2) P V hV hc₀ hn_pos hsub hadd (fun j ↦ (hu j).trans_le hthr)
    (fun k ↦ (hp k).trans_le hthr) hq

private lemma measureReal_union_perm_events_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {K : ℕ} [NeZero K]
    {A B : Set Ω} {C D : Fin K → Set Ω} (hsub : A ⊆ B ∪ (⋃ k : Fin K, C k) ∪ (⋃ k : Fin K, D k))
    {ε : ℝ} (hB : μ.real B ≤ ε / 3)
    (hC : ∀ k : Fin K, μ.real (C k) ≤ ε / (3 * (K : ℝ)))
    (hD : ∀ k : Fin K, μ.real (D k) ≤ ε / (3 * (K : ℝ))) :
    μ.real A ≤ ε := by
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hc_sum : ∀ (E : Fin K → Set Ω), (∀ k, μ.real (E k) ≤ ε / (3 * (K : ℝ))) →
      μ.real (⋃ k : Fin K, E k) ≤ ε / 3 := fun E hE ↦ by
    calc μ.real (⋃ k : Fin K, E k)
        = μ.real (⋃ k ∈ (Finset.univ : Finset (Fin K)), E k) := by simp
      _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin K)), μ.real (E k) :=
          MeasureTheory.measureReal_biUnion_finset_le Finset.univ E
      _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin K)), ε / (3 * (K : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ hE k
      _ = ε / 3 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hK_pos.ne']
  calc μ.real A
      ≤ μ.real (B ∪ (⋃ k : Fin K, C k)) + μ.real (⋃ k : Fin K, D k) :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ μ.real B + μ.real (⋃ k : Fin K, C k) + μ.real (⋃ k : Fin K, D k) :=
        add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ ε / 3 + ε / 3 + ε / 3 :=
        add_le_add (add_le_add hB (hc_sum C hC)) (hc_sum D hD)
    _ = ε := by ring

private lemma isZeroMeanLaw_of_model_1 {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ}
    (h : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe) : IsZeroMeanLaw μ_η :=
  ((isRandomEffectsErrorModel_iff _ _ _ _ _ _).mp h).1
private lemma isZeroMeanLaw_of_model_2 {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ}
    (h : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe) : IsZeroMeanLaw μ_ξ :=
  ((isRandomEffectsErrorModel_iff _ _ _ _ _ _).mp h).2.1
private lemma isZeroMeanLaw_of_model_3 {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ}
    (h : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe) : IsZeroMeanLaw μ_ζ :=
  ((isRandomEffectsErrorModel_iff _ _ _ _ _ _).mp h).2.2.1
private lemma isZeroMeanLaw_of_model_4 {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ}
    (h : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe) : IsZeroMeanLaw μ_ηe :=
  ((isRandomEffectsErrorModel_iff _ _ _ _ _ _).mp h).2.2.2.1
private lemma isZeroMeanLaw_of_model_5 {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ}
    (h : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe) : IsZeroMeanLaw μ_ξe :=
  ((isRandomEffectsErrorModel_iff _ _ _ _ _ _).mp h).2.2.2.2.1
private lemma isZeroMeanLaw_of_model_6 {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ}
    (h : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe) : IsZeroMeanLaw μ_ζe :=
  ((isRandomEffectsErrorModel_iff _ _ _ _ _ _).mp h).2.2.2.2.2

private lemma tendsto_cond_iptPValue_zero_of_prod {K : ℕ} [NeZero K]
    {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ}
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe)
    {p : ℕ → ℕ} (X : ∀ n : ℕ, Matrix (Fin (n ^ 2)) (Fin (p n)) ℝ)
    (β_D γ : ∀ n : ℕ, Fin (p n) → ℝ) (b : ℕ → ℝ)
    (π_row π_col : (n : ℕ) → Equiv.Perm (Fin n))
    (V : (n : ℕ) → Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * p n)) ℝ)
    (hprod : Tendsto (fun n : ℕ ↦ ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
      (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)).real
      {q | 1 / ((K + 1 : ℕ) : ℝ) <
        iptPValue (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n q.1)) (V n)
          (fun k ↦ dyadicPermMat (algConstructPerm K (π_row n) k.succ)
            (algConstructPerm K (π_col n) k.succ))
          (dyadicOutcomeVec (X n) (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n q.1))
            (γ n) (fun _ ↦ b n) (randomEffectsVec n q.2))}) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).real
      {ω_e | δ ≤ (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ).real
        {ω_ε | 1 / ((K + 1 : ℕ) : ℝ) <
          iptPValue (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n ω_e)) (V n)
            (fun k ↦ dyadicPermMat (algConstructPerm K (π_row n) k.succ)
              (algConstructPerm K (π_col n) k.succ))
            (dyadicOutcomeVec (X n) (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n ω_e))
              (γ n) (fun _ ↦ b n) (randomEffectsVec n ω_ε))}}) atTop (𝓝 0) := by
  let _ := (isZeroMeanLaw_of_model_1 hMod).isProbabilityMeasure
  let _ := (isZeroMeanLaw_of_model_2 hMod).isProbabilityMeasure
  let _ := (isZeroMeanLaw_of_model_3 hMod).isProbabilityMeasure
  let _ := (isZeroMeanLaw_of_model_4 hMod).isProbabilityMeasure
  let _ := (isZeroMeanLaw_of_model_5 hMod).isProbabilityMeasure
  let _ := (isZeroMeanLaw_of_model_6 hMod).isProbabilityMeasure
  exact tendsto_cond_prob_zero_of_prod_prob_zero
    (fun n ↦ randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe)
    (fun n ↦ randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)
    (fun n ↦ (measurableSet_lt measurable_const
      (measurable_iptPValue_randomEffects (X n) (β_D n) (γ n) (b n) (V n) _)))
    hprod hδ

private lemma measureReal_prod_preimage_fst
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
    {S : Set Ω₁} : (μ₁.prod μ₂).real (Prod.fst ⁻¹' S) = μ₁.real S := by
  have h : Prod.fst ⁻¹' S = S ×ˢ (Set.univ : Set Ω₂) := by ext p; simp
  rw [h, measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]

/-- Uniform eventual type-II error bound for `t ∈ [0, 1)` under `IsErrorMomentFinite` and
arbitrary two-way permutations with `|tr(P_k)| ≤ B`. -/
theorem eventually_thm2_typeII_lt_of_abs_trace_le_of_lt_one {K : ℕ} [NeZero K]
    {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {t κ m_gap B c_β ε_prob : ℝ}
    (hm : 0 < m_gap) (hB : 0 ≤ B) (hc_β : 0 < c_β) (hε : 0 < ε_prob)
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsErrorMomentFinite μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe t κ) (ht1 : t < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ), (max (2 / κ) 2 + m_gap) * (p : ℝ) < (n : ℝ) →
      ∀ (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) (β_D γ : Fin p → ℝ) {b : ℝ},
        c_β * (n : ℝ) ^ (-(t / (1 + t))) ≤ |b| →
      ∀ (V : Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * p)) ℝ)
        (π σ : Fin K → Equiv.Perm (Fin n)),
        (∀ k : Fin K, IsPartiallingOutMatrix X (dyadicPermMatrix (π k) (σ k) X) (V k)) →
        (∀ k : Fin K, |(dyadicPermMat (π k) (σ k)).trace| ≤ B) →
        ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
          (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)).real
          {q | 1 / ((K + 1 : ℕ) : ℝ) <
            iptPValue (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) V
              (fun k ↦ dyadicPermMat (π k) (σ k))
              (dyadicOutcomeVec X (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) γ
                (fun _ ↦ b) (randomEffectsVec n q.2))} ≤ ε_prob := by
  let _ := (isZeroMeanLaw_of_model_1 hMod).isProbabilityMeasure;
    let _ := (isZeroMeanLaw_of_model_2 hMod).isProbabilityMeasure;
    let _ := (isZeroMeanLaw_of_model_3 hMod).isProbabilityMeasure;
    let _ := (isZeroMeanLaw_of_model_4 hMod).isProbabilityMeasure;
    let _ := (isZeroMeanLaw_of_model_5 hMod).isProbabilityMeasure;
    let _ := (isZeroMeanLaw_of_model_6 hMod).isProbabilityMeasure
  rcases (isErrorMomentFinite_iff μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe t κ).mp hMom with
    ⟨ht, _, _, _, hCov⟩
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  let c₀ := lemma2LowerBound κ m_gap μ_ηe μ_ξe
  have hc₀ : 0 < c₀ := lemma2LowerBound_pos hm hCov
  let δ := (c₀ * c_β) / 4
  have hδ : 0 < δ := by positivity
  let ε₁ := ε_prob / (3 * (K : ℝ))
  have hε₁ : 0 < ε₁ := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_lemma2_low_bound_of_abs_trace_le (K := K) hm hB
      (isZeroMeanLaw_of_model_4 hMod) (isZeroMeanLaw_of_model_5 hMod)
      (isZeroMeanLaw_of_model_6 hMod) hCov (div_pos hε zero_lt_three),
    eventually_lemma1_upp_bound_lt_one hMod hMom ht1 hδ hε₁]
    with n hn1 hlow hupp p hp X β_D γ b hb V π σ hV htr
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hb_ne : b ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hb)
  have hV' : ∀ k : Fin K, IsPartiallingOutMatrix X (dyadicPermMat (π k) (σ k) * X) (V k) :=
    fun k ↦ by simpa [dyadicPermMat_mul] using hV k
  have hthr : δ * (n : ℝ) ^ ((2 + t) / (1 + t)) ≤ (c₀ / 3) * |b| * (n : ℝ) ^ 2 := by
    have ht1_ne : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have hpow : (n : ℝ) ^ (-(t / (1 + t))) * (n : ℝ) ^ (2 : ℝ) =
        (n : ℝ) ^ ((2 + t) / (1 + t)) := by
      rw [← Real.rpow_add hn_pos]; congr 1; field_simp [ht1_ne]; ring
    have hmul : (c₀ / 3) * (c_β * (n : ℝ) ^ (-(t / (1 + t)))) * (n : ℝ) ^ 2 ≤
        (c₀ / 3) * |b| * (n : ℝ) ^ 2 := by
      gcongr
    have hlhs : (c₀ / 3) * (c_β * (n : ℝ) ^ (-(t / (1 + t)))) * (n : ℝ) ^ 2 =
        ((c₀ * c_β) / 3) * (n : ℝ) ^ ((2 + t) / (1 + t)) := by
      rw [← Real.rpow_natCast (n : ℝ) 2]
      calc (c₀ / 3) * (c_β * (n : ℝ) ^ (-(t / (1 + t)))) * (n : ℝ) ^ (2 : ℝ)
          = ((c₀ * c_β) / 3) * ((n : ℝ) ^ (-(t / (1 + t))) * (n : ℝ) ^ (2 : ℝ)) := by ring
        _ = ((c₀ * c_β) / 3) * (n : ℝ) ^ ((2 + t) / (1 + t)) := by rw [hpow]
    rw [hlhs] at hmul
    have hδ_le : δ * (n : ℝ) ^ ((2 + t) / (1 + t)) ≤
        ((c₀ * c_β) / 3) * (n : ℝ) ^ ((2 + t) / (1 + t)) := by
      dsimp [δ]; gcongr; linarith [mul_pos hc₀ hc_β]
    exact hδ_le.trans hmul
  have hsub := typeII_bad_eq_empty_or_subset_gap X β_D γ hb_ne
    (fun k ↦ dyadicPermMat (π k) (σ k)) V hV' hc₀ hn1 hthr
  refine measureReal_union_perm_events_le _ hsub ?_ (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [measureReal_prod_preimage_fst]
    exact hlow p hp V (fun k ↦ (hV k).transpose_mul_self) π σ htr
  · exact hupp (n ^ 2 - 2 * p) (V k) (hV k).transpose_mul_self
  · rw [measureReal_prod_perm_proj_ge_eq]
    exact hupp (n ^ 2 - 2 * p) (V k) (hV k).transpose_mul_self

/-- Uniform eventual type-II error bound for `t = 1` under `IsErrorMomentFinite` and arbitrary
two-way permutations with `|tr(P_k)| ≤ B`. -/
theorem eventually_thm2_typeII_lt_of_abs_trace_le_of_eq_one {K : ℕ} [NeZero K]
    {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {κ m_gap B ε_prob : ℝ}
    (hm : 0 < m_gap) (hB : 0 ≤ B) (hε : 0 < ε_prob)
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsErrorMomentFinite μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe 1 κ) :
    ∃ M₀ > 0, ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ), (max (2 / κ) 2 + m_gap) * (p : ℝ) < (n : ℝ) →
      ∀ (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) (β_D γ : Fin p → ℝ) {b : ℝ},
        M₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |b| →
      ∀ (V : Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * p)) ℝ)
        (π σ : Fin K → Equiv.Perm (Fin n)),
        (∀ k : Fin K, IsPartiallingOutMatrix X (dyadicPermMatrix (π k) (σ k) X) (V k)) →
        (∀ k : Fin K, |(dyadicPermMat (π k) (σ k)).trace| ≤ B) →
        ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
          (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)).real
          {q | 1 / ((K + 1 : ℕ) : ℝ) <
            iptPValue (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) V
              (fun k ↦ dyadicPermMat (π k) (σ k))
              (dyadicOutcomeVec X (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) γ
                (fun _ ↦ b) (randomEffectsVec n q.2))} ≤ ε_prob := by
  have h1 := (isZeroMeanLaw_of_model_1 hMod).isProbabilityMeasure
  have h2 := (isZeroMeanLaw_of_model_2 hMod).isProbabilityMeasure
  have h3 := (isZeroMeanLaw_of_model_3 hMod).isProbabilityMeasure
  have h4 := (isZeroMeanLaw_of_model_4 hMod).isProbabilityMeasure
  have h5 := (isZeroMeanLaw_of_model_5 hMod).isProbabilityMeasure
  have h6 := (isZeroMeanLaw_of_model_6 hMod).isProbabilityMeasure
  rcases (isErrorMomentFinite_iff μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe 1 κ).mp hMom with
    ⟨_, _, _, _, hCov⟩
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  let c₀ := lemma2LowerBound κ m_gap μ_ηe μ_ξe
  have hc₀ : 0 < c₀ := lemma2LowerBound_pos hm hCov
  let ε₁ := ε_prob / (3 * (K : ℝ))
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨M, hM, hupp⟩ := eventually_lemma1_upp_bound_eq_one hMod hMom hε₁
  refine ⟨3 * M / c₀, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_lemma2_low_bound_of_abs_trace_le (K := K) hm hB
      (isZeroMeanLaw_of_model_4 hMod) (isZeroMeanLaw_of_model_5 hMod)
      (isZeroMeanLaw_of_model_6 hMod) hCov (div_pos hε zero_lt_three), hupp]
    with n hn1 hlow hupp_n p hp X β_D γ b hb V π σ hV htr
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hM₀_pos : 0 < 3 * M / c₀ := by positivity
  have hb_ne : b ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hb)
  have hV' : ∀ k : Fin K, IsPartiallingOutMatrix X (dyadicPermMat (π k) (σ k) * X) (V k) :=
    fun k ↦ by simpa [dyadicPermMat_mul] using hV k
  have hthr : M * (n : ℝ) ^ (3 / 2 : ℝ) ≤ (c₀ / 3) * |b| * (n : ℝ) ^ 2 := by
    have hpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hmul : (c₀ / 3) * ((3 * M / c₀) * (n : ℝ) ^ (-(1 / 2 : ℝ))) * (n : ℝ) ^ 2 ≤
        (c₀ / 3) * |b| * (n : ℝ) ^ 2 := by gcongr
    have hlhs : (c₀ / 3) * ((3 * M / c₀) * (n : ℝ) ^ (-(1 / 2 : ℝ))) * (n : ℝ) ^ 2 =
        M * (n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (n : ℝ) 2]
      calc (c₀ / 3) * ((3 * M / c₀) * (n : ℝ) ^ (-(1 / 2 : ℝ))) * (n : ℝ) ^ (2 : ℝ)
          = ((c₀ / 3) * (3 * M / c₀)) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (2 : ℝ)) := by ring
        _ = M * (n : ℝ) ^ (3 / 2 : ℝ) := by rw [hpow]; field_simp [hc₀.ne']
    rwa [hlhs] at hmul
  have hsub := typeII_bad_eq_empty_or_subset_gap X β_D γ hb_ne
    (fun k ↦ dyadicPermMat (π k) (σ k)) V hV' hc₀ hn1 hthr
  refine measureReal_union_perm_events_le _ hsub ?_ (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [measureReal_prod_preimage_fst]
    exact hlow p hp V (fun k ↦ (hV k).transpose_mul_self) π σ htr
  · exact hupp_n (n ^ 2 - 2 * p) (V k) (hV k).transpose_mul_self
  · rw [measureReal_prod_perm_proj_ge_eq]
    exact hupp_n (n ^ 2 - 2 * p) (V k) (hV k).transpose_mul_self

/-- Uniform eventual type-II error bound for `algConstructPerm` when $t \in [0, 1)$, valid for
all $n$ without assuming $(K + 1) \mid n$. -/
theorem eventually_thm2_typeII_lt_of_lt_one {K : ℕ} [NeZero K]
    {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {t κ m_gap c_β ε_prob : ℝ}
    (hm : 0 < m_gap) (hc_β : 0 < c_β) (hε : 0 < ε_prob)
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsErrorMomentFinite μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe t κ) (ht1 : t < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ), (max (2 / κ) 2 + m_gap) * (p : ℝ) < (n : ℝ) →
      ∀ (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) (β_D γ : Fin p → ℝ) {b : ℝ},
        c_β * (n : ℝ) ^ (-(t / (1 + t))) ≤ |b| →
      ∀ (π_row π_col : Equiv.Perm (Fin n))
        (V : Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * p)) ℝ),
        (∀ k : Fin K, IsPartiallingOutMatrix X (dyadicPermMatrix
          (algConstructPerm K π_row k.succ) (algConstructPerm K π_col k.succ) X) (V k)) →
        ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
          (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)).real
          {q | 1 / ((K + 1 : ℕ) : ℝ) <
            iptPValue (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) V
              (fun k ↦ dyadicPermMat (algConstructPerm K π_row k.succ)
                (algConstructPerm K π_col k.succ))
              (dyadicOutcomeVec X (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) γ
                (fun _ ↦ b) (randomEffectsVec n q.2))} ≤ ε_prob := by
  filter_upwards [eventually_thm2_typeII_lt_of_abs_trace_le_of_lt_one (K := K) (B := (K : ℝ) ^ 2)
    hm (sq_nonneg _) hc_β hε hMod hMom ht1] with n hn p hp X β_D γ b hb π_row π_col V hV
  exact hn p hp X β_D γ hb V (fun k ↦ algConstructPerm K π_row k.succ)
    (fun k ↦ algConstructPerm K π_col k.succ) hV
    (fun k ↦ abs_trace_dyadicPermMat_algConstructPerm_le π_row π_col k)

/-- Uniform eventual type-II error bound for `algConstructPerm` when $t = 1$, valid for all $n$
without assuming $(K + 1) \mid n$. -/
theorem eventually_thm2_typeII_lt_of_eq_one {K : ℕ} [NeZero K]
    {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {κ m_gap ε_prob : ℝ}
    (hm : 0 < m_gap) (hε : 0 < ε_prob)
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsErrorMomentFinite μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe 1 κ) :
    ∃ M₀ > 0, ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ), (max (2 / κ) 2 + m_gap) * (p : ℝ) < (n : ℝ) →
      ∀ (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) (β_D γ : Fin p → ℝ) {b : ℝ},
        M₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |b| →
      ∀ (π_row π_col : Equiv.Perm (Fin n))
        (V : Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * p)) ℝ),
        (∀ k : Fin K, IsPartiallingOutMatrix X (dyadicPermMatrix
          (algConstructPerm K π_row k.succ) (algConstructPerm K π_col k.succ) X) (V k)) →
        ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
          (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)).real
          {q | 1 / ((K + 1 : ℕ) : ℝ) <
            iptPValue (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) V
              (fun k ↦ dyadicPermMat (algConstructPerm K π_row k.succ)
                (algConstructPerm K π_col k.succ))
              (dyadicOutcomeVec X (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) γ
                (fun _ ↦ b) (randomEffectsVec n q.2))} ≤ ε_prob := by
  obtain ⟨M₀, hM₀, hev⟩ := eventually_thm2_typeII_lt_of_abs_trace_le_of_eq_one (K := K)
    (B := (K : ℝ) ^ 2) hm (sq_nonneg _) hε hMod hMom
  exact ⟨M₀, hM₀, hev.mono fun n hn p hp X β_D γ b hb π_row π_col V hV ↦ hn p hp X β_D γ hb V
    (fun k ↦ algConstructPerm K π_row k.succ) (fun k ↦ algConstructPerm K π_col k.succ) hV
    (fun k ↦ abs_trace_dyadicPermMat_algConstructPerm_le π_row π_col k)⟩

private lemma tendsto_zero_of_eventually_le_prob {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hev : ∀ ε > 0, ∀ᶠ n in atTop, f n ≤ ε) : Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hev (ε / 2) (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf n)]; linarith

/-- Theorem 2 ($t \in [0, 1)$ under `IsErrorMomentFinite`): type-II error
converges to $0$ under $|\beta_n| = \Omega(n^{-t/(1+t)})$. -/
theorem thm2_power_lt_one_finite {K : ℕ} [NeZero K]
    {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {t κ m_gap : ℝ} (hm : 0 < m_gap)
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsErrorMomentFinite μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe t κ) (ht1 : t < 1)
    {p : ℕ → ℕ} (hp : ∀ᶠ n : ℕ in atTop, (max (2 / κ) 2 + m_gap) * (p n : ℝ) < (n : ℝ))
    (X : ∀ n : ℕ, Matrix (Fin (n ^ 2)) (Fin (p n)) ℝ)
    (β_D γ : ∀ n : ℕ, Fin (p n) → ℝ)
    {b : ℕ → ℝ} {c_β : ℝ} (hc_β : 0 < c_β)
    (hb : ∀ᶠ n : ℕ in atTop, c_β * (n : ℝ) ^ (-(t / (1 + t))) ≤ |b n|)
    (π_row π_col : (n : ℕ) → Equiv.Perm (Fin n))
    (V : (n : ℕ) → Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * p n)) ℝ)
    (hV : ∀ n : ℕ, ∀ k : Fin K, IsPartiallingOutMatrix (X n) (dyadicPermMatrix
      (algConstructPerm K (π_row n) k.succ) (algConstructPerm K (π_col n) k.succ) (X n)) (V n k)) :
    Tendsto (fun n : ℕ ↦ ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
      (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)).real
      {q | 1 / ((K + 1 : ℕ) : ℝ) <
        iptPValue (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n q.1)) (V n)
          (fun k ↦ dyadicPermMat (algConstructPerm K (π_row n) k.succ)
            (algConstructPerm K (π_col n) k.succ))
          (dyadicOutcomeVec (X n) (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n q.1))
            (γ n) (fun _ ↦ b n) (randomEffectsVec n q.2))}) atTop (𝓝 0) :=
  tendsto_zero_of_eventually_le_prob (fun _ ↦ measureReal_nonneg) fun _ hε ↦ by
    filter_upwards [hp, hb, eventually_thm2_typeII_lt_of_lt_one (K := K) hm hc_β hε hMod hMom ht1]
      with n hpn hbn hn
    exact hn (p n) hpn (X n) (β_D n) (γ n) hbn (π_row n) (π_col n) (V n) (hV n)

/-- Theorem 2 ($t \in [0, 1)$ under `IsErrorMomentAssumption`). -/
theorem thm2_power_lt_one {K : ℕ} [NeZero K]
    {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {t κ m_gap : ℝ} (hm : 0 < m_gap)
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsErrorMomentAssumption μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe t κ) (ht1 : t < 1)
    {p : ℕ → ℕ} (hp : ∀ᶠ n : ℕ in atTop, (max (2 / κ) 2 + m_gap) * (p n : ℝ) < (n : ℝ))
    (X : ∀ n : ℕ, Matrix (Fin (n ^ 2)) (Fin (p n)) ℝ)
    (β_D γ : ∀ n : ℕ, Fin (p n) → ℝ)
    {b : ℕ → ℝ} {c_β : ℝ} (hc_β : 0 < c_β)
    (hb : ∀ᶠ n : ℕ in atTop, c_β * (n : ℝ) ^ (-(t / (1 + t))) ≤ |b n|)
    (π_row π_col : (n : ℕ) → Equiv.Perm (Fin n))
    (V : (n : ℕ) → Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * p n)) ℝ)
    (hV : ∀ n : ℕ, ∀ k : Fin K, IsPartiallingOutMatrix (X n) (dyadicPermMatrix
      (algConstructPerm K (π_row n) k.succ) (algConstructPerm K (π_col n) k.succ) (X n)) (V n k)) :
    Tendsto (fun n : ℕ ↦ ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
      (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)).real
      {q | 1 / ((K + 1 : ℕ) : ℝ) <
        iptPValue (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n q.1)) (V n)
          (fun k ↦ dyadicPermMat (algConstructPerm K (π_row n) k.succ)
            (algConstructPerm K (π_col n) k.succ))
          (dyadicOutcomeVec (X n) (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n q.1))
            (γ n) (fun _ ↦ b n) (randomEffectsVec n q.2))}) atTop (𝓝 0) :=
  thm2_power_lt_one_finite hm hMod hMom.toFinite ht1 hp X β_D γ hc_β hb π_row π_col V hV

/-- Theorem 2 ($t = 1$ under `IsErrorMomentFinite`): type-II error converges
to $0$ under $|\beta_n| = \omega(n^{-1/2})$. -/
theorem thm2_power_eq_one_finite {K : ℕ} [NeZero K]
    {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {κ m_gap : ℝ} (hm : 0 < m_gap)
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsErrorMomentFinite μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe 1 κ)
    {p : ℕ → ℕ} (hp : ∀ᶠ n : ℕ in atTop, (max (2 / κ) 2 + m_gap) * (p n : ℝ) < (n : ℝ))
    (X : ∀ n : ℕ, Matrix (Fin (n ^ 2)) (Fin (p n)) ℝ)
    (β_D γ : ∀ n : ℕ, Fin (p n) → ℝ) {b : ℕ → ℝ}
    (hb : ∀ M₀ > 0, ∀ᶠ n : ℕ in atTop, M₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |b n|)
    (π_row π_col : (n : ℕ) → Equiv.Perm (Fin n))
    (V : (n : ℕ) → Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * p n)) ℝ)
    (hV : ∀ n : ℕ, ∀ k : Fin K, IsPartiallingOutMatrix (X n) (dyadicPermMatrix
      (algConstructPerm K (π_row n) k.succ) (algConstructPerm K (π_col n) k.succ) (X n)) (V n k)) :
    Tendsto (fun n : ℕ ↦ ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
      (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)).real
      {q | 1 / ((K + 1 : ℕ) : ℝ) <
        iptPValue (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n q.1)) (V n)
          (fun k ↦ dyadicPermMat (algConstructPerm K (π_row n) k.succ)
            (algConstructPerm K (π_col n) k.succ))
          (dyadicOutcomeVec (X n) (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n q.1))
            (γ n) (fun _ ↦ b n) (randomEffectsVec n q.2))}) atTop (𝓝 0) :=
  tendsto_zero_of_eventually_le_prob (fun _ ↦ measureReal_nonneg) fun _ hε ↦ by
    obtain ⟨M₀, hM₀, hev⟩ := eventually_thm2_typeII_lt_of_eq_one (K := K) hm hε hMod hMom
    filter_upwards [hp, hb M₀ hM₀, hev] with n hpn hbn hn
    exact hn (p n) hpn (X n) (β_D n) (γ n) hbn (π_row n) (π_col n) (V n) (hV n)

/-- Theorem 2 ($t = 1$ under `IsErrorMomentAssumption`). -/
theorem thm2_power_eq_one {K : ℕ} [NeZero K]
    {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {κ m_gap : ℝ} (hm : 0 < m_gap)
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsErrorMomentAssumption μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe 1 κ)
    {p : ℕ → ℕ} (hp : ∀ᶠ n : ℕ in atTop, (max (2 / κ) 2 + m_gap) * (p n : ℝ) < (n : ℝ))
    (X : ∀ n : ℕ, Matrix (Fin (n ^ 2)) (Fin (p n)) ℝ)
    (β_D γ : ∀ n : ℕ, Fin (p n) → ℝ) {b : ℕ → ℝ}
    (hb : ∀ M₀ > 0, ∀ᶠ n : ℕ in atTop, M₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |b n|)
    (π_row π_col : (n : ℕ) → Equiv.Perm (Fin n))
    (V : (n : ℕ) → Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * p n)) ℝ)
    (hV : ∀ n : ℕ, ∀ k : Fin K, IsPartiallingOutMatrix (X n) (dyadicPermMatrix
      (algConstructPerm K (π_row n) k.succ) (algConstructPerm K (π_col n) k.succ) (X n)) (V n k)) :
    Tendsto (fun n : ℕ ↦ ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
      (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ)).real
      {q | 1 / ((K + 1 : ℕ) : ℝ) <
        iptPValue (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n q.1)) (V n)
          (fun k ↦ dyadicPermMat (algConstructPerm K (π_row n) k.succ)
            (algConstructPerm K (π_col n) k.succ))
          (dyadicOutcomeVec (X n) (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n q.1))
            (γ n) (fun _ ↦ b n) (randomEffectsVec n q.2))}) atTop (𝓝 0) :=
  thm2_power_eq_one_finite hm hMod hMom.toFinite hp X β_D γ hb π_row π_col V hV

/-- Divisibility-subsequence specialization of `thm2_power_lt_one` for $(K + 1) \mid n_m$
(`arxiv_v2.tex:411`). -/
theorem thm2_power_subseq_dvd_lt_one {K : ℕ} [NeZero K]
    {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {t κ m_gap : ℝ} (hm : 0 < m_gap)
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsErrorMomentAssumption μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe t κ) (ht1 : t < 1)
    {n_seq : ℕ → ℕ} (hn_top : Tendsto n_seq atTop atTop)
    (hdvd : ∀ m : ℕ, (K + 1) ∣ n_seq m)
    {p : ℕ → ℕ} (hp : ∀ᶠ m : ℕ in atTop, (max (2 / κ) 2 + m_gap) * (p m : ℝ) < (n_seq m : ℝ))
    (X : ∀ m : ℕ, Matrix (Fin ((n_seq m) ^ 2)) (Fin (p m)) ℝ)
    (β_D γ : ∀ m : ℕ, Fin (p m) → ℝ)
    {b : ℕ → ℝ} {c_β : ℝ} (hc_β : 0 < c_β)
    (hb : ∀ᶠ m : ℕ in atTop, c_β * (n_seq m : ℝ) ^ (-(t / (1 + t))) ≤ |b m|)
    (π_row π_col : ∀ m : ℕ, Equiv.Perm (Fin (n_seq m)))
    (V : ∀ m : ℕ, Fin K → Matrix (Fin ((n_seq m) ^ 2)) (Fin ((n_seq m) ^ 2 - 2 * p m)) ℝ)
    (hV : ∀ m : ℕ, ∀ k : Fin K, IsPartiallingOutMatrix (X m) (dyadicPermMatrix
      (algConstructPerm K (π_row m) k.succ) (algConstructPerm K (π_col m) k.succ) (X m)) (V m k)) :
    Tendsto (fun m : ℕ ↦ ((randomEffectsMeasure (n := n_seq m) μ_ηe μ_ξe μ_ζe).prod
      (randomEffectsMeasure (n := n_seq m) μ_η μ_ξ μ_ζ)).real
      {q | 1 / ((K + 1 : ℕ) : ℝ) <
        iptPValue (dyadicTreatmentMat (X m) (β_D m) (randomEffectsVec (n_seq m) q.1)) (V m)
          (fun k ↦ dyadicPermMat (algConstructPerm K (π_row m) k.succ)
            (algConstructPerm K (π_col m) k.succ))
          (dyadicOutcomeVec (X m)
            (dyadicTreatmentMat (X m) (β_D m) (randomEffectsVec (n_seq m) q.1))
            (γ m) (fun _ ↦ b m) (randomEffectsVec (n_seq m) q.2))}) atTop (𝓝 0) :=
  tendsto_zero_of_eventually_le_prob (fun _ ↦ measureReal_nonneg) fun _ hε ↦ by
    filter_upwards [hp, hb, hn_top.eventually
      (eventually_thm2_typeII_lt_of_abs_trace_le_of_lt_one (K := K) (B := 0)
        hm le_rfl hc_β hε hMod hMom.toFinite ht1)]
      with m hpm hbm hm'
    exact hm' (p m) hpm (X m) (β_D m) (γ m) hbm (V m)
      (fun k ↦ algConstructPerm K (π_row m) k.succ) (fun k ↦ algConstructPerm K (π_col m) k.succ)
      (hV m) (fun k ↦ by rw [trace_dyadicPermMat_algConstructPerm_eq_zero (hdvd m)]; simp)

/-- Divisibility-subsequence specialization of `thm2_power_eq_one` for $(K + 1) \mid n_m$
(`arxiv_v2.tex:411`). -/
theorem thm2_power_subseq_dvd_eq_one {K : ℕ} [NeZero K]
    {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {κ m_gap : ℝ} (hm : 0 < m_gap)
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsErrorMomentAssumption μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe 1 κ)
    {n_seq : ℕ → ℕ} (hn_top : Tendsto n_seq atTop atTop)
    (hdvd : ∀ m : ℕ, (K + 1) ∣ n_seq m)
    {p : ℕ → ℕ} (hp : ∀ᶠ m : ℕ in atTop, (max (2 / κ) 2 + m_gap) * (p m : ℝ) < (n_seq m : ℝ))
    (X : ∀ m : ℕ, Matrix (Fin ((n_seq m) ^ 2)) (Fin (p m)) ℝ)
    (β_D γ : ∀ m : ℕ, Fin (p m) → ℝ) {b : ℕ → ℝ}
    (hb : ∀ M₀ > 0, ∀ᶠ m : ℕ in atTop, M₀ * (n_seq m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |b m|)
    (π_row π_col : ∀ m : ℕ, Equiv.Perm (Fin (n_seq m)))
    (V : ∀ m : ℕ, Fin K → Matrix (Fin ((n_seq m) ^ 2)) (Fin ((n_seq m) ^ 2 - 2 * p m)) ℝ)
    (hV : ∀ m : ℕ, ∀ k : Fin K, IsPartiallingOutMatrix (X m) (dyadicPermMatrix
      (algConstructPerm K (π_row m) k.succ) (algConstructPerm K (π_col m) k.succ) (X m)) (V m k)) :
    Tendsto (fun m : ℕ ↦ ((randomEffectsMeasure (n := n_seq m) μ_ηe μ_ξe μ_ζe).prod
      (randomEffectsMeasure (n := n_seq m) μ_η μ_ξ μ_ζ)).real
      {q | 1 / ((K + 1 : ℕ) : ℝ) <
        iptPValue (dyadicTreatmentMat (X m) (β_D m) (randomEffectsVec (n_seq m) q.1)) (V m)
          (fun k ↦ dyadicPermMat (algConstructPerm K (π_row m) k.succ)
            (algConstructPerm K (π_col m) k.succ))
          (dyadicOutcomeVec (X m)
            (dyadicTreatmentMat (X m) (β_D m) (randomEffectsVec (n_seq m) q.1))
            (γ m) (fun _ ↦ b m) (randomEffectsVec (n_seq m) q.2))}) atTop (𝓝 0) :=
  tendsto_zero_of_eventually_le_prob (fun _ ↦ measureReal_nonneg) fun _ hε ↦ by
    obtain ⟨M₀, hM₀, hev⟩ := eventually_thm2_typeII_lt_of_abs_trace_le_of_eq_one (K := K) (B := 0)
      hm le_rfl hε hMod hMom.toFinite
    filter_upwards [hp, hb M₀ hM₀, hn_top.eventually hev] with m hpm hbm hm'
    exact hm' (p m) hpm (X m) (β_D m) (γ m) hbm (V m)
      (fun k ↦ algConstructPerm K (π_row m) k.succ) (fun k ↦ algConstructPerm K (π_col m) k.succ)
      (hV m) (fun k ↦ by rw [trace_dyadicPermMat_algConstructPerm_eq_zero (hdvd m)]; simp)

/-- Conditional-in-probability form of Theorem 2 for $t \in [0, 1)$: given $(\mathbf{X},
\mathbf{D})$, $\mathbb{P}(\mathrm{pval} > \frac{1}{K+1} \mid \mathbf{X}, \mathbf{D}) \to_p 0$. -/
theorem thm2_power_cond_lt_one {K : ℕ} [NeZero K]
    {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {t κ m_gap : ℝ} (hm : 0 < m_gap)
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsErrorMomentAssumption μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe t κ) (ht1 : t < 1)
    {p : ℕ → ℕ} (hp : ∀ᶠ n : ℕ in atTop, (max (2 / κ) 2 + m_gap) * (p n : ℝ) < (n : ℝ))
    (X : ∀ n : ℕ, Matrix (Fin (n ^ 2)) (Fin (p n)) ℝ)
    (β_D γ : ∀ n : ℕ, Fin (p n) → ℝ) {b : ℕ → ℝ} {c_β : ℝ} (hc_β : 0 < c_β)
    (hb : ∀ᶠ n : ℕ in atTop, c_β * (n : ℝ) ^ (-(t / (1 + t))) ≤ |b n|)
    (π_row π_col : (n : ℕ) → Equiv.Perm (Fin n))
    (V : (n : ℕ) → Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * p n)) ℝ)
    (hV : ∀ n : ℕ, ∀ k : Fin K, IsPartiallingOutMatrix (X n) (dyadicPermMatrix
      (algConstructPerm K (π_row n) k.succ) (algConstructPerm K (π_col n) k.succ) (X n)) (V n k))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).real
      {ω_e | δ ≤ (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ).real
        {ω_ε | 1 / ((K + 1 : ℕ) : ℝ) <
          iptPValue (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n ω_e)) (V n)
            (fun k ↦ dyadicPermMat (algConstructPerm K (π_row n) k.succ)
              (algConstructPerm K (π_col n) k.succ))
            (dyadicOutcomeVec (X n) (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n ω_e))
              (γ n) (fun _ ↦ b n) (randomEffectsVec n ω_ε))}}) atTop (𝓝 0) :=
  tendsto_cond_iptPValue_zero_of_prod hMod X β_D γ b π_row π_col V
    (thm2_power_lt_one hm hMod hMom ht1 hp X β_D γ hc_β hb π_row π_col V hV) hδ

/-- Conditional-in-probability form of Theorem 2 for $t = 1$: given $(\mathbf{X}, \mathbf{D})$,
$\mathbb{P}(\mathrm{pval} > \frac{1}{K+1} \mid \mathbf{X}, \mathbf{D}) \to_p 0$. -/
theorem thm2_power_cond_eq_one {K : ℕ} [NeZero K]
    {μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {κ m_gap : ℝ} (hm : 0 < m_gap)
    (hMod : IsRandomEffectsErrorModel μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsErrorMomentAssumption μ_η μ_ξ μ_ζ μ_ηe μ_ξe μ_ζe 1 κ)
    {p : ℕ → ℕ} (hp : ∀ᶠ n : ℕ in atTop, (max (2 / κ) 2 + m_gap) * (p n : ℝ) < (n : ℝ))
    (X : ∀ n : ℕ, Matrix (Fin (n ^ 2)) (Fin (p n)) ℝ)
    (β_D γ : ∀ n : ℕ, Fin (p n) → ℝ) {b : ℕ → ℝ}
    (hb : ∀ M₀ > 0, ∀ᶠ n : ℕ in atTop, M₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |b n|)
    (π_row π_col : (n : ℕ) → Equiv.Perm (Fin n))
    (V : (n : ℕ) → Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * p n)) ℝ)
    (hV : ∀ n : ℕ, ∀ k : Fin K, IsPartiallingOutMatrix (X n) (dyadicPermMatrix
      (algConstructPerm K (π_row n) k.succ) (algConstructPerm K (π_col n) k.succ) (X n)) (V n k))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).real
      {ω_e | δ ≤ (randomEffectsMeasure (n := n) μ_η μ_ξ μ_ζ).real
        {ω_ε | 1 / ((K + 1 : ℕ) : ℝ) <
          iptPValue (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n ω_e)) (V n)
            (fun k ↦ dyadicPermMat (algConstructPerm K (π_row n) k.succ)
              (algConstructPerm K (π_col n) k.succ))
            (dyadicOutcomeVec (X n) (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n ω_e))
              (γ n) (fun _ ↦ b n) (randomEffectsVec n ω_ε))}}) atTop (𝓝 0) :=
  tendsto_cond_iptPValue_zero_of_prod hMod X β_D γ b π_row π_col V
    (thm2_power_eq_one hm hMod hMom hp X β_D γ hb π_row π_col V hV) hδ

/-! ### 3. Improved Detection Rates Under Cell-Only Errors (Theorem 3, $\eta = \xi = 0$) -/

/-- Uniform eventual type-II error bound in the cell-only specialization ($\mu_\eta = \mu_\xi =
\delta_0$) for $t \in [0, 1)$ at threshold $n^{-2t/(1+t)}$. -/
theorem eventually_thm3_iid_typeII_lt_of_abs_trace_le_of_lt_one {K : ℕ} [NeZero K]
    {μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {t κ m_gap B c_β ε_prob : ℝ}
    (hm : 0 < m_gap) (hB : 0 ≤ B) (hc_β : 0 < c_β) (hε : 0 < ε_prob)
    (hMod : IsRandomEffectsErrorModel (Measure.dirac 0) (Measure.dirac 0) μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsIidErrorMomentAssumption μ_ζ μ_ηe μ_ξe μ_ζe t κ) (ht1 : t < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ), (max (2 / κ) 2 + m_gap) * (p : ℝ) < (n : ℝ) →
      ∀ (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) (β_D γ : Fin p → ℝ) {b : ℝ},
        c_β * (n : ℝ) ^ (-(2 * t / (1 + t))) ≤ |b| →
      ∀ (V : Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * p)) ℝ)
        (π σ : Fin K → Equiv.Perm (Fin n)),
        (∀ k : Fin K, IsPartiallingOutMatrix X (dyadicPermMatrix (π k) (σ k) X) (V k)) →
        (∀ k : Fin K, |(dyadicPermMat (π k) (σ k)).trace| ≤ B) →
        ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
          (randomEffectsMeasure (n := n) (Measure.dirac 0) (Measure.dirac 0) μ_ζ)).real
          {q | 1 / ((K + 1 : ℕ) : ℝ) <
            iptPValue (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) V
              (fun k ↦ dyadicPermMat (π k) (σ k))
              (dyadicOutcomeVec X (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) γ
                (fun _ ↦ b) (randomEffectsVec n q.2))} ≤ ε_prob := by
  rcases (isRandomEffectsErrorModel_iff (Measure.dirac 0) (Measure.dirac 0) μ_ζ
    μ_ηe μ_ξe μ_ζe).mp hMod with ⟨_, _, hζ, hηe, hξe, hζe⟩
  rcases (isIidErrorMomentAssumption_iff μ_ζ μ_ηe μ_ξe μ_ζe t κ).mp hMom with
    ⟨ht, hζ_mom, hCov⟩
  have := hζ.isProbabilityMeasure; have := hηe.isProbabilityMeasure
  have := hξe.isProbabilityMeasure; have := hζe.isProbabilityMeasure
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  let c₀ := lemma2LowerBound κ m_gap μ_ηe μ_ξe
  have hc₀ : 0 < c₀ := lemma2LowerBound_pos hm hCov
  let δ := (c₀ * c_β) / 4
  have hδ : 0 < δ := by positivity
  let ε₁ := ε_prob / (3 * (K : ℝ))
  have hε₁ : 0 < ε₁ := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_lemma2_low_bound_of_abs_trace_le (K := K) hm hB hηe hξe hζe hCov
      (div_pos hε zero_lt_three),
    eventually_lemma3_upp_bound_iid_lt_one hMod hMom ht1 hδ hε₁]
    with n hn1 hlow hupp p hp X β_D γ b hb V π σ hV htr
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hb_ne : b ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hb)
  have hV' : ∀ k : Fin K, IsPartiallingOutMatrix X (dyadicPermMat (π k) (σ k) * X) (V k) :=
    fun k ↦ by simpa [dyadicPermMat_mul] using hV k
  have hthr : δ * (n : ℝ) ^ (2 / (1 + t)) ≤ (c₀ / 3) * |b| * (n : ℝ) ^ 2 := by
    have ht1_ne : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have hpow : (n : ℝ) ^ (-(2 * t / (1 + t))) * (n : ℝ) ^ (2 : ℝ) =
        (n : ℝ) ^ (2 / (1 + t)) := by
      rw [← Real.rpow_add hn_pos]; congr 1; field_simp [ht1_ne]; ring
    have hmul : (c₀ / 3) * (c_β * (n : ℝ) ^ (-(2 * t / (1 + t)))) * (n : ℝ) ^ 2 ≤
        (c₀ / 3) * |b| * (n : ℝ) ^ 2 := by gcongr
    have hlhs : (c₀ / 3) * (c_β * (n : ℝ) ^ (-(2 * t / (1 + t)))) * (n : ℝ) ^ 2 =
        ((c₀ * c_β) / 3) * (n : ℝ) ^ (2 / (1 + t)) := by
      rw [← Real.rpow_natCast (n : ℝ) 2]
      calc (c₀ / 3) * (c_β * (n : ℝ) ^ (-(2 * t / (1 + t)))) * (n : ℝ) ^ (2 : ℝ)
          = ((c₀ * c_β) / 3) * ((n : ℝ) ^ (-(2 * t / (1 + t))) * (n : ℝ) ^ (2 : ℝ)) := by ring
        _ = ((c₀ * c_β) / 3) * (n : ℝ) ^ (2 / (1 + t)) := by rw [hpow]
    rw [hlhs] at hmul
    have hδ_le : δ * (n : ℝ) ^ (2 / (1 + t)) ≤ ((c₀ * c_β) / 3) * (n : ℝ) ^ (2 / (1 + t)) := by
      dsimp [δ]; gcongr; linarith [mul_pos hc₀ hc_β]
    exact hδ_le.trans hmul
  have hsub := typeII_bad_eq_empty_or_subset_gap X β_D γ hb_ne
    (fun k ↦ dyadicPermMat (π k) (σ k)) V hV' hc₀ hn1 hthr
  refine measureReal_union_perm_events_le _ hsub ?_ (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [measureReal_prod_preimage_fst]
    exact hlow p hp V (fun k ↦ (hV k).transpose_mul_self) π σ htr
  · exact hupp (n ^ 2 - 2 * p) (V k) (hV k).transpose_mul_self
  · rw [measureReal_prod_perm_proj_ge_eq]
    exact hupp (n ^ 2 - 2 * p) (V k) (hV k).transpose_mul_self

/-- Uniform eventual type-II error bound in the cell-only specialization ($\mu_\eta = \mu_\xi =
\delta_0$) for $t = 1$ at threshold $\omega(n^{-1})$. -/
theorem eventually_thm3_iid_typeII_lt_of_abs_trace_le_of_eq_one {K : ℕ} [NeZero K]
    {μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {κ m_gap B ε_prob : ℝ}
    (hm : 0 < m_gap) (hB : 0 ≤ B) (hε : 0 < ε_prob)
    (hMod : IsRandomEffectsErrorModel (Measure.dirac 0) (Measure.dirac 0) μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsIidErrorMomentAssumption μ_ζ μ_ηe μ_ξe μ_ζe 1 κ) :
    ∃ M₀ > 0, ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ), (max (2 / κ) 2 + m_gap) * (p : ℝ) < (n : ℝ) →
      ∀ (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) (β_D γ : Fin p → ℝ) {b : ℝ},
        M₀ * (n : ℝ)⁻¹ ≤ |b| →
      ∀ (V : Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * p)) ℝ)
        (π σ : Fin K → Equiv.Perm (Fin n)),
        (∀ k : Fin K, IsPartiallingOutMatrix X (dyadicPermMatrix (π k) (σ k) X) (V k)) →
        (∀ k : Fin K, |(dyadicPermMat (π k) (σ k)).trace| ≤ B) →
        ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
          (randomEffectsMeasure (n := n) (Measure.dirac 0) (Measure.dirac 0) μ_ζ)).real
          {q | 1 / ((K + 1 : ℕ) : ℝ) <
            iptPValue (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) V
              (fun k ↦ dyadicPermMat (π k) (σ k))
              (dyadicOutcomeVec X (dyadicTreatmentMat X β_D (randomEffectsVec n q.1)) γ
                (fun _ ↦ b) (randomEffectsVec n q.2))} ≤ ε_prob := by
  rcases (isRandomEffectsErrorModel_iff (Measure.dirac 0) (Measure.dirac 0) μ_ζ
    μ_ηe μ_ξe μ_ζe).mp hMod with ⟨_, _, hζ, hηe, hξe, hζe⟩
  rcases (isIidErrorMomentAssumption_iff μ_ζ μ_ηe μ_ξe μ_ζe 1 κ).mp hMom with
    ⟨_, _, hCov⟩
  have := hζ.isProbabilityMeasure; have := hηe.isProbabilityMeasure
  have := hξe.isProbabilityMeasure; have := hζe.isProbabilityMeasure
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  let c₀ := lemma2LowerBound κ m_gap μ_ηe μ_ξe
  have hc₀ : 0 < c₀ := lemma2LowerBound_pos hm hCov
  let ε₁ := ε_prob / (3 * (K : ℝ))
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨M, hM, hupp⟩ := eventually_lemma3_upp_bound_iid_eq_one hMod hMom hε₁
  refine ⟨3 * M / c₀, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_lemma2_low_bound_of_abs_trace_le (K := K) hm hB hηe hξe hζe hCov
      (div_pos hε zero_lt_three), hupp]
    with n hn1 hlow hupp_n p hp X β_D γ b hb V π σ hV htr
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hM₀_pos : 0 < 3 * M / c₀ := by positivity
  have hb_ne : b ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hb)
  have hV' : ∀ k : Fin K, IsPartiallingOutMatrix X (dyadicPermMat (π k) (σ k) * X) (V k) :=
    fun k ↦ by simpa [dyadicPermMat_mul] using hV k
  have hthr : M * (n : ℝ) ≤ (c₀ / 3) * |b| * (n : ℝ) ^ 2 := by
    have hmul : (c₀ / 3) * ((3 * M / c₀) * (n : ℝ)⁻¹) * (n : ℝ) ^ 2 ≤
        (c₀ / 3) * |b| * (n : ℝ) ^ 2 := by gcongr
    have hlhs : (c₀ / 3) * ((3 * M / c₀) * (n : ℝ)⁻¹) * (n : ℝ) ^ 2 = M * (n : ℝ) := by
      field_simp [hc₀.ne', hn_pos.ne']
    rwa [hlhs] at hmul
  have hsub := typeII_bad_eq_empty_or_subset_gap X β_D γ hb_ne
    (fun k ↦ dyadicPermMat (π k) (σ k)) V hV' hc₀ hn1 hthr
  refine measureReal_union_perm_events_le _ hsub ?_ (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [measureReal_prod_preimage_fst]
    exact hlow p hp V (fun k ↦ (hV k).transpose_mul_self) π σ htr
  · exact hupp_n (n ^ 2 - 2 * p) (V k) (hV k).transpose_mul_self
  · rw [measureReal_prod_perm_proj_ge_eq]
    exact hupp_n (n ^ 2 - 2 * p) (V k) (hV k).transpose_mul_self

/-- Theorem 3 ($t \in [0, 1)$): under $\mu_\eta = \mu_\xi = \delta_0$ and
`IsIidErrorMomentAssumption`, type-II error converges to $0$ when $|\beta_n| =
\Omega(n^{-2t/(1+t)})$. -/
theorem thm3_power_iid_lt_one {K : ℕ} [NeZero K]
    {μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {t κ m_gap : ℝ} (hm : 0 < m_gap)
    (hMod : IsRandomEffectsErrorModel (Measure.dirac 0) (Measure.dirac 0) μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsIidErrorMomentAssumption μ_ζ μ_ηe μ_ξe μ_ζe t κ) (ht1 : t < 1)
    {p : ℕ → ℕ} (hp : ∀ᶠ n : ℕ in atTop, (max (2 / κ) 2 + m_gap) * (p n : ℝ) < (n : ℝ))
    (X : ∀ n : ℕ, Matrix (Fin (n ^ 2)) (Fin (p n)) ℝ)
    (β_D γ : ∀ n : ℕ, Fin (p n) → ℝ) {b : ℕ → ℝ} {c_β : ℝ} (hc_β : 0 < c_β)
    (hb : ∀ᶠ n : ℕ in atTop, c_β * (n : ℝ) ^ (-(2 * t / (1 + t))) ≤ |b n|)
    (π_row π_col : (n : ℕ) → Equiv.Perm (Fin n))
    (V : (n : ℕ) → Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * p n)) ℝ)
    (hV : ∀ n : ℕ, ∀ k : Fin K, IsPartiallingOutMatrix (X n) (dyadicPermMatrix
      (algConstructPerm K (π_row n) k.succ) (algConstructPerm K (π_col n) k.succ) (X n)) (V n k)) :
    Tendsto (fun n : ℕ ↦ ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
      (randomEffectsMeasure (n := n) (Measure.dirac 0) (Measure.dirac 0) μ_ζ)).real
      {q | 1 / ((K + 1 : ℕ) : ℝ) <
        iptPValue (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n q.1)) (V n)
          (fun k ↦ dyadicPermMat (algConstructPerm K (π_row n) k.succ)
            (algConstructPerm K (π_col n) k.succ))
          (dyadicOutcomeVec (X n) (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n q.1))
            (γ n) (fun _ ↦ b n) (randomEffectsVec n q.2))}) atTop (𝓝 0) :=
  tendsto_zero_of_eventually_le_prob (fun _ ↦ measureReal_nonneg) fun _ hε ↦ by
    filter_upwards [hp, hb, eventually_thm3_iid_typeII_lt_of_abs_trace_le_of_lt_one (K := K)
      (B := (K : ℝ) ^ 2) hm (sq_nonneg _) hc_β hε hMod hMom ht1] with n hpn hbn hn
    exact hn (p n) hpn (X n) (β_D n) (γ n) hbn (V n)
      (fun k ↦ algConstructPerm K (π_row n) k.succ) (fun k ↦ algConstructPerm K (π_col n) k.succ)
      (hV n) (fun k ↦ abs_trace_dyadicPermMat_algConstructPerm_le (π_row n) (π_col n) k)

/-- Theorem 3 ($t = 1$): under $\mu_\eta = \mu_\xi = \delta_0$ and
`IsIidErrorMomentAssumption`, type-II error converges to $0$ when $|\beta_n| = \omega(n^{-1})$. -/
theorem thm3_power_iid_eq_one {K : ℕ} [NeZero K]
    {μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {κ m_gap : ℝ} (hm : 0 < m_gap)
    (hMod : IsRandomEffectsErrorModel (Measure.dirac 0) (Measure.dirac 0) μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsIidErrorMomentAssumption μ_ζ μ_ηe μ_ξe μ_ζe 1 κ)
    {p : ℕ → ℕ} (hp : ∀ᶠ n : ℕ in atTop, (max (2 / κ) 2 + m_gap) * (p n : ℝ) < (n : ℝ))
    (X : ∀ n : ℕ, Matrix (Fin (n ^ 2)) (Fin (p n)) ℝ)
    (β_D γ : ∀ n : ℕ, Fin (p n) → ℝ) {b : ℕ → ℝ}
    (hb : ∀ M₀ > 0, ∀ᶠ n : ℕ in atTop, M₀ * (n : ℝ)⁻¹ ≤ |b n|)
    (π_row π_col : (n : ℕ) → Equiv.Perm (Fin n))
    (V : (n : ℕ) → Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * p n)) ℝ)
    (hV : ∀ n : ℕ, ∀ k : Fin K, IsPartiallingOutMatrix (X n) (dyadicPermMatrix
      (algConstructPerm K (π_row n) k.succ) (algConstructPerm K (π_col n) k.succ) (X n)) (V n k)) :
    Tendsto (fun n : ℕ ↦ ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).prod
      (randomEffectsMeasure (n := n) (Measure.dirac 0) (Measure.dirac 0) μ_ζ)).real
      {q | 1 / ((K + 1 : ℕ) : ℝ) <
        iptPValue (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n q.1)) (V n)
          (fun k ↦ dyadicPermMat (algConstructPerm K (π_row n) k.succ)
            (algConstructPerm K (π_col n) k.succ))
          (dyadicOutcomeVec (X n) (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n q.1))
            (γ n) (fun _ ↦ b n) (randomEffectsVec n q.2))}) atTop (𝓝 0) :=
  tendsto_zero_of_eventually_le_prob (fun _ ↦ measureReal_nonneg) fun _ hε ↦ by
    obtain ⟨M₀, hM₀, hev⟩ := eventually_thm3_iid_typeII_lt_of_abs_trace_le_of_eq_one (K := K)
      (B := (K : ℝ) ^ 2) hm (sq_nonneg _) hε hMod hMom
    filter_upwards [hp, hb M₀ hM₀, hev] with n hpn hbn hn
    exact hn (p n) hpn (X n) (β_D n) (γ n) hbn (V n)
      (fun k ↦ algConstructPerm K (π_row n) k.succ) (fun k ↦ algConstructPerm K (π_col n) k.succ)
      (hV n) (fun k ↦ abs_trace_dyadicPermMat_algConstructPerm_le (π_row n) (π_col n) k)

/-- Conditional-in-probability form of Theorem 3 for $t \in [0, 1)$. -/
theorem thm3_power_iid_cond_lt_one {K : ℕ} [NeZero K]
    {μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {t κ m_gap : ℝ} (hm : 0 < m_gap)
    (hMod : IsRandomEffectsErrorModel (Measure.dirac 0) (Measure.dirac 0) μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsIidErrorMomentAssumption μ_ζ μ_ηe μ_ξe μ_ζe t κ) (ht1 : t < 1)
    {p : ℕ → ℕ} (hp : ∀ᶠ n : ℕ in atTop, (max (2 / κ) 2 + m_gap) * (p n : ℝ) < (n : ℝ))
    (X : ∀ n : ℕ, Matrix (Fin (n ^ 2)) (Fin (p n)) ℝ)
    (β_D γ : ∀ n : ℕ, Fin (p n) → ℝ) {b : ℕ → ℝ} {c_β : ℝ} (hc_β : 0 < c_β)
    (hb : ∀ᶠ n : ℕ in atTop, c_β * (n : ℝ) ^ (-(2 * t / (1 + t))) ≤ |b n|)
    (π_row π_col : (n : ℕ) → Equiv.Perm (Fin n))
    (V : (n : ℕ) → Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * p n)) ℝ)
    (hV : ∀ n : ℕ, ∀ k : Fin K, IsPartiallingOutMatrix (X n) (dyadicPermMatrix
      (algConstructPerm K (π_row n) k.succ) (algConstructPerm K (π_col n) k.succ) (X n)) (V n k))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).real
      {ω_e | δ ≤ (randomEffectsMeasure (n := n) (Measure.dirac 0) (Measure.dirac 0) μ_ζ).real
        {ω_ε | 1 / ((K + 1 : ℕ) : ℝ) <
          iptPValue (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n ω_e)) (V n)
            (fun k ↦ dyadicPermMat (algConstructPerm K (π_row n) k.succ)
              (algConstructPerm K (π_col n) k.succ))
            (dyadicOutcomeVec (X n) (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n ω_e))
              (γ n) (fun _ ↦ b n) (randomEffectsVec n ω_ε))}}) atTop (𝓝 0) := by
  rcases (isRandomEffectsErrorModel_iff (Measure.dirac 0) (Measure.dirac 0) μ_ζ
    μ_ηe μ_ξe μ_ζe).mp hMod with ⟨_, _, hζ, hηe, hξe, hζe⟩
  have := hζ.isProbabilityMeasure; have := hηe.isProbabilityMeasure
  have := hξe.isProbabilityMeasure; have := hζe.isProbabilityMeasure
  refine tendsto_cond_prob_zero_of_prod_prob_zero
    (fun n ↦ randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe)
    (fun n ↦ randomEffectsMeasure (n := n) (Measure.dirac 0) (Measure.dirac 0) μ_ζ)
    (fun n ↦ (measurableSet_lt measurable_const
      (measurable_iptPValue_randomEffects (X n) (β_D n) (γ n) (b n) (V n) _)))
    (thm3_power_iid_lt_one hm hMod hMom ht1 hp X β_D γ hc_β hb π_row π_col V hV) hδ

/-- Conditional-in-probability form of Theorem 3 for $t = 1$. -/
theorem thm3_power_iid_cond_eq_one {K : ℕ} [NeZero K]
    {μ_ζ μ_ηe μ_ξe μ_ζe : Measure ℝ} {κ m_gap : ℝ} (hm : 0 < m_gap)
    (hMod : IsRandomEffectsErrorModel (Measure.dirac 0) (Measure.dirac 0) μ_ζ μ_ηe μ_ξe μ_ζe)
    (hMom : IsIidErrorMomentAssumption μ_ζ μ_ηe μ_ξe μ_ζe 1 κ)
    {p : ℕ → ℕ} (hp : ∀ᶠ n : ℕ in atTop, (max (2 / κ) 2 + m_gap) * (p n : ℝ) < (n : ℝ))
    (X : ∀ n : ℕ, Matrix (Fin (n ^ 2)) (Fin (p n)) ℝ)
    (β_D γ : ∀ n : ℕ, Fin (p n) → ℝ) {b : ℕ → ℝ}
    (hb : ∀ M₀ > 0, ∀ᶠ n : ℕ in atTop, M₀ * (n : ℝ)⁻¹ ≤ |b n|)
    (π_row π_col : (n : ℕ) → Equiv.Perm (Fin n))
    (V : (n : ℕ) → Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * p n)) ℝ)
    (hV : ∀ n : ℕ, ∀ k : Fin K, IsPartiallingOutMatrix (X n) (dyadicPermMatrix
      (algConstructPerm K (π_row n) k.succ) (algConstructPerm K (π_col n) k.succ) (X n)) (V n k))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).real
      {ω_e | δ ≤ (randomEffectsMeasure (n := n) (Measure.dirac 0) (Measure.dirac 0) μ_ζ).real
        {ω_ε | 1 / ((K + 1 : ℕ) : ℝ) <
          iptPValue (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n ω_e)) (V n)
            (fun k ↦ dyadicPermMat (algConstructPerm K (π_row n) k.succ)
              (algConstructPerm K (π_col n) k.succ))
            (dyadicOutcomeVec (X n) (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n ω_e))
              (γ n) (fun _ ↦ b n) (randomEffectsVec n ω_ε))}}) atTop (𝓝 0) := by
  rcases (isRandomEffectsErrorModel_iff (Measure.dirac 0) (Measure.dirac 0) μ_ζ
    μ_ηe μ_ξe μ_ζe).mp hMod with ⟨_, _, hζ, hηe, hξe, hζe⟩
  have := hζ.isProbabilityMeasure; have := hηe.isProbabilityMeasure
  have := hξe.isProbabilityMeasure; have := hζe.isProbabilityMeasure
  refine tendsto_cond_prob_zero_of_prod_prob_zero
    (fun n ↦ randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe)
    (fun n ↦ randomEffectsMeasure (n := n) (Measure.dirac 0) (Measure.dirac 0) μ_ζ)
    (fun n ↦ (measurableSet_lt measurable_const
      (measurable_iptPValue_randomEffects (X n) (β_D n) (γ n) (b n) (V n) _)))
    (thm3_power_iid_eq_one hm hMod hMom hp X β_D γ hb π_row π_col V hV) hδ

/-! ### 4. Rademacher Non-Vacuity Witnesses and Variance-Normalization Counterexample -/

/-- Joint non-vacuity witness for Theorem 2 ($t = 0$, $p = 1$, $K = 1$,
$\kappa = 1/2$, $m_{\mathrm{gap}} = 1$): all hypotheses hold jointly on six Rademacher laws with
arbitrary design sequence $(X_n)$ and constant alternative $\beta = 1$. -/
theorem nonvacuity_thm2_power_rademacher
    (X : ∀ n : ℕ, Matrix (Fin (n ^ 2)) (Fin 1) ℝ) (β_D γ : ℕ → Fin 1 → ℝ) :
    ∃ (V : (n : ℕ) → Fin 1 → Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * 1)) ℝ),
      (∀ n : ℕ, 5 ≤ n → ∀ k : Fin 1, IsPartiallingOutMatrix (X n)
        (dyadicPermMatrix (algConstructPerm 1 1 k.succ) (algConstructPerm 1 1 k.succ) (X n))
        (V n k)) ∧
      Tendsto (fun n : ℕ ↦ ((randomEffectsMeasure (n := n) rademacherMeasure rademacherMeasure
        rademacherMeasure).prod (randomEffectsMeasure (n := n) rademacherMeasure rademacherMeasure
          rademacherMeasure)).real
        {q | 1 / ((1 + 1 : ℕ) : ℝ) <
          iptPValue (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n q.1)) (V n)
            (fun k ↦ dyadicPermMat (algConstructPerm 1 1 k.succ) (algConstructPerm 1 1 k.succ))
            (dyadicOutcomeVec (X n) (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n q.1))
              (γ n) (fun _ ↦ (1 : ℝ)) (randomEffectsVec n q.2))}) atTop (𝓝 0) := by
  let hrank : ∀ n : ℕ, 5 ≤ n → (n ^ 2 - 2 * 1) + 2 * 1 ≤ n ^ 2 := fun n hn ↦
    have h2 : 2 ≤ n ^ 2 := by nlinarith
    (Nat.sub_add_cancel h2).le
  let V : (n : ℕ) → Fin 1 → Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * 1)) ℝ := fun n k ↦
    if h : 5 ≤ n then choosePartiallingOutMatrix (X n)
      (dyadicPermMatrix (algConstructPerm 1 1 k.succ) (algConstructPerm 1 1 k.succ) (X n))
      (hrank n h) else 0
  have hV : ∀ n : ℕ, 5 ≤ n → ∀ k : Fin 1, IsPartiallingOutMatrix (X n)
      (dyadicPermMatrix (algConstructPerm 1 1 k.succ) (algConstructPerm 1 1 k.succ) (X n))
      (V n k) := fun n hn k ↦ by
    dsimp [V]; rw [dite_eq_left hn]; exact isPartiallingOutMatrix_choosePartiallingOutMatrix _ _ _
  refine ⟨V, hV, ?_⟩
  refine tendsto_zero_of_eventually_le_prob (fun _ ↦ measureReal_nonneg) fun _ hε ↦ ?_
  filter_upwards [eventually_ge_atTop (6 : ℕ),
    eventually_thm2_typeII_lt_of_lt_one (K := 1) (t := 0) (κ := 1 / 2) (m_gap := 1) (c_β := 1)
      zero_lt_one zero_lt_one hε isRandomEffectsErrorModel_rademacher
      (isErrorMomentAssumption_rademacher ⟨le_rfl, zero_le_one⟩).toFinite zero_lt_one]
    with n hn6 hn
  have h5 : 5 ≤ n := by omega
  have hp : (max (2 / (1 / 2 : ℝ)) 2 + 1) * ((1 : ℕ) : ℝ) < (n : ℝ) := by
    have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
    norm_num; linarith
  have hb : (1 : ℝ) * (n : ℝ) ^ (-((0 : ℝ) / (1 + 0))) ≤ |(1 : ℝ)| := by simp
  exact hn 1 hp (X n) (β_D n) (γ n) hb 1 1 (V n) (hV n h5)

/-- Joint non-vacuity witness for Theorem 3 ($t = 0$, $p = 1$, $K = 1$,
$\kappa = 1/2$, $m_{\mathrm{gap}} = 1$, $\mu_\eta = \mu_\xi = \delta_0$). -/
theorem nonvacuity_thm3_power_iid_rademacher
    (X : ∀ n : ℕ, Matrix (Fin (n ^ 2)) (Fin 1) ℝ) (β_D γ : ℕ → Fin 1 → ℝ) :
    ∃ (V : (n : ℕ) → Fin 1 → Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * 1)) ℝ),
      (∀ n : ℕ, 5 ≤ n → ∀ k : Fin 1, IsPartiallingOutMatrix (X n)
        (dyadicPermMatrix (algConstructPerm 1 1 k.succ) (algConstructPerm 1 1 k.succ) (X n))
        (V n k)) ∧
      Tendsto (fun n : ℕ ↦ ((randomEffectsMeasure (n := n) rademacherMeasure rademacherMeasure
        rademacherMeasure).prod (randomEffectsMeasure (n := n) (Measure.dirac 0) (Measure.dirac 0)
          rademacherMeasure)).real
        {q | 1 / ((1 + 1 : ℕ) : ℝ) <
          iptPValue (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n q.1)) (V n)
            (fun k ↦ dyadicPermMat (algConstructPerm 1 1 k.succ) (algConstructPerm 1 1 k.succ))
            (dyadicOutcomeVec (X n) (dyadicTreatmentMat (X n) (β_D n) (randomEffectsVec n q.1))
              (γ n) (fun _ ↦ (1 : ℝ)) (randomEffectsVec n q.2))}) atTop (𝓝 0) := by
  let hrank : ∀ n : ℕ, 5 ≤ n → (n ^ 2 - 2 * 1) + 2 * 1 ≤ n ^ 2 := fun n hn ↦
    have h2 : 2 ≤ n ^ 2 := by nlinarith
    (Nat.sub_add_cancel h2).le
  let V : (n : ℕ) → Fin 1 → Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * 1)) ℝ := fun n k ↦
    if h : 5 ≤ n then choosePartiallingOutMatrix (X n)
      (dyadicPermMatrix (algConstructPerm 1 1 k.succ) (algConstructPerm 1 1 k.succ) (X n))
      (hrank n h) else 0
  have hV : ∀ n : ℕ, 5 ≤ n → ∀ k : Fin 1, IsPartiallingOutMatrix (X n)
      (dyadicPermMatrix (algConstructPerm 1 1 k.succ) (algConstructPerm 1 1 k.succ) (X n))
      (V n k) := fun n hn k ↦ by
    dsimp [V]; rw [dite_eq_left hn]; exact isPartiallingOutMatrix_choosePartiallingOutMatrix _ _ _
  refine ⟨V, hV, ?_⟩
  refine tendsto_zero_of_eventually_le_prob (fun _ ↦ measureReal_nonneg) fun _ hε ↦ ?_
  have hMod : IsRandomEffectsErrorModel (Measure.dirac 0) (Measure.dirac 0) rademacherMeasure
      rademacherMeasure rademacherMeasure rademacherMeasure :=
    (isRandomEffectsErrorModel_iff _ _ _ _ _ _).mpr
      ⟨isZeroMeanLaw_dirac_zero, isZeroMeanLaw_dirac_zero, isZeroMeanLaw_rademacherMeasure,
        isZeroMeanLaw_rademacherMeasure, isZeroMeanLaw_rademacherMeasure,
        isZeroMeanLaw_rademacherMeasure⟩
  filter_upwards [eventually_ge_atTop (6 : ℕ),
    eventually_thm3_iid_typeII_lt_of_abs_trace_le_of_lt_one (K := 1) (B := ((1 : ℕ) : ℝ) ^ 2)
      (t := 0) (κ := 1 / 2) (m_gap := 1) (c_β := 1) zero_lt_one (sq_nonneg _) zero_lt_one hε
      hMod (isIidErrorMomentAssumption_rademacher ⟨le_rfl, zero_le_one⟩) zero_lt_one]
    with n hn6 hn
  have h5 : 5 ≤ n := by omega
  have hp : (max (2 / (1 / 2 : ℝ)) 2 + 1) * ((1 : ℕ) : ℝ) < (n : ℝ) := by
    have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
    norm_num; linarith
  have hb : (1 : ℝ) * (n : ℝ) ^ (-(2 * (0 : ℝ) / (1 + 0))) ≤ |(1 : ℝ)| := by simp
  exact hn 1 hp (X n) (β_D n) (γ n) hb (V n) (fun k ↦ algConstructPerm 1 1 k.succ)
    (fun k ↦ algConstructPerm 1 1 k.succ) (hV n h5)
    (fun k ↦ abs_trace_dyadicPermMat_algConstructPerm_le 1 1 k)

/-- Counterexample to WLOG simultaneous covariate variance normalization (Eq. (20),
`arxiv_v2.tex:1265-1267`): there exist zero-mean covariate error laws satisfying
`IsCovariateErrorMoment` (e.g., $\eta^e \sim \mathrm{Rad}$, $\xi^e, \zeta^e \sim 2\,\mathrm{Rad}$
with $\kappa = 1/2$) such that no common rescaling $c \in \mathbb{R}$ simultaneously places all
three second moments in $[1, 2]$ / $[1, 2)$. -/
theorem not_exists_scale_eq_e_moments_counterexample :
    ∃ (μ_ηe μ_ξe μ_ζe : Measure ℝ) (κ : ℝ),
      IsZeroMeanLaw μ_ηe ∧ IsZeroMeanLaw μ_ξe ∧ IsZeroMeanLaw μ_ζe ∧
      IsCovariateErrorMoment μ_ηe μ_ξe μ_ζe κ ∧
      ¬ ∃ c : ℝ,
        (1 ≤ (∫ x : ℝ, (c * x) ^ 2 ∂μ_ηe) ∧ (∫ x : ℝ, (c * x) ^ 2 ∂μ_ηe) < 2) ∧
        (1 ≤ (∫ x : ℝ, (c * x) ^ 2 ∂μ_ξe) ∧ (∫ x : ℝ, (c * x) ^ 2 ∂μ_ξe) ≤ 2) ∧
        (1 ≤ (∫ x : ℝ, (c * x) ^ 2 ∂μ_ζe) ∧ (∫ x : ℝ, (c * x) ^ 2 ∂μ_ζe) ≤ 2) := by
  let ν₂ : Measure ℝ := Measure.map (fun x : ℝ ↦ 2 * x) rademacherMeasure
  have h2m : Measurable (fun x : ℝ ↦ (2 : ℝ) * x) := measurable_const_mul 2
  have hrad2 : (∫ x : ℝ, x ^ 2 ∂rademacherMeasure) = 1 := by
    have h := integral_pow_rademacherMeasure 2; rwa [ite_eq_left ⟨1, rfl⟩] at h
  have hν₂_prob : IsProbabilityMeasure ν₂ :=
    ⟨by rw [Measure.map_apply h2m MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hν₂_id : Integrable id ν₂ := by
    rw [integrable_map_measure aestronglyMeasurable_id h2m.aemeasurable]
    exact (integrable_rademacherMeasure id).const_mul 2
  have hν₂_mean : (∫ x : ℝ, x ∂ν₂) = 0 := by
    dsimp [ν₂]
    rw [show (∫ x : ℝ, x ∂Measure.map (fun x : ℝ ↦ 2 * x) rademacherMeasure) =
        ∫ x : ℝ, id x ∂Measure.map (fun x : ℝ ↦ 2 * x) rademacherMeasure from rfl,
      integral_map h2m.aemeasurable aestronglyMeasurable_id,
      show (fun x : ℝ ↦ id (2 * x)) = fun x ↦ 2 * x from rfl,
      integral_const_mul, integral_id_rademacherMeasure, mul_zero]
  have hν₂_sq_int : Integrable (fun x : ℝ ↦ x ^ 2) ν₂ := by
    rw [integrable_map_measure (continuous_pow 2).measurable.aestronglyMeasurable h2m.aemeasurable]
    have hfun : (fun x : ℝ ↦ (2 * x) ^ 2) = fun x ↦ 4 * x ^ 2 := funext fun x ↦ by ring
    change Integrable (fun x : ℝ ↦ (2 * x) ^ 2) rademacherMeasure
    rw [hfun]
    exact (integrable_pow_rademacherMeasure 2).const_mul 4
  have hν₂_sq : (∫ x : ℝ, x ^ 2 ∂ν₂) = 4 := by
    rw [integral_map h2m.aemeasurable (continuous_pow 2).measurable.aestronglyMeasurable]
    have hfun : (fun x : ℝ ↦ (2 * x) ^ 2) = fun x ↦ 4 * x ^ 2 := funext fun x ↦ by ring
    simp [hfun, integral_const_mul, hrad2]
  have hν₂_zm : IsZeroMeanLaw ν₂ :=
    (isZeroMeanLaw_iff ν₂).mpr ⟨hν₂_prob, hν₂_id, hν₂_mean⟩
  have hcov : IsCovariateErrorMoment rademacherMeasure ν₂ ν₂ (1 / 2) :=
    (isCovariateErrorMoment_iff rademacherMeasure ν₂ ν₂ (1 / 2)).mpr
      ⟨by norm_num, integrable_pow_rademacherMeasure 2, by linarith,
        hν₂_sq_int, by linarith, hν₂_sq_int, by linarith, by linarith⟩
  refine ⟨rademacherMeasure, ν₂, ν₂, 1 / 2, isZeroMeanLaw_rademacherMeasure, hν₂_zm, hν₂_zm,
    hcov, ?_⟩
  · rintro ⟨c, ⟨hη1, _⟩, ⟨_, hξ2⟩, _⟩
    have h1 : (∫ x : ℝ, (c * x) ^ 2 ∂rademacherMeasure) = c ^ 2 := by
      have hfun : (fun x : ℝ ↦ (c * x) ^ 2) = fun x ↦ c ^ 2 * x ^ 2 := funext fun x ↦ by ring
      simp [hfun, integral_const_mul, hrad2]
    have h2 : (∫ x : ℝ, (c * x) ^ 2 ∂ν₂) = 4 * c ^ 2 := by
      have hfun : (fun x : ℝ ↦ (c * x) ^ 2) = fun x ↦ c ^ 2 * x ^ 2 := funext fun x ↦ by ring
      rw [hfun, integral_const_mul, hν₂_sq]; ring
    linarith [h1, h2]

end Papers.arxiv_2601_08610
