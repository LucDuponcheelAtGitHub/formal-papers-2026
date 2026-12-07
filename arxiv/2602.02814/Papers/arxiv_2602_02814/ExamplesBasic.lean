module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berk Bozkurt, Aditya Mahajan, Ashutosh
   Nayyar, Yi Ouyang, "Sub-optimality bounds for certainty equivalent policies in partially
   observed systems", arXiv:2602.02814, https://arxiv.org/abs/2602.02814. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02814.MainTheorems

/-!
# Illustrative Examples I: Observation Noise, Degradation, Quantization, and Learning

This module formalizes Sections 3.1, 3.2, 3.3, and 3.4 of Bozkurt, Mahajan, Nayyar, and Ouyang
(`arXiv:2602.02814`):

- **Linear smoothness specialization (`smoothnessAssumption_of_linear`, `mdpLipConst`)**:
  verification of Assumption 2 for linear moduli `F^P_t(x) = L^P_t x`, `F^c_t(x) = L^c_t x` and
  regrouping of `α_t` into `r L^M_t` (eq. `eq:LT`).
- **Section 3.1 (`example_1_bounded_obs_noise`)**: bounded observation noise `d_S(Y_t, S_t) ≤ r`
  with `ℰ_t(h_t) = y_t`, yielding `W^{P, μ^ℰ}_t(h_t) - W^P_t(h_t) ≤ 2 r L^M_t`.
- **Section 3.2 (`example_2_intermittent_obs`)**: intermittently degraded observation (`≤ r` on
  good event `E_t`, `≤ R` on bad event `E_t^c` with `ℙ(E_t^c | h_t) ≤ p`), yielding
  `W^{P, μ^ℰ}_t(h_t) - W^P_t(h_t) ≤ 2 [(1 - p) r + p R] L^M_t`.
- **Section 3.3 (`example_3_state_quantization`)**: bounded observation noise `d_S(Y_t, S_t) ≤ r`
  combined with finite state quantization cells `{Ψ_k}_{k=1}^K` of maximum radius `R` and
  `ℰ_t(h_t) = φ(y_t)`, yielding `η_t ≤ r + 2 R`, `ε_t ≤ F^c_t(r + 2 R)`, and
  `δ_t ≤ F^P_t(r + 2 R) + r + 2 R`.
- **Section 3.4 (`example_4_adaptive_learning`)**: parameterized MDP `M_X(θ)` with unknown
  static parameter `θ ∈ Θ` and estimator `ℰ_t(h_t) = (x_t, θ̂_t(h_t))`, yielding
  `η_t = sup_{h_t} 𝔼[d_Θ(Θ, θ̂_t(h_t)) | h_t]` (eq. `eq:eta_mdp_learning`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_02814

universe u₁ u₂ u₃

/-! ### 1. Linear Lipschitz moduli and `L^M_t` regrouping (eq. `eq:LT`) -/

/-- Linear moduli `F^P_t(x) = L^P_t x` and `F^c_t(x) = L^c_t x` satisfy `SmoothnessAssumption`
whenever the kernel and cost are `L^P_t`- and `L^c_t`-Lipschitz. -/
theorem smoothnessAssumption_of_linear {S : Type u₁} {Y : Type u₂} {A : Type u₃}
    [PseudoMetricSpace S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSpace A]
    (P : POMDPModel S Y A) (LP Lc : ℕ → ℝ≥0)
    (hLipP : ∀ t, t + 1 < P.horizon → ∀ (s s' : S) (a : A),
      TauCeti.wassersteinEDist 1 (stateKernel P t (s, a)) (stateKernel P t (s', a)) ≤
        ENNReal.ofReal ((LP t : ℝ) * dist s s'))
    (hLipC : ∀ t < P.horizon, ∀ (s s' : S) (a : A),
      |P.cost t s a - P.cost t s' a| ≤ (Lc t : ℝ) * dist s s') :
    SmoothnessAssumption P (fun t x ↦ (LP t : ℝ) * x) (fun t x ↦ (Lc t : ℝ) * x) :=
  smoothnessAssumption_mk P
    (fun t _ ↦ (LinearMap.mulLeft ℝ (LP t : ℝ)).concaveOn (convex_Ici 0))
    (fun t _ _ _ _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy (LP t).coe_nonneg)
    (fun t _ _ hx ↦ mul_nonneg (LP t).coe_nonneg hx)
    (fun t _ ↦ (LinearMap.mulLeft ℝ (Lc t : ℝ)).concaveOn (convex_Ici 0))
    (fun t _ _ _ _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy (Lc t).coe_nonneg)
    (fun t _ _ hx ↦ mul_nonneg (Lc t).coe_nonneg hx)
    hLipP hLipC

/-- Lipschitz amplification constant `L^M_t` from eq. `eq:LT`:
`L^M_t = L^c_t + ∑_{τ=t}^{T-2} [(1 + L^P_τ) Lip(V^M_{τ+1}) + L^c_{τ+1}]`. -/
def mdpLipConst {S : Type u₁} {A : Type u₂}
    [PseudoMetricSpace S] [MeasurableSpace S]
    [MeasurableSpace A] [Nonempty A]
    (M : MDPModel S A) (hSel : SatisfiesMeasurableSelection M)
    (LP Lc : ℕ → ℝ≥0) (t : ℕ) : ℝ :=
  (Lc t : ℝ) +
    ∑ τ ∈ Finset.Ico t (M.horizon - 1),
      ((1 + (LP τ : ℝ)) * lipConst (mdpOptimalValue M hSel (τ + 1)) + (Lc (τ + 1) : ℝ))

theorem aisBound_linear_le_mul_mdpLipConst {S : Type u₁} {A : Type u₂}
    [PseudoMetricSpace S] [MeasurableSpace S]
    [MeasurableSpace A] [Nonempty A]
    (M : MDPModel S A) (hSel : SatisfiesMeasurableSelection M)
    (LP Lc : ℕ → ℝ≥0) {ε δ : ℕ → ℝ} {r : ℝ}
    (hε : ∀ τ < M.horizon, ε τ ≤ r * (Lc τ : ℝ))
    (hδ : ∀ τ, τ + 1 < M.horizon → δ τ ≤ r * (1 + (LP τ : ℝ)))
    {t : ℕ} (ht : t < M.horizon) :
    aisBound M.horizon ε δ (mdpOptimalValue M hSel) t ≤
      r * mdpLipConst M hSel LP Lc t := by
  rw [aisBound_of_lt _ _ _ ht]
  simp only [mdpLipConst, mul_add, Finset.mul_sum]
  refine add_le_add (hε t ht) (Finset.sum_le_sum fun τ hτ ↦ ?_)
  rw [Finset.mem_Ico] at hτ
  have hτ1 : τ + 1 < M.horizon := by omega
  have h1 : δ τ * lipConst (mdpOptimalValue M hSel (τ + 1)) ≤
      r * ((1 + (LP τ : ℝ)) * lipConst (mdpOptimalValue M hSel (τ + 1))) := by
    have hmul := mul_le_mul_of_nonneg_right (hδ τ hτ1)
      (lipConst_nonneg (mdpOptimalValue M hSel (τ + 1)))
    linarith
  have h2 := hε (τ + 1) hτ1
  linarith

/-! ### 2. Last observation `y_t` from history `h_t` -/

/-- Most recent observation `y_t` extracted from a history `h_t = (y_0, a_0, ..., y_t)`. -/
abbrev lastObs {Y : Type u₁} {A : Type u₂} {t : ℕ} (h : History Y A t) : Y :=
  historyObs h

theorem measurable_lastObs {Y : Type u₁} {A : Type u₂} [MeasurableSpace Y] [MeasurableSpace A]
    (t : ℕ) : Measurable (lastObs (Y := Y) (A := A) (t := t)) :=
  measurable_historyObs

/-! ### 3. Section 3.1: Bounded observation noise -/

/-- Bounded observation noise model (`Y = S` and `d_S(Y_t, S_t) ≤ r` almost surely given `h_t`). -/
def BoundedObsNoise {S : Type u₁} {A : Type u₂}
    [PseudoMetricSpace S] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace A] (P : POMDPModel S S A) (r : ℝ) : Prop :=
  ∀ t < P.horizon, ∀ h : History S A t, ∀ᵐ s ∂beliefState P t h, dist s (lastObs h) ≤ r

theorem boundedObsNoise_mk {S : Type u₁} {A : Type u₂}
    [PseudoMetricSpace S] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace A] (P : POMDPModel S S A) {r : ℝ}
    (h : ∀ t < P.horizon, ∀ h : History S A t, ∀ᵐ s ∂beliefState P t h, dist s (lastObs h) ≤ r) :
    BoundedObsNoise P r := by
  exact (h : BoundedObsNoise P r)

theorem boundedObsNoise_estError_le {S : Type u₁} {A : Type u₂}
    [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [StandardBorelSpace S] [Nonempty S] [MeasurableSpace A]
    (P : POMDPModel S S A) {r : ℝ} (hr : 0 ≤ r) (hNoise : BoundedObsNoise P r) :
    FiniteEstimationError P (fun _ h ↦ lastObs h) ∧
      ∀ t < P.horizon, estError P (fun _ h ↦ lastObs h) t ≤ r := by
  have hbound_h : ∀ t < P.horizon, ∀ h : History S A t,
      Integrable (fun s ↦ dist s (lastObs h)) (beliefState P t h) ∧
        condExpState P t (fun s ↦ dist s (lastObs h)) h ≤ r := by
    intro t ht h
    have hmeas : Measurable (fun s : S ↦ dist s (lastObs h)) :=
      Continuous.measurable (continuous_id.dist continuous_const)
    have hint : Integrable (fun s ↦ dist s (lastObs h)) (beliefState P t h) := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable r ?_
      filter_upwards [hNoise t ht h] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      exact hs
    refine ⟨hint, ?_⟩
    calc condExpState P t (fun s ↦ dist s (lastObs h)) h
        ≤ ∫ _ : S, r ∂beliefState P t h := by
          refine integral_mono_ae hint (integrable_const r) ?_
          filter_upwards [hNoise t ht h] with s hs
          exact hs
      _ = r := by simp
  refine ⟨finiteEstimationError_mk P (fun t ht h ↦ (hbound_h t ht h).1)
    (fun t ht ↦ ⟨r, ?_⟩), fun t ht ↦ ?_⟩
  · rintro _ ⟨h, rfl⟩
    exact (hbound_h t ht h).2
  · exact estError_le P hr fun h ↦ (hbound_h t ht h).2

/-- **Section 3.1 (`sec:bounded`, eq. `eq:LT`)**:
Under bounded observation noise `d_S(Y_t, S_t) ≤ r` and Lipschitz dynamics/cost, the certainty
equivalent policy `μ^ℰ_t(h_t) = π^M_t(y_t)` satisfies
`W^{P, μ^ℰ}_t(h_t) - W^P_t(h_t) ≤ 2 r L^M_t`. -/
theorem example_1_bounded_obs_noise {S : Type u₁} {A : Type u₂}
    [PseudoMetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace A] [Nonempty A]
    (P : POMDPModel S S A) {r : ℝ} (hr : 0 ≤ r) (hNoise : BoundedObsNoise P r)
    (LP Lc : ℕ → ℝ≥0)
    (hLipP : ∀ t, t + 1 < P.horizon → ∀ (s s' : S) (a : A),
      TauCeti.wassersteinEDist 1 (stateKernel P t (s, a)) (stateKernel P t (s', a)) ≤
        ENNReal.ofReal ((LP t : ℝ) * dist s s'))
    (hLipC : ∀ t < P.horizon, ∀ (s s' : S) (a : A),
      |P.cost t s a - P.cost t s' a| ≤ (Lc t : ℝ) * dist s s')
    (hSel : SatisfiesMeasurableSelection P.toMDP)
    {t : ℕ} (ht : t < P.horizon) (h : History S A t) :
    pomdpPolicyValue P (cePolicy P (fun _ h' ↦ lastObs h') hSel) t h -
        pomdpOptimalValue P t h ≤
      2 * r * mdpLipConst P.toMDP hSel LP Lc t := by
  obtain ⟨hFin, heta⟩ := boundedObsNoise_estError_le P hr hNoise
  have hSmooth := smoothnessAssumption_of_linear P LP Lc hLipP hLipC
  have hthm := theorem_1_main_real P measurable_lastObs hSel hSmooth hFin ht
    (fun τ _ hτ ↦ Or.inr (lipENorm_mdpOptimalValue_ne_top P.toMDP hSel LP Lc hLipP hLipC
      (by simp only [POMDPModel.toMDP_horizon] at *; omega))) h
  have hbnd := aisBound_linear_le_mul_mdpLipConst P.toMDP hSel LP Lc
    (r := r)
    (ε := fun τ ↦ (Lc τ : ℝ) * estError P (fun _ h' ↦ lastObs h') τ)
    (δ := fun τ ↦ (LP τ : ℝ) * estError P (fun _ h' ↦ lastObs h') τ +
      estError P (fun _ h' ↦ lastObs h') (τ + 1))
    (fun τ hτ ↦ by
      simp only [POMDPModel.toMDP_horizon] at hτ
      have hmul := mul_le_mul_of_nonneg_left (heta τ hτ) (Lc τ).coe_nonneg
      linarith)
    (fun τ hτ ↦ by
      simp only [POMDPModel.toMDP_horizon] at hτ
      have h1 := mul_le_mul_of_nonneg_left (heta τ (by omega)) (LP τ).coe_nonneg
      have h2 := heta (τ + 1) hτ
      linarith)
    ht
  simp only [POMDPModel.toMDP_horizon] at hthm hbnd ⊢
  linarith

/-! ### 4. Section 3.2: Intermittently degraded observation -/

/-- Intermittently degraded observation model (`Y = S`): on good event `E_t`, `d_S(Y_t, S_t) ≤ r`;
on degraded event `E_t^c` with `ℙ(E_t^c | h_t) ≤ p`, `d_S(Y_t, S_t) ≤ R` (`0 ≤ r ≤ R`). -/
structure IntermittentlyDegradedObs {S : Type u₁} {A : Type u₂}
    [PseudoMetricSpace S] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace A] (P : POMDPModel S S A) (r R p : ℝ) : Prop where
  /-- Lower noise bound `0 ≤ r`. -/
  r_nonneg : 0 ≤ r
  /-- Ordering `r ≤ R`. -/
  r_le_R : r ≤ R
  /-- Degradation probability `p ∈ [0, 1]`. -/
  p_nonneg : 0 ≤ p
  p_le_one : p ≤ 1
  /-- Worst-case degraded noise bound `d_S(S_t, y_t) ≤ R` almost surely given `h_t`. -/
  ae_le_R : ∀ t < P.horizon, ∀ h : History S A t, ∀ᵐ s ∂beliefState P t h, dist s (lastObs h) ≤ R
  /-- Degradation probability bound `ℙ(d_S(S_t, y_t) > r | h_t) ≤ p`. -/
  prob_bad_le : ∀ t < P.horizon, ∀ h : History S A t,
    beliefState P t h {s : S | r < dist s (lastObs h)} ≤ ENNReal.ofReal p

theorem degradedObs_estError_le {S : Type u₁} {A : Type u₂}
    [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [StandardBorelSpace S] [Nonempty S] [MeasurableSpace A]
    (P : POMDPModel S S A) {r R p : ℝ} (hDeg : IntermittentlyDegradedObs P r R p) :
    FiniteEstimationError P (fun _ h ↦ lastObs h) ∧
      ∀ t < P.horizon, estError P (fun _ h ↦ lastObs h) t ≤ (1 - p) * r + p * R := by
  have hR_nonneg : 0 ≤ R := hDeg.r_nonneg.trans hDeg.r_le_R
  have hRr_nonneg : 0 ≤ R - r := sub_nonneg.2 hDeg.r_le_R
  have herr_nonneg : 0 ≤ (1 - p) * r + p * R := by
    have h1 : 0 ≤ (1 - p) * r := mul_nonneg (sub_nonneg.2 hDeg.p_le_one) hDeg.r_nonneg
    have h2 : 0 ≤ p * R := mul_nonneg hDeg.p_nonneg hR_nonneg
    linarith
  have hbound_h : ∀ t < P.horizon, ∀ h : History S A t,
      Integrable (fun s ↦ dist s (lastObs h)) (beliefState P t h) ∧
        condExpState P t (fun s ↦ dist s (lastObs h)) h ≤ (1 - p) * r + p * R := by
    intro t ht h
    have hmeas : Measurable (fun s : S ↦ dist s (lastObs h)) :=
      Continuous.measurable (continuous_id.dist continuous_const)
    have hint : Integrable (fun s ↦ dist s (lastObs h)) (beliefState P t h) := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable R ?_
      filter_upwards [hDeg.ae_le_R t ht h] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      exact hs
    let B : Set S := {s : S | r < dist s (lastObs h)}
    have hB : MeasurableSet B := measurableSet_lt measurable_const hmeas
    have hdom : ∀ᵐ s ∂beliefState P t h,
        dist s (lastObs h) ≤ r + (R - r) * B.indicator (fun _ ↦ (1 : ℝ)) s := by
      filter_upwards [hDeg.ae_le_R t ht h] with s hs
      by_cases hsB : s ∈ B
      · rw [Set.indicator_of_mem hsB]
        linarith
      · have hle : dist s (lastObs h) ≤ r := not_lt.mp hsB
        rw [Set.indicator_of_notMem hsB]
        linarith
    have hint_ind : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) (beliefState P t h) :=
      (integrable_const (1 : ℝ)).indicator hB
    have hint_rhs :
        Integrable (fun s : S ↦ r + (R - r) * B.indicator (fun _ ↦ (1 : ℝ)) s)
          (beliefState P t h) :=
      (integrable_const r).add (hint_ind.const_mul (R - r))
    have hprob_real : (beliefState P t h).real B ≤ p := by
      rw [Measure.real, ← ENNReal.toReal_ofReal hDeg.p_nonneg]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hDeg.prob_bad_le t ht h)
    refine ⟨hint, ?_⟩
    calc condExpState P t (fun s ↦ dist s (lastObs h)) h
        ≤ ∫ s, (r + (R - r) * B.indicator (fun _ ↦ (1 : ℝ)) s) ∂beliefState P t h :=
          integral_mono_ae hint hint_rhs hdom
      _ = r + (R - r) * (beliefState P t h).real B := by
          rw [integral_add (integrable_const r) (hint_ind.const_mul (R - r)),
            integral_const, integral_const_mul, integral_indicator_const (1 : ℝ) hB]
          simp [Measure.real]
      _ ≤ r + (R - r) * p := by
          gcongr
      _ = (1 - p) * r + p * R := by ring
  refine ⟨finiteEstimationError_mk P (fun t ht h ↦ (hbound_h t ht h).1)
    (fun t ht ↦ ⟨(1 - p) * r + p * R, ?_⟩), fun t ht ↦ ?_⟩
  · rintro _ ⟨h, rfl⟩
    exact (hbound_h t ht h).2
  · exact estError_le P herr_nonneg fun h ↦ (hbound_h t ht h).2

/-- **Section 3.2 (Intermittently degraded observation, eq. 466)**:
Under intermittently degraded observations (`d_S ≤ r` on `E_t`, `d_S ≤ R` on `E_t^c` with
`ℙ(E_t^c | h_t) ≤ p`), the certainty equivalent policy `μ^ℰ_t(h_t) = π^M_t(y_t)` satisfies
`W^{P, μ^ℰ}_t(h_t) - W^P_t(h_t) ≤ 2 [(1 - p) r + p R] L^M_t`. -/
theorem example_2_intermittent_obs {S : Type u₁} {A : Type u₂}
    [PseudoMetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace A] [Nonempty A]
    (P : POMDPModel S S A) {r R p : ℝ} (hDeg : IntermittentlyDegradedObs P r R p)
    (LP Lc : ℕ → ℝ≥0)
    (hLipP : ∀ t, t + 1 < P.horizon → ∀ (s s' : S) (a : A),
      TauCeti.wassersteinEDist 1 (stateKernel P t (s, a)) (stateKernel P t (s', a)) ≤
        ENNReal.ofReal ((LP t : ℝ) * dist s s'))
    (hLipC : ∀ t < P.horizon, ∀ (s s' : S) (a : A),
      |P.cost t s a - P.cost t s' a| ≤ (Lc t : ℝ) * dist s s')
    (hSel : SatisfiesMeasurableSelection P.toMDP)
    {t : ℕ} (ht : t < P.horizon) (h : History S A t) :
    pomdpPolicyValue P (cePolicy P (fun _ h' ↦ lastObs h') hSel) t h -
        pomdpOptimalValue P t h ≤
      2 * ((1 - p) * r + p * R) * mdpLipConst P.toMDP hSel LP Lc t := by
  obtain ⟨hFin, heta⟩ := degradedObs_estError_le P hDeg
  have hSmooth := smoothnessAssumption_of_linear P LP Lc hLipP hLipC
  have hthm := theorem_1_main_real P measurable_lastObs hSel hSmooth hFin ht
    (fun τ _ hτ ↦ Or.inr (lipENorm_mdpOptimalValue_ne_top P.toMDP hSel LP Lc hLipP hLipC
      (by simp only [POMDPModel.toMDP_horizon] at *; omega))) h
  have hbnd := aisBound_linear_le_mul_mdpLipConst P.toMDP hSel LP Lc
    (r := (1 - p) * r + p * R)
    (ε := fun τ ↦ (Lc τ : ℝ) * estError P (fun _ h' ↦ lastObs h') τ)
    (δ := fun τ ↦ (LP τ : ℝ) * estError P (fun _ h' ↦ lastObs h') τ +
      estError P (fun _ h' ↦ lastObs h') (τ + 1))
    (fun τ hτ ↦ by
      simp only [POMDPModel.toMDP_horizon] at hτ
      have hmul := mul_le_mul_of_nonneg_left (heta τ hτ) (Lc τ).coe_nonneg
      linarith)
    (fun τ hτ ↦ by
      simp only [POMDPModel.toMDP_horizon] at hτ
      have h1 := mul_le_mul_of_nonneg_left (heta τ (by omega)) (LP τ).coe_nonneg
      have h2 := heta (τ + 1) hτ
      linarith)
    ht
  simp only [POMDPModel.toMDP_horizon] at hthm hbnd ⊢
  linarith

/-! ### 5. Section 3.3: Bounded observation noise with state quantization -/

/-- State quantizer partitioning `S` into `K` cells indexed by `Fin K` with cell representatives
`rep : Fin K → S`, pullback metric `d(k_1, k_2) = d_S(rep k_1, rep k_2)`, and maximum cell
radius `R ≥ 0`. -/
structure StateQuantizer (S : Type u₁) (K : ℕ) [PseudoMetricSpace S] [MeasurableSpace S] where
  /-- Measurable cell assignment `q : S → Fin K`. -/
  cellOf : S → Fin K
  cellOfMeasurable : Measurable cellOf
  /-- Representative element `ŝ_k ∈ S` for each cell `k`. -/
  rep : Fin K → S
  /-- Each representative belongs to its own cell (`q(ŝ_k) = k`). -/
  cellOf_rep : ∀ k : Fin K, cellOf (rep k) = k
  /-- Maximum cell radius `R ≥ 0`. -/
  radius : ℝ
  radius_nonneg : 0 ≤ radius
  /-- Every state lies within distance `R` of its cell representative. -/
  dist_rep_le : ∀ s : S, dist s (rep (cellOf s)) ≤ radius

/-- Pullback pseudometric on `Fin K` induced by `rep : Fin K → S`:
`d(k_1, k_2) = d_S(rep k_1, rep k_2)`. -/
def QuantizedIndex (S : Type u₁) (K : ℕ) [PseudoMetricSpace S] [MeasurableSpace S]
    (_Q : StateQuantizer S K) : Type :=
  Fin K

/-- Extract the underlying `Fin K` index of a `QuantizedIndex`. -/
def QuantizedIndex.toFin {S : Type u₁} {K : ℕ} [PseudoMetricSpace S] [MeasurableSpace S]
    {Q : StateQuantizer S K} (k : QuantizedIndex S K Q) : Fin K := k

/-- Embed a `Fin K` cell index into `QuantizedIndex`. -/
def QuantizedIndex.ofFin {S : Type u₁} {K : ℕ} [PseudoMetricSpace S] [MeasurableSpace S]
    {Q : StateQuantizer S K} (k : Fin K) : QuantizedIndex S K Q := k

instance instFintypeQuantizedIndex {S : Type u₁} {K : ℕ} [PseudoMetricSpace S] [MeasurableSpace S]
    (Q : StateQuantizer S K) : Fintype (QuantizedIndex S K Q) :=
  inferInstanceAs (Fintype (Fin K))

instance instMeasurableSpaceQuantizedIndex {S : Type u₁} {K : ℕ} [PseudoMetricSpace S]
    [MeasurableSpace S] (Q : StateQuantizer S K) : MeasurableSpace (QuantizedIndex S K Q) :=
  ⊤

instance instDiscreteMeasurableSpaceQuantizedIndex {S : Type u₁} {K : ℕ} [PseudoMetricSpace S]
    [MeasurableSpace S] (Q : StateQuantizer S K) :
    DiscreteMeasurableSpace (QuantizedIndex S K Q) :=
  ⟨fun _ ↦ trivial⟩

instance instPseudoMetricSpaceQuantizedIndex {S : Type u₁} {K : ℕ} [PseudoMetricSpace S]
    [MeasurableSpace S] (Q : StateQuantizer S K) : PseudoMetricSpace (QuantizedIndex S K Q) where
  dist k₁ k₂ := dist (Q.rep k₁.toFin) (Q.rep k₂.toFin)
  dist_self k := dist_self (Q.rep k.toFin)
  dist_comm k₁ k₂ := dist_comm (Q.rep k₁.toFin) (Q.rep k₂.toFin)
  dist_triangle k₁ k₂ k₃ := dist_triangle (Q.rep k₁.toFin) (Q.rep k₂.toFin) (Q.rep k₃.toFin)
  edist_dist k₁ k₂ := by
    dsimp [edist, PseudoMetricSpace.toEDist, dist]
    rw [ENNReal.ofReal_eq_coe_nnreal]

instance instMetricSpaceQuantizedIndex {S : Type u₁} {K : ℕ} [MetricSpace S]
    [MeasurableSpace S] (Q : StateQuantizer S K) : MetricSpace (QuantizedIndex S K Q) where
  toPseudoMetricSpace := instPseudoMetricSpaceQuantizedIndex Q
  eq_of_dist_eq_zero {k₁ k₂} h := by
    have hrep : Q.rep k₁.toFin = Q.rep k₂.toFin := dist_eq_zero.1 h
    have hfin : k₁.toFin = k₂.toFin := by
      have hcell := congrArg Q.cellOf hrep
      simpa only [Q.cellOf_rep] using hcell
    exact hfin

instance instBorelSpaceQuantizedIndex {S : Type u₁} {K : ℕ} [MetricSpace S]
    [MeasurableSpace S] (Q : StateQuantizer S K) : BorelSpace (QuantizedIndex S K Q) :=
  ⟨by rw [borel_eq_top_of_discrete]; rfl⟩

@[simp] theorem dist_quantizedIndex_ofFin {S : Type u₁} {K : ℕ}
    [PseudoMetricSpace S] [MeasurableSpace S] (Q : StateQuantizer S K) (k₁ k₂ : Fin K) :
    dist (QuantizedIndex.ofFin (Q := Q) k₁) (QuantizedIndex.ofFin (Q := Q) k₂) =
      dist (Q.rep k₁) (Q.rep k₂) := by
  rfl

/-- State abstraction induced by a finite `StateQuantizer` with Dirac lifting kernels at `rep k`. -/
def StateQuantizer.toAbstraction {S : Type u₁} {K : ℕ} [PseudoMetricSpace S] [MeasurableSpace S]
    (Q : StateQuantizer S K) : StateAbstraction S (QuantizedIndex S K Q) where
  phi s := QuantizedIndex.ofFin (Q.cellOf s)
  phiMeasurable := (measurable_of_finite QuantizedIndex.ofFin).comp Q.cellOfMeasurable
  liftKernelP := fun _ ↦
    Kernel.deterministic (fun k : QuantizedIndex S K Q ↦ Q.rep k.toFin) (measurable_of_finite _)
  isMarkovLiftKernelP := fun _ ↦ inferInstance
  liftKernelP_fiber := fun _ k ↦ by
    have hmeas : Measurable (fun s : S ↦ QuantizedIndex.ofFin (Q := Q) (Q.cellOf s)) :=
      (measurable_of_finite QuantizedIndex.ofFin).comp Q.cellOfMeasurable
    rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (hmeas (measurableSet_singleton k))]
    have hmem :
        Q.rep k.toFin ∈ (fun s : S ↦ QuantizedIndex.ofFin (Q := Q) (Q.cellOf s)) ⁻¹' {k} := by
      simp only [QuantizedIndex.ofFin, QuantizedIndex.toFin]
      exact Q.cellOf_rep k
    simp [hmem]
  liftKernelC := fun _ ↦
    Kernel.deterministic (fun k : QuantizedIndex S K Q ↦ Q.rep k.toFin) (measurable_of_finite _)
  isMarkovLiftKernelC := fun _ ↦ inferInstance
  liftKernelC_fiber := fun _ k ↦ by
    have hmeas : Measurable (fun s : S ↦ QuantizedIndex.ofFin (Q := Q) (Q.cellOf s)) :=
      (measurable_of_finite QuantizedIndex.ofFin).comp Q.cellOfMeasurable
    rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (hmeas (measurableSet_singleton k))]
    have hmem :
        Q.rep k.toFin ∈ (fun s : S ↦ QuantizedIndex.ofFin (Q := Q) (Q.cellOf s)) ⁻¹' {k} := by
      simp only [QuantizedIndex.ofFin, QuantizedIndex.toFin]
      exact Q.cellOf_rep k
    simp [hmem]

@[simp] theorem StateQuantizer.toAbstraction_phi {S : Type u₁} {K : ℕ}
    [PseudoMetricSpace S] [MeasurableSpace S] (Q : StateQuantizer S K) (s : S) :
    Q.toAbstraction.phi s = QuantizedIndex.ofFin (Q.cellOf s) := by
  exact (by rfl : Q.toAbstraction.phi s = _)

/-- Abstract state estimator `ℰ_t(h_t) = φ(y_t)` for state quantization (Section 3.3, line 490). -/
@[expose] def stateQuantizationEst {S : Type u₁} {A : Type u₂} {K : ℕ}
    [PseudoMetricSpace S] [MeasurableSpace S] (Q : StateQuantizer S K)
    (τ : ℕ) (h' : History S A τ) : QuantizedIndex S K Q :=
  QuantizedIndex.ofFin (Q.cellOf (lastObs h'))

/-- **Section 3.3 (Bounded observation noise with state quantization, eqs. 502–514)**:
With bounded observation noise `d_S(Y_t, S_t) ≤ r`, quantization radius `R`, abstract estimator
`ℰ_t(h_t) = φ(y_t)`, and Assumptions 4–5 (`hSel`, `hSmooth`), we have `η_τ ≤ r + 2 R`,
`ε_τ ≤ F^c_τ(r + 2 R)`, `δ_τ ≤ F^P_τ(r + 2 R) + r + 2 R`, and the Theorem 2 sub-optimality bound
`W^{P, μ^ℰ}_t(h_t) - W^P_t(h_t) ≤ 2 α_t`. -/
theorem example_3_state_quantization {S : Type u₁} {A : Type u₂} {K : ℕ}
    [MetricSpace S] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace A] [Nonempty A]
    (P : POMDPModel S S A) {r : ℝ} (hr : 0 ≤ r) (hNoise : BoundedObsNoise P r)
    (Q : StateQuantizer S K) {FP Fc : ℕ → ℝ → ℝ}
    (hSmooth : AbstractSmoothnessAssumption P Q.toAbstraction FP Fc)
    (hSel : SatisfiesMeasurableSelection (abstractMDP P Q.toAbstraction))
    {t : ℕ} (ht : t < P.horizon) (h : History S A t) :
    FiniteAbstractEstimationError P Q.toAbstraction (stateQuantizationEst Q) ∧
      (∀ τ < P.horizon,
        abstractEstError P Q.toAbstraction (stateQuantizationEst Q) τ ≤ r + 2 * Q.radius) ∧
      (∀ τ < P.horizon,
        Fc τ (abstractEstError P Q.toAbstraction (stateQuantizationEst Q) τ) ≤
          Fc τ (r + 2 * Q.radius)) ∧
      (∀ τ, τ + 1 < P.horizon →
        FP τ (abstractEstError P Q.toAbstraction (stateQuantizationEst Q) τ) +
            abstractEstError P Q.toAbstraction (stateQuantizationEst Q) (τ + 1) ≤
          FP τ (r + 2 * Q.radius) + (r + 2 * Q.radius)) ∧
      ENNReal.ofReal
          (pomdpPolicyValue P
              (abstractCEPolicy P Q.toAbstraction (stateQuantizationEst Q) hSel) t h -
            pomdpOptimalValue P t h) ≤
        2 * aisEBound P.horizon
          (fun τ ↦ Fc τ (abstractEstError P Q.toAbstraction (stateQuantizationEst Q) τ))
          (fun τ ↦ FP τ (abstractEstError P Q.toAbstraction (stateQuantizationEst Q) τ) +
            abstractEstError P Q.toAbstraction (stateQuantizationEst Q) (τ + 1))
          (mdpOptimalValue (abstractMDP P Q.toAbstraction) hSel) t ∧
      ENNReal.ofReal
          (pomdpPolicyValue P
              (abstractCEPolicy P Q.toAbstraction (stateQuantizationEst Q) hSel) t h -
            pomdpOptimalValue P t h) ≤
        2 * aisEBound P.horizon
          (fun τ ↦ Fc τ (r + 2 * Q.radius))
          (fun τ ↦ FP τ (r + 2 * Q.radius) + (r + 2 * Q.radius))
          (mdpOptimalValue (abstractMDP P Q.toAbstraction) hSel) t := by
  let φ := Q.toAbstraction
  let E : (τ : ℕ) → History S A τ → QuantizedIndex S K Q := stateQuantizationEst Q
  change FiniteAbstractEstimationError P φ E ∧
    (∀ τ < P.horizon, abstractEstError P φ E τ ≤ r + 2 * Q.radius) ∧
    (∀ τ < P.horizon, Fc τ (abstractEstError P φ E τ) ≤ Fc τ (r + 2 * Q.radius)) ∧
    (∀ τ, τ + 1 < P.horizon →
      FP τ (abstractEstError P φ E τ) + abstractEstError P φ E (τ + 1) ≤
        FP τ (r + 2 * Q.radius) + (r + 2 * Q.radius)) ∧
    ENNReal.ofReal (pomdpPolicyValue P (abstractCEPolicy P φ E hSel) t h -
        pomdpOptimalValue P t h) ≤
      2 * aisEBound P.horizon
        (fun τ ↦ Fc τ (abstractEstError P φ E τ))
        (fun τ ↦ FP τ (abstractEstError P φ E τ) + abstractEstError P φ E (τ + 1))
        (mdpOptimalValue (abstractMDP P φ) hSel) t ∧
    ENNReal.ofReal (pomdpPolicyValue P (abstractCEPolicy P φ E hSel) t h -
        pomdpOptimalValue P t h) ≤
      2 * aisEBound P.horizon
        (fun τ ↦ Fc τ (r + 2 * Q.radius))
        (fun τ ↦ FP τ (r + 2 * Q.radius) + (r + 2 * Q.radius))
        (mdpOptimalValue (abstractMDP P φ) hSel) t
  have hR_nonneg : 0 ≤ r + 2 * Q.radius := by linarith [Q.radius_nonneg]
  have hpt : ∀ τ < P.horizon, ∀ h' : History S A τ,
      ∀ᵐ s ∂beliefState P τ h', dist (φ.phi s) (E τ h') ≤ r + 2 * Q.radius := by
    intro τ hτ h'
    filter_upwards [hNoise τ hτ h'] with s hs
    simp only [φ, StateQuantizer.toAbstraction_phi, E, stateQuantizationEst,
      dist_quantizedIndex_ofFin]
    calc dist (Q.rep (Q.cellOf s)) (Q.rep (Q.cellOf (lastObs h')))
        ≤ dist (Q.rep (Q.cellOf s)) s + dist s (Q.rep (Q.cellOf (lastObs h'))) :=
          dist_triangle _ _ _
      _ ≤ dist (Q.rep (Q.cellOf s)) s +
            (dist s (lastObs h') + dist (lastObs h') (Q.rep (Q.cellOf (lastObs h')))) := by
          gcongr; exact dist_triangle _ _ _
      _ = dist s (Q.rep (Q.cellOf s)) + dist s (lastObs h') +
            dist (lastObs h') (Q.rep (Q.cellOf (lastObs h'))) := by
          rw [dist_comm (Q.rep (Q.cellOf s)) s]; ring
      _ ≤ Q.radius + r + Q.radius :=
          add_le_add (add_le_add (Q.dist_rep_le s) hs) (Q.dist_rep_le (lastObs h'))
      _ = r + 2 * Q.radius := by ring
  have hbound_h : ∀ τ < P.horizon, ∀ h' : History S A τ,
      Integrable (fun s ↦ dist (φ.phi s) (E τ h')) (beliefState P τ h') ∧
        condExpState P τ (fun s ↦ dist (φ.phi s) (E τ h')) h' ≤ r + 2 * Q.radius := by
    intro τ hτ h'
    have hmeas : Measurable (fun s : S ↦ dist (φ.phi s) (E τ h')) :=
      (measurable_of_finite (fun k : Fin K ↦ dist (Q.rep k) (Q.rep (E τ h').toFin))).comp
        Q.cellOfMeasurable
    have hint :
        Integrable (fun s ↦ dist (φ.phi s) (E τ h')) (beliefState P τ h') := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable (r + 2 * Q.radius) ?_
      filter_upwards [hpt τ hτ h'] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      exact hs
    refine ⟨hint, ?_⟩
    calc condExpState P τ (fun s ↦ dist (φ.phi s) (E τ h')) h'
        ≤ ∫ _ : S, (r + 2 * Q.radius) ∂beliefState P τ h' := by
          refine integral_mono_ae hint (integrable_const _) ?_
          filter_upwards [hpt τ hτ h'] with s hs
          exact hs
      _ = r + 2 * Q.radius := by simp
  have hFin : FiniteAbstractEstimationError P φ E :=
    ⟨fun τ hτ h' ↦ (hbound_h τ hτ h').1, fun τ hτ ↦ ⟨r + 2 * Q.radius, by
      rintro _ ⟨h', rfl⟩; exact (hbound_h τ hτ h').2⟩⟩
  have heta : ∀ τ < P.horizon, abstractEstError P φ E τ ≤ r + 2 * Q.radius :=
    fun τ hτ ↦ abstractEstError_le P φ hR_nonneg fun h' ↦ (hbound_h τ hτ h').2
  have hFc_le : ∀ τ < P.horizon,
      Fc τ (abstractEstError P φ E τ) ≤ Fc τ (r + 2 * Q.radius) := fun τ hτ ↦
    hSmooth.mono_Fc τ hτ (abstractEstError_nonneg P φ hFin hτ) hR_nonneg (heta τ hτ)
  have hFP_le : ∀ τ, τ + 1 < P.horizon →
      FP τ (abstractEstError P φ E τ) + abstractEstError P φ E (τ + 1) ≤
        FP τ (r + 2 * Q.radius) + (r + 2 * Q.radius) := by
    intro τ hτ
    have hτ0 : τ < P.horizon := by omega
    have h1 := hSmooth.mono_FP τ hτ
      (abstractEstError_nonneg P φ hFin hτ0) hR_nonneg (heta τ hτ0)
    have h2 := heta (τ + 1) hτ
    linarith
  have hEMeas : ∀ τ : ℕ, Measurable (E τ) := fun τ ↦
    (measurable_of_finite QuantizedIndex.ofFin).comp
      (Q.cellOfMeasurable.comp (measurable_lastObs τ))
  have hthm := theorem_2_main_abstract P φ hEMeas hSel hSmooth hFin ht h
  have hmono := aisEBound_mono (mdpOptimalValue (abstractMDP P φ) hSel) ht hFc_le hFP_le
  refine ⟨hFin, heta, hFc_le, hFP_le, hthm,
    le_trans hthm (mul_le_mul_of_nonneg_left hmono zero_le)⟩

/-! ### 6. Section 3.4: Certainty equivalence in learning / adaptive control -/

/-- Joint state space `X × Θ` equipped with the `ℓ_1` product metric
`d((x_1, θ_1), (x_2, θ_2)) = d_X(x_1, x_2) + d_Θ(θ_1, θ_2)` (Section 3.4, line 520). -/
structure ParamState (X : Type u₁) (Θ : Type u₂) where
  /-- Observable plant state `x ∈ X`. -/
  state : X
  /-- Unknown static parameter `θ ∈ Θ`. -/
  param : Θ

instance instPseudoMetricSpaceParamState {X : Type u₁} {Θ : Type u₂}
    [PseudoMetricSpace X] [PseudoMetricSpace Θ] : PseudoMetricSpace (ParamState X Θ) where
  dist p q := dist p.state q.state + dist p.param q.param
  dist_self p := by simp
  dist_comm p q := by simp [dist_comm]
  dist_triangle p q r := by
    calc dist p.state r.state + dist p.param r.param
        ≤ (dist p.state q.state + dist q.state r.state) +
            (dist p.param q.param + dist q.param r.param) :=
          add_le_add (dist_triangle _ _ _) (dist_triangle _ _ _)
      _ = (dist p.state q.state + dist p.param q.param) +
            (dist q.state r.state + dist q.param r.param) := by ring
  edist_dist p q := by
    dsimp [edist, PseudoMetricSpace.toEDist, dist]
    rw [ENNReal.ofReal_eq_coe_nnreal]

instance instMeasurableSpaceParamState {X : Type u₁} {Θ : Type u₂}
    [MeasurableSpace X] [MeasurableSpace Θ] : MeasurableSpace (ParamState X Θ) :=
  MeasurableSpace.comap (fun p ↦ (p.state, p.param)) Prod.instMeasurableSpace

instance instMeasurableSingletonClassParamState {X : Type u₁} {Θ : Type u₂}
    [MeasurableSpace X] [MeasurableSpace Θ]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Θ] :
    MeasurableSingletonClass (ParamState X Θ) where
  measurableSet_singleton p := by
    refine ⟨{(p.state, p.param)}, measurableSet_singleton _, ?_⟩
    ext q
    cases p
    cases q
    simp

instance instNonemptyParamState {X : Type u₁} {Θ : Type u₂} [Nonempty X] [Nonempty Θ] :
    Nonempty (ParamState X Θ) :=
  ⟨⟨Classical.arbitrary X, Classical.arbitrary Θ⟩⟩

/-- Homeomorphism between `ParamState X Θ` (with the `ℓ_1` product metric) and `X × Θ`. -/
def paramStateHomeomorph (X : Type u₁) (Θ : Type u₂)
    [PseudoMetricSpace X] [PseudoMetricSpace Θ] :
    ParamState X Θ ≃ₜ X × Θ where
  toFun p := (p.state, p.param)
  invFun p := ⟨p.1, p.2⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl
  continuous_toFun := by
    rw [Metric.continuous_iff]
    intro p ε hε
    refine ⟨ε, hε, fun q hq ↦ ?_⟩
    have h1 : dist q.state p.state ≤ dist q p := by
      change dist q.state p.state ≤ dist q.state p.state + dist q.param p.param
      linarith [dist_nonneg (x := q.param) (y := p.param)]
    have h2 : dist q.param p.param ≤ dist q p := by
      change dist q.param p.param ≤ dist q.state p.state + dist q.param p.param
      linarith [dist_nonneg (x := q.state) (y := p.state)]
    exact max_lt (lt_of_le_of_lt h1 hq) (lt_of_le_of_lt h2 hq)
  continuous_invFun := by
    rw [Metric.continuous_iff]
    intro p ε hε
    refine ⟨ε / 2, half_pos hε, fun q hq ↦ ?_⟩
    change dist q.1 p.1 + dist q.2 p.2 < ε
    have hq' := max_lt_iff.1 hq
    linarith [hq'.1, hq'.2]

instance instPolishSpaceParamState (X : Type u₁) (Θ : Type u₂)
    [PseudoMetricSpace X] [PolishSpace X] [PseudoMetricSpace Θ] [PolishSpace Θ] :
    PolishSpace (ParamState X Θ) :=
  (paramStateHomeomorph X Θ).isClosedEmbedding.polishSpace

instance instBorelSpaceParamState (X : Type u₁) (Θ : Type u₂)
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [SecondCountableTopologyEither X Θ] :
    BorelSpace (ParamState X Θ) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · change MeasurableSpace.comap (paramStateHomeomorph X Θ) inferInstance ≤ borel (ParamState X Θ)
    rw [@BorelSpace.measurable_eq (X × Θ) _ _ inferInstance, MeasurableSpace.comap_le_iff_le_map]
    refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
    exact MeasurableSpace.measurableSet_generateFrom
      (hs.preimage (paramStateHomeomorph X Θ).continuous)
  · change borel (ParamState X Θ) ≤ MeasurableSpace.comap (paramStateHomeomorph X Θ) inferInstance
    rw [@BorelSpace.measurable_eq (X × Θ) _ _ inferInstance]
    refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
    refine ⟨(paramStateHomeomorph X Θ).symm ⁻¹' s,
      MeasurableSpace.measurableSet_generateFrom
        (hs.preimage (paramStateHomeomorph X Θ).symm.continuous), ?_⟩
    ext p
    simp

private lemma measurable_paramState_mk_const {X : Type u₁} {Θ : Type u₂}
    [MeasurableSpace X] [MeasurableSpace Θ] (θ : Θ) :
    Measurable (fun x : X ↦ (⟨x, θ⟩ : ParamState X Θ)) := by
  refine Measurable.of_comap_le ?_
  change MeasurableSpace.comap (fun x : X ↦ (⟨x, θ⟩ : ParamState X Θ))
      (MeasurableSpace.comap (fun p : ParamState X Θ ↦ (p.state, p.param))
        Prod.instMeasurableSpace) ≤ _
  rw [MeasurableSpace.comap_comp]
  exact (measurable_id.prodMk measurable_const).comap_le

/-- **Section 3.4 (`eq:eta_mdp_learning`, Adaptive / learning control)**:
When `S_t = (X_t, Θ)` with `X_t` observed in `h_t` (`X_t = x_t` a.s. under `b_{t|t}(· | h_t)`)
and `ℰ_t(h_t) = (x_t, θ̂_t(h_t))`, the worst-case state estimation error equals the worst-case
parameter estimation error:
`η_t = sup_{h_t} 𝔼[d_S(S_t, ℰ_t(h_t)) | h_t] = sup_{h_t} 𝔼[d_Θ(Θ, θ̂_t(h_t)) | h_t]`. -/
theorem example_4_adaptive_learning_estError {X : Type u₁} {Θ : Type u₂} {Y : Type u₃} {A : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Θ]
    [MeasurableSpace X] [MeasurableSpace Θ] [StandardBorelSpace (ParamState X Θ)]
    [Nonempty (ParamState X Θ)]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace A]
    (P : POMDPModel (ParamState X Θ) Y A)
    (obsX : {t : ℕ} → History Y A t → X)
    (thetaHat : (t : ℕ) → History Y A t → Θ)
    (hObsX : ∀ t < P.horizon, ∀ h : History Y A t,
      ∀ᵐ s ∂beliefState P t h, s.state = obsX h)
    {t : ℕ} (ht : t < P.horizon) :
    estError P (fun τ h ↦ ⟨obsX h, thetaHat τ h⟩) t =
      ⨆ h : History Y A t, condExpState P t (fun s ↦ dist s.param (thetaHat t h)) h := by
  rw [estError_eq_iSup P]
  congr 1
  funext h
  refine integral_congr_ae ?_
  filter_upwards [hObsX t ht h] with s hs
  change dist s.state (obsX h) + dist s.param (thetaHat t h) = dist s.param (thetaHat t h)
  rw [hs, dist_self, zero_add]

/-- Joint transition Lipschitz bound on `S = X × Θ` derived from the `L^P`-Lipschitz plant
kernel assumption `eq:Lip-P-learn`: because the static parameter `θ` is preserved deterministically
(`θ_{t+1} = θ_t`), the joint kernel `P_{S,t}(· | (x, θ), a) = P_{X,θ}(· | x, a) ⊗ δ_θ` has
1-Wasserstein Lipschitz constant `L^P + 1`. -/
theorem adaptiveLearning_joint_lipP {X : Type u₁} {Θ : Type u₂} {A : Type*}
    [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Θ] [PolishSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MeasurableSpace A]
    (PX : Θ → Kernel (X × A) X) [∀ θ, IsMarkovKernel (PX θ)] (LP : ℝ≥0)
    (hLipP : ∀ (x x' : X) (θ θ' : Θ) (a : A),
      TauCeti.wassersteinEDist 1 (PX θ (x, a)) (PX θ' (x', a)) ≤
        ENNReal.ofReal ((LP : ℝ) * (dist x x' + dist θ θ')))
    (s s' : ParamState X Θ) (a : A) :
    TauCeti.wassersteinEDist 1
        ((PX s.param (s.state, a)).map (fun x' ↦ (⟨x', s.param⟩ : ParamState X Θ)))
        ((PX s'.param (s'.state, a)).map (fun x' ↦ (⟨x', s'.param⟩ : ParamState X Θ))) ≤
      ENNReal.ofReal (((LP : ℝ) + 1) * (dist s.state s'.state + dist s.param s'.param)) := by
  let f : X → ParamState X Θ := fun x' ↦ ⟨x', s.param⟩
  let g : X → ParamState X Θ := fun x' ↦ ⟨x', s'.param⟩
  have hf_meas : Measurable f := measurable_paramState_mk_const s.param
  have hg_meas : Measurable g := measurable_paramState_mk_const s'.param
  have hw_le :
      TauCeti.wassersteinEDist 1 ((PX s.param (s.state, a)).map f)
          ((PX s'.param (s'.state, a)).map g) ≤
        TauCeti.wassersteinEDist 1 (PX s.param (s.state, a)) (PX s'.param (s'.state, a)) +
          ENNReal.ofReal (dist s.param s'.param) := by
    rw [← tsub_le_iff_right]
    refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
    rw [tsub_le_iff_right]
    have _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hmap := TauCeti.wassersteinEDist_map_le_eLpNorm hπ
      hf_meas.aestronglyMeasurable hg_meas.aestronglyMeasurable (p := 1)
    have hfg_meas : Measurable (fun q : X × X ↦ edist (f q.1) (g q.2)) :=
      measurable_edist.comp ((hf_meas.comp measurable_fst).prodMk (hg_meas.comp measurable_snd))
    have hq_meas : Measurable (fun q : X × X ↦ edist q.1 q.2) := measurable_edist
    have he1 :
        eLpNorm (fun q : X × X ↦ edist (f q.1) (g q.2)) 1 π =
          ∫⁻ q : X × X, edist (f q.1) (g q.2) ∂π := by
      rw [eLpNorm_one_eq_lintegral_eNorm hfg_meas.aestronglyMeasurable]
      rfl
    have he2 :
        eLpNorm (fun q : X × X ↦ edist q.1 q.2) 1 π =
          ∫⁻ q : X × X, edist q.1 q.2 ∂π := by
      rw [eLpNorm_one_eq_lintegral_eNorm hq_meas.aestronglyMeasurable]
      rfl
    have hfun :
        (fun q : X × X ↦ edist (f q.1) (g q.2)) =
          fun q : X × X ↦ edist q.1 q.2 + ENNReal.ofReal (dist s.param s'.param) := by
      funext q
      rw [edist_dist]
      change ENNReal.ofReal (dist q.1 q.2 + dist s.param s'.param) = _
      rw [ENNReal.ofReal_add dist_nonneg dist_nonneg, ← edist_dist q.1 q.2]
    calc TauCeti.wassersteinEDist 1 ((PX s.param (s.state, a)).map f)
            ((PX s'.param (s'.state, a)).map g)
        ≤ eLpNorm (fun q : X × X ↦ edist (f q.1) (g q.2)) 1 π := hmap
      _ = ∫⁻ q : X × X, (edist q.1 q.2 + ENNReal.ofReal (dist s.param s'.param)) ∂π := by
          rw [he1, hfun]
      _ = ∫⁻ q : X × X, edist q.1 q.2 ∂π +
            ∫⁻ _ : X × X, ENNReal.ofReal (dist s.param s'.param) ∂π :=
          lintegral_add_right _ measurable_const
      _ = eLpNorm (fun q : X × X ↦ edist q.1 q.2) 1 π + ENNReal.ofReal (dist s.param s'.param) := by
          rw [he2, lintegral_const, measure_univ, mul_one]
  have h1 := hLipP s.state s'.state s.param s'.param a
  have h2 : ENNReal.ofReal (dist s.param s'.param) ≤
      ENNReal.ofReal (dist s.state s'.state + dist s.param s'.param) :=
    ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left dist_nonneg)
  calc TauCeti.wassersteinEDist 1 ((PX s.param (s.state, a)).map f)
          ((PX s'.param (s'.state, a)).map g)
      ≤ TauCeti.wassersteinEDist 1 (PX s.param (s.state, a)) (PX s'.param (s'.state, a)) +
          ENNReal.ofReal (dist s.param s'.param) := hw_le
    _ ≤ ENNReal.ofReal ((LP : ℝ) * (dist s.state s'.state + dist s.param s'.param)) +
          ENNReal.ofReal (dist s.state s'.state + dist s.param s'.param) := add_le_add h1 h2
    _ = ENNReal.ofReal (((LP : ℝ) + 1) * (dist s.state s'.state + dist s.param s'.param)) := by
        rw [← ENNReal.ofReal_add (mul_nonneg (LP).coe_nonneg (add_nonneg dist_nonneg dist_nonneg))
          (add_nonneg dist_nonneg dist_nonneg)]
        congr 1
        ring

/-- **Section 3.4 (Adaptive / learning control sub-optimality bound, eqs. 548–552, amended)**:
Assuming `eq:Lip-P-learn` (`L^P`) on the plant kernel `P_{X,θ}` and `eq:Lip-c-learn` (`L^c`) on
the per-step cost `ℓ_θ`, measurable selection (`hSel`), and finite parameter estimation error
(`hFin`), the static-parameter joint kernel on `X × Θ` is `(L^P + 1)`-Lipschitz, and the certainty
equivalent policy `μ^ℰ_t(h_t) = π^M_t(x_t, θ̂_t(h_t))` satisfies
`W^{P, μ^ℰ}_t(h_t) - W^P_t(h_t) ≤ 2 α_t` with `ε_t = L^c η_t` and
`δ_t = (L^P + 1) η_t + η_{t+1}`, where `η_t = sup_{h_t} 𝔼[d_Θ(Θ, θ̂_t(h_t)) | h_t]`. -/
theorem example_4_adaptive_learning {X : Type u₁} {Θ : Type u₂} {Y : Type u₃} {A : Type*}
    [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Θ] [PolishSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Nonempty X] [Nonempty Θ]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace A] [Nonempty A]
    (P : POMDPModel (ParamState X Θ) Y A)
    (PX : Θ → Kernel (X × A) X) (hPX : ∀ θ, IsMarkovKernel (PX θ))
    (hStateKer : ∀ t, t + 1 < P.horizon → ∀ (s : ParamState X Θ) (a : A),
      stateKernel P t (s, a) =
        (PX s.param (s.state, a)).map (fun x' ↦ (⟨x', s.param⟩ : ParamState X Θ)))
    (ell : Θ → X → A → ℝ)
    (hCostEq : ∀ t < P.horizon, ∀ (s : ParamState X Θ) (a : A),
      P.cost t s a = ell s.param s.state a)
    (LP Lc : ℝ≥0)
    (hLipP : ∀ (x x' : X) (θ θ' : Θ) (a : A),
      TauCeti.wassersteinEDist 1 (PX θ (x, a)) (PX θ' (x', a)) ≤
        ENNReal.ofReal ((LP : ℝ) * (dist x x' + dist θ θ')))
    (hLipC : ∀ (x x' : X) (θ θ' : Θ) (a : A),
      |ell θ x a - ell θ' x' a| ≤ (Lc : ℝ) * (dist x x' + dist θ θ'))
    (obsX : {t : ℕ} → History Y A t → X)
    (thetaHat : (t : ℕ) → History Y A t → Θ)
    (hEMeas : ∀ t : ℕ,
      Measurable (fun h : History Y A t ↦ (⟨obsX h, thetaHat t h⟩ : ParamState X Θ)))
    (hObsX : ∀ t < P.horizon, ∀ h : History Y A t,
      ∀ᵐ s ∂beliefState P t h, s.state = obsX h)
    (hSel : SatisfiesMeasurableSelection P.toMDP)
    (hFin : FiniteEstimationError P (fun τ h ↦ ⟨obsX h, thetaHat τ h⟩))
    {t : ℕ} (ht : t < P.horizon) (h : History Y A t) :
    pomdpPolicyValue P
        (cePolicy P (fun τ h' ↦ (⟨obsX h', thetaHat τ h'⟩ : ParamState X Θ)) hSel) t h -
        pomdpOptimalValue P t h ≤
      2 * aisBound P.horizon
        (fun τ ↦ (Lc : ℝ) *
          ⨆ h' : History Y A τ, condExpState P τ (fun s ↦ dist s.param (thetaHat τ h')) h')
        (fun τ ↦ ((LP : ℝ) + 1) *
            (⨆ h' : History Y A τ,
              condExpState P τ (fun s ↦ dist s.param (thetaHat τ h')) h') +
          ⨆ h' : History Y A (τ + 1),
            condExpState P (τ + 1) (fun s ↦ dist s.param (thetaHat (τ + 1) h')) h')
        (mdpOptimalValue P.toMDP hSel) t := by
  let E : (τ : ℕ) → History Y A τ → ParamState X Θ := fun τ h' ↦ ⟨obsX h', thetaHat τ h'⟩
  let η : ℕ → ℝ := fun τ ↦
    ⨆ h' : History Y A τ, condExpState P τ (fun s ↦ dist s.param (thetaHat τ h')) h'
  let ε : ℕ → ℝ := fun τ ↦ (Lc : ℝ) * η τ
  let δ : ℕ → ℝ := fun τ ↦ ((LP : ℝ) + 1) * η τ + η (τ + 1)
  change pomdpPolicyValue P (cePolicy P E hSel) t h - pomdpOptimalValue P t h ≤
    2 * aisBound P.horizon ε δ (mdpOptimalValue P.toMDP hSel) t
  let _ := hPX
  let LP' : ℝ≥0 := LP + 1
  have hLipP_joint : ∀ t, t + 1 < P.horizon → ∀ (s s' : ParamState X Θ) (a : A),
      TauCeti.wassersteinEDist 1 (stateKernel P t (s, a)) (stateKernel P t (s', a)) ≤
        ENNReal.ofReal ((LP' : ℝ) * dist s s') := by
    intro τ hτ s s' a
    rw [hStateKer τ hτ s a, hStateKer τ hτ s' a]
    exact adaptiveLearning_joint_lipP PX LP hLipP s s' a
  have hLipC_joint : ∀ t < P.horizon, ∀ (s s' : ParamState X Θ) (a : A),
      |P.cost t s a - P.cost t s' a| ≤ (Lc : ℝ) * dist s s' := by
    intro τ hτ s s' a
    rw [hCostEq τ hτ s a, hCostEq τ hτ s' a]
    exact hLipC s.state s'.state s.param s'.param a
  have hSmooth : SmoothnessAssumption P (fun _ x ↦ (LP' : ℝ) * x) (fun _ x ↦ (Lc : ℝ) * x) :=
    smoothnessAssumption_of_linear P (fun _ ↦ LP') (fun _ ↦ Lc) hLipP_joint hLipC_joint
  have hthm := theorem_1_main_real P hEMeas hSel hSmooth hFin ht
    (fun τ _ hτ ↦ Or.inr (lipENorm_mdpOptimalValue_ne_top P.toMDP hSel (fun _ ↦ LP') (fun _ ↦ Lc)
      hLipP_joint hLipC_joint (by simp only [POMDPModel.toMDP_horizon] at *; omega))) h
  have hη_eq : ∀ τ < P.horizon, estError P E τ = η τ := fun τ hτ ↦
    example_4_adaptive_learning_estError P obsX thetaHat hObsX hτ
  have hε_eq : ∀ τ ∈ Finset.Ico t (P.horizon - 1),
      (Lc : ℝ) * estError P E (τ + 1) = ε (τ + 1) := by
    intro τ hτ
    rw [Finset.mem_Ico] at hτ
    dsimp only [ε]
    rw [hη_eq (τ + 1) (by omega)]
  have hδ_eq : ∀ τ ∈ Finset.Ico t (P.horizon - 1),
      (LP' : ℝ) * estError P E τ + estError P E (τ + 1) = δ τ := by
    intro τ hτ
    rw [Finset.mem_Ico] at hτ
    dsimp only [δ, LP']
    push_cast
    rw [hη_eq τ (by omega), hη_eq (τ + 1) (by omega)]
  have hbnd_eq :
      aisBound P.horizon (fun τ ↦ (Lc : ℝ) * estError P E τ)
        (fun τ ↦ (LP' : ℝ) * estError P E τ + estError P E (τ + 1))
        (mdpOptimalValue P.toMDP hSel) t =
      aisBound P.horizon ε δ (mdpOptimalValue P.toMDP hSel) t := by
    rw [aisBound_of_lt _ _ _ ht, aisBound_of_lt _ _ _ ht]
    have h0 : (Lc : ℝ) * estError P E t = ε t := by
      dsimp only [ε]; rw [hη_eq t ht]
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    rw [hδ_eq τ hτ, hε_eq τ hτ]
  rw [hbnd_eq] at hthm
  exact hthm

/-- **Section 3.4 Counterexample (`README.md#formalization-notes`)**:
Demonstrates that `eq:Lip-P-learn` with `L^P = 0` on the plant kernel `P_{X,θ}` does not imply
the `L^P`-Lipschitz bound on the joint kernel `P_{S,t}` on `X × Θ` (Section 3.4, lines 525, 550):
for `X = Θ = ℝ` and `P_{X,θ}(· | x, a) = δ_0` (`L^P = 0`), we have
`W_1(P_{S,0}(· | (0, 0), ()), P_{S,0}(· | (0, 1), ())) = 1 > 0 = L^P · d_S((0, 0), (0, 1))`,
so the static-parameter transition contributes an additional `+ 1`
(`δ_t ≤ (L^P + 1) η_t + η_{t+1}`). -/
theorem example_4_delta_typo_counterexample :
    ∃ (P : POMDPModel (ParamState ℝ ℝ) Unit Unit) (PX : ℝ → Kernel (ℝ × Unit) ℝ),
      (∀ θ, IsMarkovKernel (PX θ)) ∧
      P.horizon = 2 ∧
      (∀ t, t + 1 < P.horizon → ∀ (s : ParamState ℝ ℝ) (a : Unit),
        stateKernel P t (s, a) =
          (PX s.param (s.state, a)).map (fun x' ↦ (⟨x', s.param⟩ : ParamState ℝ ℝ))) ∧
      (∀ (x x' θ θ' : ℝ) (a : Unit),
        TauCeti.wassersteinEDist 1 (PX θ (x, a)) (PX θ' (x', a)) ≤
          ENNReal.ofReal ((0 : ℝ) * (dist x x' + dist θ θ'))) ∧
      ENNReal.ofReal ((0 : ℝ) * dist (⟨0, 0⟩ : ParamState ℝ ℝ) ⟨0, 1⟩) <
        TauCeti.wassersteinEDist 1
          (stateKernel P 0 (⟨0, 0⟩, ())) (stateKernel P 0 (⟨0, 1⟩, ())) := by
  let PX : ℝ → Kernel (ℝ × Unit) ℝ :=
    fun _ ↦ Kernel.deterministic (fun _ : ℝ × Unit ↦ (0 : ℝ)) measurable_const
  have hparam_meas : Measurable (fun p : ParamState ℝ ℝ ↦ p.param) :=
    measurable_snd.comp (comap_measurable (m := Prod.instMeasurableSpace)
      (fun p : ParamState ℝ ℝ ↦ (p.state, p.param)))
  have hstep_meas : Measurable (fun p : ParamState ℝ ℝ × Unit ↦
      ((⟨0, p.1.param⟩ : ParamState ℝ ℝ), ())) := by
    refine Measurable.prodMk (Measurable.of_comap_le ?_) measurable_const
    change MeasurableSpace.comap
        (fun p : ParamState ℝ ℝ × Unit ↦ (⟨0, p.1.param⟩ : ParamState ℝ ℝ))
        (MeasurableSpace.comap (fun q : ParamState ℝ ℝ ↦ (q.state, q.param))
          Prod.instMeasurableSpace) ≤ _
    rw [MeasurableSpace.comap_comp]
    exact (measurable_const.prodMk (hparam_meas.comp measurable_fst)).comap_le
  let P : POMDPModel (ParamState ℝ ℝ) Unit Unit :=
    { horizon := 2
      initDist := Measure.dirac (⟨0, 0⟩, ())
      isProbInit := inferInstance
      kernel := fun _ ↦ Kernel.deterministic
        (fun p : ParamState ℝ ℝ × Unit ↦ ((⟨0, p.1.param⟩ : ParamState ℝ ℝ), ())) hstep_meas
      isMarkovKernel := fun _ ↦ inferInstance
      cost := fun _ _ _ ↦ 0
      costMeasurable := fun _ ↦ measurable_const
      costBound := 0
      costBound_nonneg := le_rfl
      cost_abs_le := fun _ _ _ _ ↦ by simp }
  refine ⟨P, PX, fun _ ↦ inferInstance, rfl, ?_, ?_, ?_⟩
  · intro t _ s a
    rw [stateKernel_apply]
    dsimp only [P, PX]
    rw [Kernel.deterministic_apply, Kernel.deterministic_apply, Measure.fst, Measure.map_dirac,
      Measure.map_dirac]
  · intro x x' θ θ' a
    dsimp only [PX]
    rw [Kernel.deterministic_apply, Kernel.deterministic_apply,
      TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_self]
    simp
  · have hk0 : stateKernel P 0 (⟨0, 0⟩, ()) = Measure.dirac (⟨0, 0⟩ : ParamState ℝ ℝ) := by
      rw [stateKernel_apply]
      dsimp only [P]
      rw [Kernel.deterministic_apply, Measure.fst, Measure.map_dirac]
    have hk1 : stateKernel P 0 (⟨0, 1⟩, ()) = Measure.dirac (⟨0, 1⟩ : ParamState ℝ ℝ) := by
      rw [stateKernel_apply]
      dsimp only [P]
      rw [Kernel.deterministic_apply, Measure.fst, Measure.map_dirac]
    rw [hk0, hk1, TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist]
    have hdist : dist (⟨0, 0⟩ : ParamState ℝ ℝ) ⟨0, 1⟩ = 1 := by
      change dist (0 : ℝ) 0 + dist (0 : ℝ) 1 = 1
      simp [Real.dist_eq]
    rw [hdist]
    simp

end Papers.arxiv_2602_02814
