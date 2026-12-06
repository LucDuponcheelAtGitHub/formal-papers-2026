module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel J. Spencer, Kaiyan Shi, Emil T.
   Khabiboulline, Gorjan Alagic, Alexey V. Gorshkov, "Differentially private quantum sensor
   networks", arXiv:2607.06521 (v1), https://arxiv.org/abs/2607.06521. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2607_06521.PrivacyFoundations
public import Papers.arxiv_2607_06521.SensorNetwork

import PaperLib.InformationTheory.DifferentialPrivacy.GaussianMechanism
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Centralized and Decentralized Differentially Private Quantum Sensor Networks

Formalization of Section 3 (`main.tex:641-807`) and Section 4 (`main.tex:808-1199`) of Spencer,
Shi, Khabiboulline, Alagic, and Gorshkov, *Differentially private quantum sensor networks*,
`arXiv:2607.06521v1`:

1. **Centralized network (Section 3, `main.tex:641-807`)**:
   `NetworkTrustModel`, `differencingAttack_recover`, global sensitivities
   `abs_avgQuery_sub_le_of_adjacentDatasets` and `abs_subsetAvgQuery_sub_le_of_adjacentDatasets`,
   oracle and finite-shot centralized Laplace mechanisms `centralizedGlobalLaplace`,
   `centralizedSubsetLaplace`, `finiteShotGlobalLaplace`, and `finiteShotSubsetLaplace`
   (Algorithm 2, Theorem 6, `main.tex:659-748`), MSE and Heisenberg scaling
   (`centralizedGlobalLaplace_mse`, `centralizedGlobalLaplace_heisenbergScaling`,
   `finiteShotGlobalLaplace_heisenbergScaling`, `finiteShotGlobalLaplace_mse_le`,
   `finiteShotGlobalLaplace_actual_heisenbergScaling`,
   `centralizedSubsetLaplace_heisenbergScaling`),
   non-locality `centralizedGlobalLaplace_not_local`, no-coupling rescaling
   (`noCoupling_subset_rescale`, `noCoupling_rescale`), and $k$-query composition
   (`centralizedMultiSubsetLaplace_isClassicalGlobalDP`,
   `centralizedMultiSubsetLaplace_succ_prob_le`).
2. **Failure of classical randomized response (Section 4.1, `main.tex:817-848`)**:
   `rrParityFlipProb_eq`, `one_sub_two_mul_rrFlip_eq_tanh`, `rrParityExpectedBit_eq`,
   `rrParityBias_eq_half_tanh_pow`, `rrDecayRate_pos`, and `rrParityBias_eq_half_exp_neg`.
3. **Noisy Hamiltonian protocol (Section 4.2, `main.tex:862-1010`)**:
   `noisyHamiltonian`, `avgQuery_add_noise`, `noisyHamiltonian_ghzState`, classical and quantum
   local Laplace privacy (`noisyHamiltonian_localLaplace_isClassicalLocalDP`,
   `noisyHamiltonian_laplaceAveraged_isQuantumLocalDP`,
   `noisyHamiltonian_singleQubitZ_isQuantumLocalDP`, Theorem 7, `main.tex:875-880`), MSE
   `noisyHamiltonian_mse`, and privacy–utility tradeoff `noisyHamiltonian_tradeoff`
   (Theorem 8, `main.tex:910-923`) with SQL and Heisenberg specializations.
4. **Honest-fraction noisy Hamiltonian protocol (Section 4.3, `main.tex:1011-1199`)**:
   `card_inter_honest_ge`, `nhpHonestSubsetMse_eq`, `nhpHonestFraction_heisenbergScaling`,
   `nhpHonestAggregateVar_ge`, latent and finite-shot $(\varepsilon, \delta)$-DP
   (`nhpHonestFraction_isDifferentiallyPrivate`,
   `nhpHonestFiniteShotEstimator_isDifferentiallyPrivate`,
   `nhpHonestFiniteShotEstimator_mixture_isDifferentiallyPrivate`,
   Theorem 9, `main.tex:1081-1096`), static vs. resampled differencing, and $k$-query
   composition (`nhpHonestMultiQuery_isDifferentiallyPrivate`,
   `nhpHonestMultiQuery_not_isDifferentiallyPrivate_gt_one`,
   `nhpHonestMultiQuery_succ_prob_le`).

## Formalization notes

See `README.md#formalization-notes` for formalization notes on `arXiv:2607.06521v1`:
1. Theorem 9 Part 2 (`main.tex:1081-1096`, plus multi-query `main.tex:1186-1193`) omits the
   small-budget hypothesis $\varepsilon \le 1$ ($\varepsilon / k \le 1$) and is refuted for
   $\varepsilon = 16 > 1$ by `nhpHonestFraction_not_isDifferentiallyPrivate_gt_one` and
   `nhpHonestMultiQuery_not_isDifferentiallyPrivate_gt_one`.
2. Algorithm 2 and Theorem 6 (`main.tex:660-671,707-748`) calibrate
   $b = (\theta_{\max} - \theta_{\min}) / (n\varepsilon)$ from the infinite-shot oracle sensitivity
   rather than the finite-shot quantum parity estimator $Q$, failing pure $\varepsilon$-DP for
   every $\varepsilon > 0$ at $M = 1$ (`finiteShotGlobalLaplace_not_isClassicalGlobalDP_one_shot`);
   pure $\varepsilon$-DP holds for all $M \ge 1$ at $b \ge \pi / (n t \varepsilon)$
   (`finiteShotGlobalLaplace_isClassicalGlobalDP`) with Heisenberg $O(1/n^2)$ MSE scaling
   (`finiteShotGlobalLaplace_actual_heisenbergScaling`).
-/

public section

namespace Papers.arxiv_2607_06521

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix

private lemma hasMseScaling_of_le_add_const_div {σ_q f : ℕ → ℝ} {α : ℝ} (C_noise : ℝ)
    (hq : HasMseScaling (fun n ↦ σ_q n ^ 2) α) (hC_pos : 0 < C_noise)
    (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ σ_q n ^ 2 + C_noise / (n : ℝ) ^ α) :
    HasMseScaling f α := by
  have hsum := hasMseScaling_add hq (hasMseScaling_const_div hC_pos α)
  rw [min_self] at hsum
  rcases hsum with ⟨C, hC, N₀, hbound⟩
  refine ⟨C, hC, max N₀ 1, fun n hn ↦ ?_⟩
  have h := hf n (le_trans (le_max_right _ _) hn)
  exact ⟨h.1, h.2.trans (hbound n (le_trans (le_max_left _ _) hn)).2⟩

private lemma abs_subsetAvgQuery_sub_le_coord {n : ℕ} (S : Finset (Fin n)) {θ θ' : Fin n → ℝ}
    {d : ℝ} (hd : 0 ≤ d) (h_coord : ∀ i ∈ S, |θ i - θ' i| ≤ d)
    (hAdj : InformationTheory.AdjacentDatasets θ θ') :
    |subsetAvgQuery S θ - subsetAvgQuery S θ'| ≤ d / (S.card : ℝ) := by
  obtain ⟨i₀, hEq⟩ := (InformationTheory.adjacentDatasets_iff θ θ').mp hAdj
  rw [subsetAvgQuery_def, subsetAvgQuery_def, ← sub_div, abs_div, Nat.abs_cast,
    ← Finset.sum_sub_distrib]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  by_cases hi₀ : i₀ ∈ S
  · have hsum : ∑ i ∈ S, (θ i - θ' i) = θ i₀ - θ' i₀ :=
      Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [hEq i hi, sub_self]) (fun h ↦ absurd hi₀ h)
    rw [hsum]; exact h_coord i₀ hi₀
  · have hsum : ∑ i ∈ S, (θ i - θ' i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hEq i (ne_of_mem_of_not_mem hi hi₀), sub_self]
    rw [hsum, abs_zero]; exact hd

private lemma adj_subtype_val {n : ℕ} {S : Set ℝ} {D D' : Fin n → S}
    (h : InformationTheory.AdjacentDatasets D D') :
    InformationTheory.AdjacentDatasets (fun i ↦ (D i).1) (fun i ↦ (D' i).1) :=
  let ⟨i₀, hEq⟩ := (InformationTheory.adjacentDatasets_iff D D').mp h
  (InformationTheory.adjacentDatasets_iff _ _).mpr ⟨i₀, fun i hi ↦ congrArg Subtype.val (hEq i hi)⟩

section NetworkSettings

/-- Network trust model contrasting the centralized curator setting
(Definition 16, `main.tex:644-646`) against the decentralized setting with no trusted
central party (Definition 17, `main.tex:811-813`). -/
inductive NetworkTrustModel : Type
  | centralized
  | decentralized
  deriving DecidableEq, Repr

/-- Locality indicator matching `OptimalityConditions.isLocal`. -/
@[expose] def NetworkTrustModel.isLocal : NetworkTrustModel → Bool
  | .centralized => false
  | .decentralized => true

@[simp] lemma isLocal_centralized : NetworkTrustModel.centralized.isLocal = false := rfl
@[simp] lemma isLocal_decentralized : NetworkTrustModel.decentralized.isLocal = true := rfl

end NetworkSettings

section CentralizedNetwork

/-- Differencing attack recovery (`main.tex:652-653`):
$n \, q(\boldsymbol{\theta}) - (n - 1) \, q_{[n] \setminus \{j\}}(\boldsymbol{\theta}) =
\theta_j$. -/
theorem differencingAttack_recover {n : ℕ} (θ : Fin n → ℝ) (j : Fin n) :
    (n : ℝ) * avgQuery θ - ((n : ℝ) - 1) * subsetAvgQuery (Finset.univ.erase j) θ = θ j := by
  have hsum : (n : ℝ) * avgQuery θ = θ j + ∑ i ∈ Finset.univ.erase j, θ i := by
    rw [natCast_mul_avgQuery, ← Finset.add_sum_erase Finset.univ θ (Finset.mem_univ j)]
  have hcard : ((Finset.univ.erase j).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.succ_le_of_lt j.pos), Nat.cast_one]
  rw [hsum, subsetAvgQuery_def, hcard]
  by_cases hn1 : (n : ℝ) - 1 = 0
  · have hn_eq : n = 1 := by exact_mod_cast sub_eq_zero.mp hn1
    subst hn_eq
    have herase : ({0} : Finset (Fin 1)).erase j = ∅ := by
      ext x; simp [Fin.eq_zero x, Fin.eq_zero j]
    simp [herase]
  · rw [mul_div_cancel₀ _ hn1]; ring

/-- Global sensitivity of $q_S(\boldsymbol{\theta})$ over $[\theta_{\min}, \theta_{\max}]$
(`main.tex:760`): $|q_S(\boldsymbol{\theta}) - q_S(\boldsymbol{\theta}')| \le
(\theta_{\max} - \theta_{\min}) / |S|$. -/
theorem abs_subsetAvgQuery_sub_le_of_adjacentDatasets {n : ℕ} (S : Finset (Fin n))
    {θ θ' : Fin n → ℝ} {θmin θmax : ℝ}
    (hθ : ∀ i ∈ S, θ i ∈ Set.Icc θmin θmax) (hθ' : ∀ i ∈ S, θ' i ∈ Set.Icc θmin θmax)
    (hAdj : InformationTheory.AdjacentDatasets θ θ') :
    |subsetAvgQuery S θ - subsetAvgQuery S θ'| ≤ (θmax - θmin) / (S.card : ℝ) := by
  by_cases hS : S = ∅
  · subst hS; simp [subsetAvgQuery_def]
  · obtain ⟨i₁, hi₁⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    refine abs_subsetAvgQuery_sub_le_coord S (sub_nonneg.mpr ((hθ i₁ hi₁).1.trans (hθ i₁ hi₁).2))
      (fun i hi ↦ abs_sub_le_iff.mpr
        ⟨by linarith [(hθ i hi).2, (hθ' i hi).1], by linarith [(hθ' i hi).2, (hθ i hi).1]⟩)
      hAdj

/-- Global sensitivity of $q(\boldsymbol{\theta})$ over $[\theta_{\min}, \theta_{\max}]$
(`main.tex:733`): $|q(\boldsymbol{\theta}) - q(\boldsymbol{\theta}')| \le
(\theta_{\max} - \theta_{\min}) / n$. -/
theorem abs_avgQuery_sub_le_of_adjacentDatasets {n : ℕ} {θ θ' : Fin n → ℝ} {θmin θmax : ℝ}
    (hθ : ∀ i, θ i ∈ Set.Icc θmin θmax) (hθ' : ∀ i, θ' i ∈ Set.Icc θmin θmax)
    (hAdj : InformationTheory.AdjacentDatasets θ θ') :
    |avgQuery θ - avgQuery θ'| ≤ (θmax - θmin) / (n : ℝ) := by
  simpa using abs_subsetAvgQuery_sub_le_of_adjacentDatasets Finset.univ
    (fun i _ ↦ hθ i) (fun i _ ↦ hθ' i) hAdj

/-- Global Laplace scale $b = (\theta_{\max} - \theta_{\min}) / (n \varepsilon)$
(Algorithm 2, `main.tex:666,737`). -/
noncomputable def centralizedGlobalLaplaceScale (θmin θmax ε : ℝ) (n : ℕ) : ℝ :=
  (θmax - θmin) / ((n : ℝ) * ε)

/-- Subset-average global Laplace scale $b_S = (\theta_{\max} - \theta_{\min}) / (|S| \varepsilon)$
(`main.tex:768`). -/
noncomputable def centralizedSubsetLaplaceScale (θmin θmax ε : ℝ) {n : ℕ}
    (S : Finset (Fin n)) : ℝ :=
  (θmax - θmin) / ((S.card : ℝ) * ε)

/-- Centralized global Laplace mechanism releasing $q(\boldsymbol{\theta}) + \eta$ with
$\eta \sim \mathrm{Lap}((\theta_{\max} - \theta_{\min}) / (n\varepsilon))$
(Algorithm 2, Theorem 6, `main.tex:659-748`). -/
noncomputable def centralizedGlobalLaplace {n : ℕ} (θmin θmax ε : ℝ)
    (θ : Fin n → ℝ) : Measure ℝ :=
  globalLaplaceMechanism avgQuery ((θmax - θmin) / (n : ℝ)) ε θ

/-- Subset-average centralized global Laplace mechanism (`main.tex:764-768`). -/
noncomputable def centralizedSubsetLaplace {n : ℕ} (S : Finset (Fin n)) (θmin θmax ε : ℝ)
    (θ : Fin n → ℝ) : Measure ℝ :=
  globalLaplaceMechanism (subsetAvgQuery S) ((θmax - θmin) / (S.card : ℝ)) ε θ

/-- Privacy part of Theorem 6 (`main.tex:707-748`): `centralizedGlobalLaplace` is
$\varepsilon$-globally differentially private on $[\theta_{\min}, \theta_{\max}]^n$. -/
theorem centralizedGlobalLaplace_isClassicalGlobalDP {n : ℕ} (hn : 0 < n) {θmin θmax ε : ℝ}
    (hθ : θmin < θmax) (hε : 0 < ε) :
    IsClassicalGlobalDP
      (fun D : Fin n → Set.Icc θmin θmax ↦ centralizedGlobalLaplace θmin θmax ε (fun i ↦ (D i).1))
      ε :=
  globalLaplaceMechanism_isClassicalGlobalDP (div_pos (sub_pos.mpr hθ) (Nat.cast_pos.mpr hn)) hε
    fun D D' hAdj ↦
      abs_avgQuery_sub_le_of_adjacentDatasets (fun i ↦ (D i).2) (fun i ↦ (D' i).2)
        (adj_subtype_val hAdj)

/-- Subset-average global Laplace privacy (`main.tex:768`). -/
theorem centralizedSubsetLaplace_isClassicalGlobalDP {n : ℕ} {S : Finset (Fin n)}
    (hS : S.Nonempty) {θmin θmax ε : ℝ} (hθ : θmin < θmax) (hε : 0 < ε) :
    IsClassicalGlobalDP
      (fun D : Fin n → Set.Icc θmin θmax ↦
        centralizedSubsetLaplace S θmin θmax ε (fun i ↦ (D i).1))
      ε :=
  globalLaplaceMechanism_isClassicalGlobalDP
    (div_pos (sub_pos.mpr hθ) (Nat.cast_pos.mpr (Finset.card_pos.mpr hS))) hε
    fun D D' hAdj ↦
      abs_subsetAvgQuery_sub_le_of_adjacentDatasets S (fun i _ ↦ (D i).2) (fun i _ ↦ (D' i).2)
        (adj_subtype_val hAdj)

/-! #### Finite-Shot Quantum Parity Estimator and Repaired Centralized Laplace Privacy -/

/-- Finite-shot centralized global Laplace mechanism $\tilde{Q} = Q + \eta$ convolving the $M$-shot
quantum parity estimator `quantumParityEstimatorMeasure n M t (avgQuery θ)` with
$\mathrm{Lap}(0, b)$ (Algorithm 2, `main.tex:660-671`). -/
noncomputable def finiteShotGlobalLaplace (n M : ℕ) (t b : ℝ) (θ : Fin n → ℝ) : Measure ℝ :=
  (quantumParityEstimatorMeasure n M t (avgQuery θ)).bind
    (fun Q ↦ TauCeti.Probability.laplaceMeasure Q b)

/-- Finite-shot centralized subset Laplace mechanism $\tilde{Q}_S = Q_S + \eta_S$ on subset $S$. -/
noncomputable def finiteShotSubsetLaplace {n : ℕ} (S : Finset (Fin n)) (M : ℕ) (t b : ℝ)
    (θ : Fin n → ℝ) : Measure ℝ :=
  (quantumParityEstimatorMeasure S.card M t (subsetAvgQuery S θ)).bind
    (fun Q ↦ TauCeti.Probability.laplaceMeasure Q b)

private lemma measurable_laplace_loc (b : ℝ) :
    Measurable fun Q : ℝ ↦ TauCeti.Probability.laplaceMeasure Q b :=
  TauCeti.Probability.measurable_laplaceMeasure.comp (measurable_id.prodMk measurable_const)

private lemma measureReal_Ici_laplaceMeasure {μ b x : ℝ} (hb : 0 < b) (hx : μ ≤ x) :
    (TauCeti.Probability.laplaceMeasure μ b).real (Set.Ici x) =
      Real.exp (-(x - μ) / b) / 2 := by
  have hsing : TauCeti.Probability.laplaceMeasure μ b {x} = 0 := by
    rw [TauCeti.Probability.laplaceMeasure_eq_withDensity,
      withDensity_apply _ (MeasurableSet.singleton x)]
    simp
  have hunion : Set.Ici x = {x} ∪ Set.Ioi x := by ext y; simp [le_iff_eq_or_lt]
  have hmeas : TauCeti.Probability.laplaceMeasure μ b (Set.Ici x) =
      TauCeti.Probability.laplaceMeasure μ b (Set.Ioi x) := by
    rw [hunion, measure_union (by simp) measurableSet_Ioi, hsing, zero_add]
  rw [measureReal_def, hmeas, ← measureReal_def,
    TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb hx]

/-- Formal counterexample refuting pure $\varepsilon$-differential privacy of the finite-shot
Algorithm 2 and Theorem 6
at $b = (\theta_{\max} - \theta_{\min}) / (n\varepsilon)$ (`main.tex` lines 660–671, 707–748): for
$M = 1$, $n = 2$, $t = 1$, $[\theta_{\min}, \theta_{\max}] = [0, \pi / 2]$, and **every**
$\varepsilon > 0$, adjacent profiles $\theta = (0, 0)$ and $\theta' = (\pi / 2, 0)$ violate pure
$\varepsilon$-DP on $[\pi / 2, \infty)$. -/
theorem finiteShotGlobalLaplace_not_isClassicalGlobalDP_one_shot {ε : ℝ} (hε : 0 < ε) :
    let b := centralizedGlobalLaplaceScale 0 (Real.pi / 2) ε 2
    let D0 : Fin 2 → Set.Icc (0 : ℝ) (Real.pi / 2) :=
      fun _ ↦ ⟨0, le_rfl, (half_pos Real.pi_pos).le⟩
    let D1 : Fin 2 → Set.Icc (0 : ℝ) (Real.pi / 2) :=
      Function.update D0 0 ⟨Real.pi / 2, (half_pos Real.pi_pos).le, le_rfl⟩
    (finiteShotGlobalLaplace 2 1 1 b (fun i ↦ (D0 i).1)).real (Set.Ici (Real.pi / 2)) =
        Real.exp (-2 * ε) / 2 ∧
      (finiteShotGlobalLaplace 2 1 1 b (fun i ↦ (D1 i).1)).real (Set.Ici (Real.pi / 2)) =
        (1 + Real.exp (-2 * ε)) / 4 ∧
      Real.exp ε *
          (finiteShotGlobalLaplace 2 1 1 b (fun i ↦ (D0 i).1)).real (Set.Ici (Real.pi / 2)) <
        (finiteShotGlobalLaplace 2 1 1 b (fun i ↦ (D1 i).1)).real (Set.Ici (Real.pi / 2)) ∧
      ¬ IsClassicalGlobalDP
          (fun D : Fin 2 → Set.Icc (0 : ℝ) (Real.pi / 2) ↦
            finiteShotGlobalLaplace 2 1 1 b (fun i ↦ (D i).1))
          ε := by
  intro b D0 D1
  have hb_eq : b = Real.pi / (4 * ε) := by dsimp [b, centralizedGlobalLaplaceScale]; ring
  have hb_pos : 0 < b := by rw [hb_eq]; positivity
  have hlap0 : (TauCeti.Probability.laplaceMeasure 0 b).real (Set.Ici (Real.pi / 2)) =
      Real.exp (-2 * ε) / 2 := by
    rw [measureReal_Ici_laplaceMeasure hb_pos (half_pos Real.pi_pos).le, hb_eq]
    congr 2; field_simp [Real.pi_pos.ne', hε.ne']; ring
  have hlap_pi : (TauCeti.Probability.laplaceMeasure (Real.pi / 2) b).real
      (Set.Ici (Real.pi / 2)) = 1 / 2 := by
    rw [measureReal_Ici_laplaceMeasure hb_pos le_rfl]; simp
  have heval (q : ℝ) :
      ((quantumParityEstimatorMeasure 2 1 1 q).bind
        (fun Q ↦ TauCeti.Probability.laplaceMeasure Q b)).real (Set.Ici (Real.pi / 2)) =
      rpeProbX0 (2 * q) * (Real.exp (-2 * ε) / 2) + rpeProbX1 (2 * q) * (1 / 2) := by
    have hq_eq := quantumParityEstimatorMeasure_one 2 1 q
    simp only [Nat.cast_ofNat, mul_one] at hq_eq
    have hp0 := (rpeProbX0_mem_Icc (2 * q)).1
    have hp1 : 0 ≤ rpeProbX1 (2 * q) := by
      rw [rpeProbX1_def]; linarith [(rpeProbX0_mem_Icc (2 * q)).2]
    have _ : ∀ x, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure x b) :=
      fun x ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb_pos x
    rw [measureReal_def,
      Measure.bind_apply measurableSet_Ici (measurable_laplace_loc b).aemeasurable,
      hq_eq, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal hp1,
      ← measureReal_def, ← measureReal_def, hlap0, hlap_pi]
  have hD0_val :
      (finiteShotGlobalLaplace 2 1 1 b (fun i ↦ (D0 i).1)).real (Set.Ici (Real.pi / 2)) =
        Real.exp (-2 * ε) / 2 := by
    rw [finiteShotGlobalLaplace,
      show avgQuery (fun i : Fin 2 ↦ (D0 i).1) = 0 by simp [avgQuery_def, D0], heval 0]
    simp [rpeProbX0_def, rpeProbX1_def]
  have hD1_val :
      (finiteShotGlobalLaplace 2 1 1 b (fun i ↦ (D1 i).1)).real (Set.Ici (Real.pi / 2)) =
        (1 + Real.exp (-2 * ε)) / 4 := by
    rw [finiteShotGlobalLaplace,
      show avgQuery (fun i : Fin 2 ↦ (D1 i).1) = Real.pi / 4 by
        simp [avgQuery_def, Fin.sum_univ_two, D1, D0]; ring,
      heval (Real.pi / 4), show 2 * (Real.pi / 4) = Real.pi / 2 by ring]
    simp [rpeProbX0_def, rpeProbX1_def]; ring
  have hstrict : Real.exp ε * (Real.exp (-2 * ε) / 2) < (1 + Real.exp (-2 * ε)) / 4 := by
    have hexp_lt : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε)
    have hsq : 0 < (1 - Real.exp (-ε)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hexp_lt.ne')
    rw [show Real.exp (-2 * ε) = Real.exp (-ε) ^ 2 by rw [← Real.exp_nat_mul]; congr 1; ring,
      show Real.exp ε * (Real.exp (-ε) ^ 2 / 2) = Real.exp (-ε) / 2 by
        rw [← mul_div_assoc, sq, ← mul_assoc, ← Real.exp_add]; simp]
    nlinarith
  refine ⟨hD0_val, hD1_val, ?_, fun hDP ↦ ?_⟩
  · rwa [hD0_val, hD1_val]
  · have hAdj_10 : InformationTheory.AdjacentDatasets D1 D0 :=
      (InformationTheory.adjacentDatasets_update D0 0 _).symm
    have hle := hDP.measureReal_le hAdj_10 (measurableSet_Ici (a := Real.pi / 2))
    rw [hD1_val, hD0_val] at hle; linarith

private lemma isApproxIndistinguishable_quantumParityLaplace {k M : ℕ} (hk : 0 < k)
    {t ε b : ℝ} (ht : 0 < t) (hε : 0 < ε) (hb : Real.pi / ((k : ℝ) * t * ε) ≤ b) (q₁ q₂ : ℝ) :
    InformationTheory.IsApproxIndistinguishable ε 0
      ((quantumParityEstimatorMeasure k M t q₁).bind
        (fun Q ↦ TauCeti.Probability.laplaceMeasure Q b))
      ((quantumParityEstimatorMeasure k M t q₂).bind
        (fun Q ↦ TauCeti.Probability.laplaceMeasure Q b)) := by
  have hkt : 0 < (k : ℝ) * t := mul_pos (Nat.cast_pos.mpr hk) ht
  have hb_pos : 0 < b := lt_of_lt_of_le (div_pos Real.pi_pos (mul_pos hkt hε)) hb
  have _ : ∀ Q, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure Q b) :=
    fun Q ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb_pos Q
  let f : ℝ → Measure ℝ := fun Q ↦ TauCeti.Probability.laplaceMeasure Q b
  have hf_m : Measurable f := measurable_laplace_loc b
  have _ (q : ℝ) : IsProbabilityMeasure ((quantumParityEstimatorMeasure k M t q).bind f) :=
    isProbabilityMeasure_bind hf_m.aemeasurable (ae_of_all _ fun _ ↦ inferInstance)
  let g : (Fin M → Bool) → ℝ :=
    fun p ↦ protocolEstimator (n := k) t (fun m ↦ parityOutcomeVal (p m))
  have hpt (ω₁ ω₂ : Fin M → Bool) :
      InformationTheory.IsApproxIndistinguishable ε 0 (f (g ω₁)) (f (g ω₂)) := by
    have h₁ := protocolEstimator_mem_Icc hk ht (fun m : Fin M ↦ parityOutcomeVal (ω₁ m))
    have h₂ := protocolEstimator_mem_Icc hk ht (fun m : Fin M ↦ parityOutcomeVal (ω₂ m))
    have hdiff : |g ω₁ - g ω₂| ≤ Real.pi / ((k : ℝ) * t) := by
      dsimp [g]; rw [abs_sub_le_iff]; exact ⟨by linarith [h₁.2, h₂.1], by linarith [h₂.2, h₁.1]⟩
    have hle_b : Real.pi / ((k : ℝ) * t) ≤ ε * b := (div_le_iff₀ hkt).mpr
      (by linarith [(div_le_iff₀ (mul_pos hkt hε)).mp hb])
    have hdiv : |g ω₁ - g ω₂| / b ≤ ε := (div_le_iff₀ hb_pos).mpr (hdiff.trans hle_b)
    exact (InformationTheory.isApproxIndistinguishable_laplaceMeasure hb_pos _ _).mono hdiv le_rfl
  have hone (qa qb : ℝ) {E : Set ℝ} (hE : MeasurableSet E) :
      (((quantumParityEstimatorMeasure k M t qa).bind f).real E) ≤
        Real.exp ε * (((quantumParityEstimatorMeasure k M t qb).bind f).real E) := by
    let νb := Measure.pi fun _ : Fin M ↦ singleShotParityBoolMeasure ((k : ℝ) * t * qb)
    have hbind_eq (q : ℝ) : ((quantumParityEstimatorMeasure k M t q).bind f) E =
        ∫⁻ ω : Fin M → Bool, f (g ω) E
          ∂(Measure.pi fun _ : Fin M ↦ singleShotParityBoolMeasure ((k : ℝ) * t * q)) := by
      rw [quantumParityEstimatorMeasure_def,
        Measure.bind_map (measurable_of_finite g).aemeasurable hf_m.aemeasurable,
        Measure.bind_apply hE (measurable_of_finite (fun ω ↦ f (g ω))).aemeasurable]
    have hstep1 (ω₁ : Fin M → Bool) : f (g ω₁) E ≤
        ENNReal.ofReal (Real.exp ε) * ((quantumParityEstimatorMeasure k M t qb).bind f) E :=
      calc f (g ω₁) E
        _ = ∫⁻ _ : Fin M → Bool, f (g ω₁) E ∂νb := by rw [lintegral_const, measure_univ, mul_one]
        _ ≤ ∫⁻ ω₂ : Fin M → Bool, ENNReal.ofReal (Real.exp ε) * f (g ω₂) E ∂νb :=
            lintegral_mono fun ω₂ ↦ by simpa [smul_apply, smul_eq_mul] using (hpt ω₁ ω₂).le_smul E
        _ = ENNReal.ofReal (Real.exp ε) * ((quantumParityEstimatorMeasure k M t qb).bind f) E := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hbind_eq qb]
    have hmeas_le : ((quantumParityEstimatorMeasure k M t qa).bind f) E ≤
        ENNReal.ofReal (Real.exp ε) * ((quantumParityEstimatorMeasure k M t qb).bind f) E := by
      rw [hbind_eq qa]
      exact (lintegral_mono hstep1).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε)] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ E)) hmeas_le
  rw [InformationTheory.isApproxIndistinguishable_iff_forall]
  intro E hE
  rw [InformationTheory.approxIndistinguishableReal_iff, add_zero, add_zero]
  exact ⟨hone q₁ q₂ hE, hone q₂ q₁ hE⟩

/-- Repaired finite-shot pure $\varepsilon$-global differential privacy for Algorithm 2 and
Theorem 6 (`main.tex:659-748`): since
$Q \in [0, \pi / (n t)]$ everywhere, calibrating $b \ge \pi / (n t \varepsilon)$ makes
`finiteShotGlobalLaplace n M t b` pure $\varepsilon$-globally differentially private for all
$M \ge 1$ (and all $M \in \mathbb{N}$). -/
theorem finiteShotGlobalLaplace_isClassicalGlobalDP {n M : ℕ} (hn : 0 < n)
    {θmin θmax t ε b : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (hb : Real.pi / ((n : ℝ) * t * ε) ≤ b) :
    IsClassicalGlobalDP
      (fun D : Fin n → Set.Icc θmin θmax ↦
        finiteShotGlobalLaplace n M t b (fun i ↦ (D i).1))
      ε :=
  isClassicalGlobalDP_iff.mpr ((InformationTheory.isDifferentiallyPrivate_iff _ _ _).mpr
    fun _ _ _ ↦ isApproxIndistinguishable_quantumParityLaplace hn ht hε hb _ _)

/-- Repaired finite-shot pure $\varepsilon$-global differential privacy for subset-average queries
on any nonempty subset $S$ when $b \ge \pi / (|S| t \varepsilon)$. -/
theorem finiteShotSubsetLaplace_isClassicalGlobalDP {n M : ℕ} {S : Finset (Fin n)}
    (hS : S.Nonempty) {θmin θmax t ε b : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (hb : Real.pi / ((S.card : ℝ) * t * ε) ≤ b) :
    IsClassicalGlobalDP
      (fun D : Fin n → Set.Icc θmin θmax ↦
        finiteShotSubsetLaplace S M t b (fun i ↦ (D i).1))
      ε :=
  isClassicalGlobalDP_iff.mpr ((InformationTheory.isDifferentiallyPrivate_iff _ _ _).mpr
    fun _ _ _ ↦
      isApproxIndistinguishable_quantumParityLaplace (Finset.card_pos.mpr hS) ht hε hb _ _)

/-- At the repaired finite-shot scale $b(n) = \pi / (n t \varepsilon)$ ($t > 0, \varepsilon > 0$),
the centralized Laplace protocol retains Heisenberg $O(1/n^2)$ MSE scaling. -/
theorem finiteShotGlobalLaplace_heisenbergScaling {σ_q : ℕ → ℝ}
    (hq : HasMseScaling (fun n ↦ σ_q n ^ 2) 2) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    HasMseScaling
      (fun n ↦ σ_q n ^ 2 +
        ∫ η, η ^ 2 ∂TauCeti.Probability.laplaceMeasure 0 (Real.pi / ((n : ℝ) * t * ε)))
      2 := by
  refine hasMseScaling_of_le_add_const_div (2 * (Real.pi / (t * ε)) ^ 2) hq (by positivity)
    fun n hn1 ↦ ?_
  have hb_pos : 0 < Real.pi / ((n : ℝ) * t * ε) :=
    div_pos Real.pi_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)) ht) hε)
  have hmom := laplaceNoise_second_central_moment hb_pos 0
  simp only [sub_zero] at hmom
  rw [hmom, show 2 * (Real.pi / ((n : ℝ) * t * ε)) ^ 2 =
      2 * (Real.pi / (t * ε)) ^ 2 / (n : ℝ) ^ (2 : ℝ) by rw [Real.rpow_two]; ring]
  exact ⟨add_nonneg (sq_nonneg _) (by positivity), le_rfl⟩

private lemma integral_finset_sum_measure_loc {α β : Type*} [MeasurableSpace β]
    (s : Finset α) (μ : α → Measure β) (f : β → ℝ) (hf : ∀ a ∈ s, Integrable f (μ a)) :
    Integrable f (∑ a ∈ s, μ a) ∧ (∫ y, f y ∂(∑ a ∈ s, μ a)) = ∑ a ∈ s, ∫ y, f y ∂(μ a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hfa := hf a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨hfa.add_measure ih'.1, by rw [integral_add_measure hfa ih'.1, ih'.2]⟩

/-- Exact finite-shot MSE bound for `finiteShotGlobalLaplace n M t b θ` (`main.tex:660-748`):
when $n > 0$, $t > 0$, $b > 0$, and $q(\boldsymbol{\theta}) \in [0, \pi / (n t)]$, the actual
expected squared error around $q(\boldsymbol{\theta})$ is bounded by
$(\pi / (n t))^2 + 2 b^2$. -/
theorem finiteShotGlobalLaplace_mse_le {n M : ℕ} (hn : 0 < n) {t b : ℝ}
    (ht : 0 < t) (hb : 0 < b) {θ : Fin n → ℝ}
    (hq : avgQuery θ ∈ Set.Icc (0 : ℝ) (Real.pi / ((n : ℝ) * t))) :
    ∫ y, (y - avgQuery θ) ^ 2 ∂finiteShotGlobalLaplace n M t b θ ≤
      (Real.pi / ((n : ℝ) * t)) ^ 2 + 2 * b ^ 2 := by
  let q := avgQuery θ
  let ν : Measure (Fin M → Bool) :=
    Measure.pi fun _ : Fin M ↦ singleShotParityBoolMeasure ((n : ℝ) * t * q)
  let g : (Fin M → Bool) → ℝ :=
    fun p ↦ protocolEstimator (n := n) t (fun m ↦ parityOutcomeVal (p m))
  let κ : (Fin M → Bool) → Measure ℝ := fun p ↦ TauCeti.Probability.laplaceMeasure (g p) b
  have _ : IsProbabilityMeasure ν := inferInstance
  have _ (p : Fin M → Bool) : IsProbabilityMeasure (κ p) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (g p)
  have hbind_eq : finiteShotGlobalLaplace n M t b θ = ∑ p : Fin M → Bool, ν {p} • κ p := by
    rw [finiteShotGlobalLaplace, quantumParityEstimatorMeasure_def, Measure.bind_map
      (measurable_of_finite g).aemeasurable (measurable_laplace_loc b).aemeasurable]
    ext s hs; rw [Measure.bind_apply hs (measurable_of_finite κ).aemeasurable]
    rw [show (∑ p : Fin M → Bool, ν {p} • κ p) s = ∑ p : Fin M → Bool, (κ p) s * ν {p} by
      simp only [sum_apply, smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    simp [lintegral_fintype, ν, q, Measure.pi_singleton]
  have hint_sq (p : Fin M → Bool) : Integrable (fun y : ℝ ↦ (y - g p) ^ 2) (κ p) := by
    simpa [sq_abs] using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := b) (g p) 2
  have hint_sub (p : Fin M → Bool) : Integrable (fun y : ℝ ↦ y - g p) (κ p) :=
    (TauCeti.Probability.integrable_id_laplaceMeasure (b := b) (g p)).sub (integrable_const _)
  have hsplit (p : Fin M → Bool) : (fun y : ℝ ↦ (y - q) ^ 2) =
      fun y ↦ (y - g p) ^ 2 + (2 * (g p - q)) * (y - g p) + (g p - q) ^ 2 := by ext y; ring
  have hint_y (p : Fin M → Bool) : Integrable (fun y : ℝ ↦ (y - q) ^ 2) (κ p) := by
    rw [hsplit p]; exact ((hint_sq p).add ((hint_sub p).const_mul _)).add (integrable_const _)
  have heval (p : Fin M → Bool) : ∫ y : ℝ, (y - q) ^ 2 ∂(κ p) = (g p - q) ^ 2 + 2 * b ^ 2 := by
    have hid : Integrable (fun y : ℝ ↦ y) (κ p) :=
      TauCeti.Probability.integrable_id_laplaceMeasure (b := b) (g p)
    have hzero : ∫ y : ℝ, (y - g p) ∂(κ p) = 0 := by
      rw [integral_sub hid (integrable_const _),
        show ∫ y : ℝ, y ∂(κ p) = g p from TauCeti.Probability.integral_id_laplaceMeasure hb (g p)]
      simp [integral_const]
    have hadd1 : Integrable (fun y : ℝ ↦ (y - g p) ^ 2 + (2 * (g p - q)) * (y - g p)) (κ p) :=
      (hint_sq p).add ((hint_sub p).const_mul _)
    have hmom := laplaceNoise_second_central_moment hb (g p)
    rw [hsplit p, integral_add hadd1 (integrable_const _),
      integral_add (hint_sq p) ((hint_sub p).const_mul _), integral_const_mul, hzero, mul_zero,
      add_zero, show ∫ y : ℝ, (y - g p) ^ 2 ∂(κ p) = 2 * b ^ 2 from hmom]
    simp [integral_const]; ring
  have hpt (p : Fin M → Bool) :
      ∫ y : ℝ, (y - q) ^ 2 ∂(κ p) ≤ (Real.pi / ((n : ℝ) * t)) ^ 2 + 2 * b ^ 2 := by
    rw [heval p]
    have hmem := protocolEstimator_mem_Icc hn ht (fun m : Fin M ↦ parityOutcomeVal (p m))
    have hdiff : |g p - q| ≤ Real.pi / ((n : ℝ) * t) := by
      dsimp [g]; rw [abs_sub_le_iff]; exact ⟨by linarith [hmem.2, hq.1], by linarith [hq.2, hmem.1]⟩
    have hsq_le : (g p - q) ^ 2 ≤ (Real.pi / ((n : ℝ) * t)) ^ 2 := by
      simpa [sq_abs] using sq_le_sq'
        (by linarith [abs_nonneg (g p - q), hmem.1, hmem.2, hq.1, hq.2]) hdiff
    linarith
  rw [hbind_eq, (integral_finset_sum_measure_loc Finset.univ (fun p ↦ ν {p} • κ p)
    (fun y ↦ (y - q) ^ 2) fun p _ ↦ (hint_y p).smul_measure (measure_ne_top ν {p})).2]
  simp only [integral_smul_measure, smul_eq_mul]
  calc ∑ p : Fin M → Bool, (ν {p}).toReal * ∫ y : ℝ, (y - q) ^ 2 ∂(κ p)
      ≤ ∑ p : Fin M → Bool, (ν {p}).toReal * ((Real.pi / ((n : ℝ) * t)) ^ 2 + 2 * b ^ 2) :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hpt p) ENNReal.toReal_nonneg
    _ = (∑ p : Fin M → Bool, (ν {p}).toReal) * ((Real.pi / ((n : ℝ) * t)) ^ 2 + 2 * b ^ 2) :=
        (Finset.sum_mul _ _ _).symm
    _ = (Real.pi / ((n : ℝ) * t)) ^ 2 + 2 * b ^ 2 := by
        rw [← ENNReal.toReal_sum (fun p _ ↦ measure_ne_top ν {p}),
          show ∑ a : Fin M → Bool, ν {a} = 1 by simp, ENNReal.toReal_one, one_mul]

/-- Direct Heisenberg $O(1/n^2)$ MSE scaling on the actual finite-shot centralized global Laplace
measure `finiteShotGlobalLaplace n M t (Real.pi / (n * t * ε))` for any parameter profile family
with $q(\boldsymbol{\theta}_n) \in [0, \pi / (n t)]$. -/
theorem finiteShotGlobalLaplace_actual_heisenbergScaling (M : ℕ) {t ε : ℝ}
    (ht : 0 < t) (hε : 0 < ε) (θ : ∀ n : ℕ, Fin n → ℝ)
    (hq : ∀ n : ℕ, 0 < n → avgQuery (θ n) ∈ Set.Icc (0 : ℝ) (Real.pi / ((n : ℝ) * t))) :
    HasMseScaling
      (fun n ↦ ∫ y, (y - avgQuery (θ n)) ^ 2 ∂
        finiteShotGlobalLaplace n M t (Real.pi / ((n : ℝ) * t * ε)) (θ n))
      2 := by
  refine ⟨(Real.pi / t) ^ 2 * (1 + 2 / ε ^ 2), by positivity, 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := Nat.succ_le_iff.mp hn
  have hb_pos : 0 < Real.pi / ((n : ℝ) * t * ε) :=
    div_pos Real.pi_pos (mul_pos (mul_pos (Nat.cast_pos.mpr hn_pos) ht) hε)
  have hle := finiteShotGlobalLaplace_mse_le (M := M) hn_pos ht hb_pos (hq n hn_pos)
  have hrhs : (Real.pi / ((n : ℝ) * t)) ^ 2 + 2 * (Real.pi / ((n : ℝ) * t * ε)) ^ 2 =
      (Real.pi / t) ^ 2 * (1 + 2 / ε ^ 2) / (n : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]; field_simp [ht.ne', hε.ne', (Nat.cast_pos.mpr hn_pos).ne']
  exact ⟨integral_nonneg fun _ ↦ sq_nonneg _, hle.trans_eq hrhs⟩

/-- Total MSE $\varepsilon_{\mathrm{MSE}} = \sigma_q^2 + \mathbb{E}_\eta[\eta^2]$ of the
centralized global Laplace protocol (`main.tex:728-730`). -/
noncomputable def centralizedGlobalLaplaceMse (σ_q θmin θmax ε : ℝ) (n : ℕ) : ℝ :=
  σ_q ^ 2 +
    ∫ η, η ^ 2 ∂TauCeti.Probability.laplaceMeasure 0 (centralizedGlobalLaplaceScale θmin θmax ε n)

/-- Exact MSE identity (`main.tex:745`):
$\varepsilon_{\mathrm{MSE}} = \sigma_q^2 + 2\bigl(\frac{\theta_{\max} - \theta_{\min}}
{n\varepsilon}\bigr)^2$. -/
theorem centralizedGlobalLaplace_mse (σ_q : ℝ) {θmin θmax ε : ℝ} (hθ : θmin < θmax)
    (hε : 0 < ε) {n : ℕ} (hn : 0 < n) :
    centralizedGlobalLaplaceMse σ_q θmin θmax ε n =
      σ_q ^ 2 + 2 * ((θmax - θmin) / ((n : ℝ) * ε)) ^ 2 := by
  rw [centralizedGlobalLaplaceMse, centralizedGlobalLaplaceScale]; congr 1
  simpa [centralizedGlobalLaplaceScale] using laplaceNoise_second_central_moment
    (div_pos (sub_pos.mpr hθ) (mul_pos (Nat.cast_pos.mpr hn) hε) :
      0 < centralizedGlobalLaplaceScale θmin θmax ε n) 0

/-- Heisenberg scaling of the centralized global Laplace protocol
(Theorem 6, `main.tex:747`). -/
theorem centralizedGlobalLaplace_heisenbergScaling {σ_q : ℕ → ℝ}
    (hq : HasMseScaling (fun n ↦ σ_q n ^ 2) 2) {θmin θmax ε : ℝ} (hθ : θmin < θmax)
    (hε : 0 < ε) :
    HasMseScaling (fun n ↦ centralizedGlobalLaplaceMse (σ_q n) θmin θmax ε n) 2 := by
  have hΔ : 0 < θmax - θmin := sub_pos.mpr hθ
  refine hasMseScaling_of_le_add_const_div (2 * ((θmax - θmin) / ε) ^ 2) hq (by positivity)
    fun n hn1 ↦ ?_
  rw [centralizedGlobalLaplace_mse (σ_q n) hθ hε (Nat.succ_le_iff.mp hn1),
    show 2 * ((θmax - θmin) / ((n : ℝ) * ε)) ^ 2 =
      2 * ((θmax - θmin) / ε) ^ 2 / (n : ℝ) ^ (2 : ℝ) by rw [Real.rpow_two]; ring]
  exact ⟨add_nonneg (sq_nonneg _) (by positivity), le_rfl⟩

/-- Non-locality failure in Theorem 6 (`main.tex:707-748`): the centralized
curator model fails `OptimalityConditions.localImplementation`. -/
theorem centralizedGlobalLaplace_not_local (mse : ℕ → ℝ) (eps delta : ℕ → ℝ) :
    ¬ OptimalityConditions mse NetworkTrustModel.centralized.isLocal eps delta := by
  intro hOpt; have hloc := hOpt.localImplementation; simp at hloc

/-- Mean-squared error of the subset-average centralized global Laplace mechanism
(`main.tex:772`). -/
noncomputable def centralizedSubsetLaplaceMse (σ_q θmin θmax ε₀ : ℝ) {n : ℕ}
    (S : Finset (Fin n)) : ℝ :=
  σ_q ^ 2 +
    ∫ η, η ^ 2 ∂TauCeti.Probability.laplaceMeasure 0 (centralizedSubsetLaplaceScale θmin θmax ε₀ S)

/-- Exact subset-average MSE formula (`main.tex:772`). -/
theorem centralizedSubsetLaplace_mse (σ_q : ℝ) {θmin θmax ε₀ : ℝ} (hθ : θmin < θmax)
    (hε₀ : 0 < ε₀) {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    centralizedSubsetLaplaceMse σ_q θmin θmax ε₀ S =
      σ_q ^ 2 + 2 * ((θmax - θmin) / ((S.card : ℝ) * ε₀)) ^ 2 := by
  rw [centralizedSubsetLaplaceMse, centralizedSubsetLaplaceScale]; congr 1
  simpa [centralizedSubsetLaplaceScale] using laplaceNoise_second_central_moment
    (div_pos (sub_pos.mpr hθ) (mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hS)) hε₀) :
      0 < centralizedSubsetLaplaceScale θmin θmax ε₀ S) 0

/-- Subset-average Heisenberg scaling for $|S_n| \ge \beta n$
($0 < \beta \le 1$, `main.tex:774`). -/
theorem centralizedSubsetLaplace_heisenbergScaling {σ_q : ℕ → ℝ}
    (hq : HasMseScaling (fun n ↦ σ_q n ^ 2) 2) {S : ∀ n : ℕ, Finset (Fin n)}
    {β θmin θmax ε₀ : ℝ} (hβ : 0 < β) (hcard : ∀ n : ℕ, β * (n : ℝ) ≤ ((S n).card : ℝ))
    (hθ : θmin < θmax) (hε₀ : 0 < ε₀) :
    HasMseScaling (fun n ↦ centralizedSubsetLaplaceMse (σ_q n) θmin θmax ε₀ (S n)) 2 := by
  have hΔ : 0 < θmax - θmin := sub_pos.mpr hθ
  refine hasMseScaling_of_le_add_const_div (2 * ((θmax - θmin) / (β * ε₀)) ^ 2) hq (by positivity)
    fun n hn1 ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
  have hS_ne : (S n).Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
    (lt_of_lt_of_le (mul_pos hβ hn_pos) (hcard n)))
  rw [centralizedSubsetLaplace_mse (σ_q n) hθ hε₀ hS_ne]
  refine ⟨add_nonneg (sq_nonneg _) (by positivity), add_le_add le_rfl ?_⟩
  have hdiv : (θmax - θmin) / (((S n).card : ℝ) * ε₀) ≤ (θmax - θmin) / (β * (n : ℝ) * ε₀) :=
    div_le_div_of_nonneg_left hΔ.le (by positivity) (mul_le_mul_of_nonneg_right (hcard n) hε₀.le)
  calc 2 * ((θmax - θmin) / (((S n).card : ℝ) * ε₀)) ^ 2
      ≤ 2 * ((θmax - θmin) / (β * (n : ℝ) * ε₀)) ^ 2 := by gcongr
    _ = 2 * ((θmax - θmin) / (β * ε₀)) ^ 2 / (n : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring

/-- No-coupling attack rescaling on a subset $S$ (`main.tex:786`):
$|S|(\theta_j / |S| + \eta) = \theta_j + |S|\eta$. -/
theorem noCoupling_subset_rescale {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    (θ : Fin n → ℝ) (j : Fin n) (η : ℝ) :
    (S.card : ℝ) * (θ j / (S.card : ℝ) + η) = θ j + (S.card : ℝ) * η := by
  rw [mul_add, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS))]

/-- Full-network no-coupling rescaling (`main.tex:703`):
$n(\theta_j / n + \eta) = \theta_j + n\eta$. -/
theorem noCoupling_rescale {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) (j : Fin n) (η : ℝ) :
    (n : ℝ) * (θ j / (n : ℝ) + η) = θ j + (n : ℝ) * η := by
  simpa using noCoupling_subset_rescale (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
    θ j η

/-- Variable-budget $k$-query composition for centralized subset Laplace releases
(`main.tex:798`). -/
theorem centralizedMultiSubsetLaplace_isClassicalGlobalDP {n k : ℕ}
    (S : Fin k → Finset (Fin n)) (hS : ∀ r, (S r).Nonempty) {θmin θmax : ℝ}
    (hθ : θmin < θmax) {ε : Fin k → ℝ} (hε : ∀ r, 0 < ε r) :
    IsClassicalGlobalDP
      (fun D : Fin n → Set.Icc θmin θmax ↦
        Measure.pi fun r : Fin k ↦ centralizedSubsetLaplace (S r) θmin θmax (ε r) (fun i ↦ (D i).1))
      (∑ r, ε r) := by
  rw [isClassicalGlobalDP_iff]
  simpa using composition_dp
    (M := fun (r : Fin k) (D : Fin n → Set.Icc θmin θmax) ↦
      centralizedSubsetLaplace (S r) θmin θmax (ε r) (fun i ↦ (D i).1))
    (δ := fun _ : Fin k ↦ 0)
    (fun r _ ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure
      (div_pos (div_pos (sub_pos.mpr hθ) (Nat.cast_pos.mpr (Finset.card_pos.mpr (hS r)))) (hε r)) _)
    (fun r ↦ centralizedSubsetLaplace_isClassicalGlobalDP (hS r) hθ (hε r))

/-- Constant-budget $k$-query composition ($k\varepsilon_0$-DP, `main.tex:798`). -/
theorem centralizedMultiSubsetLaplace_isClassicalGlobalDP_const {n k : ℕ}
    (S : Fin k → Finset (Fin n)) (hS : ∀ r, (S r).Nonempty) {θmin θmax ε₀ : ℝ}
    (hθ : θmin < θmax) (hε₀ : 0 < ε₀) :
    IsClassicalGlobalDP
      (fun D : Fin n → Set.Icc θmin θmax ↦
        Measure.pi fun r : Fin k ↦ centralizedSubsetLaplace (S r) θmin θmax ε₀ (fun i ↦ (D i).1))
      ((k : ℝ) * ε₀) := by
  simpa using centralizedMultiSubsetLaplace_isClassicalGlobalDP S hS hθ (fun _ : Fin k ↦ hε₀)

/-- Multi-query hypothesis-testing success bound for centralized subset queries (`main.tex:802`):
$p_{\mathrm{succ}} \le \frac{e^{k\varepsilon_0 d / \Delta}}{1 + e^{k\varepsilon_0 d / \Delta}}$. -/
theorem centralizedMultiSubsetLaplace_succ_prob_le {n k : ℕ}
    (S : Fin k → Finset (Fin n)) (hS : ∀ r, (S r).Nonempty) {θmin θmax ε₀ d : ℝ}
    (hθ : θmin < θmax) (hε₀ : 0 < ε₀) (hd : 0 ≤ d)
    {D D' : Fin n → Set.Icc θmin θmax}
    (hAdj_d : ∀ i, |(D i).1 - (D' i).1| ≤ d)
    (hAdj : InformationTheory.AdjacentDatasets D D')
    {A₀ : Set (Fin k → ℝ)} (hA₀ : MeasurableSet A₀) :
    hypothesisSuccProb
        (Measure.pi fun r : Fin k ↦
          centralizedSubsetLaplace (S r) θmin θmax ε₀ (fun i ↦ (D i).1))
        (Measure.pi fun r : Fin k ↦
          centralizedSubsetLaplace (S r) θmin θmax ε₀ (fun i ↦ (D' i).1)) A₀ ≤
      Real.exp ((k : ℝ) * ε₀ * d / (θmax - θmin)) /
        (1 + Real.exp ((k : ℝ) * ε₀ * d / (θmax - θmin))) := by
  have hΔ : 0 < θmax - θmin := sub_pos.mpr hθ
  have hProb : ∀ (r : Fin k) (E : Fin n → Set.Icc θmin θmax), IsProbabilityMeasure
      (centralizedSubsetLaplace (S r) θmin θmax ε₀ (fun i ↦ (E i).1)) := fun r _ ↦
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure
      (div_pos (div_pos hΔ (Nat.cast_pos.mpr (Finset.card_pos.mpr (hS r)))) hε₀) _
  have hInd : ∀ r : Fin k,
      InformationTheory.IsApproxIndistinguishable (ε₀ * d / (θmax - θmin)) 0
        (centralizedSubsetLaplace (S r) θmin θmax ε₀ (fun i ↦ (D i).1))
        (centralizedSubsetLaplace (S r) θmin θmax ε₀ (fun i ↦ (D' i).1)) := fun r ↦ by
    have hcard_pos : 0 < ((S r).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hS r))
    have hb : 0 < ((θmax - θmin) / ((S r).card : ℝ)) / ε₀ := div_pos (div_pos hΔ hcard_pos) hε₀
    have hle : |subsetAvgQuery (S r) (fun i ↦ (D i).1) -
        subsetAvgQuery (S r) (fun i ↦ (D' i).1)| /
        (((θmax - θmin) / ((S r).card : ℝ)) / ε₀) ≤ ε₀ * d / (θmax - θmin) :=
      (div_le_iff₀ hb).mpr ((abs_subsetAvgQuery_sub_le_coord (S r) hd (fun i _ ↦ hAdj_d i)
        (adj_subtype_val hAdj)).trans_eq (by field_simp [hΔ.ne', hε₀.ne', hcard_pos.ne']))
    exact (InformationTheory.isApproxIndistinguishable_laplaceMeasure hb _ _).mono hle le_rfl
  have hComp := InformationTheory.IsApproxIndistinguishable.pi_of_isProbabilityMeasure
    (fun r ↦ hProb r D) (fun r ↦ hProb r D') hInd
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero] at hComp
  rw [show (k : ℝ) * (ε₀ * d / (θmax - θmin)) =
    (k : ℝ) * ε₀ * d / (θmax - θmin) by ring] at hComp
  exact pure_dp_hypothesis_succ_prob_le hComp hA₀

end CentralizedNetwork

section RandomizedResponseDecay

/-- Odd-flip parity inversion probability $\Pr[\tilde{B} = \overline{x}] =
\sum_{k \text{ odd}} \binom{n}{k} p^k (1 - p)^{n - k}$ (`main.tex:824`). -/
noncomputable def rrParityFlipProb (n : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ (Finset.range (n + 1)).filter Odd,
    (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- Binomial-difference identity $\Pr[\tilde{B} = \overline{x}] = \frac{1 - (1 - 2p)^n}{2}$
(`main.tex:824-826`). -/
theorem rrParityFlipProb_eq (n : ℕ) (p : ℝ) :
    rrParityFlipProb n p = (1 - (1 - 2 * p) ^ n) / 2 := by
  have h1 : (1 : ℝ) = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
    have h := add_pow p (1 - p) n; rw [add_sub_cancel, one_pow] at h
    exact h.trans (Finset.sum_congr rfl fun k _ ↦ by ring)
  have h2 : (1 - 2 * p) ^ n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-p) ^ k * (1 - p) ^ (n - k) := by
    have h := add_pow (-p) (1 - p) n; rw [show -p + (1 - p) = 1 - 2 * p by ring] at h
    exact h.trans (Finset.sum_congr rfl fun k _ ↦ by ring)
  have hdiff : 1 - (1 - 2 * p) ^ n = ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) -
        (n.choose k : ℝ) * (-p) ^ k * (1 - p) ^ (n - k)) := by
    rw [Finset.sum_sub_distrib, ← h1, ← h2]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Odd] at hdiff
  have heven : ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ ¬ Odd k),
      ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) -
        (n.choose k : ℝ) * (-p) ^ k * (1 - p) ^ (n - k)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [(Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hk).2).neg_pow, sub_self]
  have hodd : ∑ k ∈ (Finset.range (n + 1)).filter Odd,
      ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) -
        (n.choose k : ℝ) * (-p) ^ k * (1 - p) ^ (n - k)) = 2 * rrParityFlipProb n p := by
    rw [rrParityFlipProb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2.neg_pow]; ring
  rw [heven, hodd, add_zero] at hdiff; linarith

/-- Hyperbolic tangent identity $1 - \frac{2}{e^\varepsilon + 1} = \tanh(\varepsilon / 2)$
(`main.tex:827`). -/
theorem one_sub_two_mul_rrFlip_eq_tanh (ε : ℝ) :
    1 - 2 * (1 / (Real.exp ε + 1)) = Real.tanh (ε / 2) := by
  have hden1 : Real.exp ε + 1 ≠ 0 := by linarith [Real.exp_pos ε]
  have hfrac : (Real.exp (ε / 2) - Real.exp (-(ε / 2))) / 2 /
      ((Real.exp (ε / 2) + Real.exp (-(ε / 2))) / 2) = (Real.exp ε - 1) / (Real.exp ε + 1) := by
    rw [div_div_div_cancel_right₀ (two_ne_zero : (2 : ℝ) ≠ 0),
      ← mul_div_mul_right _ _ (Real.exp_ne_zero (ε / 2)), sub_mul, add_mul,
      show Real.exp (ε / 2) * Real.exp (ε / 2) = Real.exp ε by rw [← Real.exp_add]; congr 1; ring,
      show Real.exp (-(ε / 2)) * Real.exp (ε / 2) = 1 by rw [← Real.exp_add]; simp]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, hfrac]
  field_simp [hden1]; ring

/-- Expected noisy parity bit $\mathbb{E}[\tilde{B} \mid x]$ under local randomized response
(`main.tex:820`). -/
noncomputable def rrParityExpectedBit (n : ℕ) (ε : ℝ) (x : Bool) : ℝ :=
  (if x then (1 : ℝ) else 0) * (1 - rrParityFlipProb n (1 / (Real.exp ε + 1))) +
    (if !x then (1 : ℝ) else 0) * rrParityFlipProb n (1 / (Real.exp ε + 1))

/-- Closed-form expected noisy parity bit
$\mathbb{E}[\tilde{B} \mid x] = \frac{1}{2} + \frac{2x - 1}{2} \tanh^n(\varepsilon / 2)$
(`main.tex:831`). -/
theorem rrParityExpectedBit_eq (n : ℕ) (ε : ℝ) (x : Bool) :
    rrParityExpectedBit n ε x =
      1 / 2 + ((2 * (if x then (1 : ℝ) else 0) - 1) / 2) * Real.tanh (ε / 2) ^ n := by
  rw [rrParityExpectedBit, rrParityFlipProb_eq, one_sub_two_mul_rrFlip_eq_tanh]
  cases x <;> simp <;> ring

/-- Parity bias magnitude $\bigl|\mathbb{E}[\tilde{B} \mid x] - \frac{1}{2}\bigr| =
\frac{1}{2} \tanh^n(\varepsilon / 2)$ for $\varepsilon \ge 0$ (`main.tex:836`). -/
theorem rrParityBias_eq_half_tanh_pow (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (x : Bool) :
    |rrParityExpectedBit n ε x - 1 / 2| = (1 / 2) * Real.tanh (ε / 2) ^ n := by
  rw [rrParityExpectedBit_eq, add_sub_cancel_left, abs_mul, abs_pow,
    show |(2 * (if x then (1 : ℝ) else 0) - 1) / 2| = 1 / 2 by cases x <;> norm_num,
    abs_of_nonneg (by
      rw [← one_sub_two_mul_rrFlip_eq_tanh, sub_nonneg, show 2 * (1 / (Real.exp ε + 1)) =
        2 / (Real.exp ε + 1) by ring]
      exact (div_le_one (by linarith [Real.one_le_exp hε])).mpr (by linarith [Real.one_le_exp hε]))]

/-- For every $\varepsilon > 0$, $0 < \tanh(\varepsilon / 2) < 1$ (`main.tex:840`). -/
theorem tanh_half_pos_and_lt_one {ε : ℝ} (hε : 0 < ε) :
    0 < Real.tanh (ε / 2) ∧ Real.tanh (ε / 2) < 1 := by
  rw [← one_sub_two_mul_rrFlip_eq_tanh]
  have hexp1 : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  refine ⟨?_, by linarith [show 0 < 2 * (1 / (Real.exp ε + 1)) by positivity]⟩
  rw [sub_pos, show 2 * (1 / (Real.exp ε + 1)) = 2 / (Real.exp ε + 1) by ring]
  exact (div_lt_one (by linarith)).mpr (by linarith)

/-- Exponential decay rate $c(\varepsilon) = -\ln \tanh(\varepsilon / 2)$ (`main.tex:845`). -/
noncomputable def rrDecayRate (ε : ℝ) : ℝ :=
  -Real.log (Real.tanh (ε / 2))

/-- Strict positivity $c(\varepsilon) > 0$ for $\varepsilon > 0$ (`main.tex:845`). -/
theorem rrDecayRate_pos {ε : ℝ} (hε : 0 < ε) : 0 < rrDecayRate ε :=
  neg_pos.mpr (Real.log_neg (tanh_half_pos_and_lt_one hε).1 (tanh_half_pos_and_lt_one hε).2)

/-- Exponential decay of the randomized-response parity bias
$\bigl|\mathbb{E}[\tilde{B} \mid x] - \frac{1}{2}\bigr| = \frac{1}{2} e^{-c(\varepsilon) n}$
(`main.tex:845`). -/
theorem rrParityBias_eq_half_exp_neg (n : ℕ) {ε : ℝ} (hε : 0 < ε) (x : Bool) :
    |rrParityExpectedBit n ε x - 1 / 2| = (1 / 2) * Real.exp (-rrDecayRate ε * (n : ℝ)) := by
  rw [rrParityBias_eq_half_tanh_pow n hε.le x, rrDecayRate, neg_neg,
    mul_comm (Real.log _) (n : ℝ), Real.exp_nat_mul, Real.exp_log (tanh_half_pos_and_lt_one hε).1]

end RandomizedResponseDecay

section NoisyHamiltonianProtocol

/-- Noisy sensing Hamiltonian $\tilde{H} = \frac{1}{2}\sum_{i=1}^n (\theta_i + \eta_i)\sigma_i^z$
(`main.tex:869`). -/
noncomputable def noisyHamiltonian {n : ℕ} (θ η : Fin n → ℝ) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  sensingHamiltonian (fun i ↦ θ i + η i)

/-- Additive parameter noise splits the average query:
$q(\boldsymbol{\theta} + \boldsymbol{\eta}) = q(\boldsymbol{\theta}) + \overline{\eta}$
(`main.tex:932`). -/
theorem avgQuery_add_noise {n : ℕ} (θ η : Fin n → ℝ) :
    avgQuery (fun i ↦ θ i + η i) = avgQuery θ + avgQuery η := by
  simp only [avgQuery_def, Finset.sum_add_distrib, add_div]

/-- Action of the noisy Hamiltonian evolution on the $n$-qubit GHZ state (`main.tex:931-932`). -/
theorem noisyHamiltonian_ghzState {n : ℕ} (t : ℝ) (θ η : Fin n → ℝ) :
    sensingUnitary t (fun i ↦ θ i + η i) (ghzState n) =
      ((1 / √2 : ℝ) : ℂ) •
        (Complex.exp (-Complex.I * (((n : ℝ) * t * (avgQuery θ + avgQuery η) : ℝ) : ℂ) / 2) •
            QuantumInformation.ket (fun _ ↦ false) +
          Complex.exp (Complex.I * (((n : ℝ) * t * (avgQuery θ + avgQuery η) : ℝ) : ℂ) / 2) •
            QuantumInformation.ket (fun _ ↦ true)) := by
  rw [sensingUnitary_ghzState, avgQuery_add_noise]

/-- Generic local Laplace calibration bound (Theorem 7 (`main.tex:875-880`), `main.tex:878`):
for $b \ge (\theta_{\max} - \theta_{\min}) / \varepsilon$, adding local noise $\mathrm{Lap}(b)$ is
$\varepsilon$-locally differentially private on $[\theta_{\min}, \theta_{\max}]$. -/
theorem noisyHamiltonian_localLaplace_isClassicalLocalDP {θmin θmax ε b : ℝ}
    (hθ : θmin < θmax) (hε : 0 < ε) (hb : (θmax - θmin) / ε ≤ b) :
    IsClassicalLocalDP (fun _ _ : Set.Icc θmin θmax ↦ True)
      (fun x : Set.Icc θmin θmax ↦ TauCeti.Probability.laplaceMeasure x.1 b) ε := by
  have hb_pos : 0 < b := lt_of_lt_of_le (div_pos (sub_pos.mpr hθ) hε) hb
  intro x x' _
  have hdiff : |x.1 - x'.1| ≤ θmax - θmin :=
    abs_sub_le_iff.mpr ⟨by linarith [x.2.2, x'.2.1], by linarith [x'.2.2, x.2.1]⟩
  have hle : |x.1 - x'.1| / b ≤ ε := by
    rw [div_le_iff₀ hb_pos]; linarith [(div_le_iff₀ hε).mp hb]
  exact (InformationTheory.isApproxIndistinguishable_laplaceMeasure hb_pos x.1 x'.1).mono hle le_rfl

/-- Classical measurable post-processing corollary of Theorem 7 (`main.tex:875-880`)
(`main.tex:883`). -/
theorem noisyHamiltonian_localLaplace_postProcess_classical {Y : Type*} [MeasurableSpace Y]
    {θmin θmax ε b : ℝ} (hθ : θmin < θmax) (hε : 0 < ε) (hb : (θmax - θmin) / ε ≤ b)
    {f : ℝ → Y} (hf : Measurable f) :
    IsClassicalLocalDP (fun _ _ : Set.Icc θmin θmax ↦ True)
      (fun x : Set.Icc θmin θmax ↦ (TauCeti.Probability.laplaceMeasure x.1 b).map f) ε := by
  have hDP := noisyHamiltonian_localLaplace_isClassicalLocalDP hθ hε hb
  intro x x' _
  exact (hDP x x' trivial).map hf

/-- Quantum channel post-processing corollary of Theorem 7 (`main.tex:875-880`)
(`main.tex:876,883`). -/
theorem noisyHamiltonian_localQuantum_postProcess {d m : Type*} [Fintype d] [DecidableEq d]
    [Fintype m] [DecidableEq m] {θmin θmax ε : ℝ}
    {M : (Set.Icc θmin θmax) → Matrix d d ℂ} (hM : ∀ x, (M x).IsDensityMatrix)
    (hDP : IsQuantumLocalDP (fun _ _ : Set.Icc θmin θmax ↦ True) M ε 0)
    {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦ : Matrix.IsQuantumChannel Φ) :
    IsQuantumLocalDP (fun _ _ : Set.Icc θmin θmax ↦ True) (fun x ↦ Φ (M x)) ε 0 :=
  quantumLocalDP_postProcessing hM hDP hΦ

/-- Unconditional quantum local differential privacy of the Laplace-averaged noisy encoding
composed with an arbitrary quantum channel $\Phi$ (Theorem 7 (`main.tex:875-880`),
`main.tex:876-883`): for $b \ge (\theta_{\max} - \theta_{\min}) / \varepsilon$,
`x ↦ Φ (laplaceAveragedEncoding ρ b x.1)` satisfies $(\varepsilon, 0)$-quantum local DP. -/
theorem noisyHamiltonian_laplaceAveraged_isQuantumLocalDP {d m : Type*} [Fintype d]
    [Fintype m] [DecidableEq m] {ρ : ℝ → Matrix d d ℂ}
    (hρ_meas : ∀ i j, Measurable fun u ↦ ρ u i j) (hρ : ∀ u, (ρ u).IsDensityMatrix)
    {θmin θmax ε b : ℝ} (hθ : θmin < θmax) (hε : 0 < ε) (hb : (θmax - θmin) / ε ≤ b)
    {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦ : Matrix.IsQuantumChannel Φ) :
    IsQuantumLocalDP (fun _ _ : Set.Icc θmin θmax ↦ True)
      (fun x : Set.Icc θmin θmax ↦ Φ (laplaceAveragedEncoding ρ b x.1)) ε 0 := by
  classical
  have hb_pos : 0 < b := lt_of_lt_of_le (div_pos (sub_pos.mpr hθ) hε) hb
  exact quantumLocalDP_postProcessing
    (M := fun x : Set.Icc θmin θmax ↦ laplaceAveragedEncoding ρ b x.1)
    (fun x ↦ isDensityMatrix_laplaceAveragedEncoding hρ_meas hρ hb_pos x.1)
    (laplaceAveragedEncoding_isQuantumLocalDP hρ_meas hρ hθ hε hb) hΦ

/-- Concrete instantiation of Theorem 7 (`main.tex:875-880`) on noisy single-qubit
Pauli-$Z$ Hamiltonian evolution $U_{x + \eta} \rho_0 U_{x + \eta}^\dagger$ ($\eta \sim
\mathrm{Lap}(b)$) followed by any CPTP quantum channel $\Phi$. -/
theorem noisyHamiltonian_singleQubitZ_isQuantumLocalDP {m : Type*} [Fintype m] [DecidableEq m]
    {ρ₀ : Matrix (Fin 2) (Fin 2) ℂ} (hρ₀ : ρ₀.IsDensityMatrix) (t : ℝ)
    {θmin θmax ε b : ℝ} (hθ : θmin < θmax) (hε : 0 < ε) (hb : (θmax - θmin) / ε ≤ b)
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦ : Matrix.IsQuantumChannel Φ) :
    IsQuantumLocalDP (fun _ _ : Set.Icc θmin θmax ↦ True)
      (fun x : Set.Icc θmin θmax ↦
        Φ (laplaceAveragedEncoding
          (fun u ↦ singleQubitZEvolution t u * ρ₀ * (singleQubitZEvolution t u)ᴴ) b x.1))
      ε 0 := by
  refine noisyHamiltonian_laplaceAveraged_isQuantumLocalDP ?_ ?_ hθ hε hb hΦ
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [singleQubitZEvolution_def, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        zero_ne_one, one_ne_zero, ↓reduceIte, Complex.star_def, ← Complex.exp_conj] <;>
      fun_prop
  · exact fun u ↦ hρ₀.conj_of_conjTranspose_mul_self
      (singleQubitZEvolution_conjTranspose_mul_self t u)

/-- Variance of the sample average $\overline{\eta} = \frac{1}{n}\sum_{i=1}^n \eta_i$ of i.i.d.
$\mathrm{Lap}(b)$ noise variables (`main.tex:964`): $\mathrm{Var}[\overline{\eta}] = 2 b^2 / n$. -/
theorem avgQuery_laplaceNoise_variance {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b) :
    ProbabilityTheory.variance avgQuery
      (InformationTheory.laplacePiMeasure (fun _ : Fin n ↦ 0) b) = 2 * b ^ 2 / (n : ℝ) := by
  have hmem : ∀ _ : Fin n, MemLp (id : ℝ → ℝ) 2 (TauCeti.Probability.laplaceMeasure 0 b) := fun _ ↦
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr (by
      simpa [sq_abs] using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := b) 0 2)
  have hsum_var :
      ProbabilityTheory.variance (fun η : Fin n → ℝ ↦ ∑ i, η i)
        (InformationTheory.laplacePiMeasure (fun _ : Fin n ↦ 0) b) = (n : ℝ) * (2 * b ^ 2) := by
    rw [InformationTheory.laplacePiMeasure_def,
      show (fun η : Fin n → ℝ ↦ ∑ i, η i) = ∑ i : Fin n, fun η : Fin n → ℝ ↦ η i by ext; simp]
    have hpi := @ProbabilityTheory.variance_sum_pi (Fin n) _ (fun _ ↦ ℝ) _
      (fun _ : Fin n ↦ TauCeti.Probability.laplaceMeasure 0 b)
      (fun _ ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0)
      (fun _ : Fin n ↦ (id : ℝ → ℝ)) hmem
    simpa [TauCeti.Probability.variance_id_laplaceMeasure hb 0] using hpi
  rw [show avgQuery = fun η : Fin n → ℝ ↦ (∑ i, η i) * (n : ℝ)⁻¹ by
      ext; simp [avgQuery_def, div_eq_mul_inv],
    ProbabilityTheory.variance_mul_const, hsum_var]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- Second moment of the average Laplace noise $\mathbb{E}[\overline{\eta}^2] = 2 b^2 / n$
(`main.tex:968`). -/
theorem avgQuery_laplaceNoise_second_moment {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b) :
    ∫ η : Fin n → ℝ, (avgQuery η) ^ 2
      ∂InformationTheory.laplacePiMeasure (fun _ : Fin n ↦ 0) b = 2 * b ^ 2 / (n : ℝ) := by
  let μ := InformationTheory.laplacePiMeasure (fun _ : Fin n ↦ 0) b
  have _ : IsProbabilityMeasure μ :=
    InformationTheory.isProbabilityMeasure_laplacePiMeasure hb (fun _ : Fin n ↦ 0)
  have hcoord : ∀ i : Fin n, Integrable (fun η : Fin n → ℝ ↦ η i) μ :=
    integrable_pi_iff.mp (InformationTheory.integrable_id_laplacePiMeasure (fun _ : Fin n ↦ 0) b)
  have hmean : μ[avgQuery] = 0 := by
    change ∫ η : Fin n → ℝ, (∑ i, η i) / (n : ℝ) ∂μ = 0
    rw [integral_div, integral_finsetSum _ fun i _ ↦ hcoord i]
    have hzero (i : Fin n) : ∫ η : Fin n → ℝ, η i ∂μ = 0 := by
      rw [← eval_integral hcoord i]
      exact congrFun (InformationTheory.integral_id_laplacePiMeasure hb (fun _ : Fin n ↦ 0)) i
    simp [hzero]
  rw [← ProbabilityTheory.variance_of_integral_eq_zero
    (by rw [show avgQuery = fun η : Fin n → ℝ ↦ (∑ i, η i) / (n : ℝ) from funext avgQuery_def]
        fun_prop) hmean]
  exact avgQuery_laplaceNoise_variance hn hb

/-- Honest-setting MSE $\varepsilon_{\mathrm{MSE}} = \sigma_q^2 + \mathbb{E}[\overline{\eta}^2]$
of the noisy Hamiltonian protocol (`main.tex:954`). -/
noncomputable def noisyHamiltonianMse (σ_q b : ℝ) (n : ℕ) : ℝ :=
  σ_q ^ 2 +
    ∫ η : Fin n → ℝ, (avgQuery η) ^ 2 ∂InformationTheory.laplacePiMeasure (fun _ : Fin n ↦ 0) b

/-- Honest-setting MSE identity $\varepsilon_{\mathrm{MSE}} = \sigma_q^2 + 2 b^2 / n$
(Theorem 8, `main.tex:913`). -/
theorem noisyHamiltonian_mse (σ_q : ℝ) {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 0 < n) :
    noisyHamiltonianMse σ_q b n = σ_q ^ 2 + 2 * b ^ 2 / (n : ℝ) := by
  rw [noisyHamiltonianMse, avgQuery_laplaceNoise_second_moment hn hb]

/-- Privacy–utility tradeoff of the noisy Hamiltonian protocol
(Theorem 8, `main.tex:917-921`): for $1 \le \alpha \le 2$,
taking $b(n) = c \, n^{-(\alpha - 1)/2}$ achieves $\varepsilon_{\mathrm{MSE}}(n) = O(n^{-\alpha})$
and $\varepsilon(n) = \frac{\theta_{\max} - \theta_{\min}}{c} \, n^{(\alpha - 1)/2}$-local DP. -/
theorem noisyHamiltonian_tradeoff {σ_q : ℕ → ℝ} (hq : HasMseScaling (fun n ↦ σ_q n ^ 2) 2)
    {θmin θmax c α : ℝ} (hθ : θmin < θmax) (hc : 0 < c) (hα2 : α ≤ 2) :
    let b : ℕ → ℝ := fun n ↦ c * (n : ℝ) ^ (-(α - 1) / 2)
    let ε : ℕ → ℝ := fun n ↦ ((θmax - θmin) / c) * (n : ℝ) ^ ((α - 1) / 2)
    HasMseScaling (fun n ↦ noisyHamiltonianMse (σ_q n) (b n) n) α ∧
      ∀ n : ℕ, 1 ≤ n →
        0 < ε n ∧
          IsClassicalLocalDP (fun _ _ : Set.Icc θmin θmax ↦ True)
            (fun x : Set.Icc θmin θmax ↦ TauCeti.Probability.laplaceMeasure x.1 (b n)) (ε n) := by
  intro b ε
  refine ⟨hasMseScaling_of_le_add_const_div (2 * c ^ 2) (hasMseScaling_mono hα2 hq) (by positivity)
    fun n hn1 ↦ ?_, fun n hn1 ↦ ?_⟩
  · have hn_pos : 0 < n := Nat.succ_le_iff.mp hn1
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    rw [noisyHamiltonian_mse (σ_q n) (mul_pos hc (Real.rpow_pos_of_pos hnr_pos _)) hn_pos]
    have hsq : ((n : ℝ) ^ (-(α - 1) / 2)) ^ 2 = (n : ℝ) ^ (-(α - 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnr_pos.le]; congr 1; ring
    have hdiv_rpow : (n : ℝ) ^ (-(α - 1)) / (n : ℝ) = ((n : ℝ) ^ α)⁻¹ := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hnr_pos,
        ← Real.rpow_neg hnr_pos.le]; congr 1; ring
    have hnoise_eq : 2 * (b n) ^ 2 / (n : ℝ) = (2 * c ^ 2) / (n : ℝ) ^ α := by
      dsimp only [b]; rw [mul_pow, hsq, ← mul_assoc, mul_div_assoc, hdiv_rpow]; ring
    rw [hnoise_eq]; exact ⟨add_nonneg (sq_nonneg _) (by positivity), le_rfl⟩
  · have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
    have hε_pos : 0 < ε n :=
      mul_pos (div_pos (sub_pos.mpr hθ) hc) (Real.rpow_pos_of_pos hnr_pos _)
    have hb_eq : (θmax - θmin) / ε n = b n := by
      have hrpow_pos : 0 < (n : ℝ) ^ ((α - 1) / 2) := Real.rpow_pos_of_pos hnr_pos _
      rw [show (θmax - θmin) / ε n = c * ((n : ℝ) ^ ((α - 1) / 2))⁻¹ by
        dsimp only [ε]; field_simp [(sub_pos.mpr hθ).ne', hc.ne', hrpow_pos.ne'],
        show ((n : ℝ) ^ ((α - 1) / 2))⁻¹ = (n : ℝ) ^ (-(α - 1) / 2) by
          rw [← Real.rpow_neg hnr_pos.le]; congr 1; ring]
    exact ⟨hε_pos, noisyHamiltonian_localLaplace_isClassicalLocalDP hθ hε_pos (le_of_eq hb_eq)⟩

/-- Standard quantum limit specialization ($\alpha = 1$, `main.tex:994`): constant scale
$b = c$ yields
$O(1/n)$ MSE with constant $\varepsilon = (\theta_{\max} - \theta_{\min}) / c$. -/
theorem noisyHamiltonian_sql_regime {σ_q : ℕ → ℝ} (hq : HasMseScaling (fun n ↦ σ_q n ^ 2) 2)
    {θmin θmax c : ℝ} (hθ : θmin < θmax) (hc : 0 < c) :
    HasMseScaling (fun n ↦ noisyHamiltonianMse (σ_q n) c n) 1 ∧
      IsClassicalLocalDP (fun _ _ : Set.Icc θmin θmax ↦ True)
        (fun x : Set.Icc θmin θmax ↦ TauCeti.Probability.laplaceMeasure x.1 c)
        ((θmax - θmin) / c) := by
  have htr := noisyHamiltonian_tradeoff hq hθ hc (by norm_num : (1 : ℝ) ≤ 2)
  exact ⟨by simpa using htr.1, by simpa using (htr.2 1 le_rfl).2⟩

/-- Heisenberg limit specialization ($\alpha = 2$, `main.tex:999`): $b(n) = c n^{-1/2}$ retains
Heisenberg $O(1/n^2)$ MSE scaling with $\varepsilon(n) = \frac{\theta_{\max} - \theta_{\min}}{c}
\sqrt{n}$. -/
theorem noisyHamiltonian_heisenberg_regime {σ_q : ℕ → ℝ}
    (hq : HasMseScaling (fun n ↦ σ_q n ^ 2) 2) {θmin θmax c : ℝ} (hθ : θmin < θmax) (hc : 0 < c) :
    HasMseScaling (fun n ↦ noisyHamiltonianMse (σ_q n) (c * (n : ℝ) ^ (-(1 : ℝ) / 2)) n) 2 ∧
      ∀ n : ℕ, 1 ≤ n →
        IsClassicalLocalDP (fun _ _ : Set.Icc θmin θmax ↦ True)
          (fun x : Set.Icc θmin θmax ↦
            TauCeti.Probability.laplaceMeasure x.1 (c * (n : ℝ) ^ (-(1 : ℝ) / 2)))
          (((θmax - θmin) / c) * Real.sqrt n) := by
  have htr := noisyHamiltonian_tradeoff hq hθ hc (le_rfl : (2 : ℝ) ≤ 2)
  have hexp : -((2 : ℝ) - 1) / 2 = -(1 : ℝ) / 2 := by norm_num
  refine ⟨by convert htr.1 using 4; norm_num, fun n hn ↦ ?_⟩
  have h2 := (htr.2 n hn).2
  dsimp only at h2
  rwa [hexp, show (n : ℝ) ^ (((2 : ℝ) - 1) / 2) = Real.sqrt n by
    rw [show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]] at h2

end NoisyHamiltonianProtocol

section HonestFractionNHP

/-- Honest-node intersection cardinality bound (`main.tex:1065`):
if $|S_{\mathrm{hon}}| \ge n / c$ and $|S| \ge \beta n$, then
$|S \cap S_{\mathrm{hon}}| \ge (\beta - 1 + 1 / c) n$. -/
theorem card_inter_honest_ge {n : ℕ} (S S_hon : Finset (Fin n)) {c β : ℝ}
    (hS_hon : (n : ℝ) / c ≤ (S_hon.card : ℝ)) (hS : β * (n : ℝ) ≤ (S.card : ℝ)) :
    (β - 1 + 1 / c) * (n : ℝ) ≤ ((S ∩ S_hon).card : ℝ) := by
  have hcard : ((S ∪ S_hon).card : ℝ) + ((S ∩ S_hon).card : ℝ) =
      (S.card : ℝ) + (S_hon.card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter S S_hon
  have hunion_le : ((S ∪ S_hon).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by simpa using Finset.card_le_univ (S ∪ S_hon) : (S ∪ S_hon).card ≤ n)
  linarith [show (β - 1 + 1 / c) * (n : ℝ) = β * (n : ℝ) + (n : ℝ) / c - (n : ℝ) by ring]

/-- Per-node Gaussian noise scale
$\sigma_\ell = \frac{\kappa \Delta}{\varepsilon} \frac{1}{\sqrt{(\beta - 1 + 1/c) n}}$
(Algorithm 4, `main.tex:1069`). -/
noncomputable def nhpHonestLocalSigma (Δ ε κ c β : ℝ) (n : ℕ) : ℝ :=
  (κ * Δ / ε) / Real.sqrt ((β - 1 + 1 / c) * (n : ℝ))

/-- Positivity of `nhpHonestLocalSigma`. -/
lemma nhpHonestLocalSigma_pos {Δ ε κ c β : ℝ} {n : ℕ} (hβ : 1 - 1 / c < β)
    (hn : 0 < n) (hΔ : 0 < Δ) (hε : 0 < ε) (hκ : 0 < κ) :
    0 < nhpHonestLocalSigma Δ ε κ c β n :=
  div_pos (div_pos (mul_pos hκ hΔ) hε)
    (Real.sqrt_pos.mpr (mul_pos (by linarith) (Nat.cast_pos.mpr hn)))

/-- Squared local Gaussian variance $\sigma_\ell^2$ (`main.tex:1177`). -/
lemma nhpHonestLocalSigma_sq (Δ ε κ : ℝ) {c β : ℝ} (hβ : 1 - 1 / c < β) (n : ℕ) :
    (nhpHonestLocalSigma Δ ε κ c β n) ^ 2 =
      (κ * Δ / ε) ^ 2 / ((β - 1 + 1 / c) * (n : ℝ)) := by
  rw [nhpHonestLocalSigma, div_pow, Real.sq_sqrt (mul_nonneg (by linarith) (Nat.cast_nonneg n))]

/-- Variance of the subset average $Z_S = \frac{1}{|S|}\sum_{i \in S} \eta_i$ for i.i.d. centered
Gaussian variables $\eta_i \sim \mathcal{N}(0, v)$ (`main.tex:1109`):
$\mathrm{Var}[Z_S] = v / |S|$. -/
theorem subsetAvgQuery_gaussianNoise_variance {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    (v : ℝ≥0) :
    ProbabilityTheory.variance (subsetAvgQuery S)
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 v) =
      (v : ℝ) / (S.card : ℝ) := by
  let X : Fin n → ℝ → ℝ := fun i x ↦ if i ∈ S then x else 0
  have hmem : ∀ i : Fin n, MemLp (X i) 2 (ProbabilityTheory.gaussianReal 0 v) := fun i ↦ by
    by_cases hi : i ∈ S
    · simp only [X, hi, ↓reduceIte]; exact ProbabilityTheory.memLp_id_gaussianReal 2
    · simp [X, hi]
  have hsum_var :
      ProbabilityTheory.variance (fun η : Fin n → ℝ ↦ ∑ i ∈ S, η i)
        (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 v) =
      (S.card : ℝ) * (v : ℝ) := by
    rw [show (fun η : Fin n → ℝ ↦ ∑ i ∈ S, η i) = ∑ i : Fin n, fun η : Fin n → ℝ ↦ X i (η i) by
        ext η; simp [X, Finset.sum_ite_mem],
      ProbabilityTheory.variance_sum_pi hmem]
    have hterm (i : Fin n) : ProbabilityTheory.variance (X i) (ProbabilityTheory.gaussianReal 0 v) =
        if i ∈ S then (v : ℝ) else 0 := by
      by_cases hi : i ∈ S
      · simp [X, hi]
      · simp only [X, hi, ↓reduceIte]; exact ProbabilityTheory.variance_zero _
    simp [hterm, Finset.sum_ite_mem]
  rw [show subsetAvgQuery S = fun η : Fin n → ℝ ↦ (∑ i ∈ S, η i) * (S.card : ℝ)⁻¹ by
      ext η; simp [subsetAvgQuery_def, div_eq_mul_inv],
    ProbabilityTheory.variance_mul_const, hsum_var]
  field_simp [Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)]

/-- Honest-setting MSE $\varepsilon_{\mathrm{MSE}} = \sigma_q^2 + \sigma_\ell^2 / |S|$
(`main.tex:1109`). -/
noncomputable def nhpHonestSubsetMse (σ_q Δ ε κ c β : ℝ) {n : ℕ} (S : Finset (Fin n)) : ℝ :=
  σ_q ^ 2 + (nhpHonestLocalSigma Δ ε κ c β n) ^ 2 / (S.card : ℝ)

/-- Exact honest-setting MSE formula in Theorem 9 Part 1
(`main.tex:1090`). -/
theorem nhpHonestSubsetMse_eq (σ_q Δ ε κ : ℝ) {c β : ℝ} (hβ : 1 - 1 / c < β)
    {n : ℕ} (hn : 0 < n) {S : Finset (Fin n)} (hS : S.Nonempty) :
    nhpHonestSubsetMse σ_q Δ ε κ c β S =
      σ_q ^ 2 + κ ^ 2 * Δ ^ 2 / (ε ^ 2 * (β - 1 + 1 / c) * (n : ℝ) * (S.card : ℝ)) := by
  rw [nhpHonestSubsetMse, nhpHonestLocalSigma_sq Δ ε κ hβ n]; congr 1
  field_simp [(show 0 < β - 1 + 1 / c by linarith).ne', (Nat.cast_pos.mpr hn).ne',
    (Nat.cast_pos.mpr (Finset.card_pos.mpr hS)).ne']

/-- Heisenberg scaling in Theorem 9 Part 1 (`main.tex:1092`). -/
theorem nhpHonestFraction_heisenbergScaling {σ_q : ℕ → ℝ}
    (hq : HasMseScaling (fun n ↦ σ_q n ^ 2) 2) {S : ∀ n : ℕ, Finset (Fin n)}
    {Δ ε κ c β : ℝ} (hc : 1 < c) (hβ : 1 - 1 / c < β) (hΔ : 0 < Δ) (hε : 0 < ε) (hκ : 0 < κ)
    (hcard : ∀ n : ℕ, β * (n : ℝ) ≤ ((S n).card : ℝ)) :
    HasMseScaling (fun n ↦ nhpHonestSubsetMse (σ_q n) Δ ε κ c β (S n)) 2 := by
  have hcoeff : 0 < β - 1 + 1 / c := by linarith
  have hβ_pos : 0 < β := by have : 1 / c < 1 := (div_lt_one (by linarith)).mpr hc; linarith
  refine hasMseScaling_of_le_add_const_div
    (κ ^ 2 * Δ ^ 2 / (ε ^ 2 * (β - 1 + 1 / c) * β)) hq (by positivity) fun n hn1 ↦ ?_
  have hn_pos : 0 < n := Nat.succ_le_iff.mp hn1
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hS_pos : 0 < ((S n).card : ℝ) := lt_of_lt_of_le (mul_pos hβ_pos hnr_pos) (hcard n)
  rw [nhpHonestSubsetMse_eq (σ_q n) Δ ε κ hβ hn_pos (Finset.card_pos.mp (Nat.cast_pos.mp hS_pos))]
  refine ⟨add_nonneg (sq_nonneg _) (by positivity), add_le_add le_rfl ?_⟩
  calc κ ^ 2 * Δ ^ 2 / (ε ^ 2 * (β - 1 + 1 / c) * (n : ℝ) * ((S n).card : ℝ))
      ≤ κ ^ 2 * Δ ^ 2 / (ε ^ 2 * (β - 1 + 1 / c) * (n : ℝ) * (β * (n : ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr; exact hcard n)
    _ = (κ ^ 2 * Δ ^ 2 / (ε ^ 2 * (β - 1 + 1 / c) * β)) / (n : ℝ) ^ (2 : ℝ) := by
        rw [Real.rpow_two]; field_simp [hcoeff.ne', hβ_pos.ne', hnr_pos.ne', hε.ne']

/-- Aggregate Gaussian noise variance $v_{\mathrm{hon}} =
|S \cap S_{\mathrm{hon}}| \sigma_\ell^2 / |S|^2$ (`main.tex:1127`). -/
noncomputable def nhpHonestAggregateVar (Δ ε κ c β : ℝ) {n : ℕ}
    (S S_hon : Finset (Fin n)) : ℝ :=
  ((S ∩ S_hon).card : ℝ) * (nhpHonestLocalSigma Δ ε κ c β n) ^ 2 / (S.card : ℝ) ^ 2

/-- Aggregate honest variance lower bound
$v_{\mathrm{hon}} \ge (\kappa (\Delta / |S|) / \varepsilon)^2$ (`main.tex:1131-1132`). -/
theorem nhpHonestAggregateVar_ge (Δ ε κ : ℝ) {c β : ℝ} (hc : 1 < c) (hβ : 1 - 1 / c < β)
    {n : ℕ} (hn : 0 < n) {S S_hon : Finset (Fin n)}
    (hS_hon : (n : ℝ) / c ≤ (S_hon.card : ℝ)) (hS : β * (n : ℝ) ≤ (S.card : ℝ)) :
    (κ * (Δ / (S.card : ℝ)) / ε) ^ 2 ≤ nhpHonestAggregateVar Δ ε κ c β S S_hon := by
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hcoeff : 0 < β - 1 + 1 / c := by linarith
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [show (κ * (Δ / (S.card : ℝ)) / ε) ^ 2 = (κ * Δ / ε) ^ 2 / (S.card : ℝ) ^ 2 by ring,
    nhpHonestAggregateVar, nhpHonestLocalSigma_sq Δ ε κ hβ n]
  calc (κ * Δ / ε) ^ 2 / (S.card : ℝ) ^ 2
      = ((β - 1 + 1 / c) * (n : ℝ)) *
          ((κ * Δ / ε) ^ 2 / ((β - 1 + 1 / c) * (n : ℝ))) / (S.card : ℝ) ^ 2 := by
        rw [mul_div_cancel₀ _ (mul_pos hcoeff hnr_pos).ne']
    _ ≤ ((S ∩ S_hon).card : ℝ) *
          ((κ * Δ / ε) ^ 2 / ((β - 1 + 1 / c) * (n : ℝ))) / (S.card : ℝ) ^ 2 := by
        gcongr; exact card_inter_honest_ge S S_hon hS_hon hS

/-- Adversarial-setting $(\varepsilon, \delta)$-differential privacy in
Theorem 9 Part 2 (`main.tex:1094,1127-1146`). -/
theorem nhpHonestFraction_isDifferentiallyPrivate {n : ℕ} (hn : 0 < n)
    {S S_hon : Finset (Fin n)} {θmin θmax ε δ κ c β : ℝ}
    (hc : 1 < c) (hβ : 1 - 1 / c < β)
    (hS_hon : (n : ℝ) / c ≤ (S_hon.card : ℝ)) (hS : β * (n : ℝ) ≤ (S.card : ℝ))
    (hθ : θmin < θmax) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hκ : 0 < κ)
    (hκ2 : 2 * Real.log (1.25 / δ) ≤ κ ^ 2) :
    InformationTheory.IsDifferentiallyPrivate
      (fun D : Fin n → Set.Icc θmin θmax ↦
        ProbabilityTheory.gaussianReal (subsetAvgQuery S (fun i ↦ (D i).1))
          ⟨nhpHonestAggregateVar (θmax - θmin) ε κ c β S S_hon,
            by unfold nhpHonestAggregateVar; positivity⟩)
      ε δ := by
  have hβ_pos : 0 < β := by have : 1 / c < 1 := (div_lt_one (by linarith)).mpr hc; linarith
  have hΔ_S : 0 < (θmax - θmin) / (S.card : ℝ) :=
    div_pos (sub_pos.mpr hθ) (lt_of_lt_of_le (mul_pos hβ_pos (Nat.cast_pos.mpr hn)) hS)
  have hv_nn : 0 ≤ nhpHonestAggregateVar (θmax - θmin) ε κ c β S S_hon := by
    unfold nhpHonestAggregateVar; positivity
  have hσ_sq : (⟨(Real.sqrt (nhpHonestAggregateVar (θmax - θmin) ε κ c β S S_hon)) ^ 2,
      sq_nonneg _⟩ : ℝ≥0) = ⟨nhpHonestAggregateVar (θmax - θmin) ε κ c β S S_hon, hv_nn⟩ :=
    Subtype.ext (Real.sq_sqrt hv_nn)
  simpa [hσ_sq] using InformationTheory.isDifferentiallyPrivate_gaussianScalar
    (q := fun D : Fin n → Set.Icc θmin θmax ↦ subsetAvgQuery S (fun i ↦ (D i).1))
    hΔ_S hε hε1 hδ hκ hκ2
    (Real.le_sqrt_of_sq_le (nhpHonestAggregateVar_ge (θmax - θmin) ε κ hc hβ hn hS_hon hS))
    fun D D' hAdj ↦
      abs_subsetAvgQuery_sub_le_of_adjacentDatasets S (fun i _ ↦ (D i).2) (fun i _ ↦ (D' i).2)
        (adj_subtype_val hAdj)

/-- Formal counterexample refuting the unguarded $\varepsilon > 1$ claim in Theorem 9 Part 2
(`main.tex:1081-1096`): with $n = 2$, $c = 2 > 1$,
$\beta = 1 > 1 - 1/c$, $S = \{0, 1\}$, $S_{\mathrm{hon}} = \{0\}$, $[\theta_{\min}, \theta_{\max}]
= [0, 2]$, $\varepsilon = 16 > 1$, $\delta = 1/4 \in (0, 1)$, and $\kappa = 2$ ($\kappa^2 >
2 \ln(1.25 / \delta)$), changing honest node $0 \in S_{\mathrm{hon}}$ from $2$ to $0$ violates
$(16, 1/4)$-differential privacy. -/
theorem nhpHonestFraction_not_isDifferentiallyPrivate_gt_one :
    let S : Finset (Fin 2) := Finset.univ
    let S_hon : Finset (Fin 2) := {0}
    let M : (Fin 2 → Set.Icc (0 : ℝ) 2) → Measure ℝ := fun D ↦
      ProbabilityTheory.gaussianReal (subsetAvgQuery S (fun i ↦ (D i).1))
        ⟨nhpHonestAggregateVar (2 - 0) 16 2 2 1 S S_hon,
          by unfold nhpHonestAggregateVar; positivity⟩
    (0 : ℕ) < 2 ∧ (1 : ℝ) < 2 ∧ 1 - 1 / (2 : ℝ) < (1 : ℝ) ∧
      ((2 : ℕ) : ℝ) / 2 ≤ (S_hon.card : ℝ) ∧
      (1 : ℝ) * ((2 : ℕ) : ℝ) ≤ (S.card : ℝ) ∧
      (0 : ℝ) < 2 ∧ (0 : ℝ) < 16 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
      2 * Real.log (1.25 / (1 / 4 : ℝ)) < (2 : ℝ) ^ 2 ∧
      (∃ D D' : Fin 2 → Set.Icc (0 : ℝ) 2,
        InformationTheory.AdjacentDatasets D D' ∧
        (∀ i ∉ S_hon, D i = D' i) ∧
        ¬ InformationTheory.IsApproxIndistinguishable 16 (1 / 4) (M D) (M D')) ∧
      ¬ InformationTheory.IsDifferentiallyPrivate M 16 (1 / 4) := by
  intro S S_hon M
  have hneg := InformationTheory.not_isDifferentiallyPrivate_bool_gaussianScalar_gt_one
  have hv_eq : (⟨nhpHonestAggregateVar (2 - 0) 16 2 2 1 S S_hon,
      by unfold nhpHonestAggregateVar; positivity⟩ : ℝ≥0) = ⟨(1 / 8 : ℝ) ^ 2, sq_nonneg _⟩ := by
    ext; simp only [nhpHonestAggregateVar, show (S ∩ S_hon).card = 1 by decide,
      show S.card = 2 by decide, Nat.cast_one, Nat.cast_ofNat,
      nhpHonestLocalSigma_sq (2 - 0) 16 2 (by norm_num : 1 - 1 / (2 : ℝ) < 1) 2]; norm_num
  let emb : (Fin 2 → Bool) → (Fin 2 → Set.Icc (0 : ℝ) 2) :=
    fun x i ↦ if i = 0 ∧ x 0 then ⟨2, by norm_num⟩ else ⟨0, by norm_num⟩
  have hM_emb (x : Fin 2 → Bool) :
      M (emb x) = ProbabilityTheory.gaussianReal (if x 0 then (1 : ℝ) else 0)
        ⟨(1 / 8 : ℝ) ^ 2, sq_nonneg _⟩ := by
    dsimp [M]; rw [hv_eq]; congr 1
    simp only [subsetAvgQuery_def, S, show (Finset.univ : Finset (Fin 2)).card = 2 by decide,
      Fin.sum_univ_two, Nat.cast_ofNat, emb, Fin.isValue, true_and, one_ne_zero, false_and,
      ↓reduceIte]
    cases x 0 <;> norm_num
  have hex_pair : ∃ D D' : Fin 2 → Set.Icc (0 : ℝ) 2,
      InformationTheory.AdjacentDatasets D D' ∧ (∀ i ∉ S_hon, D i = D' i) ∧
      ¬ InformationTheory.IsApproxIndistinguishable 16 (1 / 4) (M D) (M D') := by
    by_contra h_all; push Not at h_all
    refine hneg.2.2.2.2 ((InformationTheory.isDifferentiallyPrivate_iff _ _ _).mpr fun x x' _ ↦ ?_)
    rw [← hM_emb x, ← hM_emb x']
    exact h_all (emb x) (emb x')
      ((InformationTheory.adjacentDatasets_iff _ _).mpr ⟨0, fun i hi ↦ by simp [emb, hi]⟩)
      (fun i hi ↦ by simp [emb, show i ≠ 0 by simpa [S_hon] using hi])
  exact ⟨by norm_num, by norm_num, by norm_num,
    by rw [show S_hon.card = 1 by decide]; norm_num, by rw [show S.card = 2 by decide]; norm_num,
    by norm_num, by norm_num, hneg.1, hneg.2.1, hneg.2.2.1, hneg.2.2.2.1, hex_pair,
    fun hDP ↦ let ⟨D, D', hAdj, _, hnot⟩ := hex_pair
      hnot ((InformationTheory.isDifferentiallyPrivate_iff _ _ _).mp hDP D D' hAdj)⟩

/-- Finite-shot Algorithm 4 (`main.tex:1014-1045`) estimator distribution $\tilde{Q}_S$
obtained by passing the latent Gaussian-perturbed subset average through the $M$-shot quantum
parity estimator kernel `quantumParityEstimatorMeasure S.card M t`. -/
noncomputable def nhpHonestFiniteShotEstimator (M : ℕ) (t Δ ε κ c β : ℝ) {n : ℕ}
    (S S_hon : Finset (Fin n)) (θ : Fin n → ℝ) : Measure ℝ :=
  (ProbabilityTheory.gaussianReal (subsetAvgQuery S θ)
    ⟨nhpHonestAggregateVar Δ ε κ c β S S_hon,
      by unfold nhpHonestAggregateVar; positivity⟩).bind
    (quantumParityEstimatorMeasure S.card M t)

/-- Markov post-processing corollary of Theorem 9 Part 2 (`main.tex:1081-1096`): in the
small-budget regime $0 < \varepsilon \le 1$, the actual finite-shot Algorithm 4 estimator
`nhpHonestFiniteShotEstimator` is $(\varepsilon, \delta)$-differentially private. -/
theorem nhpHonestFiniteShotEstimator_isDifferentiallyPrivate {n M : ℕ} (hn : 0 < n)
    {S S_hon : Finset (Fin n)} {t θmin θmax ε δ κ c β : ℝ}
    (hc : 1 < c) (hβ : 1 - 1 / c < β)
    (hS_hon : (n : ℝ) / c ≤ (S_hon.card : ℝ)) (hS : β * (n : ℝ) ≤ (S.card : ℝ))
    (hθ : θmin < θmax) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hκ : 0 < κ)
    (hκ2 : 2 * Real.log (1.25 / δ) ≤ κ ^ 2) :
    InformationTheory.IsDifferentiallyPrivate
      (fun D : Fin n → Set.Icc θmin θmax ↦
        nhpHonestFiniteShotEstimator M t (θmax - θmin) ε κ c β S S_hon (fun i ↦ (D i).1))
      ε δ :=
  isDifferentiallyPrivate_bind_kernel
    (fun _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _)
    (measurable_quantumParityEstimatorMeasure S.card M t)
    (fun q ↦ isProbabilityMeasure_quantumParityEstimatorMeasure S.card M t q)
    (nhpHonestFraction_isDifferentiallyPrivate hn hc hβ hS_hon hS hθ hε hε1 hδ hκ hκ2)

/-- Randomized post-processing mixture corollary via
`InformationTheory.isDifferentiallyPrivate_bind_const_of_isProbabilityMeasure`: under any
dataset-independent probability distribution $\nu$ over adversarial phase offsets $\xi : \Omega \to
\mathbb{R}$, the mixed Algorithm 4 finite-shot estimator remains
$(\varepsilon, \delta)$-differentially private for $0 < \varepsilon \le 1$. -/
theorem nhpHonestFiniteShotEstimator_mixture_isDifferentiallyPrivate {Ω : Type*}
    [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {ξ : Ω → ℝ}
    (hξ : Measurable ξ) {n M : ℕ} (hn : 0 < n) {S S_hon : Finset (Fin n)}
    {t θmin θmax ε δ κ c β : ℝ} (hc : 1 < c) (hβ : 1 - 1 / c < β)
    (hS_hon : (n : ℝ) / c ≤ (S_hon.card : ℝ)) (hS : β * (n : ℝ) ≤ (S.card : ℝ))
    (hθ : θmin < θmax) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hκ : 0 < κ)
    (hκ2 : 2 * Real.log (1.25 / δ) ≤ κ ^ 2) :
    let v : ℝ≥0 := ⟨nhpHonestAggregateVar (θmax - θmin) ε κ c β S S_hon,
      by unfold nhpHonestAggregateVar; positivity⟩
    InformationTheory.IsDifferentiallyPrivate
      (fun D : Fin n → Set.Icc θmin θmax ↦
        ν.bind fun ω ↦
          (ProbabilityTheory.gaussianReal (subsetAvgQuery S (fun i ↦ (D i).1) + ξ ω) v).bind
            (quantumParityEstimatorMeasure S.card M t))
      ε δ := by
  intro v
  have hK_m := measurable_quantumParityEstimatorMeasure S.card M t
  have hK_prob := fun q ↦ isProbabilityMeasure_quantumParityEstimatorMeasure S.card M t q
  refine InformationTheory.isDifferentiallyPrivate_bind_const_of_isProbabilityMeasure
    (fun D ↦ ((Measure.measurable_bind' hK_m).comp (ProbabilityTheory.measurable_gaussianReal.comp
      ((measurable_const.add hξ).prodMk measurable_const))).aemeasurable)
    (fun _ _ ↦ isProbabilityMeasure_bind hK_m.aemeasurable (ae_of_all _ hK_prob))
    (fun ω ↦ isDifferentiallyPrivate_bind_kernel
      (fun _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _) hK_m hK_prob ?_)
  have hshift := (nhpHonestFraction_isDifferentiallyPrivate hn hc hβ hS_hon hS hθ hε hε1 hδ hκ
    hκ2).map (f := (· + ξ ω)) (measurable_id.add_const (ξ ω))
  rwa [show (fun D : Fin n → Set.Icc θmin θmax ↦
      ProbabilityTheory.gaussianReal (subsetAvgQuery S (fun i ↦ (D i).1) + ξ ω) v) =
      fun D ↦ (ProbabilityTheory.gaussianReal (subsetAvgQuery S (fun i ↦ (D i).1)) v).map
        (· + ξ ω) from funext fun _ ↦ (ProbabilityTheory.gaussianReal_map_add_const (ξ ω)).symm]

/-- Static-noise cross-query differencing failure (`main.tex:1157`): reusing
$\boldsymbol{\eta}$ across
the full-network and leave-one-out queries exposes $\theta_j + \eta_j$. -/
theorem staticNoise_differencing_error {n : ℕ} (θ η : Fin n → ℝ) (j : Fin n) :
    (n : ℝ) * avgQuery (fun i ↦ θ i + η i) -
      ((n : ℝ) - 1) * subsetAvgQuery (Finset.univ.erase j) (fun i ↦ θ i + η i) =
      θ j + η j :=
  differencingAttack_recover (fun i ↦ θ i + η i) j

/-- Honest-node count $|S_{\mathrm{hon}}| + |S_{\mathrm{hon}} \setminus \{j\}| =
2 |S_{\mathrm{hon}}| - 1$ for $j \in S_{\mathrm{hon}}$ (`main.tex:1169`). -/
lemma card_honest_plus_card_erase {n : ℕ} {S_hon : Finset (Fin n)} {j : Fin n}
    (hj : j ∈ S_hon) :
    (S_hon.card : ℝ) + ((S_hon.erase j).card : ℝ) = 2 * (S_hon.card : ℝ) - 1 := by
  rw [Finset.card_erase_of_mem hj, Nat.cast_sub (Finset.card_pos.mpr ⟨j, hj⟩), Nat.cast_one]
  ring

/-- Resampled-noise cross-query differencing variance lower bound (`main.tex:1181`):
$(2 |S_{\mathrm{hon}}| - 1) \sigma_\ell^2 \ge \bigl(\frac{2}{c} - \frac{1}{n}\bigr)
\frac{\kappa^2 \Delta^2}{\varepsilon_0^2 (\beta - 1 + 1/c)}$. -/
theorem resampledNoise_differencing_variance_ge (Δ ε₀ κ : ℝ) {c β : ℝ} (hc : 1 < c)
    (hβ : 1 - 1 / c < β) {n : ℕ} (hn : 0 < n) {S_hon : Finset (Fin n)}
    (hS_hon : (n : ℝ) / c ≤ (S_hon.card : ℝ)) :
    (2 / c - 1 / (n : ℝ)) * (κ ^ 2 * Δ ^ 2 / (ε₀ ^ 2 * (β - 1 + 1 / c))) ≤
      (2 * (S_hon.card : ℝ) - 1) * (nhpHonestLocalSigma Δ ε₀ κ c β n) ^ 2 := by
  have hcoeff : 0 < β - 1 + 1 / c := by linarith
  have hc_pos : 0 < c := by linarith
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [nhpHonestLocalSigma_sq Δ ε₀ κ hβ n,
    show (2 / c - 1 / (n : ℝ)) * (κ ^ 2 * Δ ^ 2 / (ε₀ ^ 2 * (β - 1 + 1 / c))) =
      (2 * ((n : ℝ) / c) - 1) * ((κ * Δ / ε₀) ^ 2 / ((β - 1 + 1 / c) * (n : ℝ))) by
      field_simp [hc_pos.ne', hnr_pos.ne', hcoeff.ne']]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Multi-query composition for the honest-fraction noisy Hamiltonian protocol
(`main.tex:1188-1192`): taking $\varepsilon_0 = \varepsilon / k$ and $\delta_0 = \delta / k$ with
$(\kappa')^2 \ge 2 \ln(1.25 k / \delta)$ yields $(\varepsilon, \delta)$-differential privacy across
$k$ distinct subset-average queries. -/
theorem nhpHonestMultiQuery_isDifferentiallyPrivate {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (S : Fin k → Finset (Fin n)) (S_hon : Finset (Fin n)) {θmin θmax ε δ κ' c β : ℝ}
    (hc : 1 < c) (hβ : 1 - 1 / c < β)
    (hS_hon : (n : ℝ) / c ≤ (S_hon.card : ℝ)) (hS : ∀ r, β * (n : ℝ) ≤ ((S r).card : ℝ))
    (hθ : θmin < θmax) (hε : 0 < ε) (hεk : ε / (k : ℝ) ≤ 1) (hδ : 0 < δ) (hκ' : 0 < κ')
    (hκ'2 : 2 * Real.log (1.25 * (k : ℝ) / δ) ≤ κ' ^ 2) :
    InformationTheory.IsDifferentiallyPrivate
      (fun D : Fin n → Set.Icc θmin θmax ↦
        Measure.pi fun r : Fin k ↦
          ProbabilityTheory.gaussianReal (subsetAvgQuery (S r) (fun i ↦ (D i).1))
            ⟨nhpHonestAggregateVar (θmax - θmin) (ε / (k : ℝ)) κ' c β (S r) S_hon,
              by unfold nhpHonestAggregateVar; positivity⟩)
      ε δ := by
  have hkr_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [show 1.25 * (k : ℝ) / δ = 1.25 / (δ / (k : ℝ)) by field_simp [hδ.ne', hkr_pos.ne']] at hκ'2
  have hcomp := composition_dp_const
    (M := fun (r : Fin k) (D : Fin n → Set.Icc θmin θmax) ↦ ProbabilityTheory.gaussianReal
      (subsetAvgQuery (S r) (fun i ↦ (D i).1))
      ⟨nhpHonestAggregateVar (θmax - θmin) (ε / (k : ℝ)) κ' c β (S r) S_hon,
        by unfold nhpHonestAggregateVar; positivity⟩)
    (fun _ _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _)
    (fun r ↦ nhpHonestFraction_isDifferentiallyPrivate hn hc hβ hS_hon (hS r) hθ
      (div_pos hε hkr_pos) hεk (div_pos hδ hkr_pos) hκ' hκ'2)
  rwa [mul_div_cancel₀ _ hkr_pos.ne', mul_div_cancel₀ _ hkr_pos.ne'] at hcomp

/-- Formal counterexample refuting the unguarded $\varepsilon / k > 1$ multi-query extension of
Theorem 9 Part 2 (`main.tex:1186-1193`): at $k = 1$, $n = 2$, $c = 2 > 1$, $\beta = 1 > 1 - 1/c$,
$S_0 = \{0, 1\}$, $S_{\mathrm{hon}} = \{0\}$, $[\theta_{\min}, \theta_{\max}] = [0, 2]$,
$\varepsilon = 16 > 1$, $\delta = 1/4 \in (0, 1)$, and $\kappa' = 2$, the single-query product
distribution violates $(16, 1/4)$-differential privacy. -/
theorem nhpHonestMultiQuery_not_isDifferentiallyPrivate_gt_one :
    let S : Fin 1 → Finset (Fin 2) := fun _ ↦ Finset.univ
    let S_hon : Finset (Fin 2) := {0}
    let M : (Fin 2 → Set.Icc (0 : ℝ) 2) → Measure (Fin 1 → ℝ) := fun D ↦
      Measure.pi fun r : Fin 1 ↦
        ProbabilityTheory.gaussianReal (subsetAvgQuery (S r) (fun i ↦ (D i).1))
          ⟨nhpHonestAggregateVar (2 - 0) (16 / (1 : ℝ)) 2 2 1 (S r) S_hon,
            by unfold nhpHonestAggregateVar; positivity⟩
    (0 : ℕ) < 2 ∧ (0 : ℕ) < 1 ∧ (1 : ℝ) < 2 ∧ 1 - 1 / (2 : ℝ) < (1 : ℝ) ∧
      ((2 : ℕ) : ℝ) / 2 ≤ (S_hon.card : ℝ) ∧
      (∀ r : Fin 1, (1 : ℝ) * ((2 : ℕ) : ℝ) ≤ ((S r).card : ℝ)) ∧
      (0 : ℝ) < 2 ∧ (0 : ℝ) < 16 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
      2 * Real.log (1.25 * (1 : ℝ) / (1 / 4 : ℝ)) < (2 : ℝ) ^ 2 ∧
      ¬ InformationTheory.IsDifferentiallyPrivate M 16 (1 / 4) := by
  intro S S_hon M
  have hsingle := nhpHonestFraction_not_isDifferentiallyPrivate_gt_one
  refine ⟨hsingle.1, Nat.zero_lt_one, hsingle.2.1, hsingle.2.2.1, hsingle.2.2.2.1,
    fun _ ↦ hsingle.2.2.2.2.1, hsingle.2.2.2.2.2.1, hsingle.2.2.2.2.2.2.1,
    hsingle.2.2.2.2.2.2.2.1, hsingle.2.2.2.2.2.2.2.2.1, hsingle.2.2.2.2.2.2.2.2.2.1,
    by simpa using hsingle.2.2.2.2.2.2.2.2.2.2.1, fun hDP ↦ ?_⟩
  have hmap := hDP.map (f := fun f : Fin 1 → ℝ ↦ f 0) (measurable_pi_apply 0)
  have heq : (fun D : Fin 2 → Set.Icc (0 : ℝ) 2 ↦ (M D).map (fun f : Fin 1 → ℝ ↦ f 0)) =
      fun D ↦ ProbabilityTheory.gaussianReal (subsetAvgQuery Finset.univ (fun i ↦ (D i).1))
        ⟨nhpHonestAggregateVar (2 - 0) 16 2 2 1 Finset.univ S_hon,
          by unfold nhpHonestAggregateVar; positivity⟩ := funext fun D ↦ by
    let μD : Fin 1 → Measure ℝ := fun r ↦ ProbabilityTheory.gaussianReal
      (subsetAvgQuery (S r) (fun i ↦ (D i).1))
      ⟨nhpHonestAggregateVar (2 - 0) (16 / (1 : ℝ)) 2 2 1 (S r) S_hon,
        by unfold nhpHonestAggregateVar; positivity⟩
    have hmp := @MeasureTheory.measurePreserving_eval (Fin 1) (fun _ ↦ ℝ) inferInstance
      inferInstance μD (fun _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _) 0
    simpa [M, S, div_one, μD] using hmp.map_eq
  rw [heq] at hmap
  exact hsingle.2.2.2.2.2.2.2.2.2.2.2.2 hmap

/-- Multi-query hypothesis-testing success bound for the honest-fraction noisy Hamiltonian protocol
(`main.tex:1196`): for neighboring parameter vectors $D, D' \in [\theta_{\min}, \theta_{\max}]^n$
with coordinate separation $|D_i - D'_i| \le d$ and effective privacy budget
$\varepsilon_0 d / \Delta \le 1$ (e.g., $\varepsilon_0 \le 1$ and $d \le \Delta$),
$p_{\mathrm{succ}} \le \frac{e^{k \varepsilon_0 d / \Delta} + k \delta_0}
{1 + e^{k \varepsilon_0 d / \Delta}}$. -/
theorem nhpHonestMultiQuery_succ_prob_le {n k : ℕ} (hn : 0 < n)
    (S : Fin k → Finset (Fin n)) (S_hon : Finset (Fin n)) {θmin θmax ε₀ δ₀ κ c β d : ℝ}
    (hc : 1 < c) (hβ : 1 - 1 / c < β)
    (hS_hon : (n : ℝ) / c ≤ (S_hon.card : ℝ)) (hS : ∀ r, β * (n : ℝ) ≤ ((S r).card : ℝ))
    (hθ : θmin < θmax) (hε₀ : 0 < ε₀) (hδ₀ : 0 < δ₀) (hκ : 0 < κ)
    (hκ2 : 2 * Real.log (1.25 / δ₀) ≤ κ ^ 2)
    (hd : 0 ≤ d) (hε_eff : ε₀ * d / (θmax - θmin) ≤ 1)
    {D D' : Fin n → Set.Icc θmin θmax}
    (hAdj_d : ∀ i, |(D i).1 - (D' i).1| ≤ d)
    (hAdj : InformationTheory.AdjacentDatasets D D')
    {A₀ : Set (Fin k → ℝ)} (hA₀ : MeasurableSet A₀) :
    hypothesisSuccProb
        (Measure.pi fun r : Fin k ↦
          ProbabilityTheory.gaussianReal (subsetAvgQuery (S r) (fun i ↦ (D i).1))
            ⟨nhpHonestAggregateVar (θmax - θmin) ε₀ κ c β (S r) S_hon,
              by unfold nhpHonestAggregateVar; positivity⟩)
        (Measure.pi fun r : Fin k ↦
          ProbabilityTheory.gaussianReal (subsetAvgQuery (S r) (fun i ↦ (D' i).1))
            ⟨nhpHonestAggregateVar (θmax - θmin) ε₀ κ c β (S r) S_hon,
              by unfold nhpHonestAggregateVar; positivity⟩) A₀ ≤
      (Real.exp ((k : ℝ) * ε₀ * d / (θmax - θmin)) + (k : ℝ) * δ₀) /
        (1 + Real.exp ((k : ℝ) * ε₀ * d / (θmax - θmin))) := by
  have hΔ : 0 < θmax - θmin := sub_pos.mpr hθ
  have hβ_pos : 0 < β := by have : 1 / c < 1 := (div_lt_one (by linarith)).mpr hc; linarith
  let M : Fin k → (Fin n → Set.Icc θmin θmax) → Measure ℝ := fun r E ↦
    ProbabilityTheory.gaussianReal (subsetAvgQuery (S r) (fun i ↦ (E i).1))
      ⟨nhpHonestAggregateVar (θmax - θmin) ε₀ κ c β (S r) S_hon,
        by unfold nhpHonestAggregateVar; positivity⟩
  have hProb : ∀ (r : Fin k) (E : Fin n → Set.Icc θmin θmax), IsProbabilityMeasure (M r E) :=
    fun _ _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have hInd : ∀ r : Fin k,
      InformationTheory.IsApproxIndistinguishable (ε₀ * d / (θmax - θmin)) δ₀ (M r D) (M r D') :=
    fun r ↦ by
    have hcard_pos : 0 < ((S r).card : ℝ) :=
      lt_of_lt_of_le (mul_pos hβ_pos (Nat.cast_pos.mpr hn)) (hS r)
    have hsens := abs_subsetAvgQuery_sub_le_coord (S r) hd (fun i _ ↦ hAdj_d i)
      (adj_subtype_val hAdj)
    rcases eq_or_lt_of_le hd with hd0 | hd_pos
    · have hsub0 : subsetAvgQuery (S r) (fun i ↦ (D i).1) =
          subsetAvgQuery (S r) (fun i ↦ (D' i).1) :=
        sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa [← hd0] using hsens))
      simpa [← hd0, M, hsub0] using
        (InformationTheory.isApproxIndistinguishable_refl (M r D') le_rfl le_rfl).mono le_rfl hδ₀.le
    · have hv_nn : 0 ≤ nhpHonestAggregateVar (θmax - θmin) ε₀ κ c β (S r) S_hon := by
        unfold nhpHonestAggregateVar; positivity
      set σ_eff : ℝ := Real.sqrt (nhpHonestAggregateVar (θmax - θmin) ε₀ κ c β (S r) S_hon)
      have hσ_sq : (⟨σ_eff ^ 2, sq_nonneg σ_eff⟩ : ℝ≥0) =
          ⟨nhpHonestAggregateVar (θmax - θmin) ε₀ κ c β (S r) S_hon, hv_nn⟩ := by
        ext; exact Real.sq_sqrt hv_nn
      have hσ_ge : κ * (d / ((S r).card : ℝ)) / (ε₀ * d / (θmax - θmin)) ≤ σ_eff := by
        rw [show κ * (d / ((S r).card : ℝ)) / (ε₀ * d / (θmax - θmin)) =
            κ * ((θmax - θmin) / ((S r).card : ℝ)) / ε₀ by
          field_simp [hd_pos.ne', hΔ.ne', hε₀.ne', hcard_pos.ne']]
        exact Real.le_sqrt_of_sq_le
          (nhpHonestAggregateVar_ge (θmax - θmin) ε₀ κ hc hβ hn hS_hon (hS r))
      simpa [M, hσ_sq] using InformationTheory.isApproxIndistinguishable_gaussianReal hsens
        (div_pos hd_pos hcard_pos) (div_pos (mul_pos hε₀ hd_pos) hΔ) hε_eff hδ₀ hκ hκ2 hσ_ge
  have hComp := InformationTheory.IsApproxIndistinguishable.pi_of_isProbabilityMeasure
    (fun r ↦ hProb r D) (fun r ↦ hProb r D') hInd
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hComp
  rw [show (k : ℝ) * (ε₀ * d / (θmax - θmin)) = (k : ℝ) * ε₀ * d / (θmax - θmin) by ring] at hComp
  exact dp_hypothesis_succ_prob_le hComp hA₀

end HonestFractionNHP

end Papers.arxiv_2607_06521
