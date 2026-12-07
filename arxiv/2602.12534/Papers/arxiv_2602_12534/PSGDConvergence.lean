module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v1), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.PerturbedNLLCloseness
public import Papers.arxiv_2602_12534.WarmStartConcentration
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import PaperLib.Statistics.Bayesian.MeanSquareError

import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Analysis of Projected SGD with Biased Gradients and Majority-Ball Boosting

Formalization of Section E.2.5 (`\label{subsubsec:psgdAnalysis}`, `main.tex` L2528–2802) of
*Linear Regression with Unknown Truncation Beyond Gaussian Features* (`arXiv:2602.12534v2`), under
standard Lean axioms:

1. **Algorithm 5 (`alg:psgd`, `main.tex` L2531–2557)**: `psgdStepSize`, `psgdIterates`,
   `psgdPreAvg`, `psgdPostAvg`, and stochastic-sampler wrappers `psgdOracleIterates`,
   `psgdOraclePreAvg`, `psgdOraclePostAvg` on canonical `Optimization.metricProj`.
2. **Lemma 3.15 (`lem:psgdConvergence`, `main.tex` L2560–2588) & sharpness counterexample**:
   `psgdConvergence_preAvg`, `psgdConvergence_postAvg_of_grad_bound`,
   `psgdConvergence_oracle_preAvg`, `psgdConvergence_oracle_postAvg`, and
   `counterexample_psgdConvergence_postAvg_iterates_only`.
3. **Quadratic growth & Corollary 3.16 (`cor:psgdBounds`, `main.tex` L2590–2713)**:
   `strongConvexOn_quadratic_growth`, `cor_psgdBounds_preAvg`, `cor_psgdBounds_postAvg`, and
   `measureReal_psgdOracle_stepTime_union_bound`.
4. **Majority-ball boosting & Corollary 3.17 (`cor:psgdHighProbability`, `main.tex` L2714–2765)**:
   `majorityBallSelect`, `norm_majorityBallSelect_sub_le`,
   `measureReal_majorityBallSelect_le_ge_one_sub_half`, `cor_psgdHighProbability_preAvg`, and
   `cor_psgdHighProbability_postAvg`.

## Formalization notes

- `lem:psgdConvergence` (`main.tex` L2566–2586): writes $\nabla \widetilde{\mathcal{L}}_S(w^{(t)})$
  for $\nabla f(w^{(t-1)})$ (`g^{(t)}` is queried at $w^{(t-1)}$), and states the bound for the
  post-update average $\frac{1}{T}\sum_{t=1}^T w^{(t)}$ while assuming moment/bias bounds only at
  $t \in [T]$ (leaving $w^{(T)}$ unqueried); see
  `counterexample_psgdConvergence_postAvg_iterates_only`, `psgdConvergence_preAvg`, and
  `psgdConvergence_oracle_postAvg`.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open PaperLib.Optimization.FirstOrder
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2602_12534

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Section 1: Algorithm 5 (`alg:psgd`) — step sizes, iterates, and averages -/

section PSGDAlgorithm
variable {d : ℕ}

/-- Step size $\eta_{t+1} = \frac{1}{\kappa (t + 1)}$ at $0$-indexed iteration $t$ (`alg:psgd`). -/
def psgdStepSize (κ : ℝ) (t : ℕ) : ℝ := 1 / (κ * ((t + 1 : ℕ) : ℝ))

theorem psgdStepSize_pos {κ : ℝ} (hκ : 0 < κ) (t : ℕ) : 0 < psgdStepSize κ t := by
  unfold psgdStepSize; positivity

/-- Projected SGD iterate sequence (`alg:psgd`, `main.tex` L2550–2554) via
`Optimization.metricProj`. -/
def psgdIterates (P_set : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (w0 : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w0
  | t + 1 => Optimization.metricProj P_set (psgdIterates P_set κ w0 g t - psgdStepSize κ t • g t)

@[simp]
theorem psgdIterates_zero (P_set : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (w0 : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    psgdIterates P_set κ w0 g 0 = w0 := rfl

@[simp]
theorem psgdIterates_succ (P_set : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (w0 : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    psgdIterates P_set κ w0 g (t + 1) =
      Optimization.metricProj P_set (psgdIterates P_set κ w0 g t - psgdStepSize κ t • g t) := rfl

/-- All PSGD iterates remain in `P_set` when `P_set` is closed and convex and `w0 ∈ P_set`. -/
theorem psgdIterates_mem {P_set : Set (EuclideanSpace ℝ (Fin d))} (hclosed : IsClosed P_set)
    (hconv : Convex ℝ P_set) (κ : ℝ) {w0 : EuclideanSpace ℝ (Fin d)} (hw0 : w0 ∈ P_set)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : psgdIterates P_set κ w0 g t ∈ P_set := by
  cases t with
  | zero => exact hw0
  | succ _ => exact Optimization.metricProj_mem ⟨w0, hw0⟩ hclosed hconv _

theorem measurable_psgdIterates {Ω : Type*} [MeasurableSpace Ω]
    (P_set : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ) (w0 : EuclideanSpace ℝ (Fin d))
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {t : ℕ} (hg : ∀ s < t, Measurable (g s)) :
    Measurable (fun ω ↦ psgdIterates P_set κ w0 (fun s ↦ g s ω) t) := by
  induction t with
  | zero => exact measurable_const
  | succ s ih =>
    exact (Optimization.continuous_metricProj P_set).measurable.comp
      ((ih fun u hu ↦ hg u (Nat.lt_succ_of_lt hu)).sub
        ((hg s (Nat.lt_succ_self s)).const_smul (psgdStepSize κ s)))

/-- Pre-update (queried-point) PSGD average $\frac{1}{T}\sum_{t=0}^{T-1} w^{(t)}$. -/
def psgdPreAvg (P_set : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ) (w0 : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, psgdIterates P_set κ w0 g t

/-- Post-update PSGD average $\frac{1}{T}\sum_{t=1}^T w^{(t)}$ (`alg:psgd`, `main.tex` L2555). -/
def psgdPostAvg (P_set : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ) (w0 : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, psgdIterates P_set κ w0 g (t + 1)

private lemma uniform_avg_mem {P_set : Set (Euc d)} (hconv : Convex ℝ P_set) {T : ℕ} (hT : 1 ≤ T)
    {v : ℕ → Euc d} (hv : ∀ t ∈ Finset.range T, v t ∈ P_set) :
    (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, v t ∈ P_set := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [Finset.smul_sum]
  exact hconv.sum_mem (fun _ _ ↦ by positivity) (by simp [mul_inv_cancel₀ hT_pos.ne']) hv

private lemma convexOn_map_uniform_avg_le {P_set : Set (Euc d)} {f : Euc d → ℝ}
    (hf : ConvexOn ℝ P_set f) {T : ℕ} (hT : 1 ≤ T) {v : ℕ → Euc d}
    (hv : ∀ t ∈ Finset.range T, v t ∈ P_set) :
    f ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, v t) ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (v t) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [Finset.smul_sum]
  exact (hf.map_sum_le (w := fun _ ↦ (T : ℝ)⁻¹) (fun _ _ ↦ by positivity)
    (by simp [mul_inv_cancel₀ hT_pos.ne']) hv).trans_eq (by simp [Finset.mul_sum])

theorem psgdPreAvg_mem {P_set : Set (EuclideanSpace ℝ (Fin d))} (hclosed : IsClosed P_set)
    (hconv : Convex ℝ P_set) (κ : ℝ) {w0 : EuclideanSpace ℝ (Fin d)} (hw0 : w0 ∈ P_set)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {T : ℕ} (hT : 1 ≤ T) :
    psgdPreAvg P_set κ w0 g T ∈ P_set :=
  uniform_avg_mem hconv hT fun t _ ↦ psgdIterates_mem hclosed hconv κ hw0 g t

theorem psgdPostAvg_mem {P_set : Set (EuclideanSpace ℝ (Fin d))} (hclosed : IsClosed P_set)
    (hconv : Convex ℝ P_set) (κ : ℝ) {w0 : EuclideanSpace ℝ (Fin d)} (hw0 : w0 ∈ P_set)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {T : ℕ} (hT : 1 ≤ T) :
    psgdPostAvg P_set κ w0 g T ∈ P_set :=
  uniform_avg_mem hconv hT fun t _ ↦ psgdIterates_mem hclosed hconv κ hw0 g (t + 1)

/-- Stochastic-sampler PSGD iterates driven by draws $\xi_0, \dots, \xi_{T-1}$ and gradient
sampler $G(w, \xi)$ (`alg:psgd`, `main.tex` L2552–2553). -/
def psgdOracleIterates {Ξ : Type*} {T : ℕ} (P_set : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (w0 : EuclideanSpace ℝ (Fin d)) (G : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : Fin T → Ξ) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w0
  | t + 1 =>
    let wt := psgdOracleIterates P_set κ w0 G ξ t
    let gt := if ht : t < T then G wt (ξ ⟨t, ht⟩) else 0
    Optimization.metricProj P_set (wt - psgdStepSize κ t • gt)

theorem psgdOracleIterates_eq_psgdIterates {Ξ : Type*} {T : ℕ}
    (P_set : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ) (w0 : EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)) (ξ : Fin T → Ξ) (t : ℕ) :
    psgdOracleIterates P_set κ w0 G ξ t =
      psgdIterates P_set κ w0 (fun s ↦ if hs : s < T then
        G (psgdOracleIterates P_set κ w0 G ξ s) (ξ ⟨s, hs⟩) else 0) t := by
  induction t with
  | zero => rfl
  | succ s ih => simp [psgdOracleIterates, psgdIterates_succ, ← ih]

/-- Pre-update iterate average for `psgdOracleIterates`. -/
def psgdOraclePreAvg {Ξ : Type*} {T : ℕ} (P_set : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (w0 : EuclideanSpace ℝ (Fin d)) (G : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : Fin T → Ξ) : EuclideanSpace ℝ (Fin d) :=
  (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, psgdOracleIterates P_set κ w0 G ξ t

/-- Post-update iterate average for `psgdOracleIterates` (`alg:psgd`, `main.tex` L2555). -/
def psgdOraclePostAvg {Ξ : Type*} {T : ℕ} (P_set : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (w0 : EuclideanSpace ℝ (Fin d)) (G : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : Fin T → Ξ) : EuclideanSpace ℝ (Fin d) :=
  (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, psgdOracleIterates P_set κ w0 G ξ (t + 1)

theorem psgdOracleIterates_mem {Ξ : Type*} {T : ℕ} {P_set : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : IsClosed P_set) (hconv : Convex ℝ P_set) (κ : ℝ) {w0 : EuclideanSpace ℝ (Fin d)}
    (hw0 : w0 ∈ P_set) (G : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : Fin T → Ξ) (t : ℕ) : psgdOracleIterates P_set κ w0 G ξ t ∈ P_set := by
  rw [psgdOracleIterates_eq_psgdIterates]; exact psgdIterates_mem hclosed hconv κ hw0 _ t

theorem psgdOraclePreAvg_mem {Ξ : Type*} {T : ℕ} {P_set : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : IsClosed P_set) (hconv : Convex ℝ P_set) (κ : ℝ) {w0 : EuclideanSpace ℝ (Fin d)}
    (hw0 : w0 ∈ P_set) (G : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : Fin T → Ξ) (hT : 1 ≤ T) : psgdOraclePreAvg P_set κ w0 G ξ ∈ P_set :=
  uniform_avg_mem hconv hT fun t _ ↦ psgdOracleIterates_mem hclosed hconv κ hw0 G ξ t

theorem psgdOraclePostAvg_mem {Ξ : Type*} {T : ℕ} {P_set : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : IsClosed P_set) (hconv : Convex ℝ P_set) (κ : ℝ) {w0 : EuclideanSpace ℝ (Fin d)}
    (hw0 : w0 ∈ P_set) (G : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : Fin T → Ξ) (hT : 1 ≤ T) : psgdOraclePostAvg P_set κ w0 G ξ ∈ P_set :=
  uniform_avg_mem hconv hT fun t _ ↦ psgdOracleIterates_mem hclosed hconv κ hw0 G ξ (t + 1)

theorem measurable_psgdOracleIterates {Ξ : Type*} [MeasurableSpace Ξ] {T : ℕ}
    (P_set : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ) (w0 : EuclideanSpace ℝ (Fin d))
    {G : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hG : Measurable (Function.uncurry G)) (t : ℕ) :
    Measurable (fun ξ : Fin T → Ξ ↦ psgdOracleIterates P_set κ w0 G ξ t) := by
  induction t with
  | zero => exact measurable_const
  | succ s ih =>
    simp only [psgdOracleIterates]
    refine (Optimization.continuous_metricProj P_set).measurable.comp (ih.sub ?_)
    by_cases hs : s < T
    · simp only [dite_eq_left hs]
      exact (hG.comp (ih.prodMk (measurable_pi_apply ⟨s, hs⟩))).const_smul (psgdStepSize κ s)
    · simp only [dite_eq_right hs]; exact measurable_const

theorem measurable_psgdOraclePreAvg {Ξ : Type*} [MeasurableSpace Ξ] {T : ℕ}
    (P_set : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ) (w0 : EuclideanSpace ℝ (Fin d))
    {G : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hG : Measurable (Function.uncurry G)) :
    Measurable (fun ξ : Fin T → Ξ ↦ psgdOraclePreAvg P_set κ w0 G ξ) :=
  (Finset.measurable_sum (Finset.range T) fun t _ ↦
    measurable_psgdOracleIterates P_set κ w0 hG t).const_smul (T : ℝ)⁻¹

theorem measurable_psgdOraclePostAvg {Ξ : Type*} [MeasurableSpace Ξ] {T : ℕ}
    (P_set : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ) (w0 : EuclideanSpace ℝ (Fin d))
    {G : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hG : Measurable (Function.uncurry G)) :
    Measurable (fun ξ : Fin T → Ξ ↦ psgdOraclePostAvg P_set κ w0 G ξ) :=
  (Finset.measurable_sum (Finset.range T) fun t _ ↦
    measurable_psgdOracleIterates P_set κ w0 hG (t + 1)).const_smul (T : ℝ)⁻¹

end PSGDAlgorithm

/-! ### Section 2: Lemma 3.15 (`lem:psgdConvergence`) and sharpness counterexample -/

section PSGDConvergence

/-- Elementary harmonic bound $\sum_{t=0}^{T-1} \frac{1}{t + 1} \le 1 + \log T$ for $T \ge 1$. -/
theorem sum_inv_succ_le_one_add_log {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.range T, (1 : ℝ) / ((t + 1 : ℕ) : ℝ) ≤ 1 + Real.log (T : ℝ) := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hexp := Real.add_one_le_exp (Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)))
    rw [Real.exp_log (div_pos hk_pos hk1_pos), Real.log_div hk_pos.ne' hk1_pos.ne'] at hexp
    have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [hk1_pos.ne']; ring
    linarith

private lemma isCompact_of_closed_diam {d : ℕ} {P_set : Set (Euc d)} (hclosed : IsClosed P_set)
    {w0 : Euc d} (hw0 : w0 ∈ P_set) {D : ℝ} (hdiam : ∀ x ∈ P_set, ∀ y ∈ P_set, ‖x - y‖ ≤ D) :
    IsCompact P_set :=
  (isCompact_closedBall w0 D).of_isClosed_subset hclosed fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hdiam x hx w0 hw0

private lemma integrable_comp_mem_compact {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {d : ℕ} {P_set : Set (Euc d)} (hclosed : IsClosed P_set)
    {wMin : Euc d} (hwMin : wMin ∈ P_set) {D : ℝ}
    (hdiam : ∀ x ∈ P_set, ∀ y ∈ P_set, ‖x - y‖ ≤ D) {f : Euc d → ℝ} (hf_cont : Continuous f)
    {W : Ω → Euc d} (hW_meas : Measurable W) (hW_mem : ∀ ω, W ω ∈ P_set) :
    Integrable (fun ω ↦ f (W ω)) P := by
  obtain ⟨C, hC⟩ := (isCompact_of_closed_diam hclosed hwMin hdiam).bddAbove_image
    (continuous_abs.comp hf_cont).continuousOn
  exact (integrable_const C).mono' (hf_cont.measurable.comp hW_meas).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ⟨W ω, hW_mem ω, rfl⟩)

private lemma one_sub_le_measureReal_of_compl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Set Ω} {p : ℝ} (hcov : Set.univ ⊆ B ∪ A)
    (hB : P.real B ≤ p) : 1 - p ≤ P.real A := by
  have h := (measureReal_mono hcov (measure_ne_top P _)).trans (measureReal_union_le B A)
  rw [probReal_univ] at h; linarith

private lemma psgd_one_step_pointwise {d : ℕ} {P_set : Set (Euc d)} {κ : ℝ} (hκ : 0 < κ)
    {f : Euc d → ℝ} {gradf : Euc d → Euc d} (hsc : StrongConvexOn P_set κ f)
    (hconv : Convex ℝ P_set) (hgrad : ∀ w ∈ P_set, HasGradientAt f (gradf w) w)
    {wMin wt gt : Euc d} (hwMin : wMin ∈ P_set) (hwt : wt ∈ P_set) (t : ℕ) :
    f wt - f wMin ≤ (κ * (t : ℝ) / 2) * ‖wt - wMin‖ ^ 2 -
      (κ * ((t + 1 : ℕ) : ℝ) / 2) *
        ‖Optimization.metricProj P_set (wt - psgdStepSize κ t • gt) - wMin‖ ^ 2 +
      ⟪gradf wt - gt, wt - wMin⟫_ℝ + (1 / (2 * κ * ((t + 1 : ℕ) : ℝ))) * ‖gt‖ ^ 2 := by
  set η := psgdStepSize κ t; have hη : 0 < η := psgdStepSize_pos hκ t
  set wt1 := Optimization.metricProj P_set (wt - η • gt)
  have hproj : ‖wt1 - wMin‖ ≤ ‖(wt - wMin) - η • gt‖ := by
    have hlip := (Optimization.lipschitzWith_one_metricProj P_set).dist_le_mul (wt - η • gt) wMin
    rwa [NNReal.coe_one, one_mul, Optimization.metricProj_eq_self hwMin, dist_eq_norm,
      dist_eq_norm, show wt - η • gt - wMin = (wt - wMin) - η • gt by abel] at hlip
  have hsq : ‖wt1 - wMin‖ ^ 2 ≤
      ‖wt - wMin‖ ^ 2 - 2 * η * ⟪gt, wt - wMin⟫_ℝ + η ^ 2 * ‖gt‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hproj 2
    have h2 : ‖(wt - wMin) - η • gt‖ ^ 2 =
        ‖wt - wMin‖ ^ 2 - 2 * η * ⟪gt, wt - wMin⟫_ℝ + η ^ 2 * ‖gt‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη.le, mul_pow,
        real_inner_smul_right, real_inner_comm (wt - wMin) gt]; ring
    linarith
  have hdiv : ⟪gt, wt - wMin⟫_ℝ ≤
      (κ * ((t + 1 : ℕ) : ℝ) / 2) * (‖wt - wMin‖ ^ 2 - ‖wt1 - wMin‖ ^ 2) +
        (1 / (2 * κ * ((t + 1 : ℕ) : ℝ))) * ‖gt‖ ^ 2 := by
    have ht1 : ((t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : 2 * η * ⟪gt, wt - wMin⟫_ℝ ≤ (‖wt - wMin‖ ^ 2 - ‖wt1 - wMin‖ ^ 2) +
        η ^ 2 * ‖gt‖ ^ 2) (by positivity : 0 ≤ κ * ((t + 1 : ℕ) : ℝ) / 2)
    have hlhs : (κ * ((t + 1 : ℕ) : ℝ) / 2) * (2 * η * ⟪gt, wt - wMin⟫_ℝ) = ⟪gt, wt - wMin⟫_ℝ := by
      dsimp [η, psgdStepSize]; field_simp [hκ.ne', ht1]
    have hrhs : (κ * ((t + 1 : ℕ) : ℝ) / 2) * ((‖wt - wMin‖ ^ 2 - ‖wt1 - wMin‖ ^ 2) +
        η ^ 2 * ‖gt‖ ^ 2) = (κ * ((t + 1 : ℕ) : ℝ) / 2) * (‖wt - wMin‖ ^ 2 - ‖wt1 - wMin‖ ^ 2) +
        (1 / (2 * κ * ((t + 1 : ℕ) : ℝ))) * ‖gt‖ ^ 2 := by
      dsimp [η, psgdStepSize]; field_simp [hκ.ne', ht1]
    rwa [hlhs, hrhs] at hmul
  have htan := (strongConvexOn_iff_tangent_le_of_hasGradientAt hconv hgrad).mp hsc wt hwt wMin hwMin
  rw [show wMin - wt = -(wt - wMin) by abel, inner_neg_right, norm_neg] at htan
  have hsplit : ⟪gradf wt, wt - wMin⟫_ℝ = ⟪gt, wt - wMin⟫_ℝ + ⟪gradf wt - gt, wt - wMin⟫_ℝ := by
    rw [inner_sub_left]; ring
  push_cast at hdiv ⊢; linarith

private lemma psgd_telescoping_core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {P_set : Set (Euc d)} (hclosed : IsClosed P_set)
    (hconv : Convex ℝ P_set) {D_diam κ μ_g β_g : ℝ}
    (hdiam : ∀ x ∈ P_set, ∀ y ∈ P_set, ‖x - y‖ ≤ D_diam) (hκ : 0 < κ)
    {f : Euc d → ℝ} {gradf : Euc d → Euc d} (hsc : StrongConvexOn P_set κ f)
    (hgrad : ∀ w, HasGradientAt f (gradf w) w) {w0 wMin : Euc d} (hw0 : w0 ∈ P_set)
    (hwMin : wMin ∈ P_set) {g : ℕ → Ω → Euc d} {T : ℕ} (hT : 1 ≤ T)
    (hg_meas : ∀ t < T, Measurable (g t))
    (hg_sq : ∀ t < T, Integrable (fun ω ↦ ‖g t ω‖ ^ 2) P ∧ ∫ ω, ‖g t ω‖ ^ 2 ∂P ≤ μ_g ^ 2)
    (hg_bias : ∀ t < T, Integrable (fun ω ↦ ⟪gradf
      (psgdIterates P_set κ w0 (fun s ↦ g s ω) t) - g t ω,
      psgdIterates P_set κ w0 (fun s ↦ g s ω) t - wMin⟫_ℝ) P ∧
      ∫ ω, ⟪gradf (psgdIterates P_set κ w0 (fun s ↦ g s ω) t) - g t ω,
        psgdIterates P_set κ w0 (fun s ↦ g s ω) t - wMin⟫_ℝ ∂P ≤ β_g * D_diam) :
    (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T,
        ∫ ω, f (psgdIterates P_set κ w0 (fun s ↦ g s ω) t) ∂P) - f wMin ≤
      (μ_g ^ 2 / (2 * κ * (T : ℝ))) * (1 + Real.log (T : ℝ)) + β_g * D_diam := by
  set W : ℕ → Ω → Euc d := fun t ω ↦ psgdIterates P_set κ w0 (fun s ↦ g s ω) t
  have hW_mem : ∀ t ω, W t ω ∈ P_set := fun t ω ↦ psgdIterates_mem hclosed hconv κ hw0 _ t
  have hW_meas : ∀ t ≤ T, Measurable (W t) := fun t ht ↦
    measurable_psgdIterates P_set κ w0 fun s hs ↦ hg_meas s (lt_of_lt_of_le hs ht)
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun w ↦ (hgrad w).continuousAt
  have hfW_int : ∀ t ≤ T, Integrable (fun ω ↦ f (W t ω)) P := fun t ht ↦
    integrable_comp_mem_compact hclosed hwMin hdiam hf_cont (hW_meas t ht) (hW_mem t)
  have hdist_int : ∀ t ≤ T, Integrable (fun ω ↦ ‖W t ω - wMin‖ ^ 2) P := fun t ht ↦
    (integrable_const (D_diam ^ 2)).mono'
      (((hW_meas t ht).sub measurable_const).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hdiam _ (hW_mem t ω) _ hwMin) 2)
  set A : ℕ → ℝ := fun t ↦ ∫ ω, ‖W t ω - wMin‖ ^ 2 ∂P
  have hstep : ∀ t ∈ Finset.range T, (∫ ω, f (W t ω) ∂P) - f wMin ≤
      (κ * (t : ℝ) / 2) * A t - (κ * ((t + 1 : ℕ) : ℝ) / 2) * A (t + 1) +
        β_g * D_diam + (μ_g ^ 2 / (2 * κ)) * (1 / ((t + 1 : ℕ) : ℝ)) := by
    intro t ht_mem; have ht : t < T := Finset.mem_range.mp ht_mem
    have h1 := (hdist_int t ht.le).const_mul (κ * (t : ℝ) / 2)
    have h2 := (hdist_int (t + 1) ht).const_mul (κ * ((t + 1 : ℕ) : ℝ) / 2)
    have h3 := (hg_bias t ht).1
    have h4 := (hg_sq t ht).1.const_mul (1 / (2 * κ * ((t + 1 : ℕ) : ℝ)))
    have hint12 : Integrable (fun ω ↦ (κ * (t : ℝ) / 2) * ‖W t ω - wMin‖ ^ 2 -
        (κ * ((t + 1 : ℕ) : ℝ) / 2) * ‖W (t + 1) ω - wMin‖ ^ 2) P := h1.sub h2
    have h3' : Integrable (fun ω ↦ ⟪gradf (W t ω) - g t ω, W t ω - wMin⟫_ℝ) P := h3
    have hint123 : Integrable (fun ω ↦ ((κ * (t : ℝ) / 2) * ‖W t ω - wMin‖ ^ 2 -
        (κ * ((t + 1 : ℕ) : ℝ) / 2) * ‖W (t + 1) ω - wMin‖ ^ 2) +
        ⟪gradf (W t ω) - g t ω, W t ω - wMin⟫_ℝ) P := hint12.add h3'
    have hmono := integral_mono ((hfW_int t ht.le).sub (integrable_const (f wMin)))
      (hint123.add h4) fun ω ↦
        psgd_one_step_pointwise hκ hsc hconv (fun w _ ↦ hgrad w) hwMin (hW_mem t ω) t
    change ∫ ω, (f (W t ω) - f wMin) ∂P ≤ ∫ ω, (((κ * (t : ℝ) / 2 * ‖W t ω - wMin‖ ^ 2 -
      κ * ((t + 1 : ℕ) : ℝ) / 2 * ‖W (t + 1) ω - wMin‖ ^ 2) +
      ⟪gradf (W t ω) - g t ω, W t ω - wMin⟫_ℝ) +
      1 / (2 * κ * ((t + 1 : ℕ) : ℝ)) * ‖g t ω‖ ^ 2) ∂P at hmono
    rw [integral_sub (hfW_int t ht.le) (integrable_const _), integral_const, probReal_univ,
      one_smul, integral_add hint123 h4, integral_add hint12 h3',
      integral_sub h1 h2, integral_const_mul, integral_const_mul, integral_const_mul] at hmono
    have hsq_le := mul_le_mul_of_nonneg_left (hg_sq t ht).2
      (by positivity : 0 ≤ 1 / (2 * κ * ((t + 1 : ℕ) : ℝ)))
    have hrew : (1 / (2 * κ * ((t + 1 : ℕ) : ℝ))) * μ_g ^ 2 =
        (μ_g ^ 2 / (2 * κ)) * (1 / ((t + 1 : ℕ) : ℝ)) := by ring
    dsimp [A]; linarith [(hg_bias t ht).2]
  have hsum := Finset.sum_le_sum hstep
  have htel : ∑ t ∈ Finset.range T, ((κ * (t : ℝ) / 2) * A t -
      (κ * ((t + 1 : ℕ) : ℝ) / 2) * A (t + 1)) = -(κ * (T : ℝ) / 2) * A T := by
    have h := Finset.sum_range_sub (fun t : ℕ ↦ (κ * (t : ℝ) / 2) * A t) T
    simp only [Nat.cast_zero, mul_zero, zero_div, zero_mul, sub_zero] at h
    linarith [show ∑ t ∈ Finset.range T, ((κ * (t : ℝ) / 2) * A t -
      (κ * ((t + 1 : ℕ) : ℝ) / 2) * A (t + 1)) = -(∑ t ∈ Finset.range T,
        ((κ * ((t + 1 : ℕ) : ℝ) / 2) * A (t + 1) - (κ * (t : ℝ) / 2) * A t)) by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hAT_nn : 0 ≤ (κ * (T : ℝ) / 2) * A T :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hharm := mul_le_mul_of_nonneg_left (sum_inv_succ_le_one_add_log hT)
    (by positivity : 0 ≤ μ_g ^ 2 / (2 * κ))
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, htel, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left (by linarith :
    (∑ t ∈ Finset.range T, ∫ ω, f (W t ω) ∂P) - (T : ℝ) * f wMin ≤
      (μ_g ^ 2 / (2 * κ)) * (1 + Real.log (T : ℝ)) + (T : ℝ) * (β_g * D_diam))
    (inv_nonneg.mpr hT_pos.le)
  refine (le_of_eq ?_).trans (hmul.trans_eq ?_)
  · dsimp [W]; field_simp [hT_pos.ne']
  · field_simp [hT_pos.ne']

private lemma psgd_preAvg_le_of_preSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {P_set : Set (Euc d)} (hclosed : IsClosed P_set)
    (hconv : Convex ℝ P_set) {D_diam κ B : ℝ}
    (hdiam : ∀ x ∈ P_set, ∀ y ∈ P_set, ‖x - y‖ ≤ D_diam) {f : Euc d → ℝ} {gradf : Euc d → Euc d}
    (hf_conv : ConvexOn ℝ univ f) (hgrad : ∀ w, HasGradientAt f (gradf w) w)
    {w0 wMin : Euc d} (hw0 : w0 ∈ P_set) (hwMin : wMin ∈ P_set) {g : ℕ → Ω → Euc d} {T : ℕ}
    (hT : 1 ≤ T) (hg_meas : ∀ t < T, Measurable (g t))
    (hpre : (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T,
      ∫ ω, f (psgdIterates P_set κ w0 (fun s ↦ g s ω) t) ∂P) - f wMin ≤ B) :
    (∫ ω, f (psgdPreAvg P_set κ w0 (fun s ↦ g s ω) T) ∂P) - f wMin ≤ B := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun w ↦ (hgrad w).continuousAt
  have hpre_meas : Measurable (fun ω ↦ psgdPreAvg P_set κ w0 (fun s ↦ g s ω) T) :=
    (Finset.measurable_sum (Finset.range T) fun t ht ↦ measurable_psgdIterates P_set κ w0
      fun s hs ↦ hg_meas s (lt_trans hs (Finset.mem_range.mp ht))).const_smul (T : ℝ)⁻¹
  have hfW_int : ∀ t ∈ Finset.range T,
      Integrable (fun ω ↦ f (psgdIterates P_set κ w0 (fun s ↦ g s ω) t)) P := fun t ht ↦
    integrable_comp_mem_compact hclosed hwMin hdiam hf_cont (measurable_psgdIterates P_set κ w0
      fun s hs ↦ hg_meas s (lt_trans hs (Finset.mem_range.mp ht)))
      (fun ω ↦ psgdIterates_mem hclosed hconv κ hw0 _ t)
  have hjensen : ∫ ω, f (psgdPreAvg P_set κ w0 (fun s ↦ g s ω) T) ∂P ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, f (psgdIterates P_set κ w0 (fun s ↦ g s ω) t) ∂P :=
    (integral_mono (integrable_comp_mem_compact hclosed hwMin hdiam hf_cont hpre_meas
        fun ω ↦ psgdPreAvg_mem hclosed hconv κ hw0 _ hT)
      ((integrable_finsetSum _ hfW_int).const_mul (T : ℝ)⁻¹)
      fun ω ↦ convexOn_map_uniform_avg_le (hf_conv.subset (subset_univ _) hconv) hT
        fun t _ ↦ psgdIterates_mem hclosed hconv κ hw0 _ t).trans_eq
      (by rw [integral_const_mul, integral_finsetSum _ hfW_int])
  linarith

private lemma psgd_postAvg_le_of_preSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {P_set : Set (Euc d)} (hclosed : IsClosed P_set)
    (hconv : Convex ℝ P_set) {D_diam κ G_max B : ℝ}
    (hdiam : ∀ x ∈ P_set, ∀ y ∈ P_set, ‖x - y‖ ≤ D_diam) {f : Euc d → ℝ} {gradf : Euc d → Euc d}
    (hf_conv : ConvexOn ℝ univ f) (hgrad : ∀ w, HasGradientAt f (gradf w) w)
    (hgrad_bdd : ∀ w ∈ P_set, ‖gradf w‖ ≤ G_max) {w0 wMin : Euc d} (hw0 : w0 ∈ P_set)
    (hwMin : wMin ∈ P_set) {g : ℕ → Ω → Euc d} {T : ℕ} (hT : 1 ≤ T)
    (hg_meas : ∀ t < T, Measurable (g t))
    (hpre : (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T,
      ∫ ω, f (psgdIterates P_set κ w0 (fun s ↦ g s ω) t) ∂P) - f wMin ≤ B) :
    (∫ ω, f (psgdPostAvg P_set κ w0 (fun s ↦ g s ω) T) ∂P) - f wMin ≤
      B + (G_max * D_diam) / (T : ℝ) := by
  set W : ℕ → Ω → Euc d := fun t ω ↦ psgdIterates P_set κ w0 (fun s ↦ g s ω) t
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun w ↦ (hgrad w).continuousAt
  have hW_int : ∀ t ≤ T, Integrable (fun ω ↦ f (W t ω)) P := fun t ht ↦
    integrable_comp_mem_compact hclosed hwMin hdiam hf_cont
      (measurable_psgdIterates P_set κ w0 fun s hs ↦ hg_meas s (lt_of_lt_of_le hs ht))
      (fun ω ↦ psgdIterates_mem hclosed hconv κ hw0 _ t)
  have hpost_meas : Measurable (fun ω ↦ psgdPostAvg P_set κ w0 (fun s ↦ g s ω) T) :=
    (Finset.measurable_sum (Finset.range T) fun t ht ↦ measurable_psgdIterates P_set κ w0
      fun s hs ↦ hg_meas s (lt_of_lt_of_le hs (Finset.mem_range.mp ht))).const_smul (T : ℝ)⁻¹
  have hpt_shift : ∀ ω, (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T, f (W (t + 1) ω)) ≤
      (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T, f (W t ω)) + (G_max * D_diam) / (T : ℝ) := fun ω ↦ by
    have hdiff := Finset.sum_range_sub (fun t ↦ f (W t ω)) T; rw [Finset.sum_sub_distrib] at hdiff
    have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun z _ ↦ hgrad z)).mp hf_conv (W T ω) (mem_univ _) w0 (mem_univ _)
    have hWT : W T ω ∈ P_set := psgdIterates_mem hclosed hconv κ hw0 _ T
    have hcs : ⟪gradf (W T ω), W T ω - w0⟫_ℝ ≤ G_max * D_diam :=
      (real_inner_le_norm _ _).trans (mul_le_mul (hgrad_bdd _ hWT) (hdiam _ hWT w0 hw0)
        (norm_nonneg _) ((norm_nonneg _).trans (hgrad_bdd _ hWT)))
    rw [show w0 - W T ω = -(W T ω - w0) by abel, inner_neg_right] at htan
    have hf_le : f (W T ω) - f (W 0 ω) ≤ G_max * D_diam := by dsimp [W]; linarith
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    exact (mul_le_mul_of_nonneg_left (by linarith : ∑ t ∈ Finset.range T, f (W (t + 1) ω) ≤
      (∑ t ∈ Finset.range T, f (W t ω)) + G_max * D_diam) (inv_nonneg.mpr hT_pos.le)).trans_eq
      (by field_simp [hT_pos.ne'])
  have hsum_int : Integrable (fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (W t ω)) P :=
    (integrable_finsetSum _ fun t ht ↦ hW_int t (Finset.mem_range.mp ht).le).const_mul (T : ℝ)⁻¹
  have hjensen := integral_mono (integrable_comp_mem_compact hclosed hwMin hdiam hf_cont hpost_meas
      fun ω ↦ psgdPostAvg_mem hclosed hconv κ hw0 _ hT) (hsum_int.add (integrable_const _))
    fun ω ↦ (convexOn_map_uniform_avg_le (hf_conv.subset (subset_univ _) hconv) hT
      fun t _ ↦ psgdIterates_mem hclosed hconv κ hw0 _ (t + 1)).trans (hpt_shift ω)
  dsimp only [Pi.add_apply] at hjensen
  rw [integral_add hsum_int (integrable_const _), integral_const_mul,
    integral_finsetSum _ fun t ht ↦ hW_int t (Finset.mem_range.mp ht).le,
    integral_const, probReal_univ, one_smul] at hjensen
  linarith

private lemma condExp_preSum_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {P_set : Set (Euc d)} (hclosed : IsClosed P_set)
    (hconv : Convex ℝ P_set) {D_diam κ μ_g β_g : ℝ}
    (hdiam : ∀ x ∈ P_set, ∀ y ∈ P_set, ‖x - y‖ ≤ D_diam) (hκ : 0 < κ)
    {f : Euc d → ℝ} {gradf : Euc d → Euc d} (hf_conv : ConvexOn ℝ univ f)
    (hgrad : ∀ w, HasGradientAt f (gradf w) w) (hsc : StrongConvexOn P_set κ f)
    {w0 wMin : Euc d} (hw0 : w0 ∈ P_set) (hwMin : wMin ∈ P_set) {g : ℕ → Ω → Euc d} {T : ℕ}
    (hT : 1 ≤ T) (hg_meas : ∀ t < T, Measurable (g t)) (hg_L2 : ∀ t < T, MemLp (g t) 2 P)
    (hg_sec : ∀ t < T,
      let mt := MeasurableSpace.comap
        (fun ω ↦ psgdIterates P_set κ w0 (fun s ↦ g s ω) t) inferInstance
      P[fun ω ↦ ‖g t ω‖ ^ 2 | mt] ≤ᵐ[P] fun _ ↦ μ_g ^ 2)
    (hg_bias : ∀ t < T,
      let mt := MeasurableSpace.comap
        (fun ω ↦ psgdIterates P_set κ w0 (fun s ↦ g s ω) t) inferInstance
      ∀ᵐ ω ∂P, ‖P[g t | mt] ω - gradf (psgdIterates P_set κ w0 (fun s ↦ g s ω) t)‖ ≤ β_g) :
    (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T,
        ∫ ω, f (psgdIterates P_set κ w0 (fun s ↦ g s ω) t) ∂P) - f wMin ≤
      (μ_g ^ 2 / (2 * κ * (T : ℝ))) * (1 + Real.log (T : ℝ)) + β_g * D_diam := by
  have hgrad_cont : Continuous gradf := continuous_of_convexOn_of_hasGradientAt hf_conv hgrad
  obtain ⟨Cg, hCg⟩ := (isCompact_of_closed_diam hclosed hwMin hdiam).bddAbove_image
    (continuous_norm.comp hgrad_cont).continuousOn
  have hstep : ∀ t < T,
      (Integrable (fun ω ↦ ‖g t ω‖ ^ 2) P ∧ ∫ ω, ‖g t ω‖ ^ 2 ∂P ≤ μ_g ^ 2) ∧
        (Integrable (fun ω ↦ ⟪gradf (psgdIterates P_set κ w0 (fun s ↦ g s ω) t) - g t ω,
          psgdIterates P_set κ w0 (fun s ↦ g s ω) t - wMin⟫_ℝ) P ∧
          ∫ ω, ⟪gradf (psgdIterates P_set κ w0 (fun s ↦ g s ω) t) - g t ω,
            psgdIterates P_set κ w0 (fun s ↦ g s ω) t - wMin⟫_ℝ ∂P ≤ β_g * D_diam) := by
    intro t ht
    set W : Ω → Euc d := fun ω ↦ psgdIterates P_set κ w0 (fun s ↦ g s ω) t
    have hW_meas : Measurable[mΩ] W :=
      measurable_psgdIterates P_set κ w0 fun s hs ↦ hg_meas s (lt_trans hs ht)
    have hm : MeasurableSpace.comap W inferInstance ≤ mΩ := hW_meas.comap_le
    have : IsFiniteMeasure (P.trim hm) :=
      ⟨by rw [trim_measurableSet_eq hm MeasurableSet.univ]; exact measure_lt_top P _⟩
    have hW_mem : ∀ ω, W ω ∈ P_set := fun ω ↦ psgdIterates_mem hclosed hconv κ hw0 _ t
    have hsq_le : ∫ ω, ‖g t ω‖ ^ 2 ∂P ≤ μ_g ^ 2 := by
      rw [← integral_condExp hm]
      exact (integral_mono_ae integrable_condExp (integrable_const _) (hg_sec t ht)).trans_eq
        (by simp)
    have hW_sm : StronglyMeasurable[MeasurableSpace.comap W inferInstance] W :=
      Measurable.stronglyMeasurable (mα := MeasurableSpace.comap W inferInstance)
        (measurable_iff_comap_le.mpr le_rfl)
    set Z : Ω → Euc d := fun ω ↦ W ω - wMin
    have hZ_L2 : MemLp Z 2 P :=
      (memLp_top_of_bound (f := Z) (hW_meas.sub measurable_const).aestronglyMeasurable D_diam
        (ae_of_all _ fun ω ↦ hdiam (W ω) (hW_mem ω) wMin hwMin)).mono_exponent le_top
    have hgW_L2 : MemLp (fun ω ↦ gradf (W ω)) 2 P :=
      (memLp_top_of_bound (hgrad_cont.measurable.comp hW_meas).aestronglyMeasurable Cg
        (ae_of_all _ fun ω ↦ hCg ⟨W ω, hW_mem ω, rfl⟩)).mono_exponent le_top
    have hin1 := hgW_L2.integrable_inner (𝕜 := ℝ) hZ_L2
    have hin2 := (hg_L2 t ht).integrable_inner (𝕜 := ℝ) hZ_L2
    have hin_c : Integrable
        (fun ω ↦ ⟪P[g t | MeasurableSpace.comap W inferInstance] ω, Z ω⟫_ℝ) P :=
      ((hg_L2 t ht).condExp one_le_two).integrable_inner (𝕜 := ℝ) hZ_L2
    have heq_c : ∫ ω, ⟪g t ω, Z ω⟫_ℝ ∂P =
        ∫ ω, ⟪P[g t | MeasurableSpace.comap W inferInstance] ω, Z ω⟫_ℝ ∂P :=
      ProbabilityTheory.integral_inner_eq_integral_inner_condExp hm (hg_L2 t ht)
        (hW_sm.sub stronglyMeasurable_const).aestronglyMeasurable hZ_L2
    have hbias_le : ∫ ω, ⟪gradf (W ω) - g t ω, Z ω⟫_ℝ ∂P ≤ β_g * D_diam := by
      have hsplit : ∫ ω, ⟪gradf (W ω) - g t ω, Z ω⟫_ℝ ∂P =
          ∫ ω, ⟪gradf (W ω) - P[g t | MeasurableSpace.comap W inferInstance] ω, Z ω⟫_ℝ ∂P := by
        simp_rw [inner_sub_left]; rw [integral_sub hin1 hin2, integral_sub hin1 hin_c, heq_c]
      rw [hsplit]
      refine (integral_mono_ae ((hin1.sub hin_c).congr (ae_of_all _ fun _ ↦ by
        simp [inner_sub_left])) (integrable_const (β_g * D_diam)) ?_).trans_eq (by simp)
      filter_upwards [hg_bias t ht] with ω hω
      rw [norm_sub_rev] at hω
      exact (real_inner_le_norm _ _).trans (mul_le_mul hω (hdiam (W ω) (hW_mem ω) wMin hwMin)
        (norm_nonneg _) ((norm_nonneg _).trans hω))
    exact ⟨⟨(hg_L2 t ht).integrable_norm_pow (by norm_num), hsq_le⟩,
      ⟨(hin1.sub hin2).congr (ae_of_all _ fun _ ↦ by simp [W, Z, inner_sub_left]), hbias_le⟩⟩
  exact psgd_telescoping_core hclosed hconv hdiam hκ hsc hgrad hw0 hwMin hT hg_meas
    (fun t ht ↦ (hstep t ht).1) (fun t ht ↦ (hstep t ht).2)

/-- **Lemma 3.15 (`lem:psgdConvergence`, pre-update queried average, `main.tex` L2560–2588)**:
Under conditional second-moment and bias bounds given $w^{(t-1)}$, the pre-update average
$\bar{w}_{\mathrm{pre}} = \frac{1}{T}\sum_{t=0}^{T-1} w^{(t)}$ satisfies both the sharp
$\frac{\mu_g^2}{2\kappa T}(1 + \log T) + \beta_g D_{\mathrm{diam}}$ bound and the source bound
$\frac{\mu_g^2}{\kappa T}(1 + \log T) + \beta_g D_{\mathrm{diam}}$. -/
theorem psgdConvergence_preAvg {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {P_set : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : IsClosed P_set) (hconv : Convex ℝ P_set) (D_diam κ μ_g β_g : ℝ)
    (hdiam : ∀ x ∈ P_set, ∀ y ∈ P_set, ‖x - y‖ ≤ D_diam) (hκ : 0 < κ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_conv : ConvexOn ℝ univ f) (hgrad : ∀ w, HasGradientAt f (gradf w) w)
    (hsc : StrongConvexOn P_set κ f) {w0 wMin : EuclideanSpace ℝ (Fin d)}
    (hw0 : w0 ∈ P_set) (hwMin : wMin ∈ P_set) {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {T : ℕ} (hT : 1 ≤ T) (hg_meas : ∀ t < T, Measurable (g t)) (hg_L2 : ∀ t < T, MemLp (g t) 2 P)
    (hg_sec : ∀ t < T,
      let mt := MeasurableSpace.comap
        (fun ω ↦ psgdIterates P_set κ w0 (fun s ↦ g s ω) t) inferInstance
      P[fun ω ↦ ‖g t ω‖ ^ 2 | mt] ≤ᵐ[P] fun _ ↦ μ_g ^ 2)
    (hg_bias : ∀ t < T,
      let mt := MeasurableSpace.comap
        (fun ω ↦ psgdIterates P_set κ w0 (fun s ↦ g s ω) t) inferInstance
      ∀ᵐ ω ∂P, ‖P[g t | mt] ω - gradf (psgdIterates P_set κ w0 (fun s ↦ g s ω) t)‖ ≤ β_g) :
    (∫ ω, f (psgdPreAvg P_set κ w0 (fun s ↦ g s ω) T) ∂P) - f wMin ≤
      (μ_g ^ 2 / (2 * κ * (T : ℝ))) * (1 + Real.log (T : ℝ)) + β_g * D_diam ∧
    (∫ ω, f (psgdPreAvg P_set κ w0 (fun s ↦ g s ω) T) ∂P) - f wMin ≤
      (μ_g ^ 2 / (κ * (T : ℝ))) * (1 + Real.log (T : ℝ)) + β_g * D_diam := by
  have hsharp := psgd_preAvg_le_of_preSum hclosed hconv hdiam hf_conv hgrad hw0 hwMin hT hg_meas
    (condExp_preSum_le hclosed hconv hdiam hκ hf_conv hgrad hsc hw0 hwMin hT hg_meas hg_L2
      hg_sec hg_bias)
  refine ⟨hsharp, hsharp.trans ?_⟩
  have hden : 0 < κ * (T : ℝ) := mul_pos hκ (Nat.cast_pos.mpr hT)
  have hhalf : μ_g ^ 2 / (2 * κ * (T : ℝ)) ≤ μ_g ^ 2 / (κ * (T : ℝ)) := by
    rw [show μ_g ^ 2 / (2 * κ * (T : ℝ)) = (1 / 2 : ℝ) * (μ_g ^ 2 / (κ * (T : ℝ))) by ring]
    nlinarith [div_nonneg (sq_nonneg μ_g) hden.le]
  linarith [mul_le_mul_of_nonneg_right hhalf (add_nonneg zero_le_one (Real.log_natCast_nonneg T))]

/-- **Lemma 3.15 (`lem:psgdConvergence`, post-update average under bounded gradient)**:
When $\|\nabla f(w)\| \le G_{\max}$ on $\mathcal{P}$, the post-update iterate average
$\frac{1}{T}\sum_{t=1}^T w^{(t)}$ (`alg:psgd` L2555) satisfies the same bound up to
$G_{\max} D_{\mathrm{diam}} / T$. -/
theorem psgdConvergence_postAvg_of_grad_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {P_set : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : IsClosed P_set) (hconv : Convex ℝ P_set) (D_diam κ μ_g β_g G_max : ℝ)
    (hdiam : ∀ x ∈ P_set, ∀ y ∈ P_set, ‖x - y‖ ≤ D_diam) (hκ : 0 < κ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_conv : ConvexOn ℝ univ f) (hgrad : ∀ w, HasGradientAt f (gradf w) w)
    (hgrad_bdd : ∀ w ∈ P_set, ‖gradf w‖ ≤ G_max) (hsc : StrongConvexOn P_set κ f)
    {w0 wMin : EuclideanSpace ℝ (Fin d)} (hw0 : w0 ∈ P_set) (hwMin : wMin ∈ P_set)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T : ℕ} (hT : 1 ≤ T)
    (hg_meas : ∀ t < T, Measurable (g t)) (hg_L2 : ∀ t < T, MemLp (g t) 2 P)
    (hg_sec : ∀ t < T,
      let mt := MeasurableSpace.comap
        (fun ω ↦ psgdIterates P_set κ w0 (fun s ↦ g s ω) t) inferInstance
      P[fun ω ↦ ‖g t ω‖ ^ 2 | mt] ≤ᵐ[P] fun _ ↦ μ_g ^ 2)
    (hg_bias : ∀ t < T,
      let mt := MeasurableSpace.comap
        (fun ω ↦ psgdIterates P_set κ w0 (fun s ↦ g s ω) t) inferInstance
      ∀ᵐ ω ∂P, ‖P[g t | mt] ω - gradf (psgdIterates P_set κ w0 (fun s ↦ g s ω) t)‖ ≤ β_g) :
    (∫ ω, f (psgdPostAvg P_set κ w0 (fun s ↦ g s ω) T) ∂P) - f wMin ≤
      (μ_g ^ 2 / (2 * κ * (T : ℝ))) * (1 + Real.log (T : ℝ)) +
        (G_max * D_diam) / (T : ℝ) + β_g * D_diam :=
  (psgd_postAvg_le_of_preSum hclosed hconv hdiam hf_conv hgrad hgrad_bdd hw0 hwMin hT hg_meas
    (condExp_preSum_le hclosed hconv hdiam hκ hf_conv hgrad hsc hw0 hwMin hT hg_meas hg_L2
      hg_sec hg_bias)).trans_eq (by ring)

/-- Uniform second-moment and bias bounds on a stochastic gradient sampler automatically bound
$\|\nabla f(w)\| \le \mu_g + \beta_g$ across $\mathcal{P}$. -/
theorem norm_grad_le_of_oracle_bounds {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {d : ℕ} {P_set : Set (EuclideanSpace ℝ (Fin d))}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {G : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)} {μ_g β_g : ℝ}
    (hμ_g : 0 ≤ μ_g) (hL2 : ∀ w ∈ P_set, MemLp (G w) 2 ν)
    (hsec : ∀ w ∈ P_set, ∫ z, ‖G w z‖ ^ 2 ∂ν ≤ μ_g ^ 2)
    (hbias : ∀ w ∈ P_set, ‖(∫ z, G w z ∂ν) - gradf w‖ ≤ β_g) :
    ∀ w ∈ P_set, ‖gradf w‖ ≤ μ_g + β_g := fun w hw ↦ by
  have hint_n : Integrable (fun z ↦ ‖G w z‖) ν := ((hL2 w hw).integrable one_le_two).norm
  have hint_sq : Integrable (fun z ↦ ‖G w z‖ ^ 2) ν := (hL2 w hw).integrable_norm_pow (by norm_num)
  have hmean_sq : (∫ z, ‖G w z‖ ∂ν) ^ 2 ≤ ∫ z, ‖G w z‖ ^ 2 ∂ν := by
    set m := ∫ z, ‖G w z‖ ∂ν
    have hsub : Integrable (fun z ↦ ‖G w z‖ ^ 2 - 2 * m * ‖G w z‖) ν :=
      hint_sq.sub (hint_n.const_mul (2 * m))
    have hnn : 0 ≤ ∫ z, ((‖G w z‖ ^ 2 - 2 * m * ‖G w z‖) + m ^ 2) ∂ν :=
      integral_nonneg fun z ↦ by change (0 : ℝ) ≤ _; nlinarith [sq_nonneg (‖G w z‖ - m)]
    rw [integral_add hsub (integrable_const _),
      integral_sub hint_sq (hint_n.const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul] at hnn
    dsimp [m] at hnn; nlinarith
  have hmean_le : ‖∫ z, G w z ∂ν‖ ≤ μ_g := (norm_integral_le_integral_norm _).trans
    ((sq_le_sq₀ (integral_nonneg fun _ ↦ norm_nonneg _) hμ_g).mp (hmean_sq.trans (hsec w hw)))
  have hsub_le := norm_sub_le (∫ z, G w z ∂ν) ((∫ z, G w z ∂ν) - gradf w)
  rw [sub_sub_cancel] at hsub_le
  exact hsub_le.trans (add_le_add hmean_le (hbias w hw))

private lemma psgdOracleIterates_indepFun_step {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} {d T : ℕ} (P_set : Set (Euc d)) (κ : ℝ) (w0 : Euc d)
    {G : Euc d → Ξ → Euc d} (hG : Measurable (Function.uncurry G)) {ξ : Fin T → Ω → Ξ}
    (hindep : iIndepFun ξ P) (hξ_meas : ∀ i, Measurable (ξ i)) (t : Fin T) :
    IndepFun (fun ω ↦ psgdOracleIterates P_set κ w0 G (fun i ↦ ξ i ω) t.1) (ξ t) P := by
  let S : Finset (Fin T) := Finset.univ.filter (· < t)
  have hbase := hindep.indepFun_finset S {t} (by simp [S]) hξ_meas
  suffices ∀ s ≤ t.1, ∃ φ : (S → Ξ) → Euc d, Measurable φ ∧
      (fun ω ↦ psgdOracleIterates P_set κ w0 G (fun i ↦ ξ i ω) s) =
        fun ω ↦ φ (fun i : S ↦ ξ i.1 ω) by
    obtain ⟨φ, hφ, heq⟩ := this t.1 le_rfl
    rw [heq]; exact hbase.comp hφ (measurable_pi_apply ⟨t, Finset.mem_singleton_self t⟩)
  intro s hs
  induction s with
  | zero => exact ⟨fun _ ↦ w0, measurable_const, rfl⟩
  | succ u ih =>
    have hu_lt_t : u < t.1 := Nat.lt_of_succ_le hs; have hu_lt_T : u < T := lt_trans hu_lt_t t.2
    obtain ⟨φu, hφu, hequ⟩ := ih (le_of_lt hu_lt_t)
    let idx : S := ⟨⟨u, hu_lt_T⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_lt_t⟩⟩
    exact ⟨fun z ↦ Optimization.metricProj P_set (φu z - psgdStepSize κ u • G (φu z) (z idx)),
      (Optimization.continuous_metricProj P_set).measurable.comp
        (hφu.sub ((hG.comp (hφu.prodMk (measurable_pi_apply idx))).const_smul (psgdStepSize κ u))),
      funext fun ω ↦ by simp [psgdOracleIterates, dite_eq_left hu_lt_T, congrFun hequ ω, idx]⟩

private lemma psgdOracleIterates_step_law {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {d T : ℕ} {ν : Fin T → Measure Ξ}
    {P_set : Set (Euc d)} (hclosed : IsClosed P_set) (hconv : Convex ℝ P_set) (κ : ℝ)
    {w0 : Euc d} (hw0 : w0 ∈ P_set) {G : Euc d → Ξ → Euc d} (hG : Measurable (Function.uncurry G))
    {ξ : Fin T → Ω → Ξ} (hindep : iIndepFun ξ P) (hξ_meas : ∀ i, Measurable (ξ i))
    (hlaw : ∀ i, HasLaw (ξ i) (ν i) P) (t : Fin T) :
    let W : Ω → Euc d := fun ω ↦ psgdOracleIterates P_set κ w0 G (fun i ↦ ξ i ω) t.1
    Measurable W ∧ IsProbabilityMeasure (P.map W) ∧
      P.map (fun ω ↦ (W ω, ξ t ω)) = (P.map W).prod (ν t) ∧ ∀ᵐ w ∂(P.map W), w ∈ P_set := by
  intro W
  have hW_meas : Measurable W :=
    (measurable_psgdOracleIterates P_set κ w0 hG t.1).comp (Measurable.of_eval hξ_meas)
  have hprob : IsProbabilityMeasure (P.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW_meas.aemeasurable).mpr inferInstance
  have hprod : P.map (fun ω ↦ (W ω, ξ t ω)) = (P.map W).prod (ν t) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hW_meas.aemeasurable (hlaw t).aemeasurable).mp
      (psgdOracleIterates_indepFun_step P_set κ w0 hG hindep hξ_meas t), (hlaw t).map_eq]
  have hae : ∀ᵐ w ∂(P.map W), w ∈ P_set := by
    rw [ae_iff]; change (P.map W) P_setᶜ = 0
    rw [Measure.map_apply hW_meas hclosed.measurableSet.compl]
    exact measure_mono_null (fun ω hω ↦ hω (psgdOracleIterates_mem hclosed hconv κ hw0 G _ t.1))
      measure_empty
  exact ⟨hW_meas, hprob, hprod, hae⟩

private lemma oracle_preSum_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {d T : ℕ} {ν : Fin T → Measure Ξ}
    [∀ t, IsProbabilityMeasure (ν t)] {P_set : Set (Euc d)} (hclosed : IsClosed P_set)
    (hconv : Convex ℝ P_set) {D_diam κ μ_g β_g : ℝ}
    (hdiam : ∀ x ∈ P_set, ∀ y ∈ P_set, ‖x - y‖ ≤ D_diam) (hκ : 0 < κ) {f : Euc d → ℝ}
    {gradf : Euc d → Euc d} (hf_conv : ConvexOn ℝ univ f)
    (hgrad : ∀ w, HasGradientAt f (gradf w) w) (hsc : StrongConvexOn P_set κ f)
    {w0 wMin : Euc d} (hw0 : w0 ∈ P_set) (hwMin : wMin ∈ P_set) (hT : 1 ≤ T)
    {G : Euc d → Ξ → Euc d} (hG : Measurable (Function.uncurry G))
    {ξ : Fin T → Ω → Ξ} (hindep : iIndepFun ξ P) (hξ_meas : ∀ t, Measurable (ξ t))
    (hlaw : ∀ t, HasLaw (ξ t) (ν t) P) (hL2 : ∀ t, ∀ w ∈ P_set, MemLp (G w) 2 (ν t))
    (hsec : ∀ t, ∀ w ∈ P_set, ∫ z, ‖G w z‖ ^ 2 ∂(ν t) ≤ μ_g ^ 2)
    (hbias : ∀ t, ∀ w ∈ P_set, ‖(∫ z, G w z ∂(ν t)) - gradf w‖ ≤ β_g) :
    let g : ℕ → Ω → Euc d := fun s ω ↦ if hs : s < T then
      G (psgdOracleIterates P_set κ w0 G (fun i ↦ ξ i ω) s) (ξ ⟨s, hs⟩ ω) else 0
    (∀ s < T, Measurable (g s)) ∧
      (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T,
        ∫ ω, f (psgdIterates P_set κ w0 (fun s ↦ g s ω) t) ∂P) - f wMin ≤
      (μ_g ^ 2 / (2 * κ * (T : ℝ))) * (1 + Real.log (T : ℝ)) + β_g * D_diam := by
  intro g
  have heq_W : ∀ t ω, psgdOracleIterates P_set κ w0 G (fun i ↦ ξ i ω) t =
      psgdIterates P_set κ w0 (fun s ↦ g s ω) t := fun t ω ↦
    psgdOracleIterates_eq_psgdIterates P_set κ w0 G (fun i ↦ ξ i ω) t
  have hg_meas : ∀ s < T, Measurable (g s) := fun s hs ↦ by
    simp only [g, dite_eq_left hs]
    exact hG.comp (((measurable_psgdOracleIterates P_set κ w0 hG s).comp
      (Measurable.of_eval hξ_meas)).prodMk (hξ_meas ⟨s, hs⟩))
  have hgrad_cont : Continuous gradf := continuous_of_convexOn_of_hasGradientAt hf_conv hgrad
  obtain ⟨Cg, hCg⟩ := (isCompact_of_closed_diam hclosed hwMin hdiam).bddAbove_image
    (continuous_norm.comp hgrad_cont).continuousOn
  have hCg0 : 0 ≤ Cg := (norm_nonneg (gradf wMin)).trans (hCg ⟨wMin, hwMin, rfl⟩)
  have hD0 : 0 ≤ D_diam := (norm_nonneg _).trans (hdiam wMin hwMin wMin hwMin)
  have hsteps : ∀ s < T,
      (Integrable (fun ω ↦ ‖g s ω‖ ^ 2) P ∧ ∫ ω, ‖g s ω‖ ^ 2 ∂P ≤ μ_g ^ 2) ∧
        (Integrable (fun ω ↦ ⟪gradf (psgdIterates P_set κ w0 (fun u ↦ g u ω) s) - g s ω,
          psgdIterates P_set κ w0 (fun u ↦ g u ω) s - wMin⟫_ℝ) P ∧
          ∫ ω, ⟪gradf (psgdIterates P_set κ w0 (fun u ↦ g u ω) s) - g s ω,
            psgdIterates P_set κ w0 (fun u ↦ g u ω) s - wMin⟫_ℝ ∂P ≤ β_g * D_diam) := by
    intro s hs; let idx : Fin T := ⟨s, hs⟩
    set W : Ω → Euc d := fun ω ↦ psgdOracleIterates P_set κ w0 G (fun i ↦ ξ i ω) s
    obtain ⟨hW_meas, hμW_prob, hprod_eq, hae_W⟩ :=
      psgdOracleIterates_step_law hclosed hconv κ hw0 hG hindep hξ_meas hlaw idx
    have hξ_ae : AEMeasurable (ξ idx) P := (hlaw idx).aemeasurable
    have hsq_meas : Measurable (fun p : Euc d × Ξ ↦ ‖G p.1 p.2‖ ^ 2) := hG.norm.pow_const 2
    have hsq_prod_int : Integrable (fun p : Euc d × Ξ ↦ ‖G p.1 p.2‖ ^ 2) ((P.map W).prod (ν idx)) :=
      ⟨hsq_meas.aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _),
          lintegral_prod _ hsq_meas.ennreal_ofReal.aemeasurable]
        refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal (μ_g ^ 2))
          (hae_W.mono fun w hw ↦ ?_)).trans_lt (by
            rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top)
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((hL2 idx w hw).integrable_norm_pow (by norm_num)) (ae_of_all _ fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hsec idx w hw)⟩
    have hsq_P_int : Integrable (fun ω ↦ ‖G (W ω) (ξ idx ω)‖ ^ 2) P :=
      (hprod_eq ▸ hsq_prod_int : Integrable (fun p : Euc d × Ξ ↦ ‖G p.1 p.2‖ ^ 2)
        (P.map (fun ω ↦ (W ω, ξ idx ω)))).comp_aemeasurable (hW_meas.aemeasurable.prodMk hξ_ae)
    have hsq_P_le : ∫ ω, ‖G (W ω) (ξ idx ω)‖ ^ 2 ∂P ≤ μ_g ^ 2 := by
      rw [← integral_map (hW_meas.aemeasurable.prodMk hξ_ae) hsq_meas.aestronglyMeasurable,
        hprod_eq, integral_prod _ hsq_prod_int]
      exact (integral_mono_ae hsq_prod_int.integral_prod_left (integrable_const _)
        (hae_W.mono fun w hw ↦ hsec idx w hw)).trans_eq (by simp)
    set H0 : Euc d × Ξ → ℝ := fun p ↦ ⟪gradf p.1 - G p.1 p.2, p.1 - wMin⟫_ℝ
    set H : Euc d × Ξ → ℝ := (P_set ×ˢ (Set.univ : Set Ξ)).indicator H0
    have hH_meas : Measurable H := (continuous_inner.measurable.comp
      (((hgrad_cont.measurable.comp measurable_fst).sub hG).prodMk
        (measurable_fst.sub measurable_const))).indicator
      (hclosed.measurableSet.prod MeasurableSet.univ)
    have hH_prod_int : Integrable H ((P.map W).prod (ν idx)) := by
      refine ((hsq_prod_int.const_mul (1 / 2 : ℝ)).add
        (integrable_const (Cg * D_diam + (1 / 2 : ℝ) * D_diam ^ 2))).mono'
        hH_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      change ‖(P_set ×ˢ (Set.univ : Set Ξ)).indicator H0 p‖ ≤
        (1 / 2 : ℝ) * ‖G p.1 p.2‖ ^ 2 + (Cg * D_diam + (1 / 2 : ℝ) * D_diam ^ 2)
      by_cases hp : p.1 ∈ P_set
      · rw [Set.indicator_of_mem (show p ∈ P_set ×ˢ (Set.univ : Set Ξ) from ⟨hp, trivial⟩),
          Real.norm_eq_abs]
        have h1 : |H0 p| ≤ (Cg + ‖G p.1 p.2‖) * D_diam := (abs_real_inner_le_norm _ _).trans
          (mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hCg ⟨p.1, hp, rfl⟩) le_rfl))
            (hdiam p.1 hp wMin hwMin) (norm_nonneg _) (by positivity))
        nlinarith [sq_nonneg (‖G p.1 p.2‖ - D_diam)]
      · rw [Set.indicator_of_notMem (fun h : p ∈ P_set ×ˢ (Set.univ : Set Ξ) ↦ hp h.1),
          norm_zero]; positivity
    have hH_eq : (fun ω ↦ ⟪gradf (W ω) - G (W ω) (ξ idx ω), W ω - wMin⟫_ℝ) =
        fun ω ↦ H (W ω, ξ idx ω) := funext fun ω ↦ by
      dsimp only [H]; rw [Set.indicator_of_mem (show (W ω, ξ idx ω) ∈ P_set ×ˢ Set.univ from
        ⟨psgdOracleIterates_mem hclosed hconv κ hw0 G _ s, trivial⟩)]
    have hH_P_int : Integrable (fun ω ↦ ⟪gradf (W ω) - G (W ω) (ξ idx ω), W ω - wMin⟫_ℝ) P := by
      rw [hH_eq]; exact (hprod_eq ▸ hH_prod_int : Integrable H
        (P.map (fun ω ↦ (W ω, ξ idx ω)))).comp_aemeasurable (hW_meas.aemeasurable.prodMk hξ_ae)
    have hH_P_le : ∫ ω, ⟪gradf (W ω) - G (W ω) (ξ idx ω), W ω - wMin⟫_ℝ ∂P ≤ β_g * D_diam := by
      rw [hH_eq, ← integral_map (hW_meas.aemeasurable.prodMk hξ_ae) hH_meas.aestronglyMeasurable,
        hprod_eq, integral_prod _ hH_prod_int]
      refine (integral_mono_ae hH_prod_int.integral_prod_left (integrable_const (β_g * D_diam))
        (hae_W.mono fun w hw ↦ ?_)).trans_eq (by simp)
      dsimp only
      have hHw : (fun z ↦ H (w, z)) = fun z ↦ ⟪w - wMin, gradf w - G w z⟫_ℝ := funext fun z ↦ by
        dsimp only [H]
        rw [Set.indicator_of_mem (show (w, z) ∈ P_set ×ˢ Set.univ from ⟨hw, trivial⟩)]
        exact real_inner_comm _ _
      have hGw_int : Integrable (G w) (ν idx) := (hL2 idx w hw).integrable one_le_two
      have hcomm := (innerSL ℝ (w - wMin)).integral_comp_comm
        ((integrable_const (gradf w)).sub hGw_int)
      dsimp only [Function.comp_def, innerSL_apply_apply, Pi.sub_apply] at hcomm
      rw [hHw, hcomm, integral_sub (integrable_const _) hGw_int, integral_const, probReal_univ,
        one_smul, real_inner_comm]
      have hbw := hbias idx w hw; rw [norm_sub_rev] at hbw
      exact (real_inner_le_norm _ _).trans (mul_le_mul hbw (hdiam w hw wMin hwMin)
        (norm_nonneg _) ((norm_nonneg _).trans hbw))
    simpa only [g, dite_eq_left hs, ← heq_W] using ⟨⟨hsq_P_int, hsq_P_le⟩, ⟨hH_P_int, hH_P_le⟩⟩
  exact ⟨hg_meas, psgd_telescoping_core hclosed hconv hdiam hκ hsc hgrad hw0 hwMin hT hg_meas
    (fun s hs ↦ (hsteps s hs).1) (fun s hs ↦ (hsteps s hs).2)⟩

/-- **Independent-sampler Lemma 3.15 (`lem:psgdConvergence`, pre-update average)**:
For independent step draws $\xi_0, \dots, \xi_{T-1}$ and a measurable gradient sampler $G(w, \xi)$
with uniform second-moment bound $\mu_g^2$ and bias bound $\beta_g$ on $\mathcal{P}$,
`psgdOraclePreAvg` converges at rate
$\frac{\mu_g^2}{2\kappa T}(1 + \log T) + \beta_g D_{\mathrm{diam}}$. -/
theorem psgdConvergence_oracle_preAvg {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {d T : ℕ} {ν : Fin T → Measure Ξ}
    [∀ t, IsProbabilityMeasure (ν t)] {P_set : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : IsClosed P_set) (hconv : Convex ℝ P_set) (D_diam κ μ_g β_g : ℝ)
    (hdiam : ∀ x ∈ P_set, ∀ y ∈ P_set, ‖x - y‖ ≤ D_diam) (hκ : 0 < κ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_conv : ConvexOn ℝ univ f) (hgrad : ∀ w, HasGradientAt f (gradf w) w)
    (hsc : StrongConvexOn P_set κ f) {w0 wMin : EuclideanSpace ℝ (Fin d)}
    (hw0 : w0 ∈ P_set) (hwMin : wMin ∈ P_set) (hT : 1 ≤ T)
    {G : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hG : Measurable (Function.uncurry G)) {ξ : Fin T → Ω → Ξ} (hindep : iIndepFun ξ P)
    (hξ_meas : ∀ t, Measurable (ξ t)) (hlaw : ∀ t, HasLaw (ξ t) (ν t) P)
    (hL2 : ∀ t, ∀ w ∈ P_set, MemLp (G w) 2 (ν t))
    (hsec : ∀ t, ∀ w ∈ P_set, ∫ z, ‖G w z‖ ^ 2 ∂(ν t) ≤ μ_g ^ 2)
    (hbias : ∀ t, ∀ w ∈ P_set, ‖(∫ z, G w z ∂(ν t)) - gradf w‖ ≤ β_g) :
    (∫ ω, f (psgdOraclePreAvg P_set κ w0 G (fun t ↦ ξ t ω)) ∂P) - f wMin ≤
      (μ_g ^ 2 / (2 * κ * (T : ℝ))) * (1 + Real.log (T : ℝ)) + β_g * D_diam := by
  obtain ⟨hg_meas, hcore⟩ := oracle_preSum_le hclosed hconv hdiam hκ hf_conv hgrad hsc hw0 hwMin
    hT hG hindep hξ_meas hlaw hL2 hsec hbias
  have havg_eq : ∀ ω, psgdOraclePreAvg P_set κ w0 G (fun t ↦ ξ t ω) =
      psgdPreAvg P_set κ w0 (fun s ↦ if hs : s < T then
        G (psgdOracleIterates P_set κ w0 G (fun i ↦ ξ i ω) s) (ξ ⟨s, hs⟩ ω) else 0) T :=
    fun ω ↦ by simp only [psgdOraclePreAvg, psgdPreAvg]; congr 1
               exact Finset.sum_congr rfl fun t _ ↦ psgdOracleIterates_eq_psgdIterates ..
  simp_rw [havg_eq]
  exact psgd_preAvg_le_of_preSum hclosed hconv hdiam hf_conv hgrad hw0 hwMin hT hg_meas hcore

/-- **Independent-sampler Lemma 3.15 (`lem:psgdConvergence`, post-update average)**:
Uniform sampler bounds on $\mathcal{P}$ automatically bound $\|\nabla f(w)\| \le \mu_g + \beta_g$,
yielding convergence for `psgdOraclePostAvg` without an auxiliary gradient-norm assumption. -/
theorem psgdConvergence_oracle_postAvg {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {d T : ℕ} {ν : Fin T → Measure Ξ}
    [∀ t, IsProbabilityMeasure (ν t)] {P_set : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : IsClosed P_set) (hconv : Convex ℝ P_set) (D_diam κ μ_g β_g : ℝ)
    (hdiam : ∀ x ∈ P_set, ∀ y ∈ P_set, ‖x - y‖ ≤ D_diam) (hκ : 0 < κ) (hμ_g : 0 ≤ μ_g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_conv : ConvexOn ℝ univ f) (hgrad : ∀ w, HasGradientAt f (gradf w) w)
    (hsc : StrongConvexOn P_set κ f) {w0 wMin : EuclideanSpace ℝ (Fin d)}
    (hw0 : w0 ∈ P_set) (hwMin : wMin ∈ P_set) (hT : 1 ≤ T)
    {G : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hG : Measurable (Function.uncurry G)) {ξ : Fin T → Ω → Ξ} (hindep : iIndepFun ξ P)
    (hξ_meas : ∀ t, Measurable (ξ t)) (hlaw : ∀ t, HasLaw (ξ t) (ν t) P)
    (hL2 : ∀ t, ∀ w ∈ P_set, MemLp (G w) 2 (ν t))
    (hsec : ∀ t, ∀ w ∈ P_set, ∫ z, ‖G w z‖ ^ 2 ∂(ν t) ≤ μ_g ^ 2)
    (hbias : ∀ t, ∀ w ∈ P_set, ‖(∫ z, G w z ∂(ν t)) - gradf w‖ ≤ β_g) :
    (∫ ω, f (psgdOraclePostAvg P_set κ w0 G (fun t ↦ ξ t ω)) ∂P) - f wMin ≤
      (μ_g ^ 2 / (2 * κ * (T : ℝ))) * (1 + Real.log (T : ℝ)) +
        ((μ_g + β_g) * D_diam) / (T : ℝ) + β_g * D_diam := by
  have hgrad_bdd : ∀ w ∈ P_set, ‖gradf w‖ ≤ μ_g + β_g :=
    norm_grad_le_of_oracle_bounds hμ_g (hL2 ⟨0, hT⟩) (hsec ⟨0, hT⟩) (hbias ⟨0, hT⟩)
  obtain ⟨hg_meas, hcore⟩ := oracle_preSum_le hclosed hconv hdiam hκ hf_conv hgrad hsc hw0 hwMin
    hT hG hindep hξ_meas hlaw hL2 hsec hbias
  have havg_eq : ∀ ω, psgdOraclePostAvg P_set κ w0 G (fun t ↦ ξ t ω) =
      psgdPostAvg P_set κ w0 (fun s ↦ if hs : s < T then
        G (psgdOracleIterates P_set κ w0 G (fun i ↦ ξ i ω) s) (ξ ⟨s, hs⟩ ω) else 0) T :=
    fun ω ↦ by simp only [psgdOraclePostAvg, psgdPostAvg]; congr 1
               exact Finset.sum_congr rfl fun t _ ↦ psgdOracleIterates_eq_psgdIterates ..
  simp_rw [havg_eq]
  exact (psgd_postAvg_le_of_preSum hclosed hconv hdiam hf_conv hgrad hgrad_bdd hw0 hwMin hT
    hg_meas hcore).trans_eq (by ring)

/-- **Sharpness counterexample to `lem:psgdConvergence` (`main.tex` L2560–2588)**:
With $d = 1$, $T = 1$, $\mathcal{P} = \overline{B}(0, 1)$ ($D_{\mathrm{diam}} = 2$), $\kappa = 1$,
$w^{(0)} = w_{\min} = 0$, $f(w) = \frac{1}{2}\|w\|^2 + 4\|w\|^4$, and $g^{(1)} = \pm e_0$ w.p.
$1/2$ ($\beta_g = 0$, $\mu_g = 1$ at $w^{(0)}$), all hypotheses of Lemma 3.15 hold at $t \in [1]$,
yet $\bar{w} = w^{(1)}$ has $\mathbb{E}[f(\bar{w})] - f(w_{\min}) = \frac{9}{2} > 1$. -/
theorem counterexample_psgdConvergence_postAvg_iterates_only :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (P_set : Set (EuclideanSpace ℝ (Fin 1))) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (w0 wMin : EuclideanSpace ℝ (Fin 1)) (g : ℕ → Bool → EuclideanSpace ℝ (Fin 1)),
      IsClosed P_set ∧ Convex ℝ P_set ∧ (∀ x ∈ P_set, ∀ y ∈ P_set, ‖x - y‖ ≤ (2 : ℝ)) ∧
      ConvexOn ℝ univ f ∧ (∀ w, HasGradientAt f (gradf w) w) ∧ StrongConvexOn P_set 1 f ∧
      w0 ∈ P_set ∧ wMin ∈ P_set ∧ IsMinOn f P_set wMin ∧
      (∀ t < 1, Measurable (g t) ∧ MemLp (g t) 2 P) ∧
      (∀ t < 1,
        let mt := MeasurableSpace.comap
          (fun ω ↦ psgdIterates P_set 1 w0 (fun s ↦ g s ω) t) inferInstance
        P[fun ω ↦ ‖g t ω‖ ^ 2 | mt] ≤ᵐ[P] fun _ ↦ (1 : ℝ) ^ 2) ∧
      (∀ t < 1,
        let mt := MeasurableSpace.comap
          (fun ω ↦ psgdIterates P_set 1 w0 (fun s ↦ g s ω) t) inferInstance
        ∀ᵐ ω ∂P, ‖P[g t | mt] ω -
          gradf (psgdIterates P_set 1 w0 (fun s ↦ g s ω) t)‖ ≤ (0 : ℝ)) ∧
      ((1 : ℝ) ^ 2 / (1 * ((1 : ℕ) : ℝ))) * (1 + Real.log ((1 : ℕ) : ℝ)) + (0 : ℝ) * 2 <
        (∫ ω, f (psgdPostAvg P_set 1 w0 (fun s ↦ g s ω) 1) ∂P) - f wMin := by
  let P : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
    (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]; exact ENNReal.add_halves 1⟩
  let P_set : Set (Euc 1) := Metric.closedBall 0 1
  let e0 : Euc 1 := EuclideanSpace.single 0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  let f : Euc 1 → ℝ := fun w ↦ (1 / 2 : ℝ) * (w 0) ^ 2 + 4 * (w 0) ^ 4
  let gradf : Euc 1 → Euc 1 := fun w ↦ EuclideanSpace.single 0 (w 0 + 16 * (w 0) ^ 3)
  let g : ℕ → Bool → Euc 1 := fun _ b ↦ if b then e0 else -e0
  have hcoord : ∀ w : Euc 1, HasFDerivAt (fun u : Euc 1 ↦ u 0) (innerSL ℝ e0) w := fun w ↦ by
    rw [show (fun u : Euc 1 ↦ u 0) = fun u ↦ ⟪e0, u⟫_ℝ by
      ext u; simp [e0, EuclideanSpace.inner_single_left]]
    exact (innerSL ℝ e0).hasFDerivAt
  have hgrad : ∀ w : Euc 1, HasGradientAt f (gradf w) w := fun w ↦ by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    convert (((hcoord w).pow 2).const_mul (1 / 2 : ℝ)).add
      (((hcoord w).pow 4).const_mul (4 : ℝ)) using 1
    ext v; simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, gradf, e0,
      EuclideanSpace.inner_single_left, conj_trivial]; ring
  have hsc_on : ∀ s : Set (Euc 1), Convex ℝ s → StrongConvexOn s 1 f := fun s hs ↦ by
    rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt hs (fun w _ ↦ hgrad w)]
    intro x _ y _
    have hnorm_sq : ‖y - x‖ ^ 2 = (y 0 - x 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
    have hinner : ⟪gradf y - gradf x, y - x⟫_ℝ =
        ((y 0 + 16 * (y 0) ^ 3) - (x 0 + 16 * (x 0) ^ 3)) * (y 0 - x 0) := by
      rw [inner_sub_left]
      simp only [gradf, EuclideanSpace.inner_single_left, PiLp.sub_apply, conj_trivial]; ring
    rw [hnorm_sq, hinner]
    nlinarith [sq_nonneg (y 0 - x 0),
      mul_nonneg (sq_nonneg (y 0 - x 0)) (sq_nonneg (y 0 + x 0 / 2)),
      mul_nonneg (sq_nonneg (y 0 - x 0)) (sq_nonneg (x 0))]
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  have hP_int_real : ∀ h : Bool → ℝ, ∫ b, h b ∂P = (1 / 2 : ℝ) * h true + (1 / 2 : ℝ) * h false :=
    fun h ↦ by
      rw [integral_add_measure Integrable.of_finite Integrable.of_finite, integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac]; simp [smul_eq_mul]
  have hP_int_euc : ∀ h : Bool → Euc 1,
      ∫ b, h b ∂P = (1 / 2 : ℝ) • h true + (1 / 2 : ℝ) • h false := fun h ↦ by
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]; simp
  have hcomap_bot : MeasurableSpace.comap (fun _ : Bool ↦ (0 : Euc 1)) inferInstance = ⊥ :=
    MeasurableSpace.comap_const (0 : Euc 1)
  refine ⟨P, hP_prob, P_set, f, gradf, 0, 0, g, Metric.isClosed_closedBall, convex_closedBall 0 1,
    ?_, (hsc_on univ convex_univ).convexOn (fun _ ↦ by positivity), hgrad,
    hsc_on P_set (convex_closedBall 0 1), Metric.mem_closedBall_self zero_le_one,
    Metric.mem_closedBall_self zero_le_one, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy; rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    exact (norm_sub_le x y).trans (by linarith)
  · intro w _; change f 0 ≤ f w; dsimp only [f]; rw [PiLp.zero_apply]; norm_num
    nlinarith [sq_nonneg (w 0), sq_nonneg ((w 0) ^ 2)]
  · intro t _; exact ⟨measurable_of_countable _, MemLp.of_discrete⟩
  · intro t ht; obtain rfl : t = 0 := by omega
    simp only [psgdIterates_zero, hcomap_bot, condExp_bot]
    refine ae_of_all _ fun _ ↦ ?_; dsimp only; rw [hP_int_real]; simp [g, he0_norm]; norm_num
  · intro t ht; obtain rfl : t = 0 := by omega
    simp only [psgdIterates_zero, hcomap_bot, condExp_bot]
    refine ae_of_all _ fun _ ↦ ?_; rw [hP_int_euc]
    have hg0 : gradf 0 = 0 := by ext i; fin_cases i; simp [gradf]
    rw [hg0, sub_zero, show (1 / 2 : ℝ) • g 0 true + (1 / 2 : ℝ) • g 0 false = 0 by
      simp [g, smul_neg]]; simp
  · have hpost : ∀ b : Bool, psgdPostAvg P_set 1 0 (fun s ↦ g s b) 1 =
        if b then -e0 else e0 := fun b ↦ by
      rw [psgdPostAvg, Finset.sum_range_one, Nat.cast_one, inv_one, one_smul,
        psgdIterates_succ, psgdIterates_zero, psgdStepSize]
      cases b <;> simp [g, P_set, Optimization.metricProj_eq_self, he0_norm]
    have hf_val : ∀ b : Bool, f (psgdPostAvg P_set 1 0 (fun s ↦ g s b) 1) = 9 / 2 := fun b ↦ by
      rw [hpost b]; cases b <;> simp [f, e0] <;> norm_num
    rw [hP_int_real]; simp only [hf_val, f, PiLp.zero_apply, Real.log_one, Nat.cast_one]; norm_num

end PSGDConvergence

/-! ### Section 3: Quadratic growth & Corollary 3.16 (`cor:psgdBounds`) -/

section PSGDBounds

/-- Strong convexity modulus $\kappa$ of `perturbedNLL` on `projectionBall wHat Λ ρ α`
(`cor:strongConvexity`, `LocalStrongConvexity.lean`). -/
def psgdLocalSCModulus (α Λ M ρ : ℝ) : ℝ :=
  (1 / 24 : ℝ) * Real.exp (-4) * (α ^ 5 * ρ ^ 10 / Λ ^ 8) *
    Real.exp (-(1440 * M ^ 4 * Λ ^ 2 / (ρ ^ 6 * α ^ 3)))

theorem psgdLocalSCModulus_def (α Λ M ρ : ℝ) :
    psgdLocalSCModulus α Λ M ρ = (1 / 24 : ℝ) * Real.exp (-4) * (α ^ 5 * ρ ^ 10 / Λ ^ 8) *
      Real.exp (-(1440 * M ^ 4 * Λ ^ 2 / (ρ ^ 6 * α ^ 3))) := rfl

theorem psgdLocalSCModulus_pos {α Λ ρ : ℝ} (M : ℝ) (hα : 0 < α) (hΛ : 0 < Λ) (hρ : 0 < ρ) :
    0 < psgdLocalSCModulus α Λ M ρ := by
  rw [psgdLocalSCModulus_def]; positivity

/-- **Quadratic growth from strong convexity**: if $f$ is $\kappa$-strongly convex on a convex set
$\mathcal{P}$ with gradient `gradf` and minimizer $w_{\min} \in \mathcal{P}$, then
$\frac{\kappa}{2} \|w - w_{\min}\|^2 \le f(w) - f(w_{\min})$ for all $w \in \mathcal{P}$. -/
theorem strongConvexOn_quadratic_growth {d : ℕ} {P_set : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ P_set) {κ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsc : StrongConvexOn P_set κ f) (hgrad : ∀ w ∈ P_set, HasGradientAt f (gradf w) w)
    {wMin : EuclideanSpace ℝ (Fin d)} (hwMin : wMin ∈ P_set) (hmin : IsMinOn f P_set wMin)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ P_set) :
    (κ / 2) * ‖w - wMin‖ ^ 2 ≤ f w - f wMin := by
  have htan := (strongConvexOn_iff_tangent_le_of_hasGradientAt hconv hgrad).mp hsc wMin hwMin w hw
  have hopt : 0 ≤ ⟪gradf wMin, w - wMin⟫_ℝ := by
    have hp : HasDerivAt (fun t : ℝ ↦ wMin + t • (w - wMin)) (w - wMin) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w - wMin)).const_add wMin
    have hf : HasFDerivAt f (innerSL ℝ (gradf wMin)) (wMin + (0 : ℝ) • (w - wMin)) := by
      rw [zero_smul, add_zero]; exact hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgrad wMin hwMin)
    have hφ : HasDerivAt (fun t : ℝ ↦ f (wMin + t • (w - wMin))) ⟪gradf wMin, w - wMin⟫_ℝ 0 := by
      simpa [Function.comp_def] using hf.comp_hasDerivAt (0 : ℝ) hp
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hφ).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ (Set.mem_Ioi.mp ht).ne')) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [slope_def_field, sub_zero]
    exact div_nonneg (sub_nonneg.mpr (by
      simpa using hmin (hconv.add_smul_sub_mem hwMin hw (Ioo_subset_Icc_self ht)))) ht.1.le
  linarith

private lemma projectionBall_diam {d : ℕ} (wHat : Euc d) (Λ ρ α : ℝ) :
    ∀ x ∈ projectionBall wHat Λ ρ α, ∀ y ∈ projectionBall wHat Λ ρ α,
      ‖x - y‖ ≤ 12 * Λ / (ρ ^ 2 * α) := fun x hx y hy ↦ by
  rw [mem_projectionBall_iff, dist_eq_norm] at hx hy
  have htr := (norm_sub_le (x - wHat) (y - wHat)).trans (add_le_add hx hy)
  rwa [show (x - wHat) - (y - wHat) = x - y by abel,
    show 6 * Λ / (ρ ^ 2 * α) + 6 * Λ / (ρ ^ 2 * α) = 12 * Λ / (ρ ^ 2 * α) by ring] at htr

private lemma markov_quad_growth_two_thirds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {P_set : Set (Euc d)} (hclosed : IsClosed P_set)
    (hconv : Convex ℝ P_set) {D_diam κ ζ : ℝ}
    (hdiam : ∀ x ∈ P_set, ∀ y ∈ P_set, ‖x - y‖ ≤ D_diam) (hκ : 0 < κ) (hζ : 0 < ζ)
    {f : Euc d → ℝ} {gradf : Euc d → Euc d} (hsc : StrongConvexOn P_set κ f)
    (hgrad : ∀ w, HasGradientAt f (gradf w) w) {wMin : Euc d} (hwMin : wMin ∈ P_set)
    (hmin : IsMinOn f P_set wMin) {Wbar : Ω → Euc d} (hWbar_meas : Measurable Wbar)
    (hWbar_mem : ∀ ω, Wbar ω ∈ P_set)
    (hgap : (∫ ω, f (Wbar ω) ∂P) - f wMin ≤ (1 / 3 : ℝ) * ((κ / 2) * (ζ / 9) ^ 2)) :
    (2 / 3 : ℝ) ≤ P.real {ω | ‖Wbar ω - wMin‖ ≤ ζ / 9} := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun w ↦ (hgrad w).continuousAt
  have hint_f : Integrable (fun ω ↦ f (Wbar ω)) P :=
    integrable_comp_mem_compact hclosed hwMin hdiam hf_cont hWbar_meas hWbar_mem
  set c : ℝ := (κ / 2) * (ζ / 9) ^ 2; have hc_pos : 0 < c := by positivity
  set E : Set Ω := {ω | c < f (Wbar ω) - f wMin}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const ((hf_cont.measurable.comp hWbar_meas).sub measurable_const)
  have hmarkov : P.real E ≤ 1 / 3 := by
    have hmul : c * P.real E ≤ ∫ ω, (f (Wbar ω) - f wMin) ∂P := by
      rw [show c * P.real E = ∫ ω, E.indicator (fun _ ↦ c) ω ∂P by
        rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm]]
      refine integral_mono ((integrable_const c).indicator hE_meas)
        (hint_f.sub (integrable_const _)) fun ω ↦ ?_
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω]; exact (Set.mem_ofPred_eq.mp hω).le
      · rw [Set.indicator_of_notMem hω]; exact sub_nonneg.mpr (hmin (hWbar_mem ω))
    rw [integral_sub hint_f (integrable_const _), integral_const, probReal_univ, one_smul] at hmul
    nlinarith
  have hbad : P.real {ω | ζ / 9 < ‖Wbar ω - wMin‖} ≤ 1 / 3 := by
    refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans hmarkov
    change c < f (Wbar ω) - f wMin
    have hsq : (ζ / 9) ^ 2 < ‖Wbar ω - wMin‖ ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (Wbar ω - wMin)]) hω
    have hqg := strongConvexOn_quadratic_growth hconv hsc (fun w _ ↦ hgrad w) hwMin hmin
      (hWbar_mem ω)
    dsimp only [c]; linarith [mul_lt_mul_of_pos_left hsq (by positivity : 0 < κ / 2)]
  linarith [one_sub_le_measureReal_of_compl
    (show Set.univ ⊆ {ω | ζ / 9 < ‖Wbar ω - wMin‖} ∪ {ω | ‖Wbar ω - wMin‖ ≤ ζ / 9} from
      fun ω _ ↦ lt_or_ge (ζ / 9) ‖Wbar ω - wMin‖) hbad]

/-- **Corollary 3.16 (`cor:psgdBounds`, pre-update average, `main.tex` L2590–2713)**:
Under local strong convexity on $\mathcal{P} = \mathrm{projectionBall}(\hat{w}, \Lambda, \rho,
\alpha)$ with $w^\star \in \mathcal{P}$, any stochastic gradient sampler for `perturbedNLL` with
second moment $\le \mu_g^2$ and bias $\le \beta_g$ on $\mathcal{P}$ satisfies
$\Pr(\|\bar{w}_{\mathrm{pre}} - w_{\min}\| \le \zeta / 9) \ge 2/3$. -/
theorem cor_psgdBounds_preAvg {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {d T : ℕ} {ν : Fin T → Measure Ξ}
    [∀ t, IsProbabilityMeasure (ν t)] {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar wHat w0 wMin : EuclideanSpace ℝ (Fin d)}
    {SStar S : Set ℝ} {α Λ M ρ ε μ_g β_g ζ : ℝ}
    (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar)) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M) (hΛ : 0 < Λ) (hM : 0 < M)
    (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ)
    (hwStar : wStar ∈ projectionBall wHat Λ ρ α) (hε : 0 < ε)
    (hS_close : responseMarginalMass D wStar wStar SStar (symmDiff SStar S) ≤ ε)
    (hε_le : ε ≤ (1 / 3456 : ℝ) * (α ^ 17 * ρ ^ 30 / (Λ ^ 26 * M ^ 4)) *
      Real.exp (-(4320 * M ^ 4 * Λ ^ 2 / (ρ ^ 6 * α ^ 3))))
    (hw0 : w0 ∈ projectionBall wHat Λ ρ α) (hwMin : wMin ∈ projectionBall wHat Λ ρ α)
    (hmin : IsMinOn (perturbedNLL D wStar SStar S) (projectionBall wHat Λ ρ α) wMin)
    (hT : 1 ≤ T) (hζ : 0 < ζ) {G : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hG : Measurable (Function.uncurry G)) {ξ : Fin T → Ω → Ξ} (hindep : iIndepFun ξ P)
    (hξ_meas : ∀ t, Measurable (ξ t)) (hlaw : ∀ t, HasLaw (ξ t) (ν t) P)
    (hL2 : ∀ t, ∀ w ∈ projectionBall wHat Λ ρ α, MemLp (G w) 2 (ν t))
    (hsec : ∀ t, ∀ w ∈ projectionBall wHat Λ ρ α, ∫ z, ‖G w z‖ ^ 2 ∂(ν t) ≤ μ_g ^ 2)
    (hbias : ∀ t, ∀ w ∈ projectionBall wHat Λ ρ α,
      ‖(∫ z, G w z ∂(ν t)) - gradPerturbedNLL D wStar SStar S w‖ ≤ β_g)
    (hbudget : (μ_g ^ 2 / (2 * psgdLocalSCModulus α Λ M ρ * (T : ℝ))) * (1 + Real.log (T : ℝ)) +
        β_g * (12 * Λ / (ρ ^ 2 * α)) ≤
        (1 / 3 : ℝ) * ((psgdLocalSCModulus α Λ M ρ / 2) * (ζ / 9) ^ 2)) :
    (2 / 3 : ℝ) ≤ P.real {ω | ‖psgdOraclePreAvg (projectionBall wHat Λ ρ α)
      (psgdLocalSCModulus α Λ M ρ) w0 G (fun t ↦ ξ t ω) - wMin‖ ≤ ζ / 9} := by
  have hκ_pos := psgdLocalSCModulus_pos M hmass.1 hΛ hcons.1
  have hsc : StrongConvexOn (projectionBall wHat Λ ρ α) (psgdLocalSCModulus α Λ M ρ)
      (perturbedNLL D wStar SStar S) :=
    strongConvexOn_perturbedNLL_closedBall hS hSStar hSS hmass hmom hΛ hM hcons hwStar hε
      hS_close hε_le
  exact markov_quad_growth_two_thirds Metric.isClosed_closedBall (convex_closedBall _ _)
    (projectionBall_diam wHat Λ ρ α) hκ_pos hζ hsc
    (fun w ↦ hasGradientAt_perturbedNLL hS hSStar hSS hmom w) hwMin hmin
    ((measurable_psgdOraclePreAvg _ _ w0 hG).comp (Measurable.of_eval hξ_meas))
    (fun ω ↦ psgdOraclePreAvg_mem Metric.isClosed_closedBall (convex_closedBall _ _) _ hw0 G _ hT)
    ((psgdConvergence_oracle_preAvg Metric.isClosed_closedBall (convex_closedBall _ _)
      (12 * Λ / (ρ ^ 2 * α)) (psgdLocalSCModulus α Λ M ρ) μ_g β_g
      (projectionBall_diam wHat Λ ρ α) hκ_pos (convexOn_perturbedNLL hS hSStar hSS hmom)
      (fun w ↦ hasGradientAt_perturbedNLL hS hSStar hSS hmom w) hsc hw0 hwMin hT hG hindep
      hξ_meas hlaw hL2 hsec hbias).trans hbudget)

/-- **Corollary 3.16 (`cor:psgdBounds`, post-update average `alg:psgd` L2555)**:
Same constant-probability guarantee $\Pr(\|\bar{w}_{\mathrm{post}} - w_{\min}\| \le \zeta / 9)
\ge 2/3$ for the post-update average `psgdOraclePostAvg`. -/
theorem cor_psgdBounds_postAvg {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {d T : ℕ} {ν : Fin T → Measure Ξ}
    [∀ t, IsProbabilityMeasure (ν t)] {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar wHat w0 wMin : EuclideanSpace ℝ (Fin d)}
    {SStar S : Set ℝ} {α Λ M ρ ε μ_g β_g ζ : ℝ}
    (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar)) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M) (hΛ : 0 < Λ) (hM : 0 < M)
    (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ)
    (hwStar : wStar ∈ projectionBall wHat Λ ρ α) (hε : 0 < ε)
    (hS_close : responseMarginalMass D wStar wStar SStar (symmDiff SStar S) ≤ ε)
    (hε_le : ε ≤ (1 / 3456 : ℝ) * (α ^ 17 * ρ ^ 30 / (Λ ^ 26 * M ^ 4)) *
      Real.exp (-(4320 * M ^ 4 * Λ ^ 2 / (ρ ^ 6 * α ^ 3))))
    (hw0 : w0 ∈ projectionBall wHat Λ ρ α) (hwMin : wMin ∈ projectionBall wHat Λ ρ α)
    (hmin : IsMinOn (perturbedNLL D wStar SStar S) (projectionBall wHat Λ ρ α) wMin)
    (hT : 1 ≤ T) (hμ_g : 0 ≤ μ_g) (hζ : 0 < ζ)
    {G : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hG : Measurable (Function.uncurry G)) {ξ : Fin T → Ω → Ξ} (hindep : iIndepFun ξ P)
    (hξ_meas : ∀ t, Measurable (ξ t)) (hlaw : ∀ t, HasLaw (ξ t) (ν t) P)
    (hL2 : ∀ t, ∀ w ∈ projectionBall wHat Λ ρ α, MemLp (G w) 2 (ν t))
    (hsec : ∀ t, ∀ w ∈ projectionBall wHat Λ ρ α, ∫ z, ‖G w z‖ ^ 2 ∂(ν t) ≤ μ_g ^ 2)
    (hbias : ∀ t, ∀ w ∈ projectionBall wHat Λ ρ α,
      ‖(∫ z, G w z ∂(ν t)) - gradPerturbedNLL D wStar SStar S w‖ ≤ β_g)
    (hbudget : (μ_g ^ 2 / (2 * psgdLocalSCModulus α Λ M ρ * (T : ℝ))) * (1 + Real.log (T : ℝ)) +
        ((μ_g + β_g) * (12 * Λ / (ρ ^ 2 * α))) / (T : ℝ) + β_g * (12 * Λ / (ρ ^ 2 * α)) ≤
        (1 / 3 : ℝ) * ((psgdLocalSCModulus α Λ M ρ / 2) * (ζ / 9) ^ 2)) :
    (2 / 3 : ℝ) ≤ P.real {ω | ‖psgdOraclePostAvg (projectionBall wHat Λ ρ α)
      (psgdLocalSCModulus α Λ M ρ) w0 G (fun t ↦ ξ t ω) - wMin‖ ≤ ζ / 9} := by
  have hκ_pos := psgdLocalSCModulus_pos M hmass.1 hΛ hcons.1
  have hsc : StrongConvexOn (projectionBall wHat Λ ρ α) (psgdLocalSCModulus α Λ M ρ)
      (perturbedNLL D wStar SStar S) :=
    strongConvexOn_perturbedNLL_closedBall hS hSStar hSS hmass hmom hΛ hM hcons hwStar hε
      hS_close hε_le
  exact markov_quad_growth_two_thirds Metric.isClosed_closedBall (convex_closedBall _ _)
    (projectionBall_diam wHat Λ ρ α) hκ_pos hζ hsc
    (fun w ↦ hasGradientAt_perturbedNLL hS hSStar hSS hmom w) hwMin hmin
    ((measurable_psgdOraclePostAvg _ _ w0 hG).comp (Measurable.of_eval hξ_meas))
    (fun ω ↦ psgdOraclePostAvg_mem Metric.isClosed_closedBall (convex_closedBall _ _) _ hw0 G _ hT)
    ((psgdConvergence_oracle_postAvg Metric.isClosed_closedBall (convex_closedBall _ _)
      (12 * Λ / (ρ ^ 2 * α)) (psgdLocalSCModulus α Λ M ρ) μ_g β_g
      (projectionBall_diam wHat Λ ρ α) hκ_pos hμ_g (convexOn_perturbedNLL hS hSStar hSS hmom)
      (fun w ↦ hasGradientAt_perturbedNLL hS hSStar hSS hmom w) hsc hw0 hwMin hT hG hindep
      hξ_meas hlaw hL2 hsec hbias).trans hbudget)

/-- **Per-step runtime union bound (`cor:psgdBounds`, `main.tex` L2642–2665)**:
If for every $w \in \mathcal{P}$ a measurable step-runtime event holds with probability at least
$1 - \eta$ under $\nu_t$, then across all $T$ independent PSGD steps the event holds
simultaneously with probability at least $1 - T \eta$. -/
theorem measureReal_psgdOracle_stepTime_union_bound {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P] {d T : ℕ}
    {ν : Fin T → Measure Ξ} [∀ t, IsProbabilityMeasure (ν t)]
    {P_set : Set (EuclideanSpace ℝ (Fin d))} (hclosed : IsClosed P_set) (hconv : Convex ℝ P_set)
    (κ η : ℝ) {w0 : EuclideanSpace ℝ (Fin d)} (hw0 : w0 ∈ P_set)
    {G : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hG : Measurable (Function.uncurry G)) {ξ : Fin T → Ω → Ξ} (hindep : iIndepFun ξ P)
    (hξ_meas : ∀ t, Measurable (ξ t)) (hlaw : ∀ t, HasLaw (ξ t) (ν t) P)
    {goodStep : Set (EuclideanSpace ℝ (Fin d) × Ξ)} (hgood_meas : MeasurableSet goodStep)
    (hstep_prob : ∀ t : Fin T, ∀ w ∈ P_set, (ν t).real {z | (w, z) ∉ goodStep} ≤ η) :
    1 - (T : ℝ) * η ≤ P.real {ω | ∀ t : Fin T,
      (psgdOracleIterates P_set κ w0 G (fun i ↦ ξ i ω) t.1, ξ t ω) ∈ goodStep} := by
  have hstep_bad : ∀ t : Fin T, P.real {ω |
      (psgdOracleIterates P_set κ w0 G (fun i ↦ ξ i ω) t.1, ξ t ω) ∉ goodStep} ≤ η := fun t ↦ by
    set Wt : Ω → Euc d := fun ω ↦ psgdOracleIterates P_set κ w0 G (fun i ↦ ξ i ω) t.1
    obtain ⟨hWt_meas, hμW_prob, hprod_eq, hae_W⟩ :=
      psgdOracleIterates_step_law hclosed hconv κ hw0 hG hindep hξ_meas hlaw t
    change P.real ((fun ω ↦ (Wt ω, ξ t ω)) ⁻¹' goodStepᶜ) ≤ η
    rw [Measure.real, ← Measure.map_apply (hWt_meas.prodMk (hξ_meas t)) hgood_meas.compl,
      hprod_eq, Measure.prod_apply hgood_meas.compl]
    have hsect_meas := (measurable_measure_prodMk_left (ν := ν t) hgood_meas.compl).ennreal_toReal
    have hsect_int : Integrable (fun w ↦ (ν t).real (Prod.mk w ⁻¹' goodStepᶜ)) (P.map Wt) :=
      Integrable.of_mem_Icc 0 1 hsect_meas.aemeasurable
        (ae_of_all _ fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
    rw [show (∫⁻ w, ν t (Prod.mk w ⁻¹' goodStepᶜ) ∂(P.map Wt)).toReal =
        ∫ w, (ν t).real (Prod.mk w ⁻¹' goodStepᶜ) ∂(P.map Wt) by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ measureReal_nonneg)
        hsect_meas.aestronglyMeasurable]
      congr 1; exact lintegral_congr fun w ↦ by
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]]
    exact (integral_mono_ae hsect_int (integrable_const η)
      (hae_W.mono fun w hw ↦ hstep_prob t w hw)).trans_eq (by simp)
  have hbad_union : P.real {ω | ∃ t : Fin T,
      (psgdOracleIterates P_set κ w0 G (fun i ↦ ξ i ω) t.1, ξ t ω) ∉ goodStep} ≤ (T : ℝ) * η := by
    rw [show {ω | ∃ t : Fin T,
        (psgdOracleIterates P_set κ w0 G (fun i ↦ ξ i ω) t.1, ξ t ω) ∉ goodStep} =
        ⋃ t ∈ (Finset.univ : Finset (Fin T)),
          {ω | (psgdOracleIterates P_set κ w0 G (fun i ↦ ξ i ω) t.1, ξ t ω) ∉ goodStep} by
      ext ω; simp]
    exact (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun t _ ↦ hstep_bad t).trans_eq (by simp))
  exact one_sub_le_measureReal_of_compl (fun ω _ ↦ by
    by_cases h : ∀ t : Fin T, (psgdOracleIterates P_set κ w0 G (fun i ↦ ξ i ω) t.1, ξ t ω) ∈
        goodStep
    · exact Or.inr h
    · exact Or.inl (by push Not at h; exact h)) hbad_union

end PSGDBounds

/-! ### Section 4: Majority-ball boosting & Corollary 3.17 (`cor:psgdHighProbability`) -/

section MajorityBallBoosting
variable {d : ℕ}

/-- Majority-ball center predicate: at least $3/5$ of the $K$ candidates `pts` lie within
Euclidean distance $2 \zeta / 3$ of `pts ℓ`. -/
def isMajorityCenter {K : ℕ} (ζ : ℝ) (pts : Fin K → EuclideanSpace ℝ (Fin d))
    (ℓ : Fin K) : Prop :=
  3 * K ≤ 5 * (Finset.univ.filter fun i : Fin K ↦ ‖pts ℓ - pts i‖ ≤ 2 * ζ / 3).card

theorem isMajorityCenter_def {K : ℕ} (ζ : ℝ) (pts : Fin K → EuclideanSpace ℝ (Fin d))
    (ℓ : Fin K) : isMajorityCenter ζ pts ℓ ↔
      3 * K ≤ 5 * (Finset.univ.filter fun i : Fin K ↦ ‖pts ℓ - pts i‖ ≤ 2 * ζ / 3).card :=
  Iff.rfl

/-- Deterministic measurable majority-ball aggregator (`main.tex` L2714): returns the first point
`pts ℓ` (in `Fin K` order) whose closed ball of radius `2 * ζ / 3` contains at least `(3/5) * K`
of the candidates `pts 0, ..., pts (K - 1)`, defaulting to `pts 0` (or `0` when `K = 0`). -/
def majorityBallSelect {K : ℕ} (ζ : ℝ) (pts : Fin K → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (List.finRange K).foldr (fun ℓ acc ↦ @ite (EuclideanSpace ℝ (Fin d))
    (isMajorityCenter ζ pts ℓ) (Classical.propDecidable _) (pts ℓ) acc)
    (if hK : 0 < K then pts ⟨0, hK⟩ else 0)

private lemma foldr_majority_mem {K : ℕ} (ζ : ℝ) (pts : Fin K → Euc d) {P_set : Set (Euc d)}
    (hpts : ∀ i, pts i ∈ P_set) (l : List (Fin K)) {fb : Euc d} (hfb : fb ∈ P_set) :
    l.foldr (fun ℓ acc ↦ @ite (Euc d) (isMajorityCenter ζ pts ℓ)
      (Classical.propDecidable _) (pts ℓ) acc) fb ∈ P_set := by
  induction l with
  | nil => exact hfb
  | cons a rest ih => dsimp only [List.foldr_cons]; split_ifs <;> [exact hpts a; exact ih]

private lemma foldr_majority_spec {K : ℕ} (ζ : ℝ) (pts : Fin K → Euc d) (l : List (Fin K))
    (fb : Euc d) (hex : ∃ ℓ ∈ l, isMajorityCenter ζ pts ℓ) :
    ∃ ℓ ∈ l, l.foldr (fun ℓ' acc ↦ @ite (Euc d) (isMajorityCenter ζ pts ℓ')
      (Classical.propDecidable _) (pts ℓ') acc) fb = pts ℓ ∧ isMajorityCenter ζ pts ℓ := by
  induction l with
  | nil => obtain ⟨_, h, _⟩ := hex; simp at h
  | cons a rest ih =>
    dsimp only [List.foldr_cons]
    by_cases ha : isMajorityCenter ζ pts a
    · rw [ite_eq_left ha]; exact ⟨a, List.mem_cons_self, rfl, ha⟩
    · rw [ite_eq_right ha]
      obtain ⟨ℓ, hmem, heq, hℓ⟩ := ih (let ⟨ℓ, hm, hℓ⟩ := hex
        ⟨ℓ, (List.mem_cons.mp hm).resolve_left fun h ↦ ha (h ▸ hℓ), hℓ⟩)
      exact ⟨ℓ, List.mem_cons_of_mem a hmem, heq, hℓ⟩

private lemma measurableSet_majorityCenter {K : ℕ} (ζ : ℝ) (ℓ : Fin K) :
    MeasurableSet {pts : Fin K → Euc d | isMajorityCenter ζ pts ℓ} := by
  have heq : {pts : Fin K → Euc d | isMajorityCenter ζ pts ℓ} =
      ⋃ s ∈ (Finset.univ : Finset (Finset (Fin K))).filter (fun s ↦ 3 * K ≤ 5 * s.card),
        ⋂ i ∈ s, {pts : Fin K → Euc d | ‖pts ℓ - pts i‖ ≤ 2 * ζ / 3} := by
    ext pts; simp only [Set.mem_ofPred_eq, isMajorityCenter, Set.mem_iUnion, Set.mem_iInter,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨Finset.univ.filter fun i : Fin K ↦ ‖pts ℓ - pts i‖ ≤ 2 * ζ / 3, h,
        fun i hi ↦ (Finset.mem_filter.mp hi).2⟩,
      fun ⟨s, hs, hmem⟩ ↦ hs.trans (Nat.mul_le_mul_left 5 (Finset.card_le_card fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem i hi⟩))⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun _ _ ↦ Finset.measurableSet_biInter _ fun i _ ↦
    (isClosed_le ((continuous_apply ℓ).sub (continuous_apply i)).norm
      continuous_const).measurableSet

theorem majorityBallSelect_mem {K : ℕ} (hK : 1 ≤ K) (ζ : ℝ)
    {P_set : Set (EuclideanSpace ℝ (Fin d))} {pts : Fin K → EuclideanSpace ℝ (Fin d)}
    (hpts : ∀ i, pts i ∈ P_set) : majorityBallSelect ζ pts ∈ P_set :=
  foldr_majority_mem ζ pts hpts (List.finRange K)
    (by rw [dite_eq_left (by omega : 0 < K)]; exact hpts _)

theorem measurable_majorityBallSelect {K : ℕ} (ζ : ℝ) :
    Measurable (fun pts : Fin K → EuclideanSpace ℝ (Fin d) ↦ majorityBallSelect ζ pts) := by
  have hfb : Measurable (fun pts : Fin K → Euc d ↦ if hK : 0 < K then pts ⟨0, hK⟩ else 0) :=
    if hK : 0 < K then by simpa [hK] using measurable_pi_apply (⟨0, hK⟩ : Fin K)
    else by simp [hK]
  unfold majorityBallSelect
  induction (List.finRange K) with
  | nil => exact hfb
  | cons a rest ih =>
    exact Measurable.ite (measurableSet_majorityCenter ζ a) (measurable_pi_apply a) ih

/-- **Deterministic $3/5$-majority ball lemma (`main.tex` L2714)**:
If $K \ge 1$ and at least $\frac{3}{5} K$ candidates lie within $\zeta / 3$ of $w_{\min}$, then
`majorityBallSelect ζ pts` lies within $\zeta$ of $w_{\min}$. -/
theorem norm_majorityBallSelect_sub_le {K : ℕ} (hK : 1 ≤ K) {ζ : ℝ}
    {pts : Fin K → EuclideanSpace ℝ (Fin d)} {wMin : EuclideanSpace ℝ (Fin d)}
    (hgood : 3 * K ≤ 5 * (Finset.univ.filter fun i : Fin K ↦ ‖pts i - wMin‖ ≤ ζ / 3).card) :
    ‖majorityBallSelect ζ pts - wMin‖ ≤ ζ := by
  set G : Finset (Fin K) := Finset.univ.filter fun i : Fin K ↦ ‖pts i - wMin‖ ≤ ζ / 3
  obtain ⟨ℓ₀, hℓ₀⟩ := Finset.card_pos.mp (by omega : 0 < G.card)
  have hex : ∃ ℓ ∈ List.finRange K, isMajorityCenter ζ pts ℓ :=
    ⟨ℓ₀, List.mem_finRange ℓ₀, hgood.trans (Nat.mul_le_mul_left 5
      (Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have htr := (norm_sub_le (pts ℓ₀ - wMin) (pts i - wMin)).trans
          (add_le_add (Finset.mem_filter.mp hℓ₀).2 (Finset.mem_filter.mp hi).2)
        rw [show (pts ℓ₀ - wMin) - (pts i - wMin) = pts ℓ₀ - pts i by abel] at htr; linarith⟩))⟩
  obtain ⟨ℓ, _, heq, hℓ_maj⟩ := foldr_majority_spec ζ pts (List.finRange K) _ hex
  rw [majorityBallSelect, heq]
  set B : Finset (Fin K) := Finset.univ.filter fun i : Fin K ↦ ‖pts ℓ - pts i‖ ≤ 2 * ζ / 3
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (G ∩ B).card by
    have hunion : (G ∪ B).card ≤ K := (Finset.card_le_univ _).trans_eq (Fintype.card_fin K)
    have hinc := Finset.card_union_add_card_inter G B
    change 3 * K ≤ 5 * B.card at hℓ_maj; omega)
  have hjG := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
  have hjB := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
  linarith [(norm_sub_le_norm_sub_add_norm_sub (pts ℓ) (pts j) wMin).trans (add_le_add hjB hjG)]

/-- **Multiplicative Chernoff boosting (`cor:psgdHighProbability`, `main.tex` L2714–2743)**:
Given $K \ge 1$ mutually independent candidate estimators `pts i` each satisfying
$\Pr(\|\text{pts}_i - w_{\min}\| \le \zeta / 3) \ge 2/3$, if $300 \log(2/\delta) \le K$ then
$\Pr(\|\text{majorityBallSelect}(\zeta, \text{pts}) - w_{\min}\| \le \zeta) \ge 1 - \delta / 2$. -/
theorem measureReal_majorityBallSelect_le_ge_one_sub_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (hK : 1 ≤ K) {ζ δ : ℝ} (hδ : 0 < δ)
    {wMin : EuclideanSpace ℝ (Fin d)} {pts : Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hindep : iIndepFun pts P) (hmeas : ∀ i, Measurable (pts i))
    (hprob : ∀ i : Fin K, (2 / 3 : ℝ) ≤ P.real {ω | ‖pts i ω - wMin‖ ≤ ζ / 3})
    (hK_log : 300 * Real.log (2 / δ) ≤ (K : ℝ)) :
    1 - δ / 2 ≤ P.real {ω | ‖majorityBallSelect ζ (fun i ↦ pts i ω) - wMin‖ ≤ ζ} := by
  let goodBall : Set (Euc d) := {v | ‖v - wMin‖ ≤ ζ / 3}
  have hgood_meas : MeasurableSet goodBall :=
    (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
  let ind : Euc d → ℝ := goodBall.indicator fun _ ↦ (1 : ℝ)
  have hind_meas : Measurable ind := measurable_const.indicator hgood_meas
  let Y : Fin K → Ω → ℝ := fun i ω ↦ ind (pts i ω)
  have hY_int : ∀ i : Fin K, (2 / 3 : ℝ) ≤ P[Y i] := fun i ↦ by
    have hfn : Y i = ({ω | ‖pts i ω - wMin‖ ≤ ζ / 3} : Set Ω).indicator fun _ ↦ (1 : ℝ) := by
      ext ω; by_cases h : ‖pts i ω - wMin‖ ≤ ζ / 3 <;> simp [Y, ind, goodBall, h]
    have hset_m : MeasurableSet {ω | ‖pts i ω - wMin‖ ≤ ζ / 3} := hmeas i hgood_meas
    rw [hfn, integral_indicator hset_m, setIntegral_const, smul_eq_mul, mul_one]; exact hprob i
  set m : ℝ := ∑ i : Fin K, P[Y i]
  have hm_ge : (2 / 3 : ℝ) * (K : ℝ) ≤ m :=
    (by simp [mul_comm] : (2 / 3 : ℝ) * (K : ℝ) = ∑ _i : Fin K, (2 / 3 : ℝ)).le.trans
      (Finset.sum_le_sum fun i _ ↦ hY_int i)
  have hchernoff := (hindep.comp (fun _ ↦ ind)
    (fun _ ↦ hind_meas)).measureReal_sum_le_one_sub_mul_le_exp (s := Finset.univ)
    (δ := (1 / 10 : ℝ)) (fun i _ ↦ (hind_meas.comp (hmeas i)).aemeasurable)
    (fun i _ ↦ ae_of_all _ fun ω ↦ by by_cases h : pts i ω ∈ goodBall <;> simp [ind, h])
    (by norm_num)
  have hchernoff' : P.real {ω | ∑ i : Fin K, Y i ω ≤ (1 - (1 / 10 : ℝ)) * m} ≤
      Real.exp (-m * (1 / 10 : ℝ) ^ 2 / 2) := by simpa [m, Y, Function.comp_def] using hchernoff
  have hexp_le : Real.exp (-m * (1 / 10 : ℝ) ^ 2 / 2) ≤ δ / 2 := by
    have hlog : Real.log (2 / δ) ≤ m * (1 / 10 : ℝ) ^ 2 / 2 := by linarith
    calc Real.exp (-m * (1 / 10 : ℝ) ^ 2 / 2) ≤ Real.exp (-Real.log (2 / δ)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = δ / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hbad_sub : {ω | ζ < ‖majorityBallSelect ζ (fun i ↦ pts i ω) - wMin‖} ⊆
      {ω | ∑ i : Fin K, Y i ω ≤ (1 - (1 / 10 : ℝ)) * m} := fun ω hω ↦ by
    change ∑ i : Fin K, Y i ω ≤ (1 - (1 / 10 : ℝ)) * m
    have hsum_eq : ∑ i : Fin K, Y i ω =
        ((Finset.univ.filter fun i : Fin K ↦ ‖pts i ω - wMin‖ ≤ ζ / 3).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        by_cases h : ‖pts i ω - wMin‖ ≤ ζ / 3 <;> simp [Y, ind, goodBall, h]
    have hlt_real : (5 : ℝ) * ((Finset.univ.filter fun i : Fin K ↦
        ‖pts i ω - wMin‖ ≤ ζ / 3).card : ℝ) < (3 : ℝ) * (K : ℝ) := by
      exact_mod_cast lt_of_not_ge fun h ↦ not_le_of_gt hω (norm_majorityBallSelect_sub_le hK h)
    rw [hsum_eq]; nlinarith
  exact one_sub_le_measureReal_of_compl (fun ω _ ↦ lt_or_ge ζ _)
    (((measureReal_mono hbad_sub (measure_ne_top P _)).trans hchernoff').trans hexp_le)

private lemma boost_from_ninth {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {K T : ℕ} {P_set : Set (Euc d)} {ζ δ : ℝ}
    {wMin : Euc d} (hK : 1 ≤ K) (hζ : 0 < ζ) (hδ : 0 < δ)
    (hK_log : 300 * Real.log (2 / δ) ≤ (K : ℝ)) {agg : (Fin T → Ξ) → Euc d}
    (hagg_meas : Measurable agg) (hagg_mem : ∀ z, agg z ∈ P_set)
    {ξ : Fin K → Fin T → Ω → Ξ} (hξ_meas : ∀ k t, Measurable (ξ k t))
    (hindep_runs : iIndepFun (fun (k : Fin K) (ω : Ω) (t : Fin T) ↦ ξ k t ω) P)
    (hprob9 : ∀ k : Fin K, (2 / 3 : ℝ) ≤ P.real {ω | ‖agg (fun t ↦ ξ k t ω) - wMin‖ ≤ ζ / 9}) :
    let wBar : Ω → Euc d := fun ω ↦ majorityBallSelect ζ (fun k ↦ agg (fun t ↦ ξ k t ω))
    (∀ ω, wBar ω ∈ P_set) ∧ 1 - δ / 2 ≤ P.real {ω | ‖wBar ω - wMin‖ ≤ ζ} :=
  ⟨fun _ ↦ majorityBallSelect_mem hK ζ fun k ↦ hagg_mem _,
    measureReal_majorityBallSelect_le_ge_one_sub_half hK hδ
      (hindep_runs.comp (fun _ ↦ agg) (fun _ ↦ hagg_meas))
      (fun k ↦ hagg_meas.comp (Measurable.of_eval (hξ_meas k)))
      (fun k ↦ (hprob9 k).trans (measureReal_mono (fun ω (hω : ‖agg (fun t ↦ ξ k t ω) - wMin‖ ≤
        ζ / 9) ↦ show ‖agg (fun t ↦ ξ k t ω) - wMin‖ ≤ ζ / 3 by linarith) (measure_ne_top P _)))
      hK_log⟩

/-- **Corollary 3.17 (`cor:psgdHighProbability`, pre-update boosted PSGD, `main.tex` L2717–2765)**:
Running $K \ge 300 \log(2/\delta)$ independent repetitions of $T$-step PSGD (`psgdOraclePreAvg`)
and aggregating via `majorityBallSelect` yields $\bar{w} \in \mathcal{P}$ with
$\Pr(\|\bar{w} - w_{\min}\| \le \zeta) \ge 1 - \delta / 2$. -/
theorem cor_psgdHighProbability_preAvg {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {K T : ℕ} {ν : Fin K → Fin T → Measure Ξ}
    [∀ k t, IsProbabilityMeasure (ν k t)] {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar wHat w0 wMin : EuclideanSpace ℝ (Fin d)}
    {SStar S : Set ℝ} {α Λ M ρ ε μ_g β_g ζ δ : ℝ} (hS : MeasurableSet S)
    (hSStar : MeasurableSet SStar) (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar))
    (hmass : HasSurvivalMass D wStar SStar α) (hmom : HasFeatureMomentBounds D Λ M)
    (hΛ : 0 < Λ) (hM : 0 < M) (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ)
    (hwStar : wStar ∈ projectionBall wHat Λ ρ α) (hε : 0 < ε)
    (hS_close : responseMarginalMass D wStar wStar SStar (symmDiff SStar S) ≤ ε)
    (hε_le : ε ≤ (1 / 3456 : ℝ) * (α ^ 17 * ρ ^ 30 / (Λ ^ 26 * M ^ 4)) *
      Real.exp (-(4320 * M ^ 4 * Λ ^ 2 / (ρ ^ 6 * α ^ 3))))
    (hw0 : w0 ∈ projectionBall wHat Λ ρ α) (hwMin : wMin ∈ projectionBall wHat Λ ρ α)
    (hmin : IsMinOn (perturbedNLL D wStar SStar S) (projectionBall wHat Λ ρ α) wMin)
    (hK : 1 ≤ K) (hT : 1 ≤ T) (hζ : 0 < ζ) (hδ : 0 < δ)
    (hK_log : 300 * Real.log (2 / δ) ≤ (K : ℝ))
    {G : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hG : Measurable (Function.uncurry G)) {ξ : Fin K → Fin T → Ω → Ξ}
    (hξ_meas : ∀ k t, Measurable (ξ k t))
    (hindep_runs : iIndepFun (fun (k : Fin K) (ω : Ω) (t : Fin T) ↦ ξ k t ω) P)
    (hindep_steps : ∀ k : Fin K, iIndepFun (ξ k) P) (hlaw : ∀ k t, HasLaw (ξ k t) (ν k t) P)
    (hL2 : ∀ k t, ∀ w ∈ projectionBall wHat Λ ρ α, MemLp (G w) 2 (ν k t))
    (hsec : ∀ k t, ∀ w ∈ projectionBall wHat Λ ρ α, ∫ z, ‖G w z‖ ^ 2 ∂(ν k t) ≤ μ_g ^ 2)
    (hbias : ∀ k t, ∀ w ∈ projectionBall wHat Λ ρ α,
      ‖(∫ z, G w z ∂(ν k t)) - gradPerturbedNLL D wStar SStar S w‖ ≤ β_g)
    (hbudget : (μ_g ^ 2 / (2 * psgdLocalSCModulus α Λ M ρ * (T : ℝ))) * (1 + Real.log (T : ℝ)) +
        β_g * (12 * Λ / (ρ ^ 2 * α)) ≤
        (1 / 3 : ℝ) * ((psgdLocalSCModulus α Λ M ρ / 2) * (ζ / 9) ^ 2)) :
    let wBar : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      majorityBallSelect ζ (fun k ↦ psgdOraclePreAvg (projectionBall wHat Λ ρ α)
        (psgdLocalSCModulus α Λ M ρ) w0 G (fun t ↦ ξ k t ω))
    (∀ ω, wBar ω ∈ projectionBall wHat Λ ρ α) ∧ 1 - δ / 2 ≤ P.real {ω | ‖wBar ω - wMin‖ ≤ ζ} :=
  boost_from_ninth hK hζ hδ hK_log (measurable_psgdOraclePreAvg _ _ w0 hG)
    (fun _ ↦ psgdOraclePreAvg_mem Metric.isClosed_closedBall (convex_closedBall _ _) _ hw0 G _ hT)
    hξ_meas hindep_runs fun k ↦ cor_psgdBounds_preAvg hS hSStar hSS hmass hmom hΛ hM hcons hwStar
      hε hS_close hε_le hw0 hwMin hmin hT hζ hG (hindep_steps k) (hξ_meas k) (hlaw k) (hL2 k)
      (hsec k) (hbias k) hbudget

/-- **Corollary 3.17 (`cor:psgdHighProbability`, post-update boosted PSGD `alg:psgd` L2555)**:
Same high-probability guarantee $\Pr(\|\bar{w} - w_{\min}\| \le \zeta) \ge 1 - \delta / 2$ for
`psgdOraclePostAvg` aggregated via `majorityBallSelect`. -/
theorem cor_psgdHighProbability_postAvg {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {K T : ℕ} {ν : Fin K → Fin T → Measure Ξ}
    [∀ k t, IsProbabilityMeasure (ν k t)] {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar wHat w0 wMin : EuclideanSpace ℝ (Fin d)}
    {SStar S : Set ℝ} {α Λ M ρ ε μ_g β_g ζ δ : ℝ} (hS : MeasurableSet S)
    (hSStar : MeasurableSet SStar) (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar))
    (hmass : HasSurvivalMass D wStar SStar α) (hmom : HasFeatureMomentBounds D Λ M)
    (hΛ : 0 < Λ) (hM : 0 < M) (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ)
    (hwStar : wStar ∈ projectionBall wHat Λ ρ α) (hε : 0 < ε)
    (hS_close : responseMarginalMass D wStar wStar SStar (symmDiff SStar S) ≤ ε)
    (hε_le : ε ≤ (1 / 3456 : ℝ) * (α ^ 17 * ρ ^ 30 / (Λ ^ 26 * M ^ 4)) *
      Real.exp (-(4320 * M ^ 4 * Λ ^ 2 / (ρ ^ 6 * α ^ 3))))
    (hw0 : w0 ∈ projectionBall wHat Λ ρ α) (hwMin : wMin ∈ projectionBall wHat Λ ρ α)
    (hmin : IsMinOn (perturbedNLL D wStar SStar S) (projectionBall wHat Λ ρ α) wMin)
    (hK : 1 ≤ K) (hT : 1 ≤ T) (hμ_g : 0 ≤ μ_g) (hζ : 0 < ζ) (hδ : 0 < δ)
    (hK_log : 300 * Real.log (2 / δ) ≤ (K : ℝ))
    {G : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hG : Measurable (Function.uncurry G)) {ξ : Fin K → Fin T → Ω → Ξ}
    (hξ_meas : ∀ k t, Measurable (ξ k t))
    (hindep_runs : iIndepFun (fun (k : Fin K) (ω : Ω) (t : Fin T) ↦ ξ k t ω) P)
    (hindep_steps : ∀ k : Fin K, iIndepFun (ξ k) P) (hlaw : ∀ k t, HasLaw (ξ k t) (ν k t) P)
    (hL2 : ∀ k t, ∀ w ∈ projectionBall wHat Λ ρ α, MemLp (G w) 2 (ν k t))
    (hsec : ∀ k t, ∀ w ∈ projectionBall wHat Λ ρ α, ∫ z, ‖G w z‖ ^ 2 ∂(ν k t) ≤ μ_g ^ 2)
    (hbias : ∀ k t, ∀ w ∈ projectionBall wHat Λ ρ α,
      ‖(∫ z, G w z ∂(ν k t)) - gradPerturbedNLL D wStar SStar S w‖ ≤ β_g)
    (hbudget : (μ_g ^ 2 / (2 * psgdLocalSCModulus α Λ M ρ * (T : ℝ))) * (1 + Real.log (T : ℝ)) +
        ((μ_g + β_g) * (12 * Λ / (ρ ^ 2 * α))) / (T : ℝ) + β_g * (12 * Λ / (ρ ^ 2 * α)) ≤
        (1 / 3 : ℝ) * ((psgdLocalSCModulus α Λ M ρ / 2) * (ζ / 9) ^ 2)) :
    let wBar : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      majorityBallSelect ζ (fun k ↦ psgdOraclePostAvg (projectionBall wHat Λ ρ α)
        (psgdLocalSCModulus α Λ M ρ) w0 G (fun t ↦ ξ k t ω))
    (∀ ω, wBar ω ∈ projectionBall wHat Λ ρ α) ∧ 1 - δ / 2 ≤ P.real {ω | ‖wBar ω - wMin‖ ≤ ζ} :=
  boost_from_ninth hK hζ hδ hK_log (measurable_psgdOraclePostAvg _ _ w0 hG)
    (fun _ ↦ psgdOraclePostAvg_mem Metric.isClosed_closedBall (convex_closedBall _ _) _ hw0 G _ hT)
    hξ_meas hindep_runs fun k ↦ cor_psgdBounds_postAvg hS hSStar hSS hmass hmom hΛ hM hcons hwStar
      hε hS_close hε_le hw0 hwMin hmin hT hμ_g hζ hG (hindep_steps k) (hξ_meas k) (hlaw k) (hL2 k)
      (hsec k) (hbias k) hbudget

end MajorityBallBoosting
end Papers.arxiv_2602_12534
end
