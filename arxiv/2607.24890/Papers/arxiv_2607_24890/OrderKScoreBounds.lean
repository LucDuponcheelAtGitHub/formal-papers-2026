module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul W. Vos, "A New Look at the Classical
   Estimation Problem", arXiv:2607.24890v1, https://arxiv.org/abs/2607.24890. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24890.ScoreBounds

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Higher-Order Score Regularity and Subspace Inclusions

Formalization in Lean with standard axioms of the $k$-th-order regularity conditions ($1_k$–$3_k$),
higher-score subspace inclusion $W_\theta^{(k)} \subseteq W_\theta$, and order-$k$ expectation
differentiation and Bhattacharya bounds (Statement 11E) from Sections 4.1 and
5.1 of Paul W. Vos, *A New Look at the Classical Estimation Problem*
(`arXiv:2607.24890v2`).

## Main declarations

- `Papers.arxiv_2607_24890.IsOrderKScoreDomAt`,
  `Papers.arxiv_2607_24890.HasOrderKScoreRegularity`,
  `Papers.arxiv_2607_24890.isOrderKScoreDomAt_one_iff`,
  `Papers.arxiv_2607_24890.hasOrderKScoreRegularity_one_iff`: $k$-th-order dominated score
  regularity predicates and first-order equivalence.
- `Papers.arxiv_2607_24890.memLp_higherScore`,
  `Papers.arxiv_2607_24890.higherScoreSeq`,
  `Papers.arxiv_2607_24890.higherScoreSeq_ae_eq`,
  `Papers.arxiv_2607_24890.higherScoreSeq_one_eq_densityScoreLp`: $L^2(P_\theta)$ higher-score
  sequence.
- `Papers.arxiv_2607_24890.hasDerivAt_iteratedDeriv_integral_of_orderKScoreDomAt`,
  `Papers.arxiv_2607_24890.contDiffOn_integral_of_orderKScoreDomAt`: $k$-fold parametric
  differentiation and $C^k$ regularity of $\theta \mapsto \mathbb{E}_\theta[t]$.
- `Papers.arxiv_2607_24890.higherScore_mem_likelihoodRatioSpan`,
  `Papers.arxiv_2607_24890.scoreSpan_higherScore_le_likelihoodRatioSpan`,
  `Papers.arxiv_2607_24890.statement11E_differentiable_and_bhattacharya`: inclusion
  $W_\theta^{(k)} \subseteq W_\theta$, projection invariance across $U_g$, and order-$k$
  Bhattacharya bounds.

## Source correspondence

- `NewLookAtClassicalEstimation.tex`:
  - Section 4.1 (`\label{subsec:L13}`, lines 763–788): higher-score subspaces
    $W_\theta^{(k)} \subseteq W_\theta$ and Bhattacharya bounds.
  - Section 5.1 (`\label{subsec:L16}`, lines 1164–1168): $k$-th-order Conditions $1_k$–$3_k$
    and Statement 11E.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2607_24890

section OrderKRegularityAndSubspaceInclusion

variable {S : Type*} [MeasurableSpace S]

/-- Dominated likelihood-derivative regularity of order $k$ at $\theta \in \Theta$: all derivatives
of $\delta \mapsto \ell_\delta(s)$ up to order $k$ on a closed neighborhood of $\theta$ are
dominated by $M(s) \ell_\theta(s)$ with $M \in L^2(P_\theta)$. -/
@[expose] def IsOrderKScoreDomAt (P : ℝ → Measure S) (Θ : Set ℝ) (ℓ : ℝ → S → ℝ)
    (k : ℕ) (θ : ℝ) : Prop :=
  ∃ ε > 0, Metric.closedBall θ ε ⊆ Θ ∧ ∃ M : S → ℝ, Measurable M ∧ MemLp M 2 (P θ) ∧
    ∀ j ∈ Finset.Icc 1 k, ∀ δ ∈ Metric.closedBall θ ε, ∀ s,
      |iteratedDeriv j (fun u ↦ ℓ u s) δ| ≤ M s * ℓ θ s

/-- Definitional unfolding of `IsOrderKScoreDomAt`. -/
lemma isOrderKScoreDomAt_def (P : ℝ → Measure S) (Θ : Set ℝ) (ℓ : ℝ → S → ℝ) (k : ℕ) (θ : ℝ) :
    IsOrderKScoreDomAt P Θ ℓ k θ = (∃ ε > 0, Metric.closedBall θ ε ⊆ Θ ∧ ∃ M : S → ℝ,
      Measurable M ∧ MemLp M 2 (P θ) ∧ ∀ j ∈ Finset.Icc 1 k, ∀ δ ∈ Metric.closedBall θ ε, ∀ s,
        |iteratedDeriv j (fun u ↦ ℓ u s) δ| ≤ M s * ℓ θ s) := rfl

/-- Equivalence characterization of `IsOrderKScoreDomAt`. -/
@[simp, grind =] theorem isOrderKScoreDomAt_iff {P : ℝ → Measure S} {Θ : Set ℝ} {ℓ : ℝ → S → ℝ}
    {k : ℕ} {θ : ℝ} : IsOrderKScoreDomAt P Θ ℓ k θ ↔
      ∃ ε > 0, Metric.closedBall θ ε ⊆ Θ ∧ ∃ M : S → ℝ, Measurable M ∧ MemLp M 2 (P θ) ∧
        ∀ j ∈ Finset.Icc 1 k, ∀ δ ∈ Metric.closedBall θ ε, ∀ s,
          |iteratedDeriv j (fun u ↦ ℓ u s) δ| ≤ M s * ℓ θ s := Iff.rfl

/-- Equivalence between `IsOrderKScoreDomAt` at order $1$ and `IsScoreDomAt`. -/
theorem isOrderKScoreDomAt_one_iff {P : ℝ → Measure S} {Θ : Set ℝ} {ℓ : ℝ → S → ℝ} {θ : ℝ} :
    IsOrderKScoreDomAt P Θ ℓ 1 θ ↔ IsScoreDomAt P Θ ℓ θ := by
  simp only [isOrderKScoreDomAt_iff, isScoreDomAt_iff, Finset.mem_Icc]
  refine ⟨fun ⟨ε, hε, hball, M, hMm, hMlp, hM⟩ ↦ ⟨ε, hε, hball, M, hMm, hMlp, fun δ hδ s ↦ ?_⟩,
    fun ⟨ε, hε, hball, M, hMm, hMlp, hM⟩ ↦ ⟨ε, hε, hball, M, hMm, hMlp, fun j hj δ hδ s ↦ ?_⟩⟩
  · simpa only [iteratedDeriv_one] using hM 1 ⟨le_rfl, le_rfl⟩ δ hδ s
  · obtain rfl : j = 1 := Nat.le_antisymm hj.2 hj.1
    simpa only [iteratedDeriv_one] using hM δ hδ s

/-- Downward monotonicity of `IsOrderKScoreDomAt` in the derivative order $k$. -/
theorem IsOrderKScoreDomAt.mono {P : ℝ → Measure S} {Θ : Set ℝ} {ℓ : ℝ → S → ℝ} {j k : ℕ}
    {θ : ℝ} (hdom : IsOrderKScoreDomAt P Θ ℓ k θ) (hjk : j ≤ k) :
    IsOrderKScoreDomAt P Θ ℓ j θ := by
  obtain ⟨ε, hε, hball, M, hMm, hMlp, hM⟩ := hdom
  exact ⟨ε, hε, hball, M, hMm, hMlp, fun i hi δ hδ s ↦
    hM i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans hjk⟩)
      δ hδ s⟩

/-- Order-$k$ dominated regularity entails first-order `IsScoreDomAt` whenever $1 \le k$. -/
theorem IsOrderKScoreDomAt.to_scoreDomAt {P : ℝ → Measure S} {Θ : Set ℝ} {ℓ : ℝ → S → ℝ}
    {k : ℕ} {θ : ℝ} (hdom : IsOrderKScoreDomAt P Θ ℓ k θ) (hk : 1 ≤ k) :
    IsScoreDomAt P Θ ℓ θ := isOrderKScoreDomAt_one_iff.mp (hdom.mono hk)

/-- Full order-$k$ score regularity on $\Theta$: positive $C^k$ densities, locally $L^2$-dominated
derivatives up to order $k$, and strictly positive Fisher information. -/
@[expose] def HasOrderKScoreRegularity (P : ℝ → Measure S) (μ : Measure S)
    (Θ : Set ℝ) (ℓ : ℝ → S → ℝ) (k : ℕ) : Prop :=
  HasSmoothDensityFamily P μ Θ ℓ ∧ (∀ s, ContDiffOn ℝ k (fun δ ↦ ℓ δ s) Θ) ∧
    (∀ θ ∈ Θ, IsOrderKScoreDomAt P Θ ℓ k θ) ∧ ∀ θ ∈ Θ, 0 < (fisherInfo P θ).toReal

/-- Definitional unfolding of `HasOrderKScoreRegularity`. -/
lemma hasOrderKScoreRegularity_def (P : ℝ → Measure S) (μ : Measure S)
    (Θ : Set ℝ) (ℓ : ℝ → S → ℝ) (k : ℕ) : HasOrderKScoreRegularity P μ Θ ℓ k =
      (HasSmoothDensityFamily P μ Θ ℓ ∧ (∀ s, ContDiffOn ℝ k (fun δ ↦ ℓ δ s) Θ) ∧
        (∀ θ ∈ Θ, IsOrderKScoreDomAt P Θ ℓ k θ) ∧ ∀ θ ∈ Θ, 0 < (fisherInfo P θ).toReal) := rfl

/-- Characterization of `HasOrderKScoreRegularity`. -/
@[simp, grind =] theorem hasOrderKScoreRegularity_iff {P : ℝ → Measure S} {μ : Measure S}
    {Θ : Set ℝ} {ℓ : ℝ → S → ℝ} {k : ℕ} : HasOrderKScoreRegularity P μ Θ ℓ k ↔
      HasSmoothDensityFamily P μ Θ ℓ ∧ (∀ s, ContDiffOn ℝ k (fun δ ↦ ℓ δ s) Θ) ∧
        (∀ θ ∈ Θ, IsOrderKScoreDomAt P Θ ℓ k θ) ∧
        ∀ θ ∈ Θ, 0 < (fisherInfo P θ).toReal := Iff.rfl

/-- Equivalence between `HasOrderKScoreRegularity` of order $1$ and `HasScoreRegularity`. -/
theorem hasOrderKScoreRegularity_one_iff {P : ℝ → Measure S} {μ : Measure S}
    {Θ : Set ℝ} {ℓ : ℝ → S → ℝ} :
    HasOrderKScoreRegularity P μ Θ ℓ 1 ↔ HasScoreRegularity P μ Θ ℓ := by
  simp only [hasOrderKScoreRegularity_iff, hasScoreRegularity_iff, isScoreDomFamily_iff]
  refine ⟨fun ⟨hsm, _, hdom, hI⟩ ↦ ⟨⟨hsm, fun θ hθ ↦ isOrderKScoreDomAt_one_iff.mp (hdom θ hθ)⟩,
      hI⟩,
    fun ⟨⟨hsm, hdom⟩, hI⟩ ↦ ⟨hsm, hsm.2.2.2.2.2.2,
      fun θ hθ ↦ isOrderKScoreDomAt_one_iff.mpr (hdom θ hθ), hI⟩⟩

/-- Order-$k$ regularity ($1 \le k$) yields first-order `HasScoreRegularity`. -/
theorem HasOrderKScoreRegularity.to_hasScoreRegularity {P : ℝ → Measure S} {μ : Measure S}
    {Θ : Set ℝ} {ℓ : ℝ → S → ℝ} {k : ℕ} (hreg : HasOrderKScoreRegularity P μ Θ ℓ k)
    (hk : 1 ≤ k) : HasScoreRegularity P μ Θ ℓ :=
  ⟨⟨hreg.1, fun θ hθ ↦ (hreg.2.2.1 θ hθ).to_scoreDomAt hk⟩, hreg.2.2.2⟩

/-- Square-integrability of `higherScore ℓ j θ` under $P_\theta$ for all $j \le k$. -/
theorem memLp_higherScore {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ) {k j : ℕ} (hjk : j ≤ k)
    (hck : ∀ s, ContDiffOn ℝ k (fun δ ↦ ℓ δ s) Θ) {θ : ℝ} (hθ : θ ∈ Θ)
    (hdom : IsOrderKScoreDomAt P Θ ℓ k θ) : MemLp (higherScore ℓ j θ) 2 (P θ) := by
  have : IsProbabilityMeasure (P θ) := hsm.2.2.2.1 θ hθ
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · exact (memLp_const (1 : ℝ)).ae_eq (ae_of_all _ fun s ↦
      (higherScore_zero (hsm.2.2.2.2.2.1 θ hθ s).ne').symm)
  · obtain ⟨ε, hε, _, M, _, hM_lp, hM_bd⟩ := hdom
    have hmeas := (measurable_higherScore hsm.1 hθ hsm.2.2.2.2.1
      (fun s ↦ (hck s).of_le (by exact_mod_cast hjk)))
    refine hM_lp.norm.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, higherScore_def, abs_div,
      abs_of_pos (hsm.2.2.2.2.2.1 θ hθ s), div_le_iff₀ (hsm.2.2.2.2.2.1 θ hθ s)]
    exact (hM_bd j (Finset.mem_Icc.mpr ⟨hj_pos, hjk⟩) θ (Metric.mem_closedBall_self hε.le) s).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (hsm.2.2.2.2.2.1 θ hθ s).le)

/-- Canonical $L^2(P_\theta)$ sequence representing the higher scores $\gamma_\theta^{(j)}$. -/
noncomputable def higherScoreSeq (P : ℝ → Measure S) (ℓ : ℝ → S → ℝ) (θ : ℝ)
    (j : ℕ) : Lp ℝ 2 (P θ) := by
  classical
  exact if hj : MemLp (higherScore ℓ j θ) 2 (P θ) then hj.toLp (higherScore ℓ j θ) else 0

/-- Almost-everywhere representation of `higherScoreSeq`. -/
theorem higherScoreSeq_ae_eq {P : ℝ → Measure S} {ℓ : ℝ → S → ℝ} {θ : ℝ} {j : ℕ}
    (hj : MemLp (higherScore ℓ j θ) 2 (P θ)) :
    (higherScoreSeq P ℓ θ j : S → ℝ) =ᵐ[P θ] higherScore ℓ j θ := by
  rw [higherScoreSeq, dite_eq_left hj]
  exact hj.coeFn_toLp

/-- At order $1$, `higherScoreSeq` agrees with `densityScoreLp`. -/
theorem higherScoreSeq_one_eq_densityScoreLp {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ) {θ : ℝ} (hθ : θ ∈ Θ)
    (hdom : IsScoreDomAt P Θ ℓ θ) :
    higherScoreSeq P ℓ θ 1 = densityScoreLp hsm hθ hdom := by
  rw [higherScoreSeq, dite_eq_left (memLp_higherScore_one hsm hθ hdom), densityScoreLp_def]

/-- Local $k$-fold parametric differentiation under `IsOrderKScoreDomAt` for any
$t \in L^2(P_\theta)$. -/
theorem hasDerivAt_iteratedDeriv_integral_of_orderKScoreDomAt {P : ℝ → Measure S} {μ : Measure S}
    {Θ : Set ℝ} {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ) {k : ℕ} (hk : 1 ≤ k)
    (hck : ∀ s, ContDiffOn ℝ k (fun δ ↦ ℓ δ s) Θ) {θ : ℝ} (hθ : θ ∈ Θ)
    (hdom : IsOrderKScoreDomAt P Θ ℓ k θ) {t : S → ℝ} (ht_lp : MemLp t 2 (P θ)) :
    (∀ j ≤ k, iteratedDeriv j (fun δ ↦ ∫ s, t s ∂(P δ)) θ =
        ∫ s, higherScore ℓ j θ s * t s ∂(P θ)) ∧
      (∃ ε > 0, Metric.ball θ ε ⊆ Θ ∧ ∀ j < k, ∀ u ∈ Metric.ball θ ε,
        HasDerivAt (iteratedDeriv j (fun δ ↦ ∫ s, t s ∂(P δ)))
          (∫ s, t s * iteratedDeriv (j + 1) (fun v ↦ ℓ v s) u ∂μ) u) := by
  have hPθ : IsProbabilityMeasure (P θ) := hsm.2.2.2.1 θ hθ
  have hμ_ac : μ ≪ P θ := mu_ac_of_smoothDensity hsm hθ
  have ht_aesm_μ : AEStronglyMeasurable t μ := ht_lp.aestronglyMeasurable.mono_ac hμ_ac
  obtain ⟨ε, hε, hball, M, hM_meas, hM_lp, hM_bd⟩ := hdom
  have hM_bd1 : ∀ δ ∈ Metric.closedBall θ ε, ∀ s, |deriv (fun u ↦ ℓ u s) δ| ≤ M s * ℓ θ s :=
    fun δ hδ s ↦ by
      simpa only [iteratedDeriv_one] using hM_bd 1 (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩) δ hδ s
  have hM_nn : ∀ s, 0 ≤ M s := fun s ↦ by
    have h0 := abs_nonneg (deriv (fun u ↦ ℓ u s) θ)
    have hle := hM_bd1 θ (Metric.mem_closedBall_self hε.le) s
    exact (div_le_iff₀ (hsm.2.2.2.2.2.1 θ hθ s) |>.mpr (by linarith)).trans'
      (div_nonneg h0 (hsm.2.2.2.2.2.1 θ hθ s).le)
  let B₀ : S → ℝ := fun s ↦ ℓ θ s * (|t s| * (1 + ε * M s))
  let B₁ : S → ℝ := fun s ↦ ℓ θ s * (|t s| * M s)
  have hB₀_int : Integrable B₀ μ := by
    rw [show B₀ = fun s ↦ ℓ θ s * (|t s| * (1 + ε * M s)) from rfl,
      ← integrable_smoothDensity_iff hsm hθ]
    have h1M : MemLp (fun s ↦ 1 + ε * M s) 2 (P θ) := (memLp_const 1).add (hM_lp.const_mul ε)
    exact (ht_lp.abs.integrable_mul h1M).congr (ae_of_all _ fun _ ↦ rfl)
  have hB₁_int : Integrable B₁ μ := by
    rw [show B₁ = fun s ↦ ℓ θ s * (|t s| * M s) from rfl, ← integrable_smoothDensity_iff hsm hθ]
    exact ht_lp.abs.integrable_mul hM_lp
  have hB₀_dom : ∀ u ∈ Metric.closedBall θ ε, ∀ s, |t s * ℓ u s| ≤ B₀ s := fun u hu s ↦ by
    have hdiff : |ℓ u s - ℓ θ s| ≤ M s * ℓ θ s * |u - θ| := by
      by_cases huθ : u = θ
      · subst huθ; simp
      · have hd := diffQuot_densityRatio_le_of_closedBall hsm hθ hball hM_bd1 hu huθ s
        rw [densityRatio_apply, show (ℓ u s / ℓ θ s - 1) / (u - θ) =
          (ℓ u s - ℓ θ s) / (ℓ θ s * (u - θ)) by
            field_simp [(hsm.2.2.2.2.2.1 θ hθ s).ne', sub_ne_zero.mpr huθ],
          abs_div, abs_mul, abs_of_pos (hsm.2.2.2.2.2.1 θ hθ s),
          div_le_iff₀ (mul_pos (hsm.2.2.2.2.2.1 θ hθ s) (abs_pos.mpr (sub_ne_zero.mpr huθ)))] at hd
        linarith
    have hu_dist : |u - θ| ≤ ε := by simpa [Metric.mem_closedBall, Real.dist_eq] using hu
    have hℓ_le : ℓ u s ≤ ℓ θ s * (1 + ε * M s) := by
      have hsub : ℓ u s - ℓ θ s ≤ M s * ℓ θ s * ε := (le_abs_self _).trans
        (hdiff.trans (mul_le_mul_of_nonneg_left hu_dist
          (mul_nonneg (hM_nn s) (hsm.2.2.2.2.2.1 θ hθ s).le)))
      linarith
    have hℓu_pos : 0 < ℓ u s := hsm.2.2.2.2.2.1 u (hball hu) s
    rw [abs_mul, abs_of_pos hℓu_pos]
    calc |t s| * ℓ u s ≤ |t s| * (ℓ θ s * (1 + ε * M s)) :=
          mul_le_mul_of_nonneg_left hℓ_le (abs_nonneg _)
      _ = B₀ s := by dsimp [B₀]; ring
  let F : ℕ → ℝ → ℝ := fun j u ↦ ∫ s, t s * iteratedDeriv j (fun v ↦ ℓ v s) u ∂μ
  have hF0_eq : ∀ u ∈ Metric.closedBall θ ε, F 0 u = ∫ s, t s ∂(P u) := fun u hu ↦ by
    dsimp only [F]; simp_rw [iteratedDeriv_zero]
    rw [integral_smoothDensity_eq hsm (hball hu)]
    exact integral_congr_ae (ae_of_all μ fun s ↦ mul_comm _ _)
  have hF_step : ∀ j < k, ∀ u ∈ Metric.ball θ ε, HasDerivAt (F j) (F (j + 1) u) u := by
    intro j hjk u hu
    have hnbhd : Metric.closedBall θ ε ∈ 𝓝 u :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hu) Metric.ball_subset_closedBall
    have hmeas_v : ∀ v ∈ Metric.closedBall θ ε,
        AEStronglyMeasurable (fun s ↦ t s * iteratedDeriv j (fun w ↦ ℓ w s) v) μ := fun v hv ↦
      ht_aesm_μ.mul (measurable_iteratedDeriv_of_contDiffOn hsm.1 hsm.2.2.2.2.1 hck j hjk.le v
        (hball hv)).aestronglyMeasurable
    have hmeas_j1 :
        AEStronglyMeasurable (fun s ↦ t s * iteratedDeriv (j + 1) (fun w ↦ ℓ w s) u) μ :=
      ht_aesm_μ.mul (measurable_iteratedDeriv_of_contDiffOn hsm.1 hsm.2.2.2.2.1 hck (j + 1) hjk u
        (hball (Metric.ball_subset_closedBall hu))).aestronglyMeasurable
    have hu_cb : u ∈ Metric.closedBall θ ε := Metric.ball_subset_closedBall hu
    have hint_j : Integrable (fun s ↦ t s * iteratedDeriv j (fun w ↦ ℓ w s) u) μ := by
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · exact hB₀_int.mono' (hmeas_v u hu_cb) (ae_of_all μ fun s ↦ by
          simpa only [Real.norm_eq_abs, iteratedDeriv_zero] using hB₀_dom u hu_cb s)
      · exact hB₁_int.mono' (hmeas_v u hu_cb) (ae_of_all μ fun s ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          calc |t s| * |iteratedDeriv j (fun w ↦ ℓ w s) u|
              ≤ |t s| * (M s * ℓ θ s) :=
                mul_le_mul_of_nonneg_left (hM_bd j (Finset.mem_Icc.mpr ⟨hj_pos, hjk.le⟩) u hu_cb s)
                  (abs_nonneg _)
            _ = B₁ s := by dsimp [B₁]; ring)
    have hbd_all : ∀ᵐ s ∂μ, ∀ v ∈ Metric.closedBall θ ε,
        ‖t s * iteratedDeriv (j + 1) (fun w ↦ ℓ w s) v‖ ≤ B₁ s :=
      ae_of_all μ fun s v hv ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |t s| * |iteratedDeriv (j + 1) (fun w ↦ ℓ w s) v|
            ≤ |t s| * (M s * ℓ θ s) :=
              mul_le_mul_of_nonneg_left
                (hM_bd (j + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos j, hjk⟩) v hv s) (abs_nonneg _)
          _ = B₁ s := by dsimp [B₁]; ring
    have hderiv_s : ∀ᵐ s ∂μ, ∀ v ∈ Metric.closedBall θ ε,
        HasDerivAt (fun w ↦ t s * iteratedDeriv j (fun z ↦ ℓ z s) w)
          (t s * iteratedDeriv (j + 1) (fun z ↦ ℓ z s) v) v :=
      ae_of_all μ fun s v hv ↦
        (hasDerivAt_iteratedDeriv_of_contDiffOn hsm.1 (hball hv) hjk (hck s)).const_mul (t s)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hnbhd
      (Filter.eventually_of_mem hnbhd hmeas_v) hint_j hmeas_j1 hbd_all hB₁_int hderiv_s).2
  have hind : ∀ j ≤ k, (∀ u ∈ Metric.ball θ ε,
        iteratedDeriv j (fun δ ↦ ∫ s, t s ∂(P δ)) u = F j u) ∧
      (j < k → ∀ u ∈ Metric.ball θ ε,
        HasDerivAt (iteratedDeriv j (fun δ ↦ ∫ s, t s ∂(P δ))) (F (j + 1) u) u) := by
    intro j; induction j with
    | zero =>
      intro _
      have h0_eq : ∀ u ∈ Metric.ball θ ε,
          iteratedDeriv 0 (fun δ ↦ ∫ s, t s ∂(P δ)) u = F 0 u := fun u hu ↦ by
        rw [iteratedDeriv_zero, hF0_eq u (Metric.ball_subset_closedBall hu)]
      refine ⟨h0_eq, fun h0lt u hu ↦ ?_⟩
      exact (hF_step 0 h0lt u hu).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) fun v hv ↦ (h0_eq v hv))
    | succ j ih =>
      intro hj1k
      have ih' := ih (Nat.le_of_succ_le hj1k)
      have hj1_eq : ∀ u ∈ Metric.ball θ ε,
          iteratedDeriv (j + 1) (fun δ ↦ ∫ s, t s ∂(P δ)) u = F (j + 1) u := fun u hu ↦ by
        rw [iteratedDeriv_succ]
        exact (ih'.2 hj1k u hu).deriv
      refine ⟨hj1_eq, fun hj1lt u hu ↦ ?_⟩
      exact (hF_step (j + 1) hj1lt u hu).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) fun v hv ↦ hj1_eq v hv)
  refine ⟨fun j hj ↦ ?_, ε, hε, Metric.ball_subset_closedBall.trans hball, fun j hjk u hu ↦
    (hind j hjk.le).2 hjk u hu⟩
  rw [(hind j hj).1 θ (Metric.mem_ball_self hε)]
  dsimp only [F]
  rw [integral_smoothDensity_eq hsm hθ]
  refine integral_congr_ae (ae_of_all μ fun s ↦ ?_)
  dsimp only; rw [higherScore_def]; field_simp [(hsm.2.2.2.2.2.1 θ hθ s).ne']

/-- Smoothness ($C^k$) of $g$ and $k$-fold integral score formulas for any estimate under
order-$k$ dominated regularity. -/
theorem contDiffOn_integral_of_orderKScoreDomAt {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ) {k : ℕ} (hk : 1 ≤ k)
    (hck : ∀ s, ContDiffOn ℝ k (fun δ ↦ ℓ δ s) Θ)
    (hdom : ∀ θ ∈ Θ, IsOrderKScoreDomAt P Θ ℓ k θ)
    {t : S → ℝ} (ht : ∀ θ ∈ Θ, MemLp t 2 (P θ)) :
    ContDiffOn ℝ k (fun δ ↦ ∫ s, t s ∂(P δ)) Θ ∧
      ∀ θ ∈ Θ, ∀ j ≤ k, iteratedDeriv j (fun δ ↦ ∫ s, t s ∂(P δ)) θ =
        ∫ s, higherScore ℓ j θ s * t s ∂(P θ) := by
  let G : ℝ → ℝ := fun δ ↦ ∫ s, t s ∂(P δ)
  have hhd_all : ∀ θ ∈ Θ,
      (∀ j ≤ k, iteratedDeriv j G θ = ∫ s, higherScore ℓ j θ s * t s ∂(P θ)) ∧
      (∃ ε > 0, Metric.ball θ ε ⊆ Θ ∧ ∀ j < k, ∀ u ∈ Metric.ball θ ε,
        HasDerivAt (iteratedDeriv j G)
          (∫ s, t s * iteratedDeriv (j + 1) (fun v ↦ ℓ v s) u ∂μ) u) := fun θ hθ ↦
    hasDerivAt_iteratedDeriv_integral_of_orderKScoreDomAt hsm hk hck hθ (hdom θ hθ) (ht θ hθ)
  refine ⟨?_, fun θ hθ j hj ↦ (hhd_all θ hθ).1 j hj⟩
  refine contDiffOn_of_continuousOn_differentiableOn_deriv (n := (k : ℕ∞)) ?_ ?_
  · intro m hm_le θ hθ
    have hm : m ≤ k := Nat.cast_le.mp hm_le
    rcases eq_or_lt_of_le hm with hmk | hm_lt
    · subst m
      obtain ⟨ε, hε, hball, M, _, hM_lp, hM_bd⟩ := hdom θ hθ
      have hPθ : IsProbabilityMeasure (P θ) := hsm.2.2.2.1 θ hθ
      have ht_aesm_μ : AEStronglyMeasurable t μ :=
        (ht θ hθ).aestronglyMeasurable.mono_ac (mu_ac_of_smoothDensity hsm hθ)
      let B : S → ℝ := fun s ↦ ℓ θ s * (|t s| * M s)
      have hB_int : Integrable B μ := by
        rw [show B = fun s ↦ ℓ θ s * (|t s| * M s) from rfl, ← integrable_smoothDensity_iff hsm hθ]
        exact (ht θ hθ).abs.integrable_mul hM_lp
      have hcont_at : ContinuousAt (fun u ↦ ∫ s, t s * iteratedDeriv k (fun v ↦ ℓ v s) u ∂μ) θ := by
        refine continuousAt_of_dominated ?_ ?_ hB_int ?_
        · filter_upwards [Metric.closedBall_mem_nhds θ hε] with u hu
          exact ht_aesm_μ.mul (measurable_iteratedDeriv_of_contDiffOn hsm.1 hsm.2.2.2.2.1 hck k
            le_rfl u (hball hu)).aestronglyMeasurable
        · filter_upwards [Metric.closedBall_mem_nhds θ hε] with u hu
          refine ae_of_all μ fun s ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          calc |t s| * |iteratedDeriv k (fun v ↦ ℓ v s) u|
              ≤ |t s| * (M s * ℓ θ s) := mul_le_mul_of_nonneg_left
                (hM_bd k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩) u hu s) (abs_nonneg _)
            _ = B s := by dsimp [B]; ring
        · refine ae_of_all μ fun s ↦ ?_
          have hck_cont : ContinuousOn (iteratedDerivWithin k (fun v ↦ ℓ v s) Θ) Θ :=
            (hck s).continuousOn_iteratedDerivWithin (by exact_mod_cast le_rfl) hsm.1.uniqueDiffOn
          have hev : iteratedDeriv k (fun v ↦ ℓ v s) =ᶠ[𝓝 θ]
              iteratedDerivWithin k (fun v ↦ ℓ v s) Θ :=
            Filter.eventually_of_mem (hsm.1.mem_nhds hθ) fun u hu ↦
              (iteratedDerivWithin_of_isOpen hsm.1 hu).symm
          exact continuousAt_const.mul ((hck_cont.continuousAt
            (hsm.1.mem_nhds hθ)).congr hev.symm)
      have hev_G : iteratedDerivWithin k G Θ =ᶠ[𝓝 θ]
          fun u ↦ ∫ s, t s * iteratedDeriv k (fun v ↦ ℓ v s) u ∂μ := by
        have hm_pred : k - 1 < k := by omega
        obtain ⟨ε', hε', _, hderiv'⟩ := (hhd_all θ hθ).2
        filter_upwards [Metric.ball_mem_nhds θ hε', hsm.1.mem_nhds hθ] with u hu huΘ
        rw [iteratedDerivWithin_of_isOpen hsm.1 huΘ]
        have hderiv_u := hderiv' (k - 1) hm_pred u hu
        nth_rw 1 [show k = (k - 1) + 1 by omega]
        rw [iteratedDeriv_succ, hderiv_u.deriv]
        simp only [Nat.sub_add_cancel hk]
      exact (hcont_at.congr hev_G.symm).continuousWithinAt
    · obtain ⟨ε', hε', _, hderiv'⟩ := (hhd_all θ hθ).2
      have hhd := hderiv' m hm_lt θ (Metric.mem_ball_self hε')
      have hev : iteratedDerivWithin m G Θ =ᶠ[𝓝 θ] iteratedDeriv m G :=
        Filter.eventually_of_mem (hsm.1.mem_nhds hθ) fun u hu ↦
          iteratedDerivWithin_of_isOpen hsm.1 hu
      exact (hhd.differentiableAt.continuousAt.congr hev.symm).continuousWithinAt
  · intro m hm_lt θ hθ
    have hm : m < k := Nat.cast_lt.mp hm_lt
    obtain ⟨ε', hε', _, hderiv'⟩ := (hhd_all θ hθ).2
    have hhd := hderiv' m hm θ (Metric.mem_ball_self hε')
    have hev : iteratedDerivWithin m G Θ =ᶠ[𝓝 θ] iteratedDeriv m G :=
      Filter.eventually_of_mem (hsm.1.mem_nhds hθ) fun u hu ↦
        iteratedDerivWithin_of_isOpen hsm.1 hu
    exact (hhd.differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt

/-- Higher-order score inclusion $\gamma_\theta^{(j)} \in W_\theta$ for all $j \le k$ under
order-$k$ dominated regularity. -/
theorem higherScore_mem_likelihoodRatioSpan {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ) {k j : ℕ} (hk : 1 ≤ k) (hjk : j ≤ k)
    (hck : ∀ s, ContDiffOn ℝ k (fun δ ↦ ℓ δ s) Θ) {θ : ℝ} (hθ : θ ∈ Θ)
    (hdom : IsOrderKScoreDomAt P Θ ℓ k θ) :
    (memLp_higherScore hsm hjk hck hθ hdom).toLp (higherScore ℓ j θ) ∈
      likelihoodRatioSpan P Θ θ := by
  have : IsProbabilityMeasure (P θ) := hsm.2.2.2.1 θ hθ
  set w := (memLp_higherScore hsm hjk hck hθ hdom).toLp (higherScore ℓ j θ)
  have hcl : IsClosed (likelihoodRatioSpan P Θ θ : Set (Lp ℝ 2 (P θ))) :=
    isClosed_likelihoodRatioSpan P Θ θ
  rw [← hcl.submodule_topologicalClosure_eq, ← Submodule.orthogonal_orthogonal_eq_closure]
  rw [Submodule.mem_orthogonal]; intro u hu
  obtain ⟨ε, hε, hball, M, hM_meas, hM_lp, hM_bd⟩ := hdom
  have hM_bd1 : ∀ δ ∈ Metric.closedBall θ ε, ∀ s, |deriv (fun v ↦ ℓ v s) δ| ≤ M s * ℓ θ s :=
    fun δ hδ s ↦ by
      simpa only [iteratedDeriv_one] using hM_bd 1 (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩) δ hδ s
  have hzero_ball : ∀ δ ∈ Metric.ball θ ε, ∫ s, (u : S → ℝ) s ∂(P δ) = 0 := fun δ hδ ↦ by
    have hδ_Θ : δ ∈ Θ := hball (Metric.ball_subset_closedBall hδ)
    have : IsProbabilityMeasure (P δ) := hsm.2.2.2.1 δ hδ_Θ
    have hDR_lp : MemLp (densityRatio ℓ δ θ) 2 (P θ) :=
      memLp_densityRatio_closedBall hsm hθ hball hM_lp hM_bd1
        (Metric.ball_subset_closedBall hδ)
    have hLR_lp : MemLp (likelihoodRatio P δ θ) 2 (P θ) :=
      hDR_lp.ae_eq (likelihoodRatio_ae_eq_densityRatio hsm hδ_Θ hθ).symm
    have hmem_LR : hLR_lp.toLp (likelihoodRatio P δ θ) ∈ likelihoodRatioSpan P Θ θ :=
      toLp_likelihoodRatio_mem_likelihoodRatioSpan hδ_Θ hLR_lp
    have horth := (Submodule.mem_orthogonal (likelihoodRatioSpan P Θ θ) u).mp hu _ hmem_LR
    have hinner_eq : ⟪u, hLR_lp.toLp (likelihoodRatio P δ θ)⟫_ℝ = ∫ s, (u : S → ℝ) s ∂(P δ) := by
      calc ⟪u, hLR_lp.toLp (likelihoodRatio P δ θ)⟫_ℝ
          = ⟪(Lp.memLp u).toLp (u : S → ℝ), hLR_lp.toLp (likelihoodRatio P δ θ)⟫_ℝ := by
              rw [Lp.toLp_coeFn]
        _ = ∫ s, (u : S → ℝ) s ∂(P δ) :=
              inner_toLp_likelihoodRatio_eq (mutuallyAC_of_smoothDensity hsm hδ_Θ hθ)
                (Lp.memLp u) hLR_lp
    rw [real_inner_comm] at hinner_eq
    linarith
  have hderiv_zero : iteratedDeriv j (fun δ ↦ ∫ s, (u : S → ℝ) s ∂(P δ)) θ = 0 := by
    have hev : (fun δ ↦ ∫ s, (u : S → ℝ) s ∂(P δ)) =ᶠ[𝓝 θ] (fun _ ↦ (0 : ℝ)) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds θ hε) fun δ hδ ↦ hzero_ball δ hδ
    rw [hev.iteratedDeriv_eq]
    cases j <;> simp
  have hderiv_eq :=
    (hasDerivAt_iteratedDeriv_integral_of_orderKScoreDomAt hsm hk hck hθ
      ⟨ε, hε, hball, M, hM_meas, hM_lp, hM_bd⟩ (Lp.memLp u)).1 j hjk
  have hinner_wu : ⟪u, w⟫_ℝ = ∫ s, higherScore ℓ j θ s * (u : S → ℝ) s ∂(P θ) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_higherScore hsm hjk hck hθ
      ⟨ε, hε, hball, M, hM_meas, hM_lp, hM_bd⟩).coeFn_toLp] with s hs
    dsimp only [w, RCLike.inner_apply]; rw [hs, conj_trivial, mul_comm]
  rw [hinner_wu, ← hderiv_eq, hderiv_zero]

/-- Subspace inclusion $W_\theta^{(k)} \subseteq W_\theta$ whenever $1 \le k$ and `scores j`
represents $\gamma_\theta^{(j)}$ ($1 \le j \le k$) under order-$k$ dominated regularity. -/
theorem scoreSpan_higherScore_le_likelihoodRatioSpan {P : ℝ → Measure S} {μ : Measure S}
    {Θ : Set ℝ} {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ) {k : ℕ} (hk : 1 ≤ k)
    (hck : ∀ s, ContDiffOn ℝ k (fun δ ↦ ℓ δ s) Θ) {θ : ℝ} (hθ : θ ∈ Θ)
    [IsFiniteMeasure (P θ)] (hdom : IsOrderKScoreDomAt P Θ ℓ k θ)
    {scores : ℕ → Lp ℝ 2 (P θ)}
    (hscores : ∀ j ∈ Set.Icc 1 k, (scores j : S → ℝ) =ᵐ[P θ] higherScore ℓ j θ) :
    scoreSpan P θ scores k ≤ likelihoodRatioSpan P Θ θ := by
  have : IsProbabilityMeasure (P θ) := hsm.2.2.2.1 θ hθ
  rw [scoreSpan_def, Submodule.span_le]
  rintro x (rfl | ⟨j, hj, rfl⟩)
  · have h1 : indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (P θ) Set.univ) (1 : ℝ) =
        (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1) := by
      rw [Lp.ext_iff]
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
        (hμs := measure_ne_top (P θ) Set.univ) (c := (1 : ℝ)),
        MemLp.coeFn_toLp (memLp_const (1 : ℝ) : MemLp (fun _ : S ↦ (1 : ℝ)) 2 (P θ))]
        with s h1 h2
      rw [h1, h2, Set.indicator_univ]
    rw [h1]; exact one_mem_likelihoodRatioSpan hθ
  · have hj_le : j ≤ k := hj.2
    have heq : scores j = (memLp_higherScore hsm hj_le hck hθ hdom).toLp (higherScore ℓ j θ) :=
      Lp.ext ((hscores j hj).trans
        (memLp_higherScore hsm hj_le hck hθ hdom).coeFn_toLp.symm)
    rw [heq]; exact higherScore_mem_likelihoodRatioSpan hsm hk hj_le hck hθ hdom

/-- Under order-$k$ score regularity ($1 \le k$), for every $t \in U_g$, the estimand $g$ is
$C^k$ on $\Theta$ with $g^{(j)}(\theta) = \mathbb{E}_\theta[\gamma_\theta^{(j)} t]$
($j \le k$), every $t' \in U_g$ shares the same projection onto $W_\theta^{(m)}$ ($m \le k$),
and the order-$m$ Bhattacharya bounds hold for `higherScoreSeq` on $\Theta$. -/
theorem statement11E_differentiable_and_bhattacharya {P : ℝ → Measure S} {μ : Measure S}
    {Θ : Set ℝ} {ℓ : ℝ → S → ℝ} {k : ℕ} (hreg : HasOrderKScoreRegularity P μ Θ ℓ k)
    (hk : 1 ≤ k) {g : ℝ → ℝ} {t : S → ℝ} (ht : t ∈ unbiasedEstimates P Θ g) :
    ContDiffOn ℝ k g Θ ∧
      (∀ θ ∈ Θ, ∀ j ≤ k, iteratedDeriv j g θ = ∫ s, higherScore ℓ j θ s * t s ∂(P θ)) ∧
      (∀ (θ : ℝ) (hθ : θ ∈ Θ) [IsFiniteMeasure (P θ)] (m : ℕ), m ≤ k →
        ∀ (t' : S → ℝ) (ht' : t' ∈ unbiasedEstimates P Θ g),
          scoreProj P θ (higherScoreSeq P ℓ θ) m ((ht.1.2 θ hθ).toLp t) =
            scoreProj P θ (higherScoreSeq P ℓ θ) m ((ht'.1.2 θ hθ).toLp t')) ∧
      ∀ (θ : ℝ) (hθ : θ ∈ Θ) [IsFiniteMeasure (P θ)] (m : ℕ), m ≤ k →
        ∫ s, (scoreProj P θ (higherScoreSeq P ℓ θ) m ((ht.1.2 θ hθ).toLp t) s) ^ 2 ∂(P θ) -
          g θ ^ 2 ≤ variance t (P θ) := by
  have hsm := hreg.1
  obtain ⟨hcont_int, hderiv_int⟩ :=
    contDiffOn_integral_of_orderKScoreDomAt hsm hk hreg.2.1 hreg.2.2.1 ht.1.2
  have hcongr_g : ContDiffOn ℝ k g Θ :=
    hcont_int.congr fun θ hθ ↦ (ht.2 θ hθ).symm
  have hderiv_g : ∀ θ ∈ Θ, ∀ j ≤ k,
      iteratedDeriv j g θ = ∫ s, higherScore ℓ j θ s * t s ∂(P θ) := fun θ hθ j hj ↦ by
    have hev : g =ᶠ[𝓝 θ] fun δ ↦ ∫ s, t s ∂(P δ) :=
      Filter.eventually_of_mem (hsm.1.mem_nhds hθ) fun δ hδ ↦ (ht.2 δ hδ).symm
    rw [hev.iteratedDeriv_eq, hderiv_int θ hθ j hj]
  refine ⟨hcongr_g, hderiv_g, ?_, ?_⟩
  · intro θ hθ _ m hm t' ht'
    have : IsProbabilityMeasure (P θ) := hsm.2.2.2.1 θ hθ
    have hcongr_t' : ∀ j ≤ k,
        iteratedDeriv j g θ = ∫ s, higherScore ℓ j θ s * t' s ∂(P θ) := fun j hj ↦ by
      have hev : g =ᶠ[𝓝 θ] fun δ ↦ ∫ s, t' s ∂(P δ) :=
        Filter.eventually_of_mem (hsm.1.mem_nhds hθ) fun δ hδ ↦ (ht'.2 δ hδ).symm
      rw [hev.iteratedDeriv_eq,
        (hasDerivAt_iteratedDeriv_integral_of_orderKScoreDomAt hsm hk hreg.2.1 hθ
          (hreg.2.2.1 θ hθ) (ht'.1.2 θ hθ)).1 j hj]
    refine scoreProj_eq_of_inner_eq ?_ ?_
    · rw [integral_congr_ae (MemLp.coeFn_toLp (ht.1.2 θ hθ)),
        integral_congr_ae (MemLp.coeFn_toLp (ht'.1.2 θ hθ)), ht.2 θ hθ, ht'.2 θ hθ]
    · intro j hj
      have hj_le : j ≤ k := hj.2.trans hm
      have h1 : ⟪(ht.1.2 θ hθ).toLp t, higherScoreSeq P ℓ θ j⟫_ℝ =
          ∫ s, higherScore ℓ j θ s * t s ∂(P θ) := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [(ht.1.2 θ hθ).coeFn_toLp,
          higherScoreSeq_ae_eq (memLp_higherScore hsm hj_le hreg.2.1 hθ (hreg.2.2.1 θ hθ))]
          with s hts hss
        dsimp only [RCLike.inner_apply]; rw [hts, hss, conj_trivial, mul_comm]
      have h2 : ⟪(ht'.1.2 θ hθ).toLp t', higherScoreSeq P ℓ θ j⟫_ℝ =
          ∫ s, higherScore ℓ j θ s * t' s ∂(P θ) := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [(ht'.1.2 θ hθ).coeFn_toLp,
          higherScoreSeq_ae_eq (memLp_higherScore hsm hj_le hreg.2.1 hθ (hreg.2.2.1 θ hθ))]
          with s hts hss
        dsimp only [RCLike.inner_apply]; rw [hts, hss, conj_trivial, mul_comm]
      rw [h1, h2, ← hderiv_g θ hθ j hj_le, ← hcongr_t' j hj_le]
  · intro θ hθ _ m _
    have : IsProbabilityMeasure (P θ) := hsm.2.2.2.1 θ hθ
    exact bhattacharya_bound (higherScoreSeq P ℓ θ) m (ht.1.2 θ hθ) (ht.2 θ hθ)

end OrderKRegularityAndSubspaceInclusion

end Papers.arxiv_2607_24890
