module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvio C. Patricio, "Boundary inference for
   the Makeham term in mortality models", arXiv:2610.03685 (v2),
   https://arxiv.org/abs/2610.03685v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03685.ConsistencyAndLAN

import PaperLib.Statistics.Asymptotic.MEstimator
import PaperLib.Statistics.Asymptotic.UniformSLLN

/-!
# Limit Log-Likelihood, Global Identifiability, and Estimator Consistency

Asymptotic Kullback--Leibler criterion and consistency in probability of the restricted and
unrestricted approximate maximum likelihood estimators under `AssumptionsA1toA4`:

1. `limitLogLik`: normalized Kullback--Leibler limit criterion
   `ℓ_∞(κ, θ) = ∑_i e_bar_i (h_i(θ_0) log((κ + h_i(θ)) / h_i(θ_0)) - (κ + h_i(θ) - h_i(θ_0)))`.
2. Nonpositivity `limitLogLik_nonpos`, strict global identifiability `limitLogLik_lt_zero_of_ne`,
   continuity `continuousOn_limitLogLik`, and `IsWellSeparatedMaximizer` on both `𝒯` and
   `[0, κ_bar] × 𝒯`.
3. Uniform convergence in probability of `n⁻¹ (ℓ_n(κ, θ) - ℓ_n(0, θ_0))` to `ℓ_∞(κ, θ)` and
   Wald--van der Vaart consistency in probability of `θ0_hat n` and `(kappa_hat n, theta_hat n)`.

## Main declarations

* `Papers.arxiv_2610_03685.limitLogLik`: asymptotic Kullback--Leibler log-likelihood limit.
* `Papers.arxiv_2610_03685.limitLogLik_nonpos`,
  `Papers.arxiv_2610_03685.limitLogLik_lt_zero_of_ne`: nonpositivity and strict global
  identifiability of `limitLogLik`.
* `Papers.arxiv_2610_03685.theta0_hat_consistent`,
  `Papers.arxiv_2610_03685.full_hat_consistent`: consistency in probability of the restricted
  and unrestricted approximate maximum likelihood estimators under `AssumptionsA1toA4`.

## Source correspondence

* Appendix B.1 in `main.tex`
  (`arXiv:2610.03685v2`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_03685

section Consistency

variable {m p : ℕ}

/-- Asymptotic normalized Kullback--Leibler log-likelihood criterion
`ℓ_∞(κ, θ) = ∑_i e_bar_i (h_i(θ_0) log((κ + h_i(θ)) / h_i(θ_0)) - (κ + h_i(θ) - h_i(θ_0)))`. -/
def limitLogLik (M : MakehamModel m p) (κ : ℝ) (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ i : Fin m, M.eBar i *
    (M.h i M.theta0 * Real.log (totalHazard M κ θ i / M.h i M.theta0) -
      (totalHazard M κ θ i - M.h i M.theta0))

theorem limitLogLik_def (M : MakehamModel m p) (κ : ℝ) (θ : EuclideanSpace ℝ (Fin p)) :
    limitLogLik M κ θ = ∑ i : Fin m, M.eBar i *
      (M.h i M.theta0 * Real.log (totalHazard M κ θ i / M.h i M.theta0) -
        (totalHazard M κ θ i - M.h i M.theta0)) := by
  unfold limitLogLik; rfl

@[simp]
theorem limitLogLik_zero_theta0 (M : MakehamModel m p) (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0) :
    limitLogLik M 0 M.theta0 = 0 := by
  rw [limitLogLik_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [totalHazard_zero, div_self (hh_pos i).ne', Real.log_one, mul_zero, sub_self, sub_zero,
    mul_zero]

lemma AssumptionsA1toA4.theta0_mem {M : MakehamModel m p}
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) :
    M.theta0 ∈ M.paramSet :=
  interior_subset hA.theta0_mem_interior

lemma AssumptionsA1toA4.hazard_pos {M : MakehamModel m p}
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat)
    {κ : ℝ} (hκ : κ ∈ Set.Icc 0 M.kappaBar)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.paramSet) (i : Fin m) :
    0 < totalHazard M κ θ i := by
  obtain ⟨ε, hε, hlow⟩ := hA.hazard_pos_lower
  exact hε.trans_le (hlow i κ hκ θ hθ)

lemma AssumptionsA1toA4.h_theta0_pos {M : MakehamModel m p}
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) (i : Fin m) :
    0 < M.h i M.theta0 := by
  simpa only [totalHazard_zero] using
    hA.hazard_pos ⟨le_rfl, M.kappaBar_pos.le⟩ hA.theta0_mem i

/-- Nonpositivity of `limitLogLik` on `[0, κ_bar] × 𝒯`. -/
theorem limitLogLik_nonpos {M : MakehamModel m p}
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat)
    {κ : ℝ} (hκ : κ ∈ Set.Icc 0 M.kappaBar)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.paramSet) :
    limitLogLik M κ θ ≤ 0 := by
  rw [limitLogLik_def]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have hh0 : 0 < M.h i M.theta0 := hA.h_theta0_pos i
  have hμ : 0 < totalHazard M κ θ i := hA.hazard_pos hκ hθ i
  have hkl := Real.log_sub_div_le_log_sub_one hh0 hμ
  rw [Real.log_div hμ.ne' hh0.ne']
  have hmul : M.h i M.theta0 * (Real.log (totalHazard M κ θ i) - Real.log (M.h i M.theta0)) -
      (totalHazard M κ θ i - M.h i M.theta0) ≤ 0 := by
    have h1 : M.h i M.theta0 *
        ((Real.log (totalHazard M κ θ i) - totalHazard M κ θ i / M.h i M.theta0) -
          (Real.log (M.h i M.theta0) - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hh0.le (sub_nonpos.mpr hkl)
    have hdiv : M.h i M.theta0 * (totalHazard M κ θ i / M.h i M.theta0) = totalHazard M κ θ i :=
      mul_div_cancel₀ _ hh0.ne'
    linarith [h1, hdiv]
  exact mul_nonpos_of_nonneg_of_nonpos (M.eBar_pos i).le hmul

/-- Strict global identifiability of `limitLogLik` at `(0, θ_0)` on `[0, κ_bar] × 𝒯`. -/
theorem limitLogLik_lt_zero_of_ne {M : MakehamModel m p}
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat)
    {κ : ℝ} (hκ : κ ∈ Set.Icc 0 M.kappaBar)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.paramSet)
    (hne : (κ, θ) ≠ (0, M.theta0)) :
    limitLogLik M κ θ < 0 := by
  have hdiff : ∃ i : Fin m, totalHazard M κ θ i ≠ M.h i M.theta0 := by
    by_contra hall
    push Not at hall
    have heq := hA.identifiable κ hκ θ hθ 0 ⟨le_rfl, M.kappaBar_pos.le⟩ M.theta0 hA.theta0_mem
      (fun i ↦ by rw [totalHazard_zero]; exact hall i)
    exact hne (Prod.ext heq.1 heq.2)
  obtain ⟨i₀, hi₀⟩ := hdiff
  rw [limitLogLik_def]
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      M.eBar i * (M.h i M.theta0 * Real.log (totalHazard M κ θ i / M.h i M.theta0) -
        (totalHazard M κ θ i - M.h i M.theta0)) ≤ 0 := by
    intro i _
    have hh0 : 0 < M.h i M.theta0 := hA.h_theta0_pos i
    have hμ : 0 < totalHazard M κ θ i := hA.hazard_pos hκ hθ i
    have hkl := Real.log_sub_div_le_log_sub_one hh0 hμ
    rw [Real.log_div hμ.ne' hh0.ne']
    have hdiv : M.h i M.theta0 * (totalHazard M κ θ i / M.h i M.theta0) = totalHazard M κ θ i :=
      mul_div_cancel₀ _ hh0.ne'
    have h1 : M.h i M.theta0 *
        ((Real.log (totalHazard M κ θ i) - totalHazard M κ θ i / M.h i M.theta0) -
          (Real.log (M.h i M.theta0) - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hh0.le (sub_nonpos.mpr hkl)
    exact mul_nonpos_of_nonneg_of_nonpos (M.eBar_pos i).le (by linarith [h1, hdiv])
  have hlt : M.eBar i₀ * (M.h i₀ M.theta0 * Real.log (totalHazard M κ θ i₀ / M.h i₀ M.theta0) -
      (totalHazard M κ θ i₀ - M.h i₀ M.theta0)) < 0 := by
    have hh0 : 0 < M.h i₀ M.theta0 := hA.h_theta0_pos i₀
    have hμ : 0 < totalHazard M κ θ i₀ := hA.hazard_pos hκ hθ i₀
    have hkl := Real.log_sub_div_lt_log_sub_one hh0 hμ hi₀.symm
    rw [Real.log_div hμ.ne' hh0.ne']
    have hdiv : M.h i₀ M.theta0 * (totalHazard M κ θ i₀ / M.h i₀ M.theta0) =
        totalHazard M κ θ i₀ := mul_div_cancel₀ _ hh0.ne'
    have h1 : M.h i₀ M.theta0 *
        ((Real.log (totalHazard M κ θ i₀) - totalHazard M κ θ i₀ / M.h i₀ M.theta0) -
          (Real.log (M.h i₀ M.theta0) - 1)) < 0 :=
      mul_neg_of_pos_of_neg hh0 (sub_neg.mpr hkl)
    exact mul_neg_of_pos_of_neg (M.eBar_pos i₀) (by linarith [h1, hdiv])
  simpa using Finset.sum_lt_sum hle ⟨i₀, Finset.mem_univ i₀, hlt⟩

private lemma continuousOn_sum_finset {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] {s : Finset (Fin m)}
    {f : Fin m → α → β} {t : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s' ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s', f i x) = fun x ↦ f a x + ∑ i ∈ s', f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `limitLogLik` on `[0, κ_bar] × 𝒯`. -/
lemma continuousOn_limitLogLik {M : MakehamModel m p}
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ limitLogLik M q.1 q.2)
      (Set.Icc 0 M.kappaBar ×ˢ M.paramSet) := by
  have hfun : (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ limitLogLik M q.1 q.2) =
      fun q ↦ ∑ i : Fin m, M.eBar i *
        (M.h i M.theta0 * Real.log ((q.1 + M.h i q.2) / M.h i M.theta0) -
          ((q.1 + M.h i q.2) - M.h i M.theta0)) := by
    ext q; simp only [limitLogLik_def, totalHazard_def]
  rw [hfun]
  refine continuousOn_sum_finset fun i _ ↦ ?_
  have hμ_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ q.1 + M.h i q.2)
      (Set.Icc 0 M.kappaBar ×ˢ M.paramSet) :=
    continuous_fst.continuousOn.add ((hA.h_continuousOn i).comp continuous_snd.continuousOn
      fun _ hq ↦ hq.2)
  have hdiv_cont : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ (q.1 + M.h i q.2) / M.h i M.theta0)
      (Set.Icc 0 M.kappaBar ×ˢ M.paramSet) :=
    hμ_cont.div_const _
  have hlog_cont : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ Real.log ((q.1 + M.h i q.2) / M.h i M.theta0))
      (Set.Icc 0 M.kappaBar ×ˢ M.paramSet) :=
    Real.continuousOn_log.comp hdiv_cont fun q hq ↦ by
      rw [← totalHazard_def]
      exact (div_pos (hA.hazard_pos hq.1 hq.2 i) (hA.h_theta0_pos i)).ne'
  exact continuousOn_const.mul ((continuousOn_const.mul hlog_cont).sub
    (hμ_cont.sub continuousOn_const))

/-- Deterministic envelope bound for the normalized empirical-to-limit log-likelihood
discrepancy on `[0, κ_bar] × 𝒯`. -/
lemma exists_uniform_logLik_envelope {M : MakehamModel m p}
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (d : Fin m → ℕ)
      (κ : ℝ) (_ : κ ∈ Set.Icc 0 M.kappaBar)
      (θ : EuclideanSpace ℝ (Fin p)) (_ : θ ∈ M.paramSet),
      |(n : ℝ)⁻¹ * (logLik M n κ θ d - logLik M n 0 M.theta0 d) - limitLogLik M κ θ| ≤
        C * ∑ i : Fin m, |(d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0| := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin p)) := Set.Icc 0 M.kappaBar ×ˢ M.paramSet
  have hS_comp : IsCompact S := isCompact_Icc.prod hA.paramSet_compact
  have hS_ne : S.Nonempty := ⟨(0, M.theta0), ⟨⟨le_rfl, M.kappaBar_pos.le⟩, hA.theta0_mem⟩⟩
  let f : ℝ × EuclideanSpace ℝ (Fin p) → ℝ := fun q ↦
    ∑ i : Fin m, |Real.log (totalHazard M q.1 q.2 i / M.h i M.theta0)|
  have hf_cont : ContinuousOn f S := by
    refine continuousOn_sum_finset fun i _ ↦ ContinuousOn.abs ?_
    have hμ_cont : ContinuousOn
        (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ totalHazard M q.1 q.2 i) S := by
      have hsnd_maps : Set.MapsTo Prod.snd S M.paramSet := fun q (hq : q ∈ S) ↦ hq.2
      simpa only [totalHazard_def, Pi.add_def, Function.comp_def] using
        continuous_fst.continuousOn.add
          ((hA.h_continuousOn i).comp continuous_snd.continuousOn hsnd_maps)
    exact Real.continuousOn_log.comp (hμ_cont.div_const _) fun q hq ↦ by
      have hq' : q.1 ∈ Set.Icc 0 M.kappaBar ∧ q.2 ∈ M.paramSet := hq
      exact (div_pos (hA.hazard_pos hq'.1 hq'.2 i) (hA.h_theta0_pos i)).ne'
  obtain ⟨q_max, _, hq_max⟩ := hS_comp.exists_isMaxOn hS_ne hf_cont
  refine ⟨f q_max + 1, add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one, fun n hn d κ hκ θ hθ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiff_id : (n : ℝ)⁻¹ * (logLik M n κ θ d - logLik M n 0 M.theta0 d) - limitLogLik M κ θ =
      ∑ i : Fin m, ((d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0) *
        Real.log (totalHazard M κ θ i / M.h i M.theta0) := by
    rw [logLik_def, logLik_def, limitLogLik_def, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hh0 : 0 < M.h i M.theta0 := hA.h_theta0_pos i
    have hμ : 0 < totalHazard M κ θ i := hA.hazard_pos hκ hθ i
    rw [totalHazard_zero, Real.log_div hμ.ne' hh0.ne']
    field_simp [hn_pos.ne']
    ring
  rw [hdiff_id]
  calc |∑ i : Fin m, ((d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0) *
          Real.log (totalHazard M κ θ i / M.h i M.theta0)|
      ≤ ∑ i : Fin m, |((d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0) *
          Real.log (totalHazard M κ θ i / M.h i M.theta0)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin m, |(d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0| *
          |Real.log (totalHazard M κ θ i / M.h i M.theta0)| := by
          refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : Fin m, |(d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0| * (f q_max + 1) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hle_sum : |Real.log (totalHazard M κ θ i / M.h i M.theta0)| ≤ f (κ, θ) :=
            Finset.single_le_sum
              (f := fun j : Fin m ↦ |Real.log (totalHazard M κ θ j / M.h j M.theta0)|)
              (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
          exact hle_sum.trans ((hq_max ⟨hκ, hθ⟩).trans (le_add_of_nonneg_right zero_le_one))
    _ = (f q_max + 1) * ∑ i : Fin m, |(d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

lemma tendsto_uniform_logLik_envelope {M : MakehamModel m p}
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) {C : ℝ} (hC : 0 < C)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | c ≤ C * ∑ i : Fin m, |(d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0|})
      atTop (𝓝 0) := by
  cases m with
  | zero =>
    simp [hc.not_ge]
  | succ m' =>
    let δ : ℝ := c / (C * ((m' + 1 : ℕ) : ℝ))
    have hδ : 0 < δ := by positivity
    have hsub (n : ℕ) :
        {d : Fin (m' + 1) → ℕ | c ≤ C * ∑ i : Fin (m' + 1),
          |(d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0|} ⊆
        ⋃ i : Fin (m' + 1),
          {d : Fin (m' + 1) → ℕ | δ ≤ |(d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0|} := by
      intro d hd
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hd ⊢
      by_contra hall
      push Not at hall
      have hsum_lt : ∑ i : Fin (m' + 1),
          |(d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0| < ((m' + 1 : ℕ) : ℝ) * δ := by
        calc ∑ i : Fin (m' + 1), |(d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0|
            < ∑ _ : Fin (m' + 1), δ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
                fun i _ ↦ hall i
          _ = ((m' + 1 : ℕ) : ℝ) * δ := by simp
      have hprod : C * ((m' + 1 : ℕ) : ℝ) * δ = c := by
        dsimp only [δ]; field_simp
      nlinarith [mul_lt_mul_of_pos_left hsum_lt hC]
    have hsum_tend : Tendsto (fun n : ℕ ↦ ∑ i : Fin (m' + 1),
        (poissonExperiment M n 0 M.theta0).real
          {d : Fin (m' + 1) → ℕ | δ ≤ |(d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0|})
        atTop (𝓝 0) := by
      have heach (i : Fin (m' + 1)) : Tendsto (fun n : ℕ ↦
          (poissonExperiment M n 0 M.theta0).real
            {d : Fin (m' + 1) → ℕ | δ ≤ |(d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0|})
          atTop (𝓝 0) := by
        have h1 := poissonCount_div_sub_rate_tendstoInMeasure M
          (fun j ↦ by rw [totalHazard_zero]; exact (hA.h_theta0_pos j).le) i hδ
        exact h1.congr fun n ↦ by simp only [totalHazard_zero]
      induction (Finset.univ : Finset (Fin (m' + 1))) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        simpa only [add_zero] using (heach a).add ih
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum_tend
    exact (measureReal_mono (hsub n)).trans (measureReal_iUnion_fintype_le _)

private def restrictedEmpCrit (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    (x : M.paramSet) : ℝ :=
  (n : ℝ)⁻¹ * (logLik M n 0 x.1 d - logLik M n 0 M.theta0 d)

private def restrictedLimCrit (M : MakehamModel m p) (x : M.paramSet) : ℝ :=
  limitLogLik M 0 x.1

private def fullEmpCrit (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    (x : (Set.Icc 0 M.kappaBar ×ˢ M.paramSet)) : ℝ :=
  (n : ℝ)⁻¹ * (logLik M n x.1.1 x.1.2 d - logLik M n 0 M.theta0 d)

private def fullLimCrit (M : MakehamModel m p)
    (x : (Set.Icc 0 M.kappaBar ×ˢ M.paramSet)) : ℝ :=
  limitLogLik M x.1.1 x.1.2

private def uniformDiscEnvelope (M : MakehamModel m p) (C0 C : ℝ) (n : ℕ) (d : Fin m → ℕ) : ℝ :=
  (if n = 0 then C0 else 0) +
    C * ∑ i : Fin m, |(d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0|

private lemma continuousOn_limitLogLik_zero {M : MakehamModel m p}
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) :
    ContinuousOn (fun θ : EuclideanSpace ℝ (Fin p) ↦ limitLogLik M 0 θ) M.paramSet := by
  have hmaps : Set.MapsTo (fun θ : EuclideanSpace ℝ (Fin p) ↦ ((0 : ℝ), θ))
      M.paramSet (Set.Icc 0 M.kappaBar ×ˢ M.paramSet) :=
    fun _ hx ↦ ⟨⟨le_rfl, M.kappaBar_pos.le⟩, hx⟩
  have hcomp := (continuousOn_limitLogLik hA).comp
    (continuousOn_const.prodMk continuousOn_id) hmaps
  simpa only [Function.comp_def, id_eq] using hcomp

private lemma restrictedLimCrit_isWellSeparatedMaximizer {M : MakehamModel m p}
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) :
    IsWellSeparatedMaximizer (restrictedLimCrit M) ⟨M.theta0, hA.theta0_mem⟩ := by
  change IsWellSeparatedMaximizer (fun x : M.paramSet ↦ limitLogLik M 0 x.1)
    ⟨M.theta0, hA.theta0_mem⟩
  refine isWellSeparatedMaximizer_subtype_of_isKLIdentifiableOn
    (Q := fun θ : EuclideanSpace ℝ (Fin p) ↦ limitLogLik M 0 θ)
    hA.paramSet_compact (continuousOn_limitLogLik_zero hA) ⟨hA.theta0_mem, fun θ hθ hne ↦ ?_⟩
  dsimp only
  rw [limitLogLik_zero_theta0 M hA.h_theta0_pos]
  exact limitLogLik_lt_zero_of_ne hA ⟨le_rfl, M.kappaBar_pos.le⟩ hθ
    (fun hpair ↦ hne (congrArg Prod.snd hpair))

private lemma restrictedEmpCrit_isApproxMaximizer {M : MakehamModel m p}
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) :
    IsApproxMaximizer atTop (fun n ↦ poissonExperiment M n 0 M.theta0)
      (restrictedEmpCrit M) ⟨M.theta0, hA.theta0_mem⟩
      (fun n d ↦ ⟨θ0_hat n d, hA.θ0_hat_mem n d⟩) := by
  let θ0_sub : M.paramSet := ⟨M.theta0, hA.theta0_mem⟩
  let θ0_hat_sub : ℕ → (Fin m → ℕ) → M.paramSet := fun n d ↦ ⟨θ0_hat n d, hA.θ0_hat_mem n d⟩
  let η : ℕ → (Fin m → ℕ) → ℝ := fun n d ↦ max 0 (-restrictedEmpCrit M n d (θ0_hat_sub n d))
  refine ⟨η, fun _ ↦ Measurable.of_discrete, fun _ _ ↦ le_max_left _ _, fun c hc ↦ ?_,
    fun n d ↦ ?_⟩
  · refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (hA.θ0_hat_approxMax c hc)
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine measureReal_mono fun d hd ↦ ?_
    simp only [η, restrictedEmpCrit, θ0_hat_sub, Set.mem_ofPred_eq] at hd ⊢
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn_ge : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hpos_val : c ≤
        (n : ℝ)⁻¹ * (logLik M n 0 M.theta0 d - logLik M n 0 (θ0_hat n d) d) := by
      rcases le_max_iff.mp hd with hc0 | hcx
      · exact False.elim (hc.not_ge hc0)
      · linarith only [hcx]
    have hdiff : (n : ℝ) * c ≤ logLik M n 0 M.theta0 d - logLik M n 0 (θ0_hat n d) d := by
      have h1 := mul_le_mul_of_nonneg_left hpos_val hn_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at h1
    have hnc : c ≤ (n : ℝ) * c := le_mul_of_one_le_left hc.le hn_ge
    exact ⟨M.theta0, hA.theta0_mem, by linarith only [hdiff, hnc]⟩
  · have h0 : restrictedEmpCrit M n d θ0_sub = 0 := by simp [restrictedEmpCrit, θ0_sub]
    rw [h0]
    have hle : -restrictedEmpCrit M n d (θ0_hat_sub n d) ≤ η n d := le_max_right _ _
    linarith only [hle]

/-- **Consistency in probability of the restricted estimator `θ0_hat n`** under `H_0` and
`AssumptionsA1toA4`. -/
theorem theta0_hat_consistent {M : MakehamModel m p}
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | ε ≤ dist (θ0_hat n d) M.theta0}) atTop (𝓝 0) := by
  obtain ⟨C, hC, hC_bound⟩ := exists_uniform_logLik_envelope hA
  obtain ⟨θ_min, _, hθ_min⟩ := hA.paramSet_compact.exists_isMinOn
    (f := fun θ : EuclideanSpace ℝ (Fin p) ↦ limitLogLik M 0 θ)
    ⟨M.theta0, hA.theta0_mem⟩ (continuousOn_limitLogLik_zero hA)
  let C0 : ℝ := |limitLogLik M 0 θ_min| + 1
  have hU_bound : ∀ n d (x : M.paramSet),
      |restrictedEmpCrit M n d x - restrictedLimCrit M x| ≤ uniformDiscEnvelope M C0 C n d := by
    intro n d x
    by_cases hn0 : n = 0
    · subst hn0
      have hmin_le : limitLogLik M 0 θ_min ≤ limitLogLik M 0 x.1 := hθ_min (a := x.1) x.2
      have hnonpos : limitLogLik M 0 x.1 ≤ 0 :=
        limitLogLik_nonpos hA ⟨le_rfl, M.kappaBar_pos.le⟩ x.2
      have h0_le : limitLogLik M 0 θ_min ≤ limitLogLik M 0 M.theta0 :=
        hθ_min (a := M.theta0) hA.theta0_mem
      have h0_nonpos : limitLogLik M 0 M.theta0 ≤ 0 :=
        limitLogLik_nonpos hA ⟨le_rfl, M.kappaBar_pos.le⟩ hA.theta0_mem
      have hmin_nonpos : limitLogLik M 0 θ_min ≤ 0 := h0_le.trans h0_nonpos
      have hsum_nn : 0 ≤ C * ∑ i : Fin m, |(d i : ℝ) / ((0 : ℕ) : ℝ) -
          M.eBar i * M.h i M.theta0| :=
        mul_nonneg hC.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      have habs : |restrictedEmpCrit M 0 d x - restrictedLimCrit M x| = -limitLogLik M 0 x.1 := by
        simp [restrictedEmpCrit, restrictedLimCrit, abs_of_nonpos hnonpos]
      have hU0 : uniformDiscEnvelope M C0 C 0 d = -limitLogLik M 0 θ_min + 1 +
          C * ∑ i : Fin m, |(d i : ℝ) / ((0 : ℕ) : ℝ) - M.eBar i * M.h i M.theta0| := by
        simp [uniformDiscEnvelope, C0, abs_of_nonpos hmin_nonpos]
      rw [habs, hU0]
      linarith only [hmin_le, hsum_nn]
    · simp only [restrictedEmpCrit, restrictedLimCrit, uniformDiscEnvelope, hn0, ↓reduceIte,
        zero_add]
      exact hC_bound n (Nat.one_le_iff_ne_zero.mpr hn0) d 0 ⟨le_rfl, M.kappaBar_pos.le⟩ x.1 x.2
  have hU_tend : ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | c ≤ uniformDiscEnvelope M C0 C n d}) atTop (𝓝 0) := by
    intro c hc
    refine (tendsto_uniform_logLik_envelope hA hC hc).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    simp [uniformDiscEnvelope, hn0]
  have hcons := tendsto_measureReal_dist_ge_of_isApproxMaximizer
    (restrictedLimCrit_isWellSeparatedMaximizer hA) (restrictedEmpCrit_isApproxMaximizer hA)
    (fun _ ↦ Measurable.of_discrete) hU_bound hU_tend hε
  refine hcons.congr fun n ↦ ?_
  simp only [Subtype.dist_eq]

private lemma fullLimCrit_isWellSeparatedMaximizer {M : MakehamModel m p}
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) :
    IsWellSeparatedMaximizer (fullLimCrit M)
      (⟨(0, M.theta0), ⟨⟨le_rfl, M.kappaBar_pos.le⟩, hA.theta0_mem⟩⟩ :
        (Set.Icc 0 M.kappaBar ×ˢ M.paramSet)) := by
  change IsWellSeparatedMaximizer
    (fun q : (Set.Icc 0 M.kappaBar ×ˢ M.paramSet) ↦ limitLogLik M q.1.1 q.1.2)
    ⟨(0, M.theta0), ⟨⟨le_rfl, M.kappaBar_pos.le⟩, hA.theta0_mem⟩⟩
  refine isWellSeparatedMaximizer_subtype_of_isKLIdentifiableOn
    (isCompact_Icc.prod hA.paramSet_compact) (continuousOn_limitLogLik hA)
    ⟨⟨⟨le_rfl, M.kappaBar_pos.le⟩, hA.theta0_mem⟩, fun q hq hne ↦ ?_⟩
  dsimp only [Function.comp_apply]
  rw [limitLogLik_zero_theta0 M hA.h_theta0_pos]
  exact limitLogLik_lt_zero_of_ne hA hq.1 hq.2 hne

private lemma fullEmpCrit_isApproxMaximizer {M : MakehamModel m p}
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) :
    IsApproxMaximizer atTop (fun n ↦ poissonExperiment M n 0 M.theta0)
      (fullEmpCrit M)
      (⟨(0, M.theta0), ⟨⟨le_rfl, M.kappaBar_pos.le⟩, hA.theta0_mem⟩⟩ :
        (Set.Icc 0 M.kappaBar ×ˢ M.paramSet))
      (fun n d ↦ ⟨(kappa_hat n d, theta_hat n d), ⟨hA.kappa_hat_mem n d, hA.theta_hat_mem n d⟩⟩)
      := by
  let q0 : (Set.Icc 0 M.kappaBar ×ˢ M.paramSet) :=
    ⟨(0, M.theta0), ⟨⟨le_rfl, M.kappaBar_pos.le⟩, hA.theta0_mem⟩⟩
  let q_hat : ℕ → (Fin m → ℕ) → (Set.Icc 0 M.kappaBar ×ˢ M.paramSet) := fun n d ↦
    ⟨(kappa_hat n d, theta_hat n d), ⟨hA.kappa_hat_mem n d, hA.theta_hat_mem n d⟩⟩
  let η : ℕ → (Fin m → ℕ) → ℝ := fun n d ↦ max 0 (-fullEmpCrit M n d (q_hat n d))
  refine ⟨η, fun _ ↦ Measurable.of_discrete, fun _ _ ↦ le_max_left _ _, fun c hc ↦ ?_,
    fun n d ↦ ?_⟩
  · refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (hA.full_hat_approxMax c hc)
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine measureReal_mono fun d hd ↦ ?_
    simp only [η, fullEmpCrit, q_hat, Set.mem_ofPred_eq] at hd ⊢
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn_ge : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hpos_val : c ≤ (n : ℝ)⁻¹ *
        (logLik M n 0 M.theta0 d - logLik M n (kappa_hat n d) (theta_hat n d) d) := by
      rcases le_max_iff.mp hd with hc0 | hcx
      · exact False.elim (hc.not_ge hc0)
      · linarith only [hcx]
    have hdiff : (n : ℝ) * c ≤
        logLik M n 0 M.theta0 d - logLik M n (kappa_hat n d) (theta_hat n d) d := by
      have h1 := mul_le_mul_of_nonneg_left hpos_val hn_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at h1
    have hnc : c ≤ (n : ℝ) * c := le_mul_of_one_le_left hc.le hn_ge
    exact ⟨0, ⟨le_rfl, M.kappaBar_pos.le⟩, M.theta0, hA.theta0_mem, by linarith only [hdiff, hnc]⟩
  · have h0 : fullEmpCrit M n d q0 = 0 := by simp [fullEmpCrit, q0]
    rw [h0]
    have hle : -fullEmpCrit M n d (q_hat n d) ≤ η n d := le_max_right _ _
    linarith only [hle]

/-- **Consistency in probability of the unrestricted estimator `(kappa_hat n, theta_hat n)`**
under `H_0` and `AssumptionsA1toA4`. -/
theorem full_hat_consistent {M : MakehamModel m p}
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | ε ≤ dist (kappa_hat n d, theta_hat n d) (0, M.theta0)})
      atTop (𝓝 0) := by
  have hS_comp : IsCompact (Set.Icc 0 M.kappaBar ×ˢ M.paramSet) :=
    isCompact_Icc.prod hA.paramSet_compact
  have hcont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ limitLogLik M q.1 q.2)
      (Set.Icc 0 M.kappaBar ×ˢ M.paramSet) :=
    continuousOn_limitLogLik hA
  obtain ⟨C, hC, hC_bound⟩ := exists_uniform_logLik_envelope hA
  obtain ⟨q_min, _, hq_min⟩ := hS_comp.exists_isMinOn
    ⟨(0, M.theta0), ⟨⟨le_rfl, M.kappaBar_pos.le⟩, hA.theta0_mem⟩⟩ hcont
  let C0 : ℝ := |limitLogLik M q_min.1 q_min.2| + 1
  have hU_bound : ∀ n d (x : (Set.Icc 0 M.kappaBar ×ˢ M.paramSet)),
      |fullEmpCrit M n d x - fullLimCrit M x| ≤ uniformDiscEnvelope M C0 C n d := by
    intro n d x
    by_cases hn0 : n = 0
    · subst hn0
      have hmin_le : limitLogLik M q_min.1 q_min.2 ≤ limitLogLik M x.1.1 x.1.2 :=
        hq_min (a := x.1) x.2
      have hnonpos : limitLogLik M x.1.1 x.1.2 ≤ 0 := limitLogLik_nonpos hA x.2.1 x.2.2
      have h0_le : limitLogLik M q_min.1 q_min.2 ≤ limitLogLik M 0 M.theta0 :=
        hq_min (a := (0, M.theta0)) ⟨⟨le_rfl, M.kappaBar_pos.le⟩, hA.theta0_mem⟩
      have h0_nonpos : limitLogLik M 0 M.theta0 ≤ 0 :=
        limitLogLik_nonpos hA ⟨le_rfl, M.kappaBar_pos.le⟩ hA.theta0_mem
      have hmin_nonpos : limitLogLik M q_min.1 q_min.2 ≤ 0 := h0_le.trans h0_nonpos
      have hsum_nn : 0 ≤ C * ∑ i : Fin m, |(d i : ℝ) / ((0 : ℕ) : ℝ) -
          M.eBar i * M.h i M.theta0| :=
        mul_nonneg hC.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      have habs : |fullEmpCrit M 0 d x - fullLimCrit M x| = -limitLogLik M x.1.1 x.1.2 := by
        simp [fullEmpCrit, fullLimCrit, abs_of_nonpos hnonpos]
      have hU0 : uniformDiscEnvelope M C0 C 0 d = -limitLogLik M q_min.1 q_min.2 + 1 +
          C * ∑ i : Fin m, |(d i : ℝ) / ((0 : ℕ) : ℝ) - M.eBar i * M.h i M.theta0| := by
        simp [uniformDiscEnvelope, C0, abs_of_nonpos hmin_nonpos]
      rw [habs, hU0]
      linarith only [hmin_le, hsum_nn]
    · simp only [fullEmpCrit, fullLimCrit, uniformDiscEnvelope, hn0, ↓reduceIte, zero_add]
      exact hC_bound n (Nat.one_le_iff_ne_zero.mpr hn0) d x.1.1 x.2.1 x.1.2 x.2.2
  have hU_tend : ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | c ≤ uniformDiscEnvelope M C0 C n d}) atTop (𝓝 0) := by
    intro c hc
    refine (tendsto_uniform_logLik_envelope hA hC hc).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    simp [uniformDiscEnvelope, hn0]
  have hcons := tendsto_measureReal_dist_ge_of_isApproxMaximizer
    (fullLimCrit_isWellSeparatedMaximizer hA) (fullEmpCrit_isApproxMaximizer hA)
    (fun _ ↦ Measurable.of_discrete) hU_bound hU_tend hε
  refine hcons.congr fun n ↦ ?_
  simp only [Subtype.dist_eq]

end Consistency

end Papers.arxiv_2610_03685

end
