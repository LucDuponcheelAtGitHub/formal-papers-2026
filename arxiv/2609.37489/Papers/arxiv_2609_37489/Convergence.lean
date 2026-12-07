module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahbod Abtahi, Hamed Rahimian, Amin
   Khademi, "A Two-Stage Stochastic Facility Location Problem with Endogenous Demand Learning",
   arXiv:2609.37489v1, https://arxiv.org/abs/2609.37489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2609_37489.KLAndDefinability

import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Convergence of Proximal Block Coordinate Descent Algorithms

Formalization of Section 5 (`sec: algorithms`, `rem:stability`, `thm:min_convergence`,
`thm:min_convergence_SAA`) and Appendix EC.2 (`lem:sifficient_decrease`, `lem:convergence`) from
Abtahi, Rahimian, and Khademi, *A Two-Stage Stochastic Facility Location Problem with Endogenous
Demand Learning* (`arXiv:2609.37489v1`):

1. **Sufficient decrease (`lem:sifficient_decrease`)**:
   `proximalBCD_sufficient_decrease` proves monotone descent of `Q(x*, n^k)` with quadratic step
   gap `(λ_k / 2) ‖n^{k+1} - n^k‖²` once `x^k` stabilizes.
2. **Critical-point convergence (`lem:convergence`) & Note #5**:
   `lem_convergence_unbounded_stepsize_counterexample` and
   `thm_min_convergence_unbounded_stepsize_counterexample` exhibit a concrete `benchmarkStdDev`
   instance where `λ_k > 0` is unbounded and `n^k` converges to a non-critical interior point
   despite `IsLocalStableAt` holding;
   `proximalBCD_tendsto_critical` establishes summable step lengths `∑ ‖n^{k+1} - n^k‖ < ∞`,
   convergence of `{n^k}`, and limiting stationarity `0 ∈ ∂(Q(x*, ·) + i_N)(n̄)` under uniform
   stepsize bounds `0 < λ_min ≤ λ_k ≤ λ_max` and `IsSubdiffKLFun` (plus
   `proximalBCD_limit_critical_of_tendsto` for convergent iterates under only `λ_k ≤ λ_max`,
   general `D`-definable `proximalBCD_tendsto_critical_{abstractObj,saaObj}_of_isDefinable`,
   and `proximalBCD_tendsto_critical_abstractObj_benchmark` under `benchmarkStdDev`).
3. **Local stability & global convergence (`rem:stability`, `thm:min_convergence`,
   `thm:min_convergence_SAA`)**:
   `isLocalStableAt_of_unique_argmin` derives `IsLocalStableAt` from a strict discrete minimizer;
   `thm_min_convergence`, `thm_min_convergence_of_isDefinable`, and
   `thm_min_convergence_benchmark` establish convergence of Algorithm 1 to a stationary point,
   blockwise local minimum, and joint strict local minimum of `F` on `X × N` (handling all
   boundary points including `n*_j = b` and `d_j = d₀` via strict convexity);
   `thm_min_convergence_SAA_pathwise`, `thm_min_convergence_SAA_ae`,
   `thm_min_convergence_SAA_of_isDefinable_ae`, and `thm_min_convergence_SAA_benchmark_ae`
   establish the SAA counterparts under quadratic growth.

## Main declarations

- `Papers.arxiv_2609_37489.proximalBCD_sufficient_decrease`
- `Papers.arxiv_2609_37489.lem_convergence_unbounded_stepsize_counterexample`
- `Papers.arxiv_2609_37489.thm_min_convergence_unbounded_stepsize_counterexample`
- `Papers.arxiv_2609_37489.proximalBCD_limit_critical_of_tendsto`
- `Papers.arxiv_2609_37489.proximalBCD_tendsto_critical`
- `Papers.arxiv_2609_37489.proximalBCD_tendsto_critical_abstractObj_of_isDefinable`
- `Papers.arxiv_2609_37489.proximalBCD_tendsto_critical_saaObj_of_isDefinable`
- `Papers.arxiv_2609_37489.proximalBCD_tendsto_critical_abstractObj_benchmark`
- `Papers.arxiv_2609_37489.isLocalStableAt_of_unique_argmin`
- `Papers.arxiv_2609_37489.thm_min_convergence`
- `Papers.arxiv_2609_37489.thm_min_convergence_of_isDefinable`
- `Papers.arxiv_2609_37489.thm_min_convergence_benchmark`
- `Papers.arxiv_2609_37489.thm_min_convergence_SAA_pathwise`
- `Papers.arxiv_2609_37489.thm_min_convergence_SAA_ae`
- `Papers.arxiv_2609_37489.thm_min_convergence_SAA_of_isDefinable_ae`
- `Papers.arxiv_2609_37489.thm_min_convergence_SAA_benchmark_ae`

## Formalization Notes

- `lem:convergence` and `thm:min_convergence` assume only `λ_k > 0` without positive lower and
  upper bounds `0 < λ_min ≤ λ_k ≤ λ_max`; when `λ_k → ∞`, `{n^k}` can converge to a non-critical,
  non-minimizing point even under `IsLocalStableAt`
  (`lem_convergence_unbounded_stepsize_counterexample`,
  `thm_min_convergence_unbounded_stepsize_counterexample`). Under `0 < λ_min ≤ λ_k ≤ λ_max` and KL
  regularity, full finite-length convergence holds (`proximalBCD_tendsto_critical`).
- The proof of `thm:min_convergence` invokes `lem:min-g`/`cor:min-g` for `[0, ∞)`, omitting
  boundary points `n*_j = b` and `d_j = d₀`; using `strictConvexOn_abstractObj_n`, every
  stationary point of `F(x*, ·) + i_N` is in fact a strict global minimizer on `N`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal RealInnerProductSpace

namespace Papers.arxiv_2609_37489

/-! ### Proximal Iterates, Smooth Step Gradients, Convex Optimality, and Continuity -/

/-- Every iterate `n k` of a proximal BCD sequence belongs to the continuous feasible set `N`. -/
lemma isProximalBCDSeq_mem_N {m k : ℕ}
    {P Q : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {N : Set (EuclideanSpace ℝ (Fin k))}
    {lam : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin m)} {n : ℕ → EuclideanSpace ℝ (Fin k)}
    (hbcd : IsProximalBCDSeq P Q X N lam x n) (j : ℕ) : n j ∈ N := by
  cases j with
  | zero => exact hbcd.1
  | succ i => exact (hbcd.2.2.2 i).1

private lemma contDiffAt_half_mul_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (z₀ z : E) :
    ContDiffAt ℝ 1 (fun w : E ↦ (c / 2) * ‖w - z₀‖ ^ 2) z :=
  ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ).const_smul (c / 2)

private lemma norm_fderiv_half_mul_norm_sub_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : 0 ≤ c) (z₀ z : E) :
    ‖fderiv ℝ (fun w : E ↦ (c / 2) * ‖w - z₀‖ ^ 2) z‖ ≤ c * ‖z - z₀‖ := by
  have hfd : HasFDerivAt (fun w : E ↦ (c / 2) * ‖w - z₀‖ ^ 2)
      (c • innerSL ℝ (z - z₀)) z := by
    have h1 := ((hasFDerivAt_id z).sub (hasFDerivAt_const z₀ z)).norm_sq
    refine (h1.const_mul (c / 2)).congr_fderiv ?_
    ext v
    simp [smul_eq_mul]
    ring
  rw [hfd.fderiv, norm_smul, Real.norm_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  rw [innerSL_apply_apply]
  exact abs_real_inner_le_norm (z - z₀) v

private lemma proximalBCD_subgrad_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : E → ℝ) (N : Set E) {c : ℝ} (hc : 0 ≤ c) {z₀ z₁ : E} (hz₁ : z₁ ∈ N)
    (hmin : ∀ z ∈ N, Q z₁ + (c / 2) * ‖z₁ - z₀‖ ^ 2 ≤ Q z + (c / 2) * ‖z - z₀‖ ^ 2) :
    ∃ w ∈ VariationalAnalysis.limitingSubdiff
        (fun z ↦ (Q z : EReal) + VariationalAnalysis.charIndicator N z) z₁,
      ‖w‖ ≤ c * ‖z₁ - z₀‖ := by
  let φ : E → EReal := fun z ↦ (Q z : EReal) + VariationalAnalysis.charIndicator N z
  let g : E → ℝ := fun z ↦ (c / 2) * ‖z - z₀‖ ^ 2
  let ψ : E → EReal := fun z ↦ φ z + (g z : EReal)
  have hbot : ψ z₁ ≠ ⊥ := by
    simp [ψ, φ, VariationalAnalysis.charIndicator_of_mem hz₁]
  have htop : ψ z₁ ≠ ⊤ := by
    simp [ψ, φ, VariationalAnalysis.charIndicator_of_mem hz₁]
  have hloc : IsLocalMin ψ z₁ := Filter.Eventually.of_forall fun z ↦ by
    by_cases hz : z ∈ N
    · simp only [ψ, φ, VariationalAnalysis.charIndicator_of_mem hz₁,
        VariationalAnalysis.charIndicator_of_mem hz, add_zero, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      exact hmin z hz
    · simp [ψ, φ, VariationalAnalysis.charIndicator_of_notMem hz]
  have h0 : (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff ψ z₁ :=
    VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin hbot htop hloc
  have hw : (0 : E →L[ℝ] ℝ) - fderiv ℝ g z₁ ∈ VariationalAnalysis.limitingSubdiff φ z₁ :=
    (VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
      (contDiffAt_half_mul_norm_sub_sq c z₀ z₁)).1 h0
  refine ⟨-fderiv ℝ g z₁, ?_, ?_⟩
  · rwa [zero_sub] at hw
  · rw [norm_neg]
    exact norm_fderiv_half_mul_norm_sub_sq_le hc z₀ z₁

/-- On a convex set `N`, any limiting critical point of `(f · : EReal) + charIndicator N` for a
convex function `f` is a global minimizer on `N`. -/
lemma isMinOn_of_zero_mem_limitingSubdiff_convexOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {N : Set E} {x₀ : E}
    (hN : Convex ℝ N) (hf : ConvexOn ℝ N f) (hx₀ : x₀ ∈ N)
    (h0 : (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
      (fun x ↦ (f x : EReal) + VariationalAnalysis.charIndicator N x) x₀) :
    ∀ x ∈ N, f x₀ ≤ f x := by
  let φ : E → EReal := fun x ↦ (f x : EReal) + VariationalAnalysis.charIndicator N x
  have hconv_epi : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
    intro p hp q hq a b ha hb hab
    have hpN : p.1 ∈ N := by
      by_contra hnot
      simp only [φ, VariationalAnalysis.charIndicator_of_notMem hnot, EReal.coe_add_top,
        mem_ofPred_eq, top_le_iff] at hp
      exact EReal.coe_ne_top p.2 hp
    have hqN : q.1 ∈ N := by
      by_contra hnot
      simp only [φ, VariationalAnalysis.charIndicator_of_notMem hnot, EReal.coe_add_top,
        mem_ofPred_eq, top_le_iff] at hq
      exact EReal.coe_ne_top q.2 hq
    have hp_le : f p.1 ≤ p.2 := by
      simpa [φ, VariationalAnalysis.charIndicator_of_mem hpN] using hp
    have hq_le : f q.1 ≤ q.2 := by
      simpa [φ, VariationalAnalysis.charIndicator_of_mem hqN] using hq
    have hmem : a • p.1 + b • q.1 ∈ N := hN hpN hqN ha hb hab
    dsimp only [mem_ofPred_eq, φ]
    rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, VariationalAnalysis.charIndicator_of_mem hmem,
      add_zero, Prod.snd_add, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
      EReal.coe_le_coe_iff]
    have hconv_f := hf.2 hpN hqN ha hb hab
    simp only [smul_eq_mul] at hconv_f
    nlinarith
  have hsub :
      (0 : E →L[ℝ] ℝ) ∈ TauCeti.subdifferential (VariationalAnalysis.evalPairing E) φ x₀ := by
    rwa [← VariationalAnalysis.limitingSubdiff_eq_subdifferential_of_convex_epigraph hconv_epi]
  intro x hx
  have hle := TauCeti.add_le_of_mem_subdifferential (VariationalAnalysis.evalPairing E) hsub x
  simp only [φ, VariationalAnalysis.charIndicator_of_mem hx₀,
    VariationalAnalysis.charIndicator_of_mem hx, add_zero, VariationalAnalysis.evalPairing_apply,
    zero_apply] at hle
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, add_zero] at hle
  exact hle

/-- Strictly convex strengthening of `isMinOn_of_zero_mem_limitingSubdiff_convexOn`. -/
lemma strictMin_of_zero_mem_limitingSubdiff_strictConvexOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {N : Set E} {x₀ : E}
    (hN : Convex ℝ N) (hf : StrictConvexOn ℝ N f) (hx₀ : x₀ ∈ N)
    (h0 : (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
      (fun x ↦ (f x : EReal) + VariationalAnalysis.charIndicator N x) x₀)
    {x : E} (hx : x ∈ N) (hne : x ≠ x₀) :
    f x₀ < f x := by
  have hmin := isMinOn_of_zero_mem_limitingSubdiff_convexOn hN hf.convexOn hx₀ h0
  by_contra! hle
  have hmid : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x ∈ N :=
    hN hx₀ hx (by norm_num) (by norm_num) (by norm_num)
  have hstrict := hf.2 hx₀ hx hne.symm (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hm := hmin _ hmid
  simp only [smul_eq_mul] at hstrict
  linarith

private lemma continuousOn_sum_fin_conv {ι E : Type*} [TopologicalSpace E] (s : Finset ι)
    {f : ι → E → ℝ} {S : Set E} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun x _ ↦ by simp [Finset.sum_insert ha]

/-- Continuity of the SAA objective `saaObj ... x` on `learningBox k b` under `IsLearningStdDev`.
-/
theorem continuousOn_saaObj_n {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ}
    (hh : ∀ j, IsLearningStdDev (h j)) (hσ : ∀ j, 0 < σ j)
    (ζ : ℕ → ℝ) (M : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    ContinuousOn (fun n ↦ saaObj e d r h q g σ ζ M x n) (learningBox k b) := by
  have heq : (fun n ↦ saaObj e d r h q g σ ζ M x n) = fun n ↦
      e + (∑ j : Fin k, d j * n j) + inner ℝ r x +
        ((M : ℝ)⁻¹) * ∑ t ∈ Finset.range M, ∑ j : Fin k, h j (n j) (σ j) *
          ∑ i : Fin m, q j i * max 0 (ζ t + g j i x / h j (n j) (σ j)) := by
    ext n
    rw [saaObj_def, saaNonlinearObj_def]
  rw [heq]
  have hlin : ContinuousOn (fun n : EuclideanSpace ℝ (Fin k) ↦
      e + (∑ j : Fin k, d j * n j) + inner ℝ r x) (learningBox k b) :=
    (continuousOn_const.add (continuousOn_sum_fin_conv Finset.univ fun j _ ↦
      continuousOn_const.mul (EuclideanSpace.proj j).continuous.continuousOn)).add
      continuousOn_const
  refine hlin.add (continuousOn_const.mul (continuousOn_sum_fin_conv _ fun t _ ↦
    continuousOn_sum_fin_conv Finset.univ fun j _ ↦ ?_))
  have hh_cont : ContinuousOn (fun n : EuclideanSpace ℝ (Fin k) ↦ h j (n j) (σ j))
      (learningBox k b) :=
    ((hh j).2.2.2.1 (σ j) (hσ j)).continuousOn.comp
      (EuclideanSpace.proj j).continuous.continuousOn fun n hn ↦ (hn j).1
  refine hh_cont.mul (continuousOn_sum_fin_conv Finset.univ fun i _ ↦
    continuousOn_const.mul (continuousOn_const.sup (continuousOn_const.add ?_)))
  exact continuousOn_const.div hh_cont fun n hn ↦ ((hh j).1 (σ j) (hσ j) (n j) (hn j).1).ne'

/-! ### Sufficient Decrease (`lem:sifficient_decrease`) & Criticality (`lem:convergence`) -/

/-- **Lemma 7 (`lem:sifficient_decrease`)**: once `x k = xStar` for all `k ≥ K₀`, the proximal
`n`-step produces monotone descent with quadratic step gap
`Q xStar (n (k + 1)) + (lam k / 2) ‖n (k + 1) - n k‖² ≤ Q xStar (n k)`. -/
theorem proximalBCD_sufficient_decrease {m k : ℕ}
    {P Q : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {N : Set (EuclideanSpace ℝ (Fin k))}
    {lam : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin m)} {n : ℕ → EuclideanSpace ℝ (Fin k)}
    {xStar : EuclideanSpace ℝ (Fin m)} {K₀ : ℕ}
    (hbcd : IsProximalBCDSeq P Q X N lam x n) (hx : ∀ j ≥ K₀, x j = xStar) :
    (∀ j ≥ K₀,
      Q xStar (n (j + 1)) + (lam j / 2) * ‖n (j + 1) - n j‖ ^ 2 ≤ Q xStar (n j)) ∧
      Antitone (fun j ↦ Q xStar (n (j + K₀))) ∧
      ∀ j ≥ K₀, n (j + 1) ≠ n j → Q xStar (n (j + 1)) < Q xStar (n j) := by
  have hdec : ∀ j ≥ K₀,
      Q xStar (n (j + 1)) + (lam j / 2) * ‖n (j + 1) - n j‖ ^ 2 ≤ Q xStar (n j) := by
    intro j hj
    have hstep := (hbcd.2.2.2 j).2 (n j) (isProximalBCDSeq_mem_N hbcd j)
    rw [hx (j + 1) (by omega), sub_self, norm_zero] at hstep
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] using hstep
  refine ⟨hdec, antitone_nat_of_succ_le fun j ↦ ?_, fun j hj hne ↦ ?_⟩
  · have h1 := hdec (j + K₀) (by omega)
    have hnonneg : 0 ≤ (lam (j + K₀) / 2) * ‖n (j + K₀ + 1) - n (j + K₀)‖ ^ 2 :=
      mul_nonneg (div_nonneg (hbcd.2.1 _).le (by norm_num)) (sq_nonneg _)
    simpa [Nat.add_assoc, Nat.add_comm] using le_trans (le_add_of_nonneg_right hnonneg) h1
  · have hpos : 0 < (lam j / 2) * ‖n (j + 1) - n j‖ ^ 2 :=
      mul_pos (half_pos (hbcd.2.1 j)) (sq_pos_iff.2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hne)))
    linarith [hdec j hj]

private lemma unbounded_stepsize_witness_aux :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1))) (N : Set (EuclideanSpace ℝ (Fin 1)))
      (d : Fin 1 → ℝ) (h : Fin 1 → ℝ → ℝ → ℝ) (q : Fin 1 → Fin 1 → ℝ)
      (g : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (σ₀ : Fin 1 → ℝ)
      (lam : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 1))
      (n : ℕ → EuclideanSpace ℝ (Fin 1)) (nBar : EuclideanSpace ℝ (Fin 1)),
      let F := abstractObj (m := 1) (k := 1) 0 d 0 h q g σ₀
      X.Nonempty ∧ X.Finite ∧ N = learningBox 1 1 ∧
      (∀ j, IsLearningStdDev (h j)) ∧ (∀ j, 0 < σ₀ j) ∧ (∀ j i, 0 < q j i) ∧
      IsProximalBCDSeq F F X N lam x n ∧ (∀ k, x k = 0) ∧
      Tendsto n atTop (𝓝 nBar) ∧ nBar ∈ N ∧
      (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ∉
        VariationalAnalysis.limitingSubdiff
          (fun z ↦ (F 0 z : EReal) + VariationalAnalysis.charIndicator N z) nBar ∧
      IsLocalStableAt F X x n nBar ∧
      ¬ ∃ xStar ∈ X, Tendsto x atTop (𝓝 xStar) ∧ IsBlockwiseLocalMin F X N xStar nBar := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let N : Set (EuclideanSpace ℝ (Fin 1)) := learningBox 1 1
  let d : Fin 1 → ℝ := fun _ ↦ 1
  let h : Fin 1 → ℝ → ℝ → ℝ := fun _ ↦ benchmarkStdDev 1
  let q : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let g : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ _ ↦ 0
  let σ₀ : Fin 1 → ℝ := fun _ ↦ 1
  let F := abstractObj (m := 1) (k := 1) 0 d 0 h q g σ₀
  let q₀ : Fin 1 → ℝ := fun _ ↦ 1
  let g₀ : Fin 1 → ℝ := fun _ ↦ 0
  let φ : ℝ → ℝ := customerSubproblemObj 1 (benchmarkStdDev 1) q₀ g₀ 1
  let n : ℕ → EuclideanSpace ℝ (Fin 1) :=
    fun k ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 / 2 + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k)
  let nBar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
  let lam : ℕ → ℝ := fun k ↦ deriv φ (n (k + 1) 0) / (n k 0 - n (k + 1) 0)
  have hh : ∀ j, IsLearningStdDev (h j) := fun _ ↦ isLearningStdDev_benchmarkStdDev one_pos
  have hn_mem : ∀ k, n k ∈ N := fun k j ↦ by
    have hpow_pos : 0 < (1 / 2 : ℝ) ^ k := by positivity
    have hpow_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simp only [n, Set.mem_Icc]
    constructor <;> linarith
  have hstep_pos : ∀ k, 0 < n k 0 - n (k + 1) 0 := fun k ↦ by
    have hpow : 0 < (1 / 2 : ℝ) ^ k := by positivity
    simp only [n]
    rw [pow_succ']
    linarith
  have hd_gt : criticalSamplingCost (benchmarkStdDev 1) q₀ g₀ 1 < 1 := by
    rw [criticalSamplingCost_def, customerSumA_def]
    have hbm_deriv : HasDerivAt (fun t : ℝ ↦ benchmarkStdDev 1 t 1) (-(1 / 2 : ℝ)) 0 := by
      have h10 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) + 1 * t) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 1).const_add 1
      have hs : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + 1 * t)) (1 / 2) 0 := by
        simpa using h10.sqrt (by norm_num)
      have hinv := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div hs (by norm_num)
      refine (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv
        (by norm_num)
      rw [benchmarkStdDev_def]
    have hdw : derivWithin (fun t ↦ benchmarkStdDev 1 t 1) (Set.Ici 0) 0 = -(1 / 2 : ℝ) :=
      hbm_deriv.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
    have hpdf_lt : gaussianPDFReal 0 1 (0 / benchmarkStdDev 1 0 1) < 1 := by
      rw [zero_div, TauCeti.Probability.gaussianPDFReal_zero_one,
        show -(0 ^ 2 / 2 : ℝ) = 0 by ring, Real.exp_zero, mul_one, inv_lt_one_iff₀]
      right
      rw [Real.lt_sqrt (by norm_num)]
      linarith [Real.two_le_pi]
    rw [hdw]
    simp only [q₀, g₀, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul,
      neg_neg]
    linarith
  have hstrict_mono : StrictMonoOn φ (Set.Ici 0) :=
    (subproblem_strictMonoOn_iff 1 g₀ (hh 0) one_pos (fun _ ↦ one_pos)).2 hd_gt.le
  have hconv_φ : StrictConvexOn ℝ (Set.Ici 0) φ :=
    (subproblem_strictConvexOn_and_strictMonoOn_derivWithin 1 g₀ (hh 0) one_pos
      (fun _ ↦ one_pos)).1
  have hderiv_pos : ∀ {t : ℝ}, 0 < t → 0 < deriv φ t := fun {t} ht ↦ by
    have hlt0 : 0 < t / 2 := half_pos ht
    have hm := (subproblem_strictConvexOn_and_strictMonoOn_derivWithin 1 g₀ (hh 0) one_pos
      (fun _ ↦ one_pos)).2 (Set.mem_Ici.2 hlt0.le) (Set.mem_Ici.2 ht.le) (by linarith)
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hlt0),
      derivWithin_of_mem_nhds (Ici_mem_nhds ht)] at hm
    have hd_nonneg : 0 ≤ deriv φ (t / 2) := by
      have hhd := (hasDerivWithinAt_customerSubproblemObj 1 q₀ g₀ (hh 0)
        one_pos hlt0.le).hasDerivAt (Ici_mem_nhds hlt0)
      rw [hhd.deriv]
      have hsl := (hasDerivAt_iff_tendsto_slope_zero.1 hhd).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi (0 : ℝ)) fun _ hs ↦ ne_of_gt (Set.mem_Ioi.1 hs))
      refine ge_of_tendsto hsl ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have hlt_s := hstrict_mono (a := t / 2) (b := t / 2 + s)
        (Set.mem_Ici.2 hlt0.le) (Set.mem_Ici.2 (by linarith)) (by linarith)
      simp only [smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hs.le) (sub_nonneg.2 hlt_s.le)
    linarith
  have hderiv_n : ∀ k, 0 < deriv φ (n (k + 1) 0) := fun k ↦ by
    apply hderiv_pos
    have hpow : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    simp only [n]
    linarith
  have hF_eq : ∀ z : EuclideanSpace ℝ (Fin 1), F 0 z = φ (z 0) := fun z ↦ by
    simp only [F, abstractObj_eq_sum_customerSubproblemObj, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, inner_zero_right, zero_add]
    rfl
  have hbcd : IsProximalBCDSeq F F X N lam (fun _ ↦ 0) n := by
    refine ⟨hn_mem 0, fun k ↦ div_pos (hderiv_n k) (hstep_pos k),
      fun k ↦ ⟨rfl, fun z hz ↦ by rw [Set.mem_singleton_iff.1 hz]⟩,
      fun k ↦ ⟨hn_mem (k + 1), fun z hz ↦ ?_⟩⟩
    rw [hF_eq (n (k + 1)), hF_eq z]
    have hnorm_sq : ∀ w : EuclideanSpace ℝ (Fin 1),
        ‖w - n k‖ ^ 2 = (w 0 - n k 0) ^ 2 := fun w ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs]
    rw [hnorm_sq (n (k + 1)), hnorm_sq z]
    let ψ : ℝ → ℝ := fun t ↦ φ t + (lam k / 2) * (t - n k 0) ^ 2
    have hquad_conv : ConvexOn ℝ (Set.Ici 0) (fun t ↦ (lam k / 2) * (t - n k 0) ^ 2) :=
      (((Even.convexOn_pow (by decide : Even 2)).comp_affineMap
        ((AffineMap.id ℝ ℝ) - AffineMap.const ℝ ℝ (n k 0))).smul
        (div_pos (div_pos (hderiv_n k) (hstep_pos k)) zero_lt_two).le).subset
        (Set.subset_univ _) (convex_Ici 0)
    have hψ_conv : ConvexOn ℝ (Set.Ici 0) ψ := hconv_φ.convexOn.add hquad_conv
    have hn1_pos : 0 < n (k + 1) 0 := by
      have hpow : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity
      simp only [n]
      linarith
    have hφ_deriv : HasDerivAt φ (deriv φ (n (k + 1) 0)) (n (k + 1) 0) :=
      ((hasDerivWithinAt_customerSubproblemObj 1 q₀ g₀ (hh 0) one_pos
        hn1_pos.le).hasDerivAt (Ici_mem_nhds hn1_pos)).differentiableAt.hasDerivAt
    have hq_deriv : HasDerivAt (fun t ↦ (lam k / 2) * (t - n k 0) ^ 2)
        (lam k * (n (k + 1) 0 - n k 0)) (n (k + 1) 0) := by
      have hsub : HasDerivAt (fun t : ℝ ↦ t - n k 0) 1 (n (k + 1) 0) :=
        (hasDerivAt_id (n (k + 1) 0)).sub_const _
      have hsq : HasDerivAt (fun t : ℝ ↦ (t - n k 0) ^ 2) (2 * (n (k + 1) 0 - n k 0))
          (n (k + 1) 0) := by
        simpa using hsub.fun_pow 2
      exact (hsq.const_mul (lam k / 2)).congr_deriv (by ring)
    have hψ_deriv : HasDerivAt ψ 0 (n (k + 1) 0) := by
      refine (hφ_deriv.add hq_deriv).congr_deriv ?_
      dsimp only [lam]
      have hne : n k 0 - n (k + 1) 0 ≠ 0 := (hstep_pos k).ne'
      field_simp [hne]
      ring
    let x₀ : ℝ := n (k + 1) 0
    let y : ℝ := z 0
    have haff : HasDerivAt (fun t ↦ x₀ + t * (y - x₀)) (y - x₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y - x₀)).const_add x₀
    have hψ_deriv' : HasDerivAt ψ 0 (x₀ + 0 * (y - x₀)) := by
      simpa [x₀] using hψ_deriv
    have hcomp : HasDerivAt (fun t ↦ ψ (x₀ + t * (y - x₀))) 0 0 := by
      simpa [Function.comp_def] using (hψ_deriv'.comp 0 haff).congr_deriv (by simp)
    have hsl := (hasDerivAt_iff_tendsto_slope_zero.1 hcomp).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi (0 : ℝ)) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.1 ht))
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (ψ (x₀ + t * (y - x₀)) - ψ x₀) ≤ ψ y - ψ x₀ := by
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨Set.Iio 1, Iio_mem_nhds zero_lt_one,
        fun t ⟨ht1, ht0⟩ ↦ ?_⟩
      have hmem : x₀ ∈ Set.Ici (0 : ℝ) := hn1_pos.le
      have hy_mem : y ∈ Set.Ici (0 : ℝ) := (hz 0).1
      have hconv_t := hψ_conv.2 hmem hy_mem (sub_nonneg.2 (Set.mem_Iio.1 ht1).le)
        (Set.mem_Ioi.1 ht0).le (by ring)
      simp only [smul_eq_mul] at hconv_t
      have hpt : (1 - t) * x₀ + t * y = x₀ + t * (y - x₀) := by ring
      rw [hpt] at hconv_t
      have hdiff : ψ (x₀ + t * (y - x₀)) - ψ x₀ ≤ t * (ψ y - ψ x₀) := by linarith
      calc t⁻¹ * (ψ (x₀ + t * (y - x₀)) - ψ x₀) ≤ t⁻¹ * (t * (ψ y - ψ x₀)) :=
            mul_le_mul_of_nonneg_left hdiff (inv_nonneg.2 (Set.mem_Ioi.1 ht0).le)
        _ = ψ y - ψ x₀ := by field_simp [(Set.mem_Ioi.1 ht0).ne']
    have hle0 : 0 ≤ ψ y - ψ x₀ := le_of_tendsto hsl (hev.mono fun t ht ↦ by simpa using ht)
    change ψ x₀ ≤ ψ y
    linarith
  have hlim : Tendsto n atTop (𝓝 nBar) := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hpi : Tendsto (fun k : ℕ ↦ fun _ : Fin 1 ↦ 1 / 2 + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k)
        atTop (𝓝 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) :=
      tendsto_pi_nhds.2 fun _ ↦ by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hpow)
    exact (e.continuous.tendsto _).comp hpi
  have hnBar_mem : nBar ∈ N := fun j ↦ by simp [nBar]; norm_num
  have hnot_crit : (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ∉
      VariationalAnalysis.limitingSubdiff
        (fun z ↦ (F 0 z : EReal) + VariationalAnalysis.charIndicator N z) nBar := by
    intro h0
    have hstrict := strictConvexOn_abstractObj_n 0 d 0 h q g σ₀ 0 hh (fun _ ↦ one_pos)
      (fun _ _ ↦ one_pos)
    have hconvN : ConvexOn ℝ N (F 0) :=
      ⟨convex_learningBox 1 1, fun a ha b hb u v hu hv huv ↦
        hstrict.convexOn.2 (fun j ↦ (ha j).1) (fun j ↦ (hb j).1) hu hv huv⟩
    have hmin := isMinOn_of_zero_mem_limitingSubdiff_convexOn (convex_learningBox 1 1) hconvN
      hnBar_mem h0 0 (fun j ↦ by simp)
    rw [hF_eq nBar, hF_eq 0] at hmin
    have hlt := hstrict_mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (by norm_num))
      (show (0 : ℝ) < 1 / 2 by norm_num)
    have hn0 : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
    have hnBar0 : nBar 0 = 1 / 2 := rfl
    rw [hnBar0, hn0] at hmin
    linarith
  have hstab : IsLocalStableAt F X (fun _ ↦ 0) n nBar := fun _ ↦
    ⟨0, rfl, 0, fun j _ ↦ ⟨rfl, fun z hz ↦ by rw [Set.mem_singleton_iff.1 hz]⟩⟩
  have hnot_block : ¬ ∃ xStar ∈ X, Tendsto (fun _ : ℕ ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      atTop (𝓝 xStar) ∧ IsBlockwiseLocalMin F X N xStar nBar := by
    rintro ⟨xStar, hxStar, _, hblock⟩
    rw [Set.mem_singleton_iff] at hxStar
    subst hxStar
    obtain ⟨_, _, _, ε, hε, hmin_loc⟩ := hblock
    have hstrict := strictConvexOn_abstractObj_n 0 d 0 h q g σ₀ 0 hh (fun _ ↦ one_pos)
      (fun _ _ ↦ one_pos)
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ N := fun j ↦ by simp
    have hpos_nb : 0 < 1 + ‖nBar‖ := by positivity
    obtain ⟨t, ht0, ht1⟩ : ∃ t : ℝ, 0 < t ∧ t < min 1 (ε / (1 + ‖nBar‖)) :=
      ⟨min (1 / 2) (ε / (2 * (1 + ‖nBar‖))), lt_min (by norm_num) (by positivity),
        lt_min (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
          ((min_le_right _ _).trans_lt (by
            rw [show ε / (2 * (1 + ‖nBar‖)) = (ε / (1 + ‖nBar‖)) / 2 by
              field_simp [hpos_nb.ne']]
            exact half_lt_self (div_pos hε hpos_nb)))⟩
    have ht_lt1 : t < 1 := ht1.trans_le (min_le_left _ _)
    have hpt_mem : (1 - t) • nBar + t • (0 : EuclideanSpace ℝ (Fin 1)) ∈
        N ∩ Metric.ball nBar ε := by
      refine ⟨convex_learningBox 1 1 hnBar_mem h0_mem (sub_nonneg.2 ht_lt1.le) ht0.le (by ring),
        ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : (1 - t) • nBar + t • (0 : EuclideanSpace ℝ (Fin 1)) - nBar = (-t) • nBar := by
        simp [sub_smul]
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_neg (neg_neg_iff_pos.2 ht0), neg_neg]
      have ht_lt : t < ε / (1 + ‖nBar‖) := ht1.trans_le (min_le_right _ _)
      have hmul := (lt_div_iff₀ (by positivity : 0 < 1 + ‖nBar‖)).1 ht_lt
      nlinarith [norm_nonneg nBar]
    have hle_loc := hmin_loc _ hpt_mem
    have hne_0 : nBar ≠ 0 := by
      intro h0eq
      have hval := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h0eq
      simp [nBar] at hval
    have hlt_strict := hstrict.2 (fun j ↦ (hnBar_mem j).1) (fun j ↦ (h0_mem j).1) hne_0
      (sub_pos.2 ht_lt1) ht0 (by ring)
    have hlt_0 : F 0 0 < F 0 nBar := by
      rw [hF_eq 0, hF_eq nBar]
      exact hstrict_mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (by norm_num))
        (show (0 : ℝ) < 1 / 2 by norm_num)
    simp only [smul_eq_mul] at hlt_strict
    nlinarith [ht0, ht_lt1]
  exact ⟨X, N, d, h, q, g, σ₀, lam, fun _ ↦ 0, n, nBar,
    ⟨0, rfl⟩, Set.finite_singleton 0, rfl, hh, fun _ ↦ one_pos, fun _ _ ↦ one_pos,
    hbcd, fun _ ↦ rfl, hlim, hnBar_mem, hnot_crit, hstab, hnot_block⟩

/-- **Note #5 (`lem:convergence`)**: with only `∀ k, 0 < lam k` (unbounded stepsizes
`lam k → ∞`), even on `benchmarkStdDev 1` with `X = {0}` and strictly convex KL objective,
`IsProximalBCDSeq` can converge to an interior non-critical point `nBar = 1/2`. -/
theorem lem_convergence_unbounded_stepsize_counterexample :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1))) (N : Set (EuclideanSpace ℝ (Fin 1)))
      (d : Fin 1 → ℝ) (h : Fin 1 → ℝ → ℝ → ℝ) (q : Fin 1 → Fin 1 → ℝ)
      (g : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (σ₀ : Fin 1 → ℝ)
      (lam : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 1))
      (n : ℕ → EuclideanSpace ℝ (Fin 1)) (nBar : EuclideanSpace ℝ (Fin 1)),
      let F := abstractObj (m := 1) (k := 1) 0 d 0 h q g σ₀
      X.Nonempty ∧ X.Finite ∧ N = learningBox 1 1 ∧
      (∀ j, IsLearningStdDev (h j)) ∧ (∀ j, 0 < σ₀ j) ∧ (∀ j i, 0 < q j i) ∧
      IsProximalBCDSeq F F X N lam x n ∧ (∀ k, x k = 0) ∧
      Tendsto n atTop (𝓝 nBar) ∧ nBar ∈ N ∧
      (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ∉
        VariationalAnalysis.limitingSubdiff
          (fun z ↦ (F 0 z : EReal) + VariationalAnalysis.charIndicator N z) nBar := by
  obtain ⟨X, N, d, h, q, g, σ₀, lam, x, n, nBar, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    _, _⟩ := unbounded_stepsize_witness_aux
  exact ⟨X, N, d, h, q, g, σ₀, lam, x, n, nBar, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- **Note #5 (`thm:min_convergence`)**: without a uniform upper stepsize bound `lam j ≤ lamMax`,
all hypotheses of `thm:min_convergence` (`X.Finite`, `IsLearningStdDev`, `q > 0`, `σ > 0`,
`IsProximalBCDSeq`, `Tendsto n`, and `IsLocalStableAt`) can hold while `{n^k}` converges to a
non-minimizer failing `IsBlockwiseLocalMin`. -/
theorem thm_min_convergence_unbounded_stepsize_counterexample :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1))) (N : Set (EuclideanSpace ℝ (Fin 1)))
      (d : Fin 1 → ℝ) (h : Fin 1 → ℝ → ℝ → ℝ) (q : Fin 1 → Fin 1 → ℝ)
      (g : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (σ₀ : Fin 1 → ℝ)
      (lam : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 1))
      (n : ℕ → EuclideanSpace ℝ (Fin 1)) (nBar : EuclideanSpace ℝ (Fin 1)),
      let F := abstractObj (m := 1) (k := 1) 0 d 0 h q g σ₀
      X.Nonempty ∧ X.Finite ∧ N = learningBox 1 1 ∧
      (∀ j, IsLearningStdDev (h j)) ∧ (∀ j, 0 < σ₀ j) ∧ (∀ j i, 0 < q j i) ∧
      IsProximalBCDSeq F F X N lam x n ∧
      Tendsto n atTop (𝓝 nBar) ∧ nBar ∈ N ∧
      IsLocalStableAt F X x n nBar ∧
      ¬ ∃ xStar ∈ X, Tendsto x atTop (𝓝 xStar) ∧ IsBlockwiseLocalMin F X N xStar nBar := by
  obtain ⟨X, N, d, h, q, g, σ₀, lam, x, n, nBar, h1, h2, h3, h4, h5, h6, h7, _, h9, h10, _,
    h12, h13⟩ := unbounded_stepsize_witness_aux
  exact ⟨X, N, d, h, q, g, σ₀, lam, x, n, nBar, h1, h2, h3, h4, h5, h6, h7, h9, h10, h12, h13⟩

/-- If `n k → nBar`, `x` stabilizes at `xStar`, `Q xStar` is continuous on closed `N`, and
stepsizes are bounded above (`lam k ≤ lamMax`), then `nBar ∈ N` is a critical point of
`Q xStar · + charIndicator N`. -/
theorem proximalBCD_limit_critical_of_tendsto {m k : ℕ}
    {P Q : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {N : Set (EuclideanSpace ℝ (Fin k))}
    {lam : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin m)} {n : ℕ → EuclideanSpace ℝ (Fin k)}
    {xStar : EuclideanSpace ℝ (Fin m)} {nBar : EuclideanSpace ℝ (Fin k)}
    {K₀ : ℕ} {lamMax : ℝ}
    (hbcd : IsProximalBCDSeq P Q X N lam x n)
    (hN_closed : IsClosed N) (hcont : ContinuousOn (Q xStar) N)
    (hx : ∀ j ≥ K₀, x j = xStar) (hlam_le : ∀ j, lam j ≤ lamMax)
    (hlim : Tendsto n atTop (𝓝 nBar)) :
    nBar ∈ N ∧
      (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff
          (fun z ↦ (Q xStar z : EReal) + VariationalAnalysis.charIndicator N z) nBar := by
  have hn_mem : ∀ j, n j ∈ N := isProximalBCDSeq_mem_N hbcd
  have hnBar_mem : nBar ∈ N := hN_closed.mem_of_tendsto hlim (Filter.Eventually.of_forall hn_mem)
  let φ : EuclideanSpace ℝ (Fin k) → EReal :=
    fun z ↦ (Q xStar z : EReal) + VariationalAnalysis.charIndicator N z
  have hex : ∀ j : ℕ, ∃ w ∈ VariationalAnalysis.limitingSubdiff φ (n (j + K₀ + 1)),
      ‖w‖ ≤ lam (j + K₀) * ‖n (j + K₀ + 1) - n (j + K₀)‖ := fun j ↦ by
    refine proximalBCD_subgrad_step (Q xStar) N (hbcd.2.1 _).le (hn_mem _) fun z hz ↦ ?_
    have hstep := (hbcd.2.2.2 (j + K₀)).2 z hz
    rwa [hx (j + K₀ + 1) (by omega)] at hstep
  choose w hw_mem hw_norm using hex
  have hu : Tendsto (fun j ↦ n (j + K₀ + 1)) atTop (𝓝 nBar) :=
    hlim.comp (tendsto_add_atTop_nat (K₀ + 1))
  have hu0 : Tendsto (fun j ↦ n (j + K₀)) atTop (𝓝 nBar) :=
    hlim.comp (tendsto_add_atTop_nat K₀)
  have hdiff_zero : Tendsto (fun j ↦ ‖n (j + K₀ + 1) - n (j + K₀)‖) atTop (𝓝 0) := by
    simpa [sub_self] using (hu.sub hu0).norm
  have hlam_nonneg : 0 ≤ lamMax := (hbcd.2.1 0).le.trans (hlam_le 0)
  have hw_tend : Tendsto w atTop (𝓝 (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := lamMax)).mul hdiff_zero)
      (fun _ ↦ norm_nonneg _) fun j ↦ ?_
    calc ‖w j‖ ≤ lam (j + K₀) * ‖n (j + K₀ + 1) - n (j + K₀)‖ := hw_norm j
      _ ≤ lamMax * ‖n (j + K₀ + 1) - n (j + K₀)‖ :=
          mul_le_mul_of_nonneg_right (hlam_le _) (norm_nonneg _)
  have hval_tend : Tendsto (fun j ↦ (φ (n (j + K₀ + 1))).toReal) atTop (𝓝 (φ nBar).toReal) := by
    have hQ : Tendsto (fun j ↦ Q xStar (n (j + K₀ + 1))) atTop (𝓝 (Q xStar nBar)) :=
      (hcont nBar hnBar_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu
          (Filter.Eventually.of_forall fun j ↦ hn_mem _))
    refine (hQ.congr fun j ↦ ?_).trans ?_
    · simp [φ, VariationalAnalysis.charIndicator_of_mem (hn_mem _)]
    · simp [φ, VariationalAnalysis.charIndicator_of_mem hnBar_mem]
  exact ⟨hnBar_mem, VariationalAnalysis.mem_limitingSubdiff_of_tendsto
    (by simp [VariationalAnalysis.charIndicator_of_mem hnBar_mem])
    (by simp [VariationalAnalysis.charIndicator_of_mem hnBar_mem])
    hw_mem hu hval_tend hw_tend⟩

/-- **Lemma 8 (`lem:convergence`, repaired)**: under stabilization `∀ k ≥ K₀, x k = xStar`,
uniform stepsize bounds `0 < lamMin ≤ lam k ≤ lamMax`, continuity of `Q xStar` on compact `N`,
and subdifferential KL regularity (`VariationalAnalysis.IsSubdiffKLFun`), the sequence `{n^k}` has
finite length `Summable (fun k ↦ ‖n (k + 1) - n k‖)` and converges to a critical point
`nBar ∈ N` of `Q xStar · + charIndicator N`. -/
theorem proximalBCD_tendsto_critical {m k : ℕ}
    {P Q : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {N : Set (EuclideanSpace ℝ (Fin k))}
    {lam : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin m)} {n : ℕ → EuclideanSpace ℝ (Fin k)}
    {xStar : EuclideanSpace ℝ (Fin m)} {K₀ : ℕ} {lamMin lamMax : ℝ}
    (hbcd : IsProximalBCDSeq P Q X N lam x n)
    (hN_comp : IsCompact N) (hN_closed : IsClosed N)
    (hcont : ContinuousOn (Q xStar) N)
    (hkl : VariationalAnalysis.IsSubdiffKLFun
      (fun z ↦ (Q xStar z : EReal) + VariationalAnalysis.charIndicator N z))
    (hx : ∀ j ≥ K₀, x j = xStar)
    (hlamMin_pos : 0 < lamMin) (hlam_ge : ∀ j, lamMin ≤ lam j)
    (hlam_le : ∀ j, lam j ≤ lamMax) :
    Summable (fun j ↦ ‖n (j + 1) - n j‖) ∧
      ∃ nBar ∈ N, Tendsto n atTop (𝓝 nBar) ∧
        (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff
            (fun z ↦ (Q xStar z : EReal) + VariationalAnalysis.charIndicator N z) nBar := by
  let φ : EuclideanSpace ℝ (Fin k) → EReal :=
    fun z ↦ (Q xStar z : EReal) + VariationalAnalysis.charIndicator N z
  let u : ℕ → EuclideanSpace ℝ (Fin k) := fun j ↦ n (j + K₀)
  have hu_mem : ∀ j, u j ∈ N := fun j ↦ isProximalBCDSeq_mem_N hbcd (j + K₀)
  have hbot : ∀ z, φ z ≠ ⊥ := fun z ↦
    EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot N z⟩
  have hbdd : Bornology.IsBounded (range u) :=
    hN_comp.isBounded.subset (Set.range_subset_iff.2 hu_mem)
  have htop : ∀ j, φ (u j) ≠ ⊤ := fun j ↦ by
    simp [φ, VariationalAnalysis.charIndicator_of_mem (hu_mem j)]
  have hH1 : ∃ a > (0 : ℝ), ∀ j,
      φ (u (j + 1)) + ((a * ‖u (j + 1) - u j‖ ^ 2 : ℝ) : EReal) ≤ φ (u j) := by
    refine ⟨lamMin / 2, half_pos hlamMin_pos, fun j ↦ ?_⟩
    have hdec := (proximalBCD_sufficient_decrease hbcd hx).1 (j + K₀) (by omega)
    have hidx : u (j + 1) = n (j + K₀ + 1) := by dsimp only [u]; ring_nf
    have hge : lamMin / 2 * ‖u (j + 1) - u j‖ ^ 2 ≤
        lam (j + K₀) / 2 * ‖u (j + 1) - u j‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hlam_ge _) (by norm_num))
        (sq_nonneg _)
    simp only [φ, VariationalAnalysis.charIndicator_of_mem (hu_mem _), add_zero,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [hidx] at hge ⊢
    exact le_trans (add_le_add_right hge _) hdec
  have hH2 : ∃ b > (0 : ℝ), ∀ j,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff φ (u (j + 1)), ‖w‖ ≤ b * ‖u (j + 1) - u j‖ := by
    have hlamMax_pos : 0 < lamMax := hlamMin_pos.trans_le ((hlam_ge 0).trans (hlam_le 0))
    refine ⟨lamMax, hlamMax_pos, fun j ↦ ?_⟩
    have hidx : u (j + 1) = n (j + K₀ + 1) := by dsimp only [u]; ring_nf
    obtain ⟨w, hw_mem, hw_norm⟩ :=
      proximalBCD_subgrad_step (Q xStar) N (hbcd.2.1 _).le (hu_mem (j + 1)) fun z hz ↦ by
        have hstep := (hbcd.2.2.2 (j + K₀)).2 z hz
        rw [hx (j + K₀ + 1) (by omega)] at hstep
        simpa [u, hidx] using hstep
    refine ⟨w, hw_mem, hw_norm.trans ?_⟩
    rw [hidx]
    exact mul_le_mul_of_nonneg_right (hlam_le _) (norm_nonneg _)
  have hH3 : ∀ (z : EuclideanSpace ℝ (Fin k)) (σ : ℕ → ℕ), StrictMono σ →
      Tendsto (u ∘ σ) atTop (𝓝 z) →
      φ z ≠ ⊤ ∧ Tendsto (fun j ↦ (φ (u (σ j))).toReal) atTop (𝓝 (φ z).toReal) := by
    intro z σ _ hlim
    have hz_mem : z ∈ N :=
      hN_closed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun j ↦ hu_mem (σ j))
    refine ⟨by simp [φ, VariationalAnalysis.charIndicator_of_mem hz_mem], ?_⟩
    have hQ : Tendsto (fun j ↦ Q xStar (u (σ j))) atTop (𝓝 (Q xStar z)) :=
      (hcont z hz_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Filter.Eventually.of_forall fun j ↦ hu_mem (σ j)))
    refine (hQ.congr fun j ↦ ?_).trans ?_
    · simp [φ, VariationalAnalysis.charIndicator_of_mem (hu_mem (σ j))]
    · simp [φ, VariationalAnalysis.charIndicator_of_mem hz_mem]
  obtain ⟨_, _, hsum, nBar, hnBar_lim, hnBar_crit⟩ :=
    PaperLib.Optimization.summable_norm_sub_and_tendsto_of_kl_descent hbot hkl hbdd htop hH1 hH2 hH3
  have hn_lim : Tendsto n atTop (𝓝 nBar) := (tendsto_add_atTop_iff_nat K₀).1 hnBar_lim
  have hnBar_mem : nBar ∈ N :=
    hN_closed.mem_of_tendsto hn_lim (Filter.Eventually.of_forall (isProximalBCDSeq_mem_N hbcd))
  have hsum_all : Summable (fun j ↦ ‖n (j + 1) - n j‖) :=
    (summable_nat_add_iff K₀).1 (by simpa [u, Nat.add_assoc, Nat.add_comm] using hsum)
  exact ⟨hsum_all, nBar, hnBar_mem, hn_lim, hnBar_crit⟩

/-- Unconditional `benchmarkStdDev` version of Lemma 8 (`lem:convergence`) for `Q = abstractObj`,
discharging KL regularity via `isSubdiffKLFun_abstractObj_benchmark`. -/
theorem proximalBCD_tendsto_critical_abstractObj_benchmark {m k : ℕ} [Nonempty (Fin m)]
    (e b : ℝ) (hb : 0 ≤ b) (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m))
    {ω σ : Fin k → ℝ} (hω : ∀ j, 0 < ω j) (hσ : ∀ j, 0 < σ j)
    {q : Fin k → Fin m → ℝ} (hq : ∀ j i, 0 < q j i)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    {P : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {lam : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin m)} {n : ℕ → EuclideanSpace ℝ (Fin k)}
    {xStar : EuclideanSpace ℝ (Fin m)} {K₀ : ℕ} {lamMin lamMax : ℝ}
    (hbcd : IsProximalBCDSeq P (abstractObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ)
      X (learningBox k b) lam x n)
    (hx : ∀ j ≥ K₀, x j = xStar) (hlamMin_pos : 0 < lamMin)
    (hlam_ge : ∀ j, lamMin ≤ lam j) (hlam_le : ∀ j, lam j ≤ lamMax) :
    Summable (fun j ↦ ‖n (j + 1) - n j‖) ∧
      ∃ nBar ∈ learningBox k b, Tendsto n atTop (𝓝 nBar) ∧
        (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff
            (fun z ↦ (abstractObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ xStar z : EReal) +
              VariationalAnalysis.charIndicator (learningBox k b) z) nBar :=
  proximalBCD_tendsto_critical hbcd (isCompact_learningBox k b) (isClosed_learningBox k b)
    (continuousOn_abstractObj_n e b d r q g (fun j ↦ isLearningStdDev_benchmarkStdDev (hω j)) hσ
      xStar)
    (isSubdiffKLFun_abstractObj_benchmark e b hb d r hω hσ hq g xStar)
    hx hlamMin_pos hlam_ge hlam_le

/-- General `D`-definable version of Lemma 8 (`lem:convergence`) for `Q = abstractObj`, in any
geometric o-minimal structure `D` expanding `Real.restrictedAnalyticFamily` (in particular
`Real.anDivOMinimalStructure`) in which each `h_j(·; σ_j)` is definable on `[0, b]`. -/
theorem proximalBCD_tendsto_critical_abstractObj_of_isDefinable {D : Real.OMinimalStructure}
    (hExp : D.IsExpansion Real.restrictedAnalyticFamily) {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (hh : ∀ j, IsLearningStdDev (h j))
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ}
    (hσ : ∀ j, 0 < σ j)
    (hh_def : ∀ j, D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j)))
    {P : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {lam : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin m)} {n : ℕ → EuclideanSpace ℝ (Fin k)}
    {xStar : EuclideanSpace ℝ (Fin m)} {K₀ : ℕ} {lamMin lamMax : ℝ}
    (hbcd : IsProximalBCDSeq P (abstractObj e d r h q g σ) X (learningBox k b) lam x n)
    (hx : ∀ j ≥ K₀, x j = xStar) (hlamMin_pos : 0 < lamMin)
    (hlam_ge : ∀ j, lamMin ≤ lam j) (hlam_le : ∀ j, lam j ≤ lamMax) :
    Summable (fun j ↦ ‖n (j + 1) - n j‖) ∧
      ∃ nBar ∈ learningBox k b, Tendsto n atTop (𝓝 nBar) ∧
        (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff
            (fun z ↦ (abstractObj e d r h q g σ xStar z : EReal) +
              VariationalAnalysis.charIndicator (learningBox k b) z) nBar :=
  proximalBCD_tendsto_critical hbcd (isCompact_learningBox k b) (isClosed_learningBox k b)
    (continuousOn_abstractObj_n e b d r q g hh hσ xStar)
    (isSubdiffKLFun_abstractObj_of_isLearningStdDev hExp e b d r hh q g hσ xStar hh_def)
    hx hlamMin_pos hlam_ge hlam_le

/-- General `D`-definable version of Lemma 8 (`lem:convergence`) for `Q = saaObj`, in any
`D : Real.OMinimalStructure` in which each `h_j(·; σ_j)` is definable on `[0, b]`. -/
theorem proximalBCD_tendsto_critical_saaObj_of_isDefinable {D : Real.OMinimalStructure}
    {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m))
    {h : Fin k → ℝ → ℝ → ℝ} (hh : ∀ j, IsLearningStdDev (h j)) (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ} (hσ : ∀ j, 0 < σ j)
    (hh_def : ∀ j, D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j)))
    (ζ : ℕ → ℝ) (M : ℕ)
    {P : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {lam : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin m)} {n : ℕ → EuclideanSpace ℝ (Fin k)}
    {xStar : EuclideanSpace ℝ (Fin m)} {K₀ : ℕ} {lamMin lamMax : ℝ}
    (hbcd : IsProximalBCDSeq P (saaObj e d r h q g σ ζ M) X (learningBox k b) lam x n)
    (hx : ∀ j ≥ K₀, x j = xStar) (hlamMin_pos : 0 < lamMin)
    (hlam_ge : ∀ j, lamMin ≤ lam j) (hlam_le : ∀ j, lam j ≤ lamMax) :
    Summable (fun j ↦ ‖n (j + 1) - n j‖) ∧
      ∃ nBar ∈ learningBox k b, Tendsto n atTop (𝓝 nBar) ∧
        (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff
            (fun z ↦ (saaObj e d r h q g σ ζ M xStar z : EReal) +
              VariationalAnalysis.charIndicator (learningBox k b) z) nBar :=
  proximalBCD_tendsto_critical hbcd (isCompact_learningBox k b) (isClosed_learningBox k b)
    (continuousOn_saaObj_n e b d r q g hh hσ ζ M xStar)
    (isSubdiffKLFun_saaObj e b d r q g σ ζ M xStar hh_def fun j t ht ↦
      ((hh j).1 (σ j) (hσ j) t ht.1).ne')
    hx hlamMin_pos hlam_ge hlam_le

/-! ### Local Stability (`rem:stability`) and Local-Min Convergence (`thm:min_convergence`) -/

/-- **Remark (`rem:stability`)**: if `X` is finite, each `P z` is continuous on `N`, and `xBar`
is the unique global minimizer of `P · nBar` on `X`, then any `x`-optimal proximal BCD sequence
satisfies `IsLocalStableAt P X x n nBar`. -/
theorem isLocalStableAt_of_unique_argmin {m k : ℕ}
    {P : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {N : Set (EuclideanSpace ℝ (Fin k))}
    {x : ℕ → EuclideanSpace ℝ (Fin m)} {n : ℕ → EuclideanSpace ℝ (Fin k)}
    {xBar : EuclideanSpace ℝ (Fin m)} {nBar : EuclideanSpace ℝ (Fin k)}
    (hX_fin : X.Finite) (hxBar : xBar ∈ X)
    (huniq : ∀ z ∈ X, z ≠ xBar → P xBar nBar < P z nBar)
    (hcont : ∀ z ∈ X, ContinuousOn (P z) N) (hn_mem : ∀ j, n j ∈ N) (hnBar : nBar ∈ N)
    (hx_step : ∀ j, x (j + 1) ∈ X ∧ ∀ z ∈ X, P (x (j + 1)) (n j) ≤ P z (n j)) :
    IsLocalStableAt P X x n nBar := by
  intro hlim
  have hev_z : ∀ z ∈ hX_fin.toFinset.erase xBar, ∀ᶠ j in atTop, P xBar (n j) < P z (n j) := by
    intro z hz
    have hzX : z ∈ X := hX_fin.mem_toFinset.1 (Finset.mem_of_mem_erase hz)
    have hne : z ≠ xBar := Finset.ne_of_mem_erase hz
    have hdiff : ContinuousOn (fun w ↦ P z w - P xBar w) N :=
      (hcont z hzX).sub (hcont xBar hxBar)
    have hlim_diff : Tendsto (fun j ↦ P z (n j) - P xBar (n j)) atTop
        (𝓝 (P z nBar - P xBar nBar)) :=
      (hdiff nBar hnBar).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Filter.Eventually.of_forall hn_mem))
    have hpos : 0 < P z nBar - P xBar nBar := sub_pos.2 (huniq z hzX hne)
    exact (hlim_diff.eventually (lt_mem_nhds hpos)).mono fun j hj ↦ sub_pos.1 hj
  have hev_all : ∀ᶠ j in atTop, ∀ z ∈ X, z ≠ xBar → P xBar (n j) < P z (n j) := by
    filter_upwards [(Filter.eventually_all_finset (hX_fin.toFinset.erase xBar)).2 hev_z] with j hj
    intro z hzX hne
    exact hj z (Finset.mem_erase.2 ⟨hne, hX_fin.mem_toFinset.2 hzX⟩)
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev_all
  refine ⟨xBar, hxBar, K, fun j hj ↦ ⟨?_, fun z hz ↦ ?_⟩⟩
  · rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨i, rfl⟩
    have hstep := hx_step i
    by_contra hne
    linarith [hK i (by omega) (x (i + 1)) hstep.1 hne, hstep.2 xBar hxBar]
  · by_cases hzx : z = xBar
    · subst hzx; exact le_rfl
    · exact (hK j hj.le z hz hzx).le

private lemma joint_strict_local_min_of_finite_X {m k : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {N : Set (EuclideanSpace ℝ (Fin k))}
    {xStar : EuclideanSpace ℝ (Fin m)} {nStar : EuclideanSpace ℝ (Fin k)}
    (hX_fin : X.Finite)
    (hx_min : ∀ z ∈ X, F xStar nStar ≤ F z nStar)
    (hn_strict : ∀ n ∈ N, n ≠ nStar → F xStar nStar < F xStar n) :
    ∃ r > (0 : ℝ), ∀ x' ∈ X ∩ Metric.ball xStar r, ∀ n' ∈ N,
      F xStar nStar ≤ F x' n' ∧ ((x', n') ≠ (xStar, nStar) → F xStar nStar < F x' n') := by
  let S : Finset (EuclideanSpace ℝ (Fin m)) := hX_fin.toFinset.erase xStar
  obtain ⟨r, hr_pos, hr_disj⟩ : ∃ r > (0 : ℝ), ∀ z ∈ X, z ∈ Metric.ball xStar r → z = xStar := by
    by_cases hS : S.Nonempty
    · let r := S.inf' hS fun z ↦ dist z xStar
      have hr_pos : 0 < r := (Finset.lt_inf'_iff hS).2 fun z hz ↦
        dist_pos.2 (Finset.ne_of_mem_erase hz)
      refine ⟨r, hr_pos, fun z hzX hzr ↦ ?_⟩
      by_contra hne
      have hzS : z ∈ S := Finset.mem_erase.2 ⟨hne, hX_fin.mem_toFinset.2 hzX⟩
      exact (Metric.mem_ball.1 hzr).not_ge (Finset.inf'_le (f := fun z ↦ dist z xStar) hzS)
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨1, zero_lt_one, fun z hzX _ ↦ ?_⟩
      by_contra hne
      have hzS : z ∈ S := Finset.mem_erase.2 ⟨hne, hX_fin.mem_toFinset.2 hzX⟩
      simp [hS] at hzS
  refine ⟨r, hr_pos, fun x' hx' n' hn' ↦ ?_⟩
  have hx_eq : x' = xStar := hr_disj x' hx'.1 hx'.2
  subst hx_eq
  refine ⟨?_, fun hne ↦ hn_strict n' hn' fun hn_eq ↦ hne (Prod.ext rfl hn_eq)⟩
  by_cases hn_eq : n' = nStar
  · subst hn_eq; exact le_rfl
  · exact (hn_strict n' hn' hn_eq).le

private lemma joint_strict_local_min_ball_of_finite_X {m k : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {N : Set (EuclideanSpace ℝ (Fin k))}
    {xStar : EuclideanSpace ℝ (Fin m)} {nStar : EuclideanSpace ℝ (Fin k)}
    (hX_fin : X.Finite)
    (hx_min : ∀ z ∈ X, F xStar nStar ≤ F z nStar)
    {ε : ℝ}
    (hn_strict : ∀ n ∈ N ∩ Metric.ball nStar ε, n ≠ nStar → F xStar nStar < F xStar n) :
    ∃ r > (0 : ℝ), ∀ x' ∈ X ∩ Metric.ball xStar r, ∀ n' ∈ N ∩ Metric.ball nStar ε,
      F xStar nStar ≤ F x' n' ∧ ((x', n') ≠ (xStar, nStar) → F xStar nStar < F x' n') := by
  let S : Finset (EuclideanSpace ℝ (Fin m)) := hX_fin.toFinset.erase xStar
  obtain ⟨r, hr_pos, hr_disj⟩ : ∃ r > (0 : ℝ), ∀ z ∈ X, z ∈ Metric.ball xStar r → z = xStar := by
    by_cases hS : S.Nonempty
    · let r := S.inf' hS fun z ↦ dist z xStar
      have hr_pos : 0 < r := (Finset.lt_inf'_iff hS).2 fun z hz ↦
        dist_pos.2 (Finset.ne_of_mem_erase hz)
      refine ⟨r, hr_pos, fun z hzX hzr ↦ ?_⟩
      by_contra hne
      have hzS : z ∈ S := Finset.mem_erase.2 ⟨hne, hX_fin.mem_toFinset.2 hzX⟩
      exact (Metric.mem_ball.1 hzr).not_ge (Finset.inf'_le (f := fun z ↦ dist z xStar) hzS)
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨1, zero_lt_one, fun z hzX _ ↦ ?_⟩
      by_contra hne
      have hzS : z ∈ S := Finset.mem_erase.2 ⟨hne, hX_fin.mem_toFinset.2 hzX⟩
      simp [hS] at hzS
  refine ⟨r, hr_pos, fun x' hx' n' hn' ↦ ?_⟩
  have hx_eq : x' = xStar := hr_disj x' hx'.1 hx'.2
  subst hx_eq
  refine ⟨?_, fun hne ↦ hn_strict n' hn' fun hn_eq ↦ hne (Prod.ext rfl hn_eq)⟩
  by_cases hn_eq : n' = nStar
  · subst hn_eq; exact le_rfl
  · exact (hn_strict n' hn' hn_eq).le

private lemma tendsto_eventually_const {α : Type*} [TopologicalSpace α] {x : ℕ → α} {xStar : α}
    {K : ℕ} (hK : ∀ j > K, x j = xStar) :
    Tendsto x atTop (𝓝 xStar) :=
  tendsto_atTop_of_eventually_const fun j hj ↦ hK j hj

private lemma isBlockwiseLocalMin_and_joint_abstractObj {m k : ℕ} [Nonempty (Fin m)]
    (e b : ℝ) (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ}
    (hh : ∀ j, IsLearningStdDev (h j)) {q : Fin k → Fin m → ℝ} (hq : ∀ j i, 0 < q j i)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ} (hσ : ∀ j, 0 < σ j)
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite)
    {xStar : EuclideanSpace ℝ (Fin m)} {nStar : EuclideanSpace ℝ (Fin k)}
    (hxStar : xStar ∈ X) (hnStar : nStar ∈ learningBox k b)
    (hx_min : ∀ z ∈ X, abstractObj e d r h q g σ xStar nStar ≤ abstractObj e d r h q g σ z nStar)
    (hcrit : (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff
        (fun z ↦ (abstractObj e d r h q g σ xStar z : EReal) +
          VariationalAnalysis.charIndicator (learningBox k b) z) nStar) :
    IsBlockwiseLocalMin (abstractObj e d r h q g σ) X (learningBox k b) xStar nStar ∧
      ∃ r₀ > (0 : ℝ), ∀ x' ∈ X ∩ Metric.ball xStar r₀, ∀ n' ∈ learningBox k b,
        abstractObj e d r h q g σ xStar nStar ≤ abstractObj e d r h q g σ x' n' ∧
        ((x', n') ≠ (xStar, nStar) →
          abstractObj e d r h q g σ xStar nStar < abstractObj e d r h q g σ x' n') := by
  let F := abstractObj e d r h q g σ
  let N := learningBox k b
  have hstrict_raw := strictConvexOn_abstractObj_n e d r h q g σ xStar hh hσ hq
  have hstrict_N : StrictConvexOn ℝ N (F xStar) :=
    ⟨convex_learningBox k b, fun a ha b' hb' hne u v hu hv huv ↦
      hstrict_raw.2 (fun j ↦ (ha j).1) (fun j ↦ (hb' j).1) hne hu hv huv⟩
  have hn_global : ∀ n' ∈ N, F xStar nStar ≤ F xStar n' :=
    isMinOn_of_zero_mem_limitingSubdiff_convexOn (convex_learningBox k b) hstrict_N.convexOn
      hnStar hcrit
  have hn_strict : ∀ n' ∈ N, n' ≠ nStar → F xStar nStar < F xStar n' := fun n' hn' hne ↦
    strictMin_of_zero_mem_limitingSubdiff_strictConvexOn (convex_learningBox k b) hstrict_N
      hnStar hcrit hn' hne
  refine ⟨⟨hxStar, hnStar, hx_min, 1, zero_lt_one, fun n' hn' ↦ hn_global n' hn'.1⟩,
    joint_strict_local_min_of_finite_X hX_fin hx_min hn_strict⟩

/-- **Theorem 3 (`thm:min_convergence`)**: for `P = Q = F` (`abstractObj`), if `{n^k}` converges
to `nStar`, `IsLocalStableAt` holds, and `lam k ≤ lamMax`, then `{x^k}` converges (eventually
constant at `xStar`), `(xStar, nStar)` is blockwise stationary (`∈ blockStationarySet F X N`),
is a blockwise local minimum (`IsBlockwiseLocalMin F X N xStar nStar`), and is a joint strict
local minimum of `F` over `X × N` (covering boundary cases `nStar j = b` and `d j = d₀`). -/
theorem thm_min_convergence {m k : ℕ} [Nonempty (Fin m)] (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ}
    (hh : ∀ j, IsLearningStdDev (h j)) {q : Fin k → Fin m → ℝ} (hq : ∀ j i, 0 < q j i)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ} (hσ : ∀ j, 0 < σ j)
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite)
    {lam : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin m)} {n : ℕ → EuclideanSpace ℝ (Fin k)}
    {nStar : EuclideanSpace ℝ (Fin k)} {lamMax : ℝ}
    (hbcd : IsProximalBCDSeq (abstractObj e d r h q g σ) (abstractObj e d r h q g σ)
      X (learningBox k b) lam x n)
    (hlim : Tendsto n atTop (𝓝 nStar))
    (hstab : IsLocalStableAt (abstractObj e d r h q g σ) X x n nStar)
    (hlam_le : ∀ j, lam j ≤ lamMax) :
    ∃ xStar ∈ X, nStar ∈ learningBox k b ∧
      Tendsto x atTop (𝓝 xStar) ∧
      (xStar, nStar) ∈ blockStationarySet (abstractObj e d r h q g σ) X (learningBox k b) ∧
      IsBlockwiseLocalMin (abstractObj e d r h q g σ) X (learningBox k b) xStar nStar ∧
      ∃ r₀ > (0 : ℝ), ∀ x' ∈ X ∩ Metric.ball xStar r₀, ∀ n' ∈ learningBox k b,
        abstractObj e d r h q g σ xStar nStar ≤ abstractObj e d r h q g σ x' n' ∧
        ((x', n') ≠ (xStar, nStar) →
          abstractObj e d r h q g σ xStar nStar < abstractObj e d r h q g σ x' n') := by
  let F := abstractObj e d r h q g σ
  let N := learningBox k b
  obtain ⟨xStar, hxStar, K, hK⟩ := hstab hlim
  have hK1 : ∀ j ≥ K + 1, x j = xStar := fun j hj ↦ (hK j (by omega)).1
  obtain ⟨hnStar_mem, hcrit⟩ := proximalBCD_limit_critical_of_tendsto hbcd
    (isClosed_learningBox k b) (continuousOn_abstractObj_n e b d r q g hh hσ xStar)
    hK1 hlam_le hlim
  have hn_mem : ∀ j, n j ∈ N := isProximalBCDSeq_mem_N hbcd
  have hx_min : ∀ z ∈ X, F xStar nStar ≤ F z nStar := fun z hz ↦ by
    have hF_x : Tendsto (fun j ↦ F xStar (n j)) atTop (𝓝 (F xStar nStar)) :=
      (continuousOn_abstractObj_n e b d r q g hh hσ xStar nStar hnStar_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Filter.Eventually.of_forall hn_mem))
    have hF_z : Tendsto (fun j ↦ F z (n j)) atTop (𝓝 (F z nStar)) :=
      (continuousOn_abstractObj_n e b d r q g hh hσ z nStar hnStar_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Filter.Eventually.of_forall hn_mem))
    exact le_of_tendsto_of_tendsto hF_x hF_z
      (eventually_atTop.2 ⟨K + 1, fun j hj ↦ (hK j hj).2 z hz⟩)
  obtain ⟨hblock, hjoint⟩ :=
    isBlockwiseLocalMin_and_joint_abstractObj e b d r hh hq g hσ hX_fin hxStar hnStar_mem
      hx_min hcrit
  exact ⟨xStar, hxStar, hnStar_mem, tendsto_eventually_const hK1,
    ⟨hxStar, hnStar_mem, hcrit, hx_min⟩, hblock, hjoint⟩

/-- Unconditional `benchmarkStdDev` version of `thm:min_convergence`: once `{x^k}` stabilizes
and `0 < lamMin ≤ lam k ≤ lamMax`, `{n^k}` automatically converges with finite length to a
blockwise stationary point, blockwise local minimum, and joint strict local minimum of `F`. -/
theorem thm_min_convergence_benchmark {m k : ℕ} [Nonempty (Fin m)] (e b : ℝ) (hb : 0 ≤ b)
    (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m)) {ω σ : Fin k → ℝ}
    (hω : ∀ j, 0 < ω j) (hσ : ∀ j, 0 < σ j) {q : Fin k → Fin m → ℝ} (hq : ∀ j i, 0 < q j i)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite)
    {lam : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin m)} {n : ℕ → EuclideanSpace ℝ (Fin k)}
    {xStar : EuclideanSpace ℝ (Fin m)} {K₀ : ℕ} {lamMin lamMax : ℝ}
    (hbcd : IsProximalBCDSeq (abstractObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ)
      (abstractObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ) X (learningBox k b) lam x n)
    (hxStar : xStar ∈ X)
    (hstab : ∀ j ≥ K₀, x j = xStar ∧
      ∀ z ∈ X, abstractObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ xStar (n j) ≤
        abstractObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ z (n j))
    (hlamMin_pos : 0 < lamMin) (hlam_ge : ∀ j, lamMin ≤ lam j)
    (hlam_le : ∀ j, lam j ≤ lamMax) :
    Summable (fun j ↦ ‖n (j + 1) - n j‖) ∧
      ∃ nStar ∈ learningBox k b, Tendsto n atTop (𝓝 nStar) ∧
        (xStar, nStar) ∈ blockStationarySet
          (abstractObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ) X (learningBox k b) ∧
        IsBlockwiseLocalMin
          (abstractObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ) X (learningBox k b)
          xStar nStar ∧
        ∃ r₀ > (0 : ℝ), ∀ x' ∈ X ∩ Metric.ball xStar r₀, ∀ n' ∈ learningBox k b,
          abstractObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ xStar nStar ≤
            abstractObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ x' n' ∧
          ((x', n') ≠ (xStar, nStar) →
            abstractObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ xStar nStar <
              abstractObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ x' n') := by
  have hh : ∀ j, IsLearningStdDev (fun t s ↦ benchmarkStdDev (ω j) t s) :=
    fun j ↦ isLearningStdDev_benchmarkStdDev (hω j)
  obtain ⟨hsum, nStar, hnStar, hlim, hcrit⟩ :=
    proximalBCD_tendsto_critical_abstractObj_benchmark e b hb d r hω hσ hq g hbcd
      (fun j hj ↦ (hstab j hj).1) hlamMin_pos hlam_ge hlam_le
  have hstab' : IsLocalStableAt
      (abstractObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ) X x n nStar :=
    fun _ ↦ ⟨xStar, hxStar, K₀, fun j hj ↦ hstab j hj.le⟩
  obtain ⟨xBar, _, _, hlim_x, hstat, hblock, hjoint⟩ :=
    thm_min_convergence e b d r hh hq g hσ hX_fin hbcd hlim hstab' hlam_le
  have hx_eq : xBar = xStar :=
    tendsto_nhds_unique hlim_x (tendsto_eventually_const fun j hj ↦ (hstab j hj.le).1)
  subst hx_eq
  exact ⟨hsum, nStar, hnStar, hlim, hstat, hblock, hjoint⟩

/-- General `D`-definable version of `thm:min_convergence`: in any geometric o-minimal structure
`D` expanding `Real.restrictedAnalyticFamily` (in particular `Real.anDivOMinimalStructure`) in
which each `h_j(·; σ_j)` is definable on `[0, b]`, once `{x^k}` stabilizes and
`0 < lamMin ≤ lam k ≤ lamMax`, `{n^k}` automatically converges with finite length to a blockwise
stationary point, blockwise local minimum, and joint strict local minimum of `F`. -/
theorem thm_min_convergence_of_isDefinable {D : Real.OMinimalStructure}
    (hExp : D.IsExpansion Real.restrictedAnalyticFamily) {m k : ℕ} [Nonempty (Fin m)] (e b : ℝ)
    (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ}
    (hh : ∀ j, IsLearningStdDev (h j)) {q : Fin k → Fin m → ℝ} (hq : ∀ j i, 0 < q j i)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ} (hσ : ∀ j, 0 < σ j)
    (hh_def : ∀ j, D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j)))
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite)
    {lam : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin m)} {n : ℕ → EuclideanSpace ℝ (Fin k)}
    {xStar : EuclideanSpace ℝ (Fin m)} {K₀ : ℕ} {lamMin lamMax : ℝ}
    (hbcd : IsProximalBCDSeq (abstractObj e d r h q g σ) (abstractObj e d r h q g σ)
      X (learningBox k b) lam x n)
    (hxStar : xStar ∈ X)
    (hstab : ∀ j ≥ K₀, x j = xStar ∧
      ∀ z ∈ X, abstractObj e d r h q g σ xStar (n j) ≤ abstractObj e d r h q g σ z (n j))
    (hlamMin_pos : 0 < lamMin) (hlam_ge : ∀ j, lamMin ≤ lam j)
    (hlam_le : ∀ j, lam j ≤ lamMax) :
    Summable (fun j ↦ ‖n (j + 1) - n j‖) ∧
      ∃ nStar ∈ learningBox k b, Tendsto n atTop (𝓝 nStar) ∧
        (xStar, nStar) ∈ blockStationarySet (abstractObj e d r h q g σ) X (learningBox k b) ∧
        IsBlockwiseLocalMin (abstractObj e d r h q g σ) X (learningBox k b) xStar nStar ∧
        ∃ r₀ > (0 : ℝ), ∀ x' ∈ X ∩ Metric.ball xStar r₀, ∀ n' ∈ learningBox k b,
          abstractObj e d r h q g σ xStar nStar ≤ abstractObj e d r h q g σ x' n' ∧
          ((x', n') ≠ (xStar, nStar) →
            abstractObj e d r h q g σ xStar nStar < abstractObj e d r h q g σ x' n') := by
  obtain ⟨hsum, nStar, hnStar, hlim, _⟩ :=
    proximalBCD_tendsto_critical hbcd (isCompact_learningBox k b) (isClosed_learningBox k b)
      (continuousOn_abstractObj_n e b d r q g hh hσ xStar)
      (isSubdiffKLFun_abstractObj_of_isLearningStdDev hExp e b d r hh q g hσ xStar hh_def)
      (fun j hj ↦ (hstab j hj).1) hlamMin_pos hlam_ge hlam_le
  have hstab' : IsLocalStableAt (abstractObj e d r h q g σ) X x n nStar :=
    fun _ ↦ ⟨xStar, hxStar, K₀, fun j hj ↦ hstab j hj.le⟩
  obtain ⟨xBar, _, _, hlim_x, hstat, hblock, hjoint⟩ :=
    thm_min_convergence e b d r hh hq g hσ hX_fin hbcd hlim hstab' hlam_le
  have hx_eq : xBar = xStar :=
    tendsto_nhds_unique hlim_x (tendsto_eventually_const fun j hj ↦ (hstab j hj.le).1)
  subst hx_eq
  exact ⟨hsum, nStar, hnStar, hlim, hstat, hblock, hjoint⟩

/-! ### Convergence of the SAA Algorithm (`thm:min_convergence_SAA`) -/

private lemma blockwise_and_joint_of_hasQuadraticGrowthAt {m k : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {N : Set (EuclideanSpace ℝ (Fin k))}
    (hX_fin : X.Finite) {xStar : EuclideanSpace ℝ (Fin m)} {nStar : EuclideanSpace ℝ (Fin k)}
    (hxStar : xStar ∈ X) (hnStar : nStar ∈ N)
    (hx_min : ∀ z ∈ X, F xStar nStar ≤ F z nStar)
    (hqg : HasQuadraticGrowthAt
      (fun z ↦ (F xStar z : EReal) + VariationalAnalysis.charIndicator N z) N nStar) :
    IsBlockwiseLocalMin F X N xStar nStar ∧
      ∃ ε > (0 : ℝ), ∃ r₀ > (0 : ℝ),
        ∀ x' ∈ X ∩ Metric.ball xStar r₀, ∀ n' ∈ N ∩ Metric.ball nStar ε,
          F xStar nStar ≤ F x' n' ∧ ((x', n') ≠ (xStar, nStar) → F xStar nStar < F x' n') := by
  obtain ⟨_, _, _, ε, hε, c, hc, hquad⟩ := hqg
  have hn_loc : ∀ n' ∈ N ∩ Metric.ball nStar ε, F xStar nStar ≤ F xStar n' := fun n' hn' ↦ by
    have hq := hquad n' hn'
    simp only [VariationalAnalysis.charIndicator_of_mem hnStar,
      VariationalAnalysis.charIndicator_of_mem hn'.1, add_zero, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hq
    have hnn : 0 ≤ c / 2 * ‖n' - nStar‖ ^ 2 := mul_nonneg (half_pos hc).le (sq_nonneg _)
    linarith
  have hn_strict : ∀ n' ∈ N ∩ Metric.ball nStar ε, n' ≠ nStar → F xStar nStar < F xStar n' :=
    fun n' hn' hne ↦ by
      have hq := hquad n' hn'
      simp only [VariationalAnalysis.charIndicator_of_mem hnStar,
        VariationalAnalysis.charIndicator_of_mem hn'.1, add_zero, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hq
      have hpos : 0 < c / 2 * ‖n' - nStar‖ ^ 2 :=
        mul_pos (half_pos hc) (sq_pos_iff.2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hne)))
      linarith
  exact ⟨⟨hxStar, hnStar, hx_min, ε, hε, hn_loc⟩, ε, hε,
    joint_strict_local_min_ball_of_finite_X hX_fin hx_min hn_strict⟩

/-- **Theorem 4 (`thm:min_convergence_SAA`, pathwise)**: for any sample sequence `ζ : ℕ → ℝ`,
if `IsProximalBCDSeq` for `F_M ζ M` satisfies `Tendsto n atTop (𝓝 nStarM)`, `IsLocalStableAt`,
and `HasQuadraticGrowthAt` at `nStarM` (on `N`), then `{x^k}` stabilizes at `xStarM`, and
`(xStarM, nStarM)` is a blockwise and joint strict local minimum of `F_M ζ M` over `X × N` (and
belongs to `blockStationarySet (F_M ζ M) X N` when `lam k ≤ lamMax`). -/
theorem thm_min_convergence_SAA_pathwise {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (hh : ∀ j, IsLearningStdDev (h j))
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    {σ : Fin k → ℝ} (hσ : ∀ j, 0 < σ j) (ζ : ℕ → ℝ) (M : ℕ)
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite)
    {lam : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin m)} {n : ℕ → EuclideanSpace ℝ (Fin k)}
    {nStarM : EuclideanSpace ℝ (Fin k)}
    (hbcd : IsProximalBCDSeq (saaObj e d r h q g σ ζ M) (saaObj e d r h q g σ ζ M)
      X (learningBox k b) lam x n)
    (hlim : Tendsto n atTop (𝓝 nStarM))
    (hstab : IsLocalStableAt (saaObj e d r h q g σ ζ M) X x n nStarM)
    (hqg : ∀ xBar ∈ X, (∀ᶠ j in atTop, x j = xBar) →
      HasQuadraticGrowthAt
        (fun z ↦ (saaObj e d r h q g σ ζ M xBar z : EReal) +
          VariationalAnalysis.charIndicator (learningBox k b) z) (learningBox k b) nStarM) :
    ∃ xStarM ∈ X, nStarM ∈ learningBox k b ∧
      Tendsto x atTop (𝓝 xStarM) ∧
      IsBlockwiseLocalMin (saaObj e d r h q g σ ζ M) X (learningBox k b) xStarM nStarM ∧
      (∀ lamMax : ℝ, (∀ j, lam j ≤ lamMax) →
        (xStarM, nStarM) ∈ blockStationarySet (saaObj e d r h q g σ ζ M) X (learningBox k b)) ∧
      ∃ ε > (0 : ℝ), ∃ r₀ > (0 : ℝ),
        ∀ x' ∈ X ∩ Metric.ball xStarM r₀, ∀ n' ∈ learningBox k b ∩ Metric.ball nStarM ε,
          saaObj e d r h q g σ ζ M xStarM nStarM ≤ saaObj e d r h q g σ ζ M x' n' ∧
          ((x', n') ≠ (xStarM, nStarM) →
            saaObj e d r h q g σ ζ M xStarM nStarM < saaObj e d r h q g σ ζ M x' n') := by
  let FM := saaObj e d r h q g σ ζ M
  let N := learningBox k b
  obtain ⟨xStarM, hxStarM, K, hK⟩ := hstab hlim
  have hn_mem : ∀ j, n j ∈ N := isProximalBCDSeq_mem_N hbcd
  have hnStarM : nStarM ∈ N :=
    (isClosed_learningBox k b).mem_of_tendsto hlim (Filter.Eventually.of_forall hn_mem)
  have hx_ev : ∀ᶠ j in atTop, x j = xStarM :=
    eventually_atTop.2 ⟨K + 1, fun j hj ↦ (hK j hj).1⟩
  have hcont_n : ∀ z : EuclideanSpace ℝ (Fin m), ContinuousOn (FM z) N :=
    fun z ↦ continuousOn_saaObj_n e b d r q g hh hσ ζ M z
  have hx_min : ∀ z ∈ X, FM xStarM nStarM ≤ FM z nStarM := fun z hz ↦ by
    have hF_x : Tendsto (fun j ↦ FM xStarM (n j)) atTop (𝓝 (FM xStarM nStarM)) :=
      (hcont_n xStarM nStarM hnStarM).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Filter.Eventually.of_forall hn_mem))
    have hF_z : Tendsto (fun j ↦ FM z (n j)) atTop (𝓝 (FM z nStarM)) :=
      (hcont_n z nStarM hnStarM).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Filter.Eventually.of_forall hn_mem))
    exact le_of_tendsto_of_tendsto hF_x hF_z
      (eventually_atTop.2 ⟨K + 1, fun j hj ↦ (hK j hj).2 z hz⟩)
  obtain ⟨hblock, ε, hε, r₀, hr₀, hjoint⟩ :=
    blockwise_and_joint_of_hasQuadraticGrowthAt hX_fin hxStarM hnStarM hx_min
      (hqg xStarM hxStarM hx_ev)
  refine ⟨xStarM, hxStarM, hnStarM,
    tendsto_eventually_const (fun j hj ↦ (hK j hj).1),
    hblock, ?_, ε, hε, r₀, hr₀, hjoint⟩
  intro lamMax hlam_le
  have hcrit := proximalBCD_limit_critical_of_tendsto (K₀ := K + 1) hbcd
    (isClosed_learningBox k b) (hcont_n xStarM) (fun j hj ↦ (hK j (by omega)).1) hlam_le hlim
  exact ⟨hxStarM, hnStarM, hcrit.2, hx_min⟩

/-- **Theorem 4 (`thm:min_convergence_SAA`, a.s. on `N(0, 1)^{⊗ℕ}`)**: pathwise SAA local-min
convergence holds with probability `1` under `Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1`. -/
theorem thm_min_convergence_SAA_ae {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (hh : ∀ j, IsLearningStdDev (h j))
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    {σ : Fin k → ℝ} (hσ : ∀ j, 0 < σ j) (M : ℕ)
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite)
    {lam : (ℕ → ℝ) → ℕ → ℝ} {x : (ℕ → ℝ) → ℕ → EuclideanSpace ℝ (Fin m)}
    {n : (ℕ → ℝ) → ℕ → EuclideanSpace ℝ (Fin k)} {nStarM : (ℕ → ℝ) → EuclideanSpace ℝ (Fin k)}
    (hae : ∀ᵐ ζ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1),
      IsProximalBCDSeq (saaObj e d r h q g σ ζ M) (saaObj e d r h q g σ ζ M)
        X (learningBox k b) (lam ζ) (x ζ) (n ζ) ∧
      Tendsto (n ζ) atTop (𝓝 (nStarM ζ)) ∧
      IsLocalStableAt (saaObj e d r h q g σ ζ M) X (x ζ) (n ζ) (nStarM ζ) ∧
      ∀ xBar ∈ X, (∀ᶠ j in atTop, x ζ j = xBar) →
        HasQuadraticGrowthAt
          (fun z ↦ (saaObj e d r h q g σ ζ M xBar z : EReal) +
            VariationalAnalysis.charIndicator (learningBox k b) z)
          (learningBox k b) (nStarM ζ)) :
    ∀ᵐ ζ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1),
      ∃ xStarM ∈ X, nStarM ζ ∈ learningBox k b ∧
        Tendsto (x ζ) atTop (𝓝 xStarM) ∧
        IsBlockwiseLocalMin (saaObj e d r h q g σ ζ M) X (learningBox k b) xStarM (nStarM ζ) ∧
        (∀ lamMax : ℝ, (∀ j, lam ζ j ≤ lamMax) →
          (xStarM, nStarM ζ) ∈ blockStationarySet (saaObj e d r h q g σ ζ M) X (learningBox k b)) ∧
        ∃ ε > (0 : ℝ), ∃ r₀ > (0 : ℝ),
          ∀ x' ∈ X ∩ Metric.ball xStarM r₀, ∀ n' ∈ learningBox k b ∩ Metric.ball (nStarM ζ) ε,
            saaObj e d r h q g σ ζ M xStarM (nStarM ζ) ≤ saaObj e d r h q g σ ζ M x' n' ∧
            ((x', n') ≠ (xStarM, nStarM ζ) →
              saaObj e d r h q g σ ζ M xStarM (nStarM ζ) < saaObj e d r h q g σ ζ M x' n') :=
  hae.mono fun ζ ⟨hbcd, hlim, hstab, hqg⟩ ↦
    thm_min_convergence_SAA_pathwise e b d r hh q g hσ ζ M hX_fin hbcd hlim hstab hqg

/-- Unconditional `benchmarkStdDev` version of `thm:min_convergence_SAA` (a.s. on `N(0, 1)^{⊗ℕ}`):
once `{x^k}` stabilizes with `0 < lamMin ≤ lam k ≤ lamMax`, `isSubdiffKLFun_saaObj_benchmark`
yields finite-length convergence of `{n^k}` to a critical point `nStarM`, which under quadratic
growth is a blockwise and joint strict local minimum of `F_M`. -/
theorem thm_min_convergence_SAA_benchmark_ae {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {ω σ : Fin k → ℝ} (hω : ∀ j, 0 < ω j) (hσ : ∀ j, 0 < σ j)
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (M : ℕ)
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite)
    {lam : (ℕ → ℝ) → ℕ → ℝ} {x : (ℕ → ℝ) → ℕ → EuclideanSpace ℝ (Fin m)}
    {n : (ℕ → ℝ) → ℕ → EuclideanSpace ℝ (Fin k)}
    {xStarM : (ℕ → ℝ) → EuclideanSpace ℝ (Fin m)} {K₀ : (ℕ → ℝ) → ℕ}
    {lamMin lamMax : (ℕ → ℝ) → ℝ}
    (hae : ∀ᵐ ζ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1),
      IsProximalBCDSeq (saaObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ ζ M)
        (saaObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ ζ M)
        X (learningBox k b) (lam ζ) (x ζ) (n ζ) ∧
      xStarM ζ ∈ X ∧
      (∀ j ≥ K₀ ζ, x ζ j = xStarM ζ ∧
        ∀ z ∈ X, saaObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ ζ M (xStarM ζ) (n ζ j) ≤
          saaObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ ζ M z (n ζ j)) ∧
      0 < lamMin ζ ∧ (∀ j, lamMin ζ ≤ lam ζ j) ∧ (∀ j, lam ζ j ≤ lamMax ζ) ∧
      ∀ nBar ∈ learningBox k b, Tendsto (n ζ) atTop (𝓝 nBar) →
        HasQuadraticGrowthAt
          (fun z ↦ (saaObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ ζ M (xStarM ζ) z : EReal) +
            VariationalAnalysis.charIndicator (learningBox k b) z) (learningBox k b) nBar) :
    ∀ᵐ ζ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1),
      Summable (fun j ↦ ‖n ζ (j + 1) - n ζ j‖) ∧
        ∃ nStarM ∈ learningBox k b, Tendsto (n ζ) atTop (𝓝 nStarM) ∧
          (xStarM ζ, nStarM) ∈ blockStationarySet
            (saaObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ ζ M) X (learningBox k b) ∧
          IsBlockwiseLocalMin
            (saaObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ ζ M) X (learningBox k b)
            (xStarM ζ) nStarM ∧
          ∃ ε > (0 : ℝ), ∃ r₀ > (0 : ℝ),
            ∀ x' ∈ X ∩ Metric.ball (xStarM ζ) r₀, ∀ n' ∈ learningBox k b ∩ Metric.ball nStarM ε,
              saaObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ ζ M (xStarM ζ) nStarM ≤
                saaObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ ζ M x' n' ∧
              ((x', n') ≠ (xStarM ζ, nStarM) →
                saaObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ ζ M (xStarM ζ) nStarM <
                  saaObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ ζ M x' n') := by
  refine hae.mono fun ζ ⟨hbcd, hxStarM, hstab, hlamMin, hlam_ge, hlam_le, hqg⟩ ↦ ?_
  have hh : ∀ j, IsLearningStdDev (fun t s ↦ benchmarkStdDev (ω j) t s) :=
    fun j ↦ isLearningStdDev_benchmarkStdDev (hω j)
  obtain ⟨hsum, nStarM, hnStarM, hlim, _⟩ :=
    proximalBCD_tendsto_critical hbcd (isCompact_learningBox k b) (isClosed_learningBox k b)
      (continuousOn_saaObj_n e b d r q g hh hσ ζ M (xStarM ζ))
      (isSubdiffKLFun_saaObj_benchmark e b d r hω hσ q g ζ M (xStarM ζ))
      (fun j hj ↦ (hstab j hj).1) hlamMin hlam_ge hlam_le
  have hstab' : IsLocalStableAt
      (saaObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ ζ M) X (x ζ) (n ζ) nStarM :=
    fun _ ↦ ⟨xStarM ζ, hxStarM, K₀ ζ, fun j hj ↦ hstab j hj.le⟩
  obtain ⟨xBar, _, _, hlim_x, hblock, hstat, hjoint⟩ :=
    thm_min_convergence_SAA_pathwise e b d r hh q g hσ ζ M hX_fin hbcd hlim hstab'
      fun xBar _ hx_ev ↦ by
        obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 hx_ev
        have hx_eq : xBar = xStarM ζ :=
          tendsto_nhds_unique (tendsto_eventually_const fun j hj ↦ hK₁ j hj.le)
            (tendsto_eventually_const fun j hj ↦ (hstab j hj.le).1)
        rw [hx_eq]
        exact hqg nStarM hnStarM hlim
  have hx_eq : xBar = xStarM ζ :=
    tendsto_nhds_unique hlim_x (tendsto_eventually_const fun j hj ↦ (hstab j hj.le).1)
  subst hx_eq
  exact ⟨hsum, nStarM, hnStarM, hlim, hstat (lamMax ζ) hlam_le, hblock, hjoint⟩

/-- General `D`-definable version of `thm:min_convergence_SAA` (a.s. on `N(0, 1)^{⊗ℕ}`): for any
`D : Real.OMinimalStructure` in which each `h_j(·; σ_j)` is definable on `[0, b]`, once `{x^k}`
stabilizes with `0 < lamMin ≤ lam k ≤ lamMax`, `isSubdiffKLFun_saaObj` yields finite-length
convergence of `{n^k}` to a critical point `nStarM`, which under quadratic growth is a blockwise
and joint strict local minimum of `F_M`. -/
theorem thm_min_convergence_SAA_of_isDefinable_ae {D : Real.OMinimalStructure} {m k : ℕ}
    (e b : ℝ) (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ}
    (hh : ∀ j, IsLearningStdDev (h j)) (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ}
    (hσ : ∀ j, 0 < σ j)
    (hh_def : ∀ j, D.IsDefinableFun {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 b}
      (fun u ↦ h j (u 0) (σ j)))
    (M : ℕ) {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite)
    {lam : (ℕ → ℝ) → ℕ → ℝ} {x : (ℕ → ℝ) → ℕ → EuclideanSpace ℝ (Fin m)}
    {n : (ℕ → ℝ) → ℕ → EuclideanSpace ℝ (Fin k)}
    {xStarM : (ℕ → ℝ) → EuclideanSpace ℝ (Fin m)} {K₀ : (ℕ → ℝ) → ℕ}
    {lamMin lamMax : (ℕ → ℝ) → ℝ}
    (hae : ∀ᵐ ζ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1),
      IsProximalBCDSeq (saaObj e d r h q g σ ζ M) (saaObj e d r h q g σ ζ M)
        X (learningBox k b) (lam ζ) (x ζ) (n ζ) ∧
      xStarM ζ ∈ X ∧
      (∀ j ≥ K₀ ζ, x ζ j = xStarM ζ ∧
        ∀ z ∈ X, saaObj e d r h q g σ ζ M (xStarM ζ) (n ζ j) ≤
          saaObj e d r h q g σ ζ M z (n ζ j)) ∧
      0 < lamMin ζ ∧ (∀ j, lamMin ζ ≤ lam ζ j) ∧ (∀ j, lam ζ j ≤ lamMax ζ) ∧
      ∀ nBar ∈ learningBox k b, Tendsto (n ζ) atTop (𝓝 nBar) →
        HasQuadraticGrowthAt
          (fun z ↦ (saaObj e d r h q g σ ζ M (xStarM ζ) z : EReal) +
            VariationalAnalysis.charIndicator (learningBox k b) z) (learningBox k b) nBar) :
    ∀ᵐ ζ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1),
      Summable (fun j ↦ ‖n ζ (j + 1) - n ζ j‖) ∧
        ∃ nStarM ∈ learningBox k b, Tendsto (n ζ) atTop (𝓝 nStarM) ∧
          (xStarM ζ, nStarM) ∈ blockStationarySet
            (saaObj e d r h q g σ ζ M) X (learningBox k b) ∧
          IsBlockwiseLocalMin
            (saaObj e d r h q g σ ζ M) X (learningBox k b) (xStarM ζ) nStarM ∧
          ∃ ε > (0 : ℝ), ∃ r₀ > (0 : ℝ),
            ∀ x' ∈ X ∩ Metric.ball (xStarM ζ) r₀, ∀ n' ∈ learningBox k b ∩ Metric.ball nStarM ε,
              saaObj e d r h q g σ ζ M (xStarM ζ) nStarM ≤
                saaObj e d r h q g σ ζ M x' n' ∧
              ((x', n') ≠ (xStarM ζ, nStarM) →
                saaObj e d r h q g σ ζ M (xStarM ζ) nStarM <
                  saaObj e d r h q g σ ζ M x' n') := by
  refine hae.mono fun ζ ⟨hbcd, hxStarM, hstab, hlamMin, hlam_ge, hlam_le, hqg⟩ ↦ ?_
  have hh_ne : ∀ j, ∀ t ∈ Set.Icc 0 b, h j t (σ j) ≠ 0 :=
    fun j t ht ↦ ((hh j).1 (σ j) (hσ j) t ht.1).ne'
  obtain ⟨hsum, nStarM, hnStarM, hlim, _⟩ :=
    proximalBCD_tendsto_critical hbcd (isCompact_learningBox k b) (isClosed_learningBox k b)
      (continuousOn_saaObj_n e b d r q g hh hσ ζ M (xStarM ζ))
      (isSubdiffKLFun_saaObj e b d r q g σ ζ M (xStarM ζ) hh_def hh_ne)
      (fun j hj ↦ (hstab j hj).1) hlamMin hlam_ge hlam_le
  have hstab' : IsLocalStableAt (saaObj e d r h q g σ ζ M) X (x ζ) (n ζ) nStarM :=
    fun _ ↦ ⟨xStarM ζ, hxStarM, K₀ ζ, fun j hj ↦ hstab j hj.le⟩
  obtain ⟨xBar, _, _, hlim_x, hblock, hstat, hjoint⟩ :=
    thm_min_convergence_SAA_pathwise e b d r hh q g hσ ζ M hX_fin hbcd hlim hstab'
      fun xBar _ hx_ev ↦ by
        obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 hx_ev
        have hx_eq : xBar = xStarM ζ :=
          tendsto_nhds_unique (tendsto_eventually_const fun j hj ↦ hK₁ j hj.le)
            (tendsto_eventually_const fun j hj ↦ (hstab j hj.le).1)
        rw [hx_eq]
        exact hqg nStarM hnStarM hlim
  have hx_eq : xBar = xStarM ζ :=
    tendsto_nhds_unique hlim_x (tendsto_eventually_const fun j hj ↦ (hstab j hj.le).1)
  subst hx_eq
  exact ⟨hsum, nStarM, hnStarM, hlim, hstat (lamMax ζ) hlam_le, hblock, hjoint⟩

end Papers.arxiv_2609_37489
