module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnankan Landry Regis N'guessan, Bum Jun
   Kim, "Discovering Scaling Exponents with Physics-Informed Müntz-Szász Networks",
   arXiv:2601.22751 (v1), https://arxiv.org/abs/2601.22751. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2601_22751.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Universal Approximation and Power-Law $L^2$ Approximation Rates for Müntz-Szász Networks

This module formalizes the universal approximation theory on $C([0, 1], \mathbb{R})$ and the
power-law $L^2([0, 1])$ approximation-rate analysis of Gnankan Landry Regis N'guessan and
Bum Jun Kim, *Discovering Scaling Exponents with Physics-Informed Müntz-Szász Networks*
(`arXiv:2601.22751v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_22751.universal_approximation_continuousMap`: uniform density of positive-
  exponent Müntz-Szász Networks in $\{f \in C([0, 1], \mathbb{R}) : f(0) = 0\}$ via Weierstrass
  polynomial approximation with constant-term removal.
* `Papers.arxiv_2601_22751.universal_approximation_muntz_sequence`,
  `Papers.arxiv_2601_22751.universal_approximation_muntz_sequence_of_strictMono`,
  `Papers.arxiv_2601_22751.universal_approximation_muntz_sequence_of_tendsto_atTop`: uniform MSN
  approximation from injective exponent sequences bounded away from zero, strictly increasing
  positive sequences, or positive sequences diverging to $+\infty$ whose reciprocals diverge,
  derived from `ContinuousMap.mem_topologicalClosure_span_muntzPower_iff_eval_zero_eq_zero`.
* `Papers.arxiv_2601_22751.muntz_geometric_decay_summable_full_condition`: witness showing why
  non-monotone positive sequences without a positive floor ($\lambda_n = 2^{-(n+1)}$) fail the
  Full Müntz condition $\sum \lambda_n / (\lambda_n^2 + 1) = \infty$ despite $\sum \lambda_n^{-1}
  = \infty$.
* `Papers.arxiv_2601_22751.powerLawL2Error`,
  `Papers.arxiv_2601_22751.optimalPowerLawCoeff`,
  `Papers.arxiv_2601_22751.reducedPowerLawLoss`: single-term $L^2([0, 1])$ power-law squared
  error, optimal projection coefficient $c^*(\mu)$, and reduced exponent profile $R(\mu)$.
* `Papers.arxiv_2601_22751.optimalPowerLawCoeff_eq`,
  `Papers.arxiv_2601_22751.powerLawL2Error_eq`,
  `Papers.arxiv_2601_22751.isLeast_powerLawL2Error`,
  `Papers.arxiv_2601_22751.reducedPowerLawLoss_eq`,
  `Papers.arxiv_2601_22751.reducedPowerLawLoss_eq_infDist_muntzPowerLp_sq`: exact closed-form
  evaluators, unique minimization in $c$, and Hilbert-space distance equivalence on $\mu > -1/2$.
* `Papers.arxiv_2601_22751.isLeast_reducedPowerLawLoss_Ioi`,
  `Papers.arxiv_2601_22751.approximation_rate_power_law`: global unique minimum at $\mu = \alpha$
  over $(-1/2, \infty)$ and asymptotic rates $R(\mu) = \mathcal{O}((\mu - \alpha)^2)$ and
  $c^*(\mu) - 1 = \mathcal{O}(|\mu - \alpha|)$ as $\mu \to \alpha$.
* `Papers.arxiv_2601_22751.rpow_sub_rpow_log_isBigO`,
  `Papers.arxiv_2601_22751.uniform_powerLaw_error_lower_bound`: pointwise logarithmic Taylor
  expansion of $x^\mu - x^\alpha$ and $\Omega(|\mu - \alpha|)$ uniform-norm contrast lower bound.

## Source correspondence

* `msn_pinn_arxiv.tex`, Theorem 4.1 and following Müntz-Szász discussion
  (lines 524–531): `norm_sub_msnContinuousMap_eq_iSup`, `universal_approximation_continuousMap`,
  `universal_approximation_muntz_sequence`, `universal_approximation_muntz_sequence_of_strictMono`,
  `universal_approximation_muntz_sequence_of_tendsto_atTop`.
* `msn_pinn_arxiv.tex`, Theorem 4.2 (lines 536–552): `powerLawL2Error`,
  `optimalPowerLawCoeff`, `reducedPowerLawLoss`, `optimalPowerLawCoeff_eq`, `powerLawL2Error_eq`,
  `isLeast_powerLawL2Error`, `reducedPowerLawLoss_eq`, `approximation_rate_power_law`.
* `msn_pinn_arxiv.tex`, Appendix B (lines 851–863): `rpow_sub_rpow_eq`,
  `rpow_sub_rpow_log_isBigO`, `uniform_powerLaw_error_lower_bound`.
* `msn_pinn_arxiv.tex`, Appendix G, Geometric Interpretation (lines 963–966):
  `reducedPowerLawLoss_nonneg`, `reducedPowerLawLoss_eq_zero_iff`,
  `isLeast_reducedPowerLawLoss_Ioi`.

## Formalization Notes

Theorem 4.1 is formalized verbatim by
`universal_approximation_continuousMap`. In the prose discussion immediately following Theorem 4.1
(`msn_pinn_arxiv.tex`, line 531), the Müntz-Szász theorem is stated with $\sum_{n=1}^\infty
\lambda_n^{-1} = \infty$ for a sequence of positive exponents that "grows sufficiently slowly". For
arbitrary non-monotone positive sequences without a uniform lower floor $\delta > 0$, divergence of
$\sum \lambda_n^{-1}$ does not suffice for uniform completeness on $C([0, 1], \mathbb{R})$ (e.g.,
$\lambda_n = 2^{-(n+1)}$ has $\sum \lambda_n^{-1} = \infty$ yet fails the Full Müntz condition
$\sum \lambda_n / (\lambda_n^2 + 1) = \infty$, verified by
`muntz_geometric_decay_summable_full_condition`). Accordingly,
`universal_approximation_muntz_sequence` states the uniform floor `∃ δ > 0, ∀ n, δ ≤ lam n`, while
`universal_approximation_muntz_sequence_of_strictMono` and
`universal_approximation_muntz_sequence_of_tendsto_atTop` eliminate it under strict monotonicity
or divergence to $+\infty$.
-/

public section

namespace Papers.arxiv_2601_22751

open Filter MeasureTheory Topology
open scoped BigOperators

/-! ### 1. Universal Approximation on $C([0, 1], \mathbb{R})$ -/

section UniversalApproximation

/-- The uniform norm on $C([0, 1], \mathbb{R})$ of the approximation error between $f$ and
`msnContinuousMap μ hμ c` coincides with $\sup_{x \in [0, 1]} |f(x) - u_{\mu, c}(x)|$. -/
theorem norm_sub_msnContinuousMap_eq_iSup {K : ℕ} (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    (μ : Fin K → ℝ) (hμ : ∀ k, 0 ≤ μ k) (c : Fin K → ℝ) :
    ‖f - msnContinuousMap μ hμ c‖ =
      ⨆ x : Set.Icc (0 : ℝ) 1, |f x - msnAnsatz μ c (x : ℝ)| := by
  rw [ContinuousMap.norm_eq_iSup_norm]
  exact iSup_congr fun x ↦ by simp [Real.norm_eq_abs]

/-- Universal approximation for Müntz-Szász Networks on $[0, 1]$: for every continuous function
$f \in C([0, 1], \mathbb{R})$ satisfying $f(0) = 0$ and every $\varepsilon > 0$, there exist
$K \ge 1$, strictly positive exponents $\mu : \mathrm{Fin}\, K \to (0, \infty)$, and coefficients
$c : \mathrm{Fin}\, K \to \mathbb{R}$ such that the uniform approximation error on $[0, 1]$ is
strictly less than $\varepsilon$. -/
theorem universal_approximation_continuousMap (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    (hf₀ : f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (μ : Fin K → ℝ) (hμ : ∀ k, 0 < μ k) (c : Fin K → ℝ),
      0 < K ∧
        ‖f - msnContinuousMap μ (fun k ↦ (hμ k).le) c‖ < ε ∧
        (⨆ x : Set.Icc (0 : ℝ) 1, |f x - msnAnsatz μ c (x : ℝ)|) < ε ∧
        ∀ (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1), |f ⟨x, hx⟩ - msnAnsatz μ c x| < ε := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 f (ε / 2) (half_pos hε)
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have hp₀ : |p.coeff 0| < ε / 2 := by
    have heval := lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm
      (p.toContinuousMapOn (Set.Icc 0 1) - f) x₀) hp
    rw [ContinuousMap.sub_apply, Polynomial.toContinuousMapOn_apply,
      Polynomial.toContinuousMap_apply, show (x₀ : ℝ) = 0 from rfl,
      show f x₀ = 0 from hf₀, sub_zero, ← Polynomial.coeff_zero_eq_eval_zero,
      Real.norm_eq_abs] at heval
    exact heval
  let K : ℕ := p.natDegree + 1
  let μ : Fin K → ℝ := fun k ↦ (k.1 : ℝ) + 1
  have hμ : ∀ k : Fin K, 0 < μ k := fun k ↦ by dsimp [μ]; positivity
  let c : Fin K → ℝ := fun k ↦ p.coeff (k.1 + 1)
  have hpoly_eq (x : Set.Icc (0 : ℝ) 1) :
      msnAnsatz μ c (x : ℝ) = p.eval (x : ℝ) - p.coeff 0 := by
    rw [msnAnsatz_apply,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Nat.le_succ p.natDegree)),
      Finset.sum_range_succ']
    simp only [pow_zero, mul_one, add_sub_cancel_right]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [μ, c]
    rw [show ((k.1 : ℝ) + 1) = ((k.1 + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hnorm : ‖f - msnContinuousMap μ (fun k ↦ (hμ k).le) c‖ < ε := by
    rw [(f - msnContinuousMap μ (fun k ↦ (hμ k).le) c).norm_lt_iff hε]
    intro x
    have hx_near := lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm
      (p.toContinuousMapOn (Set.Icc 0 1) - f) x) hp
    simp only [ContinuousMap.sub_apply, Polynomial.toContinuousMapOn_apply,
      Polynomial.toContinuousMap_apply, msnContinuousMap_apply, hpoly_eq, Real.norm_eq_abs]
      at hx_near ⊢
    calc |f x - (p.eval (x : ℝ) - p.coeff 0)|
        = |(f x - p.eval (x : ℝ)) + p.coeff 0| := by congr 1; ring
      _ ≤ |f x - p.eval (x : ℝ)| + |p.coeff 0| := abs_add_le _ _
      _ = |p.eval (x : ℝ) - f x| + |p.coeff 0| := by rw [abs_sub_comm (f x) _]
      _ < ε / 2 + ε / 2 := add_lt_add hx_near hp₀
      _ = ε := add_halves ε
  refine ⟨K, μ, hμ, c, Nat.succ_pos _, hnorm, ?_, fun x hx ↦ ?_⟩
  · rwa [← norm_sub_msnContinuousMap_eq_iSup f μ (fun k ↦ (hμ k).le) c]
  · simpa [Real.norm_eq_abs] using
      ((f - msnContinuousMap μ (fun k ↦ (hμ k).le) c).norm_lt_iff hε).mp hnorm ⟨x, hx⟩

/-- Müntz-Szász sequence corollary for MSN universal approximation: if $\lambda : \mathbb{N} \to
\mathbb{R}$ is injective, bounded below by some $\delta > 0$, and satisfies
$\sum_{n=0}^\infty \lambda_n^{-1} = \infty$, then every $f \in C([0, 1], \mathbb{R})$ with
$f(0) = 0$ can be uniformly approximated within $\varepsilon$ by an MSN drawing pairwise distinct
exponents from $\lambda$. -/
theorem universal_approximation_muntz_sequence {lam : ℕ → ℝ}
    (hinj : Function.Injective lam) (hbound : ∃ δ > 0, ∀ n, δ ≤ lam n)
    (hdiv : ¬ Summable (fun n ↦ 1 / lam n))
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (hf₀ : f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (idx : Fin K → ℕ) (hμ : ∀ k, 0 < lam (idx k)) (c : Fin K → ℝ),
      0 < K ∧ Function.Injective idx ∧
        ‖f - msnContinuousMap (fun k ↦ lam (idx k)) (fun k ↦ (hμ k).le) c‖ < ε ∧
        (⨆ x : Set.Icc (0 : ℝ) 1,
          |f x - msnAnsatz (fun k ↦ lam (idx k)) c (x : ℝ)|) < ε ∧
        ∀ (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1),
          |f ⟨x, hx⟩ - msnAnsatz (fun k ↦ lam (idx k)) c x| < ε := by
  obtain ⟨δ, hδ, hlam⟩ := hbound
  have hpos (n : ℕ) : 0 < lam n := lt_of_lt_of_le hδ (hlam n)
  have hmem := (ContinuousMap.mem_topologicalClosure_span_muntzPower_iff_eval_zero_eq_zero
    hinj ⟨δ, hδ, hlam⟩ hdiv f).mpr hf₀
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
  obtain ⟨g, hg_span, hdist⟩ := hmem ε hε
  obtain ⟨w, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg_span
  let K : ℕ := w.support.sup id + 1
  let idx : Fin K → ℕ := fun k ↦ k.1
  have hμ : ∀ k : Fin K, 0 < lam (idx k) := fun k ↦ hpos (idx k)
  let c : Fin K → ℝ := fun k ↦ w (idx k)
  have hsub : w.support ⊆ Finset.range K := fun n hn ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  have hsum_eq : (w.sum fun n a ↦ a • ContinuousMap.muntzPower (lam n)
        (by linarith [hlam n])) =
      msnContinuousMap (fun k ↦ lam (idx k)) (fun k ↦ (hμ k).le) c := by
    rw [Finsupp.sum, Finset.sum_subset hsub (fun n _ hn ↦ by
        rw [Finsupp.notMem_support_iff.mp hn, zero_smul]),
      ← Fin.sum_univ_eq_sum_range, msnContinuousMap_def]
  rw [dist_eq_norm, hsum_eq] at hdist
  refine ⟨K, idx, hμ, c, Nat.succ_pos _, Fin.val_injective, hdist, ?_, fun x hx ↦ ?_⟩
  · rwa [← norm_sub_msnContinuousMap_eq_iSup f _ (fun k ↦ (hμ k).le) c]
  · simpa [Real.norm_eq_abs] using
      ((f - msnContinuousMap (fun k ↦ lam (idx k)) (fun k ↦ (hμ k).le) c).norm_lt_iff
        hε).mp hdist ⟨x, hx⟩

/-- Classical increasing-sequence Müntz-Szász corollary for MSN universal approximation: if
$\lambda : \mathbb{N} \to \mathbb{R}$ is strictly increasing with $\lambda_0 > 0$ and
$\sum_{n=0}^\infty \lambda_n^{-1} = \infty$, then every $f \in C([0, 1], \mathbb{R})$ with
$f(0) = 0$ can be uniformly approximated within $\varepsilon$ by an MSN drawing pairwise distinct
exponents from $\lambda$. -/
theorem universal_approximation_muntz_sequence_of_strictMono {lam : ℕ → ℝ}
    (hmono : StrictMono lam) (hpos : ∀ n, 0 < lam n)
    (hdiv : ¬ Summable (fun n ↦ 1 / lam n))
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (hf₀ : f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (idx : Fin K → ℕ) (hμ : ∀ k, 0 < lam (idx k)) (c : Fin K → ℝ),
      0 < K ∧ Function.Injective idx ∧
        ‖f - msnContinuousMap (fun k ↦ lam (idx k)) (fun k ↦ (hμ k).le) c‖ < ε ∧
        (⨆ x : Set.Icc (0 : ℝ) 1,
          |f x - msnAnsatz (fun k ↦ lam (idx k)) c (x : ℝ)|) < ε ∧
        ∀ (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1),
          |f ⟨x, hx⟩ - msnAnsatz (fun k ↦ lam (idx k)) c x| < ε :=
  universal_approximation_muntz_sequence hmono.injective
    ⟨lam 0, hpos 0, fun n ↦ hmono.monotone (Nat.zero_le n)⟩ hdiv f hf₀ hε

/-- Growing-sequence Müntz-Szász corollary for MSN universal approximation: if $\lambda : \mathbb{N}
\to \mathbb{R}$ is injective, strictly positive, diverges to $+\infty$, and satisfies
$\sum_{n=0}^\infty \lambda_n^{-1} = \infty$, then every $f \in C([0, 1], \mathbb{R})$ with
$f(0) = 0$ can be uniformly approximated within $\varepsilon$ by an MSN drawing pairwise distinct
exponents from $\lambda$. -/
theorem universal_approximation_muntz_sequence_of_tendsto_atTop {lam : ℕ → ℝ}
    (hinj : Function.Injective lam) (hpos : ∀ n, 0 < lam n)
    (hgrow : Tendsto lam atTop atTop) (hdiv : ¬ Summable (fun n ↦ 1 / lam n))
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (hf₀ : f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (idx : Fin K → ℕ) (hμ : ∀ k, 0 < lam (idx k)) (c : Fin K → ℝ),
      0 < K ∧ Function.Injective idx ∧
        ‖f - msnContinuousMap (fun k ↦ lam (idx k)) (fun k ↦ (hμ k).le) c‖ < ε ∧
        (⨆ x : Set.Icc (0 : ℝ) 1,
          |f x - msnAnsatz (fun k ↦ lam (idx k)) c (x : ℝ)|) < ε ∧
        ∀ (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1),
          |f ⟨x, hx⟩ - msnAnsatz (fun k ↦ lam (idx k)) c x| < ε := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hgrow (1 : ℝ))
  let s : Finset ℕ := Finset.range (N + 1)
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  let δ : ℝ := min 1 (s.inf' hs lam)
  have hδ : 0 < δ := lt_min zero_lt_one ((Finset.lt_inf'_iff hs).mpr fun n _ ↦ hpos n)
  have hle (n : ℕ) : δ ≤ lam n := by
    by_cases hn : n ≤ N
    · exact (min_le_right _ _).trans
        (Finset.inf'_le lam (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
    · exact (min_le_left _ _).trans (hN n (Nat.le_of_not_ge hn))
  exact universal_approximation_muntz_sequence hinj ⟨δ, hδ, hle⟩ hdiv f hf₀ hε

/-- Witness showing why `universal_approximation_muntz_sequence` requires a uniform positive lower
floor (or monotonicity / divergence to $+\infty$) beyond $0 < \lambda_n$ and $\sum \lambda_n^{-1}
= \infty$: the geometrically decaying sequence $\lambda_n = 2^{-(n+1)}$ is injective, strictly
positive, and satisfies $\sum_{n=0}^\infty \lambda_n^{-1} = \infty$, yet $\sum_{n=0}^\infty
\frac{\lambda_n}{\lambda_n^2 + 1} < \infty$, failing the Full Müntz completeness condition in
$C([0, 1], \mathbb{R})$. -/
theorem muntz_geometric_decay_summable_full_condition :
    let lam : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
    Function.Injective lam ∧ (∀ n, 0 < lam n) ∧
      ¬ Summable (fun n ↦ 1 / lam n) ∧
      Summable (fun n ↦ lam n / (lam n ^ 2 + 1)) := by
  intro lam
  have hpos (n : ℕ) : 0 < lam n := by positivity
  have hinj : Function.Injective lam := by
    intro m n hmn
    have hpow : ((1 / 2 : ℝ) ^ (m + 1)) = ((1 / 2 : ℝ) ^ (n + 1)) := hmn
    have hanti : StrictAnti lam := fun a b hab ↦
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    exact hanti.injective hpow
  have hdiv : ¬ Summable (fun n ↦ 1 / lam n) := by
    intro hsum
    have hlim := hsum.tendsto_atTop_zero
    have hge (n : ℕ) : (1 : ℝ) ≤ 1 / lam n :=
      (one_le_div (hpos n)).mpr (pow_le_one₀ (by norm_num) (by norm_num))
    have hle0 := ge_of_tendsto hlim (Eventually.of_forall hge)
    linarith
  have hfull : Summable (fun n ↦ lam n / (lam n ^ 2 + 1)) := by
    have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
      (summable_geometric_two).comp_injective Nat.succ_injective
    refine Summable.of_nonneg_of_le (fun n ↦ div_nonneg (hpos n).le (by positivity))
      (fun n ↦ div_le_self (hpos n).le (by linarith [sq_nonneg (lam n)])) hgeom
  exact ⟨hinj, hpos, hdiv, hfull⟩

end UniversalApproximation

/-! ### 2. Power-Law $L^2([0, 1])$ Approximation Rate and Geometric Profile -/

section PowerLawRate

/-- Single-term $L^2([0, 1])$ power-law squared approximation error
$\int_0^1 (x^\alpha - c x^\mu)^2 \, dx$. For $\alpha > 0$ and $\mu > -1/2$, the integrand is
Lebesgue integrable on $(0, 1]$ (`intervalIntegrable_powerLawSq`). -/
@[nolint defsWithUnderscore]
noncomputable def powerLawL2Error (α μ c : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (x ^ α - c * x ^ μ) ^ 2

/-- Definitional expansion of `powerLawL2Error`. -/
theorem powerLawL2Error_def (α μ : ℝ) :
    powerLawL2Error α μ = fun c ↦ ∫ x in (0 : ℝ)..1, (x ^ α - c * x ^ μ) ^ 2 := by
  rfl

/-- Pointwise integral formula for `powerLawL2Error`. -/
@[simp]
theorem powerLawL2Error_apply (α μ c : ℝ) :
    powerLawL2Error α μ c = ∫ x in (0 : ℝ)..1, (x ^ α - c * x ^ μ) ^ 2 := by
  rfl

/-- Identification of `powerLawL2Error` with the $L^2([0, 1])$ squared error of a $1$-term
`msnAnsatz` against the target $x \mapsto x^\alpha$. -/
theorem powerLawL2Error_eq_msnAnsatz (α μ c : ℝ) :
    powerLawL2Error α μ c =
      ∫ x in (0 : ℝ)..1,
        (x ^ α - msnAnsatz (fun _ : Fin 1 ↦ μ) (fun _ : Fin 1 ↦ c) x) ^ 2 := by
  simp [msnAnsatz_apply]

/-- Optimal linear projection coefficient
$c^*(\mu) = \frac{\int_0^1 x^{\alpha + \mu} \, dx}{\int_0^1 x^{2\mu} \, dx}$ minimizing
`powerLawL2Error α μ` over $c \in \mathbb{R}$ when $\alpha > 0$ and $\mu > -1/2$. -/
@[nolint defsWithUnderscore]
noncomputable def optimalPowerLawCoeff (α μ : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, x ^ (α + μ)) / ∫ x in (0 : ℝ)..1, x ^ (2 * μ)

/-- Definitional expansion of `optimalPowerLawCoeff`. -/
theorem optimalPowerLawCoeff_def (α μ : ℝ) :
    optimalPowerLawCoeff α μ =
      (∫ x in (0 : ℝ)..1, x ^ (α + μ)) / ∫ x in (0 : ℝ)..1, x ^ (2 * μ) := by
  rfl

/-- Reduced single-term power-law $L^2([0, 1])$ loss profile
$R(\mu) = \inf_{c \in \mathbb{R}} \int_0^1 (x^\alpha - c x^\mu)^2 \, dx$. For $\alpha > 0$ and
$\mu > -1/2$, this infimum is attained uniquely at `optimalPowerLawCoeff α μ`
(`isLeast_powerLawL2Error`). -/
@[nolint defsWithUnderscore]
noncomputable def reducedPowerLawLoss (α μ : ℝ) : ℝ :=
  sInf (Set.range (powerLawL2Error α μ))

/-- Definitional expansion of `reducedPowerLawLoss`. -/
theorem reducedPowerLawLoss_def (α μ : ℝ) :
    reducedPowerLawLoss α μ = sInf (Set.range (powerLawL2Error α μ)) := by
  rfl

private theorem eqOn_powerLawSq_Ioo (α μ c : ℝ) :
    (Set.Ioo (0 : ℝ) 1).EqOn (fun x : ℝ ↦ (x ^ α - c * x ^ μ) ^ 2)
      (fun x : ℝ ↦ x ^ (2 * α) - 2 * c * x ^ (α + μ) + c ^ 2 * x ^ (2 * μ)) := by
  intro x hx
  have hxα : x ^ α * x ^ α = x ^ (2 * α) := by rw [← Real.rpow_add hx.1, two_mul]
  have hxαμ : x ^ α * x ^ μ = x ^ (α + μ) := (Real.rpow_add hx.1 α μ).symm
  have hxμ : x ^ μ * x ^ μ = x ^ (2 * μ) := by rw [← Real.rpow_add hx.1, two_mul]
  calc (x ^ α - c * x ^ μ) ^ 2
      = x ^ α * x ^ α - 2 * c * (x ^ α * x ^ μ) + c ^ 2 * (x ^ μ * x ^ μ) := by ring
    _ = x ^ (2 * α) - 2 * c * x ^ (α + μ) + c ^ 2 * x ^ (2 * μ) := by rw [hxα, hxαμ, hxμ]

/-- Interval integrability of $(x^\alpha - c x^\mu)^2$ on $[0, 1]$ whenever $\alpha > 0$ and
$\mu > -1/2$. -/
theorem intervalIntegrable_powerLawSq {α μ : ℝ} (hα : 0 < α) (hμ : -1 / 2 < μ) (c : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ (x ^ α - c * x ^ μ) ^ 2) volume 0 1 := by
  have hi₁ : IntervalIntegrable (fun x : ℝ ↦ x ^ (2 * α)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hi₂ : IntervalIntegrable (fun x : ℝ ↦ 2 * c * x ^ (α + μ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (2 * c)
  have hi₃ : IntervalIntegrable (fun x : ℝ ↦ c ^ 2 * x ^ (2 * μ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (c ^ 2)
  refine ((hi₁.sub hi₂).add hi₃).congr_uIoo ?_
  rw [Set.uIoo_of_le zero_le_one]
  exact fun x hx ↦ (eqOn_powerLawSq_Ioo α μ c hx).symm

/-- Exact closed form $c^*(\mu) = \frac{2\mu + 1}{\alpha + \mu + 1}$ for the optimal power-law
coefficient when $\alpha > 0$ and $\mu > -1/2$. -/
theorem optimalPowerLawCoeff_eq {α μ : ℝ} (hα : 0 < α) (hμ : -1 / 2 < μ) :
    optimalPowerLawCoeff α μ = (2 * μ + 1) / (α + μ + 1) := by
  rw [optimalPowerLawCoeff_def, integral_rpow (Or.inl (by linarith)),
    integral_rpow (Or.inl (by linarith))]
  simp only [Real.one_rpow, Real.zero_rpow (show α + μ + 1 ≠ 0 by linarith),
    Real.zero_rpow (show 2 * μ + 1 ≠ 0 by linarith), sub_zero]
  have h1 : α + μ + 1 ≠ 0 := by linarith
  have h2 : 2 * μ + 1 ≠ 0 := by linarith
  field_simp

/-- Explicit quadratic expansion of `powerLawL2Error α μ c` for $\alpha > 0$ and $\mu > -1/2$. -/
theorem powerLawL2Error_eq_quadratic {α μ : ℝ} (hα : 0 < α) (hμ : -1 / 2 < μ) (c : ℝ) :
    powerLawL2Error α μ c =
      1 / (2 * α + 1) - 2 * c / (α + μ + 1) + c ^ 2 / (2 * μ + 1) := by
  rw [powerLawL2Error_apply,
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one (eqOn_powerLawSq_Ioo α μ c)]
  have hi₁ : IntervalIntegrable (fun x : ℝ ↦ x ^ (2 * α)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hi₂ : IntervalIntegrable (fun x : ℝ ↦ 2 * c * x ^ (α + μ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (2 * c)
  have hi₃ : IntervalIntegrable (fun x : ℝ ↦ c ^ 2 * x ^ (2 * μ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (c ^ 2)
  rw [intervalIntegral.integral_add (hi₁.sub hi₂) hi₃, intervalIntegral.integral_sub hi₁ hi₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)),
    integral_rpow (Or.inl (by linarith))]
  simp only [Real.one_rpow, Real.zero_rpow (show 2 * α + 1 ≠ 0 by linarith),
    Real.zero_rpow (show α + μ + 1 ≠ 0 by linarith),
    Real.zero_rpow (show 2 * μ + 1 ≠ 0 by linarith), sub_zero]
  ring

/-- Completed-square decomposition of `powerLawL2Error α μ c` around `optimalPowerLawCoeff α μ`
for $\alpha > 0$ and $\mu > -1/2$. -/
theorem powerLawL2Error_eq_completed_sq {α μ : ℝ} (hα : 0 < α) (hμ : -1 / 2 < μ) (c : ℝ) :
    powerLawL2Error α μ c =
      (c - optimalPowerLawCoeff α μ) ^ 2 / (2 * μ + 1) +
        (μ - α) ^ 2 / ((2 * α + 1) * (α + μ + 1) ^ 2) := by
  rw [powerLawL2Error_eq_quadratic hα hμ c, optimalPowerLawCoeff_eq hα hμ]
  have h1 : 2 * α + 1 ≠ 0 := by linarith
  have h2 : α + μ + 1 ≠ 0 := by linarith
  have h3 : 2 * μ + 1 ≠ 0 := by linarith
  field_simp; ring

/-- Combined quadratic and completed-square closed forms for `powerLawL2Error α μ c` when
$\alpha > 0$ and $\mu > -1/2$. -/
theorem powerLawL2Error_eq {α μ : ℝ} (hα : 0 < α) (hμ : -1 / 2 < μ) (c : ℝ) :
    powerLawL2Error α μ c =
      1 / (2 * α + 1) - 2 * c / (α + μ + 1) + c ^ 2 / (2 * μ + 1) ∧
    powerLawL2Error α μ c =
      (c - optimalPowerLawCoeff α μ) ^ 2 / (2 * μ + 1) +
        (μ - α) ^ 2 / ((2 * α + 1) * (α + μ + 1) ^ 2) :=
  ⟨powerLawL2Error_eq_quadratic hα hμ c, powerLawL2Error_eq_completed_sq hα hμ c⟩

/-- For $\alpha > 0$ and $\mu > -1/2$, `optimalPowerLawCoeff α μ` achieves the global minimum of
`c ↦ powerLawL2Error α μ c` over $\mathbb{R}$, and is the unique minimizer. -/
theorem isLeast_powerLawL2Error {α μ : ℝ} (hα : 0 < α) (hμ : -1 / 2 < μ) :
    IsLeast (Set.range (powerLawL2Error α μ))
      (powerLawL2Error α μ (optimalPowerLawCoeff α μ)) ∧
    ∀ c : ℝ, powerLawL2Error α μ c = powerLawL2Error α μ (optimalPowerLawCoeff α μ) ↔
      c = optimalPowerLawCoeff α μ := by
  have h2μ : 0 < 2 * μ + 1 := by linarith
  have hopt : powerLawL2Error α μ (optimalPowerLawCoeff α μ) =
      (μ - α) ^ 2 / ((2 * α + 1) * (α + μ + 1) ^ 2) := by
    rw [powerLawL2Error_eq_completed_sq hα hμ]; simp
  refine ⟨⟨⟨optimalPowerLawCoeff α μ, rfl⟩, ?_⟩, fun c ↦ ?_⟩
  · rintro _ ⟨c, rfl⟩
    rw [hopt, powerLawL2Error_eq_completed_sq hα hμ c]
    exact le_add_of_nonneg_left (div_nonneg (sq_nonneg _) h2μ.le)
  · rw [hopt, powerLawL2Error_eq_completed_sq hα hμ c]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; simp⟩
    have hdiv_zero : (c - optimalPowerLawCoeff α μ) ^ 2 / (2 * μ + 1) = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hdiv_zero).resolve_right h2μ.ne'))

/-- Exact closed form of the reduced power-law loss $R(\mu) = \frac{(\mu - \alpha)^2}{(2\alpha + 1)
(\alpha + \mu + 1)^2}$ and equality with the minimum error at `optimalPowerLawCoeff α μ` for
$\alpha > 0$ and $\mu > -1/2$. -/
theorem reducedPowerLawLoss_eq {α μ : ℝ} (hα : 0 < α) (hμ : -1 / 2 < μ) :
    reducedPowerLawLoss α μ = (μ - α) ^ 2 / ((2 * α + 1) * (α + μ + 1) ^ 2) ∧
      powerLawL2Error α μ (optimalPowerLawCoeff α μ) = reducedPowerLawLoss α μ := by
  have hleast := (isLeast_powerLawL2Error hα hμ).1
  have hcsInf : reducedPowerLawLoss α μ = powerLawL2Error α μ (optimalPowerLawCoeff α μ) := by
    rw [reducedPowerLawLoss_def]
    exact le_antisymm (csInf_le hleast.bddBelow hleast.1) (le_csInf ⟨_, hleast.1⟩ hleast.2)
  have hval : powerLawL2Error α μ (optimalPowerLawCoeff α μ) =
      (μ - α) ^ 2 / ((2 * α + 1) * (α + μ + 1) ^ 2) := by
    rw [powerLawL2Error_eq_completed_sq hα hμ]; simp
  exact ⟨hcsInf.trans hval, hcsInf.symm⟩

/-- Equivalence between `reducedPowerLawLoss α μ` and the squared Hilbert-space distance of
`MeasureTheory.muntzPowerLp α` to the $1$-dimensional span of `MeasureTheory.muntzPowerLp μ` in
$L^2([0, 1], \mathbb{R})$. -/
theorem reducedPowerLawLoss_eq_infDist_muntzPowerLp_sq {α μ : ℝ}
    (hα : 0 < α) (hμ : -1 / 2 < μ) :
    reducedPowerLawLoss α μ =
      Metric.infDist
        (MeasureTheory.muntzPowerLp α (by linarith))
        (Submodule.span ℝ
          (Set.range fun _ : Fin 1 ↦ MeasureTheory.muntzPowerLp μ hμ) :
            Set (MeasureTheory.Lp ℝ 2 MeasureTheory.unitIntervalMeasure)) ^ 2 := by
  have hinj : Function.Injective (fun _ : Fin 1 ↦ μ) := fun i j _ ↦ Subsingleton.elim i j
  rw [(reducedPowerLawLoss_eq hα hμ).1,
    MeasureTheory.infDist_muntzPowerLp_span_range hinj (fun _ ↦ hμ) (by linarith)]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, mul_pow, div_pow,
    one_pow, Real.sq_sqrt (show 0 ≤ 2 * α + 1 by linarith), sq_abs]
  have h1 : 2 * α + 1 ≠ 0 := by linarith
  have h2 : α + μ + 1 ≠ 0 := by linarith
  field_simp; ring

/-- Nonnegativity of the reduced loss profile $R(\mu)$ on the square-integrable domain
$\mu > -1/2$. -/
theorem reducedPowerLawLoss_nonneg {α μ : ℝ} (hα : 0 < α) (hμ : -1 / 2 < μ) :
    0 ≤ reducedPowerLawLoss α μ := by
  rw [(reducedPowerLawLoss_eq hα hμ).1]
  exact div_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))

/-- On the square-integrable domain $\mu > -1/2$, the reduced loss profile $R(\mu)$ vanishes if
and only if $\mu = \alpha$. -/
theorem reducedPowerLawLoss_eq_zero_iff {α μ : ℝ} (hα : 0 < α) (hμ : -1 / 2 < μ) :
    reducedPowerLawLoss α μ = 0 ↔ μ = α := by
  rw [(reducedPowerLawLoss_eq hα hμ).1, div_eq_zero_iff]
  have hden : (2 * α + 1) * (α + μ + 1) ^ 2 ≠ 0 :=
    mul_ne_zero (by linarith) (pow_ne_zero 2 (by linarith))
  rw [or_iff_left hden, sq_eq_zero_iff, sub_eq_zero]

/-- Geometric profile characterization of $R(\mu)$ over $\mu \in (-1/2, \infty)$: $R(\mu)$ attains
its global minimum value $0$ on $(-1/2, \infty)$ uniquely at the true exponent $\mu = \alpha$,
where the optimal projection coefficient equals $1$. -/
theorem isLeast_reducedPowerLawLoss_Ioi {α : ℝ} (hα : 0 < α) :
    IsLeast (reducedPowerLawLoss α '' Set.Ioi (-1 / 2 : ℝ)) 0 ∧
      optimalPowerLawCoeff α α = 1 ∧
      ∀ μ ∈ Set.Ioi (-1 / 2 : ℝ), reducedPowerLawLoss α μ = 0 ↔ μ = α := by
  have hα_mem : α ∈ Set.Ioi (-1 / 2 : ℝ) := by simp only [Set.mem_Ioi]; linarith
  refine ⟨⟨⟨α, hα_mem, (reducedPowerLawLoss_eq_zero_iff hα hα_mem).mpr rfl⟩, ?_⟩, ?_,
    fun μ hμ ↦ reducedPowerLawLoss_eq_zero_iff hα hμ⟩
  · rintro _ ⟨μ, hμ, rfl⟩; exact reducedPowerLawLoss_nonneg hα hμ
  · rw [optimalPowerLawCoeff_eq hα hα_mem]
    have hden : α + α + 1 ≠ 0 := by linarith
    field_simp; ring

/-- Power-law $L^2([0, 1])$ approximation rate theorem: for every $\alpha > 0$, in a neighborhood
of $\alpha$, the minimum $L^2([0, 1])$ squared error $R(\mu)$ is attained at
$c^*(\mu) = \frac{2\mu + 1}{\alpha + \mu + 1}$, satisfying $R(\mu) = \mathcal{O}((\mu - \alpha)^2)$
and $c^*(\mu) - 1 = \mathcal{O}(|\mu - \alpha|)$ as $\mu \to \alpha$. -/
theorem approximation_rate_power_law {α : ℝ} (hα : 0 < α) :
    (∀ᶠ μ in nhds α, IsLeast (Set.range (powerLawL2Error α μ)) (reducedPowerLawLoss α μ)) ∧
      (∀ᶠ μ in nhds α, optimalPowerLawCoeff α μ = (2 * μ + 1) / (α + μ + 1)) ∧
      Asymptotics.IsBigO (nhds α) (reducedPowerLawLoss α) (fun μ ↦ (μ - α) ^ 2) ∧
      Asymptotics.IsBigO (nhds α) (fun μ ↦ optimalPowerLawCoeff α μ - 1)
        (fun μ ↦ |μ - α|) := by
  have hnhds_half : ∀ᶠ μ in nhds α, -1 / 2 < μ := lt_mem_nhds (by linarith)
  have hnhds_pos : ∀ᶠ μ in nhds α, 0 < μ := lt_mem_nhds hα
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hnhds_half] with μ hμ
    rw [← (reducedPowerLawLoss_eq hα hμ).2]
    exact (isLeast_powerLawL2Error hα hμ).1
  · filter_upwards [hnhds_half] with μ hμ
    exact optimalPowerLawCoeff_eq hα hμ
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [hnhds_pos] with μ hμ
    have hμ_half : -1 / 2 < μ := by linarith
    rw [(reducedPowerLawLoss_eq hα hμ_half).1, one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hden_ge_one : 1 ≤ (2 * α + 1) * (α + μ + 1) ^ 2 := by nlinarith
    have hden_pos : 0 < (2 * α + 1) * (α + μ + 1) ^ 2 := by positivity
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hden_pos.le), abs_of_nonneg (sq_nonneg _)]
    exact div_le_self (sq_nonneg _) hden_ge_one
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [hnhds_pos] with μ hμ
    have hμ_half : -1 / 2 < μ := by linarith
    rw [optimalPowerLawCoeff_eq hα hμ_half, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    have hden_pos : 0 < α + μ + 1 := by linarith
    have hsub : (2 * μ + 1) / (α + μ + 1) - 1 = (μ - α) / (α + μ + 1) := by
      have hne : α + μ + 1 ≠ 0 := hden_pos.ne'
      field_simp; ring
    rw [hsub, abs_div, abs_of_pos hden_pos]
    exact div_le_self (abs_nonneg _) (by linarith)

/-- Exact algebraic factorization $x^\mu - x^\alpha = x^\alpha (x^{\mu - \alpha} - 1)$ for $x > 0$
underlying the pointwise logarithmic expansion. -/
theorem rpow_sub_rpow_eq {x : ℝ} (hx : 0 < x) (α μ : ℝ) :
    x ^ μ - x ^ α = x ^ α * (x ^ (μ - α) - 1) := by
  rw [mul_sub, mul_one, ← Real.rpow_add hx, add_sub_cancel]

/-- Pointwise Taylor expansion around $\mu = \alpha$ for fixed $x > 0$:
$x^\mu - x^\alpha - x^\alpha (\mu - \alpha) \log x = \mathcal{O}((\mu - \alpha)^2)$ as
$\mu \to \alpha$. -/
theorem rpow_sub_rpow_log_isBigO {x : ℝ} (hx : 0 < x) (α : ℝ) :
    Asymptotics.IsBigO (nhds α)
      (fun μ ↦ x ^ μ - x ^ α - x ^ α * ((μ - α) * Real.log x))
      (fun μ ↦ (μ - α) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨x ^ α * (Real.log x) ^ 2, ?_⟩
  let δ : ℝ := 1 / (|Real.log x| + 1)
  have hδ : 0 < δ := by positivity
  filter_upwards [Metric.ball_mem_nhds α hδ] with μ hμ
  rw [Metric.mem_ball, Real.dist_eq] at hμ
  have harg_le : |(μ - α) * Real.log x| ≤ 1 := by
    rw [abs_mul]
    calc |μ - α| * |Real.log x|
        ≤ δ * (|Real.log x| + 1) :=
          mul_le_mul hμ.le (by linarith) (abs_nonneg _) hδ.le
      _ = 1 := by
          dsimp [δ]
          have hne : |Real.log x| + 1 ≠ 0 := by positivity
          field_simp
  have hident : x ^ μ - x ^ α - x ^ α * ((μ - α) * Real.log x) =
      x ^ α * (Real.exp ((μ - α) * Real.log x) - 1 - (μ - α) * Real.log x) := by
    rw [rpow_sub_rpow_eq hx α μ, Real.rpow_def_of_pos hx (μ - α), mul_comm (Real.log x) (μ - α)]
    ring
  have hexp := Real.abs_exp_sub_one_sub_id_le harg_le
  have hxα_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  rw [hident, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hxα_pos,
    abs_of_nonneg (sq_nonneg (μ - α))]
  calc x ^ α * |Real.exp ((μ - α) * Real.log x) - 1 - (μ - α) * Real.log x|
      ≤ x ^ α * ((μ - α) * Real.log x) ^ 2 := mul_le_mul_of_nonneg_left hexp hxα_pos.le
    _ = x ^ α * (Real.log x) ^ 2 * (μ - α) ^ 2 := by ring

/-- Uniform-norm contrast lower bound: for any $\alpha > 0$, $\mu \ge 0$, and $c \in \mathbb{R}$,
$\sup_{x \in [0, 1]} |x^\alpha - c x^\mu| \ge \frac{1}{2} |(1/2)^\alpha - (1/2)^\mu|$, so that
$|\mu - \alpha|$ is bounded by a constant multiple of the best single-term uniform MSN error on
$[0, 1]$ near $\mu = \alpha$. -/
theorem uniform_powerLaw_error_lower_bound {α : ℝ} (hα : 0 < α) :
    (∀ {μ : ℝ} (hμ : 0 ≤ μ) (c : ℝ),
      |(1 / 2 : ℝ) ^ α - (1 / 2 : ℝ) ^ μ| / 2 ≤
        ‖ContinuousMap.muntzPower α hα.le -
          msnContinuousMap (fun _ : Fin 1 ↦ μ) (fun _ ↦ hμ) (fun _ ↦ c)‖) ∧
    Asymptotics.IsBigO (nhds α) (fun μ ↦ |μ - α|)
      (fun μ ↦ sInf (Set.range fun c : ℝ ↦
        ⨆ x : Set.Icc (0 : ℝ) 1,
          |(x : ℝ) ^ α - msnAnsatz (fun _ : Fin 1 ↦ μ) (fun _ : Fin 1 ↦ c) (x : ℝ)|)) := by
  have hpoint : ∀ {μ : ℝ} (hμ : 0 ≤ μ) (c : ℝ),
      |(1 / 2 : ℝ) ^ α - (1 / 2 : ℝ) ^ μ| / 2 ≤
        ‖ContinuousMap.muntzPower α hα.le -
          msnContinuousMap (fun _ : Fin 1 ↦ μ) (fun _ ↦ hμ) (fun _ ↦ c)‖ := by
    intro μ hμ c
    let g : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.muntzPower α hα.le -
      msnContinuousMap (fun _ : Fin 1 ↦ μ) (fun _ ↦ hμ) (fun _ ↦ c)
    have hx₁ : |1 - c| ≤ ‖g‖ := by
      simpa [g, msnAnsatz_apply, Real.norm_eq_abs] using
        g.norm_coe_le_norm ⟨1, by norm_num⟩
    have hx₂ : |(1 / 2 : ℝ) ^ α - c * (1 / 2 : ℝ) ^ μ| ≤ ‖g‖ := by
      simpa [g, msnAnsatz_apply, Real.norm_eq_abs] using
        g.norm_coe_le_norm ⟨1 / 2, by norm_num⟩
    have hhalf_le : (1 / 2 : ℝ) ^ μ ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hμ
    have hhalf_pos : 0 < (1 / 2 : ℝ) ^ μ := Real.rpow_pos_of_pos (by norm_num) μ
    have htri : |(1 / 2 : ℝ) ^ α - (1 / 2 : ℝ) ^ μ| ≤ 2 * ‖g‖ := by
      calc |(1 / 2 : ℝ) ^ α - (1 / 2 : ℝ) ^ μ|
          = |((1 / 2 : ℝ) ^ α - c * (1 / 2 : ℝ) ^ μ) + (1 / 2 : ℝ) ^ μ * (c - 1)| := by
            congr 1; ring
        _ ≤ |(1 / 2 : ℝ) ^ α - c * (1 / 2 : ℝ) ^ μ| + |(1 / 2 : ℝ) ^ μ * (c - 1)| :=
            abs_add_le _ _
        _ = |(1 / 2 : ℝ) ^ α - c * (1 / 2 : ℝ) ^ μ| + (1 / 2 : ℝ) ^ μ * |1 - c| := by
            rw [abs_mul, abs_of_pos hhalf_pos, abs_sub_comm c 1]
        _ ≤ ‖g‖ + 1 * ‖g‖ :=
            add_le_add hx₂ (mul_le_mul hhalf_le hx₁ (abs_nonneg _) zero_le_one)
        _ = 2 * ‖g‖ := by ring
    linarith
  refine ⟨hpoint, ?_⟩
  rw [Asymptotics.isBigO_iff]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hhalf_α_pos : 0 < (1 / 2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  refine ⟨4 / ((1 / 2 : ℝ) ^ α * Real.log 2), ?_⟩
  have hδ : 0 < min α (1 / (2 * Real.log 2)) := lt_min hα (by positivity)
  filter_upwards [Metric.ball_mem_nhds α hδ] with μ hμ
  rw [Metric.mem_ball, Real.dist_eq] at hμ
  have hμ_pos : 0 < μ := by
    have hlt := (abs_lt.mp (lt_of_lt_of_le hμ (min_le_left _ _))).1
    linarith
  have hμ_lt_log : |μ - α| * Real.log 2 ≤ 1 / 2 := by
    have hlt := lt_of_lt_of_le hμ (min_le_right _ _)
    calc |μ - α| * Real.log 2
        ≤ (1 / (2 * Real.log 2)) * Real.log 2 := mul_le_mul_of_nonneg_right hlt.le hlog2_pos.le
      _ = 1 / 2 := by have := hlog2_pos.ne'; field_simp
  let S : Set ℝ := Set.range fun c : ℝ ↦
    ⨆ x : Set.Icc (0 : ℝ) 1,
      |(x : ℝ) ^ α - msnAnsatz (fun _ : Fin 1 ↦ μ) (fun _ : Fin 1 ↦ c) (x : ℝ)|
  have hlb : |(1 / 2 : ℝ) ^ α - (1 / 2 : ℝ) ^ μ| / 2 ≤ sInf S := by
    refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨c, rfl⟩
    have hsup := norm_sub_msnContinuousMap_eq_iSup (ContinuousMap.muntzPower α hα.le)
      (fun _ : Fin 1 ↦ μ) (fun _ ↦ hμ_pos.le) (fun _ ↦ c)
    simpa [ContinuousMap.muntzPower_apply] using (hpoint hμ_pos.le c).trans_eq hsup
  have hsInf_nonneg : 0 ≤ sInf S := le_trans (div_nonneg (abs_nonneg _) zero_le_two) hlb
  let t : ℝ := (μ - α) * Real.log (1 / 2 : ℝ)
  have ht_abs : |t| = |μ - α| * Real.log 2 := by
    dsimp [t]; rw [one_div, Real.log_inv, abs_mul, abs_neg, abs_of_pos hlog2_pos]
  have hexp_rem := Real.abs_exp_sub_one_sub_id_le (x := t) (by linarith)
  have hexp_lb : |t| / 2 ≤ |Real.exp t - 1| := by
    have hrev : |t| ≤ |Real.exp t - 1| + |Real.exp t - 1 - t| := by
      calc |t| = |(Real.exp t - 1) - (Real.exp t - 1 - t)| := by congr 1; ring
        _ ≤ |Real.exp t - 1| + |Real.exp t - 1 - t| := abs_sub _ _
    have hsq_le : t ^ 2 ≤ |t| / 2 := by
      rw [← sq_abs]
      have ht_half : |t| ≤ 1 / 2 := by rwa [ht_abs]
      nlinarith [abs_nonneg t]
    linarith
  have hdiff_eq : |(1 / 2 : ℝ) ^ α - (1 / 2 : ℝ) ^ μ| =
      (1 / 2 : ℝ) ^ α * |Real.exp t - 1| := by
    rw [abs_sub_comm, rpow_sub_rpow_eq (by norm_num) α μ,
      Real.rpow_def_of_pos (by norm_num) (μ - α),
      mul_comm (Real.log (1 / 2 : ℝ)) (μ - α), abs_mul, abs_of_pos hhalf_α_pos]
  have hstep : (1 / 2 : ℝ) ^ α * Real.log 2 * |μ - α| / 4 ≤ sInf S := by
    calc (1 / 2 : ℝ) ^ α * Real.log 2 * |μ - α| / 4
        = (1 / 2 : ℝ) ^ α * (|t| / 2) / 2 := by rw [ht_abs]; ring
      _ ≤ (1 / 2 : ℝ) ^ α * |Real.exp t - 1| / 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_lb hhalf_α_pos.le) zero_le_two
      _ = |(1 / 2 : ℝ) ^ α - (1 / 2 : ℝ) ^ μ| / 2 := by rw [hdiff_eq]
      _ ≤ sInf S := hlb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, abs_of_nonneg hsInf_nonneg]
  have hprod_pos : 0 < (1 / 2 : ℝ) ^ α * Real.log 2 := mul_pos hhalf_α_pos hlog2_pos
  calc |μ - α|
      = (4 / ((1 / 2 : ℝ) ^ α * Real.log 2)) *
          ((1 / 2 : ℝ) ^ α * Real.log 2 * |μ - α| / 4) := by
        have hne : (1 / 2 : ℝ) ^ α * Real.log 2 ≠ 0 := hprod_pos.ne'
        field_simp
    _ ≤ (4 / ((1 / 2 : ℝ) ^ α * Real.log 2)) * sInf S :=
        mul_le_mul_of_nonneg_left hstep (by positivity)

end PowerLawRate

end Papers.arxiv_2601_22751
