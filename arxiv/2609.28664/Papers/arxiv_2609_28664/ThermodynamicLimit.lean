module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roberto Castorrini, Stefano Galatolo, and Matteo Tanzi, "Repulsive Mean-Field Couplings and
Self-Consistent Transfer Operators", arXiv:2609.28664 (v1), https://arxiv.org/abs/2609.28664.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2609_28664.QuantileEquilibrium
public import Papers.arxiv_2609_28664.RepulsiveCoupling

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Particle Evolution and Thermodynamic Limit

This module connects the finite-$N$ rank-coupled particle dynamics on the compact unit interval
$I = [0, 1]$ with the self-consistent transfer operator
$\mathcal{L}(\mu) = (T \circ g_{\varepsilon, \mu})_* \mu$, proves the mixed one-step
`1`-Wasserstein comparison between ordered empirical measures and atomless continuum measures, and
establishes the quantitative and uniform-in-time thermodynamic limit as $N \to \infty$
(`arXiv:2609.28664v1`).

Given a $C^1$ self-map $T : I \to I$ whose derivative satisfies $0 < T'(x) \le \lambda^{-1}$ for
$\lambda > 1$ and a coupling strength $\varepsilon \in (0, 1)$, we establish:
- exact identification of one step (and every iterate) of `finiteParticleStep T ε` with the action
  of `selfConsistentTransfer T ε` on `empiricalProbMeasure`, yielding $\mathcal{L}$-invariance of
  the quantile-sampled empirical equilibrium $\mu^{\varepsilon, N}$;
- sorting of any empirical measure with $N$ distinct atoms into a strictly increasing configuration
  preserving `empiricalProbMeasure`;
- mixed one-step estimates comparing a strictly ordered empirical measure with any atomless
  probability measure $\mu$ (and in particular $\mu \in AC(I)$):
  $d_W(L_{g_{\varepsilon, \eta_N}} \eta_N, L_{g_{\varepsilon, \mu}} \mu) \le
  (1 - \varepsilon) d_W(\eta_N, \mu) + \frac{\varepsilon}{2N}$ and
  $d_W(\mathcal{L}(\eta_N), \mathcal{L}(\mu)) \le
  \lambda^{-1}(1 - \varepsilon) d_W(\eta_N, \mu) + \frac{\lambda^{-1}\varepsilon}{2N}$;
- quantitative $n$-step and uniform-in-time ($\sup_{n \ge 0}$) thermodynamic-limit bounds,
  fixed-time `1`-Wasserstein and weak convergence, and uniform-in-time `1`-Wasserstein convergence
  as $N \to \infty$;
- non-vacuous existence of converging distinct-atom empirical approximations for every probability
  measure on $I$, together with a joint benchmark instantiation for `quadContraction` and the
  non-uniform linear density initial measure `linearDensityProb` ($\psi(x) = 2x$).

## Main declarations

- `Papers.arxiv_2609_28664.apply_repulsiveCoupling_empiricalProbMeasure`,
  `Papers.arxiv_2609_28664.empiricalProbMeasure_finiteParticleStep`,
  `Papers.arxiv_2609_28664.empiricalProbMeasure_iterate_finiteParticleStep`,
  `Papers.arxiv_2609_28664.selfConsistentTransfer_finiteEmpiricalEquilibrium`: exact
  correspondence between
  finite-particle iterations and the self-consistent transfer operator on empirical measures, and
  invariance of the finite-particle equilibrium under `selfConsistentTransfer T ε`.
- `Papers.arxiv_2609_28664.exists_strictMono_empiricalProbMeasure_eq_of_injective`: rearrangement
  of any
  distinct-atom empirical measure to a strictly increasing particle configuration.
- `wassersteinDistI_couplingPushforward_empiricalProbMeasure_le_of_noAtoms`,
  `Papers.arxiv_2609_28664.wassersteinDistI_couplingPushforward_empiricalProbMeasure_le`,
  `wassersteinDistI_selfConsistentTransfer_empiricalProbMeasure_le_of_noAtoms`,
  `Papers.arxiv_2609_28664.wassersteinDistI_selfConsistentTransfer_empiricalProbMeasure_le`: mixed
  one-step
  `1`-Wasserstein estimates comparing strictly ordered empirical measures with atomless and
  absolutely continuous probability measures.
- `Papers.arxiv_2609_28664.wassersteinDistI_iterate_thermodynamicLimit_le`,
  `Papers.arxiv_2609_28664.bddAbove_range_wassersteinDistI`,
  `Papers.arxiv_2609_28664.ciSup_wassersteinDistI_iterate_thermodynamicLimit_le`,
  `Papers.arxiv_2609_28664.tendsto_ciSup_wassersteinDistI_thermodynamicLimit`,
  `Papers.arxiv_2609_28664.tendsto_wassersteinDistI_iterate_thermodynamicLimit`,
  `Papers.arxiv_2609_28664.tendsto_iterate_thermodynamicLimit`: quantitative, uniform-in-time, and
  asymptotic thermodynamic limit theorems.
- `Papers.arxiv_2609_28664.distinctEmpiricalGrid`,
  `Papers.arxiv_2609_28664.distinctEmpiricalApprox`,
  `Papers.arxiv_2609_28664.strictMono_distinctEmpiricalGrid`,
  `Papers.arxiv_2609_28664.wassersteinDistI_distinctEmpiricalApprox_le`,
  `Papers.arxiv_2609_28664.exists_distinct_empiricalProbMeasure_tendsto`,
  `Papers.arxiv_2609_28664.linearDensity`,
  `Papers.arxiv_2609_28664.linearDensityProb`,
  `Papers.arxiv_2609_28664.thermodynamicLimit_quadContraction_linearDensityProb`: non-vacuity of
  distinct-atom empirical approximations and concrete benchmark verification.

## Source correspondence

Corresponds to `selfrep8.tex` (`arXiv:2609.28664v1`):
- Section 4.1 (`\label{prop:finiteN-equilibrium}`, lines 1070--1125):
  `Papers.arxiv_2609_28664.apply_repulsiveCoupling_empiricalProbMeasure`,
  `Papers.arxiv_2609_28664.empiricalProbMeasure_finiteParticleStep`,
  `Papers.arxiv_2609_28664.empiricalProbMeasure_iterate_finiteParticleStep`,
  `Papers.arxiv_2609_28664.selfConsistentTransfer_finiteEmpiricalEquilibrium`.
- Section 4.2 (`\label{lem:mixed-finite-continuum}`, lines 1324--1415):
  `Papers.arxiv_2609_28664.exists_strictMono_empiricalProbMeasure_eq_of_injective`,
  `wassersteinDistI_couplingPushforward_empiricalProbMeasure_le_of_noAtoms`,
  `Papers.arxiv_2609_28664.wassersteinDistI_couplingPushforward_empiricalProbMeasure_le`,
  `wassersteinDistI_selfConsistentTransfer_empiricalProbMeasure_le_of_noAtoms`,
  `Papers.arxiv_2609_28664.wassersteinDistI_selfConsistentTransfer_empiricalProbMeasure_le`.
- Section 4.2 (`\label{thm:thermodynamic-limit}`, lines 1418--1518):
  `Papers.arxiv_2609_28664.wassersteinDistI_iterate_thermodynamicLimit_le`,
  `Papers.arxiv_2609_28664.bddAbove_range_wassersteinDistI`,
  `Papers.arxiv_2609_28664.ciSup_wassersteinDistI_iterate_thermodynamicLimit_le`,
  `Papers.arxiv_2609_28664.tendsto_ciSup_wassersteinDistI_thermodynamicLimit`,
  `Papers.arxiv_2609_28664.tendsto_wassersteinDistI_iterate_thermodynamicLimit`,
  `Papers.arxiv_2609_28664.tendsto_iterate_thermodynamicLimit`.
-/

public section

namespace Papers.arxiv_2609_28664

open Filter MeasureTheory
open scoped unitInterval Topology

/-! ### 1. Empirical--STO Evolution Equivalence and Equilibrium Invariance -/

/-- Evaluating the self-consistent map `T ∘ g_{ε, μ}` at each particle `x i` of the empirical
measure `μ = empiricalProbMeasure x` reproduces `finiteParticleStep T ε x i`. -/
theorem apply_repulsiveCoupling_empiricalProbMeasure {N : ℕ} [NeZero N] (T : I → I)
    (ε : ℝ) (x : Fin N → I) (i : Fin N) :
    T (repulsiveCoupling ε (empiricalProbMeasure x) (x i)) = finiteParticleStep T ε x i := by
  rw [finiteParticleStep_eq_leftCdfI, repulsiveCoupling_def,
    Set.projIcc_of_mem zero_le_one ⟨leftCdfI_nonneg _ _, leftCdfI_le_one _ _⟩]

/-- For any measurable map `T : I → I`, the empirical measure after one step of
`finiteParticleStep T ε` equals the self-consistent transfer image of `empiricalProbMeasure x`. -/
theorem empiricalProbMeasure_finiteParticleStep {N : ℕ} [NeZero N] {T : I → I}
    (hT : Measurable T) (ε : ℝ) (x : Fin N → I) :
    empiricalProbMeasure (finiteParticleStep T ε x) =
      selfConsistentTransfer T ε (empiricalProbMeasure x) := by
  rw [selfConsistentTransfer_def,
    empiricalProbMeasure_map (hT.comp (measurable_repulsiveCoupling ε (empiricalProbMeasure x))) x]
  congr 1
  funext i
  exact (apply_repulsiveCoupling_empiricalProbMeasure T ε x i).symm

/-- Iterating `finiteParticleStep T ε` on a particle configuration `x : Fin N → I` corresponds
exactly to iterating `selfConsistentTransfer T ε` on `empiricalProbMeasure x`. -/
theorem empiricalProbMeasure_iterate_finiteParticleStep {N : ℕ} [NeZero N] {T : I → I}
    (hT : Measurable T) (ε : ℝ) (x : Fin N → I) (n : ℕ) :
    empiricalProbMeasure ((finiteParticleStep T ε)^[n] x) =
      (selfConsistentTransfer T ε)^[n] (empiricalProbMeasure x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      empiricalProbMeasure_finiteParticleStep hT ε, ih]

/-- For a $C^1$ self-map `T : I → I` satisfying `0 < T' ≤ lam⁻¹` with `1 < lam` and `ε ∈ (0, 1)`,
the quantile-sampled empirical measure `finiteEmpiricalEquilibrium T ε N` is invariant under the
self-consistent transfer operator `selfConsistentTransfer T ε`. -/
theorem selfConsistentTransfer_finiteEmpiricalEquilibrium {T : I → I} {lam ε : ℝ}
    (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
    (hlam : 1 < lam)
    (hT_pos : ∀ x : I, 0 < unitIntervalDeriv T x)
    (hT_le : ∀ x : I, unitIntervalDeriv T x ≤ lam⁻¹)
    (hε : ε ∈ Set.Ioo 0 1)
    (N : ℕ) [NeZero N] :
    selfConsistentTransfer T ε (finiteEmpiricalEquilibrium T ε N) =
      finiteEmpiricalEquilibrium T ε N := by
  rw [finiteEmpiricalEquilibrium_def,
    ← empiricalProbMeasure_finiteParticleStep (measurable_of_c1_unitInterval hT_c1),
    finiteParticleStep_finiteParticleEquilibrium hT_c1 hlam hT_pos hT_le hε N]

/-! ### 2. Sorting Distinct Empirical Configurations -/

/-- Any empirical probability measure formed from an injective `N`-particle configuration
`x : Fin N → I` equals the empirical measure of a strictly increasing configuration
`y : Fin N → I`. -/
theorem exists_strictMono_empiricalProbMeasure_eq_of_injective {N : ℕ} [NeZero N]
    {x : Fin N → I} (hx : Function.Injective x) :
    ∃ y : Fin N → I, StrictMono y ∧ empiricalProbMeasure x = empiricalProbMeasure y := by
  refine ⟨x ∘ Tuple.sort x, ?_, (empiricalProbMeasure_comp_equiv (Tuple.sort x) x).symm⟩
  exact (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)

/-! ### 3. Mixed One-Step Finite-Particle / Continuum Estimates -/

private lemma intervalIntegral_id_eq (a b : ℝ) :
    ∫ x in a..b, x = (b ^ 2 - a ^ 2) / 2 := by
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ t * t / 2) x x := fun x _ ↦ by
    refine (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2).congr_deriv ?_
    dsimp only [id]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuous_id.intervalIntegrable a b)]
  ring

private lemma sum_intervalIntegral_mul_sub_eq (c : ℝ) (N : ℕ) [NeZero N] :
    (∑ i : Fin N, ∫ u in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), c * (u - (i : ℝ) / N)) =
      c / (2 * N) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hpiece : ∀ i : Fin N,
      (∫ u in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), c * (u - (i : ℝ) / N)) =
        c / (2 * (N : ℝ) ^ 2) := fun i ↦ by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable _ _)
        intervalIntegrable_const,
      intervalIntegral_id_eq, intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  simp only [hpiece, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private lemma coe_projIcc_of_mem_rankIcc {N : ℕ} [NeZero N] (i : Fin N) {u : ℝ}
    (hu : u ∈ Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N)) :
    (Set.projIcc 0 1 zero_le_one u : ℝ) = u := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨(div_nonneg (Nat.cast_nonneg _) hN_pos.le).trans hu.1, hu.2.trans ?_⟩
    rw [div_le_one hN_pos]
    exact_mod_cast Nat.succ_le_of_lt i.2
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hu_mem)

private lemma intervalIntegrable_abs_sub_projIcc_quantileI (x : I) (μ : ProbabilityMeasure I)
    (a b : ℝ) :
    IntervalIntegrable
      (fun u : ℝ ↦ |(x : ℝ) - (quantileI μ (Set.projIcc 0 1 zero_le_one u) : ℝ)|)
      volume a b := by
  have hm : Measurable
      (fun u : ℝ ↦ |(x : ℝ) - (quantileI μ (Set.projIcc 0 1 zero_le_one u) : ℝ)|) :=
    continuous_abs.measurable.comp
      (measurable_const.sub
        ((measurable_subtype_coe.comp (measurable_quantileI μ)).comp
          continuous_projIcc.measurable))
  have hbound : ∀ c d : ℝ, IntegrableOn
      (fun u : ℝ ↦ |(x : ℝ) - (quantileI μ (Set.projIcc 0 1 zero_le_one u) : ℝ)|)
      (Set.Ioc c d) volume := fun c d ↦
    IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable 1
      (.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
        have hx : (x : ℝ) ∈ Set.Icc (0 : ℝ) 1 := x.2
        have hq : (quantileI μ (Set.projIcc 0 1 zero_le_one u) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
          (quantileI _ _).2
        exact ⟨by linarith [hx.1, hq.2], by linarith [hx.2, hq.1]⟩)
  exact ⟨hbound a b, hbound b a⟩

/-- Mixed one-step `1`-Wasserstein estimate comparing the repulsive coupling pushforward of a
strictly ordered empirical measure `empiricalProbMeasure x` with that of an atomless probability
measure `μ` for `ε ∈ (0, 1)`. -/
theorem wassersteinDistI_couplingPushforward_empiricalProbMeasure_le_of_noAtoms
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {N : ℕ} [NeZero N] {x : Fin N → I} (hx : StrictMono x)
    {μ : ProbabilityMeasure I} [NullSingletonClass (μ : Measure I)] :
    wassersteinDistI (couplingPushforward ε (empiricalProbMeasure x))
        (couplingPushforward ε μ) ≤
      (1 - ε) * wassersteinDistI (empiricalProbMeasure x) μ + ε / (2 * N) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h1ε_nn : 0 ≤ 1 - ε := sub_nonneg.2 hε.2.le
  let y : Fin N → I := repulsiveCoupling ε (empiricalProbMeasure x) ∘ x
  have hy_mono : StrictMono y :=
    (strictMono_repulsiveCoupling hε.1.le hε.2 (empiricalProbMeasure x)).comp hx
  have hpush_eq : couplingPushforward ε (empiricalProbMeasure x) = empiricalProbMeasure y := by
    rw [couplingPushforward_def,
      empiricalProbMeasure_map (measurable_repulsiveCoupling ε (empiricalProbMeasure x)) x]
  have hy_coe : ∀ i : Fin N,
      (y i : ℝ) = (1 - ε) * (x i : ℝ) + ε * ((i : ℝ) / N) := fun i ↦ by
    dsimp only [y, Function.comp_apply]
    rw [coe_repulsiveCoupling hε.1.le hε.2.le,
      leftCdfI_empiricalProbMeasure_apply_of_strictMono hx i]
  rw [hpush_eq, wassersteinDistI_empiricalProbMeasure_left_of_monotone hy_mono.monotone,
    wassersteinDistI_empiricalProbMeasure_left_of_monotone hx.monotone μ,
    Finset.mul_sum, ← sum_intervalIntegral_mul_sub_eq ε N, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : (i : ℝ) / N ≤ ((i : ℝ) + 1) / N :=
    div_le_div_of_nonneg_right (by linarith) hN_pos.le
  let fL : ℝ → ℝ := fun u ↦
    |(y i : ℝ) - (quantileI (couplingPushforward ε μ) (Set.projIcc 0 1 zero_le_one u) : ℝ)|
  let f1 : ℝ → ℝ := fun u ↦
    |(x i : ℝ) - (quantileI μ (Set.projIcc 0 1 zero_le_one u) : ℝ)|
  let f2 : ℝ → ℝ := fun u ↦ ε * (u - (i : ℝ) / N)
  have hfL_int : IntervalIntegrable fL volume ((i : ℝ) / N) (((i : ℝ) + 1) / N) :=
    intervalIntegrable_abs_sub_projIcc_quantileI (y i) (couplingPushforward ε μ) _ _
  have hf1_int : IntervalIntegrable f1 volume ((i : ℝ) / N) (((i : ℝ) + 1) / N) :=
    intervalIntegrable_abs_sub_projIcc_quantileI (x i) μ _ _
  have hf2_int : IntervalIntegrable f2 volume ((i : ℝ) / N) (((i : ℝ) + 1) / N) :=
    (by fun_prop : Continuous f2).intervalIntegrable _ _
  have hmono_int :
      (∫ u in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), fL u) ≤
        ∫ u in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), ((1 - ε) * f1 u + f2 u) := by
    refine intervalIntegral.integral_mono_on hle hfL_int ((hf1_int.const_mul (1 - ε)).add hf2_int)
      fun u hu ↦ ?_
    dsimp only [fL, f1, f2]
    have hproj := coe_projIcc_of_mem_rankIcc i hu
    rw [hy_coe i, coe_quantileI_couplingPushforward hε μ, hproj]
    have hring : ((1 - ε) * (x i : ℝ) + ε * ((i : ℝ) / N)) -
        ((1 - ε) * (quantileI μ (Set.projIcc 0 1 zero_le_one u) : ℝ) + ε * u) =
        (1 - ε) * ((x i : ℝ) - (quantileI μ (Set.projIcc 0 1 zero_le_one u) : ℝ)) +
          ε * ((i : ℝ) / N - u) := by ring
    rw [hring]
    calc
      |(1 - ε) * ((x i : ℝ) - (quantileI μ (Set.projIcc 0 1 zero_le_one u) : ℝ)) +
          ε * ((i : ℝ) / N - u)| ≤
          |(1 - ε) * ((x i : ℝ) - (quantileI μ (Set.projIcc 0 1 zero_le_one u) : ℝ))| +
            |ε * ((i : ℝ) / N - u)| := abs_add_le _ _
      _ = (1 - ε) * |(x i : ℝ) - (quantileI μ (Set.projIcc 0 1 zero_le_one u) : ℝ)| +
          ε * (u - (i : ℝ) / N) := by
        rw [abs_mul, abs_of_nonneg h1ε_nn, abs_mul, abs_of_pos hε.1,
          abs_sub_comm ((i : ℝ) / N) u, abs_of_nonneg (sub_nonneg.2 hu.1)]
  calc
    (∫ u in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), fL u) ≤
        ∫ u in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), ((1 - ε) * f1 u + f2 u) := hmono_int
    _ = (1 - ε) * (∫ u in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), f1 u) +
        (∫ u in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), f2 u) := by
      rw [intervalIntegral.integral_add (hf1_int.const_mul (1 - ε)) hf2_int,
        intervalIntegral.integral_const_mul]

/-- Mixed one-step `1`-Wasserstein estimate comparing the repulsive coupling pushforward of a
strictly ordered empirical measure `empiricalProbMeasure x` with that of an absolutely continuous
probability measure `μ ∈ acProbMeasures` for `ε ∈ (0, 1)`. -/
theorem wassersteinDistI_couplingPushforward_empiricalProbMeasure_le
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {N : ℕ} [NeZero N] {x : Fin N → I} (hx : StrictMono x)
    {μ : ProbabilityMeasure I} (hμ : μ ∈ acProbMeasures) :
    wassersteinDistI (couplingPushforward ε (empiricalProbMeasure x))
        (couplingPushforward ε μ) ≤
      (1 - ε) * wassersteinDistI (empiricalProbMeasure x) μ + ε / (2 * N) :=
  @wassersteinDistI_couplingPushforward_empiricalProbMeasure_le_of_noAtoms ε hε N _ x hx μ
    (noAtoms_of_mem_acProbMeasures hμ)

/-- Mixed one-step `1`-Wasserstein estimate comparing one step of the self-consistent transfer
operator on a strictly ordered empirical measure `empiricalProbMeasure x` with an atomless
probability measure `μ` for a $C^1$ self-map `T : I → I` satisfying `0 < T' ≤ lam⁻¹` and
`ε ∈ (0, 1)`. -/
theorem wassersteinDistI_selfConsistentTransfer_empiricalProbMeasure_le_of_noAtoms
    {T : I → I} {lam ε : ℝ}
    (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
    (hT_pos : ∀ x : I, 0 < unitIntervalDeriv T x)
    (hT_le : ∀ x : I, unitIntervalDeriv T x ≤ lam⁻¹)
    (hε : ε ∈ Set.Ioo 0 1)
    {N : ℕ} [NeZero N] {x : Fin N → I} (hx : StrictMono x)
    {μ : ProbabilityMeasure I} [NullSingletonClass (μ : Measure I)] :
    wassersteinDistI (selfConsistentTransfer T ε (empiricalProbMeasure x))
        (selfConsistentTransfer T ε μ) ≤
      lam⁻¹ * (1 - ε) * wassersteinDistI (empiricalProbMeasure x) μ + lam⁻¹ * ε / (2 * N) := by
  have hlam_nn : 0 ≤ lam⁻¹ := (hT_pos 0).le.trans (hT_le 0)
  rw [selfConsistentTransfer_eq_map_couplingPushforward (measurable_of_c1_unitInterval hT_c1),
    selfConsistentTransfer_eq_map_couplingPushforward (measurable_of_c1_unitInterval hT_c1)]
  calc
    wassersteinDistI ((couplingPushforward ε (empiricalProbMeasure x)).map T)
        ((couplingPushforward ε μ).map T) ≤
        lam⁻¹ * wassersteinDistI (couplingPushforward ε (empiricalProbMeasure x))
          (couplingPushforward ε μ) :=
      wassersteinDistI_map_le_inv_lam hT_c1 hT_pos hT_le _ _
    _ ≤ lam⁻¹ * ((1 - ε) * wassersteinDistI (empiricalProbMeasure x) μ + ε / (2 * N)) :=
      mul_le_mul_of_nonneg_left
        (wassersteinDistI_couplingPushforward_empiricalProbMeasure_le_of_noAtoms hε hx) hlam_nn
    _ = lam⁻¹ * (1 - ε) * wassersteinDistI (empiricalProbMeasure x) μ + lam⁻¹ * ε / (2 * N) := by
      ring

/-- Mixed one-step `1`-Wasserstein estimate comparing one step of the self-consistent transfer
operator on a strictly ordered empirical measure `empiricalProbMeasure x` with an absolutely
continuous probability measure `μ ∈ acProbMeasures`. -/
theorem wassersteinDistI_selfConsistentTransfer_empiricalProbMeasure_le
    {T : I → I} {lam ε : ℝ}
    (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
    (hT_pos : ∀ x : I, 0 < unitIntervalDeriv T x)
    (hT_le : ∀ x : I, unitIntervalDeriv T x ≤ lam⁻¹)
    (hε : ε ∈ Set.Ioo 0 1)
    {N : ℕ} [NeZero N] {x : Fin N → I} (hx : StrictMono x)
    {μ : ProbabilityMeasure I} (hμ : μ ∈ acProbMeasures) :
    wassersteinDistI (selfConsistentTransfer T ε (empiricalProbMeasure x))
        (selfConsistentTransfer T ε μ) ≤
      lam⁻¹ * (1 - ε) * wassersteinDistI (empiricalProbMeasure x) μ + lam⁻¹ * ε / (2 * N) :=
  @wassersteinDistI_selfConsistentTransfer_empiricalProbMeasure_le_of_noAtoms T lam ε
    hT_c1 hT_pos hT_le hε N _ x hx μ (noAtoms_of_mem_acProbMeasures hμ)

/-! ### 4. Quantitative and Uniform-in-Time Thermodynamic Limit -/

/-- Quantitative `1`-Wasserstein error bound at step `n` between the `selfConsistentTransfer`
evolution starting from an empirical measure `η₀` with `N` distinct atoms and that starting from
an absolutely continuous initial measure `μ₀ ∈ acProbMeasures`. -/
theorem wassersteinDistI_iterate_thermodynamicLimit_le {T : I → I} {lam ε : ℝ}
    (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
    (hlam : 1 < lam)
    (hT_pos : ∀ x : I, 0 < unitIntervalDeriv T x)
    (hT_le : ∀ x : I, unitIntervalDeriv T x ≤ lam⁻¹)
    (hε : ε ∈ Set.Ioo 0 1)
    {μ₀ : ProbabilityMeasure I} (hμ₀ : μ₀ ∈ acProbMeasures)
    {N : ℕ} [NeZero N]
    {η₀ : ProbabilityMeasure I}
    (hη₀ : ∃ x : Fin N → I, Function.Injective x ∧ η₀ = empiricalProbMeasure x)
    (n : ℕ) :
    wassersteinDistI ((selfConsistentTransfer T ε)^[n] η₀)
        ((selfConsistentTransfer T ε)^[n] μ₀) ≤
      (stoContractionRate lam ε) ^ n * wassersteinDistI η₀ μ₀ +
        lam⁻¹ * ε / (2 * N) *
          ((1 - (stoContractionRate lam ε) ^ n) / (1 - stoContractionRate lam ε)) := by
  obtain ⟨x, hx_inj, rfl⟩ := hη₀
  obtain ⟨y₀, hy₀_mono, hxy⟩ := exists_strictMono_empiricalProbMeasure_eq_of_injective hx_inj
  rw [hxy]
  have hσ_pos : 0 < stoContractionRate lam ε := stoContractionRate_pos hlam hε
  have hσ_lt : stoContractionRate lam ε < 1 := stoContractionRate_lt_one hlam hε
  have h1σ_ne : 1 - stoContractionRate lam ε ≠ 0 := (sub_pos.mpr hσ_lt).ne'
  induction n with
  | zero => simp
  | succ n ih =>
    have hyn : StrictMono ((finiteParticleStep T ε)^[n] y₀) :=
      strictMono_iterate_finiteParticleStep_of_deriv_pos hT_c1 hT_pos hε.1.le hε.2.le hy₀_mono n
    have hμn : (selfConsistentTransfer T ε)^[n] μ₀ ∈ acProbMeasures :=
      iterate_selfConsistentTransfer_mem_acProbMeasures hT_c1 hT_pos hε hμ₀ n
    have heq_n : (selfConsistentTransfer T ε)^[n] (empiricalProbMeasure y₀) =
        empiricalProbMeasure ((finiteParticleStep T ε)^[n] y₀) :=
      (empiricalProbMeasure_iterate_finiteParticleStep (measurable_of_c1_unitInterval hT_c1)
        ε y₀ n).symm
    have hstep := wassersteinDistI_selfConsistentTransfer_empiricalProbMeasure_le
      hT_c1 hT_pos hT_le hε hyn hμn
    rw [← heq_n, ← stoContractionRate_def] at hstep
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc
      wassersteinDistI (selfConsistentTransfer T ε ((selfConsistentTransfer T ε)^[n]
          (empiricalProbMeasure y₀)))
          (selfConsistentTransfer T ε ((selfConsistentTransfer T ε)^[n] μ₀)) ≤
          stoContractionRate lam ε *
              wassersteinDistI ((selfConsistentTransfer T ε)^[n] (empiricalProbMeasure y₀))
                ((selfConsistentTransfer T ε)^[n] μ₀) +
            lam⁻¹ * ε / (2 * N) := hstep
      _ ≤ stoContractionRate lam ε *
              ((stoContractionRate lam ε) ^ n * wassersteinDistI (empiricalProbMeasure y₀) μ₀ +
                lam⁻¹ * ε / (2 * N) *
                  ((1 - (stoContractionRate lam ε) ^ n) / (1 - stoContractionRate lam ε))) +
            lam⁻¹ * ε / (2 * N) :=
        add_le_add (mul_le_mul_of_nonneg_left ih hσ_pos.le) le_rfl
      _ = (stoContractionRate lam ε) ^ (n + 1) * wassersteinDistI (empiricalProbMeasure y₀) μ₀ +
            lam⁻¹ * ε / (2 * N) *
              ((1 - (stoContractionRate lam ε) ^ (n + 1)) / (1 - stoContractionRate lam ε)) := by
        rw [pow_succ']
        field_simp
        ring

/-- For any two sequences of probability measures on `I`, their pairwise `1`-Wasserstein distances
are bounded above by `1`. -/
theorem bddAbove_range_wassersteinDistI (f g : ℕ → ProbabilityMeasure I) :
    BddAbove (Set.range fun n : ℕ ↦ wassersteinDistI (f n) (g n)) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact wassersteinDistI_le_one (f n) (g n)⟩

/-- Uniform-in-time `1`-Wasserstein bound between the `selfConsistentTransfer` trajectory of an
empirical measure `η₀` with `N` distinct atoms and that of `μ₀ ∈ acProbMeasures`. -/
theorem ciSup_wassersteinDistI_iterate_thermodynamicLimit_le {T : I → I} {lam ε : ℝ}
    (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
    (hlam : 1 < lam)
    (hT_pos : ∀ x : I, 0 < unitIntervalDeriv T x)
    (hT_le : ∀ x : I, unitIntervalDeriv T x ≤ lam⁻¹)
    (hε : ε ∈ Set.Ioo 0 1)
    {μ₀ : ProbabilityMeasure I} (hμ₀ : μ₀ ∈ acProbMeasures)
    {N : ℕ} [NeZero N]
    {η₀ : ProbabilityMeasure I}
    (hη₀ : ∃ x : Fin N → I, Function.Injective x ∧ η₀ = empiricalProbMeasure x) :
    (⨆ n : ℕ,
        wassersteinDistI ((selfConsistentTransfer T ε)^[n] η₀)
          ((selfConsistentTransfer T ε)^[n] μ₀)) ≤
      wassersteinDistI η₀ μ₀ + lam⁻¹ * ε / (2 * N * (1 - stoContractionRate lam ε)) := by
  have hσ_pos : 0 < stoContractionRate lam ε := stoContractionRate_pos hlam hε
  have hσ_lt : stoContractionRate lam ε < 1 := stoContractionRate_lt_one hlam hε
  have h1σ_pos : 0 < 1 - stoContractionRate lam ε := sub_pos.mpr hσ_lt
  have hlam_inv_pos : 0 < lam⁻¹ := inv_pos.mpr (zero_lt_one.trans hlam)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  refine ciSup_le fun n ↦ ?_
  have hn := wassersteinDistI_iterate_thermodynamicLimit_le
    hT_c1 hlam hT_pos hT_le hε hμ₀ hη₀ n
  have hpow_le : (stoContractionRate lam ε) ^ n ≤ 1 := pow_le_one₀ hσ_pos.le hσ_lt.le
  have hpow_nn : 0 ≤ (stoContractionRate lam ε) ^ n := pow_nonneg hσ_pos.le n
  have hfirst : (stoContractionRate lam ε) ^ n * wassersteinDistI η₀ μ₀ ≤
      wassersteinDistI η₀ μ₀ :=
    mul_le_of_le_one_left (wassersteinDistI_nonneg η₀ μ₀) hpow_le
  have hfrac : (1 - (stoContractionRate lam ε) ^ n) / (1 - stoContractionRate lam ε) ≤
      1 / (1 - stoContractionRate lam ε) :=
    div_le_div_of_nonneg_right (by linarith) h1σ_pos.le
  have hcoef : 0 ≤ lam⁻¹ * ε / (2 * (N : ℝ)) :=
    div_nonneg (mul_nonneg hlam_inv_pos.le hε.1.le) (by positivity)
  have hsecond : lam⁻¹ * ε / (2 * (N : ℝ)) *
      ((1 - (stoContractionRate lam ε) ^ n) / (1 - stoContractionRate lam ε)) ≤
      lam⁻¹ * ε / (2 * (N : ℝ) * (1 - stoContractionRate lam ε)) := by
    calc
      lam⁻¹ * ε / (2 * (N : ℝ)) *
          ((1 - (stoContractionRate lam ε) ^ n) / (1 - stoContractionRate lam ε)) ≤
          lam⁻¹ * ε / (2 * (N : ℝ)) * (1 / (1 - stoContractionRate lam ε)) :=
        mul_le_mul_of_nonneg_left hfrac hcoef
      _ = lam⁻¹ * ε / (2 * (N : ℝ) * (1 - stoContractionRate lam ε)) := by
        field_simp
  exact hn.trans (add_le_add hfirst hsecond)

/-- Uniform-in-time `1`-Wasserstein convergence of the empirical `selfConsistentTransfer`
evolution to the continuum evolution starting from `μ₀ ∈ acProbMeasures` as `N → ∞`. -/
theorem tendsto_ciSup_wassersteinDistI_thermodynamicLimit {T : I → I} {lam ε : ℝ}
    (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
    (hlam : 1 < lam)
    (hT_pos : ∀ x : I, 0 < unitIntervalDeriv T x)
    (hT_le : ∀ x : I, unitIntervalDeriv T x ≤ lam⁻¹)
    (hε : ε ∈ Set.Ioo 0 1)
    {μ₀ : ProbabilityMeasure I} (hμ₀ : μ₀ ∈ acProbMeasures)
    {η₀ : ℕ → ProbabilityMeasure I}
    (hη₀ : ∀ (N : ℕ) [NeZero N],
      ∃ x : Fin N → I, Function.Injective x ∧ η₀ N = empiricalProbMeasure x)
    (hconv : Filter.Tendsto (fun N ↦ wassersteinDistI (η₀ N) μ₀) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun N ↦
        ⨆ n : ℕ,
          wassersteinDistI ((selfConsistentTransfer T ε)^[n] (η₀ N))
            ((selfConsistentTransfer T ε)^[n] μ₀))
      Filter.atTop (nhds 0) := by
  let c : ℝ := lam⁻¹ * ε / (2 * (1 - stoContractionRate lam ε))
  have hc_lim : Filter.Tendsto (fun N : ℕ ↦ c / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hup_lim : Filter.Tendsto (fun N : ℕ ↦ wassersteinDistI (η₀ N) μ₀ + c / (N : ℝ))
      Filter.atTop (nhds 0) := by
    simpa only [add_zero] using hconv.add hc_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim ?_ ?_
  · exact Filter.Eventually.of_forall fun N ↦
      (wassersteinDistI_nonneg _ _).trans (le_ciSup (bddAbove_range_wassersteinDistI _ _) 0)
  · refine Filter.eventually_atTop.2 ⟨1, fun N hN ↦ ?_⟩
    have hNe : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN⟩
    have hsup := @ciSup_wassersteinDistI_iterate_thermodynamicLimit_le T lam ε
      hT_c1 hlam hT_pos hT_le hε μ₀ hμ₀ N hNe (η₀ N) (@hη₀ N hNe)
    refine hsup.trans_eq ?_
    dsimp only [c]
    field_simp

/-- Fixed-time `1`-Wasserstein convergence of the empirical `selfConsistentTransfer` evolution to
the continuum evolution starting from `μ₀ ∈ acProbMeasures` as `N → ∞`. -/
theorem tendsto_wassersteinDistI_iterate_thermodynamicLimit {T : I → I} {lam ε : ℝ}
    (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
    (hlam : 1 < lam)
    (hT_pos : ∀ x : I, 0 < unitIntervalDeriv T x)
    (hT_le : ∀ x : I, unitIntervalDeriv T x ≤ lam⁻¹)
    (hε : ε ∈ Set.Ioo 0 1)
    {μ₀ : ProbabilityMeasure I} (hμ₀ : μ₀ ∈ acProbMeasures)
    {η₀ : ℕ → ProbabilityMeasure I}
    (hη₀ : ∀ (N : ℕ) [NeZero N],
      ∃ x : Fin N → I, Function.Injective x ∧ η₀ N = empiricalProbMeasure x)
    (hconv : Filter.Tendsto (fun N ↦ wassersteinDistI (η₀ N) μ₀) Filter.atTop (nhds 0))
    (n : ℕ) :
    Filter.Tendsto
      (fun N ↦
        wassersteinDistI ((selfConsistentTransfer T ε)^[n] (η₀ N))
          ((selfConsistentTransfer T ε)^[n] μ₀))
      Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_ciSup_wassersteinDistI_thermodynamicLimit
      hT_c1 hlam hT_pos hT_le hε hμ₀ hη₀ hconv)
    (fun _ ↦ wassersteinDistI_nonneg _ _)
    (fun N ↦ le_ciSup
      (bddAbove_range_wassersteinDistI (fun k ↦ (selfConsistentTransfer T ε)^[k] (η₀ N))
        (fun k ↦ (selfConsistentTransfer T ε)^[k] μ₀)) n)

/-- Fixed-time weak convergence of the empirical `selfConsistentTransfer` evolution to the
continuum evolution starting from `μ₀ ∈ acProbMeasures` as `N → ∞`. -/
theorem tendsto_iterate_thermodynamicLimit {T : I → I} {lam ε : ℝ}
    (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
    (hlam : 1 < lam)
    (hT_pos : ∀ x : I, 0 < unitIntervalDeriv T x)
    (hT_le : ∀ x : I, unitIntervalDeriv T x ≤ lam⁻¹)
    (hε : ε ∈ Set.Ioo 0 1)
    {μ₀ : ProbabilityMeasure I} (hμ₀ : μ₀ ∈ acProbMeasures)
    {η₀ : ℕ → ProbabilityMeasure I}
    (hη₀ : ∀ (N : ℕ) [NeZero N],
      ∃ x : Fin N → I, Function.Injective x ∧ η₀ N = empiricalProbMeasure x)
    (hconv : Filter.Tendsto (fun N ↦ wassersteinDistI (η₀ N) μ₀) Filter.atTop (nhds 0))
    (n : ℕ) :
    Filter.Tendsto
      (fun N ↦ (selfConsistentTransfer T ε)^[n] (η₀ N))
      Filter.atTop (nhds ((selfConsistentTransfer T ε)^[n] μ₀)) :=
  tendsto_iff_wassersteinDistI_tendsto_zero.mpr
    (tendsto_wassersteinDistI_iterate_thermodynamicLimit
      hT_c1 hlam hT_pos hT_le hε hμ₀ hη₀ hconv n)

/-! ### 5. Non-Vacuity of Distinct Empirical Approximations and Benchmark Instantiation -/

/-- Strictly increasing `N`-particle approximation grid for a probability measure `μ₀` on `I`,
formed by convexly mixing the quantile samples `quantileI μ₀ (i / N)` with `i / N` at weight
`(N + 1 : ℝ)⁻¹`. -/
noncomputable def distinctEmpiricalGrid (μ₀ : ProbabilityMeasure I) (N : ℕ) (i : Fin N) : I :=
  unitIntervalMix ((N : ℝ) + 1)⁻¹ (quantileI μ₀ (finiteRankPoint i)) (finiteRankPoint i)

/-- Definitional unfolding of `distinctEmpiricalGrid`. -/
theorem distinctEmpiricalGrid_def (μ₀ : ProbabilityMeasure I) (N : ℕ) (i : Fin N) :
    distinctEmpiricalGrid μ₀ N i =
      unitIntervalMix ((N : ℝ) + 1)⁻¹ (quantileI μ₀ (finiteRankPoint i)) (finiteRankPoint i) := by
  rfl

/-- Explicit `N`-particle empirical probability measure approximating `μ₀` with `N` distinct
ordered atoms for `N ≥ 1` (defaulting to `μ₀` at `N = 0`). -/
noncomputable def distinctEmpiricalApprox (μ₀ : ProbabilityMeasure I) : ℕ → ProbabilityMeasure I
  | 0 => μ₀
  | N + 1 => empiricalProbMeasure (distinctEmpiricalGrid μ₀ (N + 1))

@[simp]
theorem distinctEmpiricalApprox_zero (μ₀ : ProbabilityMeasure I) :
    distinctEmpiricalApprox μ₀ 0 = μ₀ := by
  rfl

@[simp]
theorem distinctEmpiricalApprox_succ (μ₀ : ProbabilityMeasure I) (N : ℕ) :
    distinctEmpiricalApprox μ₀ (N + 1) =
      empiricalProbMeasure (distinctEmpiricalGrid μ₀ (N + 1)) := by
  rfl

/-- For `N ≥ 1`, `distinctEmpiricalApprox μ₀ N` equals `empiricalProbMeasure` of
`distinctEmpiricalGrid μ₀ N`. -/
theorem distinctEmpiricalApprox_eq_of_neZero (μ₀ : ProbabilityMeasure I) (N : ℕ) [NeZero N] :
    distinctEmpiricalApprox μ₀ N = empiricalProbMeasure (distinctEmpiricalGrid μ₀ N) := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ _ => rfl

/-- For `N ≥ 1`, the particle configuration `distinctEmpiricalGrid μ₀ N` is strictly increasing. -/
theorem strictMono_distinctEmpiricalGrid (μ₀ : ProbabilityMeasure I) (N : ℕ) [NeZero N] :
    StrictMono (distinctEmpiricalGrid μ₀ N) := by
  intro i j hij
  have hδ0 : (0 : ℝ) < ((N : ℝ) + 1)⁻¹ := inv_pos.2 (by positivity)
  have hδ1 : ((N : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N])
  have hq : quantileI μ₀ (finiteRankPoint i) ≤ quantileI μ₀ (finiteRankPoint j) :=
    monotone_quantileI μ₀ (strictMono_finiteRankPoint N hij).le
  rw [distinctEmpiricalGrid_def, distinctEmpiricalGrid_def]
  calc
    unitIntervalMix ((N : ℝ) + 1)⁻¹ (quantileI μ₀ (finiteRankPoint i)) (finiteRankPoint i) ≤
        unitIntervalMix ((N : ℝ) + 1)⁻¹ (quantileI μ₀ (finiteRankPoint j)) (finiteRankPoint i) :=
      monotone_unitIntervalMix_left hδ1 _ hq
    _ < unitIntervalMix ((N : ℝ) + 1)⁻¹ (quantileI μ₀ (finiteRankPoint j)) (finiteRankPoint j) :=
      strictMono_unitIntervalMix_right hδ0 hδ1 _ (strictMono_finiteRankPoint N hij)

/-- Explicit `O(N⁻¹)` bound `d_W(distinctEmpiricalApprox μ₀ N, μ₀) ≤ N⁻¹ + (N + 1)⁻¹` for
`N ≥ 1`. -/
theorem wassersteinDistI_distinctEmpiricalApprox_le (μ₀ : ProbabilityMeasure I) (N : ℕ)
    [NeZero N] :
    wassersteinDistI (distinctEmpiricalApprox μ₀ N) μ₀ ≤
      (N : ℝ)⁻¹ + ((N : ℝ) + 1)⁻¹ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hδ0 : (0 : ℝ) < ((N : ℝ) + 1)⁻¹ := inv_pos.2 (by positivity)
  have hδ1 : ((N : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N])
  have h1δ_nn : 0 ≤ 1 - ((N : ℝ) + 1)⁻¹ := sub_nonneg.2 hδ1
  have h1δ_le : 1 - ((N : ℝ) + 1)⁻¹ ≤ 1 := sub_le_self 1 hδ0.le
  let F : ℕ → ℝ := fun k ↦ (quantileI μ₀ (Set.projIcc 0 1 zero_le_one ((k : ℝ) / N)) : ℝ)
  have hpiece : ∀ i : Fin N,
      (∫ u in ((i : ℝ) / N)..(((i : ℝ) + 1) / N),
        |(distinctEmpiricalGrid μ₀ N i : ℝ) -
          (quantileI μ₀ (Set.projIcc 0 1 zero_le_one u) : ℝ)|) ≤
        (N : ℝ)⁻¹ * (F (i.1 + 1) - F i.1 + ((N : ℝ) + 1)⁻¹) := fun i ↦ by
    have hle : (i : ℝ) / N ≤ ((i : ℝ) + 1) / N :=
      div_le_div_of_nonneg_right (by linarith) hN_pos.le
    let g : ℝ → ℝ := fun u ↦
      |(distinctEmpiricalGrid μ₀ N i : ℝ) - (quantileI μ₀ (Set.projIcc 0 1 zero_le_one u) : ℝ)|
    have hg_int : IntervalIntegrable g volume ((i : ℝ) / N) (((i : ℝ) + 1) / N) :=
      intervalIntegrable_abs_sub_projIcc_quantileI (distinctEmpiricalGrid μ₀ N i) μ₀ _ _
    have hconst_int : IntervalIntegrable
        (fun _ : ℝ ↦ F (i.1 + 1) - F i.1 + ((N : ℝ) + 1)⁻¹)
        volume ((i : ℝ) / N) (((i : ℝ) + 1) / N) :=
      intervalIntegrable_const
    have hmono_int :
        (∫ u in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), g u) ≤
          ∫ _ in ((i : ℝ) / N)..(((i : ℝ) + 1) / N),
            (F (i.1 + 1) - F i.1 + ((N : ℝ) + 1)⁻¹) := by
      refine intervalIntegral.integral_mono_on hle hg_int hconst_int fun u hu ↦ ?_
      dsimp only [g]
      have hlo_mem : ((i : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 := by
        simpa [coe_finiteRankPoint] using (finiteRankPoint i).2
      have hhi_mem : (((i.1 + 1 : ℕ) : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le, ?_⟩
        rw [div_le_one hN_pos]
        exact_mod_cast Nat.succ_le_of_lt i.2
      have hlo_proj : Set.projIcc 0 1 zero_le_one ((i : ℝ) / N) = finiteRankPoint i := by
        apply Subtype.ext
        rw [congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hlo_mem), coe_finiteRankPoint]
      have hlo_le : finiteRankPoint i ≤ Set.projIcc 0 1 zero_le_one u := by
        rw [← hlo_proj]
        exact Set.monotone_projIcc zero_le_one hu.1
      have hhi_le : Set.projIcc 0 1 zero_le_one u ≤
          Set.projIcc 0 1 zero_le_one (((i.1 + 1 : ℕ) : ℝ) / N) := by
        refine Set.monotone_projIcc zero_le_one ?_
        simpa [Nat.cast_add, Nat.cast_one] using hu.2
      have hq_lo : (quantileI μ₀ (finiteRankPoint i) : ℝ) ≤
          (quantileI μ₀ (Set.projIcc 0 1 zero_le_one u) : ℝ) :=
        monotone_quantileI μ₀ hlo_le
      have hq_hi : (quantileI μ₀ (Set.projIcc 0 1 zero_le_one u) : ℝ) ≤ F (i.1 + 1) :=
        monotone_quantileI μ₀ hhi_le
      have hFi : F i.1 = (quantileI μ₀ (finiteRankPoint i) : ℝ) := by
        dsimp only [F]
        rw [hlo_proj]
      rw [distinctEmpiricalGrid_def, coe_unitIntervalMix hδ0.le hδ1, coe_finiteRankPoint]
      have hring : (1 - ((N : ℝ) + 1)⁻¹) * (quantileI μ₀ (finiteRankPoint i) : ℝ) +
          ((N : ℝ) + 1)⁻¹ * ((i : ℝ) / N) -
          (quantileI μ₀ (Set.projIcc 0 1 zero_le_one u) : ℝ) =
          (1 - ((N : ℝ) + 1)⁻¹) *
            ((quantileI μ₀ (finiteRankPoint i) : ℝ) -
              (quantileI μ₀ (Set.projIcc 0 1 zero_le_one u) : ℝ)) +
            ((N : ℝ) + 1)⁻¹ *
              ((i : ℝ) / N - (quantileI μ₀ (Set.projIcc 0 1 zero_le_one u) : ℝ)) := by ring
      rw [hring]
      have hdiff_q : |(quantileI μ₀ (finiteRankPoint i) : ℝ) -
            (quantileI μ₀ (Set.projIcc 0 1 zero_le_one u) : ℝ)| ≤ F (i.1 + 1) - F i.1 := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hq_lo), hFi]
        linarith
      have hdiff_r : |(i : ℝ) / N - (quantileI μ₀ (Set.projIcc 0 1 zero_le_one u) : ℝ)| ≤ 1 := by
        have hq_mem : (quantileI μ₀ (Set.projIcc 0 1 zero_le_one u) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
          (quantileI _ _).2
        rw [abs_le]
        exact ⟨by linarith [hlo_mem.1, hq_mem.2], by linarith [hlo_mem.2, hq_mem.1]⟩
      calc
        |(1 - ((N : ℝ) + 1)⁻¹) *
            ((quantileI μ₀ (finiteRankPoint i) : ℝ) -
              (quantileI μ₀ (Set.projIcc 0 1 zero_le_one u) : ℝ)) +
            ((N : ℝ) + 1)⁻¹ *
              ((i : ℝ) / N - (quantileI μ₀ (Set.projIcc 0 1 zero_le_one u) : ℝ))| ≤
            |(1 - ((N : ℝ) + 1)⁻¹) *
              ((quantileI μ₀ (finiteRankPoint i) : ℝ) -
                (quantileI μ₀ (Set.projIcc 0 1 zero_le_one u) : ℝ))| +
              |((N : ℝ) + 1)⁻¹ *
                ((i : ℝ) / N - (quantileI μ₀ (Set.projIcc 0 1 zero_le_one u) : ℝ))| :=
          abs_add_le _ _
        _ = (1 - ((N : ℝ) + 1)⁻¹) *
              |(quantileI μ₀ (finiteRankPoint i) : ℝ) -
                (quantileI μ₀ (Set.projIcc 0 1 zero_le_one u) : ℝ)| +
              ((N : ℝ) + 1)⁻¹ *
                |(i : ℝ) / N - (quantileI μ₀ (Set.projIcc 0 1 zero_le_one u) : ℝ)| := by
          rw [abs_mul, abs_of_nonneg h1δ_nn, abs_mul, abs_of_pos hδ0]
        _ ≤ 1 * (F (i.1 + 1) - F i.1) + ((N : ℝ) + 1)⁻¹ * 1 :=
          add_le_add
            (mul_le_mul h1δ_le hdiff_q (abs_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hdiff_r hδ0.le)
        _ = F (i.1 + 1) - F i.1 + ((N : ℝ) + 1)⁻¹ := by ring
    refine hmono_int.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlen : ((i : ℝ) + 1) / N - (i : ℝ) / N = (N : ℝ)⁻¹ := by
      field_simp
      ring
    rw [hlen]
  rw [distinctEmpiricalApprox_eq_of_neZero,
    wassersteinDistI_empiricalProbMeasure_left_of_monotone
      (strictMono_distinctEmpiricalGrid μ₀ N).monotone μ₀]
  calc
    (∑ i : Fin N, ∫ u in ((i : ℝ) / N)..(((i : ℝ) + 1) / N),
        |(distinctEmpiricalGrid μ₀ N i : ℝ) -
          (quantileI μ₀ (Set.projIcc 0 1 zero_le_one u) : ℝ)|) ≤
        ∑ i : Fin N, (N : ℝ)⁻¹ * (F (i.1 + 1) - F i.1 + ((N : ℝ) + 1)⁻¹) :=
      Finset.sum_le_sum fun i _ ↦ hpiece i
    _ = (N : ℝ)⁻¹ * (∑ i : Fin N, (F (i.1 + 1) - F i.1)) +
          ∑ _ : Fin N, (N : ℝ)⁻¹ * ((N : ℝ) + 1)⁻¹ := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (N : ℝ)⁻¹ * (F N - F 0) + ((N : ℝ) + 1)⁻¹ := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ F (k + 1) - F k),
        Finset.sum_range_sub F N, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      congr 1
      field_simp
    _ ≤ (N : ℝ)⁻¹ * 1 + ((N : ℝ) + 1)⁻¹ := by
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hN_pos.le)) le_rfl
      have h0 : 0 ≤ F 0 := (quantileI _ _).2.1
      have hN : F N ≤ 1 := (quantileI _ _).2.2
      linarith
    _ = (N : ℝ)⁻¹ + ((N : ℝ) + 1)⁻¹ := by ring

/-- For every probability measure `μ₀` on `I`, `distinctEmpiricalApprox μ₀ N` converges to `μ₀`
in `wassersteinDistI` as `N → ∞`. -/
theorem tendsto_wassersteinDistI_distinctEmpiricalApprox (μ₀ : ProbabilityMeasure I) :
    Filter.Tendsto (fun N ↦ wassersteinDistI (distinctEmpiricalApprox μ₀ N) μ₀)
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsum : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ + ((N : ℝ) + 1)⁻¹)
      Filter.atTop (nhds 0) := by
    simpa only [add_zero] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Filter.Eventually.of_forall fun _ ↦ wassersteinDistI_nonneg _ _) ?_
  refine Filter.eventually_atTop.2 ⟨1, fun N hN ↦ ?_⟩
  have hNe : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN⟩
  exact @wassersteinDistI_distinctEmpiricalApprox_le μ₀ N hNe

/-- Every probability measure `μ₀` on `I` admits a sequence of empirical probability measures with
`N` distinct atoms converging to `μ₀` in `wassersteinDistI`. -/
theorem exists_distinct_empiricalProbMeasure_tendsto (μ₀ : ProbabilityMeasure I) :
    ∃ η₀ : ℕ → ProbabilityMeasure I,
      (∀ (N : ℕ) [NeZero N],
        ∃ x : Fin N → I, Function.Injective x ∧ η₀ N = empiricalProbMeasure x) ∧
      Filter.Tendsto (fun N ↦ wassersteinDistI (η₀ N) μ₀) Filter.atTop (nhds 0) :=
  ⟨distinctEmpiricalApprox μ₀,
    fun N _ ↦ ⟨distinctEmpiricalGrid μ₀ N,
      (strictMono_distinctEmpiricalGrid μ₀ N).injective,
      distinctEmpiricalApprox_eq_of_neZero μ₀ N⟩,
    tendsto_wassersteinDistI_distinctEmpiricalApprox μ₀⟩

/-- Continuous linear probability density `ψ(x) = 2 * x` on `I`. -/
noncomputable def linearDensity : C(I, ℝ) :=
  ⟨fun x : I ↦ 2 * (x : ℝ), by fun_prop⟩

/-- Definitional evaluation of `linearDensity`. -/
@[simp, grind =]
theorem linearDensity_apply (x : I) : linearDensity x = 2 * (x : ℝ) := by
  rfl

/-- Nonnegativity of `linearDensity` on `I`. -/
theorem linearDensity_nonneg (x : I) : 0 ≤ linearDensity x := by
  rw [linearDensity_apply]
  linarith [x.2.1]

/-- Unit Lebesgue integral of `linearDensity` on `I`. -/
theorem integral_linearDensity :
    ∫ x : I, linearDensity x ∂(volume : Measure I) = 1 := by
  have hint : ∫ x : I, linearDensity x ∂(volume : Measure I) = ∫ r in (0 : ℝ)..1, 2 * r := by
    rw [intervalIntegral.integral_of_le zero_le_one,
    restrict_Ioc_eq_restrict_Icc,
      ← unitInterval.measurePreserving_coe.map_eq,
      integral_map measurable_subtype_coe.aemeasurable
        (by fun_prop : Continuous fun r : ℝ ↦ 2 * r).aestronglyMeasurable]
    rfl
  rw [hint, intervalIntegral.integral_const_mul, intervalIntegral_id_eq]
  norm_num

/-- Concrete non-uniform absolutely continuous probability measure `2 * x dx` on `I`. -/
noncomputable def linearDensityProb : ProbabilityMeasure I :=
  densityProbMeasure linearDensity linearDensity_nonneg integral_linearDensity

/-- Definitional unfolding of `linearDensityProb`. -/
theorem linearDensityProb_def :
    linearDensityProb =
      densityProbMeasure linearDensity linearDensity_nonneg integral_linearDensity := by
  rfl

/-- `linearDensityProb` belongs to `acProbMeasures`. -/
theorem linearDensityProb_mem_acProbMeasures : linearDensityProb ∈ acProbMeasures :=
  densityProbMeasure_mem_acProbMeasures _ _ _

/-- `linearDensityProb` differs from the uniform probability measure `unitLebesgue`. -/
theorem linearDensityProb_ne_unitLebesgue : linearDensityProb ≠ unitLebesgue := by
  intro heq
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have h1 : leftCdfI linearDensityProb half = 1 / 4 := by
    rw [linearDensityProb_def, leftCdfI_densityProbMeasure]
    have hcongr : ∫ z in (0 : ℝ)..(half : ℝ), linearDensity (Set.projIcc 0 1 zero_le_one z) =
        ∫ z in (0 : ℝ)..(1 / 2 : ℝ), 2 * z := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ (half : ℝ))] at hz
      have hzI : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz.1, hz.2.trans half.2.2⟩
      rw [linearDensity_apply, congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hzI)]
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral_id_eq]
    norm_num
  have h2 : leftCdfI unitLebesgue half = 1 / 2 :=
    leftCdfI_unitLebesgue half
  rw [heq, h2] at h1
  norm_num at h1

/-- Joint intended-domain benchmark instantiating `quadContraction` (`T(x) = x/3 + x^2/6`,
`lam = 3/2`, `minDerivI = 1/3`), `ε = 1/2`, `linearDensityProb`, explicit distinct-atom
empirical approximations `distinctEmpiricalApprox linearDensityProb`, two-sided `O(N⁻¹)`
equilibrium bounds `[1 / (12 * N), 1 / (4 * N)]`, quantitative finite-time bounds, and
uniform-in-time thermodynamic convergence. -/
theorem thermodynamicLimit_quadContraction_linearDensityProb :
    stoContractionRate (3 / 2) (1 / 2) = 1 / 3 ∧
      linearDensityProb ∈ acProbMeasures ∧
      linearDensityProb ≠ unitLebesgue ∧
      (∀ (N : ℕ) [NeZero N],
        selfConsistentTransfer quadContraction (1 / 2)
            (finiteEmpiricalEquilibrium quadContraction (1 / 2) N) =
          finiteEmpiricalEquilibrium quadContraction (1 / 2) N) ∧
      (∀ (N : ℕ) [NeZero N],
        wassersteinDistI (finiteEmpiricalEquilibrium quadContraction (1 / 2) N)
            (physicalMeasure quadContraction (1 / 2)) ∈
          Set.Icc (1 / (12 * (N : ℝ))) (1 / (4 * (N : ℝ)))) ∧
      (∀ (N : ℕ) [NeZero N],
        ∃ x : Fin N → I, Function.Injective x ∧
          distinctEmpiricalApprox linearDensityProb N = empiricalProbMeasure x) ∧
      Filter.Tendsto
        (fun N ↦ wassersteinDistI (distinctEmpiricalApprox linearDensityProb N) linearDensityProb)
        Filter.atTop (nhds 0) ∧
      (∀ (N : ℕ) [NeZero N] (n : ℕ),
        wassersteinDistI
            ((selfConsistentTransfer quadContraction (1 / 2))^[n]
              (distinctEmpiricalApprox linearDensityProb N))
            ((selfConsistentTransfer quadContraction (1 / 2))^[n] linearDensityProb) ≤
          (1 / 3 : ℝ) ^ n *
              wassersteinDistI (distinctEmpiricalApprox linearDensityProb N) linearDensityProb +
            (1 / 3 : ℝ) / (2 * N) * ((1 - (1 / 3 : ℝ) ^ n) / (1 - 1 / 3))) ∧
      Filter.Tendsto
        (fun N ↦
          ⨆ n : ℕ,
            wassersteinDistI
              ((selfConsistentTransfer quadContraction (1 / 2))^[n]
                (distinctEmpiricalApprox linearDensityProb N))
              ((selfConsistentTransfer quadContraction (1 / 2))^[n] linearDensityProb))
        Filter.atTop (nhds 0) ∧
      (∀ n : ℕ,
        Filter.Tendsto
          (fun N ↦
            (selfConsistentTransfer quadContraction (1 / 2))^[n]
              (distinctEmpiricalApprox linearDensityProb N))
          Filter.atTop
          (nhds ((selfConsistentTransfer quadContraction (1 / 2))^[n] linearDensityProb))) := by
  have hlam : (1 : ℝ) < 3 / 2 := by norm_num
  have hε : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hrate : stoContractionRate (3 / 2) (1 / 2) = 1 / 3 := by
    rw [stoContractionRate_def]
    norm_num
  have hM : equilibriumLipConst (3 / 2) (1 / 2) = 1 / 2 := by
    rw [equilibriumLipConst_def]
    norm_num
  have hη₀ : ∀ (N : ℕ) [NeZero N],
      ∃ x : Fin N → I, Function.Injective x ∧
        distinctEmpiricalApprox linearDensityProb N = empiricalProbMeasure x :=
    fun N _ ↦ ⟨distinctEmpiricalGrid linearDensityProb N,
      (strictMono_distinctEmpiricalGrid linearDensityProb N).injective,
      distinctEmpiricalApprox_eq_of_neZero linearDensityProb N⟩
  have hconv : Filter.Tendsto
      (fun N ↦ wassersteinDistI (distinctEmpiricalApprox linearDensityProb N) linearDensityProb)
      Filter.atTop (nhds 0) :=
    tendsto_wassersteinDistI_distinctEmpiricalApprox linearDensityProb
  refine ⟨hrate, linearDensityProb_mem_acProbMeasures, linearDensityProb_ne_unitLebesgue, ?_, ?_,
    hη₀, hconv, ?_, ?_, ?_⟩
  · intro N _
    exact selfConsistentTransfer_finiteEmpiricalEquilibrium contDiffOn_quadContraction hlam
      unitIntervalDeriv_quadContraction_pos unitIntervalDeriv_quadContraction_le hε N
  · intro N hNe
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    have hmem := wassersteinDistI_finiteEmpiricalEquilibrium_mem_Icc contDiffOn_quadContraction
      hlam unitIntervalDeriv_quadContraction_pos unitIntervalDeriv_quadContraction_le hε N
    rw [minDerivI_quadContraction, hM] at hmem
    refine ⟨(le_of_eq ?_).trans hmem.1, hmem.2.trans (le_of_eq ?_)⟩
    · field_simp
      norm_num
    · field_simp
      norm_num
  · intro N hNe n
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    have hq := wassersteinDistI_iterate_thermodynamicLimit_le contDiffOn_quadContraction hlam
      unitIntervalDeriv_quadContraction_pos unitIntervalDeriv_quadContraction_le hε
      linearDensityProb_mem_acProbMeasures (hη₀ N) n
    rw [hrate] at hq
    refine hq.trans_eq ?_
    field_simp
  · exact tendsto_ciSup_wassersteinDistI_thermodynamicLimit contDiffOn_quadContraction hlam
      unitIntervalDeriv_quadContraction_pos unitIntervalDeriv_quadContraction_le hε
      linearDensityProb_mem_acProbMeasures hη₀ hconv
  · intro n
    exact tendsto_iterate_thermodynamicLimit contDiffOn_quadContraction hlam
      unitIntervalDeriv_quadContraction_pos unitIntervalDeriv_quadContraction_le hε
      linearDensityProb_mem_acProbMeasures hη₀ hconv n

end Papers.arxiv_2609_28664
