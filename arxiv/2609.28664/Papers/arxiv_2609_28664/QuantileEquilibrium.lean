module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roberto Castorrini, Stefano Galatolo, and Matteo Tanzi, "Repulsive Mean-Field Couplings and
Self-Consistent Transfer Operators", arXiv:2609.28664 (v1), https://arxiv.org/abs/2609.28664.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2609_28664.ContractionCalculus
public import Papers.arxiv_2609_28664.WassersteinQuantile

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Physical Quantile Equilibrium and Finite-Particle Equilibrium Approximation

This module constructs the continuum physical equilibrium measure
$\mu^\varepsilon = (Q^\varepsilon)_* m$ on the compact unit interval $I = [0, 1]$ from the quantile
fixed point $Q^\varepsilon$, establishes its quantile identity, cumulative distribution Lipschitz
regularity, and Lebesgue absolute continuity, and analyzes the associated $N$-particle repulsive
dynamical system and its equilibrium approximation (`arXiv:2609.28664v1`).

Given a $C^1$ self-map $T : I \to I$ whose derivative satisfies $0 < T'(x) \le \lambda^{-1}$ for
$\lambda > 1$ and a coupling parameter $\varepsilon \in (0, 1)$, we prove:
- the pushforward probability measure $\mu^\varepsilon = (Q^\varepsilon)_* m$ has quantile function
  $Q^\varepsilon$, cumulative distribution function satisfying
  $F_{\mu^\varepsilon}(y) - F_{\mu^\varepsilon}(x) \le (\tau\varepsilon)^{-1}(y - x)$ where
  $\tau = \min_{x \in I} T'(x) > 0$, and belongs to `acProbMeasures` ($\mu^\varepsilon \ll m$);
- the finite-$N$ rank-coupled dynamics
  $x_i^{(n+1)} = T((1 - \varepsilon)x_i^{(n)} + (\varepsilon / N)\#\{j : x_j^{(n)} < x_i^{(n)}\})$
  preserves strict particle ordering, admits the quantile-sampled configuration
  $x_i^{\varepsilon, N} = Q^\varepsilon(i / N)$ as its unique fixed point in the strictly ordered
  sector, and contracts exponentially toward $x^{\varepsilon, N}$ at rate
  $\sigma_\varepsilon = \lambda^{-1}(1 - \varepsilon) < 1$ in both the $\ell^\infty$ coordinate
  distance and the empirical `1`-Wasserstein distance;
- the empirical equilibrium measure $\mu^{\varepsilon, N} = \frac{1}{N}\sum_{i=0}^{N-1}
  \delta_{x_i^{\varepsilon, N}}$ approximates $\mu^\varepsilon$ at the sharp $O(N^{-1})$ rate
  $\frac{\tau\varepsilon}{2N} \le d_W(\mu^{\varepsilon, N}, \mu^\varepsilon) \le
  \frac{M_\varepsilon}{2N}$, implying convergence in `1`-Wasserstein distance and weak convergence
  as $N \to \infty$.

## Main declarations

- `Papers.arxiv_2609_28664.physicalMeasure`, `Papers.arxiv_2609_28664.physicalMeasure_def`,
  `Papers.arxiv_2609_28664.coe_physicalMeasure`,
  `Papers.arxiv_2609_28664.quantileI_physicalMeasure`,
  `Papers.arxiv_2609_28664.eq_physicalMeasure_of_quantileI_eq`,
  `Papers.arxiv_2609_28664.cdfI_physicalMeasure_physicalQuantile`,
  `Papers.arxiv_2609_28664.cdfI_physicalMeasure_eq_zero_of_lt`,
  `Papers.arxiv_2609_28664.cdfI_physicalMeasure_eq_one_of_le`,
  `Papers.arxiv_2609_28664.cdfI_physicalMeasure_sub_le`,
  `Papers.arxiv_2609_28664.lipschitzWith_cdfI_physicalMeasure`,
  `Papers.arxiv_2609_28664.antilipschitzWith_physicalQuantile`,
  `Papers.arxiv_2609_28664.physicalMeasure_mem_acProbMeasures`,
  `Papers.arxiv_2609_28664.nullSingletonClass_physicalMeasure`: continuum physical equilibrium
  measure
  $\mu^\varepsilon$, its quantile and cumulative distribution formulas, Lipschitz CDF regularity,
  and Lebesgue absolute continuity.
- `Papers.arxiv_2609_28664.card_filter_lt_div_mem_Icc`,
  `Papers.arxiv_2609_28664.finiteParticleStep`,
  `Papers.arxiv_2609_28664.finiteParticleStep_def`,
  `Papers.arxiv_2609_28664.finiteParticleStep_eq_leftCdfI`,
  `Papers.arxiv_2609_28664.finiteRankPoint_mem`, `Papers.arxiv_2609_28664.finiteRankPoint`,
  `Papers.arxiv_2609_28664.finiteRankPoint_def`, `Papers.arxiv_2609_28664.coe_finiteRankPoint`,
  `Papers.arxiv_2609_28664.strictMono_finiteRankPoint`,
  `Papers.arxiv_2609_28664.finiteParticleStep_apply_of_strictMono`: finite-particle rank-coupled
  dynamics and
  strictly ordered rank reduction.
- `Papers.arxiv_2609_28664.finiteParticleEquilibrium`,
  `Papers.arxiv_2609_28664.finiteParticleEquilibrium_def`,
  `Papers.arxiv_2609_28664.finiteEmpiricalEquilibrium`,
  `Papers.arxiv_2609_28664.finiteEmpiricalEquilibrium_def`,
  `Papers.arxiv_2609_28664.strictMono_finiteParticleEquilibrium`,
  `Papers.arxiv_2609_28664.leftCdfI_finiteEmpiricalEquilibrium_apply`,
  `Papers.arxiv_2609_28664.finiteParticleStep_finiteParticleEquilibrium`,
  `Papers.arxiv_2609_28664.map_coupling_finiteEmpiricalEquilibrium`: quantile-discretized
  finite-$N$
  equilibrium configuration and empirical equilibrium invariance.
- `Papers.arxiv_2609_28664.strictMono_finiteParticleStep`,
  `Papers.arxiv_2609_28664.strictMono_iterate_finiteParticleStep`,
  `Papers.arxiv_2609_28664.strictMono_finiteParticleStep_of_deriv_pos`,
  `Papers.arxiv_2609_28664.strictMono_iterate_finiteParticleStep_of_deriv_pos`,
  `Papers.arxiv_2609_28664.abs_finiteParticleStep_sub_le`,
  `Papers.arxiv_2609_28664.abs_iterate_finiteParticleStep_sub_equilibrium_le`,
  `Papers.arxiv_2609_28664.sup_abs_iterate_finiteParticleStep_sub_equilibrium_le`,
  `Papers.arxiv_2609_28664.exists_unique_strictMono_finiteParticle_fixedPoint`,
  `Papers.arxiv_2609_28664.wassersteinDistI_empiricalProbMeasure_iterate_finiteParticleStep_le`:
  order
  preservation, exponential contraction, uniqueness in the strictly ordered sector, and empirical
  Wasserstein attraction.
- `Papers.arxiv_2609_28664.minDerivI_div_two_mul_le_wassersteinDistI_finiteEmpiricalEquilibrium`,
  `wassersteinDistI_finiteEmpiricalEquilibrium_le_equilibriumLipConst_div_two_mul`,
  `Papers.arxiv_2609_28664.wassersteinDistI_finiteEmpiricalEquilibrium_mem_Icc`,
  `Papers.arxiv_2609_28664.tendsto_wassersteinDistI_finiteEmpiricalEquilibrium`,
  `Papers.arxiv_2609_28664.tendsto_finiteEmpiricalEquilibrium`: sharp two-sided $O(N^{-1})$
  Wasserstein
  equilibrium approximation bounds and convergence as $N \to \infty$.

## Source correspondence

Corresponds to `selfrep8.tex` (`arXiv:2609.28664v1`):
- Section 3.4 (`\label{lem:quantile-fixed-point}`, lines 686--715): pushforward construction
  $\mu^\varepsilon = (Q^\varepsilon)_* m$, quantile recovery $Q_{\mu^\varepsilon} = Q^\varepsilon$,
  CDF Lipschitz bound $F_{\mu^\varepsilon}(y) - F_{\mu^\varepsilon}(x) \le
  (\tau\varepsilon)^{-1}(y - x)$, and absolute continuity $\mu^\varepsilon \in AC(I)$.
- Section 4.1 (`\label{prop:finiteN-equilibrium}`, lines 1057--1125): finite-particle dynamics,
  equally spaced quantile configuration $x_i^{\varepsilon, N} = Q^\varepsilon(i / N)$, empirical
  equilibrium measure $\mu^{\varepsilon, N}$, and fixed-point invariance.
- Section 4.1 (`\label{prop:finiteN-attraction}`, lines 1128--1215): preservation of strict
  ordering, coordinatewise and $\ell^\infty$ exponential contraction at rate $\sigma_\varepsilon$,
  uniqueness among strictly ordered configurations, and empirical $1$-Wasserstein contraction.
- Section 4.1 (`\label{thm:fixedpoint-approx}`, lines 1219--1321): two-sided $O(N^{-1})$
  Wasserstein approximation $\frac{\tau\varepsilon}{2N} \le d_W(\mu^{\varepsilon, N},
  \mu^\varepsilon) \le \frac{M_\varepsilon}{2N}$ and convergence as $N \to \infty$.
-/

public section

namespace Papers.arxiv_2609_28664

open Filter MeasureTheory ProbabilityTheory Set
open scoped unitInterval ENNReal NNReal Topology

/-! ### 1. Physical Equilibrium Measure from the Quantile Fixed Point -/

/-- Physical equilibrium probability measure `μ^ε = (Q^ε)_* m` on `I = [0, 1]`, defined as the
pushforward of `unitLebesgue` along `physicalQuantile T ε`. -/
noncomputable def physicalMeasure (T : I → I) (ε : ℝ) : ProbabilityMeasure I :=
  unitLebesgue.map (physicalQuantile T ε)

/-- Definitional unfolding of `physicalMeasure`. -/
theorem physicalMeasure_def (T : I → I) (ε : ℝ) :
    physicalMeasure T ε = unitLebesgue.map (physicalQuantile T ε) := by
  rfl

/-- Underlying `Measure I` of `physicalMeasure T ε` as the pushforward of Lebesgue measure on `I`
along `physicalQuantile T ε`. -/
@[simp, grind =]
theorem coe_physicalMeasure (T : I → I) (ε : ℝ) :
    (physicalMeasure T ε : Measure I) = (volume : Measure I).map (physicalQuantile T ε) := by
  rw [physicalMeasure_def, ProbabilityMeasure.toMeasure_map, coe_unitLebesgue]

/-- Any probability measure on `I` whose quantile function equals `physicalQuantile T ε` coincides
with `physicalMeasure T ε`. -/
theorem eq_physicalMeasure_of_quantileI_eq {T : I → I} {ε : ℝ} {μ : ProbabilityMeasure I}
    (hμ : quantileI μ = physicalQuantile T ε) :
    μ = physicalMeasure T ε := by
  rw [physicalMeasure_def, ← hμ, map_quantileI_unitLebesgue]

private lemma volume_unitInterval_eq_hausdorffMeasure (s : Set I) :
    (volume : Measure I) s = μH[1] s := by
  rw [unitInterval.volume_apply, ← hausdorffMeasure_real,
    isometry_subtype_coe.hausdorffMeasure_image (Or.inl zero_le_one)]

private lemma Iic_sdiff_Iic_eq_Ioc {α : Type*} [LinearOrder α] (a b : α) :
    Set.Iic b \ Set.Iic a = Set.Ioc a b := by
  ext z
  simp [Set.mem_Ioc]

private lemma volume_real_Icc_unitInterval {a b : I} (hab : a ≤ b) :
    (volume : Measure I).real (Set.Icc a b) = (b : ℝ) - (a : ℝ) := by
  have hae : (Set.Icc a b : Set I) =ᵐ[(volume : Measure I)] Set.Ioc a b :=
    Ioc_ae_eq_Icc.symm
  rw [measureReal_congr hae, ← Iic_sdiff_Iic_eq_Ioc,
    measureReal_sdiff (Set.Iic_subset_Iic.2 hab) measurableSet_Iic]
  have hb : (volume : Measure I).real (Set.Iic b) = (b : ℝ) := by
    rw [← coe_unitLebesgue, ← cdfI_def, cdfI_unitLebesgue]
  have ha : (volume : Measure I).real (Set.Iic a) = (a : ℝ) := by
    rw [← coe_unitLebesgue, ← cdfI_def, cdfI_unitLebesgue]
  rw [hb, ha]

section PhysicalMeasureRegularity

variable {T : I → I} {lam ε : ℝ}
  (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
  (hlam : 1 < lam)
  (hT_pos : ∀ x : I, 0 < unitIntervalDeriv T x)
  (hT_le : ∀ x : I, unitIntervalDeriv T x ≤ lam⁻¹)
  (hε : ε ∈ Set.Ioo 0 1)

include hT_c1 hlam hT_pos hT_le hε in
/-- The quantile function of `physicalMeasure T ε` equals `physicalQuantile T ε` at every level
`u ∈ I`. -/
theorem quantileI_physicalMeasure (u : I) :
    quantileI (physicalMeasure T ε) u = physicalQuantile T ε u := by
  rw [physicalMeasure_def,
    quantileI_map_of_monotone_of_continuous
      (strictMono_physicalQuantile hT_c1 hlam hT_pos hT_le hε).monotone
      (continuous_physicalQuantile hT_c1 hlam hT_pos hT_le hε),
    quantileI_unitLebesgue]

include hT_c1 hlam hT_pos hT_le hε in
/-- Evaluating `cdfI (physicalMeasure T ε)` at `physicalQuantile T ε u` recovers `(u : ℝ)`. -/
theorem cdfI_physicalMeasure_physicalQuantile (u : I) :
    cdfI (physicalMeasure T ε) (physicalQuantile T ε u) = (u : ℝ) := by
  have hQ_meas := measurable_physicalQuantile hT_c1 hlam hT_pos hT_le hε
  have hQ_mono := strictMono_physicalQuantile hT_c1 hlam hT_pos hT_le hε
  rw [cdfI_def, coe_physicalMeasure, map_measureReal_apply hQ_meas measurableSet_Iic]
  have hpre : physicalQuantile T ε ⁻¹' Set.Iic (physicalQuantile T ε u) = Set.Iic u := by
    ext v
    exact hQ_mono.le_iff_le
  rw [hpre, ← coe_unitLebesgue, ← cdfI_def, cdfI_unitLebesgue]

include hT_c1 hlam hT_pos hT_le hε in
/-- Below the left endpoint `physicalQuantile T ε 0` of the image of `physicalQuantile T ε`,
the cumulative distribution function of `physicalMeasure T ε` vanishes. -/
theorem cdfI_physicalMeasure_eq_zero_of_lt {y : I} (hy : y < physicalQuantile T ε 0) :
    cdfI (physicalMeasure T ε) y = 0 := by
  have hQ_meas := measurable_physicalQuantile hT_c1 hlam hT_pos hT_le hε
  have hQ_mono := (strictMono_physicalQuantile hT_c1 hlam hT_pos hT_le hε).monotone
  rw [cdfI_def, coe_physicalMeasure, map_measureReal_apply hQ_meas measurableSet_Iic]
  have hpre : physicalQuantile T ε ⁻¹' Set.Iic y = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun u hu ↦ ?_
    exact (not_le_of_gt hy) ((hQ_mono (unitInterval.nonneg u)).trans hu)
  rw [hpre, measureReal_empty]

include hT_c1 hlam hT_pos hT_le hε in
/-- Above the right endpoint `physicalQuantile T ε 1` of the image of `physicalQuantile T ε`,
the cumulative distribution function of `physicalMeasure T ε` equals `1`. -/
theorem cdfI_physicalMeasure_eq_one_of_le {y : I} (hy : physicalQuantile T ε 1 ≤ y) :
    cdfI (physicalMeasure T ε) y = 1 := by
  have hQ_meas := measurable_physicalQuantile hT_c1 hlam hT_pos hT_le hε
  have hQ_mono := (strictMono_physicalQuantile hT_c1 hlam hT_pos hT_le hε).monotone
  rw [cdfI_def, coe_physicalMeasure, map_measureReal_apply hQ_meas measurableSet_Iic]
  have hpre : physicalQuantile T ε ⁻¹' Set.Iic y = Set.univ := by
    refine Set.eq_univ_of_forall fun u ↦ ?_
    exact (hQ_mono (unitInterval.le_one u)).trans hy
  rw [hpre, probReal_univ]

include hT_c1 hlam hT_pos hT_le hε in
/-- Upper difference bound `F_{μ^ε}(y) - F_{μ^ε}(x) ≤ (minDerivI T * ε)⁻¹ * (y - x)` for `x ≤ y`
in `I`. -/
theorem cdfI_physicalMeasure_sub_le {x y : I} (hxy : x ≤ y) :
    cdfI (physicalMeasure T ε) y - cdfI (physicalMeasure T ε) x ≤
      (minDerivI T * ε)⁻¹ * ((y : ℝ) - (x : ℝ)) := by
  have hQ_cont := continuous_physicalQuantile hT_c1 hlam hT_pos hT_le hε
  have hQ_meas := measurable_physicalQuantile hT_c1 hlam hT_pos hT_le hε
  have hτε_pos : 0 < minDerivI T * ε := mul_pos (minDerivI_pos hT_c1 hT_pos) hε.1
  have hdiff : cdfI (physicalMeasure T ε) y - cdfI (physicalMeasure T ε) x =
      (volume : Measure I).real (physicalQuantile T ε ⁻¹' Set.Ioc x y) := by
    rw [cdfI_def, cdfI_def,
      ← measureReal_sdiff (Set.Iic_subset_Iic.2 hxy) measurableSet_Iic,
      Iic_sdiff_Iic_eq_Ioc, coe_physicalMeasure, map_measureReal_apply hQ_meas measurableSet_Ioc]
  rw [hdiff]
  set S : Set I := physicalQuantile T ε ⁻¹' Set.Ioc x y
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · rw [hS_empty, measureReal_empty]
    exact mul_nonneg (inv_nonneg.2 hτε_pos.le) (sub_nonneg.2 (Subtype.coe_le_coe.2 hxy))
  · obtain ⟨u₀, hu₀⟩ := hS_ne
    let a : I := sInf S
    let b : I := sSup S
    have hab : a ≤ b := (sInf_le hu₀).trans (le_sSup hu₀)
    have ha_cl : a ∈ closure S := (isGLB_sInf S).mem_closure ⟨u₀, hu₀⟩
    have hb_cl : b ∈ closure S := (isLUB_sSup S).mem_closure ⟨u₀, hu₀⟩
    have hQa : x ≤ physicalQuantile T ε a := by
      have hcl : closure S ⊆ physicalQuantile T ε ⁻¹' Set.Ici x :=
        (isClosed_Ici.preimage hQ_cont).closure_subset_iff.2 fun u hu ↦ hu.1.le
      exact hcl ha_cl
    have hQb : physicalQuantile T ε b ≤ y := by
      have hcl : closure S ⊆ physicalQuantile T ε ⁻¹' Set.Iic y :=
        (isClosed_Iic.preimage hQ_cont).closure_subset_iff.2 fun u hu ↦ hu.2
      exact hcl hb_cl
    have hlow := minDerivI_mul_le_physicalQuantile_sub hT_c1 hlam hT_pos hT_le hε hab
    have hQdiff : (physicalQuantile T ε b : ℝ) - (physicalQuantile T ε a : ℝ) ≤
        (y : ℝ) - (x : ℝ) :=
      sub_le_sub hQb hQa
    have hba : (b : ℝ) - (a : ℝ) ≤ (minDerivI T * ε)⁻¹ * ((y : ℝ) - (x : ℝ)) := by
      calc
        (b : ℝ) - (a : ℝ) = (minDerivI T * ε)⁻¹ * (minDerivI T * ε * ((b : ℝ) - (a : ℝ))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hτε_pos.ne', one_mul]
        _ ≤ (minDerivI T * ε)⁻¹ * ((y : ℝ) - (x : ℝ)) :=
          mul_le_mul_of_nonneg_left (hlow.trans hQdiff) (inv_nonneg.2 hτε_pos.le)
    have hS_sub : S ⊆ Set.Icc a b := fun _ hu ↦ ⟨sInf_le hu, le_sSup hu⟩
    exact (measureReal_mono hS_sub).trans ((volume_real_Icc_unitInterval hab).trans_le hba)

include hT_c1 hlam hT_pos hT_le hε in
/-- The cumulative distribution function of `physicalMeasure T ε` is Lipschitz continuous on `I`
with constant `(minDerivI T * ε)⁻¹`. -/
theorem lipschitzWith_cdfI_physicalMeasure :
    LipschitzWith (Real.toNNReal (minDerivI T * ε)⁻¹) (cdfI (physicalMeasure T ε)) := by
  have hK_nonneg : 0 ≤ (minDerivI T * ε)⁻¹ :=
    inv_nonneg.2 (mul_pos (minDerivI_pos hT_c1 hT_pos) hε.1).le
  have hmono := monotone_cdfI (physicalMeasure T ε)
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.coe_toNNReal _ hK_nonneg, Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (cdfI _ x), abs_of_nonneg (sub_nonneg.2 (hmono hxy)),
      abs_sub_comm (x : ℝ), abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hxy))]
    exact cdfI_physicalMeasure_sub_le hT_c1 hlam hT_pos hT_le hε hxy
  · rw [abs_of_nonneg (sub_nonneg.2 (hmono hyx)),
      abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hyx))]
    exact cdfI_physicalMeasure_sub_le hT_c1 hlam hT_pos hT_le hε hyx

include hT_c1 hlam hT_pos hT_le hε in
/-- The physical quantile function `physicalQuantile T ε` is `AntilipschitzWith` constant
`(minDerivI T * ε)⁻¹` on `I`. -/
theorem antilipschitzWith_physicalQuantile :
    AntilipschitzWith (Real.toNNReal (minDerivI T * ε)⁻¹) (physicalQuantile T ε) := by
  have hτε_pos : 0 < minDerivI T * ε := mul_pos (minDerivI_pos hT_c1 hT_pos) hε.1
  have hmono := (strictMono_physicalQuantile hT_c1 hlam hT_pos hT_le hε).monotone
  refine AntilipschitzWith.of_le_mul_dist fun u v ↦ ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.2 hτε_pos.le), Subtype.dist_eq, Subtype.dist_eq,
    Real.dist_eq, Real.dist_eq]
  rcases le_total u v with huv | hvu
  · have hlow := minDerivI_mul_le_physicalQuantile_sub hT_c1 hlam hT_pos hT_le hε huv
    rw [abs_sub_comm (u : ℝ), abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 huv)),
      abs_sub_comm (physicalQuantile T ε u : ℝ),
      abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 (hmono huv)))]
    calc
      (v : ℝ) - (u : ℝ) = (minDerivI T * ε)⁻¹ * (minDerivI T * ε * ((v : ℝ) - (u : ℝ))) := by
        rw [← mul_assoc, inv_mul_cancel₀ hτε_pos.ne', one_mul]
      _ ≤ (minDerivI T * ε)⁻¹ *
          ((physicalQuantile T ε v : ℝ) - (physicalQuantile T ε u : ℝ)) :=
        mul_le_mul_of_nonneg_left hlow (inv_nonneg.2 hτε_pos.le)
  · have hlow := minDerivI_mul_le_physicalQuantile_sub hT_c1 hlam hT_pos hT_le hε hvu
    rw [abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hvu)),
      abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 (hmono hvu)))]
    calc
      (u : ℝ) - (v : ℝ) = (minDerivI T * ε)⁻¹ * (minDerivI T * ε * ((u : ℝ) - (v : ℝ))) := by
        rw [← mul_assoc, inv_mul_cancel₀ hτε_pos.ne', one_mul]
      _ ≤ (minDerivI T * ε)⁻¹ *
          ((physicalQuantile T ε u : ℝ) - (physicalQuantile T ε v : ℝ)) :=
        mul_le_mul_of_nonneg_left hlow (inv_nonneg.2 hτε_pos.le)

include hT_c1 hlam hT_pos hT_le hε in
/-- The physical equilibrium measure `physicalMeasure T ε` is absolutely continuous with respect
to Lebesgue measure on `I` (`physicalMeasure T ε ∈ acProbMeasures`). -/
theorem physicalMeasure_mem_acProbMeasures :
    physicalMeasure T ε ∈ acProbMeasures := by
  have hQ_meas := measurable_physicalQuantile hT_c1 hlam hT_pos hT_le hε
  have hQ_anti := antilipschitzWith_physicalQuantile hT_c1 hlam hT_pos hT_le hε
  rw [mem_acProbMeasures_iff]
  intro s hs
  obtain ⟨A, hsA, hAm, hA0⟩ := exists_measurable_superset_of_null hs
  refine measure_mono_null hsA ?_
  rw [coe_physicalMeasure, Measure.map_apply hQ_meas hAm,
    volume_unitInterval_eq_hausdorffMeasure]
  rw [volume_unitInterval_eq_hausdorffMeasure] at hA0
  refine nonpos_iff_eq_zero.mp ?_
  calc
    μH[1] (physicalQuantile T ε ⁻¹' A) ≤
        (Real.toNNReal (minDerivI T * ε)⁻¹ : ℝ≥0∞) ^ (1 : ℝ) * μH[1] A :=
      hQ_anti.hausdorffMeasure_preimage_le zero_le_one A
    _ = 0 := by rw [hA0, mul_zero]

include hT_c1 hlam hT_pos hT_le hε in
/-- The physical equilibrium measure `physicalMeasure T ε` is atomless (assigns mass zero to every
singleton). -/
theorem nullSingletonClass_physicalMeasure :
    NullSingletonClass (physicalMeasure T ε : Measure I) :=
  noAtoms_of_mem_acProbMeasures (physicalMeasure_mem_acProbMeasures hT_c1 hlam hT_pos hT_le hε)

end PhysicalMeasureRegularity

/-! ### 2. Finite-Particle Dynamics, Ordered Equilibrium, and Exponential Attraction -/

/-- For every `N`-particle configuration `x : Fin N → I` and index `i : Fin N`, the normalized
count of particles strictly to the left of `x i` lies in `[0, 1]`. -/
theorem card_filter_lt_div_mem_Icc {N : ℕ} (x : Fin N → I) (i : Fin N) :
    (((Finset.univ.filter (fun j : Fin N ↦ x j < x i)).card : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.zero_lt_of_lt i.2)
  refine ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le, ?_⟩
  rw [div_le_one hN_pos]
  have hcard : (Finset.univ.filter (fun j : Fin N ↦ x j < x i)).card ≤ N :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  exact_mod_cast hcard

/-- One time step of the `N`-particle rank-coupled repulsive dynamics on `I`:
`x_i' = T((1 - ε) * x_i + (ε / N) * #{j : x_j < x_i})`. -/
noncomputable def finiteParticleStep (T : I → I) (ε : ℝ) {N : ℕ} (x : Fin N → I) (i : Fin N) : I :=
  T (unitIntervalMix ε (x i)
    (Set.projIcc 0 1 zero_le_one
      (((Finset.univ.filter (fun j : Fin N ↦ x j < x i)).card : ℝ) / N)))

/-- Definitional unfolding of `finiteParticleStep`. -/
theorem finiteParticleStep_def (T : I → I) (ε : ℝ) {N : ℕ} (x : Fin N → I) (i : Fin N) :
    finiteParticleStep T ε x i =
      T (unitIntervalMix ε (x i)
        (Set.projIcc 0 1 zero_le_one
          (((Finset.univ.filter (fun j : Fin N ↦ x j < x i)).card : ℝ) / N))) := by
  rfl

/-- Identification of `finiteParticleStep` with evaluation of the empirical left cumulative
distribution function `leftCdfI (empiricalProbMeasure x)` at `x i`. -/
theorem finiteParticleStep_eq_leftCdfI {N : ℕ} [NeZero N] (T : I → I) (ε : ℝ)
    (x : Fin N → I) (i : Fin N) :
    finiteParticleStep T ε x i =
      T (unitIntervalMix ε (x i)
        (Set.projIcc 0 1 zero_le_one (leftCdfI (empiricalProbMeasure x) (x i)))) := by
  rw [finiteParticleStep_def, leftCdfI_empiricalProbMeasure]

/-- For every `i : Fin N`, the normalized rank `(i : ℝ) / N` belongs to `[0, 1]`. -/
theorem finiteRankPoint_mem {N : ℕ} (i : Fin N) : (i : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.zero_lt_of_lt i.2)
  refine ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le, ?_⟩
  rw [div_le_one hN_pos]
  exact_mod_cast i.2.le

/-- Equally spaced rank point `i / N ∈ I` for `i : Fin N`. -/
noncomputable def finiteRankPoint {N : ℕ} (i : Fin N) : I :=
  ⟨(i : ℝ) / N, finiteRankPoint_mem i⟩

/-- Definitional unfolding of `finiteRankPoint`. -/
theorem finiteRankPoint_def {N : ℕ} (i : Fin N) :
    finiteRankPoint i = ⟨(i : ℝ) / N, finiteRankPoint_mem i⟩ := by
  rfl

/-- Real coercion of `finiteRankPoint i` equals `(i : ℝ) / N`. -/
@[simp, grind =]
theorem coe_finiteRankPoint {N : ℕ} (i : Fin N) :
    (finiteRankPoint i : ℝ) = (i : ℝ) / N := by
  rfl

/-- Strict monotonicity of the equally spaced rank points `i ↦ i / N` on `Fin N` (`N ≥ 1`). -/
theorem strictMono_finiteRankPoint (N : ℕ) [NeZero N] :
    StrictMono (finiteRankPoint (N := N)) := by
  intro i j hij
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  exact Subtype.coe_lt_coe.mp (div_lt_div_of_pos_right (Nat.cast_lt.2 hij) hN_pos)

/-- On any strictly increasing `N`-particle configuration `x : Fin N → I`, the rank count in
`finiteParticleStep T ε x i` simplifies to `finiteRankPoint i = i / N`. -/
theorem finiteParticleStep_apply_of_strictMono {N : ℕ} (T : I → I) (ε : ℝ)
    {x : Fin N → I} (hx : StrictMono x) (i : Fin N) :
    finiteParticleStep T ε x i = T (unitIntervalMix ε (x i) (finiteRankPoint i)) := by
  have hfilter : Finset.univ.filter (fun j : Fin N ↦ x j < x i) = Finset.Iio i := by
    ext j
    simp [hx.lt_iff_lt]
  rw [finiteParticleStep_def, hfilter, Fin.card_Iio]
  congr 2
  exact Set.projIcc_of_mem zero_le_one (finiteRankPoint_mem i)

/-- Quantile-sampled `N`-particle equilibrium configuration `x_i^{ε, N} = Q^ε(i / N)`. -/
noncomputable def finiteParticleEquilibrium (T : I → I) (ε : ℝ) (N : ℕ) (i : Fin N) : I :=
  physicalQuantile T ε (finiteRankPoint i)

/-- Definitional unfolding of `finiteParticleEquilibrium`. -/
theorem finiteParticleEquilibrium_def (T : I → I) (ε : ℝ) (N : ℕ) (i : Fin N) :
    finiteParticleEquilibrium T ε N i = physicalQuantile T ε (finiteRankPoint i) := by
  rfl

/-- Empirical probability measure `μ^{ε, N} = (1 / N) ∑_{i=0}^{N-1} δ_{x_i^{ε, N}}` associated
with `finiteParticleEquilibrium T ε N`. -/
noncomputable def finiteEmpiricalEquilibrium (T : I → I) (ε : ℝ) (N : ℕ) [NeZero N] :
    ProbabilityMeasure I :=
  empiricalProbMeasure (finiteParticleEquilibrium T ε N)

/-- Definitional unfolding of `finiteEmpiricalEquilibrium`. -/
theorem finiteEmpiricalEquilibrium_def (T : I → I) (ε : ℝ) (N : ℕ) [NeZero N] :
    finiteEmpiricalEquilibrium T ε N = empiricalProbMeasure (finiteParticleEquilibrium T ε N) := by
  rfl

/-- If `T : I → I` is strictly monotone and `ε ∈ [0, 1]`, one step of `finiteParticleStep T ε`
preserves strict particle ordering. -/
theorem strictMono_finiteParticleStep {T : I → I} (hT : StrictMono T)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {N : ℕ} [NeZero N]
    {x : Fin N → I} (hx : StrictMono x) :
    StrictMono (finiteParticleStep T ε x) := by
  intro i j hij
  rw [finiteParticleStep_apply_of_strictMono T ε hx i,
    finiteParticleStep_apply_of_strictMono T ε hx j]
  apply hT
  rw [← Subtype.coe_lt_coe, coe_unitIntervalMix hε0 hε1, coe_unitIntervalMix hε0 hε1]
  have hxi : (x i : ℝ) < (x j : ℝ) := hx hij
  have hri : (finiteRankPoint i : ℝ) < (finiteRankPoint j : ℝ) :=
    strictMono_finiteRankPoint N hij
  rcases eq_or_lt_of_le hε0 with rfl | hε_pos
  · linarith
  · have h1 : (1 - ε) * (x i : ℝ) ≤ (1 - ε) * (x j : ℝ) :=
      mul_le_mul_of_nonneg_left hxi.le (sub_nonneg.2 hε1)
    have h2 : ε * (finiteRankPoint i : ℝ) < ε * (finiteRankPoint j : ℝ) :=
      mul_lt_mul_of_pos_left hri hε_pos
    linarith

/-- If `T : I → I` is strictly monotone and `ε ∈ [0, 1]`, every iterate
`(finiteParticleStep T ε)^[n]` preserves strict particle ordering. -/
theorem strictMono_iterate_finiteParticleStep {T : I → I} (hT : StrictMono T)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {N : ℕ} [NeZero N]
    {x₀ : Fin N → I} (hx₀ : StrictMono x₀) (n : ℕ) :
    StrictMono ((finiteParticleStep T ε)^[n] x₀) := by
  induction n with
  | zero => simpa using hx₀
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact strictMono_finiteParticleStep hT hε0 hε1 ih

/-- Order preservation of `finiteParticleStep T ε` for a $C^1$ self-map `T : I → I` with strictly
positive derivative and `ε ∈ [0, 1]`. -/
theorem strictMono_finiteParticleStep_of_deriv_pos {T : I → I}
    (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
    (hT_pos : ∀ x : I, 0 < unitIntervalDeriv T x)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {N : ℕ} [NeZero N]
    {x : Fin N → I} (hx : StrictMono x) :
    StrictMono (finiteParticleStep T ε x) :=
  strictMono_finiteParticleStep (strictMono_of_deriv_pos hT_c1 hT_pos) hε0 hε1 hx

/-- Order preservation of `(finiteParticleStep T ε)^[n]` for a $C^1$ self-map `T : I → I` with
strictly positive derivative and `ε ∈ [0, 1]`. -/
theorem strictMono_iterate_finiteParticleStep_of_deriv_pos {T : I → I}
    (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
    (hT_pos : ∀ x : I, 0 < unitIntervalDeriv T x)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {N : ℕ} [NeZero N]
    {x₀ : Fin N → I} (hx₀ : StrictMono x₀) (n : ℕ) :
    StrictMono ((finiteParticleStep T ε)^[n] x₀) :=
  strictMono_iterate_finiteParticleStep (strictMono_of_deriv_pos hT_c1 hT_pos) hε0 hε1 hx₀ n

section FiniteParticleContraction

variable {T : I → I} {lam ε : ℝ}
  (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
  (hlam : 1 < lam)
  (hT_pos : ∀ x : I, 0 < unitIntervalDeriv T x)
  (hT_le : ∀ x : I, unitIntervalDeriv T x ≤ lam⁻¹)
  (hε : ε ∈ Set.Ioo 0 1)

include hT_c1 hlam hT_pos hT_le hε in
/-- The quantile-sampled configuration `finiteParticleEquilibrium T ε N` is strictly increasing. -/
theorem strictMono_finiteParticleEquilibrium (N : ℕ) [NeZero N] :
    StrictMono (finiteParticleEquilibrium T ε N) :=
  (strictMono_physicalQuantile hT_c1 hlam hT_pos hT_le hε).comp (strictMono_finiteRankPoint N)

include hT_c1 hlam hT_pos hT_le hε in
/-- At the `i`-th equilibrium particle `x_i^{ε, N}`, the left cumulative distribution function of
`finiteEmpiricalEquilibrium T ε N` equals `i / N`. -/
theorem leftCdfI_finiteEmpiricalEquilibrium_apply (N : ℕ) [NeZero N] (i : Fin N) :
    leftCdfI (finiteEmpiricalEquilibrium T ε N) (finiteParticleEquilibrium T ε N i) =
      (i : ℝ) / N := by
  rw [finiteEmpiricalEquilibrium_def]
  exact leftCdfI_empiricalProbMeasure_apply_of_strictMono
    (strictMono_finiteParticleEquilibrium hT_c1 hlam hT_pos hT_le hε N) i

include hT_c1 hlam hT_pos hT_le hε in
/-- The quantile-sampled configuration `finiteParticleEquilibrium T ε N` is a fixed point of the
finite-particle dynamics `finiteParticleStep T ε`. -/
theorem finiteParticleStep_finiteParticleEquilibrium (N : ℕ) [NeZero N] :
    finiteParticleStep T ε (finiteParticleEquilibrium T ε N) =
      finiteParticleEquilibrium T ε N := by
  funext i
  rw [finiteParticleStep_apply_of_strictMono T ε
      (strictMono_finiteParticleEquilibrium hT_c1 hlam hT_pos hT_le hε N) i,
    finiteParticleEquilibrium_def,
    ← physicalQuantile_fixedPoint hT_c1 hlam hT_pos hT_le hε (finiteRankPoint i)]

include hT_c1 hlam hT_pos hT_le hε in
/-- Empirical-measure invariance of `finiteEmpiricalEquilibrium T ε N` under pushforward by its
self-consistent coupling map `z ↦ T((1 - ε) * z + ε * F_{μ^{ε, N}}^-(z))`. -/
theorem map_coupling_finiteEmpiricalEquilibrium (N : ℕ) [NeZero N] :
    (finiteEmpiricalEquilibrium T ε N).map
      (fun z : I ↦ T (unitIntervalMix ε z
        (Set.projIcc 0 1 zero_le_one (leftCdfI (finiteEmpiricalEquilibrium T ε N) z)))) =
      finiteEmpiricalEquilibrium T ε N := by
  let g : I → I := fun z ↦ T (unitIntervalMix ε z
    (Set.projIcc 0 1 zero_le_one (leftCdfI (finiteEmpiricalEquilibrium T ε N) z)))
  let hproj_meas : Measurable (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc.measurable
  have hpair_meas : Measurable (fun z : I ↦
      (z, Set.projIcc 0 1 zero_le_one (leftCdfI (finiteEmpiricalEquilibrium T ε N) z))) :=
    measurable_id.prodMk (hproj_meas.comp (measurable_leftCdfI _))
  have hg_meas : Measurable g :=
    (measurable_of_c1_unitInterval hT_c1).comp
      ((continuous_unitIntervalMix ε).measurable.comp hpair_meas)
  change (finiteEmpiricalEquilibrium T ε N).map g = finiteEmpiricalEquilibrium T ε N
  rw [finiteEmpiricalEquilibrium_def, empiricalProbMeasure_map hg_meas]
  congr 1
  funext i
  change g (finiteParticleEquilibrium T ε N i) = finiteParticleEquilibrium T ε N i
  dsimp only [g]
  rw [finiteEmpiricalEquilibrium_def,
    ← finiteParticleStep_eq_leftCdfI T ε (finiteParticleEquilibrium T ε N) i,
    finiteParticleStep_finiteParticleEquilibrium hT_c1 hlam hT_pos hT_le hε N]

include hT_c1 hlam hT_pos hT_le hε in
/-- One-step coordinatewise contraction between any two strictly increasing `N`-particle
configurations `x, y : Fin N → I` at rate `stoContractionRate lam ε`. -/
theorem abs_finiteParticleStep_sub_le {N : ℕ} {x y : Fin N → I}
    (hx : StrictMono x) (hy : StrictMono y) (i : Fin N) :
    |(finiteParticleStep T ε x i : ℝ) - (finiteParticleStep T ε y i : ℝ)| ≤
      stoContractionRate lam ε * |(x i : ℝ) - (y i : ℝ)| := by
  rw [finiteParticleStep_apply_of_strictMono T ε hx i,
    finiteParticleStep_apply_of_strictMono T ε hy i]
  have hcontr := (contractingWith_apply_unitIntervalMix hT_c1 hlam hT_pos hT_le hε
    (finiteRankPoint i)).2
  have hdist := (lipschitzWith_iff_dist_le_mul.mp hcontr) (x i) (y i)
  rwa [Real.coe_toNNReal _ (stoContractionRate_pos hlam hε).le,
    Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq] at hdist

include hT_c1 hlam hT_pos hT_le hε in
/-- Coordinatewise exponential attraction of any strictly ordered initial configuration `x₀`
toward `finiteParticleEquilibrium T ε N` at rate `(stoContractionRate lam ε) ^ n`. -/
theorem abs_iterate_finiteParticleStep_sub_equilibrium_le {N : ℕ} [NeZero N]
    {x₀ : Fin N → I} (hx₀ : StrictMono x₀) (n : ℕ) (i : Fin N) :
    |(((finiteParticleStep T ε)^[n] x₀) i : ℝ) - (finiteParticleEquilibrium T ε N i : ℝ)| ≤
      (stoContractionRate lam ε) ^ n * |(x₀ i : ℝ) - (finiteParticleEquilibrium T ε N i : ℝ)| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    have hxn : StrictMono ((finiteParticleStep T ε)^[n] x₀) :=
      strictMono_iterate_finiteParticleStep_of_deriv_pos hT_c1 hT_pos hε.1.le hε.2.le hx₀ n
    have heq_mono := strictMono_finiteParticleEquilibrium hT_c1 hlam hT_pos hT_le hε N
    have hstep := abs_finiteParticleStep_sub_le hT_c1 hlam hT_pos hT_le hε hxn heq_mono i
    rw [finiteParticleStep_finiteParticleEquilibrium hT_c1 hlam hT_pos hT_le hε N] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left ih (stoContractionRate_pos hlam hε).le)

include hT_c1 hlam hT_pos hT_le hε in
/-- Maximum-norm (`ℓ^∞`) exponential contraction of `(finiteParticleStep T ε)^[n] x₀` toward
`finiteParticleEquilibrium T ε N` for any strictly ordered initial configuration `x₀`. -/
theorem sup_abs_iterate_finiteParticleStep_sub_equilibrium_le {N : ℕ} [NeZero N]
    {x₀ : Fin N → I} (hx₀ : StrictMono x₀) (n : ℕ) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin N ↦
          |(((finiteParticleStep T ε)^[n] x₀) i : ℝ) - (finiteParticleEquilibrium T ε N i : ℝ)|) ≤
      (stoContractionRate lam ε) ^ n *
        Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin N ↦ |(x₀ i : ℝ) - (finiteParticleEquilibrium T ε N i : ℝ)|) := by
  refine Finset.sup'_le _ _ fun i hi ↦ ?_
  refine (abs_iterate_finiteParticleStep_sub_equilibrium_le
    hT_c1 hlam hT_pos hT_le hε hx₀ n i).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Finset.le_sup' (fun j : Fin N ↦ |(x₀ j : ℝ) - (finiteParticleEquilibrium T ε N j : ℝ)|) hi)
    (pow_nonneg (stoContractionRate_pos hlam hε).le n)

include hT_c1 hlam hT_pos hT_le hε in
/-- `finiteParticleEquilibrium T ε N` is the unique fixed point of `finiteParticleStep T ε` among
strictly increasing `N`-particle configurations. -/
theorem exists_unique_strictMono_finiteParticle_fixedPoint (N : ℕ) [NeZero N] :
    ∃! x : Fin N → I, StrictMono x ∧ finiteParticleStep T ε x = x := by
  refine ⟨finiteParticleEquilibrium T ε N,
    ⟨strictMono_finiteParticleEquilibrium hT_c1 hlam hT_pos hT_le hε N,
      finiteParticleStep_finiteParticleEquilibrium hT_c1 hlam hT_pos hT_le hε N⟩, ?_⟩
  rintro x ⟨hx_mono, hx_fp⟩
  funext i
  have hxi : x i = T (unitIntervalMix ε (x i) (finiteRankPoint i)) := by
    calc
      x i = finiteParticleStep T ε x i := (congrFun hx_fp i).symm
      _ = T (unitIntervalMix ε (x i) (finiteRankPoint i)) :=
        finiteParticleStep_apply_of_strictMono T ε hx_mono i
  exact eq_physicalQuantile_of_fixedPoint hT_c1 hlam hT_pos hT_le hε hxi

include hT_c1 hlam hT_pos hT_le hε in
/-- Exponential contraction in `1`-Wasserstein distance of the empirical measures along a strictly
ordered `N`-particle trajectory toward `finiteEmpiricalEquilibrium T ε N`. -/
theorem wassersteinDistI_empiricalProbMeasure_iterate_finiteParticleStep_le {N : ℕ} [NeZero N]
    {x₀ : Fin N → I} (hx₀ : StrictMono x₀) (n : ℕ) :
    wassersteinDistI (empiricalProbMeasure ((finiteParticleStep T ε)^[n] x₀))
        (finiteEmpiricalEquilibrium T ε N) ≤
      (stoContractionRate lam ε) ^ n *
        wassersteinDistI (empiricalProbMeasure x₀) (finiteEmpiricalEquilibrium T ε N) := by
  have hxn : Monotone ((finiteParticleStep T ε)^[n] x₀) :=
    (strictMono_iterate_finiteParticleStep_of_deriv_pos hT_c1 hT_pos hε.1.le hε.2.le hx₀ n).monotone
  have heq : Monotone (finiteParticleEquilibrium T ε N) :=
    (strictMono_finiteParticleEquilibrium hT_c1 hlam hT_pos hT_le hε N).monotone
  rw [finiteEmpiricalEquilibrium_def,
    wassersteinDistI_empiricalProbMeasure_of_monotone hxn heq,
    wassersteinDistI_empiricalProbMeasure_of_monotone hx₀.monotone heq,
    mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg N))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    abs_iterate_finiteParticleStep_sub_equilibrium_le hT_c1 hlam hT_pos hT_le hε hx₀ n i

end FiniteParticleContraction

/-! ### 3. Optimal `O(N⁻¹)` Equilibrium Approximation and Thermodynamic Convergence -/

private lemma sum_intervalIntegral_mul_sub_eq (c : ℝ) (N : ℕ) [NeZero N] :
    (∑ i : Fin N, ∫ u in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), c * (u - (i : ℝ) / N)) =
      c / (2 * N) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hpiece : ∀ i : Fin N,
      (∫ u in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), c * (u - (i : ℝ) / N)) =
        c / (2 * (N : ℝ) ^ 2) := fun i ↦ by
    let a : ℝ := (i : ℝ) / N
    let b : ℝ := ((i : ℝ) + 1) / N
    let F : ℝ → ℝ := fun u ↦ c * ((u - a) * (u - a)) / 2
    have hderiv : ∀ u ∈ Set.uIcc a b, HasDerivAt F (c * (u - a)) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t - a) 1 u := (hasDerivAt_id u).sub_const a
      refine (((h1.mul h1).const_mul c).div_const 2).congr_deriv ?_
      ring
    have hint : IntervalIntegrable (fun u : ℝ ↦ c * (u - a)) volume a b :=
      (by fun_prop : Continuous fun u : ℝ ↦ c * (u - a)).intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F, a, b]
    field_simp
    ring
  simp only [hpiece, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private lemma finiteRankPoint_le_projIcc_and_coe_eq {N : ℕ} [NeZero N] (i : Fin N) {u : ℝ}
    (hu : u ∈ Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N)) :
    finiteRankPoint i ≤ Set.projIcc 0 1 zero_le_one u ∧
      (Set.projIcc 0 1 zero_le_one u : ℝ) = u := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨(div_nonneg (Nat.cast_nonneg _) hN_pos.le).trans hu.1, hu.2.trans ?_⟩
    rw [div_le_one hN_pos]
    exact_mod_cast Nat.succ_le_of_lt i.2
  have hproj : (Set.projIcc 0 1 zero_le_one u : ℝ) = u :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hu_mem)
  refine ⟨?_, hproj⟩
  rw [← Subtype.coe_le_coe, coe_finiteRankPoint, hproj]
  exact hu.1

section EquilibriumApproximation

variable {T : I → I} {lam ε : ℝ}
  (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
  (hlam : 1 < lam)
  (hT_pos : ∀ x : I, 0 < unitIntervalDeriv T x)
  (hT_le : ∀ x : I, unitIntervalDeriv T x ≤ lam⁻¹)
  (hε : ε ∈ Set.Ioo 0 1)

include hT_c1 hlam hT_pos hT_le hε in
private lemma wassersteinDistI_finiteEmpiricalEquilibrium_eq_sum (N : ℕ) [NeZero N] :
    wassersteinDistI (finiteEmpiricalEquilibrium T ε N) (physicalMeasure T ε) =
      ∑ i : Fin N, ∫ u in ((i : ℝ) / N)..(((i : ℝ) + 1) / N),
        ((physicalQuantile T ε (Set.projIcc 0 1 zero_le_one u) : ℝ) -
          (physicalQuantile T ε (finiteRankPoint i) : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have heq_mono : Monotone (finiteParticleEquilibrium T ε N) :=
    (strictMono_finiteParticleEquilibrium hT_c1 hlam hT_pos hT_le hε N).monotone
  have hQ_mono : Monotone (physicalQuantile T ε) :=
    (strictMono_physicalQuantile hT_c1 hlam hT_pos hT_le hε).monotone
  rw [finiteEmpiricalEquilibrium_def,
    wassersteinDistI_empiricalProbMeasure_left_of_monotone heq_mono (physicalMeasure T ε)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hle : (i : ℝ) / N ≤ ((i : ℝ) + 1) / N :=
    div_le_div_of_nonneg_right (by linarith) hN_pos.le
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  have hrank_le : finiteRankPoint i ≤ Set.projIcc 0 1 zero_le_one u :=
    (finiteRankPoint_le_projIcc_and_coe_eq i ⟨hu.1.le, hu.2⟩).1
  rw [quantileI_physicalMeasure hT_c1 hlam hT_pos hT_le hε,
    finiteParticleEquilibrium_def, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 (hQ_mono hrank_le)))]

include hT_c1 hlam hT_pos hT_le hε in
/-- Sharp lower bound `minDerivI T * ε / (2 * N) ≤ d_W(μ^{ε, N}, μ^ε)` on the `1`-Wasserstein
distance between the `N`-particle empirical equilibrium and the continuum physical equilibrium. -/
theorem minDerivI_div_two_mul_le_wassersteinDistI_finiteEmpiricalEquilibrium
    (N : ℕ) [NeZero N] :
    minDerivI T * ε / (2 * N) ≤
      wassersteinDistI (finiteEmpiricalEquilibrium T ε N) (physicalMeasure T ε) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hQ_cont := continuous_physicalQuantile hT_c1 hlam hT_pos hT_le hε
  rw [← sum_intervalIntegral_mul_sub_eq (minDerivI T * ε) N,
    wassersteinDistI_finiteEmpiricalEquilibrium_eq_sum hT_c1 hlam hT_pos hT_le hε N]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : (i : ℝ) / N ≤ ((i : ℝ) + 1) / N :=
    div_le_div_of_nonneg_right (by linarith) hN_pos.le
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ minDerivI T * ε * (u - (i : ℝ) / N))
      volume ((i : ℝ) / N) (((i : ℝ) + 1) / N) :=
    (by fun_prop : Continuous fun u : ℝ ↦ minDerivI T * ε * (u - (i : ℝ) / N)).intervalIntegrable
      _ _
  have hint2 : IntervalIntegrable
      (fun u : ℝ ↦ (physicalQuantile T ε (Set.projIcc 0 1 zero_le_one u) : ℝ) -
        (physicalQuantile T ε (finiteRankPoint i) : ℝ))
      volume ((i : ℝ) / N) (((i : ℝ) + 1) / N) :=
    ((continuous_subtype_val.comp (hQ_cont.comp continuous_projIcc)).sub
      continuous_const).intervalIntegrable _ _
  refine intervalIntegral.integral_mono_on hle hint1 hint2 fun u hu ↦ ?_
  obtain ⟨hrank_le, hproj⟩ := finiteRankPoint_le_projIcc_and_coe_eq i hu
  have hlow := minDerivI_mul_le_physicalQuantile_sub hT_c1 hlam hT_pos hT_le hε hrank_le
  rwa [coe_finiteRankPoint, hproj] at hlow

include hT_c1 hlam hT_pos hT_le hε in
/-- Sharp upper bound `d_W(μ^{ε, N}, μ^ε) ≤ equilibriumLipConst lam ε / (2 * N)` on the
`1`-Wasserstein distance between the `N`-particle empirical equilibrium and the continuum physical
equilibrium. -/
theorem wassersteinDistI_finiteEmpiricalEquilibrium_le_equilibriumLipConst_div_two_mul
    (N : ℕ) [NeZero N] :
    wassersteinDistI (finiteEmpiricalEquilibrium T ε N) (physicalMeasure T ε) ≤
      equilibriumLipConst lam ε / (2 * N) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hQ_cont := continuous_physicalQuantile hT_c1 hlam hT_pos hT_le hε
  rw [← sum_intervalIntegral_mul_sub_eq (equilibriumLipConst lam ε) N,
    wassersteinDistI_finiteEmpiricalEquilibrium_eq_sum hT_c1 hlam hT_pos hT_le hε N]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : (i : ℝ) / N ≤ ((i : ℝ) + 1) / N :=
    div_le_div_of_nonneg_right (by linarith) hN_pos.le
  have hint1 : IntervalIntegrable
      (fun u : ℝ ↦ (physicalQuantile T ε (Set.projIcc 0 1 zero_le_one u) : ℝ) -
        (physicalQuantile T ε (finiteRankPoint i) : ℝ))
      volume ((i : ℝ) / N) (((i : ℝ) + 1) / N) :=
    ((continuous_subtype_val.comp (hQ_cont.comp continuous_projIcc)).sub
      continuous_const).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ equilibriumLipConst lam ε * (u - (i : ℝ) / N))
      volume ((i : ℝ) / N) (((i : ℝ) + 1) / N) :=
    (by fun_prop :
      Continuous fun u : ℝ ↦ equilibriumLipConst lam ε * (u - (i : ℝ) / N)).intervalIntegrable _ _
  refine intervalIntegral.integral_mono_on hle hint1 hint2 fun u hu ↦ ?_
  obtain ⟨hrank_le, hproj⟩ := finiteRankPoint_le_projIcc_and_coe_eq i hu
  have hup := physicalQuantile_sub_le_equilibriumLipConst_mul hT_c1 hlam hT_pos hT_le hε hrank_le
  rwa [coe_finiteRankPoint, hproj] at hup

include hT_c1 hlam hT_pos hT_le hε in
/-- Two-sided optimal `O(N⁻¹)` approximation estimate
`d_W(μ^{ε, N}, μ^ε) ∈ [minDerivI T * ε / (2 * N), equilibriumLipConst lam ε / (2 * N)]`. -/
theorem wassersteinDistI_finiteEmpiricalEquilibrium_mem_Icc (N : ℕ) [NeZero N] :
    wassersteinDistI (finiteEmpiricalEquilibrium T ε N) (physicalMeasure T ε) ∈
      Set.Icc (minDerivI T * ε / (2 * N)) (equilibriumLipConst lam ε / (2 * N)) :=
  ⟨minDerivI_div_two_mul_le_wassersteinDistI_finiteEmpiricalEquilibrium
      hT_c1 hlam hT_pos hT_le hε N,
    wassersteinDistI_finiteEmpiricalEquilibrium_le_equilibriumLipConst_div_two_mul
      hT_c1 hlam hT_pos hT_le hε N⟩

include hT_c1 hlam hT_pos hT_le hε in
/-- As `N → ∞`, the `1`-Wasserstein distance between `finiteEmpiricalEquilibrium T ε (N + 1)` and
`physicalMeasure T ε` converges to `0`. -/
theorem tendsto_wassersteinDistI_finiteEmpiricalEquilibrium :
    Filter.Tendsto
      (fun N : ℕ ↦
        wassersteinDistI (@finiteEmpiricalEquilibrium T ε (N + 1) inferInstance)
          (physicalMeasure T ε))
      Filter.atTop (nhds 0) := by
  have htop : Filter.Tendsto (fun N : ℕ ↦ (2 : ℝ) * ((N + 1 : ℕ) : ℝ))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop zero_lt_two
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hup_lim : Filter.Tendsto
      (fun N : ℕ ↦ equilibriumLipConst lam ε / (2 * ((N + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop htop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup_lim
    (fun N ↦ wassersteinDistI_nonneg _ _) (fun N ↦ ?_)
  exact wassersteinDistI_finiteEmpiricalEquilibrium_le_equilibriumLipConst_div_two_mul
    hT_c1 hlam hT_pos hT_le hε (N + 1)

include hT_c1 hlam hT_pos hT_le hε in
/-- As `N → ∞`, the empirical equilibrium measures `finiteEmpiricalEquilibrium T ε (N + 1)`
converge weakly to `physicalMeasure T ε`. -/
theorem tendsto_finiteEmpiricalEquilibrium :
    Filter.Tendsto
      (fun N : ℕ ↦ @finiteEmpiricalEquilibrium T ε (N + 1) inferInstance)
      Filter.atTop (nhds (physicalMeasure T ε)) :=
  tendsto_iff_wassersteinDistI_tendsto_zero.mpr
    (tendsto_wassersteinDistI_finiteEmpiricalEquilibrium hT_c1 hlam hT_pos hT_le hε)

end EquilibriumApproximation

end Papers.arxiv_2609_28664
