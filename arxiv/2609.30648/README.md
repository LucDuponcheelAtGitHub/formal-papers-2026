# Formalization of Oraby & Telcs (`arXiv:2609.30648v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Tamer Oraby and András Telcs, *Random walk in a non-homogeneous random environment on some random trees and the non-negative integers*, `arXiv:2609.30648v1` (`math.PR`).

All declarations live strictly in `namespace Papers.arxiv_2609_30648`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`SimpleGraph.IsTree`, `SphericallySymmetricVertex`, `sphericallySymmetricTree`, `natLineGraph`, `ulamHarrisAliveSet`, `aliveTreeGraph`, `infConductanceKernel`, `effectiveConductanceInf`, `IsUnitFlowToInf`, `Kernel.IsRecurrent`, `Kernel.IsTransient`, `markovChainLaw`, `hittingAfter`).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2609_30648.HalfLineLogScaleSpeedPhaseTransitionConjecture` (Conjecture 4, `main__1_.tex:185-187`) and `Papers.arxiv_2609_30648.BPVETSpeedBoundsConjecture` (Conjecture 7, `main__1_.tex:245-247`) are formalized as explicit `Prop` definitions rather than kernel axioms.

## Module Architecture

| Module | Contents |
|---|---|
| [Papers/arxiv-2609.30648.lean](Papers/arxiv_2609_30648/) | Root re-export umbrella for `Papers.arxiv_2609_30648` |
| [AppendixLimits.lean](Papers/arxiv_2609_30648/AppendixLimits.lean) | Eqs. (A.1)–(A.3), Cesàro–Stolz ratio transfers (Lemmas 14 and 15), consecutive-ratio limits (Lemma 16 + counterexample/repair for part (f)), logarithmic Cesàro limits (Lemma 17) |
| [AppendixLogRaabe.lean](Papers/arxiv_2609_30648/AppendixLogRaabe.lean) | Finite and infinite logarithmic limit laws (Lemmas 18 and 19), dyadic-sawtooth counterexamples and Raabe repairs (Lemma 20), weighted Raabe asymptotics and sign counterexample (Remark 9), discrete Karamata regular variation (Remark 10) |
| [Environment.lean](Papers/arxiv_2609_30648/Environment.lean) | Kolmogorov SLLN (`b_n`, `n`, `log n`), `envWeight`, `logIncrement`, `meanLogWeight`, `IsRandomWeightEnv`, `HasLogDrift`, `HasMeanInvRatio`, `HasMeanInvOutDegree`, Conditions `A`, `A'`, `B`, `B'`, Kronecker bound $V_n = o(\log n)$ |
| [EnvironmentCascade.lean](Papers/arxiv_2609_30648/EnvironmentCascade.lean) | Condition `A'` $\Rightarrow$ `A` (`HasCondAPrime.hasCondA`), Hoeffding criterion, two-point cascade separating `A` from `A'`, single-ray logarithmic SLLN under `A` |
| [CutsetConcentration.lean](Papers/arxiv_2609_30648/CutsetConcentration.lean) | `IsCutsetReplicaEnv`, `maxCutsetLogDev`, Lemma 8 (uniform cutset log-deviation and conductance growth), cutset envelope Eq. (3.1), super-polynomial and expectation cutset lower bounds |
| [HalfLineVariance.lean](Papers/arxiv_2609_30648/HalfLineVariance.lean) | `halfLineConductance`, `halfLineKernel`, `halfLineStepRatio`, `etaSeq`, `meanCross`, `varCross` (Lemma 9 / Eq. (3.4)), monotonicity, Condition B uniform bounds (Eq. (3.8), `deterministicVarianceBound_bdd`) |
| [RootedTreeWalk.lean](Papers/arxiv_2609_30648/RootedTreeWalk.lean) | Rayleigh monotonicity, Nash–Williams level-shorting bound, ambient `List ℕ` lifting, measurable quenched kernel, $\mathbb{S}_0$, $\mathbb{S}$, hitting times, `HasTreeWalkSpeed`, visit-frequency characterizations |
| [BPVETGrowth.lean](Papers/arxiv_2609_30648/BPVETGrowth.lean) | `bpvetTreeMeasure`, `M_n = E[Z_n]`, $\log M_n / \log n \to \gamma_v$, $L^2$-bounded martingale $W_n \to W_\infty > 0$ a.s., $\log Z_n / \log n \to \gamma_v$ a.s. |
| [HalfLineCrossing.lean](Papers/arxiv_2609_30648/HalfLineCrossing.lean) | Hitting times $T_n$, crossing times $\tau_{k+1}$ mutual independence and shift law, Lemma 9 (crossing mean and variance; Eq. (3.4)), reflected-block DP comparison |
| [RSSTModel.lean](Papers/arxiv_2609_30648/RSSTModel.lean) | `IsRSST`, $\log Z_n / \log n \to \gamma$ a.s., canonical level indexing, `rsstConductance`, trimmed tree $T^*$ (Eq. (3.2)), level-uniform threshold (level-constant Remark 6) |
| [BPVETTransience.lean](Papers/arxiv_2609_30648/BPVETTransience.lean) | Normalized subtree flow conservation, bounded-BPVET transience criterion (`ae_isTransient_bpvetLevelConductance`), trimmed-tree reduction for `BPVETw` |
| [HalfLineSpeed.lean](Papers/arxiv_2609_30648/HalfLineSpeed.lean) | Lemma 10 (limiting expected crossing time), Proposition 11 (annealed expected hitting time), Lemma 12 (quenched/annealed hitting-time SLLN), Lemma 13 (time–space speed inversion), reflected-block zero-speed criterion |
| [TreeTypeDichotomy.lean](Papers/arxiv_2609_30648/TreeTypeDichotomy.lean) | Lemma 8 recall, extended-real guards (`⊤ + ⊥` sharpness), Theorem 1, Theorem 2, Remarks 2, 3, 4, 6 (level-constant weights), joint non-vacuity witnesses |
| [TreeSpeedProjection.lean](Papers/arxiv_2609_30648/TreeSpeedProjection.lean) | Theorem 3 quenched/annealed speed and Jensen remark, zero-speed counterexamples (`theorem3_erratum_counterexample`, `theorem3_cascade_s_w_one`) and sharp zero-speed repair, Conjecture 4, `RSSTw` birth-death projection coupling |
| [TreeSpeed.lean](Papers/arxiv_2609_30648/TreeSpeed.lean) | Factorization $s_{Tw} = s_T s_w$, Theorem 6 with counterexample and zero-speed repair, Corollary 5, Remark 7, Remark 8 ($v_{Tw} \le v_{BT_w}$), Conjecture 7, joint non-vacuity witnesses |

## Source Correspondence (`main__1_.tex`)

| Paper Item | Source Location | Lean Declaration(s) (`Papers.arxiv_2609_30648.*`) |
|---|---|---|
| `RSST`, `BPVET`, $Z_n$, $\gamma$, $\gamma_v$ | `main__1_.tex:87-95` | `IsRSST`, `rsstGenSize`, `HasRSSTLogGrowth`, `ae_tendsto_log_rsstGenSize_div_log`, `bpvetTreeMeasure`, `HasBoundedOffspringSupport`, `HasBPVETLogGrowth`, `ae_tendsto_log_ulamHarrisGenSize_div_log` |
| Random weights, Conditions A and A$'$ | `main__1_.tex:97-110` | `envWeight`, `logIncrement`, `meanLogWeight`, `IsRandomWeightEnv`, `HasLogDrift`, `HasCondA`, `HasCondAPrime` |
| Remark 1 (A$'\Rightarrow$ A, $V_n = o(\log n)$, Hoeffding, cascade) | `main__1_.tex:113-117` | `HasCondAPrime.hasCondA`, `tendsto_sum_div_log_zero_of_summable_div_log`, `hasCondAPrime_of_ae_abs_logIncrement_le`, `hasCondA_cascade`, `not_hasCondAPrime_cascade` |
| Quenched/annealed laws $\mathbb{RW}^r$, $\mathbb{S}_0$, $\mathbb{S}$, type, speed, $T_n$ | `main__1_.tex:121-129` | `rwQuenchedKernel`, `jointWalkMeasure`, `annealedWalkMeasure`, `isRecurrent_iff_ae_infinite_visits`, `isTransient_iff_ae_finite_visits`, `HasTreeWalkSpeed`, `HasHalfLineSpeed`, `halfLineHitting`, `treeLevelHittingTime` |
| Theorem 1 | `main__1_.tex:137-139` | `theorem1_rsst_rwre`, `theorem1_witness` |
| Theorem 2 | `main__1_.tex:141-143` | `theorem2_bpvet_rwre`, `theorem2_witness` |
| Remark 2 ($\pm\infty$ parameters, `⊤ + ⊥` sharpness) | `main__1_.tex:145-147` | `rsst_rwre_type_dichotomy`, `ereal_add_wellDefined_of_guard`, `not_isRecurrent_rsst_top_add_bot` |
| Remarks 3 & 6 (level-constant Cond. A) | `main__1_.tex:149-151,269-272,314-316` | `remark6_rsst_level_const_of_tendsto_log`, `remark3_6_rsst_level_const_rwre`, `remark3_bpvet_level_const_rwre`, `ae_tendsto_log_envWeight_div_log` |
| Remark 4 ($w_n = n^\alpha$ on trees and $\mathbb{Z}^+$) | `main__1_.tex:153-161` | `powerEnvWeight`, `remark4_part1_power_weights`, `remark4_part2_halfLine_condA`, `remark4_part2_halfLine_power` |
| Condition B & Theorem 3 | `main__1_.tex:165-171,179-183` | `HasCondB`, `theorem3_quenched`, `theorem3_annealed`, `theorem3_jensen_log_inv_le`, `theorem3_erratum_counterexample`, `theorem3_cascade_s_w_one`, `theorem3_zero_speed_repaired`, `theorem3_witness` |
| Conjecture 4 | `main__1_.tex:185-187` | `HalfLineLogScaleSpeedPhaseTransitionConjecture`, `not_hasMeanInvRatio_one_of_hasCondB` |
| Corollary 5 | `main__1_.tex:190-197` | `cor1_rsst_simple_walk_speed`, `cor1_rsst_zero_speed_of_one_le`, `cor1_rsst_unary_zero_speed` |
| Condition B$'$ & Theorem 6 | `main__1_.tex:199-212` | `HasCondBPrime`, `HasCondBPrime.meanInv_tendsto_mul`, `markovChainLaw_rsstAmbient_map_length`, `theorem4_rsst_speed_quenched`, `theorem4_rsst_speed_annealed`, `theorem4_condBPrime_vacuous_ge_one`, `theorem4_erratum_counterexample`, `theorem4_zero_speed_repaired`, `theorem4_witness` |
| Remark 7 (subsuming Theorem 3 & Corollary 5) | `main__1_.tex:230-232` | `remark7_theoremZ2_subsumes_theoremZ1`, `cor1_rsst_simple_walk_speed` |
| Remark 8 ($v_{Tw} \le v_{BT_w}$ via Jensen) | `main__1_.tex:234-243` | `HasBPVETOneStepDrift`, `remark8_jensen_vTw_le_vBTw` |
| Conjecture 7 | `main__1_.tex:245-247` | `BPVETSpeedBoundsConjecture` |
| Lemma 8 & Eq. (3.1) | `main__1_.tex:253-267,293-298` | `lemma1_leveluniform`, `ae_tendsto_maxCutsetLogDev_div_log_zero`, `ae_tendsto_log_sum_cutset_div_log`, `ae_eventually_forall_cutset_rpow_bounds` |
| Trimmed tree $T^*$ (Figure 1, `treewimm3.png`, Eq. (3.2)) | `main__1_.tex:300-312,321-329` | `rsstTrimmedConductance`, `rsstTrimmedEffectiveResistance_eq`, `isTransient_rsstConductance_of_summable_lower_bound`, `ae_isTransient_bpvetLevelConductance`, `isTransient_bpvetConductance_of_shifted_transient` |
| Lemma 9 (crossing mean and variance; Eq. (3.4)) | `main__1_.tex:333-350` | `integral_crossingTime_eq_meanCross`, `integral_halfLineHitting_eq_sum_meanCross`, `variance_crossingTime_eq_varCross`, `variance_halfLineHitting_eq_sum_varCross` |
| Lemma 10 (limiting expected crossing time) | `main__1_.tex:358-366` | `tendsto_integral_meanCross_limitmean1` |
| Proposition 11 | `main__1_.tex:370-376` | `tendsto_integral_annealed_halfLineHitting_div_proposlimit1` |
| Condition B bounds (Eq. (3.8)) | `main__1_.tex:390-410` | `etaSeq_le_of_le_inv_seq`, `deterministicVarianceBound_bdd` |
| Lemma 12 | `main__1_.tex:412-453` | `ae_tendsto_halfLineHitting_div_quenched_newlemma1`, `ae_tendsto_halfLineHitting_div_newlemma1` |
| Lemma 13 | `main__1_.tex:456-483` | `tendsto_div_of_tendsto_halfLineHitting_div`, `tendsto_div_zero_of_tendsto_halfLineHitting_div_atTop`, `ae_tendsto_halfLine_speed_of_hitting_newlemma3` |
| Appendix Eqs. (A.1)–(A.3) & Lemmas 14, 15, 16, 17 | `main__1_.tex:525-692` | `tendsto_sum_Icc_rpow_div`, `tendsto_tsum_rpow_div`, `tendsto_sum_Icc_one_div_div_log`, `ae_tendsto_sum_Icc_div_of_tendsto_div`, `ae_summable_and_tendsto_tsum_div_of_tendsto_div`, `tendsto_succ_div_tsum_of_lt_one`, `not_tendsto_half_pow_succ_div_tsum`, `tendsto_sum_Icc_div_log_ereal`, `tendsto_sum_Icc_log_one_add_div_log_ereal` |
| Appendix Lemmas 18, 19, 20 & Remarks 9–10 | `main__1_.tex:694-878` | `ae_tendsto_partialSum1_atTop_and_log_div_of_gt_neg_one`, `ae_summable_and_tendsto_log_tailSum1_div_of_lt_neg_one`, `ae_tendsto_log_partialSum1_div_of_eq_neg_one`, `tendsto_partialSum1_atTop_and_log_div_of_gt_neg_one_ereal`, `summable_and_tendsto_log_tailSum1_div_of_lt_neg_one_ereal`, `not_tendsto_raabe_of_ratio_one_and_log_div`, `not_tendsto_mul_div_partialSum1_of_ratio_one_and_log_div`, `not_tendsto_mul_div_tailSum1_of_ratio_one_and_log_div`, `tendsto_mul_div_partialSum1_of_raabe`, `summable_and_tendsto_mul_div_tailSum1_of_raabe`, `tendsto_rpow_one_sub_mul_div_tsum_of_raabe`, `not_tendsto_inv_sq_tail_remark9_formula`, `isRegularlyVarying_partialSum1_natFloor` |

## Formalization Notes

Every main positive theorem, lemma, proposition, corollary, remark, and conjecture in `arXiv:2609.30648v1` (`main__1_.tex`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Six localized source edge cases were identified, accompanied in Lean by explicit counterexamples and sharp repairs:

1. **Theorem 3 (`main__1_.tex:170`) and Conjecture 4 (`main__1_.tex:185-187`) in `arXiv:2609.30648v1`:**
   - The final sentence of Theorem 3 (`main__1_.tex:170`) reads: *"If Condition B fails, then the speed is $v_L = 0$, and consequently $s_w > 1$."* As noted by the authors at `main__1_.tex:180-181`, failure of Condition B does not force zero speed or $s_w > 1$ in non-i.i.d. environments: `theorem3_erratum_counterexample` constructs an independent environment ($r_n = 1/2$ with probability $1/(n+2)^2$ and $r_n = 2$ otherwise) satisfying Condition A, $s_w = 1/2 < 1$, and $\neg\,\mathrm{HasCondB}$, yet having quenched and annealed speed $v_L = 1/3 > 0$; and `theorem3_cascade_s_w_one` formalizes the multiplicative cascade at `main__1_.tex:183`, which satisfies Condition A and $\neg\,\mathrm{HasCondB}$ with $s_w = 1$ (not $s_w > 1$) and $v_L = 0$. The sharp zero-speed repair `theorem3_zero_speed_repaired` establishes $v_L = 0$ a.s. whenever $\mathbb{Q}(1 - \varepsilon \le r_k^{-1}) \to 1$ for every $\varepsilon \in (0, 1)$.
   - In Conjecture 4 (`main__1_.tex:186`), the literal phrase *"under conditions A and B"* is incompatible with $s_w = 1$, since Condition B implies $s_w < 1$ (`not_hasMeanInvRatio_one_of_hasCondB`); `HalfLineLogScaleSpeedPhaseTransitionConjecture` captures the intended Condition A regime illustrated at `main__1_.tex:183`.

2. **Theorem 6 (`main__1_.tex:211`) in `arXiv:2609.30648v1`:**
   - The final sentence of Theorem 6 (`main__1_.tex:211`) reads: *"The speed $v_{Tw} = 0$ when $s_{Tw} \ge 1$."* Condition B$'$ implies $s_{Tw} = s_T s_w < 1$ (`theorem4_condBPrime_vacuous_ge_one`), and dropping Condition B$'$ still does not make $s_{Tw} \ge 1$ sufficient for zero speed in non-i.i.d. environments (`theorem4_erratum_counterexample` has $d_n^+ \equiv 1$, $s_{Tw} = 5/2 > 1$, and speed $v_{Tw} = 1/3 > 0$). The sharp general repair `theorem4_zero_speed_repaired` proves $v_{Tw} = 0$ a.s. under $(\mathbb{P} \times \mathbb{Q})(1 - \varepsilon \le (d_k^+ r_{k+1})^{-1}) \to 1$ for all $\varepsilon \in (0, 1)$. (In Corollary 5, `main__1_.tex:193`, integrality $d_n^+ \ge 1$ does force $s_T \ge 1 \Rightarrow s_T = 1$ and $\mathbb{P}(d_n^+ = 1) \to 1$, so $v_T = 0$ holds unconditionally via `cor1_rsst_zero_speed_of_one_le`.)

3. **Extended-real indeterminate sum (`main__1_.tex:141-147`) in `arXiv:2609.30648v1`:**
   - Because Lean's `EReal` totalizes $(\top : \mathrm{EReal}) + \bot = \bot < 1$, whereas an exponentially growing tree ($\gamma = \top$) with exponentially decaying weights ($\alpha = \bot$) is transient (`not_isRecurrent_rsst_top_add_bot`), Theorem 2 (`theorem2_bpvet_rwre`) and Remark 2 (`rsst_rwre_type_dichotomy`) include the natural well-definedness guard $\neg(\gamma = \top \land \alpha = \bot)$ (automatically satisfied when $\alpha > 0$ in Theorem 1).

4. **Boundary convention in Lemma 9 / Eq. (3.4) (`main__1_.tex:341, 347`) in `arXiv:2609.30648v1`:**
   - The $j = 0$ summand in the variance identity at `main__1_.tex:341` references $1/r_0$, which vanishes under the paper's convention $w_{-1} = 0$ (`main__1_.tex:347`, `varCross_eq_sum_prod`, `variance_crossingTime_eq_varCross`).

5. **Appendix Lemma 16 part (f) (`main__1_.tex:650`) in `arXiv:2609.30648v1`:**
   - For $a_n > 0$ with $a_{n+1} / a_n \to L < 1$, $a_{n+1} / \sum_{k=n}^\infty a_k \to L(1 - L)$ (`tendsto_succ_div_tsum_of_lt_one`) rather than $(1 - L)/L$ (disproved for $a_n = (1/2)^n$ in `not_tendsto_half_pow_succ_div_tsum`), whereas $(1 - L)/L$ is the limit of $a_n / \sum_{k=n+1}^\infty a_k$ for $0 < L < 1$ (`tendsto_div_tsum_succ_of_Ioo`).

6. **Appendix Lemma 20 (`main__1_.tex:851-858`) and Remark 9 (`main__1_.tex:873`) in `arXiv:2609.30648v1`:**
   - The hypotheses $a_{n+1}/a_n \to 1$ and $\log a_n / \log n \to L$ alone do not imply Raabe's limit $n(a_{n+1}/a_n - 1) \to L$ in part (a) (`not_tendsto_raabe_of_ratio_one_and_log_div`) or parts (b)–(c) (`not_tendsto_mul_div_partialSum1_of_ratio_one_and_log_div`, `not_tendsto_mul_div_tailSum1_of_ratio_one_and_log_div`), whereas Raabe's condition yields parts (a)–(c) (`tendsto_ratio_one_and_log_div_of_raabe`, `tendsto_mul_div_partialSum1_of_raabe`, `summable_and_tendsto_mul_div_tailSum1_of_raabe`) and regular variation yields part (b) for $L > -1$ (`tendsto_mul_div_partialSum1_of_isRegularlyVarying_natFloor`).
   - In the weighted tail remark (Remark 9) at `main__1_.tex:873` for $L < -1$ and $c \ge 0$ (or $L - c < -1$), the limit of $n^{1-c} a_n / \sum_{k=n}^\infty k^{-c} a_k$ under Raabe's condition is $-1 + c - L$ (`tendsto_rpow_one_sub_mul_div_tsum_of_raabe`) rather than $-1 - c - L$ (disproved for $a_n = n^{-2}$, $c = 1$ in `not_tendsto_inv_sq_tail_remark9_formula`).

## Source & Attribution

- **Title**: *Random walk in a non-homogeneous random environment on some random trees and the non-negative integers*
- **Author(s)**: Tamer Oraby, András Telcs
- **Copyright**: Copyright © 2026 Tamer Oraby, András Telcs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.30648 (`arXiv:2609.30648v1`); arXiv math.PR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
