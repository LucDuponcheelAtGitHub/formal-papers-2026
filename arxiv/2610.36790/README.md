# Laws of the Iterated Logarithm for the Range of Once-Reinforced Random Walk on $\mathbb{Z}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2610.36790v1` inside `namespace Papers.arxiv_2610_36790`.

## Formalization Notes

**Paper**: Ze-Chun Hu, Renming Song, and Li Wang, *Laws of the iterated logarithm for the range of once-reinforced random walk on $\mathbb{Z}$*, `arXiv:2610.36790v1` (https://arxiv.org/abs/2610.36790).

None.

## Source & Attribution

- **Title**: *Laws of the iterated logarithm for the range of once-reinforced random walk on $\mathbb{Z}$*
- **Author(s)**: Ze-Chun Hu, Renming Song, Li Wang
- **Copyright**: Copyright © 2026 Ze-Chun Hu, Renming Song, Li Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.36790 (`arXiv:2610.36790v1`, version `arXiv:2610.36790v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, main theorems, and mathematical comparison remarks of `arXiv:2610.36790v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or unproved conjecture hypotheses.

For any once-reinforced random walk $X = (X_n)_{n \ge 0}$ on $\mathbb{Z}$ started at $0$ with reinforcement parameter $c > 0$ (`IsOnceReinforcedWalk P c X`), let $M_n = \max_{0 \le j \le n} X_j$, $m_n = \min_{0 \le j \le n} X_j$, $R_n = M_n - m_n$, and $S_k = \inf\{n \ge 0 : R_n = k\}$. Both main fluctuation laws are established almost surely (together with explicit `EReal` and `IsBoundedUnder`/`IsCoboundedUnder`-guarded `ℝ` formulations, and instantiated jointly on the canonical product-space realization `canonicalORRWWalk` under `canonicalORRWMeasure c`):

1. **Chung-type law of the iterated logarithm (Theorem 1.1)**:
   $$\liminf_{n \to \infty} \frac{R_n}{\sqrt{n / \log \log n}} = \frac{\pi}{\sqrt{2}} \quad \text{a.s.}$$
2. **Hartman–Wintner law of the iterated logarithm (Theorem 1.2)**:
   $$\limsup_{n \to \infty} \frac{c R_n}{\sqrt{2 n \log \log n}} = 1 \quad \text{a.s.}$$
3. **Half-line comparison (Remarks 1.1, 1.2, and 2.3)**: For any reflected once-reinforced random walk on $\mathbb{Z}_+$ (`IsReflectedOnceReinforcedWalk P c X`, instantiated jointly on `canonicalReflectedORRWWalk` under `canonicalORRWMeasure c`) with $c > 0$ and hitting times $T_n^+ = \inf\{k \ge 0 : X_k = n\}$, the closed-form hyperbolic and trigonometric generating functions of Remark 2.3 yield both the half-line Chung-type LIL
   $$\liminf_{n \to \infty} \frac{M_n}{\sqrt{n / \log \log n}} = \frac{\pi}{\sqrt{8}} \quad \text{a.s.}$$
   (extending Serlet's $c \ge 1$ regime to all $c > 0$) and the half-line Hartman–Wintner LIL
   $$\limsup_{n \to \infty} \frac{c M_n}{\sqrt{2 n \log \log n}} = 1 \quad \text{a.s.}$$

## Module Map & Source Correspondence

| Module | Contents | Source Correspondence (`arXiv:2610.36790v1`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2610_36790/Defs.lean` | `runningMax`, `runningMin`, `rangeWalk`, `invRange`, `rangeIncrement`, `orrwUpProb`, `IsOnceReinforcedWalk`, `canonicalORRWMeasure`, `canonicalORRWWalk`, `isOnceReinforcedWalk_canonical` | Section 1, Equations (1.1)–(1.2) |
| `Papers/arxiv_2610_36790/MonotoneInversion.lean` | Pathwise and almost-sure monotone inversion between `(S_k)` and `(R_n)` in `ℝ` and `EReal` (`liminf_rangeWalk_of_limsup_invRange_of_ae`, `limsup_rangeWalk_of_liminf_invRange_of_ae`) | Section 2, Lemma 2.4 |
| `Papers/arxiv_2610_36790/InverseRangeDecompBase.lean` | `ssrwMeasure`, `ssrwWalk`, `ssrwExitTime`, product excursion space `orrwExcursionMeasure`, `(excursionY, excursionTau, excursionRep)`, and boundary stay-exit recurrence `qStay` | Section 2, Lemma 2.1 (excursion carrier) |
| `Papers/arxiv_2610_36790/InverseRangeDecomp.lean` | Almost-sure finiteness of `S_k`, `ae_invRange_eq_one_add_sum`, `iIndepFun_rangeIncrement`, `identDistrib_rangeIncrement`, `identDistrib_rangeIncrement_seq`, `measureReal_rangeIncrement_ge` | Section 2, Lemma 2.1, Equations (2.1)–(2.2) |
| `Papers/arxiv_2610_36790/ExitTimeSpectral.lean` | Killed transition kernel `killedSSRWMatrix`, orthonormal Dirichlet basis `dirichletMode`, spectral power identity, and exit-time tail bound `ssrw_exitTime_tail_ge` | Section 3.3, Lemma 3.4 |
| `Papers/arxiv_2610_36790/AnalyticEstimates.lean` | Closed-form generating products, uniform trigonometric bound, `tanh_integral_sub_sum_bounds`, hyperbolic log-asymptotics, Taylor bounds, and `n^n` subsequence asymptotics | Sections 3.2, 4.2, and 4.3 |
| `Papers/arxiv_2610_36790/GeneratingFunctions.lean` | `excursionY_pmf`, `iIndepFun_excursionY_sum_excursionTau`, stopped martingale expectations, `phiGenFun_eq`, `integrable_sec_pow_invRange`, `psiGenFun_eq`, block MGF | Section 2, Lemma 2.2; Section 4.3 (Lemma 4.4 MGF) |
| `Papers/arxiv_2610_36790/ChungLower.lean` | `ssrwMeasure_exitTime_tail_ge`, `IsOnceReinforcedWalk.le_limsup_ereal_invRange`, `IsOnceReinforcedWalk.le_limsup_invRange_of_isBoundedUnder` | Section 3.3, Lemma 3.4 and Proposition 3.2 |
| `Papers/arxiv_2610_36790/ChungLIL.lean` | `IsOnceReinforcedWalk.exists_psiGenFun_uniform_bound`, `limsup_invRange_le`, `limsup_invRange_eq`, `chung_lil_range`, `serletBeta` identities | Section 1 (Theorem 1.1, Remark 1.1), Section 3 (Proposition 3.1, Lemma 3.3) |
| `Papers/arxiv_2610_36790/TiltedDeviations.lean` | `log_phiGenFun_sub_two_mul_log_cosh_isLittleO`, `le_liminf_ereal_invRange`, `blockInvRange`, `blockLogMGF`, `tiltedBlockMeasure`, `exists_tiltedBlockMeasure_tail_bounds`, `tendsto_tiltedBlockMeasure_window_one` | Section 4.1–4.3 (Proposition 4.1, Lemmas 4.3, 4.4, 4.5) |
| `Papers/arxiv_2610_36790/HartmanWintnerLIL.lean` | `liminf_invRange_le`, `liminf_invRange_eq`, `hartman_wintner_lil_range`, `ssrw_range_lils`, `pathMin_eq_zero_of_nonneg`, `canonical_orrw_chung_and_hartman_wintner_lil` | Section 1 (Theorem 1.2), Section 4 (Proposition 4.2) |
| `Papers/arxiv_2610_36790/ReflectedHalfLineAnalytic.lean` | `phiHalfLineClosedProd`, `phiHalfLineBlockClosedProd`, `log_phiHalfLineClosedProd_add_mul_isLittleO`, `log_phiHalfLineBlockClosedProd_add_mul_isLittleO` | Section 1 (Remark 1.2) and Section 2 (Remark 2.3) |
| `Papers/arxiv_2610_36790/ReflectedHalfLineWalk.lean` | `reflectedORRWUpProb`, `IsReflectedOnceReinforcedWalk`, `ae_nonneg`, `ae_runningMin_eq_zero`, `ae_rangeWalk_eq_runningMax`, `reflectedHitTime`, `reflectedIncrement` | Section 1 (Remarks 1.1–1.2) and Section 2 (Remark 2.3) |
| `Papers/arxiv_2610_36790/ReflectedHalfLineCanonical.lean` | `reflectedStateFromWalk`, `isReflectedOnceReinforcedWalk_of_isOnceReinforcedWalk`, `canonicalReflectedORRWWalk`, `isReflectedOnceReinforcedWalk_canonical` | Canonical realization of reflected ORRW on `ℤ₊` |
| `Papers/arxiv_2610_36790/ReflectedHalfLineDecomp.lean` | `ae_forall_exists_hit`, `ae_reflectedHitTime_eq_invRange`, `ae_reflectedHitTime_eq_one_add_sum`, `iIndepFun_reflectedIncrement`, `identDistrib_reflectedHitTime`, `measureReal_reflectedIncrement_ge` | Section 2, Remark 2.3 (half-line excursion decomposition) |
| `Papers/arxiv_2610_36790/ReflectedHalfLineGenFun.lean` | `psiHalfLineClosedProd`, `exists_psiHalfLineClosedProd_uniform_bound`, `integral_inv_cosh_pow_reflectedHitTime`, `integral_inv_cosh_pow_reflectedHitTime_sub`, `integral_inv_cos_pow_reflectedHitTime` | Section 2, Remark 2.3, Equations (2.5)–(2.6) |
| `Papers/arxiv_2610_36790/ReflectedHalfLineChung.lean` | `measureReal_reflectedIncrement_ge_cos_pow`, `limsup_reflectedHitTime_eq`, `halfLine_chung_lil_runningMax`, `halfLine_chung_lil_runningMax_of_serletBeta`, `halfLine_chung_lil_canonical` | Section 1, Remark 1.1 (`π / √8` for all `c > 0`) |
| `Papers/arxiv_2610_36790/ReflectedHalfLineTilted.lean` | `log_phiHalfLine_add_mul_isLittleO`, `le_liminf_ereal_reflectedHitTime`, `blockLogMGF_add_mul_isLittleO`, `exists_tiltedBlockMeasure_tail_bounds`, `tendsto_tiltedBlockMeasure_window_one` | Section 1, Remark 1.2 (lower envelope and tilted concentration) |
| `Papers/arxiv_2610_36790/ReflectedHalfLineHartmanWintner.lean` | `liminf_reflectedHitTime_eq`, `halfLine_hartman_wintner_lil_runningMax`, `halfLine_ssrw_runningMax_lils`, `halfLine_hartman_wintner_lil_canonical`, `canonical_reflected_orrw_lils` | Section 1, Remark 1.2 (`limsup c M_n / √(2 n log log n) = 1`) |
| `Papers/arxiv_2610_36790.lean` | Top-level umbrella exporting all modules of `Papers.arxiv_2610_36790` | Full paper |
