# Formalization of *The range of once-reinforced random walk on the half-line* (`arXiv:2602.10721v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Zechun Hu, Ting Ma, Renming Song, Li Wang, *The range of once-reinforced random walk on the half-line* (`arXiv:2602.10721v2`, submitted 2026-03-06, `Hu-Ma-Song-Wang-3-6-1.tex`).

### 1. Error-rate factor `(1 + o(t))` vs `(1 + o(1))` in `(3.5)` (source label `4.10`)

- **Source location**: Section 3 (`Hu-Ma-Song-Wang-3-6-1.tex`, lines 492–496, equation `(3.5)`, source label `4.10`).
- **Note**: In the proof of Proposition 2.5 (source label `pro-3.5`), equation `(3.5)` writes

  $$H_{\ell}(1 - t)\, t^{(\ell + 3) / 2} = K_{\ell} \cdot (1 + o(t)) \quad \text{as } t \to 0^+,$$

  whereas the Riemann-sum discretization step $\sqrt{2t}$ and the $O(\sqrt{2t})$ log-product remainder actually produce a leading correction of order $\sqrt{t}$ rather than $o(t)$ (the intended factor is $1 + o(1)$, i.e., $\lim_{t \to 0^+} H_{\ell}(1 - t) t^{(\ell + 3) / 2} = K_{\ell}$).
- **Impact on paper results**: None. Proposition 2.5, Theorem 1.1, and Remark 1.3 depend only on the leading asymptotic $H_{\ell}(1 - t) t^{(\ell + 3) / 2} \to K_{\ell}$ as $t \to 0^+$ (proved unconditionally in `Papers.arxiv_2602_10721.IsORRW.isEquivalent_hFun`).
- **Counterexample in Lean**: [`Papers/arxiv-2602.10721/Errata.lean`](Papers/arxiv_2602_10721/Errata.lean) proves for `c = 1` and `ℓ = 0` that for every `IsORRW 1 P ℱ X` (and specifically for the canonical path law `orrwLaw 1` and coordinate process `orrwCoord`), $H_0(1 - t) t^{3 / 2} - K_0 \le -(1 / 4) \sqrt{t}$ for all sufficiently small $t > 0$, giving a counterexample to the `o(t)` remainder bound:
  - `Papers.arxiv_2602_10721.IsORRW.errata_4_10_not_littleO_t`
  - `Papers.arxiv_2602_10721.errata_4_10_not_littleO_t`

## Source & Attribution

- **Title**: *The range of once-reinforced random walk on the half-line*
- **Author(s)**: Zechun Hu, Ting Ma, Renming Song, Li Wang
- **Copyright**: Copyright © 2026 Zechun Hu, Ting Ma, Renming Song, Li Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.10721 (`arXiv:2602.10721v2`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes the entire mathematical content of *The range of once-reinforced random walk on the half-line* (`arXiv:2602.10721v2`, source `Hu-Ma-Song-Wang-3-6-1.tex`), including:

- the filtration-adapted once-reinforced random walk (ORRW) `IsORRW c P ℱ X` on `ℕ` with parameter `c > 0`, together with the canonical Markov chain construction `orrwLaw c` on `ℕ → ℕ` and conditional-expectation characterization `isORRW_of_condExp`;
- the excursion decomposition of range waiting times (`T_i = 1 + ∑_{j=0}^{Y_i-1} (1 + τ_i^j)`), the geometric retry law `Y_i ~ Geo(1/(1+c))`, and the conditional/unconditional excursion generating functions (Section 2, `(2.1)`);
- the Hardy–Littlewood monotone Tauberian theorem (Theorem 2.1, `(2.2)`), including a complete reduction to the Karamata Tauberian infrastructure;
- the reflected simple symmetric random walk hitting-time generating function (Lemma 2.2, `(2.3)`–`(2.4)`);
- the waiting-time and range hitting-time generating functions (Lemma 2.3, `(2.15)`), the factorial-moment generating function identity (Lemma 2.4, `(2.17)`), and the dominated-convergence Riemann-step asymptotic (Proposition 2.5, Section 3, `(3.4)`–`(3.5)`);
- the asymptotic behavior of all moments of the running maximum `R_n` and range cardinality `|ℛ_n| = R_n + 1` (Theorem 1.1), together with the exact `c = 1` evaluations (Remark 1.3, `J_1(1) = π/2` and `J_2(1) = 2G`) and the equivalence between the `c = 1` ORRW and the reflected simple symmetric random walk at `0`;
- a formalization note and counterexample (`Errata.lean`) for the `(1 + o(t))` remainder term written in `(3.5)` (see `## Formalization Notes`).

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — no `sorry`, no `admit`, and no custom axioms.

## Section-to-Module Map

| Source location (`Hu-Ma-Song-Wang-3-6-1.tex`) | Lean 4 module | Key declarations |
|---|---|---|
| Section 1, `(1.2)` | [`Papers/arxiv-2602.10721/ORRW.lean`](Papers/arxiv_2602_10721/ORRW.lean) | `runningMax`, `rangeSet`, `rangeSet_card`, `orrwPairKernel`, `orrwLaw`, `IsORRW`, `isORRW_of_condExp` |
| Section 1, Theorem 1.1 | [`Papers/arxiv-2602.10721/Asymptotics.lean`](Papers/arxiv_2602_10721/Asymptotics.lean), [`Papers/arxiv-2602.10721/Main.lean`](Papers/arxiv_2602_10721/Main.lean) | `IsORRW.tendsto_moment_div_sqrt_pow`, `IsORRW.isEquivalent_moment_runningMax`, `IsORRW.isEquivalent_moment_rangeSet_card`, `orrwLaw_isEquivalent_moment_runningMax` |
| Section 1, Remark 1.3 | [`Papers/arxiv-2602.10721/GenFunAsymptotics.lean`](Papers/arxiv_2602_10721/GenFunAsymptotics.lean), [`Papers/arxiv-2602.10721/Asymptotics.lean`](Papers/arxiv_2602_10721/Asymptotics.lean), [`Papers/arxiv-2602.10721/Main.lean`](Papers/arxiv_2602_10721/Main.lean) | `catalanConstant`, `JConst_one_one`, `JConst_one_two`, `IsORRW.isReflectedSSWalk_c_one`, `IsReflectedSSWalk.isORRW_one`, `IsORRW.isEquivalent_first_moment_c_one`, `IsORRW.isEquivalent_second_moment_c_one` |
| Section 2, `(2.1)` | [`Papers/arxiv-2602.10721/ORRWExcursions.lean`](Papers/arxiv_2602_10721/ORRWExcursions.lean), [`Papers/arxiv-2602.10721/ORRW.lean`](Papers/arxiv_2602_10721/ORRW.lean) | `rangeHitTime`, `rangeWaitTime`, `levelVisitTime`, `excursionTime`, `retryCount`, `IsORRW.rangeWaitTime_eq_one_add_sum_excursions_ae`, `IsORRW.hasLaw_retryCount`, `IsORRW.excursionTime_pgf_on_attempt` |
| Section 2.1, Theorem 2.1, `(2.2)` | [`Papers/arxiv-2602.10721/Tauberian.lean`](Papers/arxiv_2602_10721/Tauberian.lean) | `tauberian_hardyLittlewood_monotone`, `tauberian_hardyLittlewood_partialSum` |
| Section 2.1, Lemma 2.2, `(2.3)`–`(2.4)` | [`Papers/arxiv-2602.10721/ReflectedWalkGenFun.lean`](Papers/arxiv_2602_10721/ReflectedWalkGenFun.lean) | `rParam`, `reflectedWalkGenFun`, `reflectedWalkKernel`, `IsReflectedSSWalk`, `reflectedWalk_hitTime_pgf` |
| Section 2.2, Lemma 2.3, `(2.15)` | [`Papers/arxiv-2602.10721/ORRW.lean`](Papers/arxiv_2602_10721/ORRW.lean) | `IsORRW.rangeWaitTime_pgf`, `IsORRW.rangeHitTime_pgf`, `reflected_excursion_pgf` |
| Section 2.2, Lemma 2.4, `(2.17)` | [`Papers/arxiv-2602.10721/Asymptotics.lean`](Papers/arxiv_2602_10721/Asymptotics.lean) | `hFun`, `IsORRW.integral_risingProd_runningMax_eq_sum`, `IsORRW.hFun_eq_hSeriesRHS` |
| Section 2.2 & Section 3, Proposition 2.5, `(2.18)`, `(3.1)`–`(3.5)` | [`Papers/arxiv-2602.10721/ReflectedWalkGenFun.lean`](Papers/arxiv_2602_10721/ReflectedWalkGenFun.lean), [`Papers/arxiv-2602.10721/GenFunAsymptotics.lean`](Papers/arxiv_2602_10721/GenFunAsymptotics.lean), [`Papers/arxiv-2602.10721/Asymptotics.lean`](Papers/arxiv_2602_10721/Asymptotics.lean) | `GFun`, `phiFun`, `fFun`, `JConst`, `KConst`, `KConst_mul_gamma_ratio`, `tendsto_hSeriesRHS_nhdsGT_zero`, `IsORRW.isEquivalent_hFun` |
| Section 3, `(3.5)` note | [`Papers/arxiv-2602.10721/Errata.lean`](Papers/arxiv_2602_10721/Errata.lean), `## Formalization Notes` | `IsORRW.errata_4_10_not_littleO_t`, `errata_4_10_not_littleO_t` |
| Root umbrella & canonical instance | [`Papers/arxiv-2602.10721.lean`](Papers/arxiv_2602_10721/), [`Papers/arxiv-2602.10721/Main.lean`](Papers/arxiv_2602_10721/Main.lean) | `orrwCoord`, `isORRW_orrwCoord`, `orrwLaw_*`, `IsReflectedSSWalk.isEquivalent_*` |
