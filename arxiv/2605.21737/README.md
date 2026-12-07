# Escaping Chaos in Random Multiplicative Functions (`arXiv:2605.21737v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Max Wenqiang Xu, *Escaping Chaos in Random Multiplicative Functions* (`arXiv:2605.21737v2`), carried out strictly inside `namespace Papers.arxiv_2605_21737`.

## Source & Attribution

- **Title**: *Escaping Chaos in Random Multiplicative Functions*
- **Author(s)**: Max Wenqiang Xu
- **Copyright**: Copyright © 2026 Max Wenqiang Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.21737v2 (`arXiv:2605.21737v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations, types, definitions, lemmas, theorems, and non-vacuity witnesses reside inside `namespace Papers.arxiv_2605_21737` and are verified with zero `sorry`s.

- **Remark 3(1)–(3) (`main.tex:181-188`)**:
  - **Remark 3(1) (`main.tex:183`)**: Formalized in `Remarks.lean` (`remark_one_threshold_exists`, `remark_one_threshold_most_sets`, `remark_one_density_threshold`), establishing that among achievable density sequences with $\rho_N N \to \infty$, $\rho_N \to 0$ is necessary and sufficient for the standard $|A_N|^{-1/2}$-normalized CLT.
  - **Remark 3(2) (`main.tex:184, 245-246`)**: Formalized in `Remarks.lean` via the exact $L^1$ complement bound (`remark_two_l1_complement_bound`), simultaneous weak-limit equivalence with the full sum (`remark_two_same_limit_of_complement_isLittleO`, `remark_two_same_limit_iff`), $L^1$ divergence of Theorem 2's normalization (`remark_two_l1_blowup`), failure of $\mathcal{CN}(0, 1)$ at $|A_N|^{-1/2}$ and $N^{-1/2}$ (`remark_two_sqrtN_not_stdComplexGaussian`), and necessity and sufficiency of $(1 - \rho_N)^{-1} = o((\log\log N)^{1/2})$ for $L^1$ vanishing of the recentering remainder (`remark_two_shift_l1_tendsto_zero_iff`). The paper's prose in Remark 3(2) also cites Gorodetsky–Wong (`arXiv:2508.12956`) and Harper–Soundararajan–Xu (`[HSX]`, in preparation) regarding non-Gaussianity of the optimally normalized full sum; because those references are unrefereed/unpublished, Remark 3(2) is formalized here directly via the weak-limit equivalence for general target laws, Harper's $L^1$ lower bound, and Theorem 1.
  - **Remark 3(3) (`main.tex:185`)**: A purely literary pointer to `[HSX]` on short intervals $[x, x + y]$, with no formal statement or proof in `main.tex`.

## Axioms

- **Foundational modules proved strictly under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):
  `Defs`, `PrimeShells`, `PrimeShellBounds`, `SmoothPairsAndDivisors`, `WeightedMartingaleCLT`, `QuadrupleMoments`, and `BernoulliMoments`. In particular, the weighted Soundararajan–Xu McLeish martingale central limit theorem (`tendstoInDistribution_of_weighted_conditions`), smooth-number divisor bounds, quadruple correlation concentration bounds (Equations (10)–(11)), and Bernoulli moment identities are proved in full from `Mathlib`, `TauCeti`, and `PaperLib` martingale/Fourier foundations under standard Lean axioms.
- **Published external pillar (`@[megatheorem]`)**:
  `Theorem1`, `Theorem2`, `Remarks`, and `Witnesses` additionally depend on one peer-reviewed published external theorem from `PaperLib.NumberTheory.SteinhausMultiplicative.AsymptoticPillars`:
  - `SteinhausMultiplicative.harper_steinhaus_first_moment_bounds` — A. J. Harper, *Moments of random multiplicative functions, I: Low moments, better than squareroot cancellation, and critical multiplicative chaos*, Forum of Mathematics, Pi 8 (2020), e1, Theorem 1 (used via its corollaries `steinhausIntervalMoment_bounds_from_three` and `tendsto_steinhausIntervalMoment_div_sqrt_zero`).

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `Papers/arxiv_2605_21737/Defs.lean` | Product Haar structure on `ℕ → Circle`, `IsSteinhausRMF`, `stdComplexGaussianMeasure` directional projections, `subsetOfIndicators`, `bernoulliSubsetMeasure`, `centeredWeight`, and exact moments (`main.tex` §1, Heuristic, §2) |
| `Papers/arxiv_2605_21737/PrimeShells.lean` | Prime shells `primeShell` via `Nat.maxPrimeFac`, `primeCoordFiltration`, and exact four-tuple $L^2$/$L^4$ Parseval identities (`main.tex:254-261`) |
| `Papers/arxiv_2605_21737/PrimeShellBounds.lean` | Smooth-number divisor bounds and Soundararajan–Xu same-shell four-tuple counting (`sameShellLindCount`, `main.tex:272-276`) |
| `Papers/arxiv_2605_21737/SmoothPairsAndDivisors.lean` | Smooth factorization shells, diagonal Rankin decay, quadruple dichotomy (`crossTuples`, `crossDiagTuples`, `crossOffTuples`), pairing rigidity (`IsPairedQuadruples`), and $N^{2+\varepsilon}$ / $N^{1+\varepsilon}$ divisor bounds (`main.tex:276-281`) |
| `Papers/arxiv_2605_21737/Theorem1.lean` | Weighted $L^2$ Parseval identity and Theorem 1 (`theorem_main_steinhausChar`, `theorem_main`, `theorem_main_isLittleO`; `main.tex:169-172, 225-236`) |
| `Papers/arxiv_2605_21737/WeightedMartingaleCLT.lean` | Complete proof of the weighted Soundararajan–Xu McLeish martingale CLT (`tendstoInDistribution_steinhausChar_of_weighted_conditions`, `tendstoInDistribution_of_weighted_conditions`; `main.tex:250-261`) |
| `Papers/arxiv_2605_21737/QuadrupleMoments.lean` | Second-moment concentration bounds for `crossCorrelationSum` and `sameShellLindSum` (`main.tex:268-274`, Equations (10)–(11)) |
| `Papers/arxiv_2605_21737/BernoulliMoments.lean` | Heuristic product-space variance (`integral_prod_bernoulli_steinhaus_sum_sq`), conditional moments (`main.tex:195-207`), shell-diagonal concentration, and uniform counting bound |
| `Papers/arxiv_2605_21737/Theorem2.lean` | Concentration of Bernoulli subset statistics, weighted-sum CLT (`theorem_two_weighted_most_sets`), Theorem 2 (`theorem_two_most_sets`, `theorem_two_exists`; `main.tex:174-179, 238-282`), and heuristic joint CLT (`heuristic_joint_tendstoInDistribution`; `main.tex:209-210`) |
| `Papers/arxiv_2605_21737/Remarks.lean` | Remark 3(1)–(2) (`remark_one_*`, `remark_two_*`; `main.tex:183-184, 245-246`) |
| `Papers/arxiv_2605_21737/Witnesses.lean` | Non-vacuity and sharpness witnesses: prime set (`primeSubset`, `theorem_one_prime_witness`; `main.tex:165`), constant and critical densities (`theorem_two_half_density_witness`, `theorem_two_critical_density_witness`), vanishing density (`remark_one_vanishing_density_witness`), and super-dense $L^1$ blow-up (`remark_two_sharpness_witness`) |

## Main Declarations (`namespace Papers.arxiv_2605_21737`)

- `IsSteinhausRMF`, `isSteinhausRMF_steinhausChar`, `bernoulliSubsetMeasure`, `centeredWeight`
- `theorem_main_steinhausChar`, `theorem_main`, `theorem_main_isLittleO`
- `tendstoInDistribution_of_weighted_conditions`
- `integral_prod_bernoulli_steinhaus_sum_sq`, `integral_centeredWeight_fixed`, `integral_centeredWeight_fixed_sq`
- `theorem_two_weighted_most_sets`, `theorem_two_most_sets`, `theorem_two_exists`, `heuristic_joint_tendstoInDistribution`
- `remark_one_threshold_exists`, `remark_one_threshold_most_sets`, `remark_one_density_threshold`
- `remark_two_l1_complement_bound`, `remark_two_same_limit_of_complement_isLittleO`, `remark_two_same_limit_iff`, `remark_two_l1_blowup`, `remark_two_sqrtN_not_stdComplexGaussian`, `remark_two_shift_l1_tendsto_zero_iff`
- `theorem_one_prime_witness`, `theorem_two_half_density_witness`, `theorem_two_critical_density_witness`, `remark_one_vanishing_density_witness`, `remark_two_sharpness_witness`
