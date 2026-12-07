# Expanding groups with large diameter

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Expanding groups with large diameter*
- **Authors**: Sean Eberhard and Luca Sabatini
- **Copyright**: Copyright © 2026 Sean Eberhard and Luca Sabatini (retained under CC BY 4.0)
- **Source**: arXiv preprint [`arXiv:2602.13582v1`](https://arxiv.org/abs/2602.13582) (`math.GR`, `2026-02-14`, `exp-diambound.tex`)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided without warranties; see Section 5 of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2602_13582.lean`, `Papers/arxiv_2602_13582/*.lean`, and `README.md`, including `## Formalization Notes`) is an AI-generated adaptation translated from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, and negative question resolutions of `arXiv:2602.13582v1` (`exp-diambound.tex`) in `namespace Papers.arxiv_2602_13582`:

- **Core definitions (`Papers.arxiv_2602_13582.Defs`)**: deleted permutation submodule $V_0(n,p) \le (\mathbb{Z}/p\mathbb{Z})^n$, additive character $e_p(x)$, permutational exponential sums $\lambda_{v,w}$ and $\lambda_v(u)$, uniform counting probability on $V_0$, permutation automorphism action, and the semidirect product group $G_{n,p} = V_0(n,p) \rtimes S_n$, together with canonical carrier aliases for Cayley multigraphs, spectral gaps, expanders, and Kazhdan constants.
- **Permutational exponential sums (`ExponentialSumsTail`, `ExponentialSumsSwitching`)**: coordinate-sum cardinality $|V_0(n,p)| = p^{n-1}$, orthogonality of $e_p$, Hoeffding tail bounds (Lemma 4.1, proved directly across $\varepsilon^2 n \le 11$ and $\varepsilon^2 n > 11$), the Cauchy–Schwarz switching inequality (Lemma 4.2), the uniform exponential-sum bound (Theorem 1.3), and an explicit non-degenerate witness at $(n,p) = (100, 2)$.
- **Cayley diameter lower and upper bounds (`DiameterLowerBound`, `DiameterUpperBound`)**: group order $|G_{n,p}| = p^{n-1} n!$, second generating set $Y_{n,p}$ of size at most $3$, connectivity of $\mathrm{Cay}(G_{n,p}, Y_{n,p})$, sharp Lee-metric lower bounds ($\lfloor p/2 \rfloor$ and $\lfloor n/2 \rfloor \lfloor p/2 \rfloor$), word-length upper bounds, and explicit disproofs and counterexamples to the intermediate $\lfloor pn/2 \rfloor$ display on line 175 (see `## Formalization Notes`).
- **Kazhdan-constant reduction and main results (`KazhdanReduction`, `MainTheorem`)**: 1-to-1 recalls of the Section 2 and Section 3.1 Cayley-regularity, connectivity, and Kazhdan-constant inequalities (Lemma 2.1, Lemma 2.2, Lemmas 3.1–3.3, Proposition 3.4), Section 3.2 abelian character diagonalization and spectral-gap reduction on $V_0$, the Section 2 logarithmic diameter bound for expanders, the concrete $(n,p) = (2,5)$ witness, the main theorem (Theorem 1.2), and the negative answers to Pyber–Szabó Question 23 (Question 1.1) and Bajpai–Dona Question 5 (Bajpai–Dona, 2024).

## Formalization Notes

1. **Section 1, line 175 (`exp-diambound.tex`, `arXiv:2602.13582v1`) — intermediate diameter lower bound $\mathrm{diam}(\mathrm{Cay}(G, Y)) \ge \lfloor p n / 2 \rfloor$**:
   - **Mathematical observation**: In Section 1 (`exp-diambound.tex:175`), with $G = V_0 \rtimes S_n$ ($V_0 = \{v \in \mathbb{F}_p^n : \sum_{i=1}^n v_i = 0\}$) and $Y = \{v_{\mathrm{std}}\} \cup T$, where $v_{\mathrm{std}} = (1, -1, 0, \dots, 0)$ and $T = \{(1, 2), (1, 2, \dots, n)\}$, the intermediate display writes $\mathrm{diam}(\mathrm{Cay}(G, Y)) \ge \lfloor p n / 2 \rfloor \ge p$. Because each step along $(v_{\mathrm{std}})^{\sigma}$ alters *two* coordinates by $\pm 1 \pmod p$, each step in $Y$ increases the total $\ell^1$ Lee norm $\sum_{i=1}^n \min(x_i, p - x_i)$ by at most $2$ rather than $1$. Consequently, the Lee-metric diameter of $\mathrm{Cay}(G, Y)$ grows like $\lfloor n/2 \rfloor \lfloor p/2 \rfloor \approx p n / 4$ rather than $\lfloor p n / 2 \rfloor$.
   - **Disproofs and counterexamples in Lean (under standard Lean axioms)**:
     - `Papers.arxiv_2602_13582.not_diam_largeDiamGenFinset_ge_half_mul` (`DiameterUpperBound.lean`) refutes `∀ n p, 2 ≤ n → Nat.Prime p → (p * n) / 2 ≤ diam(Cay(G_{n,p}, Y))` under all standing hypotheses.
     - `Papers.arxiv_2602_13582.dist_mulCayley_largeDiamGenFinset_two_five_lt` and `Papers.arxiv_2602_13582.diam_largeDiamGenFinset_two_five_lt` (`DiameterUpperBound.lean`) exhibit the concrete instance $n = 2$, $p = 5$ ($|G_{2,5}| = 10$), showing $\mathrm{diam}(\mathrm{Cay}(G_{2,5}, Y)) \le \lfloor 5/2 \rfloor + 1 = 3 < 5 = \lfloor 5 \cdot 2 / 2 \rfloor$, paired with the standing-hypothesis non-degeneracy witness `Papers.arxiv_2602_13582.eberhardSabatiniGroup_two_five_witness` (`MainTheorem.lean`).
     - `Papers.arxiv_2602_13582.dist_mulCayley_largeDiamGenFinset_le` and `Papers.arxiv_2602_13582.diam_largeDiamGenFinset_le` (`DiameterUpperBound.lean`) prove the word-length upper bound $\mathrm{diam}(\mathrm{Cay}(G_{n,p}, Y)) \le (n - 1)\lfloor p / 2 \rfloor + 2 n + n^3$, and `Papers.arxiv_2602_13582.dist_mulCayley_largeDiamGenFinset_lt_half_mul` and `Papers.arxiv_2602_13582.diam_largeDiamGenFinset_lt_half_mul_of_gt` deduce $\mathrm{diam}(\mathrm{Cay}(G_{n,p}, Y)) < \lfloor p n / 2 \rfloor$ for all $n \ge 2$ and all primes $p > 2 n^3 + 4 n + 2$.
   - **Sharp repaired bounds and downstream impact**:
     - `Papers.arxiv_2602_13582.half_prime_le_exists_dist_largeDiamGenFinset` and `Papers.arxiv_2602_13582.half_prime_le_diam_largeDiamGenFinset` (`DiameterLowerBound.lean`) prove $\mathrm{diam}(\mathrm{Cay}(G_{n,p}, Y)) \ge \lfloor p / 2 \rfloor$ for all $n \ge 2$ and $p \neq 0$, while `Papers.arxiv_2602_13582.lee_prod_le_exists_dist_largeDiamGenFinset` and `Papers.arxiv_2602_13582.lee_prod_le_diam_largeDiamGenFinset` (`DiameterLowerBound.lean`) prove the sharp total-Lee lower bound $\mathrm{diam}(\mathrm{Cay}(G_{n,p}, Y)) \ge \lfloor n / 2 \rfloor \lfloor p / 2 \rfloor$.
     - Since $\lfloor p / 2 \rfloor$ remains exponential in $n$ when $p \sim e^{cn}$, Theorem 1.2 (`Papers.arxiv_2602_13582.eberhardSabatini_explicit_family` and `Papers.arxiv_2602_13582.eberhardSabatini_expanding_groups_large_diameter` in `MainTheorem.lean`), Question 1.1 (`Papers.arxiv_2602_13582.not_pyber_szabo_question_23`), and Bajpai–Dona Question 5 (`Papers.arxiv_2602_13582.not_bajpai_dona_question_5`) hold without modification and with zero omitted downstream claims.

## Section-to-Module Mapping

| Source location (`exp-diambound.tex`, `arXiv:2602.13582v1`) | Mathematical content | Lean declarations / module |
| :--- | :--- | :--- |
| Section 1, Question 1.1 (lines 131–138) | Negative resolution of Pyber–Szabó Question 23 on polylogarithmic diameter of expanders | `Papers.arxiv_2602_13582.not_pyber_szabo_question_23` (`MainTheorem`) |
| Section 1, Bajpai–Dona Question 5 (lines 140–142) | Negative resolution of Bajpai–Dona Question 5 on polylogarithmic diameter as a group property | `Papers.arxiv_2602_13582.not_bajpai_dona_question_5` (`MainTheorem`) |
| Section 1, Theorem 1.2 (lines 145–152) | Main theorem: sequence $(G_n)$ with expanding $X_n$ and large-diameter $Y_n$ | `Papers.arxiv_2602_13582.eberhardSabatini_explicit_family`, `Papers.arxiv_2602_13582.eberhardSabatini_expanding_groups_large_diameter` (`MainTheorem`) |
| Section 1, lines 162–169 | Semidirect product $G = V_0 \rtimes S_n$ and order $p^{n-1} n!$ | `Papers.arxiv_2602_13582.deletedPermMulAction`, `Papers.arxiv_2602_13582.EberhardSabatiniGroup` (`Defs`), `Papers.arxiv_2602_13582.card_eberhardSabatiniGroup` (`DiameterLowerBound`) |
| Section 1, lines 170–175 | Second generating set $Y = \{v\} \cup T$, sharp Lee-metric lower bounds, and line 175 counterexamples | `Papers.arxiv_2602_13582.largeDiamGenFinset`, `Papers.arxiv_2602_13582.closure_largeDiamGenFinset_eq_top`, `Papers.arxiv_2602_13582.half_prime_le_diam_largeDiamGenFinset`, `Papers.arxiv_2602_13582.lee_prod_le_diam_largeDiamGenFinset` (`DiameterLowerBound`), `Papers.arxiv_2602_13582.not_diam_largeDiamGenFinset_ge_half_mul`, `Papers.arxiv_2602_13582.diam_largeDiamGenFinset_two_five_lt` (`DiameterUpperBound`) |
| Section 1, Theorem 1.3 (lines 186–194) | Permutational exponential-sum bound for $p \le e^{\delta n}$ | `Papers.arxiv_2602_13582.exists_deletedPerm_expSum_bound` (`ExponentialSumsSwitching`) |
| Section 2, lines 214–221 | $2\lvert S\rvert$-regularity, connectivity via $\mathrm{gap} > 0$, and logarithmic diameter bound for expanders | `Papers.arxiv_2602_13582.isRegularOfDegree_cayleyMultigraph`, `Papers.arxiv_2602_13582.spectralGap_pos_iff_connected` (`KazhdanReduction`), `Papers.arxiv_2602_13582.diam_le_log_of_isExpander` (`MainTheorem`) |
| Section 2, Lemma 2.1 (lines 235–244) | Basic Kazhdan constant inequalities (monotonicity, $\le 2$, $\ge \sqrt{2}$, word-power) | `Papers.arxiv_2602_13582.kazhdanConstant_mono`, `Papers.arxiv_2602_13582.kazhdanConstant_le_two`, `Papers.arxiv_2602_13582.sqrt_two_le_kazhdanConstant_univ`, `Papers.arxiv_2602_13582.div_kazhdanConstant_pow_le` (`KazhdanReduction`; `PaperLib.GroupTheory.KazhdanConstant.Basic`) |
| Section 2, Lemma 2.2 (lines 251–260) | de la Harpe–Robertson–Valette comparison $\kappa^2 / (2\lvert S\rvert) \le \mathrm{gap} \le \kappa^2 / 2$ | `Papers.arxiv_2602_13582.kazhdanConstant_sq_bounds_cayleySpectralGap` (`KazhdanReduction`; `PaperLib.GroupTheory.KazhdanConstant.CayleyGap`) |
| Section 3.1, Lemmas 3.1–3.3 (lines 285–326) | Projection of almost-invariant vectors, subgroup bound, normal quotient bound | `Papers.arxiv_2602_13582.isAlmostInvariant_exists_invariant_norm_sub_lt`, `Papers.arxiv_2602_13582.isAlmostInvariant_univ_of_kazhdanConstant_pos`, `Papers.arxiv_2602_13582.kazhdanConstant_subgroup_inter_union_le`, `Papers.arxiv_2602_13582.kazhdanConstant_quotient_le` (`KazhdanReduction`; `PaperLib.GroupTheory.KazhdanConstant.Basic`) |
| Section 3.1, Proposition 3.4 (lines 347–357) | Semidirect product Kazhdan bound $\kappa(N \rtimes H, S \cup T) \ge \frac{\sqrt{2}}{48}\kappa(N, S^H)\kappa(H, T)$ | `Papers.arxiv_2602_13582.semidirectProduct_kazhdanConstant_union_ge` (`KazhdanReduction`; `PaperLib.GroupTheory.KazhdanConstant.Basic`) |
| Section 3.2, lines 379–416 | Abelian character diagonalization on $V_0$ and reduction to Theorem 1.3 | `Papers.arxiv_2602_13582.cayleySpectralGap_deletedPermOrbit_eq`, `Papers.arxiv_2602_13582.kazhdanConstant_eberhardSabatiniGroup_ge` (`KazhdanReduction`), `Papers.arxiv_2602_13582.exists_expanding_semidirectGenFinset` (`MainTheorem`) |
| Section 4, Lemma 4.1 (lines 435–462) | Hoeffding tail bound on $V_0$ and union bound over $u \in \mathbb{F}_p^\times$ | `Papers.arxiv_2602_13582.prob_norm_singleExpSum_ge_le`, `Papers.arxiv_2602_13582.prob_max_norm_singleExpSum_ge_le` (`ExponentialSumsTail`) |
| Section 4, Lemma 4.2 (lines 467–520) | Cauchy–Schwarz switching inequality for nonconstant $w \in \mathbb{F}_p^n$ | `Papers.arxiv_2602_13582.norm_permExpSum_sq_le`, `Papers.arxiv_2602_13582.max_norm_permExpSum_sq_le` (`ExponentialSumsSwitching`) |

## Verification & Modules

- Umbrella: [`Papers/arxiv_2602_13582.lean`](Papers/arxiv_2602_13582/)
- Formalization modules (`Papers/arxiv_2602_13582/`):
  - [`Papers/arxiv_2602_13582/Defs.lean`](Papers/arxiv_2602_13582/Defs.lean)
  - [`Papers/arxiv_2602_13582/ExponentialSumsTail.lean`](Papers/arxiv_2602_13582/ExponentialSumsTail.lean)
  - [`Papers/arxiv_2602_13582/ExponentialSumsSwitching.lean`](Papers/arxiv_2602_13582/ExponentialSumsSwitching.lean)
  - [`Papers/arxiv_2602_13582/DiameterLowerBound.lean`](Papers/arxiv_2602_13582/DiameterLowerBound.lean)
  - [`Papers/arxiv_2602_13582/DiameterUpperBound.lean`](Papers/arxiv_2602_13582/DiameterUpperBound.lean)
  - [`Papers/arxiv_2602_13582/KazhdanReduction.lean`](Papers/arxiv_2602_13582/KazhdanReduction.lean)
  - [`Papers/arxiv_2602_13582/MainTheorem.lean`](Papers/arxiv_2602_13582/MainTheorem.lean)
- Shared reusable group-theory modules:
  - [`PaperLib/GroupTheory/KazhdanConstant/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/KazhdanConstant/Basic.lean)
  - [`PaperLib/GroupTheory/KazhdanConstant/CayleyGap.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/KazhdanConstant/CayleyGap.lean)
  - [`PaperLib/GroupTheory/KazhdanConstant/Kassabov.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/KazhdanConstant/Kassabov.lean)
