# Formalization of *The $p$-Dissection of a Product of Quintuple Products* (`arXiv:2603.04666`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The $p$-Dissection of a Product of Quintuple Products*
- **Author(s)**: Taylor Daniels, Timothy Huber, James McLaughlin, Dongxi Ye
- **Copyright**: Copyright © 2026 Taylor Daniels, Timothy Huber, James McLaughlin, Dongxi Ye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.04666 (`arXiv:2603.04666v1`); DOI: https://doi.org/10.1007/s40993-026-00794-3; Research in Number Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes Taylor Daniels, Timothy Huber, James McLaughlin, and Dongxi Ye's paper `arXiv:2603.04666v1` (`pDissectionQuintuple.tex`) in Lean 4 inside `namespace Papers.arxiv_2603_04666`.

- **Coverage of Sections 1–5**: All definitions, $p$-dissections for $p \equiv 1 \pmod{12}$ and $p \equiv 5 \pmod{12}$, arithmetic-progression vanishing theorems, parity congruences modulo $2$, quotient positivity and eventual sign tables, $p = 13$ and $p = 17$ explicit evaluations, and combinatorial bi-partition / tri-partition identities are proved both formally in `ℤ⸨X⸩` / `ℤ⟦X⟧` and analytically over complete normed fields (and `ℂ`) for `‖q‖ < 1`, `q ≠ 0`.
- **Section 6 (Concluding Remarks)**: Section 6 discusses open experimental vanishing observations for triple quintuple products $Q(q, q^{13}) Q(q^3, q^{13}) Q(q^4, q^{13})$ and $Q(q^2, q^{19}) Q(q^3, q^{19}) Q(q^5, q^{19})$. Consistent with the paper, these open questions are not claimed as all-degree theorems; initial-degree coefficients ($k = 0, 1$) are verified in `Papers.arxiv_2603_04666.tripleQuintuple_p13_low_deg` and `Papers.arxiv_2603_04666.tripleQuintuple_p19_low_deg`.
- **Statement clarifications and repairs**: Four minor boundary or indexing clarifications encountered while formalizing `arXiv:2603.04666v1` (side conditions `p ∤ b` and odd `p`, bilateral vs. unilateral Laurent indexing when negative powers appear, and quotient vs. pair sequence labeling in one $p = 17$ example) are documented with compiling counterexample theorems and repaired statements under [`## Formalization Notes`](#formalization-notes) below.

## Canonical Library Infrastructure Used

The formalization builds on shared carriers and prerequisites in `Mathlib`, `TauCeti`, and `PaperLib`:
- Formal series and partition types: `LaurentSeries` (`ℤ⸨X⸩`), `PowerSeries` (`ℤ⟦X⟧`), `Nat.Partition`, `Nat.Partition.distincts`, `Nat.Partition.restricted`, `Nat.Partition.partitionSeries`.
- $q$-series infrastructure: `TauCeti.qPochhammerInf`, `TauCeti.qTheta`, `QCalculus.quintupleProduct`, `LaurentSeries.{dissect, dissectComponent, thetaBracket, quintupleSeries, winquistSeries}`, `QSeries.{thetaBracket, quintupleProd, winquistProd, HasAbsLaurentSum, eq_of_hasAbsLaurentSum_complex}`, and `PowerSeries.{invQPochInfSeries, restrictedPartitionSeries, distinctPartitionSeries, distinctSignedPartitionSeries}`.

## Module Structure

| Module | Paper Section / Statements | Main Contents |
| :--- | :--- | :--- |
| [`../arxiv-2603.04666.lean`](Papers/arxiv_2603_04666/) | Umbrella export | Re-exports all seven submodules |
| [`Defs.lean`](Papers/arxiv_2603_04666/Defs.lean) | Sec. 1–2 (Eq. (1.2), Def. 1–2, Eq. (2.6a)–(2.6c)) | Two-square arithmetic, parameters `paramY`/`paramS`/`paramAlpha`/`paramBeta`/`paramGamma`/`paramSigma`/`paramDelta`/`paramXi`/`paramChi`/`paramChiStar`, series `quintuplePairSeries`, `quintupleQuotientSeries`, `coeffA`, `coeffB`, `rComponentTerm`, analytic bridges |
| [`Preliminaries.lean`](Papers/arxiv_2603_04666/Preliminaries.lean) | Sec. 2 (Lemma 1–Lemma 3) | Shift/vanishing laws, Liu–Yang expansions `expansion_ca`–`expansion_cd`, modulo-$p$ periodicity, repaired `rComponentTerm` dissection, and `p ∣ b` counterexample `rComponent_counterexample_of_dvd` |
| [`Case1Mod12.lean`](Papers/arxiv_2603_04666/Case1Mod12.lean) | Sec. 3 (Theorem 2, Theorem 4, Corollary 4, Example 1) | $p \equiv 1 \pmod{12}$ dissections (`m ≡ 1, 2 (mod 3)`), vanishing theorem `coeffA_eq_zero_one_mod_twelve`, $p = 13, b = 5$ vanishing, and negative-degree witness `coeffA_p13_neg_twenty_six` |
| [`Case1Mod12Sign.lean`](Papers/arxiv_2603_04666/Case1Mod12Sign.lean) | Sec. 3.1 (Lemma 4, Lemma 5, Corollary 5, Example 2) | Quotient positivity `eventually_coeff_quintupleDivQPoch_pos`, odd-`p` step reduction + even counterexample `quintupleSeries_step_reduce_even_counterexample`, eventual sign theorem, and $p = 13$ sign table |
| [`Case5Mod12.lean`](Papers/arxiv_2603_04666/Case5Mod12.lean) | Sec. 4 (Lemma 6, Theorem 3, Theorem 5, Corollary 6–Example 5) | Winquist dissections (`m ≡ ±n (mod 3)`), vanishing theorem, $2 \mid a_t$ congruences, $p = 17, b = 2$ tuples and counterexamples, and $p = 17$ sign table |
| [`CombinatorialP13.lean`](Papers/arxiv_2603_04666/CombinatorialP13.lean) | Sec. 5 (Example 6) | Distinct-partition parity API (`evenDistinctPartitions`, `oddDistinctPartitions`, `distinctSignedDiff`), DP evaluators, $p = 13, b = 1$ dissection and `k = 74`, `k = 96` (`biPartitionCount13_5 7 = 62`) identities |
| [`Combinatorial.lean`](Papers/arxiv_2603_04666/Combinatorial.lean) | Sec. 1, 5, 6 (Theorem 1, Example 7, Section 6) | Headline theorem `main_vanishing_of_prime_mod_four`, $p = 17, b = 2$ dissection and `k = 77`, `k = 189` (`triPartitionCount17_2 11 = 976`) identities, Section 6 low-degree checks, and joint intended-domain witnesses |

## Formalization Notes

All line and statement references below refer to the compiled LaTeX source `pDissectionQuintuple.tex` (`arXiv:2603.04666v1`, Taylor Daniels, Timothy Huber, James McLaughlin, Dongxi Ye). Each item below is a minor boundary or indexing clarification; all downstream theorems in Sections 1–5 hold under the repaired statements and are proved completely under standard Lean axioms.

1. **Side condition $p \nmid b$ in Lemma 3 (`pDissectionQuintuple.tex:704-727`, `arXiv:2603.04666v1`)**
   - **Source statement note**: Lemma 3 selects $\kappa$ satisfying $3 b \kappa m \equiv r \pmod p$ ($0 \le \kappa \le p - 1$) and equates the $r$-component $\sum_{t \in \mathbb{Z}} a_{pt+r} q^{pt+r}$ of $Q(q^{bm}, q^p) Q(q^{bn}, q^p)$ to the single-$\kappa$ expression `(2.8)`, without explicitly stating $p \nmid b$. When $p \mid b$, $Q(q^{bm}, q^p) Q(q^{bn}, q^p) = 0$ (so the $0$-component vanishes identically), while $3 b \kappa m \equiv 0 \pmod p$ holds for every $0 \le \kappa \le p - 1$ and a single `rComponentTerm` can have nonzero Laurent coefficients. (Later corollaries such as Corollary 5 explicitly assume $(b, p) = 1$, and when $p \mid b$ all $a_t$ vanish identically.)
   - **Counterexample witness**: `Papers.arxiv_2603_04666.rComponent_counterexample_of_dvd` in [`Preliminaries.lean`](Papers/arxiv_2603_04666/Preliminaries.lean) verifies at $p = 5 = 2^2 + 1^2$, $m = 2$, $n = 1$, $b = 5$, $r = 0$, $\kappa = 0$, $\mu = 1$ that `dissectComponent 5 0 (quintuplePairSeries 5 2 1 5) = 0` whereas `(rComponentTerm 5 2 1 5 (paramS 5 2 1) 0).coeff (-30) = 1`.
   - **Repaired formalization**: `Papers.arxiv_2603_04666.quintuplePairSeries_eq_sum_rComponentTerm` holds for all $b \in \mathbb{Z}$, and the single-$\kappa$ component identity `Papers.arxiv_2603_04666.dissectComponent_quintuplePairSeries_eq_rComponentTerm` (with analytic counterpart `Papers.arxiv_2603_04666.tsum_rComponent_eq`) includes the hypothesis `¬ ((p : ℕ) : ℤ) ∣ b`.

2. **Bilateral vs. unilateral Laurent indexing in Example 1 (`pDissectionQuintuple.tex:1025-1034`) and Corollary 6 (`pDissectionQuintuple.tex:1448-1461`, `arXiv:2603.04666v1`)**
   - **Source statement note**: Example 1 (`pDissectionQuintuple.tex:1028`) writes $(a_t)$ via the unilateral sum $Q(q^{10}, q^{13}) Q(q^{15}, q^{13}) = \sum_{t=0}^{\infty} a_t q^t$, and Corollary 6 (`pDissectionQuintuple.tex:1451`) writes $Q(q^{bm}, q^p) Q(q^{bn}, q^p) = \sum_{t=0}^{\infty} a_t q^t$ with $a_t := 0$ for $t < 0$. However, when $b m > p$ or $b n > p$, $Q(q^{bm}, q^p) Q(q^{bn}, q^p)$ genuinely has nonzero negative-degree Laurent terms (consistent with Section 1 Eq. (1.2), which defines $\sum_{t=-\infty}^{\infty} a_t q^t$ bilaterally).
   - **Counterexample witnesses**:
     - `Papers.arxiv_2603_04666.coeffA_p13_neg_twenty_six` and `Papers.arxiv_2603_04666.exists_neg_coeffA_p13_ne_zero` in [`Case1Mod12.lean`](Papers/arxiv_2603_04666/Case1Mod12.lean) verify at $p = 13 = 2^2 + 3^2$, $b = 5$ that $a_{-26} = -1 \neq 0$, and that $Q(q^{10}, q^{13}) Q(q^{15}, q^{13})$ differs from the unilateral sum $\sum_{t=0}^{\infty} a_t q^t$ on $\{q \in \mathbb{C} : 0 < \lVert q \rVert < 1\}$.
     - `Papers.arxiv_2603_04666.coeffA_neg_counterexample_five_mod_twelve` in [`Case5Mod12.lean`](Papers/arxiv_2603_04666/Case5Mod12.lean) verifies at $p = 5 = 2^2 + 1^2$, $b = 3$ that $a_{-9} = -1 \neq 0$.
   - **Repaired formalization**: `Papers.arxiv_2603_04666.coeffA` is defined across all $t \in \mathbb{Z}$ as the coefficient of the bilateral formal Laurent series `Papers.arxiv_2603_04666.quintuplePairSeries` (`Papers.arxiv_2603_04666.tsum_coeffA_eq`), matching Eq. (1.2).

3. **Odd-$p$ hypothesis in Lemma 5 (`pDissectionQuintuple.tex:1096-1114`, `arXiv:2603.04666v1`)**
   - **Source statement note**: Lemma 5 is stated for general integers $p > 1$ and asserts $Q(q^h, q^p) = (-1)^{\varepsilon} q^{H + \varepsilon} Q(q^{\lambda + \varepsilon}, q^p)$, where $\varepsilon = p - 2\lambda$ when $p / 2 < \lambda < p$. The text right above (`pDissectionQuintuple.tex:1094`) notes $(-1)^{p - 2\lambda} = -1$, which requires $p$ to be odd; when $p$ is even, $\varepsilon = p - 2\lambda$ is even, so $(-1)^{\varepsilon} = +1$ while the reflection factor is $-1$. (All downstream applications in the paper take primes $p > 10$, which are odd.)
   - **Counterexample witness**: `Papers.arxiv_2603_04666.quintupleSeries_step_reduce_even_counterexample` in [`Case1Mod12Sign.lean`](Papers/arxiv_2603_04666/Case1Mod12Sign.lean) proves at $p = 4$, $h = 3$ ($\lambda = 3 > 4/2$, $\varepsilon = -2$) that `quintupleSeries 3 4 = -(single (-2) 1 * quintupleSeries 1 4)` and `quintupleSeries 3 4 ≠ ((-1 : ℤˣ) ^ (-2 : ℤ) : ℤ) • (single (-2) 1 * quintupleSeries 1 4)`.
   - **Repaired formalization**: `Papers.arxiv_2603_04666.quintupleSeries_step_reduce_ite` and `Papers.arxiv_2603_04666.quintupleProd_step_reduce_ite` hold for every `p : ℕ+` using the conditional sign `if 2 * l ≤ p then 1 else -1`, while `Papers.arxiv_2603_04666.quintupleSeries_step_reduce` and `Papers.arxiv_2603_04666.quintupleProd_step_reduce` state the $(-1)^\varepsilon$ form under `(p : ℕ) % 2 = 1`.

4. **Coefficient sequence labeling in Example 4 (`pDissectionQuintuple.tex:1559-1575`, `arXiv:2603.04666v1`)**
   - **Source statement note**: After establishing $a_{17t+5} \equiv a_{17t+10} \equiv 0 \pmod 2$ for $Q(q^2, q^{17}) Q(q^8, q^{17}) = \sum_t a_t q^t$, Example 4 (`pDissectionQuintuple.tex:1570-1574`) displays the $t \ge 0$ coefficient tuples
     - `(0, 0, 0, 0, -2, -4, -8, -16, -28, -48, -82, ...)` labeled as $(a_{17t+5})_{t \ge 0}$, and
     - `(2, 4, 10, 20, 40, 72, 130, 220, 368, 594, 948, ...)` labeled as $(a_{17t+10})_{t \ge 0}$.
     Those displayed numbers are the quotient coefficients $(b_{17t+5})_{t \ge 0}$ and $(b_{17t+10})_{t \ge 0}$ of $Q(q^2, q^{17}) Q(q^8, q^{17}) / (q^{17}; q^{17})_\infty^2$, whereas the corresponding product coefficients are $(a_{17t+5})_{0 \le t \le 10} = (0, 0, 0, 0, -2, 0, 2, 0, 2, 0, -2)$ and $(a_{17t+10})_{0 \le t \le 10} = (2, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0)$ (both sequences satisfy $2 \mid a_t$ and $2 \mid b_t$).
   - **Counterexample and verification**: In [`Case5Mod12.lean`](Papers/arxiv_2603_04666/Case5Mod12.lean), `Papers.arxiv_2603_04666.coeffB_example_17_mod_5_tuple` and `Papers.arxiv_2603_04666.coeffB_example_17_mod_10_tuple` recover the displayed tuples for $(b_{17t+5})$ and $(b_{17t+10})$, `Papers.arxiv_2603_04666.coeffA_example_17_mod_5_tuple` and `Papers.arxiv_2603_04666.coeffA_example_17_mod_10_tuple` compute the exact tuples for $(a_{17t+5})$ and $(a_{17t+10})$, and `Papers.arxiv_2603_04666.coeffA_example_17_counterexample` proves $a_{90} = 0 \neq -4$ (at $t = 5$ in $17t + 5$) and $a_{27} = 0 \neq 4$ (at $t = 1$ in $17t + 10$).
