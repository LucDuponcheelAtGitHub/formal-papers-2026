# Asymptotics of the Tchoukaillon Array and a Conjecture of Beluhov

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shisheng Li, *Asymptotics of the Tchoukaillon array and a conjecture of
Beluhov* (`arXiv:2608.17517v1`, `tchoukaillon.tex`).

## Scope

All definitions, constructions, lemmas, propositions, theorems, and corollaries of
`arXiv:2608.17517v1` are formalized inside `namespace Papers.arxiv_2608_17517` and verified
strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no
additional axioms and no `sorry`.

- **Open conjecture (§8)**: the concluding sharper error conjecture (`\eqref{eq:conjecture}`,
  asserting `√Ч_{i, j} - L_{i, j} = O(1)` or equivalently
  `Ч_{i, j} - (π i + 2 j + 2)^2 / (4 π) = O(i + j + 1)`) is defined as named `Prop` predicates
  (`tchoukaillonSqrtErrorConjecture` and `tchoukaillonEntryErrorConjecture`), together with a
  proof of their equivalence and the conditional `O(1)` contour-width implication.
- **Background edge estimates (P3)**: as noted in the paper (`rem:edges`), the cited classical
  edge estimates of Andersson (`O(i^{4/3})` on column `0`) and Broline–Loeb (`O(j + 1)` on row
  `0`) are historical motivation and are not used in any proof; the formalization derives the
  constants `π` and `2` directly from the array's recursion and proves the column-`0` and row-`0`
  `O(i^{4/3})` / `O(j^{4/3})` asymptotics as well as the `2 √(V / π) + O(V^{1/6})` column-`0`
  counting-function slice directly from the main theorem and contour linearity.
- **Numerical evidence**: Table 2 (`tab:conj`) and large-scale empirical scans up to
  `M ≈ 5 × 10^7` motivating `\eqref{eq:conjecture}` are not mathematical theorems and are not
  replicated as theorems; all small-case illustrations from the paper (corner table, migration of
  `8`, first twelve Tchoukaillon numbers, `(5, 9)` trace and width table, and `E_3 = -2`) are
  formally verified.

## Source & Attribution

- **Title**: *Asymptotics of the Tchoukaillon array and a conjecture of Beluhov*
- **Author(s)**: Shisheng Li
- **Copyright**: Copyright © 2026 Shisheng Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.17517 (`arXiv:2608.17517v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| [Papers/arxiv_2608_17517.lean](Papers/arxiv_2608_17517/) | Umbrella | Public re-export of all paper modules |
| [Array.lean](Papers/arxiv_2608_17517/Array.lean) | §1.2–§1.3 | `tchoukaillonOrder`, stabilization, `tchoukaillon`, `tchoukaillonNumber`, strict row/column/anti-diagonal monotonicity, `isLowerSet_tchoukaillon_le`, small examples |
| [Trace.lean](Papers/arxiv_2608_17517/Trace.lean) | §1.3–§2 | `tchoukaillonStepEquiv`, `tchoukaillonOrderEquiv`, `tchoukaillonTraceX`/`Y`, `tchoukaillonLocate`, `tchoukaillonLocateSteps`, global bijection `tchoukaillonEquiv : ℕ × ℕ ≃ ℕ+`, sublevel counts |
| [Drops.lean](Papers/arxiv_2608_17517/Drops.lean) | §3–§4.2 | `tchoukaillonDropA`/`B`, monotonicity, `{0, 1}` gap, two-sided mass bounds, `M ≤ (i + j + 1)^2`, conjugate widths `tchoukaillonWidthR`/`S`, interlacing, `R_1 = i + j + 1`, divergence |
| [Widths.lean](Papers/arxiv_2608_17517/Widths.lean) | §4.3 | No-skipping (`lem:noskip`), single-level reading (`lem:crossread`), rounding remainders `tchoukaillonRemE`/`F`, exact nearest-integer width recurrence (`lem:filter`) |
| [Wallis.lean](Papers/arxiv_2608_17517/Wallis.lean) | §5–§6 | `wallisModeW` on canonical `Real.centralBinomHalf`, closed-form profile `tchoukaillonProfileR`/`S` (`lem:modes`), two-sided Wallis bounds, `tchoukaillonLinear`, profile brackets, `tchoukaillonDensity` |
| [Tracking.lean](Papers/arxiv_2608_17517/Tracking.lean) | §1.4, §2, §5 | One-cell tracking `|R_m - \bar R_m| < 1` and `|S_m - \bar S_m| < 1` (`lem:track`), integer bracketing, `Θ(√M)` complexity of `tchoukaillonLocate` (`prop:locate`) |
| [Asymptotics.lean](Papers/arxiv_2608_17517/Asymptotics.lean) | §1.4, §6 | Explicit `41 N^{1/3}` / `45 N^{1/3}` square-root bounds, `82 N^{4/3}` / `90 N^{4/3}` entry bounds, `sqrt_tchoukaillon_sub_linear_isBigO`, `tchoukaillon_sub_main_isBigO`, `tchoukaillon_beluhov_isLittleO` (`thm:main`), `isBigO_tchoukaillon_sub_main_iff_sqrt`, column/row edge checks (`rem:edges`) |
| [Contour.lean](Papers/arxiv_2608_17517/Contour.lean) | §1.4, §4.3, §6–§8 | `tchoukaillonRho`, `tchoukaillonLevelRegion`, `contour_linearity` (`cor:contour`), `tchoukaillon_col_zero_count_sub_isBigO`, `tchoukaillonSqrtErrorConjecture`, `tchoukaillonEntryErrorConjecture`, equivalence and conditional `O(1)` contour band |

## Key Formalized Results

- **Exact array, bijection, and locating algorithm**:
  - `tchoukaillonOrder` and `tchoukaillon` define the order-`n` and limiting Tchoukaillon arrays,
    with strict monotonicity (`tchoukaillon_strictMono_right`, `tchoukaillon_strictMono_left`,
    `tchoukaillon_lt_antidiag`).
  - `tchoukaillonEquiv : ℕ × ℕ ≃ ℕ+` establishes the bijection with positive integers, with
    sublevel counts `ncard_tchoukaillon_le_nat` and `ncard_tchoukaillon_le`, and `Θ(√M)` locating
    complexity (`tchoukaillon_tchoukaillonLocate`, `isTheta_tchoukaillonLocateSteps_sqrt`).
- **Width recurrence and one-cell tracking**:
  - `tchoukaillonWidthR_eq_round` and `tchoukaillonWidthS_eq_round` prove the exact
    nearest-integer width recurrence with `1 - m ≤ E_m ≤ m - 1` and `1 - m ≤ F_m ≤ m`.
  - `abs_tchoukaillonWidthR_sub_profile_lt` and `abs_tchoukaillonWidthS_sub_profile_lt` track the
    widths within `1` of the Wallis-mode profile built on `Real.centralBinomHalf`.
- **Main theorem, Beluhov's conjecture, and contour linearity**:
  - `abs_sqrt_tchoukaillon_sub_linear_lt_of_ge` (`< 41 N^{1/3}` for `N ≥ 300`),
    `sqrt_tchoukaillon_sub_linear_isBigO`, `tchoukaillon_sub_main_isBigO`,
    `tchoukaillon_sub_density_isBigO`, and `tchoukaillon_beluhov_isLittleO`.
  - `contour_linearity` proves `R_V` lies between the triangles `π i + 2 j ≤ 2 √(π V) - 2 ± K V^{1/6}`
    for all large `V : ℕ`, and `tchoukaillon_col_zero_count_sub_isBigO` extracts
    `#{i | Ч_{i, 0} ≤ V} - 2 √(V / π) = O(V^{1/6})`.
