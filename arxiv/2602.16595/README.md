# Anticoncentration of Random Sums in $\mathbb{Z}_p$ (`arXiv:2602.16595v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Simone Costa, *"Anticoncentration of Random Sums in $\mathbb{Z}_p$"* (`arXiv:2602.16595v1`, submitted 2026-02-18; compiled source `Anticoncentration.tex`).

## Formalization Notes

All line numbers and theorem numbers refer to the compiled source `Anticoncentration.tex` of Simone Costa, *"Anticoncentration of Random Sums in $\mathbb{Z}_p$"*, `arXiv:2602.16595v1` (2026-02-18).

### 1. Theorem 2.1 (line 135): Integer Restriction on the Centered Sum

- **Source statement**: Line 135 states
  $$\left(\max_{x\in \mathbb{Z}} \mathbb{P}[Y=x]\right)\leq\left(\max_{x\in \mathbb{Z}} \mathbb{P}[\tilde{Y}=x]\right)=\mathbb{P}[\tilde{Y}=M],$$
  where $\tilde{Y}_1,\dots,\tilde{Y}_\ell$ are uniform on $\{-(n-1)/2,\dots,(n-1)/2\}$ and $M = -1/2$ when $\ell$ is odd and $n$ is even.
- **Note**: When $n$ is even and $\ell$ is odd, every point in $\{-(n-1)/2,\dots,(n-1)/2\}$ lies in $\mathbb{Z} + 1/2$, so $\tilde{Y} \in \mathbb{Z} + 1/2$ almost surely and $\max_{x \in \mathbb{Z}} \mathbb{P}[\tilde{Y}=x] = 0 < \mathbb{P}[\tilde{Y} = -1/2]$.
- **Counterexample (`not_leader_radcliffe_max_int_even_card_odd_len` in [IntegerBounds.lean](Papers/arxiv_2602_16595/IntegerBounds.lean))**: For $A = \{1, 2\} \subseteq \mathbb{Z}$ ($n = 2$) and $\ell = 3$, $\sup_{x \in \mathbb{Z}} \mathbb{P}[\tilde{Y} = x] = 0$, while $\sup_{x \in \mathbb{Z}} \mathbb{P}[Y = x] = \mathbb{P}[\tilde{Y} = -1/2] = 3/8$.
- **Formalization**: Replaced the middle index set in `leader_radcliffe_le`, `leader_radcliffe_mode_eq`, and `leader_radcliffe` with $x \in \mathbb{R}$.

### 2. Theorem 2.3 (lines 153–157): Omitted Cardinality Hypothesis $|A| \ge 2$

- **Source statement**: Lines 153–157 assume only distinct integers $A = \{v_1,\dots,v_n\}$ and claim $\max_{x \in \mathbb{Z}} \mathbb{P}[Y = x] \le D / (n\sqrt{\ell - 1})$ (and $\le \epsilon / n$ for large $\ell$).
- **Note**: The Berry–Esseen step in the proof requires positive variance $\sigma^2 = (n^2 - 1)/12 > 0$, i.e. $n \ge 2$. At $n = 1$, $Y$ is deterministic so $\max_x \mathbb{P}[Y = x] = 1$ for every $\ell$.
- **Counterexample (`not_exists_anticoncentration_int_card_one` in [IntegerBounds.lean](Papers/arxiv_2602_16595/IntegerBounds.lean))**: For $A = \{0\} \subseteq \mathbb{Z}$ ($|A| = 1$), no $D \in \mathbb{R}$ satisfies $1 \le D / \sqrt{\ell - 1}$ for all $\ell \ge 2$, and for $\epsilon = 1/2$ the bound $\epsilon / |A| = 1/2$ fails for all $\ell \ge 1$.
- **Formalization**: Added the explicit hypothesis `2 ≤ A.card` (together with `2 ≤ ℓ` and `0 < ε` in the $\epsilon$-threshold corollary) in `anticoncentration_int_uniform`, `exists_anticoncentration_int_uniform`, and `anticoncentration_int_uniform_eventually`.

### 3. Theorem 2.7 (lines 232–236): Omitted Order Bound $\ell \le |A|$

- **Source statement**: Lines 232–236 assume $A \subseteq \mathbb{Z}_k$ of size $n$ and every prime factor of $k$ exceeding $n^n$, concluding $\mathbb{P}[Y = x] \le D / (n\sqrt{\ell - 1})$ without bounding $\ell$.
- **Note**: The transfer via Theorem 2.6 requires a Freiman isomorphism of order $\ell$, which Theorem 2.6 guarantees only for $\ell \le n$. Without $\ell \le n$, pigeonhole gives $\max_{x \in \mathbb{Z}_k} \mathbb{P}[Y = x] \ge 1 / k$ for every $\ell \ge 2$, which exceeds $D / (n\sqrt{\ell - 1})$ once $\ell > 1 + (k D / n)^2$.
- **Counterexample (`not_exists_anticoncentration_zmod_without_len_le_card` in [CyclicKnownBounds.lean](Papers/arxiv_2602_16595/CyclicKnownBounds.lean))**: For $k = 5$ and $A = \{0, 1\} \subseteq \mathbb{Z}_5$ ($|A| = 2$, $2^2 = 4 < 5$), no $D \in \mathbb{R}$ satisfies $\sup_{x \in \mathbb{Z}_5} \mathbb{P}[Y = x] \le D / (2\sqrt{\ell - 1})$ for all $\ell \ge 2$.
- **Formalization**: Included `2 ≤ A.card`, `2 ≤ ℓ`, and `ℓ ≤ A.card` in `anticoncentration_zmod_freiman` and `exists_anticoncentration_zmod_freiman`.

### 4. Theorem 2.8 (lines 239–243) and Corollary 2.9 (lines 245–250): $n \ge 2$ and Prime Modulus $\mathbb{Z}_p$

- **Source statement**: Theorem 2.8 (lines 239–243) omits $n \ge 2$, and Corollary 2.9 (lines 245–250) writes "subset of size $n$ of $\mathbb{Z}_k$" instead of $\mathbb{Z}_p$ while stating a bound with $1/p$.
- **Note**: Both $n \ge 2$ and primality of the modulus $p$ are required.
- **Counterexamples ([CyclicKnownBounds.lean](Papers/arxiv_2602_16595/CyclicKnownBounds.lean))**:
  - `not_lev_anticoncentration_card_one`: for prime $p = 5$, $A = \{0\} \subseteq \mathbb{Z}_5$ ($|A| = 1$), and $\ell = 36$, $\mathbb{P}[Y = 0] = 1 > 1/5 + \tilde{C}_{36}/1$.
  - `not_lev_anticoncentration_composite_four`: for composite $k = 4$, $A = \{0, 2\} \subseteq \mathbb{Z}_4$ ($|A| = 2$), and $\ell = 36$, $\mathbb{P}[Y = 0] = 1/2 > 1/4 + \tilde{C}_{36}/2$.
- **Formalization**: Formalized `lev_solution_bound_zmod_prime` and `lev_anticoncentration_zmod_prime` with `[Fact p.Prime]` and `2 ≤ A.card` (plus `1 ≤ ℓ`).

## Source & Attribution

- **Title**: *Anticoncentration of Random Sums in $\mathbb{Z}_p$*
- **Author(s)**: Simone Costa
- **Copyright**: Copyright © 2026 Simone Costa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.16595 (`arXiv:2602.16595v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, remarks, and proofs in `Anticoncentration.tex` are formalized inside `namespace Papers.arxiv_2602_16595` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Leader–Radcliffe rearrangement & integer anticoncentration**: Theorem 2.1 (`leader_radcliffe`), Theorem 2.2 (`berry_esseen`, `exists_berry_esseen_constant`), Theorem 2.3 (`anticoncentration_int_uniform`, `anticoncentration_int_uniform_eventually`, proved using the non-i.i.d. Berry–Esseen inequality in `PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate` with explicit constant `intAnticoncentrationConst = 112`), and Theorem 2.4 (`tupleSumCount_int_three_le`, `anticoncentration_int_three`).
- **Higher-order rectification & Lev's prime-field bound in $\mathbb{Z}_k$**: Definition 2.5 (`isAddFreimanHom_iff_fin_sum`, `isAddFreimanIso_iff_exists_inv_fin_sum`), Theorem 2.6 (`exists_freimanIso_zmod_int`, via `PaperLib.Combinatorics.Additive.HigherOrderRectification`), Theorem 2.7 (`anticoncentration_zmod_freiman`), Theorem 2.8 and Corollary 2.9 (`lev_solution_bound_zmod_prime`, `lev_anticoncentration_zmod_prime`, `lev_anticoncentration_zmod_prime_errorTerm`, `sSup_lev_anticoncentration_zmod_prime_errorTerm`, via `PaperLib.Combinatorics.Additive.LinearEquationCount`), and the small-$\ell$ triviality threshold of Lev's bound (`one_lt_levErrorTerm_of_lt_twentyFour` for $1 \le \ell < 24$ and `levErrorTerm_twentyFour_lt_one` at $\ell = 24$).
- **Main results for small and moderate $\ell$ in $\mathbb{Z}_p$**: Lemma 3.1 (`lemma_uniformSym`, `c1Const = 39993 / 40000 < 0.99993`), Proposition 3.2 (`prop_uniform_three`, `c2Const = 99997 / 100000 < 0.999986`), Theorem 3.3 (`thm_general_three`, `c3Const = 1 - 4e-12 < 1 - 2.27e-12 < 1 - 1.3e-12`), Remark 3.4 (`rem_general_three_lt_one`, `c3LambdaConst < 1`), Theorem 3.5 (`thm_general_ell_explicit`, `thm_general_ell`), Remark 3.6 (`rem_general_ell_lt_one_explicit`, `rem_general_ell_lt_one`), and Section 3.1 ($3 \le \ell < 9$, $9 \le \ell < 27$, `nuExponent = -Real.logb 3 c3Const > 1.19e-12`, `thm_general_ell_power_law`, `thm_general_ell_power_law_sharp`), together with a concrete non-uniform $\mathbb{Z}_{11}$ witness (`exists_nonuniform_zmod_anticoncentration_witness`).
- **Section 2 & 2.1 statement-discrepancy counterexamples**: `not_leader_radcliffe_max_int_even_card_odd_len`, `not_exists_anticoncentration_int_card_one`, `not_exists_anticoncentration_zmod_without_len_le_card`, `not_lev_anticoncentration_card_one`, and `not_lev_anticoncentration_composite_four` (see `## Formalization Notes`).

## Module Map

| File | Paper Coverage | Main Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2602_16595.lean](Papers/arxiv_2602_16595/) | Top-level export | Re-exports all six paper modules |
| [Defs.lean](Papers/arxiv_2602_16595/Defs.lean) | Standing setup, Eqs. (1), (6), (10), (12), (14) | `centeredProgression`, `leaderRadcliffeMode`, `tupleSumCount`, `measureReal_sum_eq_card_div_of_uniformOn`, `uniformTupleMeasure`, `measureReal_add_eq_sum_mul`, `measureReal_sum_three_inter_eq` |
| [IntegerBounds.lean](Papers/arxiv_2602_16595/IntegerBounds.lean) | Section 2: Thms. 2.1, 2.2, 2.3, 2.4 | `leader_radcliffe`, `berry_esseen`, `intAnticoncentrationConst`, `anticoncentration_int_uniform`, `anticoncentration_int_uniform_eventually`, `tupleSumCount_int_three_le`, `anticoncentration_int_three` |
| [CyclicKnownBounds.lean](Papers/arxiv_2602_16595/CyclicKnownBounds.lean) | Section 2.1: Def. 2.5, Thms. 2.6–2.8, Cor. 2.9 | `isAddFreimanHom_iff_fin_sum`, `exists_freimanIso_zmod_int`, `anticoncentration_zmod_freiman`, `lev_solution_bound_zmod_prime`, `lev_anticoncentration_zmod_prime`, `one_lt_levErrorTerm_of_lt_twentyFour` |
| [SymmetricThreeSum.lean](Papers/arxiv_2602_16595/SymmetricThreeSum.lean) | Section 3: Lemma 3.1 ($C_1 < 0.99993$) | `c1Const`, `tupleSumCount_zmod_card_two_three_le`, `lemma_uniformSym`, `exists_lemma_uniformSym` |
| [GeneralThreeSum.lean](Papers/arxiv_2602_16595/GeneralThreeSum.lean) | Section 3: Prop. 3.2, Thm. 3.3, Rem. 3.4 | `c2Const`, `prop_uniform_three`, `c3Const`, `thm_general_three`, `c3LambdaConst`, `rem_general_three_lt_one` |
| [IteratedSumBounds.lean](Papers/arxiv_2602_16595/IteratedSumBounds.lean) | Section 3 & 3.1: Thm. 3.5, Rem. 3.6, power law | `anticoncentration_pow_three`, `thm_general_ell`, `rem_general_ell_lt_one`, `anticoncentration_three_to_eight`, `anticoncentration_nine_to_twentySix`, `nuExponent`, `thm_general_ell_power_law`, `exists_nonuniform_zmod_anticoncentration_witness` |

## Supporting PaperLib Modules

Four paper-independent modules were contributed to `PaperLib/`:

- `PaperLib.Combinatorics.Additive.SymmetricIntervalMajorization` — hook-chain discrete convolution majorization and Leader–Radcliffe interval rearrangement (standard Lean axioms).
- `PaperLib.Combinatorics.Additive.HigherOrderRectification` — general-order Lev rectification from `ZMod k` to `ℤ` via signed edge-vector determinant bounds (standard Lean axioms).
- `PaperLib.Probability.CentralLimitTheorem.BerryEsseen.SharpConstant` — Shevtsova `0.4748` i.i.d. Berry–Esseen `megatheorem` pillar, corollaries, and Gaussian base cases / sharpness counterexamples.
- `PaperLib.Combinatorics.Additive.LinearEquationCount` — Lev prime-field linear-equation bound, corollaries, and base cases / hypothesis sharpness counterexamples (standard Lean axioms).
