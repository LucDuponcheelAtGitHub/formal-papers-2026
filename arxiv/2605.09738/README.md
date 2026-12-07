# Lacunary Recurrences and 2-Adic Properties of Eisenstein Series (`arXiv:2605.09738v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of `arXiv:2605.09738v2` (2026-06-02) by
Liubomir Chiriac and Andrei Jorza. Every definition, recurrence identity, intermediate lemma,
proposition, and main theorem in Sections 1–5 of the paper — together with all external literature
identities invoked in its proofs (Hurwitz's quadratic Eisenstein recurrence, Romik's and
Mertens–Rolen's lacunary recurrences across all residue classes modulo $6$, González's universal
$2$-adic non-negativity bound, the von Staudt–Clausen $2$-adic Bernoulli denominator formula, and
Dumas's coprime single-segment $2$-adic Newton polygon irreducibility criterion) — is proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero unproven external
hypotheses.

## Formalization Notes

The notes below record one minor boundary-condition discrepancy and one integer-division convention note
encountered while formalizing Liubomir Chiriac and Andrei Jorza, *"Lacunary recurrences and 2-adic
properties of Eisenstein series"* (`arXiv:2605.09738v2`, 2026-06-02;
`EisenRecCoefv3.tex`).

### 1. Proposition 5(b) (`\label{Min-Witness}`(b)) at $n = 1$ ($k = 6$)

- **Source location**: `EisenRecCoefv3.tex`, lines 340–348
  (statement of Proposition 5) and line 381 (opening sentence of the proof
  of part (b)).
- **Source statement**: For even $k \ge 6$ not a power of $2$, part (b) reads:
  > *Suppose $k = 6n$, where $n$ is a power of $2$. Then $v_2(W_{k, n}) = 0$, $v_2(W_{k, 0}) = 1$,
  > and for $b \notin \{0, n\}$ we have $v_2(W_{k, b}) > 1$.*
- **Boundary behavior at $n = 1$**: Taking $n = 1 = 2^0$ gives $k = 6$, which satisfies every
  standing hypothesis of Proposition 5 ($6 \ge 6$ is even and not a power of $2$, while $1 = 2^0$
  is a power of $2$). At $k = 6$, the unique admissible monomial in $G_6 = \sum_{4a + 6b = 6}
  w(a, 6) G_4^a G_6^b$ has $(a, b) = (0, 1)$, so $W_{6, 1} = 1$ and $v_2(W_{6, 1}) = 0$ holds;
  however, $4 \nmid 6 - 6 \cdot 0 = 6$, so there is no $G_4^a G_6^0$ term at weight $6$
  ($W_{6, 0} = 0$, hence $v_2(W_{6, 0}) = \infty \neq 1$). Indeed, the proof of part (b) at
  `EisenRecCoefv3.tex:381` immediately separates $k = 6$ and assumes $n \ge 2$:
  > *(b) The case $k = 6$ is immediate, so assume $n \ge 2$.*
- **Formalization in `Papers/arxiv_2605_09738/LowerBoundAndMin.lean`**:
  - `Papers.arxiv_2605_09738.WCoeff_six_zero` and
    `Papers.arxiv_2605_09738.v2_WCoeff_six_zero_ne_one`: verify $W_{6, 0} = 0$ and
    $v_2(W_{6, 0}) \neq 1$.
  - `Papers.arxiv_2605_09738.min_witness_part_b_false_at_six`: records that the unrestricted
    universal quantification over all powers of two $n \ge 1$ fails at $n = 1$.
  - `Papers.arxiv_2605_09738.min_witness_part_b`: proves the sharp two-level statement
    ($v_2(W_{6n, n}) = 0$, $v_2(W_{6n, 0}) = 1$, and $v_2(W_{6n, b}) > 1$ for $b \notin \{0, n\}$)
    for every power of two $n \ge 2$.
  - `Papers.arxiv_2605_09738.v2_WCoeff_mu_eq_lambda`: combines `min_witness_part_a`,
    `min_witness_part_b` ($n \ge 2$), and $k = 6$ ($\mu(6) = 1$, $\lambda(6) = 0$) uniformly across
    all even non-power-of-two weights $k \ge 6$.
- **Downstream impact**: None. Theorem 1 uses `v2_WCoeff_mu_eq_lambda`
  (which holds at $k = 6$ via $W_{6, 1} = 1$), and Section 5 (`\label{application}`, Theorems 2
  and 3) invokes Proposition 5(b) exclusively at weights $k = 12 D = 6(2 D)$ with $D \ge 1$, where
  $n = 2 D \ge 2$ always holds.

### 2. Formalization Note on Parity Hypothesis in Theorem 3

- **Source location**: `EisenRecCoefv3.tex`, lines 96–98 and
  472–474.
- **Mathematical convention**: The hypothesis that *"$\frac{1}{2}\sum_{j = 1}^t m_j$ is an odd
  integer"* means that the rational number $\frac{1}{2}\sum_{j = 1}^t m_j \in \mathbb{Q}$ belongs
  to $2\mathbb{Z} + 1$, equivalently $\sum_{j = 1}^t m_j \equiv 2 \pmod{4}$ (so $v_2(M) = 1$ at
  `EisenRecCoefv3.tex:491`). Because Euclidean integer division `/` on `ℤ` in Lean rounds odd
  dividends down (for instance `(3 : ℤ) / 2 = 1`), `Papers.arxiv_2605_09738.faber_irred_linear_combo`
  and `Papers.arxiv_2605_09738.faber_irred_linear_combo_Icc` state both
  `Even (∑ j, m j)` and `Odd ((∑ j, m j) / 2)` explicitly. Together with `Odd (m₁)`, this
  automatically forces $t \ge 2$ and $a_1 < \ell$.

## Source & Attribution

- **Title**: *Lacunary recurrences and 2-adic properties of Eisenstein series*
- **Author(s)**: Liubomir Chiriac, Andrei Jorza
- **Copyright**: Copyright © 2026 Liubomir Chiriac, Andrei Jorza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.09738 (`arXiv:2605.09738v2`, version `arXiv:2605.09738v2`,
  2026-06-02); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Canonical Carriers

All statements are formulated on canonical modular-form, arithmetic, and polynomial carriers:

- **Level-one modular forms & Eisenstein series**: `ModularForm 𝒮ℒ k`, normalized Eisenstein series
  `_root_.ModularForm.E` ($E_k$), Hurwitz-normalized Eisenstein series
  `_root_.ModularForm.eisensteinG` ($G_k = 2\zeta(k) E_k$), modular discriminant
  `_root_.ModularForm.discriminant` ($\Delta$), Klein $j$-invariant `TauCeti.ModularForm.j`, and
  the level-one monomial basis `_root_.ModularForm.eisensteinBasis` indexed by
  `_root_.ModularForm.monomialBasisFinset k` ($\{(a, b) \in \mathbb{N}^2 \mid 4a + 6b = k\}$).
- **Binary digit sum & $2$-adic valuation**: `Nat.popcount` ($s(n)$), `padicValRat 2` on nonzero
  rationals, and the extended valuation `Papers.arxiv_2605_09738.v2 : ℚ → WithTop ℤ` sending $0$
  to $\top$.
- **Faber polynomials & irreducibility**: `ModularForm.levelOneFaberPoly` in $\mathbb{C}[X]$,
  rational descent `ModularForm.ratLevelOneFaberPoly` in $\mathbb{Q}[X]$ on the $\mathbb{Q}$-submodule
  `ModularForm.ratModularForms k` of modular forms with rational $q$-expansion coefficients, and
  Mathlib's ring-theoretic `Irreducible` on `ℚ[X]`.

## Module Architecture

| File | Description |
|:--- |:--- |
| `PaperLib/NumberTheory/ModularForms/EisensteinRecurrence.lean` | General library module defining `ModularForm.eisensteinG`, Weierstrass $\zeta$ Laurent–Liouville vanishing, Hurwitz's recurrence, Mertens–Rolen's two-parameter master recurrence, and Romik / Mertens–Rolen lacunary recurrences for $G_{6n+2}$, $G_{6n}$ ($n \ge 2$, with sharpness at $n = 1$), and $G_{6n+4}$. |
| `Papers/arxiv_2605_09738/BinaryValuation.lean` | Extended $2$-adic valuation `v2 : ℚ → WithTop ℤ`, `IsPowerOfTwo` via `Nat.popcount`, carry inequality $s(x) + s(y) \ge 1 + v_2(2x + y + 1)$, and alternating-binary inequality $2 s(n) \ge v_2(3n + 1) + 2$. |
| `Papers/arxiv_2605_09738/ModularFaber.lean` | Canonical decomposition $k = 12 D + k'$ ($k' \in \{0, 4, 6, 8, 10, 14\}$), complex and rational Faber polynomials `levelOneFaberPoly` / `ratLevelOneFaberPoly`, $2$-adic unit property of $\pi^{12 D}/\zeta(12 D)$ for $D = 2^m$, and Dumas's $2$-adic single-segment Newton polygon irreducibility criterion over $\mathbb{Q}$. |
| `Papers/arxiv_2605_09738/EisensteinCoeff.lean` | Rational expansion coefficients $w(a, k)$ (`wCoeff`), $W_{k, b}$ (`WCoeff`), uniqueness in $G_k = \sum_{4a + 6b = k} w(a, k) G_4^a G_6^b$, quadratic convolution identity, low-weight values, bridge to `ratEisensteinRepr` at weights $12 D$, and targets $\lambda(k), \mu(k)$. |
| `Papers/arxiv_2605_09738/PowersOfTwo.lean` | Base cases ($k = 4, 6$) and inductive step (`powers_of_two_step`) for Proposition `Powers-of-2` via Hurwitz's recurrence modulo $2$. |
| `Papers/arxiv_2605_09738/ModSixOneFour.lean` | Section 3 Case 1 ($k = 6n + 2$, Romik's identity) and Case 3 ($k = 6n + 4$, Mertens–Rolen Theorem 3): paired recurrences, middle/one-power-of-$2$/no-powers-of-$2$ $2$-adic valuations, and $\mu$-strictness. |
| `Papers/arxiv_2605_09738/ModSixZero.lean` | Section 3 Case 2 ($k = 6n$, $n \ge 2$, Mertens–Rolen Theorem 2): paired recurrence and $2$-adic coefficient valuations for both non-power-of-two $n$ and dyadic $n = 2^m$. |
| `Papers/arxiv_2605_09738/LowerBoundAndMin.lean` | Unified strong induction proving Proposition `Powers-of-2`, the universal lower bound $v_2(w(a, k)) \ge \lambda(k)$, Proposition `Min-Witness` (a) and (b) (with $k = 6$ counterexample and sharp $n \ge 2$ theorem), and **Theorem `MainResult`**. |
| `Papers/arxiv_2605_09738/FaberIrreducibility.lean` | Section 5 explicit formula and $2$-adic bounds for $t_{12 D, r}$, three-range bounds for $E_k^2 + E_{2k}$, trinomial Newton-polygon bound, **Theorem `FaberIrred`**, **Theorem `t:linearcombo`**, and concrete weight-$24$/$48$ witnesses. |
| `Papers/arxiv_2605_09738.lean` | Top-level umbrella module re-exporting all submodules. |

## Paper-to-Lean Correspondence

| Paper Reference (`EisenRecCoefv3.tex`) | Mathematical Statement | Lean Declaration(s) |
|:--- |:--- |:--- |
| §1, display (`lines 65–66`) | Expansion $G_k = \sum_{4a + 6b = k} w(a, k) G_4^a G_6^b$ and uniqueness | `Papers.arxiv_2605_09738.wCoeff`, `eisensteinG_eq_sum_wCoeff`, `eq_wCoeff_of_eisensteinG_eq_sum` |
| **Theorem 1** (`\label{MainResult}`, `lines 69–78`) | For even $k \ge 4$, $\min_a v_2(w(a, k)) = 0$ if $k = 2^r$, else $s(k) - 2$ (González's Conjecture 8; includes González's Theorem 7 bound $\ge 0$) | `Papers.arxiv_2605_09738.main_result`, `main_result_cases`, `main_result_padicValRat`, `main_result_finset_inf` |
| **Theorem 2** (`\label{FaberIrred}`, `lines 84–86, 409–453`) | For $k = 12 D$ with $D$ a power of $2$, the rational Faber polynomial of $E_k^2 + E_{2k}$ is irreducible over $\mathbb{Q}$ | `Papers.arxiv_2605_09738.faber_irred` (concrete witness: `faber_irred_twelve`) |
| **Theorem 3** (`\label{t:linearcombo}`, `lines 96–98, 472–595`) | For $k = 12 D$ ($D = 2^r$), $0 \le a_1 < \cdots < a_t \le \ell$, and $m_1, \frac{1}{2}\sum_{j=1}^t m_j$ odd integers, the Faber polynomial of $\sum_{j=1}^t m_j E_{2^{a_j} k}^{2^{\ell - a_j}}$ is irreducible over $\mathbb{Q}$ | `Papers.arxiv_2605_09738.faber_irred_linear_combo`, `faber_irred_linear_combo_Icc` (concrete witness: `faber_irred_linear_combo_witness`) |
| **Proposition 4** (`\label{Powers-of-2}`, `lines 104–126`) | For $m \ge 0$ and $k = 2^{m + 2}$, $v_2(w(2^m, k)) = 0$ and $v_2(w(a, k)) > 0$ for $a \neq 2^m$ | `Papers.arxiv_2605_09738.powers_of_two` |
| §2 (`\label{classical_rec}`, `lines 115–117`) | Hurwitz's quadratic recurrence $(n - 3)(2n - 1)(2n + 1) G_{2n} = 3 \sum_{p + q = n} (2p - 1)(2q - 1) G_{2p} G_{2q}$ | `ModularForm.hurwitz_eisensteinG_recurrence`, `hurwitz_eisensteinG_recurrence_antidiagonal` |
| §3 (`lines 132–140`) | Universal lower bound $v_2(w(a, k)) \ge \lambda(k)$ for all even $k \ge 4$ | `Papers.arxiv_2605_09738.v2_wCoeff_ge_lambda` |
| §3.1 (`lines 145–192`) | Romik's identity for $G_{6n + 2}$ and paired $2$-adic valuation bounds | `ModularForm.romik_six_mul_add_two_eisensteinG_recurrence`, `Papers.arxiv_2605_09738.eisensteinG_six_mul_add_two_eq_paired_sum`, `six_mul_add_two_recurrence_analysis` |
| §3.2 (`lines 217–264`) | Mertens–Rolen Theorem 2 for $G_{6n}$ ($n \ge 2$) and paired $2$-adic valuation bounds | `ModularForm.mertens_rolen_six_mul_eisensteinG_recurrence`, `Papers.arxiv_2605_09738.eisensteinG_six_mul_eq_paired_sum`, `six_mul_recurrence_analysis_not_pow2`, `six_mul_recurrence_analysis_pow2` |
| §3.3 (`lines 273–317`) | Mertens–Rolen Theorem 3 for $G_{6n + 4}$ and paired $2$-adic valuation bounds | `ModularForm.mertens_rolen_six_mul_add_four_eisensteinG_recurrence`, `Papers.arxiv_2605_09738.eisensteinG_six_mul_add_four_eq_paired_sum`, `six_mul_add_four_recurrence_analysis` |
| **Proposition 5(a)** (`\label{Min-Witness}`(a), `lines 344, 354–378`) | For even non-power-of-two $k \ge 6$ not of the form $6 \cdot 2^r$, $v_2(W_{k, \mu(k)}) = \lambda(k)$ and $v_2(W_{k, b}) > \lambda(k)$ for $b < \mu(k)$ | `Papers.arxiv_2605_09738.min_witness_part_a` |
| **Proposition 5(b)** (`\label{Min-Witness}`(b), `lines 345–346, 381–393`) | For $k = 6n$ with $n = 2^r \ge 2$, $v_2(W_{k, n}) = 0$, $v_2(W_{k, 0}) = 1$, and $v_2(W_{k, b}) > 1$ for $b \notin \{0, n\}$ (plus $k = 6$ boundary analysis) | `Papers.arxiv_2605_09738.min_witness_part_b`, `v2_WCoeff_mu_eq_lambda`, `WCoeff_six_zero`, `min_witness_part_b_false_at_six` |
| §5 (`lines 399–402`) | Level-one Faber polynomial $f / (\Delta^D E_{k'}) = P_f(j)$ and $\mathbb{Q}$-descent | `Papers.arxiv_2605_09738.ModularForm.levelOneFaberPoly`, `levelOneFaberPoly_eval_j_mul`, `ratLevelOneFaberPoly` |
| §5 (`lines 420–434`) | Explicit formula for $t_{12 D, r}$ ($0 \le r < D$), $v_2(\pi^{12 D}/\zeta(12 D)) = 0$, $v_2(t_{12 D, 0}) = 8 D - 1$, and $v_2(t_{12 D, r}) \ge 8(D - r) + 1$ | `Papers.arxiv_2605_09738.coeff_eisensteinFaberPoly_lt`, `Papers.arxiv_2605_09738.ModularForm.padicValRat_two_piPowDivZetaTwelve_two_pow`, `v2_coeff_zero_eisensteinFaberPoly`, `v2_coeff_eisensteinFaberPoly_ge` |
| §5 (`lines 435–449`) | Monic-normalized Faber polynomial of $E_k^2 + E_{2k}$ and three-range coefficient valuation bounds | `Papers.arxiv_2605_09738.monicEisensteinSqAddFaberPoly_eq`, `v2_coeff_zero_monicEisensteinSqAddFaberPoly`, `v2_coeff_lt_monicEisensteinSqAddFaberPoly`, `v2_coeff_mid_monicEisensteinSqAddFaberPoly`, `v2_coeff_gt_monicEisensteinSqAddFaberPoly` |
| §5 (`lines 451–466`) | Dumas's $2$-adic single-segment Newton polygon irreducibility criterion over $\mathbb{Q}$ | `Papers.arxiv_2605_09738.Polynomial.irreducible_of_twoAdic_dumas`, `irreducible_C_mul_of_twoAdic_dumas` |
