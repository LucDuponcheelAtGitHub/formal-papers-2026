# Settling the Optimal Exponent Relating Sumsets and Difference Sets (`arXiv:2607.27199`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Haowei Lin, Shanda Li
- **Source**: `main.tex` (`arXiv:2607.27199v1`)
- **Umbrella module**: `Papers.arxiv_2607_27199` (`Papers/arxiv_2607_27199.lean`)
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Formalization Notes

None.

Every theorem, lemma, formula, and numerical bound in `main.tex`
(`arXiv:2607.27199`, Sections 1–2 and 4) holds as stated and is formalized directly without
additional assumptions or modifications to the mathematical claims. In particular, the strict
inequality $C(A) < 2$ for every finite set $A \subset \mathbb{Z}$ with $|A| \ge 2$ (invoked in the
proof of Corollary `cor:supremum` via a reference to Staps) is proved directly in Lean with standard
axioms via `Finset.addSubExponent_lt_two_of_isAddTorsionFree`.

## Source & Attribution

- **Title**: *Settling the Optimal Exponent Relating Sumsets and Difference Sets*
- **Author(s)**: Haowei Lin, Shanda Li
- **Copyright**: Copyright © 2026 Haowei Lin, Shanda Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.27199 (`arXiv:2607.27199`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Results

This is a complete, `sorry`-free Lean 4 formalization of the mathematical results in
`arXiv:2607.27199`, proving unconditionally under standard Lean axioms that:

1. For every positive even integer $K$, the explicit finite integer set
   `Additive.SumDiff.witnessSet K` ($A_K \subset \mathbb{Z}$) satisfies $|A_K| \ge 2$ and
   $$C(A_K) = \frac{\log \sigma[A_K]}{\log \delta[A_K]} > \frac{2K}{K + 3}$$
   (`Additive.SumDiff.addSubExponent_witnessSet_gt`).
2. Combined with the classical Ruzsa inequality $\sigma[A] \le \delta[A]^2$ for finite nonempty
   subsets of abelian groups, the least universal exponent $c$ for which $\sigma[A] \le \delta[A]^c$
   holds across all finite nonempty sets $A \subset \mathbb{Z}$ (and across all finite nonempty
   subsets of arbitrary additive commutative groups $G$) is $c = 2$
   (`Additive.SumDiff.isLeast_universal_sumDiffExponent_int`,
   `Additive.SumDiff.isLeast_universal_sumDiffExponent`).
3. Over finite subsets $A \subset \mathbb{Z}$ with $|A| \ge 2$, the supremum $\sup_A C(A)$ equals
   $2$ (`Additive.SumDiff.isLUB_addSubExponent_int`, `Additive.SumDiff.sSup_addSubExponent_int`) and
   is not attained by any finite integer set of size at least $2$
   (`Additive.SumDiff.not_exists_attaining_supremum_int`, proved directly from the strict
   torsion-free bound `Finset.addSubExponent_lt_two_of_isAddTorsionFree`).

Note that Section 3 of the paper (`Use of AI Tools`, including Table 1 of search milestones) is
historical commentary and is not formalized.

## Module Structure

### Shared Additive Combinatorics Infrastructure
- [`PaperLib.Combinatorics.Additive.SumDiffExponent`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Additive/SumDiffExponent.lean):
  multiplicative and additive sum--difference exponents (`Finset.mulDivExponent`,
  `Finset.addSubExponent`), translation and inversion invariances, real-exponent classical Ruzsa
  bounds, and strict torsion-free inequalities $1/2 < C(A) < 2$ for finite subsets of size at
  least $2$ (via Cauchy--Davenport, Plünnecke--Petridis magnification, and bipartite double
  counting), together with binary torsion sharpness witnesses.

### Paper Modules (`Papers/arxiv_2607_27199/`)
- [`DigitGadget.lean`](Papers/arxiv_2607_27199/DigitGadget.lean) — Section 2.1 (ll. 189–241): the 6-element seed set
  $W = \{0, 1, 2, 4, 5, 9\}$, $\Delta = W - W$, modular properties modulo $12$ (`eq:seed`), the
  base-12 gadget $Y_j \subset [0, 12^j)$ of cardinality $6^j$ (`eq:Ysize`), and full modular sumset
  coverage $(Y_j + Y_j) \bmod 12^j = \mathbb{Z}/12^j\mathbb{Z}$ for $j \ge 1$ (`lem:full-sum`).
- [`CarryAutomaton.lean`](Papers/arxiv_2607_27199/CarryAutomaton.lean) — Section 2.1 (ll. 238–368): unique balanced
  base-12 representation, bounded-carry characterization (`eq:carry-equation`), the three-state
  carry automaton and transition matrix `transMat` (`eq:transition-table`), the recurrence
  $t_{j+2} = 13 t_{j+1} - 16 t_j$ and closed form (`lem:difference-recurrence`, `eq:t-closed`),
  and the numerical estimates $\lambda / 12 < 31 / 32$ and $(31 / 32)^{22} < 1 / 2$
  (`lem:lambda-bound`).
- [`OuterBasis.lean`](Papers/arxiv_2607_27199/OuterBasis.lean) — Section 2.2 (ll. 370–416): parameters $s = 2^K + 1$,
  $Q = s^2$, $m = (s - 1)/2$ (`eq:parameters1`), horizontal and vertical subsets $H, V$, symmetric
  basis $I = H \cup V$ and punctured basis $B = I \setminus \{0\}$ in $\mathbb{Z}/Q\mathbb{Z}$
  (`eq:I-size`), and the basis covering lemma (`lem:outer-basis`).
- [`IntegerLifting.lean`](Papers/arxiv_2607_27199/IntegerLifting.lean) — Section 2.5 (ll. 504–528): two-block integer
  lifting $A = R + q\{0, 1\}$ (`doubleBlock`), exact cardinality $2|R|$, sumset lower bound
  $|A + A| \ge 3|(R + R) \bmod q|$, and difference-set upper bound
  $|A - A| \le 4|(R - R) \bmod q|$ (`lem:lifting`).
- [`CRTConstruction.lean`](Papers/arxiv_2607_27199/CRTConstruction.lean) — Sections 2.3–2.4 (ll. 417–503): parameters
  $d = 22(K + 2)$, $n = 12^d$, $q = Qn$ (`eq:parameters2`), coprimality $\gcd(Q, n) = 1$, CRT
  ring isomorphism, sets $\mathcal{R}$ (`eq:Rcal`), $R$ (`eq:R-explicit`), and $A_K$
  (`eq:A-definition`, `eq:A-size`), and exact modular sumset and difference-set counts
  (`lem:mod-sum`, `lem:mod-diff`).
- [`MainTheorem.lean`](Papers/arxiv_2607_27199/MainTheorem.lean) — Sections 1, 2.6, and 4 (ll. 130–186, 529–618,
  736–747): classical inequalities (`eq:classical-sum-difference`, `eq:upper-bound`), small
  parameter bounds (`eq:alpha`, `eq:beta`), lower bound $C(A_K) > 2K / (K + 3)$ and least
  universal exponent $2$ (`thm:main`), supremum and non-attainment (`cor:supremum`), and the
  concrete $K = 2$ sanity check (`witnessSet_two_sanity`).
