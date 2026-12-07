# The 1/3-Phenomenon of Placement Probabilities of Tilings in the Semiregular Hexagon (`arXiv:2607.10449v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Marcus Schönfelder**, *The 1/3-phenomenon of placement probabilities of
tilings in the semiregular hexagon*, `arXiv:2607.10449v2` (`math.CO`, 2026), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Author of source paper: **Marcus Schönfelder** (`arXiv:2607.10449v2`, `math.CO`, 2026).
All Lean declarations below are verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

### 1. Coordinate-Offset Typo $y$ vs. $y + 1$ in Recurrence `\eqref{arec}` (`main.tex:448--452`, `arXiv:2607.10449v2`)

- **Location**: Section 3.1, proof of Proposition 3.5, Equation `\eqref{arec}`
  (`main.tex`, lines 448--452), the accompanying printed $I$-recurrences (`\eqref{brec}` at lines
  457--461 and the $c$-, $x$-, and $y$-recurrences at lines 467--471, 493--497, and 503--506), and
  the Mathematica definitions `Ifunk` and `ISummand` in the accompanying notebook
  `The_1_3-phenomenon_of_tilings_in_semiregular_hexagons.nb` (lines 76 and 117).
- **Note**: In `main.tex` lines 351 and 435 (`\eqref{IFform}`), the binomial factor in
  $I_{a,b,c,x,y}(j; n)$ is $\binom{c + 2n + i + x - y - 2}{x + 2n - 1}$, whereas `Ifunk` and
  `ISummand` in `The_1_3-phenomenon_of_tilings_in_semiregular_hexagons.nb` (lines 76 and 117) write
  `Binomial[c + x - y - 1 + 2 n + k, x + 2 n - 1]` (corresponding to replacing $y$ by $y - 1$ in
  the definition of $I$). Consequently, the printed three-term recurrence `\eqref{arec}` at
  `main.tex` lines 448--452 fails for the mathematical sum $I_{a,b,c,x,y}(a + 2n; n)$ defined in
  `\eqref{IFform}`: at $(a, b, c, x, y, n) = (0, 0, 0, 0, 0, 1)$, the left-hand side of
  `\eqref{arec}` evaluates to $3 \neq 0$.
- **Lean Counterexample**: `Papers.arxiv_2607_10449.not_printed_arec_sumI_top`
  (`Papers/arxiv_2607_10449/HypergeometricShape.lean`).
- **Adjusted formulation & Downstream Impact**: Replacing $y$ by $y + 1$ in the polynomial
  coefficients of `\eqref{arec}` (and correspondingly in the $x$- and $y$-recurrences at lines
  493--497 and 503--506) yields exact Wilf--Zeilberger recurrences for
  $I_{a,b,c,x,y}(a + 2n; n)$, proved in
  `Papers.arxiv_2607_10449.repaired_arec_sumI_top`,
  `Papers.arxiv_2607_10449.recIx2_sumI_top`, and
  `Papers.arxiv_2607_10449.recIy2_sumI_top`. Proposition 3.5 and all
  downstream results, including Theorem 1.1, remain valid without change.

## Source & Attribution

- **Title**: *The 1/3-phenomenon of placement probabilities of tilings in the semiregular hexagon*
- **Author(s)**: Marcus Schönfelder
- **Copyright**: Copyright © 2026 Marcus Schönfelder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.10449 (`arXiv:2607.10449v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All theorems, propositions, lemmas, corollaries, definitions, and explicit examples in
`main.tex` (`arXiv:2607.10449v2`) are formalized in
`namespace Papers.arxiv_2607_10449` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external axiom pillars or conjecture binders.

One repairable coordinate-offset discrepancy in the printed recurrence `\eqref{arec}` (`main.tex`
lines 448--452) is documented in `## Formalization Notes` (with public counterexample theorem
`Papers.arxiv_2607_10449.not_printed_arec_sumI_top` and sharp repaired recurrence
`Papers.arxiv_2607_10449.repaired_arec_sumI_top`, from which Proposition 3.5 and all downstream
results are proved). The computer-algebra procedures in Sections 2--4 (`fastZeil.m` and
`HolonomicFunctions.m` calls) are represented mathematically via explicit Wilf--Zeilberger
rational certificates and algebraic reduction identities verified directly in Lean.

## Module Map & TeX Correspondence

| Module | Contents & `main.tex` (`arXiv:2607.10449v2`) Correspondence |
| --- | --- |
| `Papers/arxiv_2607_10449/LozengeTiling.lean` | Section 1 (`lines 174--223`): triangular grid `HexTriangle`, dual graph `hexDualGraph`, lozenge tilings `LozengeTiling` as perfect matchings, horizontal lozenge determination `LozengeTiling.ext_hasHorizAt`, bijection `lozengeTilingEquivBoxPlanePartition` with boxed plane partitions, and MacMahon's box formula `card_lozengeTiling_eq_macMahon`. |
| `Papers/arxiv_2607_10449/PlacementSymmetry.lean` | Sections 1.2, 3, 3.2, 3.3 (`lines 215--223`, `314--320`, `629--680`): `hexHorizProb`, `placementProb`, scale-shift invariance `placementProb_add_shift`, vertical reflection `placementProb_reflect`, $180^\circ$ rotation `placementProb_rot180`, and $120^\circ$ cyclic cover identity `placementProb_rot120_sum_eq_one`. |
| `Papers/arxiv_2607_10449/HolonomicRecurrence.lean` | Sections 1.2, 2, 3.1 (`lines 227--304`, `350--425`, `611--625`): `intBinom`, `pochhammerQ`, `termI`, `sumI`, `termF`, `sumF`, `IsHolonomicSeq`, `shiftOp`, Wilf--Zeilberger telescoping, auxiliary Kravchuk polynomial recurrences/annihilators (retained from `v1`), `ratEval`, `IsEventuallyRatMul`, Lemma 3.6 (`\label{recpreserv}`: `isEventuallyRatMul_of_linearRecurrence`), `binomScale`, and `HasOneThirdShape`. |
| `Papers/arxiv_2607_10449/HypergeometricShape.lean` | Sections 2, 3.1 (`lines 261--269`, `433--510`): proper hypergeometric terms `ProperHypergeomData` and `IsProperHypergeometricOn` (Section 2 Definition and Remark, with ratio theorems and positive/negative witnesses), `sumI_top`, `sumF_top`, `scaleI`, `scaleF`, counterexample `not_printed_arec_sumI_top` and repair `repaired_arec_sumI_top` for `\eqref{arec}`, and parameter-shift WZ recurrences in $a, b, c, x, y$ for `sumI_top`. |
| `Papers/arxiv_2607_10449/BaseCaseRecurrence.lean` | Section 3.1 (`lines 511--597`): parameter-shift WZ recurrences in $a, b, c, x, y$ for `sumF_top` (`recFa_sumF_top` through `recFy2_sumF_top`) and exact base-case evaluations `sumI_top_zero_eq`, `sumI_top_one_eq`, `sumF_top_zero_eq`, `sumF_top_one_eq`. |
| `Papers/arxiv_2607_10449/AsymptoticShape.lean` | Section 3.1 (`lines 397--405`, `429--598`): Proposition 3.5 (`\label{IFshape}`: `isEventuallyRatMul_sumI_top` and `isEventuallyRatMul_sumF_top`). |
| `Papers/arxiv_2607_10449/PlanarLGV.lean` | Section 3 (`lines 323--330`): Lindström--Gessel--Viennot non-intersecting lattice path bijection with boxed plane partitions, East-step counting characterization of horizontal lozenges, and adjugate bilinear formula `hexHorizProb_eq_adjugate_bilinear`. |
| `Papers/arxiv_2607_10449/FischerFormula.lean` | Section 3 (`lines 323--391`): Theorem 3.2 (`\label{fischer}`: `hexHorizProb_eq_fischerFormula`), Corollary 3.3 (`\label{corform}`: `placementProb_eq_fischerFormula`), `\eqref{IFform}` (`placementProb_eq_sum_sumI_mul_sumF`), and Lemma 3.4 (`\label{redA}`: `placementProb_sub_sub_one_a`). |
| `Papers/arxiv_2607_10449/ParameterReduction.lean` | Sections 3--4 (`lines 310--312`, `601--843`): Theorem 3.1, Theorem 3.7, Theorem 3.8, Corollary 3.9, Theorem 3.10, `holoSummand`, `\eqref{xrec}`, Corollary 4.1, the $y$-difference recurrence, and Corollary 4.2. |
| `Papers/arxiv_2607_10449/MainResults.lean` | Sections 1.2, 4 (`lines 227--242`, `846`): Fulmek--Krattenthaler center formula `placementProb_center_eq`, **Theorem 1.1** (`\label{1/3}`: `placementProb_hasOneThirdShape`, `exists_ratFunc_placementProb`), combined MacMahon fixed-lozenge enumeration formula `exists_ratFunc_card_lozengeTiling_hasHorizAt`, and all eight explicit closed forms of Example 1.2. |
| `Papers/arxiv_2607_10449.lean` | Root umbrella module re-exporting all ten submodules. |
