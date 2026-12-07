# Quartic Rational Diophantine Quadruples and the Euler Surface

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Alen Andrašek, Matija Kazalicki, and Domagoj Vlah
- **Source**: `arXiv:2604.19140v1` (`main.tex`)
- **Umbrella module**: `Papers/arxiv-2604.19140.lean` (`Papers.arxiv_2604_19140`)

## Source & Attribution

- **Title**: *Quartic Rational Diophantine Quadruples and the Euler Surface*
- **Author(s)**: Alen Andrašek, Matija Kazalicki, Domagoj Vlah
- **Copyright**: Copyright © 2026 Alen Andrašek, Matija Kazalicki, Domagoj Vlah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.19140v1 (`arXiv:2604.19140v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All Lean declarations in this directory are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported megatheorems and zero open-conjecture hypotheses.

- **Formalized content**:
  - **Higher-power rational Diophantine $m$-tuples** (Section 1, Definition 1.1) modeled as finite subsets `S : Finset ℚ` of cardinality $m$ consisting of nonzero rationals whose distinct pairwise products increased by $1$ are $k$-th powers in $\mathbb{Q}$, together with the injective indexed-family equivalence and classical $k = 2$ benchmarks of Diophantus and Fermat.
  - **Euler and Fermat–Euler projective surfaces** $\mathcal{E}_k : X^k + Y^k = Z^k + W^k$ in $\mathbb{P}^3(K) = \mathbb{P}(K, \mathrm{Fin}\,4 \to K)$ (`MvPolynomial.hypersurfaceLocus`), scale-invariant coordinate ratios and Zariski-open nondegeneracy loci, Jacobian smoothness for $(k : K) \neq 0$, and the explicit projective linear equivalence over $\mathbb{Q}(\zeta_8)$ (`CyclotomicField 8 ℚ`) identifying $\mathcal{E}$ with the Fermat quartic $X^4 + Y^4 + Z^4 + W^4 = 0$.
  - **Quartic compatibility reduction and Euler-to-quadruple map** (Proposition 1.3 and Section 2, Propositions 2.1–2.3): algebraic root parametrization and converse reconstruction, height-bounded search reduction equation, all four explicit computational 4-tuples from Section 2 (the two rational almost-quadruples with proofs that $bd + 1$ is not a fourth power in $\mathbb{Q}$, and the two quartic Diophantine quadruples realized as images of `[158 : 59 : 134 : 133]` and `[134 : 133 : 158 : 59]` on $\mathcal{E}(\mathbb{Q})$), specialization to $v = 0, ru = tw$, and the rational map from $\mathcal{E}(\mathbb{Q})$ to quartic rational Diophantine quadruples with its exact nondegeneracy criterion.
  - **Euler's degree-$7$ rational curve and infinitude of quartic quadruples** (Section 1, Theorem 1.2): Euler's homogeneous degree-$7$ morphism $\mathbb{P}^1(\mathbb{Q}) \to \mathcal{E}(\mathbb{Q})$, its $(1, t)$ specialization and factored rational formulas $a(t), b(t), c(t), d(t)$, exact identification of the rational exceptional set as $\{-1, 0, 1\}$ via the rational root theorem, and the proof that infinitely many quartic rational Diophantine quadruples exist.
  - **Higher exponents and the Batta–Szikszai–Tengely cubic family** (Section 3, Theorem 3.1 and Remark 3.2): general-$k$ compatibility reduction, both the even-exponent ($k = 2m$) and square-ratio ($W / Z = \lambda^2$, covering odd $k$) constructions of $k$-th power rational Diophantine quadruples from $\mathcal{E}_k(\mathbb{Q})$, recovery of the Batta–Szikszai–Tengely cubic ($k = 3$) family in both $K$- and $t = K^{-3}$-coordinates for all $K \in \mathbb{Q}^\times \setminus \{\pm 1\}$, and infinitude of cubic rational Diophantine quadruples.
- **Unformalized narrative background**:
  - The empirical computer-search census counts in Section 2 ($219{,}415{,}142$ candidate pairs, $569$ unique triples, and $11{,}785$ CPU hours up to height $B = 100{,}000$) and the expository literature-survey remarks on K3 Picard numbers, $48$ lines, Bremner's degree-$<50$ parametrization census, and Bombieri–Lang / Ekl $k = 6$ heuristics (Section 2, lines 461–464; Section 3, lines 658–666) are contextual prose rather than proved theorems of the paper.

## Module Overview

| Module | Source coverage | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2604.19140/Defs.lean` | Section 1 (Def. 1.1, lines 56–68), Section 2 (lines 458–461), Section 3 (line 662) | `IsPowerDiophantineTuple`, `fermatEulerSurface`, `eulerSurface`, `IsEulerNondeg`, `IsFermatEulerNondeg`, `isSmoothHypersurfaceForm_fermatEulerPoly`, `exists_projEquiv_eulerSurface_fermatQuartic_cyclotomicEight` |
| `Papers/arxiv-2604.19140/RootParametrization.lean` | Section 2 (root parametrization, search curves, computational 4-tuples, lines 184–294) | `quarticParam_identities_of_pow`, `quarticParam_pow_of_compatibility`, `ratHeight`, `quarticSearch_curve_iff`, `almostQuadrupleOne_not_exists_bd_pow`, `isPowerDiophantineTuple_searchQuadrupleOne`, `searchQuadrupleOne_eq_eulerMapQuadruple` |
| `Papers/arxiv-2604.19140/EulerSurface.lean` | Section 1 (Prop. 1.3) and Section 2 (Props. 2.1–2.3, lines 295–456) | `quarticReduction_third_iff`, `quarticReduction_second_iff_of_ne_diagonal`, `quarticAutoSquare_special`, `mem_eulerSurface_iff_specialQuartic`, `mem_eulerSurface_iff_eulerSpec_compatibility`, `eulerMapQuadruple`, `isPowerDiophantineTuple_eulerMapQuadruple_iff` |
| `Papers/arxiv-2604.19140/EulerParametrization.lean` | Section 1 (Thm. 1.2, Euler's degree-$7$ curve and $(1, t)$ family, lines 94–96, 134–175) | `eulerParam_quartic_identity`, `eulerProjCurve`, `eulerCurvePoint`, `eulerCurveQuadruple_eq_factored`, `isPowerDiophantineTuple_eulerCurveQuadruple_iff`, `exists_finite_exceptional_eulerCurveQuadruple`, `infinite_quartic_rational_diophantine_quadruples` |
| `Papers/arxiv-2604.19140/HigherExponents.lean` | Section 3 (Thm. 3.1, Remark 3.2, lines 465–656) | `generalReduction_third_iff`, `generalReduction_square_eq`, `isPowerDiophantineTuple_fermatEulerEven`, `isPowerDiophantineTuple_fermatEulerOdd`, `bstCubicQuadruple_eq_bstCubicParamQuadruple`, `isPowerDiophantineTuple_bstCubicQuadruple`, `infinite_cubic_rational_diophantine_quadruples` |
