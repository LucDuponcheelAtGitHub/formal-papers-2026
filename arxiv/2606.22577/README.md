# A Scalar $c_0$-Approximation Criterion and Gap-Coordinate Preduals for Lipschitz-Free Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2606.22577` by Luigi D'Onofrio.

## Source & Attribution

- **Title**: *A scalar $c_0$-approximation criterion and gap-coordinate preduals for Lipschitz-free spaces*
- **Author(s)**: Luigi D'Onofrio
- **Copyright**: Copyright © 2026 Luigi D'Onofrio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.22577 (`arXiv:2606.22577v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

D'Onofrio develops an abstract scalar $c_0$-approximation criterion for recognizing isometric
preduals and biduals from a countable norming family of dual functionals, and applies it to
Lipschitz-free spaces $\mathcal{F}(M)$ and pointed Lipschitz algebras $\mathrm{Lip}_0(M)$:

1. **Abstract scalar $c_0$-criterion (Section 2)**: Given a Banach space $E$, a countable norming
   family $(f_n)_{n \in \mathbb{N}} \subset B_{E^*}$ inducing the isometric coordinate map
   $V : E \to \ell^\infty(\mathbb{N}, \mathbb{R})$, and the quotient
   $Y = \ell^1(\mathbb{N}, \mathbb{R}) / \ker V^\sharp \subset E^*$, assuming the evaluation map
   $J : E \to Y^*$ is a surjective isometry, the restriction map $\Lambda : Y \to E_{c_0}^*$ onto
   the $c_0$-subspace $E_{c_0} = \{x \in E : V x \in c_0\}$ is a surjective linear isometry if and
   only if every $x \in E$ is the coordinatewise limit of a norm-bounded sequence in $E_{c_0}$.
   When this holds, the sequence can be chosen inside $\|x\| B_{E_{c_0}}$, coordinatewise
   convergence agrees with $\sigma(E, Y)$-convergence on bounded sequences, and
   $E_{c_0}^{**} \simeq_{\mathrm{li}} E$ canonically.
2. **Compact support and canonical bidual quotient (Section 3)**: Bounded-support Lipschitz
   functions $\mathrm{Lip}_{0,bs}(M)$ are weak-star dense in $\mathrm{Lip}_0(M)$ for every pointed
   metric space $(M, d, 0)$. When $M$ is proper, McShane extension yields norm-preserving compactly
   supported cut-offs, weak-star density of $\mathrm{Lip}_{0,c}(M)$ inside balls of equal radius,
   an isometric restriction $R : \mathcal{F}(M) \to G_0(M)^*$ for
   $G_0(M) = \overline{\mathrm{Lip}_{0,c}(M)}$, and a weak-star continuous metric quotient map
   $R^* : G_0(M)^{**} \to \mathrm{Lip}_0(M)$.
3. **Coordinate families in $\mathcal{F}(M)$ (Section 4)**: For a metric quotient coordinate family
   $\mu = (\mu_n)_{n \in \mathbb{N}} \subset B_{\mathcal{F}(M)}$, $c_0$-admissibility yields
   canonical linear isometric identifications $\mathcal{F}(M) \simeq_{\mathrm{li}} E_{c_0}(\mu)^*$
   and $E_{c_0}(\mu)^{**} \simeq_{\mathrm{li}} \mathrm{Lip}_0(M)$; on proper spaces, inclusion
   $\mathrm{Lip}_{0,c}(M) \subset E_{c_0}(\mu)$ suffices for $c_0$-admissibility.
4. **Gap coordinates on countable closed subsets of $[0, \infty)$ (Section 5)**: For an infinite
   countable closed subset $K \subset [0, \infty)$ containing $0$, the bounded connected components
   $I = (a_I, b_I) \in \mathcal{G}(K)$ of $I_K \setminus K$ induce an isometric decomposition
   $\mathcal{F}(K) \simeq_{\mathrm{li}} \ell^1(\mathcal{G}(K))$ and
   $\mathrm{Lip}_0(K) \simeq_{\mathrm{li}} \ell^\infty(\mathcal{G}(K))$ via gap molecules
   $\mu_I = m_{b_I, a_I}$. The gap family is $c_0$-admissible even when $K$ has accumulation points,
   and $E_{\mathrm{gap}}(K)$ coincides with Dalet's predual $S(K)$, recovering canonical
   isometric dualities $S(K)^* \simeq_{\mathrm{li}} \mathcal{F}(K)$ and
   $S(K)^{**} \simeq_{\mathrm{li}} \mathrm{Lip}_0(K)$ and giving an explicit adjacent-slope
   description on $K = \{0\} \cup \{1/(n+1) : n \in \mathbb{N}\}$.
5. **Proper discrete spaces (Section 6)**: On any infinite pointed proper discrete metric space,
   enumerating all normalized elementary molecules $m_{p, q}$ ($p \neq q$) gives a $c_0$-admissible
   metric quotient coordinate family whose $c_0$-subspace $E_{\mathrm{mol}}(M)$ equals Dalet's
   predual $S(M)$.

## Module Map

- `PaperLib/Analysis/NormedSpace/MetricQuotient.lean`: Reusable Banach-space theory of metric
  quotient continuous linear maps (`ContinuousLinearMap.IsMetricQuotient`), canonical isometric
  quotient factorizations, and duality between metric quotient maps and isometric adjoints.
- `Papers/arxiv_2606_22577/ScalarCriterion.lean`: Section 2 (`def:scalar-setting`,
  `thm:scalar-c0`, `cor:biduality`).
- `Papers/arxiv_2606_22577/CompactSupport.lean`: Section 3 (`thm:APPP`, `lem:cutoff`,
  `cor:compact-density`, `prop:G0-quotient`).
- `Papers/arxiv_2606_22577/CoordinateFamilies.lean`: Section 4 (`def:coordinate-quotient`,
  `prop:admissible`, `cor:compact-admissible`) plus general definitions and characterizations of
  $\mathrm{lip}_0(M)$ (`littleLipZero`) and Dalet's predual $S(M)$ (`daletPredual`).
- `Papers/arxiv_2606_22577/GapDecomposition.lean`: Section 5, Part 1 (`lem:gap-FK`: gap components,
  isometric embedding $\mathcal{F}(K) \hookrightarrow L^1(\mathbb{R})$, and isometric gap
  synthesis $\ell^1(\mathcal{G}(K)) \simeq_{\mathrm{li}} \mathcal{F}(K)$).
- `Papers/arxiv_2606_22577/GapCoordinates.lean`: Section 5, Part 2 (`prop:gap-admissible`,
  `thm:gap-dalet`, and Example 5.4 on $\{0\} \cup \{1/(n+1) : n \in \mathbb{N}\}$).
- `Papers/arxiv_2606_22577/ProperDiscrete.lean`: Section 6 (`prop:proper-discrete` and concrete
  witness on $\mathbb{Z}$).
- `Papers/arxiv_2606_22577.lean`: Umbrella module re-exporting all paper modules.

## Paper-to-Lean Correspondence

| Paper Item (`c0_gap_coordinate_article.tex`) | Module | Lean Declarations (`Papers.arxiv_2606_22577`) |
|:--- |:--- |:--- |
| Definition 2.1 (`def:scalar-setting`, L184–216) | `ScalarCriterion` | `IsScalarNormingFamily`, `coordMapV`, `predualSumVSharp`, `AtomicPredual`, `atomicPredualInclusion`, `evalMapJ`, `c0Subspace`, `isClosed_c0Subspace`, `restrictionLambda` |
| Theorem 2.2 (`thm:scalar-c0`, L229–259) | `ScalarCriterion` | `scalar_c0_criterion`, `scalar_c0_criterion_iff`, `scalar_c0_criterion_norm_le`, `tendsto_coord_iff_tendsto_atomicPredual` |
| Corollary 2.3 (`cor:biduality`, L385–391) | `ScalarCriterion` | `bidualIsoOfScalarC0`, `bidualIsoOfScalarC0_spec` |
| Theorem 3.1 (`thm:APPP`, L433–440) | `CompactSupport` | `lipZeroBoundedSupport`, `tendsto_weakStar_lipZeroBoundedSupport`, `dense_weakStar_lipZeroBoundedSupport` |
| Lemma 3.2 (`lem:cutoff`, L451–461) | `CompactSupport` | `lipZeroCompactSupport`, `exists_compactSupport_cutoff` |
| Corollary 3.3 (`cor:compact-density`, L496–500) | `CompactSupport` | `tendsto_weakStar_lipZeroCompactSupport`, `dense_weakStar_lipZeroCompactSupport`, `mem_weakStarClosure_lipZeroCompactSupport_closedBall` |
| Proposition 3.4 (`prop:G0-quotient`, L517–529) | `CompactSupport` | `G0Submodule`, `freeToG0Dual`, `G0BidualToLipZero`, `G0BidualToLipZero_weakStar_continuous`, `G0_restriction_isometry_and_quotient` |
| Definition 4.1 (`def:coordinate-quotient`, L574–602) | `CoordinateFamilies` | `coordSumOperator`, `IsMetricQuotientCoordFamily`, `IsMetricQuotientCoordFamily.isScalarNormingFamily`, `coordC0Subspace`, `IsC0Admissible` |
| Proposition 4.2 (`prop:admissible`, L614–628) | `CoordinateFamilies` | `freeToCoordC0Dual`, `freeToCoordC0Dual_bijective_and_isometry`, `coordC0DualIso`, `coordC0BidualIso`, `coordC0BidualIso_spec` |
| Corollary 4.3 (`cor:compact-admissible`, L649–663) | `CoordinateFamilies` | `isC0Admissible_of_compactSupport_le`, `compact_support_admissible_and_duality` |
| Lemma 5.1 (`lem:gap-FK`, L729–749) | `GapDecomposition` | `hullInterval`, `gapComponents`, `gapLeft`, `gapRight`, `gapLength`, `gapComponent_eq_Ioo`, `hasSum_gapLength_subset_Ioo`, `nonempty_equiv_gapComponents`, `freeSubsetToL1`, `gapMolecule`, `gapSlope`, `gapSynthesisU`, `gapSynthesisEquiv`, `norm_eq_ciSup_abs_gapSlope`, `gapCoordGamma` |
| Proposition 5.2 (`prop:gap-admissible`, L823–833) | `GapCoordinates` | `gapC0Subspace`, `gapC0Subspace_eq_coordC0Subspace`, `isMetricQuotientCoordFamily_gapMolecule`, `isC0Admissible_gapMolecule`, `gapDualIso`, `gapBidualIso`, `gapBidualIso_spec` |
| Theorem 5.3 (`thm:gap-dalet`, L886–899) | `CoordinateFamilies`, `GapCoordinates` | `littleLipZero`, `daletPredual`, `gapC0Subspace_eq_daletPredual`, `daletGapDualIso`, `daletGapBidualIso`, `gap_dalet_predual_duality` |
| Example 5.4 (L994–1007) | `GapCoordinates` | `harmonicCompactSet`, `harmonicGapEquiv`, `mem_daletPredual_harmonicCompactSet_iff` |
| Proposition 6.1 (`prop:proper-discrete`, L1025–1047) | `ProperDiscrete` | `DistinctPair`, `nonempty_equiv_distinctPair`, `molecularCoordFamily`, `molC0Subspace`, `isMetricQuotientCoordFamily_molecularCoordFamily`, `lipZeroCompactSupport_le_molC0Subspace`, `isC0Admissible_molecularCoordFamily`, `molDualIso`, `molBidualIso`, `molBidualIso_spec`, `molC0Subspace_eq_daletPredual`, `proper_discrete_molecular_duality`, `proper_discrete_int_witness` |

## Scope Notes

In Example 5.4, where the source paper writes $\mathbb{N} = \{1, 2, \dots\}$ for
$\{1/n : n \in \mathbb{N}\}$, the Lean formalization indexes by $0$-based `ℕ` via $1 / (n + 1)$,
yielding the identical compact subset of $[0, 1]$ and gap intervals $(1/(n+2), 1/(n+1))$.
