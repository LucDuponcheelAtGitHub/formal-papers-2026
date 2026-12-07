# Càdlàguity and Compactness in Submetric Spaces (`arXiv:2609.33841v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Endpoint value $x(1) = 1$ and $K_x = [0, 1]$ in Example 4.4 (`Cadlaguity_ArXiv.tex`, lines 402–412)

- **Compiled location**: Section 4, Example 4.4 (`Cadlaguity_ArXiv.tex`, lines 402–412 of `arXiv:2609.33841v1`).
- **Source statement**: With $Z = \{1/n \mid n \in \mathbb{N}_+\}$ (`smirnovZ`), the example defines $x : [0, 1] \to \mathcal{X}$ by $x(0) = 0$, $x(t) = \tfrac{1}{2}(t + \tfrac{1}{n})$ for $t \in [\tfrac{1}{n+1}, \tfrac{1}{n})$ ($n \in \mathbb{N}_+$), and $x(1) = 1$ (written with a minor variable typo `if $x=0$` / `if $x=1$`), and states: *"Note that $V_x \cap Z = \emptyset$, while $K_x = [0,1] \supset Z$."*
- **Issues**:
  1. For $n = 1 \in \mathbb{N}_+$, $1/1 = 1 \in Z$, so the literal endpoint $x(1) = 1$ places $x(1) = 1 \in V_x \cap Z$, making $V_x \cap Z$ nonempty.
  2. On each interval $[\tfrac{1}{n+1}, \tfrac{1}{n})$, $x$ only takes values in $[\tfrac{1}{2}(\tfrac{1}{n+1} + \tfrac{1}{n}), \tfrac{1}{n})$, leaving gaps such as $(1/2, 3/4)$ in both $V_x$ and $K_x$ (in particular $5/8 \notin K_x$, so $K_x = [0, 1]$ does not literally hold, even though $Z \subset K_x$ does hold).
- **Counterexamples and formalization**:
  - Literal endpoint trajectory and counterexample: [`Papers.arxiv_2609_33841.jansonLiteralTrajectory`](Papers/arxiv_2609_33841/RegularSubmetric.lean) formalizes the literal endpoint $x(1) = 1$, proving càdlàguity (`isCadlagOn_jansonLiteralTrajectory`), $Z \subseteq K_x$ (`smirnovZ_subset_extendedCadlagValues_jansonLiteralTrajectory`), non-compactness of $K_x$ (`not_isCompact_extendedCadlagValues_jansonLiteralTrajectory`), and non-reversible càdlàguity (`not_isReversiblyCadlagOn_jansonLiteralTrajectory` in `ReversiblyCadlag.lean`), while [`Papers.arxiv_2609_33841.jansonLiteralEndpoint_mem_inter`](Papers/arxiv_2609_33841/RegularSubmetric.lean) proves $(1 : \mathrm{SmirnovReal}) \in V_{\tilde{x}} \cap Z$.
  - Gap counterexamples: [`Papers.arxiv_2609_33841.fiveEighths_notMem_extendedCadlagValues_jansonTrajectory`](Papers/arxiv_2609_33841/RegularSubmetric.lean) and `fiveEighths_notMem_extendedCadlagValues_jansonLiteralTrajectory` prove $5/8 \notin K_x$ for both $x(1) = 0$ and $x(1) = 1$.
  - Adjusted formulation: Setting $x(1) = 0$ in [`Papers.arxiv_2609_33841.jansonTrajectory`](Papers/arxiv_2609_33841/RegularSubmetric.lean) preserves càdlàguity on $[0, 1]$ (`isCadlagOn_jansonTrajectory`) and the left limit $x(1-) = 1 \in K_x$, so both $V_x \cap Z = \emptyset$ (`disjoint_cadlagValues_jansonTrajectory_smirnovZ`) and $Z \subseteq K_x$ (`smirnovZ_subset_extendedCadlagValues_jansonTrajectory`) hold, and $K_x$ remains non-compact in Smirnov's space (`not_isCompact_extendedCadlagValues_jansonTrajectory`).

## Source & Attribution

- **Title**: *Càdlàguity and compactness in submetric spaces*
- **Author(s)**: Adam Jakubowski
- **Copyright**: Copyright © 2026 Adam Jakubowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.33841 (`arXiv:2609.33841v1`, submitted September 27, 2026); arXiv `math.PR`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of all definitions, examples, lemmas, propositions, theorems, and corollaries in Adam Jakubowski's *Càdlàguity and compactness in submetric spaces* (`arXiv:2609.33841v1`). All declarations reside in `namespace Papers.arxiv_2609_33841` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`SubmetricHierarchy.lean`](Papers/arxiv_2609_33841/SubmetricHierarchy.lean) — Section 2: compatible metrics (`IsCompatibleMetric`), countable separating families (`separatingFamilyMetric`), inclusions among metrizable, submetric (`TopologicalSpace.IsSubmetrizableSpace`), completely regular, and Hausdorff spaces, and the three strictness counterexamples: separable infinite-dimensional Hilbert space with the weak topology, Smirnov's deleted-sequence topology, and the uncountable Tychonoff cube $[0, 1]^{[0, 1]}$.
- [`CompactnessProperties.lean`](Papers/arxiv_2609_33841/CompactnessProperties.lean) — Section 3: relative sequential compactness (`IsRelativelySeqCompact`) and conditional compactness (`IsConditionallyCompact`), $G_\delta$ and metrizability of compact subsets in submetric spaces, coincidence of compactness and sequential compactness, comparable topologies, the sequential topology $\tau_s$ (`seqTopology`), von Neumann's strictness example in weak Hilbert space, and càdlàg trajectory definitions (`IsCadlagOn`, `cadlagValues`, `leftLimitVal`, `extendedCadlagValues`).
- [`RegularSubmetric.lean`](Papers/arxiv_2609_33841/RegularSubmetric.lean) — Section 4: relative sequential compactness of $V_x$, metric and sequential limit characterizations of closures, $\overline{V_x} = K_x$ in submetric spaces, Janson's Smirnov-space counterexample (including the endpoint/gap notes above), regular submetric spaces (`IsRegularSubmetricSpace`), compactness of $K_x$ in regular submetric spaces, the sequential lower semicontinuity criterion (Theorem 4.9), weak Hilbert space, the Skorokhod $S$-topology functionals and abstract regularity criterion (`uniformNormOn`, `upcrossingsOn`, `oscillationsOn`, `totalVariationOn`, `stieltjesIntegralOn`, `weakStarBVConvergesOn`, `IsSConvergentOn`, `isRegularSubmetricSpace_of_sTopology_criteria`), and regular topological submetric spaces that are sequential or first-countable.
- [`SkorokhodSTopologyDefs.lean`](Papers/arxiv_2609_33841/SkorokhodSTopologyDefs.lean) — Concrete carrier `CadlagOnIcc T` for $\mathbb{D}([0, T])$, boundedness and comparison inequalities for `uniformNormOn`, `upcrossingsOn`, and `oscillationsOn`, piecewise-constant stopping-time step approximations `stepCadlag`, uniform closure, and interval integrability.
- [`SkorokhodSTopologyBV.lean`](Papers/arxiv_2609_33841/SkorokhodSTopologyBV.lean) — Riemann–Stieltjes integral existence and bounds on $[0, T]$, step-function integration `stieltjesIntegralOn_stepCadlag`, integration by parts `stieltjesIntegralOn_integral_tail`, and right-continuity of total variation.
- [`SkorokhodSTopologyDualBV.lean`](Papers/arxiv_2609_33841/SkorokhodSTopologyDualBV.lean) — Dual total-variation bound `totalVariationOn_toReal_le_of_stieltjesIntegralOn_le` against continuous test functions on $[0, T]$.
- [`SkorokhodSTopologyLSC.lean`](Papers/arxiv_2609_33841/SkorokhodSTopologyLSC.lean) — Skorokhod's sequential $S$-topology (`sTopology T`), continuity of endpoint and integral observables, submetrizability (`isSubmetrizableSpace_sTopology`), Hausdorffness, Urysohn subsequence extraction, and sequential lower semicontinuity of `uniformNormOn`, `upcrossingsOn`, and `oscillationsOn`.
- [`SkorokhodSTopology.lean`](Papers/arxiv_2609_33841/SkorokhodSTopology.lean) — Banach–Steinhaus uniform norm and upcrossing bounds, diagonal step-approximation compactness extraction, full characterizations of relative $S$-compactness, and the unconditional proof of Example 4.11 (`isRegularSubmetricSpace_sTopology`).
- [`ReversiblyCadlag.lean`](Papers/arxiv_2609_33841/ReversiblyCadlag.lean) — Section 5: reversibly càdlàg functions (`leftLimitFun`, `IsCagladOn`, `IsReversiblyCadlagOn`), finiteness of the bad point set, compactness of $K_x$ for reversibly càdlàg functions in arbitrary Hausdorff spaces, non-reversibility of Janson's example, and automatic reversible càdlàguity and compactness of $K_x$ in completely regular Hausdorff spaces.

## Scope & External Citations

- All definitions, examples, lemmas, propositions, theorems, and corollaries in Sections 2–5—including Example 4.11 (Skorokhod's $S$-topology on $\mathbb{D}([0, T])$, establishing the characterization of relative $S$-compactness and sequential lower semicontinuity from A. Jakubowski, *"A non-Skorohod topology on the Skorohod space"*, *Electron. J. Probab.* **2** (1997), no. 4, 1–21, Corollary 2.10, and deducing `IsRegularSubmetricSpace` via Theorem 4.9)—are formalized unconditionally and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
