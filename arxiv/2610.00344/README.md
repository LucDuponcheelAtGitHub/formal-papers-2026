# A Metric Extension Theorem (`arXiv:2610.00344`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalization notes for the two mathematical discrepancies identified in the compiled source `main.tex` (`arXiv:2610.00344`). All target theorem statements in Section 1 and Section 2 remain true as stated and are proved unconditionally in this formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Quotient Distance Formula (`main.tex`, Section 2, line 178)

#### Note
Line 178 of `main.tex` states that for a closed equivalence relation $R \subseteq X^2$ on a compact metrizable space $X$ with a metric $m$ on $X^2$, the quotient $X / R$ is a compact metric space with the metric
$$r([x], [y]) = \mathrm{dist}_m((x, y), R).$$
In general, $(x, y) \mapsto \mathrm{dist}_m((x, y), R)$ depends on the choice of representatives $x \in [x]$ and $y \in [y]$ and is therefore not well-defined on $(X / R) \times (X / R)$ (it can also fail the triangle inequality).

#### Counterexample
In `Papers.arxiv_2610_00344.erratum_dist_to_rel_not_well_defined` ([`Counterexamples.lean`](Papers/arxiv_2610_00344/Counterexamples.lean)), take the compact metric subset
$$X = \{0, 10, 40, 100\} \subseteq \mathbb{R}$$
with product sup-metric $m((x_1, y_1), (x_2, y_2)) = \max(|x_1 - x_2|, |y_1 - y_2|)$ and the closed equivalence relation $R$ having classes $\{0, 100\}$ and $\{10, 40\}$. Then $[0] = [100]$ and $[10] = [40]$, yet
$$\mathrm{dist}_m((0, 10), R) = 10 \neq 40 = \mathrm{dist}_m((100, 40), R).$$

#### Formalization
By `Papers.arxiv_2610_00344.repaired_quotient_compact_metrizable` ([`Counterexamples.lean`](Papers/arxiv_2610_00344/Counterexamples.lean)), the quotient $X / R$ (equipped with the quotient topology) is compact (`Quotient.compactSpace`) and metrizable (`TopologicalSpace.CompatibleMetric.metrizableSpace_quotient_of_isClosed`) via closed quotient projection, Hausdorffness, second-countability, and Urysohn's metrization theorem.

### 2. Single-Bridge Zorn Step in the Main Proof (`main.tex`, Section 2, lines 250–251)

#### Note
In the proof of `\label{thm:maintheorem}` (`main.tex`, lines 231–254), $A$ is defined as the poset (ordered pointwise) of metrics $e$ on $X$ satisfying $r([x], [y]) \le e(x, y) \le g(x, y)$ and the four-point oscillation bound
$$|d(a, b) - d(x, y)| \le e(a, y) + e(x, b) \quad \text{for all } (a, b), (x, y) \in R.$$
Taking a pointwise minimal element $\bar{d} \in A$ via Zorn's lemma and assuming $\bar{d}(a, b) > d(a, b)$ for some $(a, b) \in R$, the proof attaches a single tunnel bridge $k$ of length $d(a, b)$ between $a$ and $b$ (`main.tex`, line 243) and asserts on line 250 that
$$k(x, y) = \bar{d}(x, a) + d(a, b) + \bar{d}(b, y) \ge d(x, y)$$
(together with the corresponding four-point inequality) so that $k \in A$. Two issues occur here:
1. $k(x, y)$ is a minimum of three terms ($\bar{d}(x, y)$, $\bar{d}(x, a) + d(a, b) + \bar{d}(b, y)$, and $\bar{d}(x, b) + d(b, a) + \bar{d}(a, y)$), not necessarily the middle term; and
2. Even when $\bar{d}$ is strictly pointwise minimal in $A$ and $d(a, b) < \bar{d}(a, b)$, lowering distances via the tunnel at $(a, b)$ can strictly decrease $k(x', y')$ for other pairs and violate the four-point condition defining $A$, so $k \notin A$.

#### Counterexample
In `Papers.arxiv_2610_00344.erratum_zorn_minimal_bridge_not_in_set` ([`Counterexamples.lean`](Papers/arxiv_2610_00344/Counterexamples.lean)), take $X = \mathrm{Fin}\,6$ with equivalence classes $\{0, 1\}$, $\{2, 3\}$, $\{4, 5\}$, fiberwise metric $d(0, 1) = 10$, $d(2, 3) = d(4, 5) = 1$, quotient metric $r = \mathbf{1}_{[x] \neq [y]}$, dominating metric $g = 10 \cdot \mathbf{1}_{x \neq y}$, and the explicit metric $\bar{d} \in A$ (`sixDBarMetric`) with $\bar{d}(4, 5) = 3$ and $\bar{d}(0, 3) = 2$, $\bar{d}(2, 4) = 2$, $\bar{d}(5, 1) = 2$, $\bar{d}(2, 1) = 7$. Then:
- $\bar{d}$ is strictly pointwise minimal in $A$: any $e \in A$ with $e \le \bar{d}$ satisfies $e = \bar{d}$;
- $d(4, 5) = 1 < 3 = \bar{d}(4, 5)$;
- Yet the single-bridge metric $k$ at $(4, 5)$ satisfies $k(0, 3) \le 2$ and $k(2, 1) \le \bar{d}(2, 4) + d(4, 5) + \bar{d}(5, 1) = 2 + 1 + 2 = 5$, violating the four-point bound on $(0, 1), (2, 3) \in R$:
  $$|d(0, 1) - d(2, 3)| = 9 > 2 + 5 \ge k(0, 3) + k(2, 1).$$
Thus $k \notin A$.

#### Formalization
The statement of Theorem `\label{thm:maintheorem}` itself holds unconditionally and is proved in `Papers.arxiv_2610_00344.metric_extension_of_isClosed_equivalence` ([`PathMetricExtension.lean`](Papers/arxiv_2610_00344/PathMetricExtension.lean)) by:
1. Constructing for each $\eta > 0$ a strictly positive diagonalization sequence controlling quotient gaps of chains with excess $\ge \eta$ (`exists_dominating_seq_for_eta` in [`ChainReduction.lean`](Papers/arxiv_2610_00344/ChainReduction.lean));
2. Assembling a continuous, nondecreasing, subadditive modulus $\varphi : \mathbb{R} \to \mathbb{R}$ vanishing only at $0$ that bounds the excess of every finite $R$-chain (`exists_chain_modulus` in [`ChainModulus.lean`](Papers/arxiv_2610_00344/ChainModulus.lean)); and
3. Defining the shortest-path metric `chainPathDist` with edge weights $d(x, y)$ on $R$ and $\max(\hat{d}(x, y), 0) + \varphi(r_0([x], [y]))$ off $R$, which extends $d$ and generates the topology of $X$.

## Source & Attribution

- **Title**: *A Metric Extension Theorem*
- **Author(s)**: Jacob Canel
- **Copyright**: Copyright © 2026 Jacob Canel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.00344 (`arXiv:2610.00344v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled statements from Sections 1 and 2 of `main.tex` (`arXiv:2610.00344`), proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

Two discrepancies in the Section 2 exposition and proof of the main theorem are documented in `## Formalization Notes` together with verified counterexamples and repairs:
- The quotient-metric formula $r([x], [y]) = \mathrm{dist}_m((x, y), R)$ (`main.tex`, line 178) is not $R$-invariant in general; metrizability and compactness of $X / R$ are proved directly for the quotient topology via `TopologicalSpace.CompatibleMetric.metrizableSpace_quotient_of_isClosed` and `repaired_quotient_compact_metrizable`.
- The single-bridge Zorn reduction in the proof of Theorem `\label{thm:maintheorem}` (`main.tex`, lines 250–251) does not preserve the four-point oscillation inequality defining the poset $A$; the main theorem (`metric_extension_of_isClosed_equivalence`) is proved unconditionally using a concave subadditive chain-modulus (`exists_chain_modulus`) and the shortest-path metric over mixed $R$- and non-$R$-edges.

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1, Theorem [Hausdorff] (L161–166) | `closedSubsetEquivRel`, `hausdorff_metric_extension`, `hausdorff_metricSpace_extension` | [`ExtensionTheorem.lean`](Papers/arxiv_2610_00344/ExtensionTheorem.lean) |
| Section 2, Theorem `\label{thm:maintheorem}` (L174–176) | `metric_extension_of_isClosed_equivalence`, `exists_metricSpace_extension_of_isClosed_equivalence` | [`PathMetricExtension.lean`](Papers/arxiv_2610_00344/PathMetricExtension.lean) |
| Section 2, fiberwise metric & quotient metrizability (L178) | `IsContinuousFiberwiseMetric`, `erratum_dist_to_rel_not_well_defined`, `repaired_quotient_compact_metrizable` | [`BridgeAndDominating.lean`](Papers/arxiv_2610_00344/BridgeAndDominating.lean), [`Counterexamples.lean`](Papers/arxiv_2610_00344/Counterexamples.lean) |
| Section 2, Lemma `\label{lem:dominatingmetric}` (L181–196) | `exists_dominating_compatibleMetric` | [`BridgeAndDominating.lean`](Papers/arxiv_2610_00344/BridgeAndDominating.lean) |
| Section 2, Corollary `\label{cor:metformet}` (L199–204) | `metrizableSpace_iff_metrizableSpace_quotient` | [`BridgeAndDominating.lean`](Papers/arxiv_2610_00344/BridgeAndDominating.lean) |
| Section 2, Lemma `\label{lem:metricbridge}` (L209–227) | `bridgeDist`, `bridgeCompatibleMetric`, `bridgeCompatibleMetric_apply_endpoints_lt`, `bridgeMetricSpace` | [`BridgeAndDominating.lean`](Papers/arxiv_2610_00344/BridgeAndDominating.lean) |
| Section 2, single-bridge Zorn argument (L231–254) | `InCanelZornSet`, `erratum_zorn_minimal_bridge_not_in_set`, `exists_dominating_seq_for_eta`, `exists_chain_modulus` | [`ChainReduction.lean`](Papers/arxiv_2610_00344/ChainReduction.lean), [`ChainModulus.lean`](Papers/arxiv_2610_00344/ChainModulus.lean), [`Counterexamples.lean`](Papers/arxiv_2610_00344/Counterexamples.lean) |

## Module Structure

- [`Papers/arxiv_2610_00344.lean`](Papers/arxiv_2610_00344/) — top-level module re-exporting all submodules.
- [`BridgeAndDominating.lean`](Papers/arxiv_2610_00344/BridgeAndDominating.lean) — continuous fiberwise metrics, Tietze-based dominating metrics, quotient metrizability equivalence, and tunnel/bridge metrics.
- [`ChainReduction.lean`](Papers/arxiv_2610_00344/ChainReduction.lean) — finite $R$-chain excess, zero-gap chain merging, and diagonalization sequences.
- [`ChainModulus.lean`](Papers/arxiv_2610_00344/ChainModulus.lean) — construction of a continuous, monotone, subadditive chain-modulus $\varphi$ bounding chain excess.
- [`PathMetricExtension.lean`](Papers/arxiv_2610_00344/PathMetricExtension.lean) — shortest-path metric extension proof of the main theorem.
- [`ExtensionTheorem.lean`](Papers/arxiv_2610_00344/ExtensionTheorem.lean) — Hausdorff's corollary and an intended-domain witness on $[0, 1]^2$.
- [`Counterexamples.lean`](Papers/arxiv_2610_00344/Counterexamples.lean) — formal counterexamples and repairs for the Section 2 discrepancies.
