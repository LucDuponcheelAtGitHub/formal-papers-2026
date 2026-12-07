# On Coprime-Preserving Transformations and Dynamic Coprime Labeling (`arXiv:2603.22552v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anushka Tonapi and Dana Paquin, *On Coprime-Preserving Transformations and
Dynamic Coprime Labeling* (manuscript title in `.tex`: *Dynamic Coprime Labeling: A Novel Framework
for Time-Sensitive Networks*), `arXiv:2603.22552v1`.

## Formalization Notes

This file documents statement discrepancies encountered while formalizing Anushka Tonapi and Dana
Paquin, *On Coprime-Preserving Transformations and Dynamic Coprime Labeling* (manuscript title:
*Dynamic Coprime Labeling: A Novel Framework for Time-Sensitive Networks*, `arXiv:2603.22552v1`,
https://arxiv.org/abs/2603.22552).

---

### 1. Remark 3.6(1) (`Tonapi.tex:188`): Prime-Enumeration Map $g(x) = p_x$ at $(1, 1)$

- **Source location (`arXiv:2603.22552v1`)**: `Tonapi.tex`, line 188 (Remark 3.6, item 1), together with Definition 3.1 (`\label{def:cpp}`, lines 131–137).
- **Statement in `arXiv:2603.22552v1`**:
  > *Verify that $g$ is coprime-preserving. Examples include $g(x) = x^k$ for integers $k \ge 1$ and the map $g(x) = p_x$ sending $x$ to the $x$-th prime.*

- **Mathematical note**:
  Definition 3.1 (`\label{def:cpp}`, `Tonapi.tex:131–137`) quantifies over all pairs $a, b \in \mathbb{N}_{>0}$:
  $$\gcd(a, b) = 1 \implies \gcd(g(a), g(b)) = 1 \quad \text{for all } a, b \in \mathbb{N}_{>0}.$$
  Specializing to the diagonal pair $a = b = 1$ gives $\gcd(1, 1) = 1 \implies \gcd(g(1), g(1)) = g(1) = 1$, so every map satisfying Definition 3.1 literally must fix $g(1) = 1$ (`Papers.arxiv_2603_22552.IsCoprimePreserving.map_one`). For the $1$-indexed prime-enumeration map $g(x) = p_x$ (`Papers.arxiv_2603_22552.nthPrimeDCLMap`), however, $g(1) = p_1 = 2$, so $\gcd(g(1), g(1)) = \gcd(2, 2) = 2 \ne 1$.

  On all *distinct* positive integers $a \ne b$, $p_a$ and $p_b$ are distinct primes and hence coprime; because adjacent vertices in a loopless simple graph are distinct and $x \mapsto p_x$ is injective, evolving any static coprime labeling $f_0$ under $g(x) = p_x$ still produces a valid dynamic coprime labeling. Alternatively, fixing $1 \mapsto 1$ and shifting $x \mapsto p_{x-1}$ for $x \ge 2$ yields an injective prime-valued map that satisfies Definition 3.1 on all pairs, including $(1, 1)$.

- **Lean counterexample (`Papers/arxiv_2603_22552/Defs.lean`, `Papers/arxiv_2603_22552/Dynamics.lean`)**:
  - `Papers.arxiv_2603_22552.IsCoprimePreserving.map_one` and `Papers.arxiv_2603_22552.not_isCoprimePreserving_nthPrimeDCLMap`: `nthPrimeDCLMap` fails `IsCoprimePreserving` at $(1, 1)$.

- **Amended Lean statements (`Papers/arxiv_2603_22552/Dynamics.lean`)**:
  - `Papers.arxiv_2603_22552.coprime_nthPrimeDCLMap_of_ne`: for all distinct positive integers $a \ne b$ in `ℕ+`, `(nthPrimeDCLMap a).Coprime (nthPrimeDCLMap b)`.
  - `Papers.arxiv_2603_22552.isDynamicCoprimeLabeling_nthPrimeDCLMap`: for any static coprime labeling $f_0$ of a loopless simple graph $G$, evolving $f_0$ under `nthPrimeDCLMap` yields a valid dynamic coprime labeling of $G$.
  - `Papers.arxiv_2603_22552.isCoprimePreserving_unitFixedPrimeDCLMap` (with `unitFixedPrimeDCLMap` and `unitFixedPrimeDCLMap_injective`): the unit-fixed prime-enumeration map sending $1 \mapsto 1$ and $x \mapsto p_{x-1}$ for $x \ge 2$ is both injective and globally coprime-preserving under Definition 3.1.

---

### 2. Theorem 4.6 and Remark 4.7: Injectivity Hypothesis on $g$

- **Source location (`arXiv:2603.22552v1`)**: `Tonapi.tex`, lines 295–297 (`\begin{thm}[Hypercubes]\label{thm:hypercube}`) and lines 320–322 (Remark 4.7 on bipartite graphs), together with the proof of Theorem 4.6 at line 317.
- **Statement in `arXiv:2603.22552v1`**:
  > *Every $n$-dimensional hypercube $Q_n$ admits a dynamic coprime labeling (DCL) under any coprime-preserving transformation $g : \mathbb{N} \to \mathbb{N}$ (for example, $g(x) = x^2$).*

- **Mathematical note**:
  By Definition 3.1 (`\label{def:cpp}`, `Tonapi.tex:131–137`), a map $g : \mathbb{N}_{>0} \to \mathbb{N}_{>0}$ is coprime-preserving if $\gcd(a, b) = 1 \implies \gcd(g(a), g(b)) = 1$ for all $a, b \in \mathbb{N}_{>0}$. Definition 3.1 does not require $g$ to be injective (and Lemma 4.8, proves separately that $g(x) = x^k$ is *both* injective and coprime-preserving). By Definition 3.2 (`\label{def:DCL}`, `Tonapi.tex:139–154`), however, every time step $f_t$ of a dynamic coprime labeling must be an injective map $V \to \mathbb{N}_{>0}$ satisfying $f_{t+1} = g \circ f_t$.

  Indeed, the proof of Theorem 4.6 in `Tonapi.tex` at line 317 explicitly introduces injectivity of $g$:
  > *If $g$ is injective (for example, $g(x) = x^2$), then each $f_t$ remains injective as well. Hence $(f_t)_{t \ge 0}$ forms a valid dynamic coprime labeling of the hypercube.*

  Without injectivity of $g$, $Q_n$ fails to admit a DCL for non-injective coprime-preserving maps when $|V(Q_n)| = 2^n$ exceeds $|g(\mathbb{N}_{>0})|$:
  1. The constant map $g(x) = 1$ satisfies $\gcd(g(a), g(b)) = \gcd(1, 1) = 1$ for all $a, b \in \mathbb{N}_{>0}$, yet for every $n \ge 1$ ($|V(Q_n)| = 2^n \ge 2$) and every $f_0 : V(Q_n) \to \mathbb{N}_{>0}$, the map $f_1 = g \circ f_0$ is constant with value $1$ and therefore not injective.
  2. Even for a non-constant coprime-preserving map, define $g : \mathbb{N}_{>0} \to \mathbb{N}_{>0}$ by $g(x) = 2$ if $2 \mid x$ and $g(x) = 1$ otherwise. Whenever $\gcd(a, b) = 1$, $a$ and $b$ cannot both be even, so $1 \in \{g(a), g(b)\}$ and hence $\gcd(g(a), g(b)) = 1$. Thus $g$ is coprime-preserving and non-constant, yet its image $\{1, 2\}$ has cardinality $2$, so by the pigeonhole principle no map $f_1 = g \circ f_0$ on $Q_n$ can be injective for any $n \ge 2$ (in particular on $Q_3$, $|V(Q_3)| = 8$).

- **Lean counterexamples (`Papers/arxiv_2603_22552/Hypercubes.lean`)**:
  - `Papers.arxiv_2603_22552.isCoprimePreserving_const_one` and `Papers.arxiv_2603_22552.not_exists_isDynamicCoprimeLabeling_hypercubeGraph_const_one` (for all $n \ge 1$; contrast $n = 0$ in `isDynamicCoprimeLabeling_hypercubeDCL_zero_const_one`).
  - `Papers.arxiv_2603_22552.parityCollapseDCLMap`, `parityCollapseDCLMap_ne_const`, `isCoprimePreserving_parityCollapseDCLMap`, and `not_exists_isDynamicCoprimeLabeling_hypercubeGraph_parityCollapse` (for all $n \ge 2$, including $Q_3$; contrast $n = 1$ in `exists_isDynamicCoprimeLabeling_hypercubeGraph_one_parityCollapse`).

- **Amended Lean statements (`Papers/arxiv_2603_22552/Hypercubes.lean`)**:
  - `Papers.arxiv_2603_22552.isDynamicCoprimeLabeling_hypercubeDCL` and `Papers.arxiv_2603_22552.exists_isDynamicCoprimeLabeling_hypercubeGraph`: for every $n \in \mathbb{N}$ and every injective coprime-preserving map $g : \mathbb{N}_{>0} \to \mathbb{N}_{>0}$, `hypercubeGraph n` admits an explicit DCL under $g$ (and similarly `isDynamicCoprimeLabeling_bipartite` / `exists_isDynamicCoprimeLabeling_of_isBipartite` for Remark 4.7).
  - `Papers.arxiv_2603_22552.exists_isDynamicCoprimeLabeling_hypercubeGraph_iff`: for an arbitrary coprime-preserving map $g : \mathbb{N}_{>0} \to \mathbb{N}_{>0}$, `hypercubeGraph n` admits a DCL under $g$ if and only if it admits a coprime labeling $f_0$ such that $g^{[t]} \circ f_0$ is injective for every $t \ge 0$.

## Source & Attribution

- **Title**: *On Coprime-Preserving Transformations and Dynamic Coprime Labeling* (manuscript title: *Dynamic Coprime Labeling: A Novel Framework for Time-Sensitive Networks*)
- **Authors**: Anushka Tonapi and Dana Paquin
- **Copyright**: Copyright © 2026 Anushka Tonapi and Dana Paquin (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2603.22552 (`arXiv:2603.22552v1`, `math.CO`, March 23, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided "as-is" without representations or warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2603_22552.lean`, `Papers/arxiv_2603_22552/*.lean`, and `README.md`) is an AI-generated adapted work that translates and formalizes the mathematical definitions, theorems, examples, and proofs of `arXiv:2603.22552v1` in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, theorems, remarks, TikZ figure constructions, and worked
examples in `arXiv:2603.22552v1` (`Tonapi.tex`) are formalized
strictly inside `namespace Papers.arxiv_2603_22552` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, zero megatheorem axioms,
and zero unproven conjecture hypotheses.

Following the paper's standing convention $\mathbb{N} = \{1, 2, 3, \dots\}$ (`Tonapi.tex:105`),
positive-integer vertex labels and coprime-preserving transformations are modeled on `ℕ+` (`PNat`)
and undirected graphs on Mathlib's `SimpleGraph V`. Reusable foundations for classical prime,
coprime, and neighborhood-prime graph labelings (`PaperLib.Combinatorics.SimpleGraph.CoprimeLabeling`)
and Carmichael numbers / Korselt's criterion (`PaperLib.NumberTheory.Korselt`) are imported and
extended inside `Papers.arxiv_2603_22552` with the paper's dynamic coprime labeling theory.

Two minor statement discrepancies — in Remark 3.6(1) (`Tonapi.tex:188`, evaluating the
prime-enumeration map $g(x) = p_x$ at the diagonal pair $(1, 1)$ under Definition 3.1) and in
Theorem 4.6 and Remark 4.7 (`Tonapi.tex:295–322`, where injectivity of the
coprime-preserving map $g$ is used in the paper's proof at line 317 to preserve injectivity of $f_t$
but omitted from the statement) — are documented with compiling counterexamples and repaired in
`## Formalization Notes`.

## Section-to-Module Mapping

All paper declarations below reside in `namespace Papers.arxiv_2603_22552` unless prefixed with
`SimpleGraph.` (from `PaperLib.Combinatorics.SimpleGraph.CoprimeLabeling`).

| Source section (`Tonapi.tex`) | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| Sections 1–2: Classical prime, coprime, and neighborhood-prime labelings (`\label{def:prime}`, Figure 1) | `PaperLib.Combinatorics.SimpleGraph.CoprimeLabeling`, `Papers.arxiv_2603_22552.Dynamics` | `SimpleGraph.IsCoprimeLabeling`, `SimpleGraph.IsBoundedCoprimeLabeling`, `SimpleGraph.IsPrimeLabeling`, `SimpleGraph.IsNeighborhoodPrimeLabeling`, `isPrimeLabeling_figureOne_pathGraph_four` |
| Section 3: Coprime-preserving maps, DCLs, periodicity, bounded/unbounded dichotomy, Remark 3.6 | `Papers.arxiv_2603_22552.Defs`, `Papers.arxiv_2603_22552.Dynamics` | `IsCoprimePreserving`, `nthPrimeDCLMap`, `unitFixedPrimeDCLMap`, `not_isCoprimePreserving_add_right`, `evolveLabeling`, `IsDynamicCoprimeLabeling`, `labelEvolutionSet`, `IsPeriodicDCL`, `isPeriodicDCL_iff_finite_and_bijOn`, `IsBoundedDCL`, `IsUnboundedDCL`, `isPeriodicDCL_of_bijOn_finite`, `isUnboundedDCL_of_injective_of_not_bijOn_finite` |
| Section 4: Existence equivalence, coprimality persistence, power maps $x \mapsto x^k$ (Theorem 4.1 `\label{thm:existence-equivalence}`, Lemma 4.2 `\label{lem:coprime-persistence}`, Lemma 4.8 `\label{lem:power-coprime}`, Lemma 4.9 `\label{cor:generalize-xk}`, Remark 4.10) | `Papers.arxiv_2603_22552.Defs`, `Papers.arxiv_2603_22552.Dynamics` | `exists_isDynamicCoprimeLabeling_iff_exists_isCoprimeLabeling`, `coprime_of_step_isCoprimePreserving`, `powerDCLMap`, `gcd_pow_eq_pow_gcd`, `injective_and_isCoprimePreserving_powerDCLMap`, `isDynamicCoprimeLabeling_evolveLabeling_powerDCLMap` |
| Section 4: Paths, odd cycles, wheels, and Figures 2–4 (Theorem 4.3 `\label{thm:paths}`, Theorem 4.4 `\label{thm:odd-cycles}`, Theorem 4.5 `\label{thm:wheels}`) | `Papers.arxiv_2603_22552.PathsCyclesWheels` | `isDynamicCoprimeLabeling_pathSquareDCL`, `figureTwoPathFourZero`, `figureTwoPathFourOne`, `isDynamicCoprimeLabeling_cycleSquareDCL`, `isUnboundedDCL_cycleSquareDCL_of_odd`, `cycle235DCLMap`, `isPeriodicDCL_c3PeriodicDCL`, `isDynamicCoprimeLabeling_wheelSquareDCL`, `figureFourWheelFiveRimZero`, `figureFourWheelFiveRimOne` |
| Sections 3–4: Hypercubes, bipartite graphs, injectivity formalization note, and Figure 5 (Definition 3.4, Theorem 4.6 `\label{thm:hypercube}`, Remark 4.7) | `Papers.arxiv_2603_22552.Hypercubes` | `hypercubeEvenPart`, `hypercubeOddPart`, `mem_hypercubeEvenPart_iff_even_sum`, `mem_hypercubeOddPart_iff_odd_sum`, `isDynamicCoprimeLabeling_hypercubeDCL`, `exists_isDynamicCoprimeLabeling_hypercubeGraph`, `exists_isDynamicCoprimeLabeling_of_isBipartite`, `not_exists_isDynamicCoprimeLabeling_hypercubeGraph_const_one`, `not_exists_isDynamicCoprimeLabeling_hypercubeGraph_parityCollapse`, `isUnboundedDCL_q3FigureFiveLabeling` |
| Application to the Carmichael Function & Section 5: Worked example $n = 561$ (Proposition 4.13 `\label{prop:graph-carmichael}`) | `PaperLib.NumberTheory.Korselt`, `Papers.arxiv_2603_22552.Carmichael` | `isLeast_carmichael_modEq`, `vertexOrderMod`, `graphPeriodMod`, `graphPeriodMod_dvd_carmichael`, `graphPeriodMod_eq_carmichael_of_closure_eq_top`, `graphPeriodMod_eq_carmichael_and_dvd_sub_one_of_isCarmichael`, `unitsZMod561MulEquiv`, `isCarmichael_561`, `c3Carmichael561Labeling`, `graphPeriodMod_c3Carmichael561Units`, `c3Carmichael561Labeling_pow_add_eighty_modEq`, `evolveLabeling_powerDCLMap_c3Carmichael561Labeling_modEq` |
| An Alternate DCL Map & Problem Complexity (Theorem 5.1 `\label{thm:alternate-map}`, Remark 5.2 `\label{rem:complexity}`) | `Papers.arxiv_2603_22552.AffineMap`, `Papers.arxiv_2603_22552.Defs`, `Papers.arxiv_2603_22552.Dynamics` | `affineDCLMap`, `affineDCLShift_eq_div`, `coe_iterate_affineDCLMap`, `AvoidsPrimePowerSubgroup`, `isDynamicCoprimeLabeling_evolveLabeling_affineDCLMap`, `isDynamicCoprimeLabeling_evolveLabeling_affineDCLMap_iff`, `isDynamicCoprimeLabeling_c3AffineTwoLabeling`, `not_isDynamicCoprimeLabeling_p2AffineFailLabeling`, `PreservesEdgeCoprimality`, `AdmitsEdgeCoprimeEvolution`, `instDecidableBoundedEdgeCoprimality` |

## Verification

Build and check this paper target from the workspace root with:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2603_22552'
```
