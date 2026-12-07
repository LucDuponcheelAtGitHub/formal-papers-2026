# Star Coloring of Hypergraphs (`arXiv:2607.06082v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lale Özkahya and Polat Sarıyerli, *"Star Coloring of Hypergraphs"*
(`arXiv:2607.06082v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero custom axioms or external megatheorems. All declarations reside inside
`namespace Papers.arxiv_2607_06082` across the modules under `Papers/arxiv_2607_06082/`.

## Formalization Notes

The notes below record minor statement side conditions, boundary cases, and algebraic notes
encountered while formalizing Lale Özkahya and Polat Sarıyerli, *"Star Coloring of Hypergraphs"*
(`arXiv:2607.06082v1`, `submission_arxiv2026.tex`), in
`namespace Papers.arxiv_2607_06082`. Every added side condition ($d \ge 1$, explicit
$r$-uniformity of $\mathcal{F}$, $r \ge 3$, and `IsAtMostBicolored`) is accompanied by a verified
counterexample on the same `Hypergraph` carrier; Section 5 also records the exact Theorem 1
specialization at `submission_arxiv2026.tex:127` ($3(3r - 3) - 2 = 9r - 11$ vs $3r - 8$).

---

### 1. Positive Maximum Degree ($d \ge 1$) in Multiplicative Upper Bounds

- **Source location**: Theorem 1 (`submission_arxiv2026.tex:103-108`, Section 1), Section 2
  linear hypergraph bound (`submission_arxiv2026.tex:127`), Corollary 3
  (`submission_arxiv2026.tex:139-141`, Section 2), and Corollary 4
  (`submission_arxiv2026.tex:146-148`, Section 2) of `arXiv:2607.06082v1`.
- **Observation**: The displayed upper bounds contain a multiplicative factor $(r d)^m$ (with
  $m \ge 2$). At $d = 0$, $(r \cdot 0)^m = 0$, so the right-hand side evaluates to $0$. However, the
  $1$-vertex edgeless subhypergraph $H_0 \subseteq K_1^r$ (`trivialOn Set.univ` on `Fin 1`, which is
  finite, $r$-uniform, and linear with $\Delta(H_0) = 0$) has nonempty vertex set $V(H_0)$,
  requiring at least $1$ color in any vertex coloring into $\{0, \dots, k - 1\}$, so
  $\chi_{\mathcal{F}}^r(0) \ge 1$, $\chi_s(H_0) \ge 1$, $\chi_s^r(0) \ge 1$, and
  $\chi_a^r(0) \ge 1$.
- **Formalization & verified counterexamples**:
  - Upper bounds are stated under `(hd : 1 ≤ d)` (`maxFamilyChromaticNumber_le_generalUpperBound`,
    `maxFamilyChromaticNumber_le_of_isGreatest_isLeast`, `maxStarChromaticNumber_two_le`,
    `starChromaticNumber_le_of_isLinear`, `starChromaticNumber_le_ceil_of_isLinear`,
    `maxStarChromaticNumber_le_generalUpperBound`, `maxStarChromaticNumber_le`,
    `maxAcyclicChromaticNumber_le_generalUpperBound`, `maxAcyclicChromaticNumber_le`), supplemented
    by the $d = 0$ bound `starChromaticNumber_le_one_of_maxDegree_zero` (`Applications.lean`).
  - Counterexamples at $d = 0$ in `HypothesisCounterexamples.lean`:
    `generalUpperBound_zero_eq_zero`, `one_le_maxFamilyChromaticNumber_zero`,
    `zero_lt_starChromaticNumber_linear_zero`, `zero_lt_maxStarChromaticNumber_zero`, and
    `zero_lt_maxAcyclicChromaticNumber_zero`.

---

### 2. Explicit $r$-Uniformity of $\mathcal{F}$ in Theorem 1

- **Source location**: Theorem 1 (`submission_arxiv2026.tex:105-108`, Section 1) of
  `arXiv:2607.06082v1`.
- **Observation**: Theorem 1 introduces $\mathcal{F}$ as "a family of connected hypergraphs" without
  repeating that every $F \in \mathcal{F}$ is $r$-uniform (unlike Theorem 2 at
  `submission_arxiv2026.tex:113`, which explicitly writes "a family of connected $r$-uniform
  hypergraphs", and Section 3.1 at `submission_arxiv2026.tex:271`, which uses the $r$-uniform
  connected order bound $a \le r + (m - 1)(r - 1)$). If $\mathcal{F}$ consists of connected
  hypergraphs of a different uniformity $r' \ne r$, no $r$-uniform subhypergraph
  $H \subseteq K_n^r$ contains a copy of any $F \in \mathcal{F}$, so $\mathcal{F}$-coloring reduces
  to ordinary proper coloring: at $r = 2$, $\mathcal{F} = \{\mathrm{twoEdgeStar}\;3\}$ has $m = 2$
  and $a = 5 \ge r + 1$, giving $\chi_{\mathcal{F}}^2(d) = d + 1$, which exceeds
  $\lceil (2^{13} \cdot 2^2 \cdot (2d)^2)^{1/3} \rceil = O(d^{2/3})$ for large $d$ (concretely at
  $d = 10^6$).
- **Formalization & verified counterexamples**:
  - Theorem 1 includes `(h_unif : ∀ F ∈ ℱ, F.IsUniform r)` (`UpperBound.lean`).
  - Counterexamples in `HypothesisCounterexamples.lean`:
    `maxFamilyChromaticNumber_singleton_twoEdgeStar_three` and
    `generalUpperBound_lt_maxFamilyChromaticNumber_twoEdgeStar_three`.

---

### 3. Uniformity Boundary $r \ge 3$ in Theorem 2 and Lemma 8

- **Source location**: Theorem 2 (`submission_arxiv2026.tex:112-115`, Section 1) and Lemma 8
  (`submission_arxiv2026.tex:298-303`, Section 3.2) of `arXiv:2607.06082v1`.
- **Observation**: Theorem 2 states $r \ge 2$ (and Lemma 8 leaves $r$ unconstrained, quoting
  $(r - 1) / (3r + 1) \ge 1/7$ for $r \ge 2$ at `submission_arxiv2026.tex:359`), whereas Corollaries
  3–5 in Section 2 explicitly restrict to $r \ge 3$. At $r = 2$, a balanced triangle has pairwise
  intersections of size $\lfloor 2/2 \rfloor = \lceil 2/2 \rceil = 1$ and empty triple intersection
  on $3$ vertices, i.e. the complete graph $K_3$ (`balancedTriangle 2`). Unlike balanced triangles
  for $r \ge 3$ (`exists_isProperColoring_bool_balancedTriangle`), $K_3$ admits no proper
  $2$-coloring (`not_exists_isProperColoring_bool_balancedTriangle_two` in `Defs.lean`).
  Consequently:
  1. Every proper coloring of a $2$-uniform hypergraph avoids bicolored copies of $K_3$, so
     $\chi_{\{K_3\}}^2(d) = d + 1$, which grows linearly in $d$ rather than
     $\Omega((d^3 / \ln d)^{1 / (3 \cdot 2 - 4)}) = \Omega(d^{3/2} / (\ln d)^{1/2})$.
  2. In the binomial random graph $G^2(n, p_n)$ at the threshold $p_n = \Theta((\ln n / n)^{1/3})$
     of Lemma 8, the maximum degree is $O((n^2 \ln n)^{1/3}) < \lfloor n / 2 \rfloor$ a.a.s., so a
     greedy proper $\lfloor n / 2 \rfloor$-coloring contains neither monochromatic edges nor
     bicolored copies of $K_3$, making the probability of avoiding at-most-bicolored balanced
     triangles tend to $1$ rather than $0$.
- **Formalization & verified counterexamples**:
  - Lemma 8 and Theorem 2 are formalized for `(hr : 3 ≤ r)` (`LowerBound.lean`).
  - Exact $r = 2$ evaluations and disproofs in `BoundaryCounterexamples.lean`:
    `isFamilyColoring_singleton_balancedTriangle_two_iff`,
    `maxFamilyChromaticNumber_singleton_balancedTriangle_two`,
    `not_isBigO_maxFamilyChromaticNumber_singleton_balancedTriangle_two`,
    `tendsto_binomialRandomUniform_two_exists_coloring_no_balancedTriangle`, and
    `not_tendsto_zero_binomialRandomUniform_two_no_balancedTriangle`.

---

### 4. At-Most-Bicolored ("Bichromatic") Convention in Lemma 8

- **Source location**: Lemma 8 (`submission_arxiv2026.tex:298-303, 318-319`, Section 3.2) of
  `arXiv:2607.06082v1`.
- **Observation**: Lemma 8 quantifies over *any* vertex coloring of $G^r(n, p)$ with $x \le n / r$
  colors (without assuming properness) and concludes that it contains a "bichromatic balanced
  triangle". As clarified in its proof (`submission_arxiv2026.tex:318-319`), "bichromatic" means
  *bicolored or monochromatic* (`IsAtMostBicolored`), since a constant $1$-coloring (`fun _ ↦ 0`)
  never produces a strictly $2$-colored subhypergraph (`IsBicolored`), whereas any proper coloring
  that makes a balanced triangle at-most-bicolored automatically makes it strictly $2$-colored.
- **Formalization & verified witnesses**:
  - Formalized on arbitrary $x$-colorings with `IsAtMostBicolored`
    (`tendsto_binomialRandomUniform_forall_coloring_exists_balancedTriangle`), together with the
    strict `IsBicolored` corollary for proper $x$-colorings
    (`tendsto_binomialRandomUniform_forall_proper_exists_bicolored` in `LowerBound.lean`).
  - Constant-coloring separation witnesses in `SharpnessWitnesses.lean`:
    `not_isBicolored_const_coloring` and
    `exists_coloring_forall_not_isBicolored_balancedTriangle`.

---

### 5. Section 2 Phrasing and Algebraic Simplifications

- **Acyclic coloring parenthetical phrasing (Section 2, `submission_arxiv2026.tex:122`)**:
  Line 122 writes *"where only bicolored subhypergraphs are allowed to be stars (cycles of length at
  least three, resp.)"*, compressing the definition of star coloring (every connected bicolored
  subhypergraph of size $\ge 2$ is a star) together with acyclic coloring (introduced at
  `submission_arxiv2026.tex:94` as a proper coloring *without* bicolored cycles). Requiring every
  connected bicolored subhypergraph of size $\ge 2$ to be a cycle of length $\ge 3$ would force
  $\ge 3$ colors on the $2$-edge $r$-uniform star (`twoEdgeStar`), contradicting
  $\chi_a(H) \le \chi_s(H) = 2$ (`submission_arxiv2026.tex:123`). `IsAcyclicColoring` is defined as
  a proper coloring avoiding bicolored cycles of length $m \ge 3$ (`Colorings.lean`), with the
  `twoEdgeStar` witness recorded in `SharpnessWitnesses.lean`
  (`twoEdgeStar_starChromaticNumber_eq_two`,
  `three_le_of_properColoring_bicolored_isCycleOfLength`).
- **Linear hypergraph exponent substitution (Section 2, `submission_arxiv2026.tex:127`)**:
  Line 127 states that applying Theorem 1 to a linear $r$-uniform hypergraph with $m = 3$ and
  $a = 3r - 3$ yields $\lceil (2^{3r - 8} 3^3 (r d)^3)^{1 / (3r - 5)} \rceil$. Substituting
  $a = 3r - 3$ into $3a - 2$ in Theorem 1 actually gives $3(3r - 3) - 2 = 9r - 11$ (with
  $a - 2 = 3r - 5$, and $t = \min(3, 3r - 4) = 3$ for $r \ge 3$ vs $t = 2$ at $r = 2$). In
  `Applications.lean`, `starChromaticNumber_le_of_isLinear` ($r \ge 2, d \ge 1$) proves the exact
  Theorem 1 consequence `generalUpperBound r 3 (3 * r - 3) d`, and
  `starChromaticNumber_le_ceil_of_isLinear` ($r \ge 3, d \ge 1$) expands this to
  $\lceil (2^{9r - 11} 3^3 (r d)^3)^{1 / (3r - 5)} \rceil$. In `HypothesisCounterexamples.lean`,
  `linearPrintedBound_lt_generalUpperBound` verifies that `generalUpperBound r 3 (3 * r - 3) d`
  strictly exceeds the printed $2^{3r - 8}$ ceiling for all $r \ge 3$ and $d \ge 1$ (no $d \ge 1$
  counterexample to $\chi_s(H) \le \lceil (2^{3r - 8} 3^3 (r d)^3)^{1 / (3r - 5)} \rceil$ itself is
  claimed).
- **Corollary 4 simplification (`submission_arxiv2026.tex:146-148`, Section 2)**:
  Applying Theorem 1 to `cycleTripleFamily r` ($m = 3$, $a = \lceil 3r / 2 \rceil = (3r + 1) / 2$)
  gives the sharper ceiling bound `maxAcyclicChromaticNumber_le_generalUpperBound`. In the displayed
  bound $2^{9r/2 - 2} 3^3 (r d)^{6 / (3r - 4)}$ of Corollary 4, the $(a - 2)$-th root on the
  constant $2^{3a - 2} 3^3$ and the outer ceiling are omitted while $a - 2$ is bounded below by
  $(3r - 4) / 2$. Because omitting the $(a - 2)$-th root ($a - 2 \ge 3$ for $r \ge 3$) enlarges the
  constant factor enough to absorb the $+1$ from the ceiling, the displayed real inequality holds as
  written for all $r \ge 3$ and $d \ge 1$, and both bounds are proved in `Applications.lean`
  (`maxAcyclicChromaticNumber_le_generalUpperBound` and `maxAcyclicChromaticNumber_le`).

---

### 6. Proof-Level Notes in Sections 3.1 and 3.2

These internal proof adjustments preserve the exact main theorem statements:

- **Section 3.1 connected subhypergraph count (`submission_arxiv2026.tex:216-222`)**: The
  expression $i \Delta (r \Delta)^{i - 1}$ counts linear hyperedge walks rather than arbitrary
  branched connected $i$-edge subhypergraphs when $i \ge 4$. `ConnectedSubgraphs.lean` proves the
  Catalan spanning-walk bound $2 d (4 r d)^{m - 1}$ (`ncard_connected_subhypergraphs_mem_le`), and
  `UpperBound.lean` combines the Lovász Local Lemma for $m < 2(a - 2)$ with a distance-$2$ proper
  coloring bound for $m \ge 2(a - 2)$ to establish the exact formula of Theorem 1 without changing
  any constant.
- **Section 3.2 block-size case split and $r = 3$ edge-disjointness
  (`submission_arxiv2026.tex:331, 347, 361-380`)**:
  For $(a, b) = (\lfloor (3r + 1) / 4 \rfloor, \lceil (3r + 1) / 4 \rceil)$ when $r$ is odd and
  $(\lfloor 3r / 4 \rfloor, \lceil 3r / 4 \rceil)$ when $r$ is even, $a = b$ holds when
  $r \bmod 4 \in \{0, 1\}$ and $b = a + 1$ holds when $r \bmod 4 \in \{2, 3\}$; furthermore, at
  $r = 3$ ($a = 2, b = 3 = r$), cross-pair edge-disjointness across $X_j \cup Y_k$ requires avoiding
  the single $3$-element subset $Y_k$ on the $b$-side. Both points are handled in
  `BalancedTrianglePacking.lean` (`exists_disjoint_monochromatic_part_pairs`,
  `exists_balancedTriangle_packing`, `exists_disjoint_bicolored_balancedTriangle_blocks`), yielding
  the exact threshold and constant of Lemma 8 and Theorem 2.

## Source & Attribution

- **Title**: *Star Coloring of Hypergraphs*
- **Author(s)**: Lale Özkahya, Polat Sarıyerli
- **Copyright**: Copyright © 2026 Lale Özkahya, Polat Sarıyerli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.06082 (`arXiv:2607.06082v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

Let $H$ be an $r$-uniform hypergraph of maximum vertex degree $\Delta(H) = d$, and let $\mathcal{F}$
be a family of connected $r$-uniform hypergraphs. An $\mathcal{F}$-coloring of $H$ is a proper
vertex coloring (no monochromatic hyperedge) under which no subhypergraph of $H$ isomorphic to a
member of $\mathcal{F}$ is bicolored. Writing $\chi_{\mathcal{F}}(H)$ for the minimum number of
colors in an $\mathcal{F}$-coloring of $H$ and
$$\chi_{\mathcal{F}}^r(d) := \max\{\chi_{\mathcal{F}}(H) : H \subseteq K_n^r \text{ and } \Delta(H) = d\},$$
the paper establishes general upper and lower bounds on $\chi_{\mathcal{F}}^r(d)$ via the Lovász
Local Lemma and random $r$-uniform hypergraphs $G^r(n, p)$, and derives consequences for the star
chromatic number $\chi_s^r(d)$ and acyclic chromatic number $\chi_a^r(d)$.

Every theorem, lemma, corollary, and inline bound in Sections 1–3 of `arXiv:2607.06082v1` is
formalized under standard Lean axioms on shared upstream carriers (`Hypergraph`,
`PaperLib.Sunflower.IsSunflowerWithCore`, `ProbabilityTheory.asymmetric_lovasz_local_lemma_le`,
`MeasureTheory`, `Asymptotics.IsBigO`).
Statement side conditions ($d \ge 1$ in multiplicative degree upper bounds, explicit $r$-uniformity
of $\mathcal{F}$ in Theorem 1, and $r \ge 3$ and `IsAtMostBicolored` in Theorem 2 and Lemma 8) are
accompanied by verified counterexamples in `## Formalization Notes`; for linear $r$-uniform
hypergraphs in Section 2 (`submission_arxiv2026.tex:127`), `starChromaticNumber_le_of_isLinear`
($r \ge 2$) and `starChromaticNumber_le_ceil_of_isLinear` ($r \ge 3$) prove the exact Theorem 1
specialization at $m = 3, a = 3r - 3$ (giving exponent $3a - 2 = 9r - 11$ rather than $3r - 8$, as
witnessed by `linearPrintedBound_lt_generalUpperBound` without claiming a $d \ge 1$ counterexample
to the $2^{3r - 8}$ expression).

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Defs.lean` | `IsBicolored`, `IsAtMostBicolored`, `IsFamilyColoring`, `familyChromaticNumber`, `completeUniform` ($K_n^r$), `maxFamilyChromaticNumber`, `IsBalancedTriangle`, `balancedTriangle` |
| `Colorings.lean` | `IsStar`, `IsSunflower`, `IsCycleOfLength`, `IsStarColoring`, `IsAcyclicColoring`, `starChromaticNumber`, `maxStarChromaticNumber`, `acyclicChromaticNumber`, `maxAcyclicChromaticNumber` |
| `ExtremalBounds.lean` | Attainment of $\chi_{\mathcal{F}}^r(d)$, $\chi_s^r(d)$, and $\chi_a^r(d)$ on finite $r$-uniform hypergraphs ($N = (r^2 d + r)^2$), degree monotonicity, and $\chi_a^r(d) \le \chi_s^r(d)$ |
| `RandomColoring.lean` | General Lovász Local Lemma, binomial Chernoff bound, uniform random $x$-coloring measure (`uniformColoringMeasure`), and bad-event probabilities |
| `RandomHypergraph.lean` | Binomial random $r$-uniform hypergraph $G^r(n, p)$ (`binomialRandomUniform`), edge-avoidance formulas, binomial vertex-degree law, and maximum-degree tail bound (`binomialRandomUniform_real_maxDegree_gt_le`) |
| `ConnectedSubgraphs.lean` | Order-size inequality $|V(H)| \le |E(H)|(r - 1) + 1$ and Catalan spanning-walk bound $2 d (4 r d)^{m - 1}$ on connected subhypergraphs containing a vertex |
| `UpperBound.lean` | Proof of Theorem 1: `generalUpperBound`, `familyChromaticNumber_le_generalUpperBound`, `maxFamilyChromaticNumber_le_generalUpperBound`, `maxFamilyChromaticNumber_le_of_isGreatest_isLeast` |
| `Applications.lean` | Section 2 upper bounds: $r = 2$ star coloring via $\{P_4\}$ ($O(d^{3/2})$), linear hypergraphs (`H.IsLinear`), Corollary 3, and Corollary 4 |
| `BalancedTrianglePacking.lean` | Monochromatic `(a, b)`-block partitioning and edge-disjoint balanced-triangle packing |
| `LowerBound.lean` | Proof of Lemma 8 and Theorem 2: `lemmaEightThreshold`, `lowerBoundConst`, `exists_maxFamilyChromaticNumber_ge_lowerBound`, `maxFamilyChromaticNumber_isBigO_lowerBound` |
| `StarAcyclicLowerBounds.lean` | Complete-hypergraph averaging bound $\chi_s(K_n^r) > 2n / (r + 1)$ and Corollary 5 lower bounds $\Omega((d^3 / \ln d)^{1 / (3r - 4)})$ for $\chi_s^r(d)$ and $\chi_a^r(d)$ |
| `SharpnessWitnesses.lean` | Constant-coloring witness separating `IsBicolored` from `IsAtMostBicolored`, and `twoEdgeStar` witness clarifying acyclic coloring phrasing |
| `BoundaryCounterexamples.lean` | Exact evaluation $\chi_{\{K_3\}}^2(d) = d + 1$ and random-graph $r = 2$ counterexamples showing $r \ge 3$ is required in Theorem 2 and Lemma 8 |
| `HypothesisCounterexamples.lean` | Counterexamples at $d = 0$, formula-comparison witness `linearPrintedBound_lt_generalUpperBound`, and non-$r$-uniform $\mathcal{F}$ counterexample (`twoEdgeStar 3` at $r = 2, d = 10^6$) |

## Source-to-Lean Correspondence

| Source item (`submission_arxiv2026.tex`) | Principal Lean declaration(s) |
|:--- |:--- |
| Theorem 1 (`submission_arxiv2026.tex:103-108`) | `maxFamilyChromaticNumber_le_generalUpperBound`, `maxFamilyChromaticNumber_le_of_isGreatest_isLeast` |
| Theorem 2 (`submission_arxiv2026.tex:112-115`) | `exists_maxFamilyChromaticNumber_ge_lowerBound`, `maxFamilyChromaticNumber_isBigO_lowerBound` |
| Section 2 monotonicity $\chi_a^r(d) \le \chi_s^r(d)$ (`submission_arxiv2026.tex:123`) | `maxAcyclicChromaticNumber_le_maxStarChromaticNumber` |
| Section 2 graph star coloring $\chi_s^2(d) = O(d^{3/2})$ (`submission_arxiv2026.tex:125`) | `isStarColoring_iff_isFamilyColoring_singleton_pathGraphFour`, `maxStarChromaticNumber_two_isBigO` |
| Section 2 linear hypergraph star coloring (`submission_arxiv2026.tex:126-129`) | `isStarColoring_iff_isFamilyColoring_linearNonStarFamily`, `starChromaticNumber_le_of_isLinear`, `starChromaticNumber_le_ceil_of_isLinear` |
| Corollary 3 (`submission_arxiv2026.tex:139-141`) | `maxStarChromaticNumber_le_generalUpperBound`, `maxStarChromaticNumber_le` |
| Corollary 4 (`submission_arxiv2026.tex:146-148`) | `maxAcyclicChromaticNumber_le_generalUpperBound`, `maxAcyclicChromaticNumber_le` |
| Section 2 $K_n^r$ averaging bound (`submission_arxiv2026.tex:152-156`) | `two_mul_div_lt_starChromaticNumber_completeUniform`, `exp_bound_lt_maxStarChromaticNumber_choose` |
| Corollary 5 (`submission_arxiv2026.tex:160-165`) | `maxStarChromaticNumber_isBigO_lowerBound`, `maxAcyclicChromaticNumber_isBigO_lowerBound`, `maxStarAndAcyclicChromaticNumber_isBigO_lowerBound` |
| Theorem 6 (`submission_arxiv2026.tex:175-182`) | `general_lovasz_local_lemma_le`, `exists_forall_notMem_of_general_lovasz_local_lemma` (from `ProbabilityTheory.asymmetric_lovasz_local_lemma_le`) |
| Lemma 7 (`submission_arxiv2026.tex:187-195`) | `binomial_real_ge_add_le_exp`, `measureReal_ge_add_le_exp_of_hasLaw_binomial`, `binomialRandomUniform_real_maxDegree_gt_le` |
| Lemma 8 (`submission_arxiv2026.tex:298-303`) | `tendsto_binomialRandomUniform_forall_coloring_exists_balancedTriangle`, `tendsto_binomialRandomUniform_forall_proper_exists_bicolored` |
