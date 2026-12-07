# On the Strength of Connectedness of Unions of Random Graphs (`arXiv:2602.02166`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mindaugas Bloznelis, *On the strength of connectedness of unions of random
graphs* (`arXiv:2602.02166`).

## Formalization Notes

**Source**: Mindaugas Bloznelis, *On the strength of connectedness of unions of random graphs*,
`arXiv:2602.02166` (`connect_general_2026-02-11.tex`).

All main results of the paper (Theorem 1 and Theorem 2, together with Lemma 1, Lemma 2, Lemma 3,
Lemma 4, Corollary 1, Lemma 6, Corollary 2, Lemma 7, and Lemma 8) hold as stated under standard
Lean axioms. Below we record two minor statement discrepancies in auxiliary and example formulas in
the compiled TeX source, along with their adjusted formulations and compiling counterexamples on the
paper's random-graph carriers.

---

### 1. Lower-Rate Condition for $k \ge 2$ in Lemma 5

- **Compiled location**: Section 3.1, Lemma 5, first two asymptotic probability formulas
  (`connect_general_2026-02-11.tex`, lines 2767–2787).
- **Note**: The first two formulas of Lemma 5 state the multiplicative $(1 + o(1))$ asymptotic
  formulas
  $$\mathbf{P}\{d'(1) = k\} = \frac{\kappa^k}{k!} \left(\frac{m}{n}\right)^k e^{-\kappa \frac{m}{n}} (1 + o(1)), \qquad \mathbf{P}\{d_*'(1) = d'(1) = k\} = \frac{\kappa_a^k}{k!} \left(\frac{m}{n}\right)^k e^{-\kappa \frac{m}{n}} (1 + o(1))$$
  prior to the assumption $\liminf \kappa_a > 0$ (which is introduced on line 2788 only for the
  pair-probability formula of Lemma 5). For $k \in \{0, 1\}$ both formulas hold without any positive
  lower bound on $\kappa$ or $\kappa_a$, because for a single active community no distinct-index sum
  is needed. For $k \ge 2$, however, the proof on lines 2847–2864 divides the Fact 1 remainder bound
  $O(m n^{-2} (\kappa m / n)^{k-2})$ by $(\kappa m / n)^k$ (respectively
  $O(m n^{-2} (\kappa_a m / n)^{k-2})$ by $(\kappa_a m / n)^k$), which yields
  $O((m \kappa^2)^{-1})$ (respectively $O((m \kappa_a^2)^{-1})$) and therefore requires
  $m \kappa^2 \to +\infty$ (respectively $m \kappa_a^2 \to +\infty$), satisfied in particular under
  $\liminf \kappa > 0$ (respectively $\liminf \kappa_a > 0$), which holds at all call sites in
  Lemma 4 via condition (5).
- **Counterexamples on genuine carriers** (`Papers/arxiv_2602_02166/DegreeProbs/Counterexamples.lean`):
  - `not_tendsto_probReal_activeCommCount_eq_without_liminf_pos`: takes $m(n) = n \lfloor \log_2 n \rfloor$,
    one uniformly permuted $K_2$ community ($i = 0$), and $m(n) - 1$ empty communities. All
    standing assumptions of Lemma 5 hold ($m = o(n \ln^2 n)$, $n \ln n = O(m)$, and
    $\sup_n \mathbf{E}[X_{n,i_*}^2] \le 4$), yet at $k = 2$ we have $\mathbf{P}\{d'(1) = 2\} = 0$
    identically while $\frac{\kappa^2}{2}(m/n)^2 e^{-\kappa m/n} > 0$ for every $n$, so the ratio
    is $0$ rather than $1 + o(1)$.
  - `not_tendsto_probReal_minDegActiveCommCount_eq_without_liminf_pos`: for any $a \ge 1$, takes
    one uniformly permuted $(a + 1)$-clique (degree $a$) and $m(n) - 1$ uniformly permuted
    $(a + 2)$-cliques (degree $a + 1$), so even $\liminf \kappa = a + 2 > 0$ holds, yet at $k = 2$
    $\mathbf{P}\{d_*'(1) = d'(1) = 2\} = 0$ while $\frac{\kappa_a^2}{2}(m/n)^2 e^{-\kappa m/n} > 0$.
- **Amended statements** (`Papers/arxiv_2602_02166/DegreeProbs.lean`):
  - `tendsto_probReal_activeCommCount_eq_le_one` and
    `tendsto_probReal_minDegActiveCommCount_eq_le_one` prove the exact statements without any
    lower bound for $k \le 1$.
  - `tendsto_probReal_activeCommCount_eq` / `tendsto_probReal_activeCommCount_eq_of_liminf_pos`
    and `tendsto_probReal_minDegActiveCommCount_eq` /
    `tendsto_probReal_minDegActiveCommCount_eq_of_liminf_pos` prove the general $k \ge 0$ formulas
    under the positive lower-rate condition (in particular $0 < \liminf \kappa$ and
    $0 < \liminf \kappa_a$, respectively).

---

### 2. Minimal Community Degree Formula in Example 2 (Clique / Independent-Set Case)

- **Compiled location**: Section 1, Example 2 (continued), `connect_general_2026-02-11.tex`,
  lines 449–450.
- **Note**: In the case $\mathbf{P}\{Y_1 \ge 3,\, Q_1 \in (0, 1)\} = 0$ (under
  $\mathbf{P}\{Y_1 \ge 2,\, Q_1 > 0\} > 0$), the text notes that $G'_{n,1}$ is almost surely either
  a clique or an independent set of size $\hat{Y}_{n,1} = \min\{Y_1, n\}$ (together with $G(2, Q_1)$
  when $Y_1 = 2$), and writes $a = \min\{t \ge 1 : \mathbf{P}\{Y_1 = t\}\}$ for the minimal positive
  vertex degree in condition (5). Because each vertex of a clique on $s \ge 2$ vertices has
  degree $s - 1$ rather than $s$, and outcomes with $Y_1 = 1$ or $Q_1 = 0$ produce only isolated
  vertices ($d_1(v) = 0$), the minimal positive vertex degree attained with positive probability is
  $$a = \min\{t \ge 1 : \mathbf{P}\{Y_1 = t + 1,\, Q_1 > 0\} > 0\}$$
  (with $\mathbf{E}[X_{n,i_*}(t)] = 0$ for $1 \le t < a$ holding for all $n \ge a + 1$, i.e., once
  truncation $\min\{Y_1, n\}$ cannot collapse cliques of size $> a + 1$ onto $K_n$ with $n \le a$).
- **Counterexample on genuine carriers** (`Papers/arxiv_2602_02166/Examples.lean`):
  - `example2_literal_min_degree_counterexample`: instantiates the canonical Bernoulli community
    model (`bernoulliCommunityRVLaw` via `ProbabilityTheory.erdosRenyiMeasure`) with deterministic
    $(Y_1, Q_1) \equiv (3, 1)$ (unions of uniformly scattered triangles $K_3$ on $\mathrm{Fin}\, n$
    for $n \ge 3$). Here $\mathbf{P}\{Y_1 \ge 2,\, Q_1 > 0\} = 1 > 0$ and
    $\mathbf{P}\{Y_1 \ge 3,\, Q_1 \in (0, 1)\} = 0$, and the unshifted formula evaluates to
    $\inf\{t \ge 1 : \mathbf{P}\{Y_1 = t\} > 0\} = 3$, whereas every triangle has three vertices of
    degree $2$ and none of degree $3$, giving $\kappa_{n,m}(3) = 0$ and $\kappa_{n,m}(2) = 3 > 0$
    for all $n \ge 3$ and $m \ge 1$.
- **Amended statements** (`Papers/arxiv_2602_02166/Examples.lean`):
  - `example2MinDeg`, `example2_kConn_deg_case2`, and `example2_kConnectivity_threshold_case2`
    establish condition (5) and the full step-size-$a$ vertex-connectivity threshold for
    $a = \inf\{t \ge 1 : \mathbf{P}\{Y_1 = t + 1,\, Q_1 > 0\} > 0\}$.

## Source & Attribution

- **Title**: *On the strength of connectedness of unions of random graphs*
- **Author(s)**: Mindaugas Bloznelis
- **Copyright**: Copyright © 2026 Mindaugas Bloznelis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.02166 (`arXiv:2602.02166v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, corollary, and random-graph example in `arXiv:2602.02166` is formalized in
`namespace Papers.arxiv_2602_02166` on shared `SimpleGraph`, `MeasureTheory`,
`ProbabilityTheory.erdosRenyiMeasure`, and `SimpleGraph.IsVertexConnected` carriers, and proved
strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no
external megatheorems or conditional conjecture assumptions.

Two minor formula discrepancies in auxiliary/example statements (Lemma 5 for $k \ge 2$ and the
clique-degree shift in Example 2) are documented with compiling counterexamples and sharp repairs in
`## Formalization Notes`.

## Mathematical Summary

Let $G_{n,1}, \dots, G_{n,m}$ be independent vertex-exchangeable random simple graphs on
$\mathrm{Fin}\, n$, with union graph $G_{[n,m]} = \bigsqcup_{i=1}^m G_{n,i}$. Denote by $X_{n,i}$
the number of non-isolated vertices of $G_{n,i}$, by $X_{n,i}(t)$ the number of vertices of degree
$t$ in $G_{n,i}$, and by
$$\alpha_n = \frac{1}{m}\sum_{i=1}^m \mathbf{P}\{X_{n,i} > 0\}, \qquad \kappa_n = \frac{1}{m}\sum_{i=1}^m \mathbf{E}[X_{n,i}], \qquad \lambda_n(k) = \ln n + k \ln \frac{m}{n} - \frac{m}{n}\kappa_n.$$

1. **Connectivity Threshold (`Connectivity.theorem1`)**: Under $n \to \infty$, $m/n \to \infty$,
   $m = O(n \ln n)$, uniform integrability of $X_{n,i_*}\ln(1 + X_{n,i_*})$, and
   $\liminf_n \alpha_n > 0$,
   $$\lim_{n \to \infty} \mathbf{P}\{G_{[n,m]} \text{ is connected}\} = \begin{cases} 1 & \text{if } \lambda_n(0) \to -\infty, \\ e^{-e^c} & \text{if } \lambda_n(0) \to c, \\ 0 & \text{if } \lambda_n(0) \to +\infty. \end{cases}$$
2. **Step-Size-$a$ Vertex-Connectivity Threshold (`KConnectivity.theorem2`)**: Given integers
   $a \ge 1$ and $k \ge 0$, if $\liminf_n \mathbf{E}[X_{n,i_*}(a)] > 0$,
   $\mathbf{E}[X_{n,i_*}(t)] = 0$ for $1 \le t < a$, and
   $\limsup_n \mathbf{E}[X_{n,i_*}^{(k+1)a+1}] < \infty$, then:
   - $\mathbf{P}\{G_{[n,m]} \text{ is } (ka + 1)\text{-vertex-connected}\} \to 0$ when
     $\lambda_n(k) \to +\infty$;
   - $\mathbf{P}\{G_{[n,m]} \text{ is } (k+1)a\text{-vertex-connected}\} \to 1$ when
     $\lambda_n(k) \to -\infty$;
   - $\mathbf{P}\{\delta(G_{[n,m]}) = (k+1)a\} \to 1$ when
     $\ln n + k \ln(m/n) \prec \kappa_n (m/n) \prec \ln n + (k+1)\ln(m/n)$.
3. **Random-Community Specializations (`Examples`)**:
   - **Deterministic subgraphs with uniform random injections (`example1_connectivity_threshold`)**:
     establishes the three-regime connectivity threshold for sequences of non-empty graphs without
     isolated vertices.
   - **Bernoulli random communities (`example2_connectivity_threshold`,
     `example2_kConnectivity_threshold_case1`, `example2_kConnectivity_threshold_case2`)**:
     establishes the connectivity threshold with $\lambda'_n = \ln n - \frac{m}{n}\mathbf{E}[Y_1(1 - (1 - Q_1)^{Y_1 - 1})]$
     and the vertex-connectivity thresholds in both the interior-density ($a = 1$) and
     clique/independent-set ($a = \inf\{t \ge 1 : \mathbf{P}\{Y_1 = t + 1, Q_1 > 0\} > 0\}$)
     regimes.

## Module Map

| Module | Main Contents |
|:--- |:--- |
| `Papers/arxiv_2602_02166.lean` | Top-level umbrella re-exporting all modules |
| `Papers/arxiv_2602_02166/Defs.lean` | Union graph `unionGraph`, degrees, community/blossom counters, cut predicates, mixture parameters, exchangeability identities |
| `Papers/arxiv_2602_02166/Expansion/BasicSubgraphs.lean` | Basic graphs (`IsBasicGraph`), star/matching decomposition of connected components |
| `Papers/arxiv_2602_02166/Expansion/PermBounds.lean` | Inclusion-exclusion and hypergeometric cut-crossing bounds (`probReal_connectsSets_basicGraph`, `probReal_connectsSets_of_ge_two`) |
| `Papers/arxiv_2602_02166/Expansion.lean` | Vertex-exchangeable cut expansion (`probReal_connectsSets_of_identDistrib_comap`) and non-connection product bounds (`qBounds_subset`, `qBounds_univ`, `qBounds_half`) |
| `Papers/arxiv_2602_02166/IsolatedPoisson.lean` | `UniformlyIntegrableXLogX`, factorial moments of isolated vertices, Poisson limit (`lemma2_tendsto_zero_of_tendsto_atTop`, `lemma2_tendsto_one_of_tendsto_atBot`, `lemma2_tendsto_poisson_of_tendsto`) |
| `Papers/arxiv_2602_02166/Connectivity/SmallComponents.lean` | Spanning-tree union bounds for small connected components (`tendsto_sum_smallComponents`) |
| `Papers/arxiv_2602_02166/Connectivity.lean` | Intermediate component vanishing (`lemma1G`) and connectivity threshold (`theorem1`) |
| `Papers/arxiv_2602_02166/DegreeProbs/FactOne.lean` | Elementary symmetric polynomial inequalities and second-moment bounds |
| `Papers/arxiv_2602_02166/DegreeProbs/Products.lean` | Exact active-community probability formulas and uniform exponential product approximations |
| `Papers/arxiv_2602_02166/DegreeProbs.lean` | Asymptotic active-community and minimal-degree community probabilities (`tendsto_probReal_activeCommCount_eq`, `tendsto_probReal_minDegActiveCommCount_eq`, `tendsto_probReal_pair_minDegActiveCommCount_eq`) |
| `Papers/arxiv_2602_02166/DegreeProbs/Counterexamples.lean` | Sharpness counterexamples at $k = 2$ when $\liminf \kappa = 0$ or $\liminf \kappa_a = 0$ |
| `Papers/arxiv_2602_02166/ActiveDegree/Concentration.lean` | Active-community degree concentration and blossom overlap vanishing (`lemmaL1`, `lemmaL1_of_asymp`) |
| `Papers/arxiv_2602_02166/ActiveDegree.lean` | Deterministic blossom degree bounds and minimal-degree window corollary (`corollary2`, `corollary2_of_lambda`) |
| `Papers/arxiv_2602_02166/CutExpansion/SmallCutBounds.lean` | Mixture $p$-th moments (`momentVal`), minimal cut reduction (`exists_minimal_cutPair`), small-cut probability bounds |
| `Papers/arxiv_2602_02166/CutExpansion.lean` | Cut-expansion lemma (`lemmaL2_2`, `lemmaL2_2_of_isBigO`, `lemmaL2_2_isVertexConnected_one`) |
| `Papers/arxiv_2602_02166/KConnectivity.lean` | Vertex-connectivity threshold (`theorem2`, `theorem2_eventually`) and intended-domain non-vacuity (`exists_intended_model_satisfying_theorem2`) |
| `Papers/arxiv_2602_02166/Examples/BernoulliGraph.lean` | Uniform random injective embeddings and Bernoulli random community measures via `ProbabilityTheory.erdosRenyiMeasure` |
| `Papers/arxiv_2602_02166/Examples.lean` | Connectivity and $k$-connectivity thresholds for deterministic embeddings and Bernoulli communities, plus counterexample `example2_literal_min_degree_counterexample` |
