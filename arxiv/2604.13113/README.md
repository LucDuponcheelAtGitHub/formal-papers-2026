# Degree Variance and the Fuzzy Sigma Index in Fuzzy Graphs (`arXiv:2604.13113v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Duaa Abdullah, *"Degree Variance and the Fuzzy Sigma Index in Fuzzy
Graphs"*, `arXiv:2604.13113v1` (`Abdullah.tex`).

## Scope

All sound definitions, constructions, lemmas, propositions, theorems, corollaries, and TikZ worked
examples in `Abdullah.tex` (`arXiv:2604.13113v1`) are formalized in `Papers.arxiv_2604_13113`.
Two key compiled claims in `Abdullah.tex`—Theorem 2.3 and Corollary 2.5—are mathematically false
as stated under all standing and local hypotheses and are therefore formally refuted under
standard Lean axioms (alongside sharp true repairs), while minor repairable hypotheses and
typographical adjustments in several additional claims are documented with counterexamples and
repairs under `## Formalization Notes` below.

## Source & Attribution

- **Title**: *Degree Variance and the Fuzzy Sigma Index in Fuzzy Graphs*
- **Author(s)**: Duaa Abdullah
- **Copyright**: Copyright © 2026 Duaa Abdullah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.13113 (`arXiv:2604.13113v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### Refuted Statements & Counterexamples

1. **Theorem 2.3 (Eq. (25), `Abdullah.tex:434-439`, `arXiv:2604.13113v1`) and intermediate Eq. (26) (`Abdullah.tex:443`)**:
   - **Observation**: Theorem 2.3 asserts $\sigma^*(\Gamma) \le
     \frac{(n-1)(d_1 - \lambda)}{n}$ for every fuzzy graph with non-increasing fuzzy degrees
     $d_1 \ge \dots \ge d_n$. The proof invokes the intermediate bound Eq. (26)
     ($\sigma^*(\Gamma) \le \lambda^2(1 - 1/n)$) together with Eq. (27)
     ($\sigma^*(\Gamma) \le \lambda(d_1 - \lambda)$). Both Eq. (25) and Eq. (26) fail for connected
     fuzzy graphs with $\nu \equiv 1$ and $n \ge 2$.
   - **Formal disproofs & non-vacuity**:
     - `Papers.arxiv_2604_13113.standingHypotheses_nonempty` confirms joint non-vacuity of all
       standing and local hypotheses.
     - `Papers.arxiv_2604_13113.theoremfuzzzy001_disproof` and
       `Papers.arxiv_2604_13113.theoremfuzzzy001_not_forall` exhibit the connected crisp graph
       on 6 vertices formed by $K_5$ plus one pendant vertex ($\nu \equiv 1$, degree sequence
       `(5, 4, 4, 4, 4, 1)`), where $\lambda = 11/3$ and
       $\sigma^*(\Gamma) = 14/9 > 10/9 = \frac{(6 - 1)(5 - 11/3)}{6}$.
     - `Papers.arxiv_2604_13113.eqq2theoremfuzzzy001_disproof` disproves Eq. (26) on the connected
       4-vertex fuzzy star with weights `(1, 1/20, 1/20)`
       ($\sigma^*(\Gamma) = 201/800 > 363/1600 = \lambda^2(1 - 1/4)$).
   - **True companions & sharp repair**: Eq. (27) holds unconditionally
     (`Papers.arxiv_2604_13113.fuzzySigmaIndex_le_average_mul_max_sub_average`, derived via
     `Papers.arxiv_2604_13113.fuzzySigmaIndex_le_bhatia_davis`), and
     `Papers.arxiv_2604_13113.theoremfuzzzy001_of_average_le` proves Eq. (25) whenever
     $\lambda(\Gamma) \le (n - 1)/n$.
   - **Omitted strictly dependent downstream results (depend on Theorem 2.3)**: none (no
     subsequent claim in `Abdullah.tex` depends on it).

2. **Corollary 2.5 (Eq. (33), `Abdullah.tex:514-520`, `arXiv:2604.13113v1`)**:
   - **Observation**: Corollary 2.5 states
     $0 \le \sigma^*(\Gamma) + \sigma^*(\overline{\Gamma}) \le \frac{8\,\mathrm{ew}(\Gamma)^2(n-1)}{n^2}$
     with equality on the right-hand side if and only if $\Gamma \cong \mathcal{S}_n$ and
     $\overline{\Gamma} \cong \mathcal{S}_n$. Two distinct issues arise: (a) without the unit
     vertex-membership condition $\nu \equiv 1$ from Theorem 2.4, the inequality itself can fail;
     (b) with $\nu \equiv 1$, $n \ge 2$, and $\mathrm{ew}(\Gamma) > 0$, equality is never attained,
     and even the explicit connected pair $\Gamma = \overline{\Gamma} = \mathcal{S}_2$ with edge
     weight $1/2$ fails the equality.
   - **Formal disproofs, non-vacuity & repair**:
     - `Papers.arxiv_2604_13113.fuzzyCorollary01_standingHypotheses_nonempty` confirms joint
       non-vacuity of connected $\Gamma$ and $\overline{\Gamma}$ with $\nu \equiv 1$, $n \ge 2$,
       and $\mathrm{ew}(\Gamma) > 0$.
     - `Papers.arxiv_2604_13113.fuzzyCorollary01_disproof` and
       `Papers.arxiv_2604_13113.fuzzyCorollary01_not_iff` refute the equality characterization on
       `fuzzyStar 2 0 (1 / 2)`, where both $\Gamma$ and $\overline{\Gamma}$ have connected supports
       and equal $\mathcal{S}_2$ with $\mathrm{ew}(\Gamma) = 1/2 > 0$, yet
       $\sigma^*(\Gamma) + \sigma^*(\overline{\Gamma}) = 0 \neq 1/2 =
       \frac{8\,\mathrm{ew}(\Gamma)^2(n-1)}{n^2}$.
     - `Papers.arxiv_2604_13113.fuzzyCorollary01_strict_of_vertexMem_eq_one_of_pos` proves strict
       inequality for every unit-vertex-membership graph with $n \ge 2$ and $\mathrm{ew}(\Gamma) > 0$.
     - `Papers.arxiv_2604_13113.fuzzyCorollary01_ineq_disproof_without_unit_vertexMem` refutes
       the inequality when $\nu \not\equiv 1$ on a connected 3-vertex graph ($\nu = (1, 1, 1/10)$,
       $\mu(0,2) = \mu(1,2) = 1/10$, $\sigma^*(\overline{\Gamma}) = 2/9 > 16/225$).
     - `Papers.arxiv_2604_13113.fuzzyCorollary01_upper_of_vertexMem_eq_one` establishes the
       sharp bound $\sigma^*(\Gamma) + \sigma^*(\overline{\Gamma}) \le
       \frac{4(n-2)\mathrm{ew}(\Gamma)^2}{n^2} \le \frac{8\,\mathrm{ew}(\Gamma)^2(n-1)}{n^2}$
       under $\nu \equiv 1$ and $n \ge 2$.
   - **Omitted strictly dependent downstream results (depend on Corollary 2.5)**: none
     (Corollary 2.6 depends directly on Theorem 2.4, and Theorem 3.2 establishes its bound
     independently via Eq. (37)).

### Statement Repairs & Clarifications

3. **Disjoint union of two fuzzy-regular graphs (`Abdullah.tex:219`)**:
   - `Abdullah.tex:219` states that if $\Gamma_1$ and $\Gamma_2$ are fuzzy-regular
     then $\sigma^*(\Gamma_1 \cup \Gamma_2) = 0$, omitting the condition
     $\lambda(\Gamma_1) = \lambda(\Gamma_2)$ appearing in the $\frac{n_1 n_2}{n^2}(\lambda_1 - \lambda_2)^2$
     term of Proposition 2.1 (Eq. (7)).
   - Counterexample & repair: `Papers.arxiv_2604_13113.fuzzySigmaIndex_disjointUnion_regular_discrepancy`
     ($K_2$ with weight $1/2$ and $K_2$ with weight $1$, giving $\sigma^*(\Gamma_1 \cup \Gamma_2) = 1/16 \neq 0$);
     repaired in `Papers.arxiv_2604_13113.fuzzySigmaIndex_disjointUnion_eq_zero_of_isFuzzyRegular`.

4. **Cartesian product (Proposition 2.3 and Theorem 2.1, `Abdullah.tex:231-239, 306-314`)**:
   - For general fuzzy graphs, the Cartesian product edge weights are bounded by
     vertex memberships ($\min(\nu_1(u), \mu_2(v_1, v_2))$ and $\min(\nu_2(v), \mu_1(u_1, u_2))$),
     so $d_{\Gamma_1 \square \Gamma_2}(u,v) = d_{\Gamma_1}(u) + d_{\Gamma_2}(v)$ and
     $\sigma^*(\Gamma_1 \square \Gamma_2) = \sigma^*(\Gamma_1) + \sigma^*(\Gamma_2)$ require
     vertex-edge weight domination (e.g., $\nu_1 \equiv 1$ and $\nu_2 \equiv 1$). In addition,
     Eq. (10) (`Abdullah.tex:309`) prints $\sigma(\Gamma_1) + \sigma(\Gamma_2)$ instead of
     $\sigma^*(\Gamma_1) + \sigma^*(\Gamma_2)$.
   - Counterexample & repair: `Papers.arxiv_2604_13113.cartesianProduct_domination_discrepancy`
     (connected graphs where $\nu$ is strictly smaller than the other factor's edge weights);
     repaired in
     `Papers.arxiv_2604_13113.fuzzyCartesianProduct_degree_and_size_of_domination`,
     `Papers.arxiv_2604_13113.fuzzySigmaIndex_cartesianProduct`, and the unit-weight specializations.

5. **Tensor product degree formula (`Abdullah.tex:240`)**:
   - `Abdullah.tex:240` claims $d_{\Gamma_1 \times \Gamma_2}(u,v) =
     d_{\Gamma_1}(u)\,d_{\Gamma_2}(v)$ in general, whereas taking pointwise minima $\min(\mu_1, \mu_2)$
     gives factorization when at least one factor is crisp with unit vertex memberships (and fails
     for non-crisp weights).
   - Counterexample & repair: `Papers.arxiv_2604_13113.tensorProduct_factor_discrepancy`
     (uniform weight $1/2$ on $K_2$ gives $1/2 \neq 1/4$); repaired in
     `Papers.arxiv_2604_13113.fuzzyDegree_tensorProduct_of_left_crisp_paper` and
     `Papers.arxiv_2604_13113.fuzzySigmaIndex_tensorProduct_of_left_crisp`.

6. **Fuzzy composition (`Abdullah.tex:242-244, 304`)**:
   - `Abdullah.tex:242-244` omits vertex-edge domination conditions (which hold
     automatically when $\nu_1 \equiv 1$ and $\nu_2 \equiv 1$) and prints $d_{\Gamma_1}(v)$ instead
     of $d_{\Gamma_2}(v)$ in $d(u,v) = n_2 d_{\Gamma_1}(u) + d_{\Gamma_2}(v)$. Moreover,
     `Abdullah.tex:304` states $\sigma^*(\Gamma_1[\Gamma_2]) \ge \sigma^*(\Gamma_1)$ when $n_2$ is
     large, whereas under domination it holds for every nonempty $V_2$.
   - Repairs: `Papers.arxiv_2604_13113.fuzzyDegree_composition_paper`,
     `Papers.arxiv_2604_13113.fuzzySigmaIndex_composition_of_domination`, and
     `Papers.arxiv_2604_13113.fuzzySigmaIndex_le_fuzzySigmaIndex_composition`.

7. **Popoviciu variance claim (Proposition 2.4, Eq. (12), `Abdullah.tex:329-335`)**:
   - The displayed Claim 1 (Eq. (12)) omits the interval membership assumption $a_i \in [x, y]$
     (stated afterwards at `Abdullah.tex:335`) and $k \ge 1$. The subsequent proof sketch
     (`Abdullah.tex:338-355`) also contains algebraic typos (writing $a_k$ and $k \in \mathbb{R}$
     and equating the upper bound with $\ell$ rather than $\ell^2$).
   - Repairs: `Papers.arxiv_2604_13113.popoviciu_finset_variance_le`,
     `Papers.arxiv_2604_13113.popoviciu_fin_variance_le`,
     `Papers.arxiv_2604_13113.fuzzySigmaIndex_le_quarter_range_sq`, and
     `Papers.arxiv_2604_13113.boundsFuzzy01`.

8. **Fuzzy stars and equality in Theorem 2.2 (`Abdullah.tex:374, 393, 420-427`)**:
   - `Abdullah.tex:374, 393` assert that equality in Eq. (18) is achieved by fuzzy star graphs,
     whereas strict inequality holds for every fuzzy star $\mathcal{S}_n$ with $n \ge 3$ and
     $\alpha > 0$. In `Abdullah.tex:420-422` (Eq. (23)), the center degree is printed as
     $2(n - 1)\alpha$ (conflating $d_{\mathcal{S}_n}(c) = (n - 1)\alpha$ with
     $2\,\mathrm{ew}(\mathcal{S}_n) = 2(n - 1)\alpha$); the path display Eq. (24)
     (`Abdullah.tex:427`) also omits an `=` sign.
   - Discrepancy witnesses & repairs:
     `Papers.arxiv_2604_13113.conjectureFuzzy_fuzzyStar_strict`,
     `Papers.arxiv_2604_13113.fuzzyStar_eqq6conjecturefuzzy_discrepancy`,
     `Papers.arxiv_2604_13113.fuzzySigmaIndex_fuzzyStar`, and
     `Papers.arxiv_2604_13113.fuzzySigmaIndex_fuzzyPath`.

9. **Fuzzy complement notation (`Abdullah.tex:501-502`)**:
   - `Abdullah.tex:501` writes $\sigma \equiv 1$ for $\nu \equiv 1$, and
     `Abdullah.tex:502` writes $d_{\overline{\Gamma}}(v)\,.\,d_{\max}(v) - d_\Gamma(v)$ instead of
     $d_{\overline{\Gamma}}(v) = d_{\max}(v) - d_\Gamma(v)$.
   - Formalization: `Papers.arxiv_2604_13113.fuzzyDegree_complement_eq_complementMaxDegree_sub`
     and `Papers.arxiv_2604_13113.fuzzyComplement01`.

10. **Zero fuzzy-size edge case in Theorem 3.2 and implicit feasibility hypotheses in Corollary 3.3 (`Abdullah.tex:593, 616`)**:
    - Theorem 3.2 states that equality in Eq. (36) holds if and only if $\Gamma$ has one positive
      fuzzy edge of weight $\mathrm{ew}(\Gamma)$, omitting $\mathrm{ew}(\Gamma) > 0$. When
      $\mathrm{ew}(\Gamma) = 0$ (the empty fuzzy graph), both sides equal $0$ with no positive edge.
    - Counterexample & repair for Theorem 3.2:
      `Papers.arxiv_2604_13113.fuzzyExtremal02_zero_eq_discrepancy` on `bot : FuzzyGraph (Fin 2)`;
      repaired in `Papers.arxiv_2604_13113.fuzzyExtremal02_eq_iff` (requiring `0 < Γ.fuzzySize`).
    - Corollary 3.3 (`Abdullah.tex:616`) characterizes fuzzy single-edge graphs of fixed fuzzy size
      `w = ew(Γ)` as the unique maximizers. Its formalization
      `Papers.arxiv_2604_13113.fuzzyCorollary03_extremal` makes explicit the implicit non-degeneracy
      and feasibility hypotheses `2 ≤ n` (so a single-edge graph on `n` vertices exists) and
      `0 < w ≤ 1` (since a single fuzzy edge of weight `w` requires `w ≤ 1`, and `0 < w` excludes
      the degenerate empty-graph case); strict sub-extremality of fuzzy stars (`3 ≤ n`, `0 < α`) is
      proved in `Papers.arxiv_2604_13113.fuzzyStar_strictly_less_than_extremal`.

11. **Worked regular example (Figure 4, `Abdullah.tex:620-621, 649-653`)**:
    - The text (`Abdullah.tex:620-621, 653`) calls the 6-vertex graph "fuzzy
      4-regular" with "four incident fuzzy edges" per vertex, whereas each vertex has three positive
      incident edges (`0.4 + 0.4 + 0.2 = 1.0`, crisp support degree `3`), and the TikZ picture
      (`Abdullah.tex:649-650`) comments out the `(v1, v4)` matching edge and omits the `0.2` label on
      `(v2, v5)` despite including all three `0.2` edges in $\mathrm{ew}(\Gamma) = 3$.
    - Formalization: `Papers.arxiv_2604_13113.fig001RegFuzzy`,
      `Papers.arxiv_2604_13113.fig001RegFuzzy_support_degree` (`degree v = 3`), and
      `Papers.arxiv_2604_13113.fig001RegFuzzy_values`.

## Module Map

### Shared Library Dependencies (`PaperLib/`)

- `PaperLib/Combinatorics/TopologicalIndex/FuzzyGraph.lean` — `SimpleGraph.FuzzyGraph`,
  `fuzzyDegree`, `fuzzySize`, `sum_fuzzyDegree_eq_two_mul_fuzzySize`.
- `PaperLib/Combinatorics/TopologicalIndex/FuzzyOperations.lean` — `averageFuzzyDegree`,
  `IsFuzzyRegular`, `complement`, `disjointUnion`, `fuzzyJoin`, `cartesianProduct`,
  `tensorProduct`, and `composition` with general degree and size formulas.
- `PaperLib/Combinatorics/TopologicalIndex/Sigma.lean` — classical `SimpleGraph.sigmaIndex`.
- `PaperLib/Probability/PopoviciuVariance.lean` — Popoviciu and Bhatia–Davis variance bounds.

### Paper Modules (`Papers/arxiv_2604_13113/`)

- `Papers/arxiv_2604_13113.lean` — root umbrella module re-exporting all six sub-modules.
- `Papers/arxiv_2604_13113/Defs.lean` — `fuzzySigmaIndex`, `edgeSumFuzzySigmaIndex`,
  `weightedFuzzySigmaIndex`, `maxFuzzyDegree`, `minFuzzyDegree`, and variance identities.
- `Papers/arxiv_2604_13113/Families.lean` — `singleEdgeFuzzyGraph`, `generalFuzzyStar`,
  `fuzzyStar`, `fuzzyPath`, and `generalFuzzyPath`, and exact degree/sigma-index evaluations.
- `Papers/arxiv_2604_13113/Operations.lean` — disjoint union (Proposition 2.1), join
  (Proposition 2.2), Cartesian product (Proposition 2.3, Theorem 2.1), tensor product,
  lexicographic composition, and the $K_2[K_3]$ witness (Figure 2).
- `Papers/arxiv_2604_13113/Bounds.lean` — Popoviciu bounds (Proposition 2.4), fuzzy-size upper
  bound (Theorem 2.2), refutation and repair of Theorem 2.3, Bhatia–Davis bound, and lower bound
  (Proposition 2.5).
- `Papers/arxiv_2604_13113/Complement.lean` — complement identities (Theorem 2.4), Cauchy–Schwarz
  bounds (Corollary 2.6), and refutation/repair of Corollary 2.5.
- `Papers/arxiv_2604_13113/Extremal.lean` — minimum/maximum extremal characterizations
  (Theorem 3.1, Theorem 3.2, Corollary 3.3) and worked TikZ examples (Figure 1, Figure 3,
  Figure 4).
