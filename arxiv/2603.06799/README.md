# On Ramsey Numbers of Steiner Systems (`arXiv:2603.06799v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"On Ramsey numbers of Steiner systems"* by Ayush Basu, Daniel Dobak,
Vojtěch Rödl, and Marcelo Sales (`arXiv:2603.06799v1`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three local statement discrepancies in Subsection 3.1 of
`ramsey_steiner.tex` (`arXiv:2603.06799v1`), along with the
corresponding Lean counterexamples and amended statements proved under standard Lean axioms,
followed by routine formalization notes.

---

### Note

#### 1. Linear term in the hypergeometric upper-tail Bernstein bound (`ramsey_steiner.tex`, lines 3040–3046, Theorem 3.3)

- **Compiled source statement**: For $X \sim \mathrm{HG}(N, K, n)$ with mean $\mu = nK/N$, Theorem
  3.3 (citing Janson, Łuczak, and Ruciński, *Random Graphs*, 2000; note
  also the unused clause *"for $\delta \in (0, 1)$"* on line 3041) states on line 3043 that
  $$\mathbb{P}(X > \mu + s) \le \exp\left(-\frac{s^2}{2\mu + s/3}\right), \quad s \ge 0.$$
- **Note**: In the Bernstein-type upper-tail inequality for binomial and hypergeometric
  random variables (e.g., Janson, Łuczak, and Ruciński 2000, Theorem 2.10), the denominator of the
  exponent is $2\mu + 2s/3$ rather than $2\mu + s/3$. With $s/3$ in place of $2s/3$, the stated
  bound decays as $\exp(-3s)$ rather than $O((e\mu/s)^s)$ in the sparse/Poisson regime and can fall
  strictly below the actual upper-tail probability. For instance, at $N = 10^8$, $K = 20000$,
  $n = 10000$ ($\mu = 2$), and $s = 159/10$, we have $\mathbb{P}(X > \mu + s) \ge \mathbb{P}(X = 18)
  > \exp\bigl(-\frac{s^2}{2\mu + s/3}\bigr)$.
- **Lean counterexample**: `Papers.arxiv_2603_06799.counterexample_thm_chernoff_literal_upper`
  and `Papers.arxiv_2603_06799.counterexample_thm_chernoff_literal_upper_explicit` in
  `Papers/arxiv-2603.06799/AuxiliaryBlowup.lean`, evaluated directly on
  `TauCeti.Probability.hypergeometricMeasure`.
- **Formalized statement**: `Papers.arxiv_2603_06799.thm_chernoff_upper` (and weak-inequality form
  `thm_chernoff_upper_ge`) in `Papers/arxiv-2603.06799/AuxiliaryBlowup.lean` proves
  $$\mathbb{P}(X > \mu + s) \le \exp\left(-\frac{s^2}{2\mu + 2s/3}\right)$$
  for all $K \le N$, $n \le N$, and $s \ge 0$, which suffices for every upper-tail application in
  Lemma 3.4 (`RandomExposure.lean` and `RandomExposureRounds.lean`).

#### 2. Exponent $k - 1$ vs. $k$ in the displayed vertex and edge counts of $R$ (`ramsey_steiner.tex`, lines 3050, 3064, and 3195, Subsection 3.1)

- **Compiled source statement**: For $k, n \ge 3$ and $I \in [n]^{(k-1)}$ with $1 \in I$, lines
  3053–3063 partition $V(R) = \bigcup_{J \in \Omega_I} V_J \cup \bigcup_{i=1}^n V_i$ with
  $|V_i| = m = n^{k+3}$ for $1 \le i \le n$ and $|V_J| = m^{k-1}$ for $J \in \Omega_I$ (identifying
  $V_J$ with $\prod_{j \in J} V_j$, where $|J| = k - 1$), and define one hyperedge
  $\{v_j\}_{j \in J} \cup \{v_z\}$ for each $J \in \Omega_I$ and $z \in \prod_{j \in J} V_j$.
  The vertex-count display (line 3050) writes $N := mn + m^k\bigl(\binom{n-1}{k-1} + 1\bigr)$, line
  3064 writes $e(R) = m^k\bigl(\binom{n-1}{k-1} + 1\bigr)$, and line 3195 substitutes $|V_I| = m^k$
  in the denominator of $\mathbb{E}(|\psi(\tilde{Z}) \cap X_I^3| \mid \mathcal{E}_1, \mathcal{E}_2)$.
- **Note**: Since $|\Omega_I| = \binom{n-1}{k-1} + 1$ (as $1 \in I$) and each $J \in \Omega_I$
  has $|J| = k - 1$, each part $V_J \simeq \prod_{j \in J} V_j$ has cardinality $m^{k-1}$ rather
  than $m^k$. Summing over the disjoint parts gives exact vertex count
  $$v(R) = mn + m^{k-1}\left(\binom{n-1}{k-1} + 1\right)$$
  and exact hyperedge count $e(R) = m^{k-1}\bigl(\binom{n-1}{k-1} + 1\bigr)$, both strictly smaller
  than the $m^k$ expressions for all $k, n \ge 3$ (and making the Round 3 conditional expectation
  on line 3195 larger by a factor of $m$).
- **Lean counterexample**: `Papers.arxiv_2603_06799.counterexample_aux_exponent_mismatch` and
  `Papers.arxiv_2603_06799.card_auxVertex_and_edges_lt_auxPaperN` in
  `Papers/arxiv-2603.06799/AuxiliaryBlowup.lean`.
- **Formalized statement**: `Papers.arxiv_2603_06799.auxN`, `card_auxVertex`, and
  `card_edges_auxHypergraph` in `Papers/arxiv-2603.06799/AuxiliaryBlowup.lean` use the exact
  exponent $k - 1$, preserving the polynomial vertex bound $v(H) \le n^C$ in Theorem 3.2
  (`thm_winkler`).

#### 3. Quantifier in the prose definition of a "good" bijection (`ramsey_steiner.tex`, line 3071, Subsection 3.1 / Lemma 3.4)

- **Compiled source statement**: Line 3071 defines a bijection $\psi : V(R) \to [N]$ to be *good*
  if $(R, <_\psi)$ contains an ordered copy of $(G, <)$ *"for every $(G, <) \in
  \mathcal{G}_I^{(k)}(n)$"*, and *bad* otherwise, and Lemma 3.4 (lines
  3073–3078) states that a uniformly random bijection $\psi$ satisfies
  $\mathbb{P}(\psi\text{ is bad}) = \exp(-\Omega(n^2))$.
- **Note**: Both the preceding sentence on line 3069 (*"an ordered copy of an element of
  $\mathcal{G}_I^{(k)}(n)$"*), the proof conclusion on line 3216 (*"Recall that a bijection $\psi$
  is bad if $(R, <_\psi)$ does not contain a member of $\mathcal{G}_I^{(k)}(n)$"*), and the
  application to $H \to_{\mathrm{ord}} \mathcal{G}_I^{(k)}(n)$ on lines 3254–3257 use the
  existential quantifier $\exists (G, <) \in \mathcal{G}_I^{(k)}(n)$. Under the universal
  quantifier $\forall (G, <) \in \mathcal{G}_I^{(k)}(n)$, permuting the linear order among the
  $q = \binom{n-1}{k-1}$ auxiliary vertices $\{x_J : J \in \{2, \ldots, n\}^{(k-1)}\}$ produces $q!$
  distinct members of $\mathcal{G}_I^{(k)}(n)$; since $R$ is a $(k, k-1)$-system, any embedding of
  such a member into $(R, <_\psi)$ is uniquely determined by the images of the $n$ base vertices
  $x_1, \ldots, x_n \in V(R)$, allowing at most $v(R)^n$ relative orderings in a single $<_\psi$.
  At $k = 3$, $n = 50$, and $I = \{1, 2\}$, $q = \binom{49}{2} = 1176$ and $v(R)^{50} < 1176!$, so
  no bijection satisfies the universal condition.
- **Lean counterexample**: `Papers.arxiv_2603_06799.counterexample_forall_good_bijection` in
  `Papers/arxiv-2603.06799/AuxiliaryBlowup.lean`.
- **Formalized statement**: `Papers.arxiv_2603_06799.IsGoodBijection` in
  `Papers/arxiv-2603.06799/AuxiliaryBlowup.lean` defines $\psi$ to be good when $(R, <_\psi)$
  embeds *some* member $G \in \mathcal{G}_I^{(k)}(n)$, and `lem_random` / `lem_random_uniformOn` in
  `Papers/arxiv-2603.06799/RandomBijections.lean` prove the $\exp(-c_0 n^2)$ bound for bad
  bijections.

---

### Formalization Notes (Routine Clarifications)

- **Line-size padding and cross-references in Subsection 3.2 (`ramsey_steiner.tex`, lines 3224,
  3233–3258)**: A projective plane $\mathcal{L}_p$ of prime order $p$ is a $(p + 1)$-uniform
  Steiner $(p + 1, 2)$-system whose lines have $p + 1$ points (lines 3233–3236); in line 3241, $R$
  is padded with isolated vertices to match the line size (written $[p]$ rather than $[p + 1]$, and
  lines 3224, 3254, and 3258 write a cross-reference to Theorem 3.2 when referring back to Lemma 3.4 / Remark
  3.5). In `RandomOrderings.lean`, `paddedAuxHypergraph` pads $R$ to `Fin (p + 1)` so each line
  $L \in \mathcal{L}_p$ of size $p + 1$ carries a uniform random bijection onto `Fin (p + 1)`.
- **Vertex padding in Section 4 (`ramsey_steiner.tex`, lines 3275–3288)**: Setting
  $n = \lfloor h^{1/C} \rfloor$ produces a $(k, k-1)$-system $H_0$ on $n^C \le h$ vertices from
  Theorem 3.2; `thm_main` in `MainTheorem.lean` embeds $H_0$ into `Fin h` via `Fin.castLEOrderEmb`
  (adding $h - n^C$ isolated vertices, which preserves both `IsPartialSteinerSystem (k - 1)` and
  `OrdArrows`) and sets $c_k = b_k / (2C)$ to absorb the integer floor.
- **Index $J \ne I$ in Definition 3.1 (`ramsey_steiner.tex`, lines 3018–3023)**: In
  Definition 3.1, the strict ordering $x_I < x_J < x_1 < \cdots < x_n$ applies to
  $J \in \Omega_I \setminus \{I\}$ (`GFamily` in `Defs.lean`), matching the vertex count
  $v(G) = n + \binom{n-1}{k-1} + 1$ on line 3023 and the inclusion
  $\mathcal{G}_I^{(k)}(n) \subseteq \mathcal{F}_I^{(k)}(n)$ with $x_0 = x_I$.

## Source & Attribution

- **Title**: *On Ramsey numbers of Steiner systems* (arXiv metadata title: *On Ramsey number of Steiner systems*)
- **Author(s)**: Ayush Basu, Daniel Dobak, Vojtěch Rödl, Marcelo Sales
- **Copyright**: Copyright © 2026 Ayush Basu, Daniel Dobak, Vojtěch Rödl, Marcelo Sales (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.06799 (`arXiv:2603.06799v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, constructions, claims, lemmas, propositions, remarks, and theorems from Sections
1–4 of `arXiv:2603.06799v1` are proved in Lean 4 inside `namespace Papers.arxiv_2603_06799`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external megatheorem
axioms or unproved hypotheses are assumed. In Section 5 (*Concluding remarks*), the two open
problems posed by the authors are formalized as `Prop` predicates (`PartialSteinerTowerProblem` and
`LargeGirthLinearThreeRamseyProblem`), and their resolved $\ell = k - 1$ and $g = 3$ base cases are
proved under standard Lean axioms (`partialSteinerTowerProblem_sub_one` and
`exists_girth_three_linear_three_double_exp_ramsey`).

### Canonical Shared Carriers Reused

- **Uniform hypergraphs, linearity, codegree, and Berge girth**: `TauCeti.UniformHypergraph`,
  `UniformHypergraph.IsLinear`, `UniformHypergraph.codegree`, `UniformHypergraph.toHypergraph`, and
  `Hypergraph.egirth`.
- **Hypergraph and graph Ramsey theory**: `Finset.IsUniformMono`, `Finset.IsHypergraphRamsey`,
  `Finset.tower`, and `SimpleGraph.cliqueRamsey` (including the Erdős exponential diagonal Ramsey
  lower bound `SimpleGraph.two_pow_div_two_lt_cliqueRamsey`).
- **Probability and hypergeometric concentration**: `TauCeti.Probability.hypergeometricMeasure`,
  Bernstein/Chernoff tail bounds for hypergeometric sampling without replacement, and
  `ProbabilityTheory.uniformOn`.
- **Prime gaps and projective planes**: Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`)
  and Singer cyclic difference sets (`Finset.IsDifferenceSet`,
  `Finset.exists_isDifferenceSet_planar_of_isPrimePow`) on `ZMod (p ^ 2 + p + 1)`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction & Theorem 1.1) | `Defs.lean`, `MainTheorem.lean` | `towerReal`, `IsPartialSteinerSystem`, `Arrows`, `ramseyNumber`, `thm_main`, `exists_linear_three_hypergraph_double_exp_ramsey` |
| Section 2 (Families $\mathcal{F}_I^{(k)}(n)$, $\mathrm{rev}\,\mathcal{F}_I^{(k)}(n)$, $\mathcal{F}_I^*(n,k)$ & Theorem 2.3) | `Defs.lean`, `SteppingUp.lean` | `OrderedHypergraph`, `FFamily`, `revFFamily`, `FStar`, `ArrowsOrd`, `exists_four_coloring_avoiding_FFamily_and_revFFamily`, `thm_steppingUp` |
| Subsection 2.1 (Binary trees, combs, splits, Remark 2.6 & coloring rules) | `BinaryTreeCombs.lean` | `TreeVertex`, `gca`, `delta`, `IsLeftComb`, `IsRightComb`, `projFinSet`, `IsSplit`, `IsBalancedSplit`, `shape_classification_of_card_eq`, `chi3`, `chi4`, `projFinSet_map_revPerm` |
| Subsection 2.2.1 (Left & right comb projections, Propositions 2.7–2.8) | `Projections.lean` | `prop_leftComb_chi3`, `prop_leftComb_chi4`, `prop_rightProjection_with_proj`, `prop_rightProjection` |
| Subsection 2.2.2 ($k = 3$ base case, separated sets, Proposition 2.11, Fact 2.12 & Claims) | `Projections.lean`, `SeparatedSets.lean`, `SteppingUpCases.lean`, `SteppingUp.lean` | `prop_baseCase`, `IsSeparatedSet`, `exists_isSeparatedSet`, `fact_bigFact`, `claim_caseI1_proj`, `claim_caseI2_proj_separated`, `claim_caseI3_proj`, `claim_caseII12_clique`, `prop_inductionStep`, `steppingUp_inductive_star` |
| Section 3 & Subsection 3.1 (Family $\mathcal{G}_I^{(k)}(n)$, Chernoff bounds, auxiliary blow-up $R$, Lemma 3.4 & Remark 3.5) | `Defs.lean`, `AuxiliaryBlowup.lean`, `RandomExposure.lean`, `RandomExposureRounds.lean`, `RandomBijections.lean` | `GFamily`, `revGFamily`, `thm_chernoff_upper`, `thm_chernoff_lower`, `auxHypergraph`, `isPartialSteinerSystem_auxHypergraph`, `IsGoodBijection`, `lem_random`, `lem_random_uniformOn`, `rem_random_rev`, `rem_random_inj`, `rem_random_rev_inj` |
| Subsection 3.2 (Projective-plane superposition & Theorem 3.2) | `RandomOrderings.lean` | `projPlaneHypergraph`, `superposedHypergraph`, `isPartialSteinerSystem_superposedHypergraph`, `exists_superposedHypergraph_ordArrows`, `thm_winkler`, `thm_winkler_univ` |
| Section 4 (Proof of Theorem 1.1) | `MainTheorem.lean` | `thm_main`, `exists_partialSteinerSystem_ramsey_ge_tower`, `exists_nondegenerate_partialSteinerSystem_witness` |
| Section 5 (Concluding remarks & open problems) | `MainTheorem.lean` | `PartialSteinerTowerProblem`, `partialSteinerTowerProblem_sub_one`, `LargeGirthLinearThreeRamseyProblem`, `isLinear_of_three_le_egirth`, `exists_girth_three_linear_three_double_exp_ramsey` |
