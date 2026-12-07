# Symmetric Powers of Matroids (`arXiv:2607.06228`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The formalization of Bill Jackson and Shin-ichi Tanigawa, *Symmetric Powers of Matroids* (`arXiv:2607.06228`, `main.tex`), records the following typographical discrepancy in a compiled source statement:

1. **Conjecture 1.1 (`main.tex:240–247`)**:
   - **Compiled source statement**: States that for a $k$-th symmetric quasi-power $N$ of $M$, $\operatorname{rank} N = \binom{\operatorname{rank} M + 1}{k}$ if and only if $F \cdot \operatorname{Sym}_{k-1}(V)$ is a flat of $N_k$ for every flat $F$ of $M$.
   - **Note**: The binomial coefficient in the SP-rank Property (`main.tex:212`, `main.tex:498`) is $\binom{\operatorname{rank} M + k - 1}{k}$ rather than $\binom{\operatorname{rank} M + 1}{k}$ (and the closing clause writes $N_k$ instead of $N$). While $\binom{\operatorname{rank} M + 1}{k}$ agrees with $\binom{\operatorname{rank} M + k - 1}{k}$ when $k = 2$, it differs for $k \ge 3$ even on small free matroids.
   - **Lean counterexample**: `Papers.arxiv_2607_06228.not_masonRankConjectureLiteral` in `Papers/arxiv_2607_06228/MainResults.lean` constructs an explicit finite counterexample satisfying all standing and local assumptions: $k = 3$, $V = \mathrm{ULift}(\mathrm{Fin}\ 2)$, $M = \mathrm{freeOn}(\mathrm{univ})$, and $N = \mathrm{freeOn}(\mathrm{univ})$ on $\mathrm{Sym}_3(V)$. Here $N$ is a 3rd symmetric quasi-power of $M$ satisfying the Flat Property, yet $\operatorname{rank} N = 4 \neq 1 = \binom{2 + 1}{3}$.
   - **Amended formalization**: `Papers.arxiv_2607_06228.MasonRankConjecture` replaces $\binom{\operatorname{rank} M + 1}{k}$ with `SPRankProp N M` ($\binom{\operatorname{rank} M + k - 1}{k}$), which is proved for $k = 2$ (`masonRankConjecture_two`) and for non-free uniform matroids at $k = 3$ (`masonRankConjecture_three_uniform`), and refuted for $k = 3$ in general (`not_masonRankConjecture`, via `thm_k_part_b`).

## Source & Attribution

- **Title**: *Symmetric Powers of Matroids*
- **Author(s)**: Bill Jackson, Shin-ichi Tanigawa
- **Copyright**: Copyright © 2026 Bill Jackson, Shin-ichi Tanigawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.06228 (`arXiv:2607.06228v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled sections, definitions, lemmas, propositions, claims, theorems, conjectures, and open questions of `main.tex` (`arXiv:2607.06228`). All results are proved in Lean 4 inside `namespace Papers.arxiv_2607_06228` strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

Definitions and theorem statements use canonical shared carriers for matroids (`Matroid`), unordered $k$-words (`Sym V k`), multigraphs (`Graph`), weak/strong matroid orders, transversal matroids, `(k, l)`-count sparsity matroids, matroid unions, and generic-entry matrices over rational-function fields.

## Module Organization

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2607_06228`](Papers/arxiv_2607_06228/) | Root export module re-exporting all 10 submodules |
| [`Words`](Papers/arxiv_2607_06228/Words.lean) | Unordered $k$-words `Sym V k`, concatenation, slices/lifts/links, supports, off-diagonal pairs, and `binomDiff` identities |
| [`WordPartitions`](Papers/arxiv_2607_06228/WordPartitions.lean) | Lexicographic word and equal-cardinality subset orders, and $B$-first linear orders on `V` |
| [`Properties`](Papers/arxiv_2607_06228/Properties.lean) | Primal and dual symmetric-power/rigidity properties, `ExtP.coningP`, matroid duality equivalences, implication chains, Propositions 1.2–1.3, and free/loopy witnesses |
| [`IncidenceAndBicircular`](Papers/arxiv_2607_06228/IncidenceAndBicircular.lean) | Looped complete multigraph, `(1, 0)`-bicircular matroid, $k$-th bipartite incidence matroid, and Theorem 2.13 |
| [`CanonicalSubsets`](Papers/arxiv_2607_06228/CanonicalSubsets.lean) | Canonical subsets, `WCBP`, construction trees, `CBP`, $0$-extension reachability, and lex-minimum base lemmas (Lemmas 5.1–5.6) |
| [`CanonicalImplications`](Papers/arxiv_2607_06228/CanonicalImplications.lean) | Bicircular `WCBP`/`CBP` examples, Lemmas 5.7–5.11, Claims 5.12–5.13, and Lemma 5.14 |
| [`DualAndMainPositive`](Papers/arxiv_2607_06228/DualAndMainPositive.lean) | Dual main theorems (Theorems 2.8–2.12), spanning lemmas (Lemmas 6.1–6.2), Theorem 6.3, and primal positive results |
| [`RigidityConnection`](Papers/arxiv_2607_06228/RigidityConnection.lean) | Abstract $d$- and $M$-rigidity matroids, Lemmas 3.1–3.2, 6-point non-generic circuit construction (Claim 3.4), and Theorem 3.3 |
| [`Counterexamples`](Papers/arxiv_2607_06228/Counterexamples.lean) | Rank-zero counterexample for $k \ge 3$ (Theorem 4.1), Edmonds matrix representation (Proposition 4.2), and $k = 4$ augmented incidence counterexample for $U_n^1$ (Theorem 4.3, Claims 4.4–4.5) |
| [`MainResults`](Papers/arxiv_2607_06228/MainResults.lean) | Combined primal main theorems (`thm_2_weak`, `thm_k`, `thm_mason_k_3`), Mason's Rank Conjecture (Conjecture 1.1), and Mason's Maximality Question |

## Source Correspondence

| Source label / section | Lean declarations | Module |
|:--- |:--- |:--- |
| Section 1.1, Conjecture 1.1 | `MasonRankConjectureLiteral`, `not_masonRankConjectureLiteral`, `MasonRankConjecture`, `masonRankConjecture_two`, `masonRankConjecture_three_uniform`, `not_masonRankConjecture` | `MainResults` |
| Section 1.2, Propositions 1.2 and 1.3 | `propWeak_tfae`, `propStrong_tfae` (with canonical weak/strong order duality) | `Properties` |
| Sections 2.1–2.2, Equation (1) | `SymQPower`, `IsSymPower`, `Multilinearity`, `CircuitMultilinearity`, `StrongOrderMultilinearity`, `WeakOrderMultilinearity`, `FlatProp`, `ClosureProp`, `StrongSPRankProp`, `SPRankProp` | `Properties` |
| Section 2.3, Theorem 2.1 | `thm_2` | `DualAndMainPositive` |
| Section 2.3, Theorem 2.2 | `thm_2_weak_part_a`, `thm_2_weak_part_b`, `thm_2_weak` | `DualAndMainPositive`, `MainResults` |
| Section 2.3, Theorem 2.3 | `thm_k_part_a`, `thm_k_part_b`, `thm_k` | `DualAndMainPositive`, `MainResults` |
| Section 2.3, Theorem 2.4 | `thm_k_weak` | `DualAndMainPositive` |
| Section 2.3, Theorem 2.5 | `thm_mason_k_3_part_a`, `thm_mason_k_3_part_b`, `thm_mason_k_3` | `DualAndMainPositive`, `MainResults` |
| Section 2.4, Lemmas 2.6 and 2.7 | `ExtP.coningP`, duality equivalences for all 8 table rows | `Properties` |
| Section 2.4, Theorems 2.8–2.12 | `thm_dual_2`, `thm_dual_2_weak`, `thm_dual_k`, `thm_dual_k_weak`, `thm_dual_mason_k_3` | `DualAndMainPositive` |
| Section 2.5, Theorem 2.13 | `bicircularMatroid`, `incidenceMatroid`, `incidenceMatroid_dualSymQPower`, `incidenceMatroid_dual_isSymPower` | `IncidenceAndBicircular` |
| Section 3, Lemmas 3.1–3.2, Theorem 3.3, Claim 3.4 | `IsAbstractDRigidityMatroid`, `IsAbstractMRigidityMatroid`, `isAbstractDRigidityMatroid_iff_mRigidity`, `lem_power_rigidity`, `hatMatroid`, `lem_weak_construction`, `exampleCircuitAxiomClaim`, `thm_example` | `RigidityConnection` |
| Section 4, Theorem 4.1, Proposition 4.2, Theorem 4.3, Claims 4.4–4.5 | `rankZeroCounterexampleMatroid`, `thm_rank_zero`, `rowMatroid`, `prop_edmonds`, `augmentedIncidenceMatroid`, `incidenceMatroid_cycP`, `claim_counter1`, `claim_counter2`, `thm_counterexample` | `Counterexamples` |
| Section 5, Lemmas 5.1–5.14 and Claims 5.12–5.13 | `IsCanonicalSubset`, `ConstructionTree`, `WCBP`, `CBP`, `ZeroExtReachable`, `WCBP.cycP`, `CBP.zeroExtP`, `isBase_of_isSpanning_of_rrp_zeroExtP`, `CBP.of_rrp_zeroExtP_coningP`, `ExtP.dualMultilinearity_of_rrp` | `CanonicalSubsets`, `CanonicalImplications` |
| Section 6, Lemmas 6.1–6.2, Theorem 6.3 | `mason_k_eq_two_spanning`, `cycP_three_spanning`, `thm_abstract_rigidity_k_3` | `DualAndMainPositive` |
| Section 7.2, Mason's Maximality Question | `MasonMaximalityQuestion`, `masonMaximalityQuestion_iff_unique_maximal`, `isSymPower_freeOn_unique` | `MainResults` |
