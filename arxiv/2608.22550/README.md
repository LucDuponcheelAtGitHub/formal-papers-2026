# Lattice-Line Coverings of the Integer Plane (`arXiv:2608.22550`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan Snellman, *On the directions occurring in lattice-line coverings of the integer plane* (`arXiv:2608.22550`), proving the main density theorem and all supporting definitions, lemmas, remarks, and worked examples from the compiled paper (`lattice_line_covers_extended.tex`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms or external assumptions.

## Formalization Notes

All theorem and lemma statements in Jan Snellman, *On the directions occurring in lattice-line coverings of the integer plane* (`arXiv:2608.22550`, compiled LaTeX file `lattice_line_covers_extended.tex`) hold unconditionally as stated and are proved in Lean 4 under standard Lean axioms. Two intermediate sentences in the compiled proofs require minor boundary adjustments when formalized in full generality; both are recorded below with compiling Lean witnesses.

### 1. Proof of Lemma `lem:coset` (`lattice_line_covers_extended.tex`, lines 303–304)

- **Compiled passage**: At the start of the proof of `lem:coset`, the prose writes:
  *"Since $\gcd(p, q) = 1$ implies in particular $p, q \ne 0$, congruence modulo $p$ (resp. $q$) is well defined, and $C$ admits the parametrization $C = \{(x_0 + pu, y_0 + qv) : u, v \in \mathbb{Z}\}$."*
- **Note**: Coprimality $\gcd(p, q) = 1$ allows one coordinate to be $0$, namely the horizontal and vertical primitive directions $(p, q) \in \{(\pm 1, 0), (0, \pm 1)\}$.
- **Formal witness**: `Papers.arxiv_2608_22550.coset_gcd_one_q_zero_counterexample` in [`Basic.lean`](Papers/arxiv_2608_22550/Basic.lean) exhibits $d = (1, 0)$ with $\gcd(1, 0) = 1$ and $q = 0$.
- **Resolution**: The statement of `lem:coset` itself writes the congruence conditions modulo $|p|$ and $|q|$, where congruence modulo $0$ is equality ($y = y_0$). The parametrization $x = x_0 + pu$, $y = y_0 + qv$ and the conclusion `coset_union_latticeLines` (`coset_single_level_param`) hold unconditionally for all coprime pairs $(p, q) \in \mathbb{Z}^2$ using `Int.ModEq`.

### 2. Proof of Lemma `lem:splitting-partition` (`lattice_line_covers_extended.tex`, lines 539–544)

- **Compiled passage**: Inside the proof of `lem:splitting-partition`, under the standing hypotheses of `lem:splitting-coset` that $s, t \in \mathbb{Z}$ are nonzero (and noting that the proof of `thm:main` explicitly allows $s, t < 0$), the prose writes:
  *"By the division algorithm, $u = s \lfloor u/s \rfloor + u_0$, $0 \le u_0 < |s|$, for a unique such $u_0$..."*
- **Note**: When $s < 0$, the real floor quotient $\lfloor u / s \rfloor$ can yield a remainder $u_0 = u - s \lfloor u / s \rfloor < 0$ outside $[0, |s|)$.
- **Formal witness**: `Papers.arxiv_2608_22550.splitting_partition_floor_counterexample` in [`Splitting.lean`](Papers/arxiv_2608_22550/Splitting.lean) evaluates $s = -2$, $u = 1$, where $\lfloor 1 / (-2) \rfloor = -1$ and $u - s \lfloor u / s \rfloor = -1 < 0$.
- **Resolution**: Replacing $s \lfloor u / s \rfloor$ by Euclidean division modulo $|s|$ places the remainder $u \bmod |s|$ in $[0, |s|)$ for both positive and negative $s, t$, so `splitting_partition_eq_iUnion` and `splitting_partition_unique` hold unconditionally for all nonzero $s, t \in \mathbb{Z}$.

## Source & Attribution

- **Title**: *On the directions occurring in lattice-line coverings of the integer plane*
- **Author(s)**: Jan Snellman
- **Copyright**: Copyright © 2026 Jan Snellman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.22550 (`arXiv:2608.22550v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, lemma, theorem, remark, and worked example in the compiled text of `lattice_line_covers_extended.tex` is proved under standard Lean axioms inside `namespace Papers.arxiv_2608_22550`:

- **Main results**: `main_theorem` (`thm:main`) constructs a valid covering family `coveringFamily` of lattice lines covering $\mathbb{Z}^2$ with no two lines of distinct direction meeting at a lattice point, whose realized directions are dense in `AddCircle Real.pi` ($\mathbb{R}/\pi\mathbb{Z} \cong \mathbb{RP}^1$). `main_theorem_metric` expresses the same density in the $[0, \pi)$ circle metric $\min(|\alpha - \theta|, \pi - |\alpha - \theta|)$.
- **Formalization notes on proof prose**: Two local proof-step formulations in the compiled paper have minor boundary gaps that do not affect the truth of any lemma or theorem statement; both are documented with compiling counterexamples and repaired proofs in `## Formalization Notes`.
- **Non-theorem content boundary**: The open problem asking whether the theorem generalizes to $\mathbb{Z}^n$ for $n \ge 3$ (*Related work*) is posed as an open question rather than a proved claim, and the exploratory numerical/visual plots (`fig:directions-preview`, `fig:directions`, `fig:discmeasure`, `fig:coveragetime`, `fig:linehittingtime`) are descriptive illustrations outside the proof scope (while their structural mathematical invariants `not_dense_Ico_of_strictMono`, `not_dense_Ico_of_strictAnti`, `stageOf`, and `hitOf` are formalized).

## Module Map

| File | Contents |
|:--- |:--- |
| [`Papers/arxiv_2608_22550.lean`](Papers/arxiv_2608_22550/) | Top-level entry point re-exporting all six submodules |
| [`Defs.lean`](Papers/arxiv_2608_22550/Defs.lean) | `PrimitiveDir`, `SameDirection`, `dirHom`, `dirAngle`, `dist_coe_Ico_pi`, `LatticeLine`, `IsCoveringFamily`, `IsValidCoveringFamily`, `realizedDirections`, `detDir`, `rank2Coset`, `subCoset`, `residueBox` |
| [`Basic.lean`](Papers/arxiv_2608_22550/Basic.lean) | Irrational-slope remarks, lattice-line existence/uniqueness, everywhere-disjoint triviality, single-direction partition, `rigidity_iff`, `coset_union_latticeLines`, and `coset_gcd_one_q_zero_counterexample` |
| [`Splitting.lean`](Papers/arxiv_2608_22550/Splitting.lean) | Unique internal coordinates, `splittingDir`, `splitting_coset_eq`, `splitting_worked_example`, `splitting_partition_eq_iUnion`, `splitting_partition_unique`, and `splitting_partition_floor_counterexample` |
| [`Steering.lean`](Papers/arxiv_2608_22550/Steering.lean) | Legendre short-interval coprimality sieve (`card_coprime_Ico_ge`, `card_coprime_Ico_mul_prime_ge`), 1-Lipschitz slope-to-angle bounds, `steering` / `steering_addCircle`, and tail-density results |
| [`Construction.lean`](Papers/arxiv_2608_22550/Construction.lean) | `CosetState`, computable lexicographic reservation (`resCandidates`, `resIdx`), order-type contrast (`gradedPredecessors_finite`, `lex_infinite_predecessors`), `targetAngle`, `zEnum`, `stateSeq`, `regionSeq`, `claimsSeq`, coverage/disjointness invariants, and `always_reserve_origin_counterexample` |
| [`Main.lean`](Papers/arxiv_2608_22550/Main.lean) | `coveringFamilyOf`, `coveringFamily`, `main_theorem`, `main_theorem_metric`, `nesting_example_fig`, `not_dense_Ico_of_strictMono`, `not_dense_Ico_of_strictAnti`, `stageOf`, `exists_coveringFamily_enum`, and `hitOf` |

## Source-to-Lean Correspondence

| Paper label / item | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| `rem:hypothesis`, `eq:irrational-line` | `irrational_line_inter_singleton`, `irrational_lines_covering_disjoint`, `exists_dense_irrational_slopes` | [`Basic.lean`](Papers/arxiv_2608_22550/Basic.lean) |
| `def:direction`, `eq:phi-def`, `eq:RP-metric` | `PrimitiveDir`, `SameDirection`, `dirHom`, `dirHom_surjective`, `dirAngle`, `dirAngle_eq_iff`, `dist_coe_Ico_pi`, `dense_coe_image_of_dense_Ico` | [`Defs.lean`](Papers/arxiv_2608_22550/Defs.lean) |
| `def:lline`, `eq:lline-def` | `LatticeLine`, `LatticeLine.lineSet_infinite`, `exists_latticeLine_of_two_points`, `latticeLine_unique_of_lineSet_eq`, `latticeLine_unique_of_realLineSet_eq` | [`Defs.lean`](Papers/arxiv_2608_22550/Defs.lean), [`Basic.lean`](Papers/arxiv_2608_22550/Basic.lean) |
| `def:family` | `IsCoveringFamily`, `IsValidCoveringFamily`, `realizedDirections` | [`Defs.lean`](Papers/arxiv_2608_22550/Defs.lean) |
| `lem:everywhere-disjoint-trivial` | `everywhere_disjoint_sameDirection` | [`Basic.lean`](Papers/arxiv_2608_22550/Basic.lean) |
| `ex:single-direction`, `eq:single-direction-partition` | `singleDirectionFamily`, `isValidCoveringFamily_singleDirection`, `realizedDirections_singleDirection`, `singleDirectionFamily_pairwise_disjoint` | [`Basic.lean`](Papers/arxiv_2608_22550/Basic.lean) |
| `thm:main` | `coveringFamilyOf`, `coveringFamily`, `coveringFamily_isValid`, `coveringFamily_realizedDirections_dense`, `main_theorem`, `main_theorem_metric` | [`Main.lean`](Papers/arxiv_2608_22550/Main.lean) |
| `lem:rigidity`, `eq:Delta-def`, `eq:rigidity-conclusion` | `detDir`, `detDir_ne_zero_iff`, `rigidity_iff`, `unimodular_not_both_in_validFamily` | [`Defs.lean`](Papers/arxiv_2608_22550/Defs.lean), [`Basic.lean`](Papers/arxiv_2608_22550/Basic.lean) |
| `lem:coset`, `eq:c0-def`, `eq:coset-conclusion`, `eq:coset-single-level` | `coset_single_level_param`, `coset_union_latticeLines`, `coset_gcd_one_q_zero_counterexample` | [`Basic.lean`](Papers/arxiv_2608_22550/Basic.lean) |
| `def:Rcoset`, `eq:Rcoset-def` | `rank2Coset`, `existsUnique_internalCoords` | [`Defs.lean`](Papers/arxiv_2608_22550/Defs.lean), [`Splitting.lean`](Papers/arxiv_2608_22550/Splitting.lean) |
| `lem:splitting-coset`, `eq:splitting-hyps`, `eq:PQ-def`, `eq:Rsub-def`, `eq:splitting-coset-conclusion` | `subCoset`, `splitting_primitivity`, `splittingDir`, `subCoset_eq_rank2Coset`, `subCoset_subset_rank2Coset`, `splitting_coset_eq` | [`Defs.lean`](Papers/arxiv_2608_22550/Defs.lean), [`Splitting.lean`](Papers/arxiv_2608_22550/Splitting.lean) |
| `ex:splitting-worked` | `splitting_worked_example` | [`Splitting.lean`](Papers/arxiv_2608_22550/Splitting.lean) |
| `lem:splitting-partition`, `eq:splitting-partition-conclusion` | `residueBox`, `subCoset_disjoint_of_ne`, `splitting_partition_eq_iUnion`, `splitting_partition_unique`, `card_residueBox`, `four_le_card_residueBox`, `splitting_partition_floor_counterexample` | [`Defs.lean`](Papers/arxiv_2608_22550/Defs.lean), [`Splitting.lean`](Papers/arxiv_2608_22550/Splitting.lean) |
| `lem:steering`, `eq:steering-sieve` | `card_coprime_Ico_ge`, `card_coprime_Ico_mul_prime_ge`, `abs_arctan_sub_arctan_le`, `dist_dirAngle_coe_le_slope`, `dist_dirAngle_coe_half_pi_le`, `steering_slope_nonneg`, `steering_slope`, `steering_reciprocal_slope`, `steering`, `steering_addCircle` | [`Steering.lean`](Papers/arxiv_2608_22550/Steering.lean) |
| `rem:tail-density` | `tail_dense_of_t1_no_isolated`, `dense_tail_range_addCircle`, `not_dense_tail_isolated_example` | [`Steering.lean`](Papers/arxiv_2608_22550/Steering.lean) |
| Proof of `thm:main`, `eq:main-coverage-invariant`, `eq:main-coverage` | `CosetState`, `baseState`, `targetAngle`, `dense_range_targetAngle`, `zEnum`, `zEnum_surjective`, `stateSeq`, `regionSeq`, `claimsSeq`, `coverage_invariant`, `coverage_eq_univ`, `iInter_regionSeq_eq_empty`, `claims_disjoint`, `n1_strictMono`, `always_reserve_origin_counterexample` | [`Construction.lean`](Papers/arxiv_2608_22550/Construction.lean) |
| `fig:nesting` | `nesting_example_fig`, `nesting_example_fig_witness` | [`Main.lean`](Papers/arxiv_2608_22550/Main.lean) |
| `rem:choices` | `lexLeast`, `resCandidates`, `resIdx`, `gradedPredecessors_finite`, `lex_infinite_predecessors` | [`Construction.lean`](Papers/arxiv_2608_22550/Construction.lean) |
| `rem:order-transverse` | `not_dense_Ico_of_strictMono`, `not_dense_Ico_of_strictAnti` | [`Main.lean`](Papers/arxiv_2608_22550/Main.lean) |
| `stage(u,v)`, `hit(u,v)` | `existsUnique_stageOf`, `stageOf`, `stageOf_spec`, `exists_coveringFamily_enum`, `hitOf`, `hitOf_mem`, `hitOf_min`, `hitOf_spec` | [`Main.lean`](Papers/arxiv_2608_22550/Main.lean) |

## Related formalizations

- **jansn19/lattice-line-covers (Lean 4 formalization by Jan Snellman)** ([https://gitlab.liu.se/jansn19/lattice-line-covers](https://gitlab.liu.se/jansn19/lattice-line-covers)) — Author's original Lean 4 / Mathlib formalization accompanying arXiv:2608.22550 (LiTH-MAT-R 2026:02, 2026; also bundled in the arXiv anc/ directory); this Lean 4 package is an independent AI-generated formalization from the paper.
