# Ramsey Theory of Low-Degree Semialgebraic Relations (`arXiv:2602.18316v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Azem Adibelli and István Tomon, *Ramsey theory of low-degree
semialgebraic relations* (`arXiv:2602.18316v1`, `semialgebraic.tex`).

All definitions, lemmas, claims, theorems, geometric benchmarks, and discrepancy counterexamples
are formalized inside `namespace Papers.arxiv_2602_18316` under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems,
and zero conjecture axioms.

## Module Map

- `Papers/arxiv_2602_18316.lean`: umbrella export re-exporting all nine submodules.
- `Papers/arxiv_2602_18316/Defs.lean`: `towerNat` (`Nat.iterExpTwo`), ordered `k`-tuples
  `Fin k ↪o A`, `TauCeti.UniformHypergraph` homogeneity, semialgebraic hypergraphs of complexity
  `(d, D, m)`, `D`-dependent tuple functions, quasi-algebraic hypergraphs of complexity `(D, m)`,
  geometric examples (`monotoneSeqGraph`, `cupHypergraph`), and `r < D` counterexamples.
- `Papers/arxiv_2602_18316/TupleFunctions.lean`: `IndepOfCoord`, `TupleEquiv`, `hypercubicEval`,
  `partialEval`, Properties (1)–(8), and Lemma 5.1 (`exists_hypercubicEval_eq_boxTupleSum`).
- `Papers/arxiv_2602_18316/ExponentialSeq.lean`: `SeqType`, `TripleColor`, `IsExponentialSeq`,
  `IsWeaklyExponentialSeq`, `IsShiftedExponentialSeq`, `TripleHasType`, `PairHasColor`, repaired
  Lemma 2.1 (`isShiftedExponentialSeq_of_forall_tripleHasType`) with `Fin 2`/`Fin 3`
  counterexamples, `IsExpSeparated`, and simultaneous shifted-exponential subsequence extraction.
- `Papers/arxiv_2602_18316/ExtremalCombinatorics.lean`: quantitative hypergraph/ordered Ramsey
  bounds (Theorem 2.2), rainbow subhypergraph extraction (Lemma 2.3), and ordered-tuple
  multiplicative conflict-free extraction.
- `Papers/arxiv_2602_18316/ExpSepStep.lean`: `midTupleEmb`, `(k, m)`-property (`HasKMProperty`),
  and the single-step diagonal partial-evaluation regularization (`exists_stageA_step`).
- `Papers/arxiv_2602_18316/ExpSepTuples.lean`: Stage A/B/C simultaneous exponential separation for
  `D`-tuple functions (`expSepTowerHeight`, Lemma 5.2, Claim 5.3, Lemma 4.2, Lemma 4.1).
- `Papers/arxiv_2602_18316/DominantSign.lean`: `LeqTuple r D`, Claim 5.6
  (`exists_card_bound_color_zero_paper`), and dominant-term constant-sign homogeneity extraction
  (`exists_isHomogeneous_of_expSeparated_decomp`).
- `Papers/arxiv_2602_18316/SemilinearRamsey.lean`: `D = 1` single-exponential Ramsey bounds
  `N ≤ 2 ^ (n ^ C)` for `(1, m)` quasi-algebraic and `(d, 1, m)` semilinear hypergraphs.
- `Papers/arxiv_2602_18316/MainTheorem.lean`: Theorem 4.3 (`(d, 2, 1)`, `towerNat 12`), downward
  `TupleEquiv` telescope, Theorem 5.5 (quasi-algebraic `(D, m)`), Theorem 1.1 (`\label{thm:main}`,
  `towerNat (3 * D ^ 3)`), and geometric benchmarks on `cupHypergraph` and `monotoneSeqGraph`.
- `Papers/arxiv_2602_18316/formalization.yaml`: `v0.4` package metadata manifest.

## Statement Fidelity Map

In `semialgebraic.tex`, `lemma` and `claim` share the `[section]`
counter of `theorem`, so the compiled Section 5 statements are numbered `Lemma 5.1`, `Lemma 5.2`,
`Claim 5.3`, `Claim 5.4`, `Theorem 5.5`, `Claim 5.6`.

| TeX Item | TeX Location | Informal Statement | Lean Declaration(s) | Module | Canonical Carrier & Binders | Status |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Theorem 1.1 | `semialgebraic.tex:85–88, 635` | `r`-uniform `(d,D,m)` semialgebraic hypergraph on `N ≫ d,D,m,r` vertices has homogeneous set of size `n` with `N ≤ tw_{3D^3}(n)` | `exists_isHomogeneous_semialgebraic`, `exists_isHomogeneous_card_eq_semialgebraic`, `exists_isHomogeneous_semialgebraic_large`, `exists_isHomogeneous_card_eq_semialgebraic_large` | `MainTheorem.lean` | `TauCeti.UniformHypergraph r W`, `EuclideanSpace ℝ (Fin d)`, `Nat.iterExpTwo`; uniform in `d` across all `D : ℕ` | Proved (standard Lean axioms) |
| Geometric examples `G_mon`, `H_cup` | `semialgebraic.tex:74–76` | `G_mon` has complexity `(1,1,1)` and `H_cup` has complexity `(2,2,1)` | `monotoneSeqGraph`, `isSemialgebraicOfComplexity_monotoneSeqGraph`, `cupHypergraph`, `isSemialgebraicOfComplexity_cupHypergraph`, `exists_isHomogeneous_cupHypergraph`, `exists_isHomogeneous_cupHypergraph_large`, `exists_isHomogeneous_monotoneSeqGraph_large`, `exists_cupHypergraph_not_isHomogeneous_fin4`, `exists_monotoneSeqGraph_not_isHomogeneous_fin3` | `Defs.lean`, `MainTheorem.lean` | `TauCeti.UniformHypergraph`, `EuclideanSpace ℝ (Fin 1/2)` | Proved (standard Lean axioms) |
| Definition 1 | `semialgebraic.tex:112–116` | Semialgebraic hypergraph of description complexity `(d, D, m)` | `evalTuplePoly`, `semialgebraicHypergraph`, `IsSemialgebraicOfComplexity` | `Defs.lean` | `MvPolynomial (Fin r × Fin d) ℝ`, `EuclideanSpace ℝ (Fin d)`, `TauCeti.UniformHypergraph r W` | Formalized |
| Definition 2 | `semialgebraic.tex:124–137` | Exponential, weakly-exponential, shifted-exponential sequences (`T1`–`T4`) | `SeqType`, `IsExponentialSeq`, `IsWeaklyExponentialSeq`, `IsShiftedExponentialSeq` | `ExponentialSeq.lean` | Finite `[LinearOrder A]` | Formalized |
| Definition 3 | `semialgebraic.tex:141–150` | Ordered triple types `T0`, `T1`, `T2`, `T3`, `T4` | `TripleColor`, `TripleHasType`, `tripleType` | `ExponentialSeq.lean` | Ordered triple `(a, b, c : ℝ)` | Formalized |
| Lemma 2.1 | `semialgebraic.tex:155–163` | Monochromatic non-`T0` triples yield shifted-exponential sequence | `isShiftedExponentialSeq_of_forall_tripleHasType`, `not_isShiftedExponentialSeq_T2_zero_two_three`, `not_isShiftedExponentialSeq_T1_one_zero` | `ExponentialSeq.lean` | `[Fintype A] [LinearOrder A]` with `Fintype.card A ≠ 2`, target `τ.fromTriple` | Repaired + counterexamples (`## Formalization Notes`) |
| Definition 4 | `semialgebraic.tex:167–171` | Same sign and exponential separation on `B` | `HasSameSign`, `IsExpSeparated` | `ExponentialSeq.lean` | `g : B → ℝ` on arbitrary `[LinearOrder B]` | Formalized |
| Theorem 2.2 | `semialgebraic.tex:179–181` | Quantitative Erdős–Rado hypergraph & ordered Ramsey tower bound `tw_r(O_s(n))` | `exists_hypergraphRamsey_le_towerNat`, `exists_orderedRamsey_le_towerNat`, `exists_isHomogeneous_le_towerNat` | `ExtremalCombinatorics.lean` | `Finset V` edge coloring, `Fin r ↪o A`, `towerNat` | Proved (standard Lean axioms) |
| Lemma 2.3 | `semialgebraic.tex:185–201` | Babai-type anti-Ramsey rainbow subset extraction with `|S| = Ω_{r,s,q}(|V|^{1/(2r-1)})` | `exists_rainbow_subhypergraph`, `exists_multiplicative_separated_subset_of_coord_bound` | `ExtremalCombinatorics.lean` | `Finset V` coloring with `1`-coord conflict bound | Proved (standard Lean axioms) |
| Lemma 4.1 | `semialgebraic.tex:240–293` | Single `2`-tuple function `φ ∼ σ` exponentially separated on `S` (`tw_8(O(n^3))`) | `exists_pair_tupleEquiv_isExpSeparated` | `ExpSepTuples.lean` | `Fin 2 ↪o Fin N`, `TupleEquiv`, `IsExpSeparated` | Proved (standard Lean axioms) |
| Lemma 4.2 | `semialgebraic.tex:297–299` | Simultaneous `2`-tuple functions `φ_1,…,φ_s` exponentially separated (`tw_8(O_s(n^3))`) | `exists_simultaneous_pair_tupleEquiv_isExpSeparated` | `ExpSepTuples.lean` | `Fin s → (Fin 2 ↪o A) → ℝ` | Proved (standard Lean axioms) |
| Theorem 4.3 | `semialgebraic.tex:303–328` | `(d, 2, 1)` semialgebraic Ramsey bound `N ≤ tw_{12}(O_r(n))` | `exists_isHomogeneous_semialgebraic_two_one`, `exists_isHomogeneous_card_eq_semialgebraic_two_one` | `MainTheorem.lean` | `IsSemialgebraicOfComplexity d 2 1 H` | Proved (standard Lean axioms) |
| Tuple functions & Properties (1)–(8) | `semialgebraic.tex:336–354, 383–392` | `ϕ ∼ ϕ'`, `ψ_ϕ`, `ψ_ϕ^{(k)}`, coordinate independence | `IndepOfCoord`, `TupleEquiv`, `hypercubicEval`, `partialEval`, Properties (1)–(8) | `TupleFunctions.lean` | `Fin D ↪o A`, `Fin (2 * D) ↪o A` | Proved (standard Lean axioms) |
| Lemma 5.1 | `semialgebraic.tex:357–381` | Box-sum representation of `hypercubicEval` via `Fin 2^D` subtuples | `boxTuples`, `boxTupleSum`, `exists_hypercubicEval_eq_boxTupleSum` | `TupleFunctions.lean` | `Fin D ↪o A`, `Fin (2 * D) ↪o A` | Proved (standard Lean axioms) |
| Lemma 5.2 | `semialgebraic.tex:398–465, 535–540` | Simultaneous `D`-tuple exponential separation (`tw_{3D^2/2+D/2+1}(O(n^{2D-1}))`) | `expSepTowerHeight`, `exists_stageA_step`, `exists_stageA_diagonal`, `exists_weak_separation_neighborhoods`, `exists_simultaneous_tupleEquiv_isExpSeparated` | `ExpSepStep.lean`, `ExpSepTuples.lean` | `Fin s → (Fin D ↪o A) → ℝ`, `HasKMProperty` | Proved (standard Lean axioms) |
| Claim 5.3 | `semialgebraic.tex:466–532` | Alternating interior subset `U_{ℓ+1}` advances `(k+1, k+1)` and `(k, m)` on `U_ℓ` to `(k+1, m)` (`(min{D, m+ℓ}, m) → (min{D, m+ℓ+1}, m)`) | `nextKMSeqType`, `oddInteriorSet`, `hasKMProperty_thinInterior` | `ExpSepTuples.lean` | `Finset W`, `HasKMProperty` across all 16 cases | Proved (standard Lean axioms) |
| Definition 5 | `semialgebraic.tex:546–549` | `D`-dependent tuple functions `∑_{I ∈ [r]^{(D)}} φ_I(a_I)` | `IsDDependent` | `Defs.lean` | `Fin r ↪o A`, `Fin D ↪o Fin r` | Formalized |
| Claim 5.4 | `semialgebraic.tex:553–563` | Polynomial of total degree `≤ D` restricts to a `D`-dependent function | `isDDependent_evalTuplePoly_of_totalDegree_le`, `not_isDDependent_const_one_of_lt` | `Defs.lean` | `MvPolynomial` of `totalDegree ≤ D`; requires `D ≤ r` | Repaired (`D ≤ r`) + counterexample (`## Formalization Notes`) |
| Definition 6 & inclusion | `semialgebraic.tex:568–575` | Quasi-algebraic hypergraphs of complexity `(D, m)` | `quasiAlgebraicHypergraph`, `IsQuasiAlgebraic`, `IsSemialgebraicOfComplexity.isQuasiAlgebraic`, `.isQuasiAlgebraic_min`, `exists_semialgebraic_not_isQuasiAlgebraic_of_lt` | `Defs.lean` | `TauCeti.UniformHypergraph r W`; unconditional at `(min D r, m)` | Repaired + counterexample (`## Formalization Notes`) |
| Theorem 5.5 | `semialgebraic.tex:577–633` | Quasi-algebraic Ramsey bound `N ≤ tw_{D(D^2+6D+1)/2}(O(n))` | `quasiAlgebraicTowerHeight`, `exists_expSeparated_decomp_of_isDDependent`, `exists_isHomogeneous_quasiAlgebraic`, `exists_isHomogeneous_card_eq_quasiAlgebraic` | `MainTheorem.lean`, `DominantSign.lean` | `IsQuasiAlgebraic D m H`, `LeqTuple r D` | Proved (standard Lean axioms) |
| Claim 5.6 | `semialgebraic.tex:614–619` | Monochromatic color-`0` clique size is bounded for close subtuple ratios | `exists_card_bound_of_close_subtuple_ratios`, `exists_card_bound_color_zero_paper` | `DominantSign.lean` | `LeqTuple r D`, `Fin (2 * D) ↪o Fin N` | Proved (standard Lean axioms) |
| `D = 1` Jin–Tomon input | `semialgebraic.tex:82–84, 209–211, 635` | Single-exponential bound `N ≤ 2 ^ (n ^ C)` for `(1, m)` quasi-algebraic / `(d, 1, m)` semilinear hypergraphs | `exists_constant_sign_of_weaklyExponential_sum`, `exists_isHomogeneous_quasiAlgebraic_one`, `exists_isHomogeneous_semialgebraic_one` | `SemilinearRamsey.lean` | `IsQuasiAlgebraic 1 m H`, `IsSemialgebraicOfComplexity d 1 m H` | Proved in Lean (standard Lean axioms) |

## Formalization Notes

The notes below record statement discrepancies identified during the Lean 4 formalization of Azem
Adibelli and István Tomon, *Ramsey theory of low-degree semialgebraic relations*
(`arXiv:2602.18316v1`, `semialgebraic.tex`), together with their
compiling counterexamples and amended statements. Neither discrepancy affects the validity of
Theorem 1.1, Theorem 4.3, or Theorem 5.5 (`semialgebraic.tex:577`) as stated.

### 1. Triple-to-Sequence Type Transposition and `n = 2` Boundary Case in Lemma 2.1

- **Compiled location**: Section 2.2, Lemma 2.1 (`\label{lemma:cups_caps}`,
  `semialgebraic.tex` lines 155–163), alongside Definition 2 (lines 124–137) and Definition 3
  (lines 141–150) of `arXiv:2602.18316v1`.
- **Note**: Lemma 2.1 states that if every ordered triple $(a_i, a_j, a_k)$
  ($1 \le i < j < k \le n$) of $\{a_i\}_{i=1,\dots,n}$ has triple type
  $\tau \in \{\mathbf{T1}, \mathbf{T2}, \mathbf{T3}, \mathbf{T4}\}$, then $\{a_i\}_{i=1,\dots,n}$
  is shifted-exponential of sequence type $\tau$:
  1. **Transposition `T2 ↔ T4` between Definitions 2 and 3**: Under Definition 3, triple type
     $\mathbf{T2}$ ($b - a \ge c - b \ge 0$) characterizes nondecreasing concave sequences, whereas
     under Definition 2, sequence type $\mathbf{T2}$ requires $\{a_i - t\}_{i=n,\dots,1}$ to be
     exponential (nonincreasing and nonnegative) and sequence type $\mathbf{T4}$ requires
     $\{-(a_i - t)\}_{i=n,\dots,1}$ to be exponential (nondecreasing and nonpositive). Thus a
     sequence of length $n \ge 3$ whose ordered triples all have triple type $\mathbf{T2}$ is
     shifted-exponential of sequence type $\mathbf{T4}$ (with shift $t = a_n$), and symmetrically
     triple type $\mathbf{T4}$ yields sequence type $\mathbf{T2}$.
  2. **Boundary length $n = 2$**: When $n = 2$, no strictly increasing triple $1 \le i < j < k \le 2$
     exists, so the hypothesis holds vacuously for every $\tau$, whereas a strictly decreasing pair
     is not shifted-exponential of sequence type $\mathbf{T1}$.
- **Counterexamples**:
  - `Papers.arxiv_2602_18316.not_isShiftedExponentialSeq_T2_zero_two_three`
    (`Papers/arxiv_2602_18316/ExponentialSeq.lean`): on `Fin 3`, the sequence `![0, 2, (3 : ℝ)]`
    has all ordered triples of triple type `T2` and is shifted-exponential of sequence type `T4`,
    yet is not shifted-exponential of sequence type `T2`.
  - `Papers.arxiv_2602_18316.not_isShiftedExponentialSeq_T1_one_zero`
    (`Papers/arxiv_2602_18316/ExponentialSeq.lean`): on `Fin 2`, `![1, (0 : ℝ)]` vacuously satisfies
    the triple condition for `T1`, yet is not shifted-exponential of sequence type `T1` (while
    `exists_seqType_isShiftedExponentialSeq_of_card_le_two` shows every sequence of length at most
    `2` is shifted-exponential of some sequence type).
- **Formalized statement**: `Papers.arxiv_2602_18316.isShiftedExponentialSeq_of_forall_tripleHasType`
  (and `isShiftedExponentialSeq_fin_of_forall_tripleHasType`) proves that on any finite linear order
  `A` with `Fintype.card A ≠ 2`, if every ordered triple has triple type `τ`, then the sequence is
  shifted-exponential of sequence type `τ.fromTriple` (`T1 ↦ T1`, `T2 ↦ T4`, `T3 ↦ T3`, `T4 ↦ T2`).

### 2. Implicit `D ≤ r` Condition in Claim 5.4 and Quasi-Algebraic Inclusion (`r < D`)

- **Compiled location**: Section 5.3, Claim 5.4 (`semialgebraic.tex`
  lines 553–563) and the paragraph following Definition 6 (`semialgebraic.tex` lines 574–575) of
  `arXiv:2602.18316v1`.
- **Note**: Claim 5.4 states that if $f : (\mathbb{R}^d)^r \to \mathbb{R}$ is a
  polynomial of degree at most $D$ and $V \subset \mathbb{R}^d$ is an ordered set, then $f$
  restricted to $V^{(r)}$ is $D$-dependent (Definition 5, lines 546–549:
  $f(a) = \sum_{I \in [r]^{(D)}} \phi_I(a_I)$), and line 575 concludes that every $r$-uniform
  semialgebraic hypergraph of complexity $(d, D, m)$ is quasi-algebraic of complexity $(D, m)$.
  When $r < D$, the index set $[r]^{(D)}$ is empty (the proof in line 560 implicitly uses $D \le r$
  when extending each monomial's active vertex set to an element $I \in [r]^{(D)}$), so every
  $D$-dependent function on $V^{(r)}$ is identically $0$.
- **Counterexamples**:
  - `Papers.arxiv_2602_18316.not_isDDependent_const_one_of_lt`
    (`Papers/arxiv_2602_18316/Defs.lean`): at $(d, r, D) = (1, 2, 3)$ on a `2`-point subset
    $V \subset \mathbb{R}^1$, the constant polynomial `1` has total degree `0 ≤ 3`, yet its
    restriction to $V^{(2)}$ is not `3`-dependent.
  - `Papers.arxiv_2602_18316.exists_semialgebraic_not_isQuasiAlgebraic_of_lt`
    (`Papers/arxiv_2602_18316/Defs.lean`): on a `3`-point subset $V \subset \mathbb{R}^1$, exhibits
    a `1`-edge `2`-uniform semialgebraic hypergraph of complexity `(1, 3, 1)` that is not
    quasi-algebraic of complexity `(3, 1)`.
- **Amended statements**:
  - Under `D ≤ r`, `Papers.arxiv_2602_18316.isDDependent_evalTuplePoly_of_totalDegree_le` proves
    Claim 5.4, and `Papers.arxiv_2602_18316.IsSemialgebraicOfComplexity.isQuasiAlgebraic` proves
    quasi-algebraicity of complexity `(D, m)`.
  - Unconditionally for all `(d, D, m, r)`,
    `Papers.arxiv_2602_18316.IsSemialgebraicOfComplexity.isQuasiAlgebraic_min` proves that every
    `r`-uniform semialgebraic hypergraph of complexity `(d, D, m)` is quasi-algebraic of complexity
    `(min D r, m)`, which suffices unconditionally for Theorem 1.1 and Theorem 4.3 since
    `min D r ≤ D`.

## Source & Attribution

- **Title**: *Ramsey theory of low-degree semialgebraic relations*
- **Authors / Creators**: Azem Adibelli and István Tomon
- **Copyright**: Copyright © 2026 Azem Adibelli and István Tomon
- **Source**: `arXiv:2602.18316v1` (`arXiv math.CO (2026)`),
  https://arxiv.org/abs/2602.18316 (`semialgebraic.tex`)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the original material is
  offered "as-is" without representations or warranties of any kind, whether express, implied,
  statutory, or otherwise.
- **Adaptation Notice**: This Lean 4 formalization and its accompanying documentation are an
  AI-generated adapted work derived from `semialgebraic.tex`.
  Modifications include translation of definitions, lemmas, theorems, and proofs into Lean 4,
  inclusion of self-contained proofs for cited external Ramsey bounds (`D = 1` semilinear Ramsey
  bound and quantitative Erdős–Rado hypergraph Ramsey theorem), and explicit documentation and
  counterexamples for the two boundary/indexing discrepancies in `## Formalization Notes`.
- **Non-Endorsement Notice**: Neither the original authors nor arXiv endorse this adapted work or
  any claims herein.
