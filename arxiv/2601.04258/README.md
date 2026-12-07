# Enumeration of $n$-plexes (`arXiv:2601.04258v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Arjun Maniyar**, *Enumeration of $n$-plexes* (`arXiv:2601.04258v1`).

## Source & Attribution

- **Title**: *Enumeration of $n$-plexes*
- **Author(s)**: Arjun Maniyar
- **Copyright**: Copyright © 2026 Arjun Maniyar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.04258 (`arXiv:2601.04258v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, equation, theorem, worked example, enumeration table entry, and explicit cycle
index polynomial in `arXiv:2601.04258v1` is formalized inside `namespace Papers.arxiv_2601_04258`.
Two minor source statement notes (the standing dimension condition $1 \le n$ excluding $n = 0$, and
an omitted $a_{12}^4$ factor in one summand of the displayed formula for $Z(S_8^{(4)})$) are
documented with counterexamples in `## Formalization Notes`.

## Module Overview

### Reusable Cycle-Index & Pólya Enumeration Theory (`PaperLib`)

- `PaperLib.Combinatorics.Enumerative.CycleIndex.Basic`: permutation cycle-exponent finsupps
  `Equiv.Perm.cycleExponents`, cycle monomials `Equiv.Perm.cycleMonomial`, unnormalized and
  normalized cycle index polynomials `MulAction.unnormalizedCycleIndex` and `MulAction.cycleIndex`,
  Pólya univariate substitutions `MulAction.cycleIndexSubst`, equivariant-bijection invariance, and
  subset-complement symmetry on `Set.powersetCard`.
- `PaperLib.Combinatorics.Enumerative.CycleIndex.Polya`: domain-action coloring weights
  `MulAction.coloringWeight`, weighted Pólya enumeration
  (`MulAction.sum_orbitWeight_coloringWeight_eq_aeval_cycleIndex`), permutation-image invariance
  (`MulAction.cycleIndex_eq_cycleIndex_range`), and the generating polynomial for isomorphism
  classes of finite $r$-uniform hypergraphs (`MulAction.cycleIndexSubst_perm_powersetCard_one_add_X`).
- `PaperLib.Combinatorics.Enumerative.CycleIndex.Symmetric`: partition cycle monomials
  `Nat.Partition.cycleMonomial`, conjugacy-class expansions of symmetric-group cycle indices,
  permutation-power cycle splitting (`Equiv.Perm.parts_partition_pow`,
  `Equiv.Perm.cycleExponents_pow_one_eq_sum_divisors`, `Equiv.Perm.cycleExponents_eq_moebius_sum`),
  Palmer's fixed $r$-subset formula (`Equiv.Perm.cycleExponents_powersetCard_one`), and a verified
  computable partition-level evaluator (`MulAction.cycleIndex_perm_powersetCard_eq_palmer`,
  `MulAction.eval_cycleIndex_perm_powersetCard_eq_palmer`).

### Paper Formalization (`Papers/arxiv_2601_04258/`)

- `Papers/arxiv_2601_04258/Defs.lean` (Section 1 definitions & group actions):
  - Simplicial $n$-plexes (`IsMaximalSimplex`, `IsNPlex`, `NPlex`) built on
    `AbstractSimplicialComplex`.
  - Isomorphism-preserving equivalences between $n$-plexes ($1 \le n$) and $(n + 1)$-uniform
    hypergraphs (`nPlexEquivUniformHypergraph`, `nPlexIsoQuotientEquiv`) and between $1$-plexes and
    simple graphs (`nPlexOneEquivSimpleGraph`, `nPlexOneIsoEquivSimpleGraphIso`).
  - Induced subset permutations `inducedPerm`, $r$-groups `rGroup` ($A^{(r)}$) and `symRGroup`
    ($S_p^{(r)}$), complement group isomorphism `rGroupComplMulEquiv`, and complement invariance of
    cycle indices `cycleIndex_rGroup_compl` and `cycleIndex_symRGroup_compl`.
- `Papers/arxiv_2601_04258/NPlex.lean` (Section 1 Theorem 1.1 & Section 3 specializations):
  - Counting polynomial $s_p^n(x)$ (`nPlexCountingPoly`), simplex-count coefficients $s_{p,k}^n$
    (`nPlexCountWithSimplices`, `coeff_nPlexCountingPoly`), and total count $s_p^n$ (`nPlexCount`).
  - Theorem 1.1 (`thm_n_plexes`, generalized from $p \ge n + 1$ to all $p \in \mathbb{N}$ for
    $1 \le n$): $s_p^n(x) = Z(S_p^{(n+1)}, 1 + x)$, evaluation at $x = 1$ and $y_i = 2$
    (`nPlexCount_eq_eval_one_countingPoly`, `nPlexCount_eq_eval_two_symRGroup`), degenerate counts
    for $p < n + 1$, and the $n = 0$ counterexample (`nPlexCountingPoly_one_zero_ne_symRGroup`).
- `Papers/arxiv_2601_04258/Method.lean` (Section 2):
  - Partition class sizes $h(j) = p! / \prod_k k^{j_k} j_k!$ (`partitionClassSize`,
    `card_perm_of_partition_eq`) and the partition expansion of $Z(S_p)$
    (`cycleIndex_perm_fin_eq_sum_partitionClassSize`, `cycleIndex_perm_fin_eq_sum_prod`).
  - Fixed $r$-subset formula $j_1(\alpha') = \sum_{(i) \vdash r} \prod_k \binom{j_k(\alpha)}{i_k}$
    (`inducedPerm_cycleExponents_one`), explicit five-term $r = 4$ expansion
    (`inducedPerm_four_cycleExponents_one`), and the worked example $\alpha = (1)(2\ 3)(4\ 5)(6\ 7\ 8)$
    in $S_8$ fixing exactly two $4$-subsets (`examplePermS8`, `fixed_powersetCard_four_examplePermS8`,
    `inducedPerm_four_examplePermS8_cycleExponents_one`).
  - Power commutativity $(\beta^m)' = (\beta')^m$, divisor-sum formula
    $j_1((\beta')^m) = \sum_{d \mid m} d\,j_d(\beta')$ (`inducedPerm_pow_cycleExponents_one`),
    Footnote 1 disproof of Palmer's $1/m$ prefactor (`palmer_one_div_m_typo_counterexample`),
    divisor recurrence (`inducedPerm_cycleExponents_recurrence`), power monomial formula
    (`inducedPerm_pow_cycleMonomial`), and partition-sum evaluation of $Z(S_p^{(r)})$
    (`cycleIndex_symRGroup_eq_palmer`).
- `Papers/arxiv_2601_04258/Table.lean` (Section 3, Table 1):
  - Computable evaluation bridge `nPlexCount_eq_palmerUnnormalizedEval_div`, individual theorems
    for all $27$ entries $s_p^n$ ($1 \le p \le 9$, $1 \le n \le 3$), bundled $9 \times 3$ table
    theorem `nPlexCount_table_values`, and complement-duality coincidences ($s_5^1 = s_5^2 = 34$,
    $s_6^1 = s_6^3 = 156$, $s_7^2 = s_7^3 = 7013320$).
- `Papers/arxiv_2601_04258/Formulas.lean` (Section 4):
  - Unmerged $11$-term formula (`cycleIndex_S6_3_unmerged`) and merged $9$-term formula
    (`cycleIndex_S6_3`) for $Z(S_6^{(3)})$, merged closed-form polynomials for $Z(S_7^{(3)})$,
    $Z(S_8^{(3)})$, $Z(S_9^{(3)})$, $Z(S_8^{(4)})$, and $Z(S_9^{(4)})$, source-comparison theorems
    `cycleIndex_S8_4_ne_printed` and `eval_two_zS8_4_printed_ne`, and complement-symmetry
    corollaries (`cycleIndex_S7_4`, `cycleIndex_S8_5`, `cycleIndex_S9_5`, `cycleIndex_S9_6`).

## Formalization Notes

This section records two minor discrepancies identified while formalizing Arjun Maniyar,
*Enumeration of $n$-plexes* (`arXiv:2601.04258v1`, `main.tex`),
under standard Lean axioms. All 27 entries of Table 1 (`main.tex:135–153`) and five of the six
merged cycle index polynomials in Section 4 (`main.tex:166–194, 203–213`) hold verbatim as printed.

### 1. Omitted $a_{12}^4$ Factor in $Z(S_8^{(4)})$ (`main.tex:198`)

- **Compiled location**: Section 4, displayed formula for $Z(S_8^{(4)})$
  (`main.tex:197–200`, line `198`).
- **Statement as printed**: The eighth summand inside $\frac{1}{8!}(\cdots)$ is printed as
  $3360\,a_1^2 a_4^2 a_6^2$.
- **Mathematical analysis**: This summand arises from the conjugacy class of permutations in $S_8$
  with cycle partition $(4, 3, 1)$, which has size $8! / (4 \cdot 3 \cdot 1) = 3360$. Every cycle
  monomial of $S_8^{(4)}$ acting on the $\binom{8}{4} = 70$ four-element subsets of $\{1, \dots, 8\}$
  has weighted degree $\sum_{k \ge 1} k\,j_k = 70$, whereas $a_1^2 a_4^2 a_6^2$ has weighted degree
  $1 \cdot 2 + 4 \cdot 2 + 6 \cdot 2 = 22$, omitting the four $12$-cycles ($12 \cdot 4 = 48$)
  generated on $4$-subsets meeting both the $4$-cycle and the $3$-cycle. Evaluating the literal
  printed polynomial at $a_k = 2$ gives $29281354514767088$, whereas the value reported in Table 1
  (`main.tex:149`) is $s_8^3 = 29281354514767168 = 29281354514767088 + \frac{3360 \cdot 2^6 (2^4 - 1)}{8!} = 29281354514767088 + 80$,
  confirming that the factor $a_{12}^4$ was present in the author's computation for Table 1 and
  dropped only during transcription of Section 4.
- **Counterexample & amended theorem**: `Papers/arxiv_2601_04258/Formulas.lean` defines the
  verbatim printed polynomial `Papers.arxiv_2601_04258.zS8_4_printed`, proves
  `Papers.arxiv_2601_04258.cycleIndex_S8_4_ne_printed` and
  `Papers.arxiv_2601_04258.eval_two_zS8_4_printed_ne` on `symRGroup 8 4`, and proves the repaired
  closed-form identity `Papers.arxiv_2601_04258.cycleIndex_S8_4` with eighth summand
  $3360\,a_1^2 a_4^2 a_6^2 a_{12}^4$.

### 2. Dimension Condition $1 \le n$ for $(n + 1)$-Uniform Hypergraph Equivalence and Theorem 1.1 (`main.tex:65, 91–95`)

- **Compiled location**: Section 1 (`main.tex:65` and Theorem 1.1, `main.tex:91–95`).
- **Statement as printed**: Section 1 defines an $n$-plex of order $p$ as a simplicial complex of
  dimension at most $n$ on $p$ points in which every maximal simplex has dimension $n$ or $0$, notes
  that counting $n$-plexes of order $p$ is the same as counting $(n + 1)$-uniform hypergraphs on $p$
  vertices, and states in Theorem 1.1 that for $p \ge n + 1$, $s_p^n(x) = Z(S_p^{(n+1)}, 1 + x)$,
  without explicitly recording $n \ge 1$.
- **Mathematical analysis**: Following Palmer (*Discrete Mathematics* 6 (1973), 377–390), an
  $n$-plex of order $p$ has all $p$ vertices present as $0$-simplices (`singleton_mem`). When
  $n = 0$, the $n$-simplices coincide with these mandatory $0$-simplices rather than optional
  $1$-element hyperedges: for $n = 0$ and $p = 1$ (which satisfies $p \ge n + 1$), the unique
  $0$-plex on one point has one $0$-simplex, so $s_1^0(x) = x$, whereas $Z(S_1^{(1)}, 1 + x) =
  1 + x \neq x$ counts both the empty and nonempty $1$-uniform hypergraphs on one vertex. For all
  $n \ge 1$ (including all cases considered in Section 3 and Table 1), isolated vertices have
  dimension $0 < n$ and $n$-plexes correspond bijectively to $(n + 1)$-uniform hypergraphs.
- **Counterexample & amended theorem**: `Papers/arxiv_2601_04258/NPlex.lean` proves
  `Papers.arxiv_2601_04258.nPlexCountingPoly_one_zero` ($s_1^0(x) = x$) and the disproofs
  `Papers.arxiv_2601_04258.nPlexCountingPoly_one_zero_ne` and
  `Papers.arxiv_2601_04258.nPlexCountingPoly_one_zero_ne_symRGroup` at $n = 0, p = 1$ (together
  with `Papers.arxiv_2601_04258.nPlexCount_one_zero_ne_palmerUnnormalizedEval_div` in
  `Table.lean`), and proves `Papers.arxiv_2601_04258.nPlexEquivUniformHypergraph` and
  `Papers.arxiv_2601_04258.thm_n_plexes` for all $n \ge 1$ (generalizing Theorem 1.1 from
  $p \ge n + 1$ to all $p \in \mathbb{N}$).
