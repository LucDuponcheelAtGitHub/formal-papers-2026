# Formalization of *On the Independence Number of the Prime-Coprime Graph of a Finite Group*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ravi Ranjan, Shubh Narayan Singh, Surbhi Kumari, and Shidra Jamil,
*On the Independence Number of the Prime-Coprime Graph of a Finite Group* (`arXiv:2604.18475`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no
additional axioms or unproved hypotheses.

## Formalization Notes

Source checked: `p2-rr-sns-arxiv-version.tex` (`arXiv:2604.18475`,
dated 2026-04-20), *On the Independence Number of the Prime-Coprime Graph of a Finite Group*, by
Ravi Ranjan, Shubh Narayan Singh, Surbhi Kumari, and Shidra Jamil.

### 1. Induced Subgraph $C_4$ vs. $2K_2$ in the Proof of Theorem 3.1

- **Location**: Section 3, proof of Theorem 3.1,
  `p2-rr-sns-arxiv-version.tex`, lines 170–171.
- **Note**: In both composite-order cases ($\omega(|g|) \ge 3$ with $|u| = |v| = p_i p_j$
  and $|x| = |y| = p_j p_\ell$; and $\omega(|g|) = 2$, $|g| = p^a q^b$ with $a \ge 2$,
  $|u| = |v| = p^a$, and $|x| = |y| = p q$), the proof asserts that $\{u, v, x, y\}$ induces a
  subgraph of $\Theta(G)$ isomorphic to $2K_2$. In fact, the pairs $\{u, v\}$ and $\{x, y\}$ have
  composite order gcd and are non-adjacent, whereas all four cross-pairs
  $\{u, x\}, \{u, y\}, \{v, x\}, \{v, y\}$ have prime order gcd ($p_j$ or $p$) and are adjacent.
  Consequently, $\{u, v, x, y\}$ induces a $4$-cycle $C_4$ rather than $2K_2$ (which has only two
  edges and is disconnected). In addition, the forward direction in the text examines a single
  $g \in G \setminus P(G)$ without recording the cross-element step showing that all elements of
  $G \setminus P(G)$ share the same prime $p$ or the same pair $\{p, q\}$.
- **Counterexamples in Lean** (`Papers/arxiv_2604_18475/ExamplesAndErrata.lean`):
  - General result: `Papers.arxiv_2604_18475.induce_four_iso_cycleGraph_four` and
    `Papers.arxiv_2604_18475.isEmpty_induce_four_iso_twoK2`.
  - Case $\omega(|g|) \ge 3$: `Papers.arxiv_2604_18475.erratum_split_proof_case1_zmod30` on
    $\mathbb{Z}_{30}$ with elements of orders $6 = 2 \cdot 3$ and $10 = 2 \cdot 5$.
  - Case $\omega(|g|) = 2$, $a \ge 2$: `Papers.arxiv_2604_18475.erratum_split_proof_case2_zmod12`
    on $\mathbb{Z}_{12}$ with elements of orders $4 = 2^2$ and $6 = 2 \cdot 3$.
- **Formalization**: The statement of Theorem 3.1 holds as stated, since the Foldes–Hammer
  characterization forbids induced $C_4$ as well as $2K_2$ in split graphs. The complete proof
  using $C_4$-freeness (including the cross-element unification across all of $G \setminus P(G)$)
  is formalized in `Papers/arxiv_2604_18475/SplitGraph.lean` (`primeCoprimeGraph_isSplit_iff`,
  `primeCoprimeGraph_simpleIsSplit_iff`).

### 2. Non-Divisor Order `125` in the $\mathbb{Z}_{900}$ Example

- **Location**: Section 3, first unlabelled example ($\mathbb{Z}_{900}$),
  `p2-rr-sns-arxiv-version.tex`, lines 375–379.
- **Note**: For $\mathbb{Z}_{900}$ ($900 = 2^2 \cdot 3^2 \cdot 5^2$, whose Theorem 3.8 lower
  bound is $768$), the printed text defines
  $$I = \{g \in \mathbb{Z}_{900} \mid |g| \in \{30, 50, 60, 75, 90, 100, 125, 150, 180, 300, 450, 900\}\}$$
  and states that $|I| = 796 > 768$. However, $125 = 5^3$ does not divide $900$, so $\mathbb{Z}_{900}$
  contains no elements of order $125$. Summing $\varphi(\ell)$ over the eleven actual divisors of
  $900$ in that list yields $|I| = 676$, which is neither $796$ nor greater than $768$.
- **Counterexample in Lean** (`Papers/arxiv_2604_18475/ExamplesAndErrata.lean`):
  - `Papers.arxiv_2604_18475.erratum_zmod_900_literal_set` proves $\neg(125 \mid 900)$, that
    $\{g \in \mathbb{Z}_{900} \mid |g| = 125\} = \emptyset$, and that
    $|I| = 676 \neq 796$ with $676 < 768$ (where the Theorem 3.8 lower bound is proved equal to
    $768$ in `sup_card_semiprimeOrderSet_zmod_900`).
- **Formalization**: Replacing `125` by `225` ($= 3^2 \cdot 5^2$, which divides $900$ and has
  $\varphi(225) = 120$) gives
  $$I' = \{g \in \mathbb{Z}_{900} \mid |g| \in \{30, 50, 60, 75, 90, 100, 150, 180, 225, 300, 450, 900\}\},$$
  formalized as `Papers.arxiv_2604_18475.repairedIndepSet900`. Every pair of orders in $I'$ has
  composite greatest common divisor (`isIndepSet_repairedIndepSet900`), and
  $|I'| = 676 + 120 = 796$ (`natCard_repairedIndepSet900`), establishing the intended strict
  inequality $\alpha(\Theta(\mathbb{Z}_{900})) \ge 796 > 768$
  (`indepNum_primeCoprimeGraph_zmod_900_ge`, `sup_lt_indepNum_primeCoprimeGraph_zmod_900`).

## Source & Attribution

- **Title**: *On the Independence Number of the Prime-Coprime Graph of a Finite Group*
- **Author(s)**: Ravi Ranjan, Shubh Narayan Singh, Surbhi Kumari, Shidra Jamil
- **Copyright**: Copyright © 2026 Ravi Ranjan, Shubh Narayan Singh, Surbhi Kumari, Shidra Jamil (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.18475 (`arXiv:2604.18475v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, proposition, theorem, corollary, figure-specified quotient graph, and
example in `p2-rr-sns-arxiv-version.tex` is formalized inside
`namespace Papers.arxiv_2604_18475` on canonical shared carriers:

- **Prime-coprime graph & prime-identity set**: `Group.primeCoprimeGraph` and
  `Group.primeIdentitySet` in `PaperLib.GroupTheory.PrimeCoprimeGraph.Basic`, together with
  universal domination of $P(G)$ and the Adhikari–Banerjee completeness criterion.
- **Graph decomposition & independence**: `SimpleGraph.indepNum`, `SimpleGraph.IsSplit`,
  `SimpleGraph.join`, and `SimpleGraph.subst` from `Mathlib` and
  `PaperLib.Combinatorics.StructuralDecomposition.{Split,Modular}`.
- **Group families**: `Multiplicative (ZMod n)`, `DihedralGroup n`, `QuaternionGroup n`
  (`Mathlib`), and `SemidihedralGroup8n n` built on `SplitMetacyclicGroup`
  (`PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic`) with explicit isomorphism to
  `SemidihedralGroup k` (`PaperLib.GroupTheory.SpecificGroups.Semidihedral`) at
  $n = 2^{k+1}$.
- **Cited decomposition results**: the graph-substitution and complete-join decompositions cited
  from the companion preprint (`arXiv:2507.15993`) are proved directly from first principles under
  standard Lean axioms rather than assumed as hypotheses.

Two discrepancies found in the source preprint (the induced $C_4$ vs. $2K_2$ claim in the proof of
Theorem 3.1, and the order `125` vs. `225` in the $\mathbb{Z}_{900}$ example) are documented with
verified counterexamples and repairs in `## Formalization Notes`.

## Module Structure

- [`Papers/arxiv_2604_18475.lean`](Papers/arxiv_2604_18475/) — Umbrella module re-exporting the
  full formalization.
- [`SplitGraph.lean`](Papers/arxiv_2604_18475/SplitGraph.lean) — Nonempty and complete split graphs, the split-graph
  characterization of $\Theta(G)$ (`primeCoprimeGraph_isSplit_iff`,
  `primeCoprimeGraph_simpleIsSplit_iff`), complete-splitness
  (`primeCoprimeGraph_isCompleteSplit_of_isSplit`), and independence number of split
  prime-coprime graphs (`indepNum_primeCoprimeGraph_of_isSplit`).
- [`GeneralBound.lean`](Papers/arxiv_2604_18475/GeneralBound.lean) — Semiprime divisors `semiprimeDivisors`, maximal
  independent sets `semiprimeOrderSet` (`maximal_isIndepSet_semiprimeOrderSet`), general lower
  bound (`sup_card_semiprimeOrderSet_le_indepNum`), cyclic order counts
  (`natCard_semiprimeOrderSet_cyclic`, `natCard_semiprimeOrderSet_cyclic_primeSq`,
  `natCard_semiprimeOrderSet_cyclic_primeMul`), and general and squarefree cyclic lower bounds
  (`indepNum_primeCoprimeGraph_zmod_ge`, `indepNum_primeCoprimeGraph_zmod_ge_of_squarefree`).
- [`CyclicSmallPrimes.lean`](Papers/arxiv_2604_18475/CyclicSmallPrimes.lean) — Substitution independence formula
  (`indepNum_subst`), partition-to-substitution builders, and exact formulas for $\mathbb{Z}_{p^m}$
  (`indepNum_primeCoprimeGraph_zmod_primePow`), $\mathbb{Z}_{pq}$
  (`indepNum_primeCoprimeGraph_zmod_mul_primes`), and $\mathbb{Z}_{p_1 p_2 p_3}$ with Figure 1
  (`cyclicThreePrimesQuotient`, `primeCoprimeGraph_zmod_threePrimes_isoSubst`,
  `indepNum_primeCoprimeGraph_zmod_threePrimes`).
- [`CyclicTwoPrimes.lean`](Papers/arxiv_2604_18475/CyclicTwoPrimes.lean) — Quotient-substitution decompositions and exact
  formulas for $\mathbb{Z}_{p q^b}$ with Figure 2 (`cyclicPrimePrimePowQuotient`,
  `primeCoprimeGraph_zmod_primePrimePow_isoSubst`,
  `indepNum_primeCoprimeGraph_zmod_primePrimePow`) and $\mathbb{Z}_{p^a q^b}$ with Figure 3
  (`cyclicTwoPrimePowsQuotient`, `primeCoprimeGraph_zmod_twoPrimePows_isoSubst`,
  `indepNum_primeCoprimeGraph_zmod_twoPrimePows`).
- [`DihedralDicyclic.lean`](Papers/arxiv_2604_18475/DihedralDicyclic.lean) — Exact formulas and structural decompositions
  for dihedral groups $D_{2n}$ (`primeCoprimeGraph_dihedral_isoJoin`,
  `indepNum_primeCoprimeGraph_dihedral`) and dicyclic groups $Q_{4n}$ for odd $n$
  (`primeCoprimeGraph_quaternion_odd_isoJoin`, `indepNum_primeCoprimeGraph_quaternion_odd`) and
  even $n = 2^k m$ (`natCard_semiprimeOrderSet_quaternion_four`,
  `indepNum_primeCoprimeGraph_quaternion_even`).
- [`Semidihedral.lean`](Papers/arxiv_2604_18475/Semidihedral.lean) — Semidihedral groups $SD_{8n}$ (`SemidihedralGroup8n`)
  realized via `SplitMetacyclicGroup`, element-order partition, compatibility with
  `SemidihedralGroup`, and exact independence number (`natCard_semiprimeOrderSet_semidihedral_four`,
  `indepNum_primeCoprimeGraph_semidihedral`, `indepNum_primeCoprimeGraph_semidihedralGroup`).
- [`ExamplesAndErrata.lean`](Papers/arxiv_2604_18475/ExamplesAndErrata.lean) — Strictness examples for $\mathbb{Z}_{900}$
  and $\mathbb{Z}_{1155}$, plus formalized counterexamples and repairs for the source discrepancies
  recorded in `## Formalization Notes`.
