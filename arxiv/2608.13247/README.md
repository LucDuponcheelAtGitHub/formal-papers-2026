# Gamma-Positivity for Octopuses: A Bijective Proof

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Krishna Menon, *"Gamma-positivity for octopuses: a bijective proof"*,
`arXiv:2608.13247v1`.

## Formalization Notes

- **Paper**: *Gamma-positivity for octopuses: a bijective proof*
- **Author**: Krishna Menon
- **Formalized Version**: `arXiv:2608.13247v1`

None. Formalization notes for the boundary cases $k = n$ and $k_1 + 2 k_2 = n$ (modeled via
`Combinatorics.BlockTree` alongside strict `Combinatorics.Arbor`) and the nonnegative binomial
index guard in `lopsidedGammaCoeff` are recorded in [README.md](README.md).

## Source & Attribution

- **Title**: *Gamma-positivity for octopuses: a bijective proof*
- **Author**: Krishna Menon (Department of Mathematics, KTH Royal Institute of Technology)
- **Copyright**: Copyright © 2026 Krishna Menon, retained under the license below.
- **Source**: https://arxiv.org/abs/2608.13247 (formalized version: `arXiv:2608.13247v1`, 2026-08-13)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/; full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as
  described in Section 5 of the CC BY 4.0 legal code
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2608_13247/`,
  `Papers/arxiv_2608_13247.lean`, and `README.md` constitute an AI-generated Lean 4
  formalization adapted and translated from the `arXiv:2608.13247v1` preprint. No endorsement by or
  affiliation with the original author is implied.

## Mathematical Scope

All definitions, bijections, worked examples, propositions, and corollaries in the compiled source
of `arXiv:2608.13247v1` are formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero
conditional open-conjecture assumptions:

- **Chapoton's arbor polytopes and $\gamma$-positivity**: For a finite ground set $\iota$, a strict
  arbor `Combinatorics.Arbor ι` (`PaperLib/Combinatorics/LatticePolytope/ArborPolytope.lean`) is
  a rooted tree on the nonempty blocks of a partition `Finpartition (Finset.univ : Finset ι)`,
  cutting out the compact convex polytope $\mathcal{Q}_\tau \subseteq \mathbb{R}^\iota$ defined by
  $x_i \ge 0$ and $\sum_{i \in \mathcal{D}(v)} x_i \le |\mathcal{D}(v)|$ for every vertex $v$ of
  $\tau$, with nonzero-coordinate lattice-point generating polynomial
  $h(\tau, X) = \sum_{x \in \mathcal{Q}_\tau \cap \mathbb{Z}^\iota} X^{|\{i \colon x_i \neq 0\}|}$.
  General $\gamma$-positivity (`Polynomial.IsGammaPositiveAt` in
  `PaperLib/Algebra/Polynomial/{GammaPositivity,GammaUnimodality}.lean`) implies degree-$n$
  palindromicity (`Polynomial.IsPalindromicAt`), self-reciprocity (`Polynomial.IsSelfReciprocal`)
  when $[X^n] p \neq 0$, coefficient unimodality (`IsUnimodalFin`) with central mode
  $\lfloor n / 2 \rfloor$, and the Lefschetz property (`Polynomial.IsLefschetzAt`).
- **Boundary convention ($k < n$ vs. $k = n$) and binomial truncation**:
  - Under the strict partition convention (`Finpartition`), blocks are nonempty, so the root block
    $[k + 1, n]$ of $\tau_{n, k}$ (respectively $[k_1 + 2 k_2 + 1, n]$ of $\tau_{n, k_1, k_2}$) is
    nonempty precisely when $k < n$ (respectively $k_1 + 2 k_2 < n$), modeled by
    `Papers.arxiv_2608_13247.octopusArbor` and `Papers.arxiv_2608_13247.lopsidedOctopusArbor`.
    To cover the full range $0 \le k \le n$ and $k_1 + 2 k_2 \le n$ uniformly (including the
    boundary $k = n$ where the root set $[n + 1, n] = \varnothing$ is empty, as well as $n = 0$),
    indexed rooted block trees `Combinatorics.BlockTree ι`
    (`PaperLib/Combinatorics/LatticePolytope/ArborBlockTree.lean`) allow possibly empty blocks
    and reduce canonically to `Combinatorics.Arbor ι` via `BlockTree.toArbor` whenever every block
    is nonempty. All main results are proved for both `BlockTree (Fin n)` ($k \le n$ /
    $k_1 + 2 k_2 \le n$) and strict `Arbor (Fin n)` ($k < n$ / $k_1 + 2 k_2 < n$).
  - In Proposition 3.4, standard mathematical notation sets $\binom{a}{r} = 0$ for negative integers
    $r = j - i < 0$, whereas `Nat.sub` truncates $j - i$ to $0$ when $i > j$. Accordingly,
    `Papers.arxiv_2608_13247.lopsidedGammaCoeff` sums over $0 \le i \le \min(k_2, j)$ (proven
    equal to the sum over $0 \le i \le k_2$ gated by $i \le j$ in
    `Papers.arxiv_2608_13247.lopsidedGammaCoeff_eq_sum_range_ite`). Note also Remark 2.6 of the
    preprint is a brief informal remark pointing to generalized polytopes $\mathcal{Q}_{n, d, k}$
    in external literature (`arXiv:2603.11654`, Section 5) without defining $\mathcal{Q}_{n, d, k}$
    in the text.

## Section-to-Module Mapping

| Source section (`arXiv:2608.13247v1`) | Lean module | Key declarations (in `Papers.arxiv_2608_13247` or `PaperLib`) |
|:--- |:--- |:--- |
| Section 1: Preliminaries (arbors, $\mathcal{Q}_\tau$, $h(\tau, t)$, Chapoton's Conjecture 0.1, $\gamma$-positivity, palindromicity & unimodality) | `PaperLib/Combinatorics/LatticePolytope/{ArborPolytope,ArborBlockTree}.lean`, `PaperLib/Algebra/Polynomial/{GammaPositivity,GammaUnimodality}.lean` | `Combinatorics.Arbor`, `Arbor.polytope`, `Arbor.hPoly`, `Arbor.ChapotonConjecture`, `Combinatorics.BlockTree`, `BlockTree.starOfBlocks`, `Polynomial.gammaBasis`, `Polynomial.gammaExpand`, `Polynomial.IsGammaPositiveAt`, `IsGammaPositiveAt.isSelfReciprocal_of_coeff_ne_zero`, `IsGammaPositiveAt.isUnimodalFin_coeff`, `IsGammaPositiveAt.isLefschetzAt` |
| Section 1 & Section 2: Octopuses $\tau_{n, k}$, lattice-point set $\mathcal{T}_{n, k}$, and cumulative partial-sum tail bijection | `Papers/arxiv_2608_13247/Defs.lean`, `Papers/arxiv_2608_13247/TailBijection.lean` | `octopusBlockTree`, `octopusArbor`, `octopusTuples`, `octopusTupleFinset`, `octopusBlockTree_intPoints_eq`, `octopusArbor_intPoints_eq`, `TailTuple`, `RedCirclePair`, `tailTupleEquivRedPairs` |
| Section 2 (Defs. 2.1, Exs. 2.2–2.4, Fig. 1): Diagrams $\mathcal{O}_{n, k}$, bijection $\mathcal{T}_{n, k} \simeq \mathcal{O}_{n, k}$, and Young-diagram corner correspondence | `Papers/arxiv_2608_13247/OctopusDiagram.lean` | `OctopusDiagram`, `octopusTupleEquivDiagram`, `circledDotCount_octopusTupleEquivDiagram`, `octopusPartialSums`, `octopusYoungDiagram`, `isCorner_octopusYoungDiagram_iff`, `corners_octopusYoungDiagram`, `redDot_rank_eq_corner_col_sub`, `example22Diagram`, `example23Diagram`, `example24_octopusYoungDiagram_corners` |
| Section 1 (Prop. 1.1) & Section 2: Primitive diagrams (Ex. 2.5), fiber decomposition, primitive count, and Proposition 1.1 | `Papers/arxiv_2608_13247/Octopus.lean` | `OctopusDiagram.IsPrimitive`, `OctopusDiagram.toPrimitive`, `octopusPrimitiveFiberEquiv`, `sum_fiber_octopusToPrimitive`, `card_primitive_octopusDiagram`, `octopusGammaCoeff`, `octopusBlockTree_hPoly_eq`, `octopusArbor_hPoly_eq`, `isGammaPositiveAt_octopusArbor_hPoly`, `isSelfReciprocal_octopusArbor_hPoly`, `isUnimodalFin_octopusArbor_hPoly` |
| Section 3: Lopsided octopuses $\tau_{n, k_1, k_2}$, $k_2 = 0$ specialization, $\mathcal{T}_{n, k_1, k_2}$, diagrams $\mathcal{O}_{n, k_1, k_2}$ (Def. 3.3), bijection & Exs. 3.1–3.2 | `Papers/arxiv_2608_13247/Defs.lean`, `Papers/arxiv_2608_13247/LopsidedDiagram.lean` | `lopsidedOctopusBlockTree`, `lopsidedOctopusArbor`, `lopsidedOctopusBlockTree_zero_hPoly`, `lopsidedOctopusBlockTree_intPoints_eq`, `LopsidedDiagram`, `lopsidedTupleEquivDiagram`, `example31Arbor`, `example32Diagram`, `lopsidedTupleEquivDiagram_example32` |
| Section 3 (Prop. 3.4): Primitive lopsided diagrams, fiber identity, enumeration, and $\gamma$-positivity | `Papers/arxiv_2608_13247/LopsidedPrimitive.lean`, `Papers/arxiv_2608_13247/LopsidedOctopus.lean` | `LopsidedDiagram.IsPrimitive`, `LopsidedDiagram.toPrimitive`, `lopsidedPrimitiveFiberEquiv`, `sum_fiber_lopsidedToPrimitive`, `lopsidedGammaCoeff`, `card_primitive_lopsidedDiagram`, `lopsidedOctopusBlockTree_hPoly_eq`, `lopsidedOctopusArbor_hPoly_eq`, `isGammaPositiveAt_lopsidedOctopusArbor_hPoly`, `eq_lopsidedGammaCoeff_of_hPoly_eq_gammaExpand`, `isSelfReciprocal_lopsidedOctopusArbor_hPoly`, `isUnimodalFin_lopsidedOctopusArbor_hPoly`, `example31Arbor_sanity_check` |
| Paper umbrella | `Papers/arxiv_2608_13247.lean` | Re-exports all seven modules |
