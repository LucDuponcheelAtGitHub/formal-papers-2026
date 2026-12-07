# Automatic Generation of Polynomial Symmetry Breaking Constraints

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Madalina Erascu and Johannes Middeke, *Automatic Generation of Polynomial
Symmetry Breaking Constraints* (`arXiv:2602.08297`).

## Source & Attribution

- **Title**: *Automatic Generation of Polynomial Symmetry Breaking Constraints*
- **Author(s)**: Madalina Erascu, Johannes Middeke
- **Copyright**: Copyright © 2026 the authors (`\copyrightyear{2026}`)
- **Source**: https://arxiv.org/abs/2602.08297 (`arXiv:2602.08297v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, theorems, remarks, worked examples, and algebraic bin-packing
symmetry results in Sections 2 and 3 of `arXiv:2602.08297` are formalized unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace
`Papers.arxiv_2602_08297`. Section 4 and Appendix A report empirical Gurobi solver timing
experiments and contain no formal mathematical theorems.

## Modules

- [`Papers/arxiv_2602_08297.lean`](Papers/arxiv_2602_08297/): public umbrella re-exporting all modules.
- [`Papers/arxiv_2602_08297/Defs.lean`](Papers/arxiv_2602_08297/Defs.lean): permutation matrices $\Pi_n \le \mathcal{O}_n(\mathbb{R})$, polynomial substitution $h(Px)$ and breakers $h(Px) - h(x)$, integer programs `(IP)`, symmetry groups, symmetry breakers, constrained problems `(IP')`, and fundamental regions.
- [`Papers/arxiv_2602_08297/MainResult.lean`](Papers/arxiv_2602_08297/MainResult.lean): `thm:MainResult`, simultaneous symmetry-breaker families, two-variable examples (`2x + y²`, `x³ - 3x`, `2x + y`), linear/Euclidean equivalence with Margot (`[50Years, Thm. 17.3]`), `thm:FundamentalRegion` (and its generalization to arbitrary finite orthogonal subgroups), and existence of linear base polynomials.
- [`Papers/arxiv_2602_08297/BinPacking.lean`](Papers/arxiv_2602_08297/BinPacking.lean): 0-1 bin packing model `(BP)`, Kronecker product and vectorization equivalence to `(IP)`, block-diagonal item permutations $\hat{M}_\sigma$, bin- and item-permutation Kronecker invariance identities, size boundaries, and the block-preserving subgroup product isomorphism and cardinality.
- [`Papers/arxiv_2602_08297/BinPackingGenerators.lean`](Papers/arxiv_2602_08297/BinPackingGenerators.lean): generated bin-packing symmetry subgroup isomorphism and cardinality, star-transposition generation theorem, missing-factorial witness, 3-class `> 10^10520` size bound, and end-to-end concrete bin-packing witness.

## Correspondence with the Paper

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2602_08297.*`) |
| :--- | :--- |
| `(IP)` (`main.tex:428-443`) | `IntegerProgram`, `IntegerProgram.IsFeasible`, `IntegerProgram.IsOptimal` |
| Definition (Symmetry) (`main.tex:458-468`) | `permMatrixGroup`, `IntegerProgram.IsSymmetry`, `IntegerProgram.symmetryGroup` |
| Definition (Symmetry Breaker) & `(IP')` (`main.tex:476-496`) | `IntegerProgram.IsSymmetryBreaker`, `IntegerProgram.IsOptimalWithConstraint`, `IntegerProgram.isOptimal_of_isOptimalWithConstraint` |
| Polynomial substitution $h(Px)$ (`main.tex:508-514`) | `substMatrix`, `substMatrix_permMatrix`, `polySymmetryBreaker` |
| Theorem `thm:MainResult` (`main.tex:517-543`) | `thm_mainResult`, `exists_isOptimal_in_orbit_forall_polySymmetryBreaker_le_zero` |
| Remark 1: simultaneous family (`main.tex:546-559`) | `thm_mainResult_family`, `isOptimal_of_isOptimalWithConstraint_family` |
| Invariant polynomial & strict breaker note (`main.tex:561-564`) | `polySymmetryBreaker_eq_zero_of_invariant`, `not_isSymmetryBreaker_of_invariant`, `isSymmetryBreaker_polySymmetryBreaker_of_ne` |
| Two-variable Example & Figure 1 (`main.tex:573-615`, `339-424`) | `exampleIP`, `exampleIP_isOptimal_iff`, `exampleIP_symmetryGroup_eq`, `exampleBreaker₁_spec`, `exampleBreaker₂_spec`, `exampleBreaker₃_spec` |
| Remark 2: linear base polynomial & `[50Years, Thm. 17.3]` (`main.tex:618-627`) | `linearBasePoly`, `eval_polySymmetryBreaker_linearBasePoly`, `eval_polySymmetryBreaker_linearBasePoly_le_zero_iff_sq_dist` |
| Definition (Fundamental Region) (`main.tex:638-647`) | `IsFundamentalRegion` |
| Theorem `thm:FundamentalRegion` (`main.tex:650-710`) | `thm_fundamentalRegion`, `isFundamentalRegion_fundamentalCandidate_of_finite`, `fundamentalCandidate_nonempty` |
| Remark 3: existence of linear $h$ (`main.tex:713-719`) | `exists_linear_strictBreakerRegion_nonempty`, `exists_linear_strictBreakerRegion_nonempty_orthogonal` |
| Bin Packing `(BP)` & Kronecker model (`main.tex:727-830`) | `BinPackingInstance`, `BinPackingInstance.IsFeasibleMat`, `kronecker_objective_eq`, `kronecker_capacity_eq`, `kronecker_assignment_eq`, `BinPackingInstance.toIntegerProgram`, `BinPackingInstance.toIntegerProgram_isFeasible_iff` |
| Bin & item symmetry families (`main.tex:832-903`) | `hatPermMatrix`, `kronecker_obj_binPerm`, `kronecker_assign_binPerm`, `kronecker_cap_binPerm`, `binPermSymmetry_mem_symmetryGroup`, `SizeBoundaries`, `blockPreservingSubgroup`, `mem_blockPreservingSubgroup_iff`, `kronecker_obj_itemPerm`, `kronecker_cap_itemPerm`, `kronecker_assign_itemPerm`, `itemPermSymmetry_mem_symmetryGroup` |
| Subgroup product isomorphism & cardinality (`main.tex:1031-1045`) | `binPermSymmetry_comm_itemPermSymmetry`, `blockPreservingSubgroupEquiv`, `card_blockPreservingSubgroup`, `bpSymmetrySubgroupEquiv`, `card_bpSymmetrySubgroup` |
| 3-class benchmark size `> 10^{10520}` (`main.tex:1046-1048`) | `three_class_benchmark_card_gt` |
| Star-transposition generators (`main.tex:1051-1061`) | `closure_star_swaps`, `bpSymmetrySubgroup_eq_closure_generators` |

## Formalization Notes

1. **Missing factorials in the printed bin-packing symmetry counts (`main.tex:1035`, `main.tex:1043`, `arXiv:2602.08297`)**:
   In Subsection 3.4, immediately alongside the product isomorphism
   $S_{i_1,\dots,i_{\ell+1}} \cong \prod_{j=1}^{\ell} S_{i_{j+1}-i_j}$ (`main.tex:1039`), the
   printed text states that there are $\prod_{j=1}^{\ell} (i_{j+1} - i_j)$ permutations of type
   $\mathbf{1}_n \otimes \hat{M}_\sigma$ (`main.tex:1035`) and
   $n!\prod_{j=1}^{\ell} (i_{j+1} - i_j)$ total permutations (`main.tex:1043`), omitting the
   factorial symbol on each block length $(i_{j+1} - i_j)!$. The subsequent numerical example
   ($m = n = 2000$ with block lengths $688, 632, 680$ yielding $> 10^{10520}$ permutations at
   `main.tex:1046-1048`) uses the factorialized count $2000!\cdot 688!\cdot 632!\cdot 680!$.
   We prove the exact cardinalities `card_blockPreservingSubgroup` and `card_bpSymmetrySubgroup`
   with factorials, verify the `> 10^{10520}` lower bound in `three_class_benchmark_card_gt`, and
   provide the concrete witness `missing_factorial_counterexample` ($m = 3$, $n = 1$, equal sizes
   $s = (1, 1, 1)$, single block $[0, 3)$), where the actual subgroup order is $3! = 6$ while the
   unfactorialized product equals $3$.

2. **Closure identity in the proof of `thm:FundamentalRegion` (`main.tex:699-703`, `arXiv:2602.08297`)**:
   The statement of `thm:FundamentalRegion` (`main.tex:653-662`) holds unconditionally and is
   formalized verbatim in `thm_fundamentalRegion` (and generalized to arbitrary finite orthogonal
   subgroups in `isFundamentalRegion_fundamentalCandidate_of_finite`). In the paper's proof, the
   intermediate claim $\overline{PF} = \{y \in \mathbb{R}^n \mid h(Uy) \le h(P^{-1}y)\ \forall U \ne P^{-1}\}$
   at `main.tex:699-703` does not hold in general for nonlinear polynomials because isolated zeros
   of $h(Px) - h(x)$ inside the opposite strict region satisfy the non-strict inequality without
   lying in $\overline{PF}$ (demonstrated by `closure_strictBreakerRegion_ssubset_nonStrict` for
   $h(x, y) = x((x - 1)^2 + (y - 2)^2)((x - 2)^2 + (y - 1)^2)$ and $G = \Pi_2$ at $(1, 2)$). Our
   proof of `thm_fundamentalRegion` avoids this intermediate equality and proves
   $\bigcup_{P \in G} \overline{PF} = \mathbb{R}^n$ directly using the density of the
   non-vanishing locus of nonzero real multivariate polynomials (`dense_mvPolynomial_eval_ne_zero`).

3. **Minor notation and standing-hypothesis clarifications (`arXiv:2602.08297`)**:
   - In `thm:MainResult` (`main.tex:517-543`), existence of an optimal solution relies on `(IP)`
     being feasible (assumed at the start of the proof, `main.tex:531`); `thm_mainResult` makes
     this feasibility hypothesis explicit (`hfeas : ∃ x, ip.IsFeasible x`).
   - In the display `(IP')` (`main.tex:491`), the printed constraint $Ax \ge 0$ is a minor typo for
     $Ax \ge b$ from `(IP)` (`main.tex:432`); `IntegerProgram.IsOptimalWithConstraint` preserves
     `ip.IsFeasible` ($Ax \ge b$, $x \in U^n$).
   - In Subsection 3.3 (`main.tex:867`), the block-constancy index range printed as $j = 0, \dots, \ell$
     corresponds to the $\ell$ blocks $j = 1, \dots, \ell$ (matching `main.tex:875`) and is
     formalized in 0-indexed `Fin ℓ` inside `SizeBoundaries`.
