# Generalized Short Monochromatic Odd Cycles (`arXiv:2609.17773`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, module system) formalization of all definitions, lemmas, and theorems in Sammy Luo and Zixuan Xu, *Generalized short monochromatic odd cycles* (`arXiv:2609.17773`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Generalized short monochromatic odd cycles*
- **Author(s)**: Sammy Luo, Zixuan Xu
- **Copyright**: Copyright © 2026 Sammy Luo, Zixuan Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.17773 (`arXiv:2609.17773v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every mathematical definition, lemma, and theorem across Sections 1–4 of `main.tex` (together with the TikZ constructions in `fig:Brn` and `fig:blowup`) is formalized in full inside `namespace Papers.arxiv_2609_17773` under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- Section 5 (`Concluding remarks`) contains only informal remarks and open comparison questions without numbered theorems or lemmas.

## Module Map

### Reusable Library Module (`PaperLib`)

- `PaperLib.Combinatorics.SpectralGraph.LovaszThetaSpectral`:
  Defines the Lovász Gram feasible set `SimpleGraph.lovaszGramSet`, characterizes it via real orthonormal representations (`SimpleGraph.mem_lovaszGramSet_iff_exists_isOrthonormalRep`), proves the orthonormal infimum formula (`SimpleGraph.lovaszTheta_eq_sInf_isOrthonormalRep`), proves the maximum-eigenvalue SDP characterization of $\vartheta(\overline{G})$ (`SimpleGraph.maxEigenvalue_le_lovaszTheta_compl`, `SimpleGraph.exists_mem_lovaszGramSet_maxEigenvalue_eq_lovaszTheta_compl`, `SimpleGraph.lovaszTheta_compl_eq_sSup_maxEigenvalue`), derives induced coloring spectral bounds (`SimpleGraph.maxEigenvalue_induce_le_of_colorable`), proves union submultiplicativity and edge-covering product lower bounds (`SimpleGraph.lovaszTheta_compl_sup_le`, `SimpleGraph.card_le_prod_lovaszTheta_compl`, `SimpleGraph.card_le_prod_lovaszTheta_compl_labelGraph`), and verifies complete-graph and 3-vertex separation witnesses.

### Paper Modules (`Papers.arxiv_2609_17773`)

- `Papers.arxiv_2609_17773.Defs`:
  Closed graph balls $B_G(v, \rho)$ (`closedBallVerts`, `closedBall`), connectedness and diameter bound $\mathrm{diam}(B_G(v, \rho)) \le 2\rho$, local-to-global finite colorability (`colorable_of_forall_closedBall_colorable`), the Erdős–Graham odd-cycle Ramsey length $L(k)$ (`oddCycleRamseyLen`), the generalized chromatic-diameter Ramsey length $L_r(k)$ (`chromaticDiamRamsey`), threshold/attainment characterizations, and the $r = 2$ subgraph-to-odd-cycle equivalence (`hasSmallHighChromaticSubgraph_two_iff_hasOddCycleAtMost`, `oddCycleRamseyLen_le_two_mul_add_one`).
- `Papers.arxiv_2609_17773.SpectralUpperBound`:
  Chebyshev polynomial bounds on $[-1, 1]$ and $[1, \infty)$, local chromatic-number eigenvalue bound (`maxEigenvalue_induce_le_of_chromaticNumber`, `maxEigenvalue_subgraph_le_of_chromaticNumber`), polynomial localization on radius-$\rho$ balls (`aeval_lovaszGram_mulVec_single_eq_induce`), trace bound $\mathrm{tr}(p(M)^2) \le |V|$ (`trace_sq_aeval_lovaszGram_le`), Chebyshev bound on $\vartheta(\overline{G})$ (`lovaszTheta_compl_le_chebyshev_bound`), and upper bounds `exists_highChromatic_smallDiam_of_edgeLabeling`, `chromaticDiam_upper_bound_general`, `chromaticDiamRamsey_upper_bound`, `chromaticDiamRamsey_upper_bound_exists`, and `chromaticDiamRamsey_isBigO`.
- `Papers.arxiv_2609_17773.BraceletLowerBound`:
  The bracelet graph $B_{r,n}$ (`braceletAdj`, `braceletGraph`), neighbor/block/shift characterizations, graph isomorphisms $B_{2,n} \simeq C_{2n+1}$ (`braceletGraph_two_iso_cycleGraph`) and $B_{r,1} \simeq K_{r+1}$ (`braceletGraph_one_iso_top`), vertex-deletion $r$-colorability (`colorable_braceletGraph_erase`), exact chromatic number $\chi(B_{r,n}) = r + 1$ (`chromaticNumber_braceletGraph`), and diameter lower bound via homomorphisms into $B_{r,n}$ (`le_diam_of_hom_braceletGraph`).
- `Papers.arxiv_2609_17773.RootedBraceletDecomp`:
  Rooted bracelet decompositions (`HasRootedBraceletDecomp`), isomorphism and color-permutation transport, the $k = 1$ base case (`hasRootedBraceletDecomp_one`), and the inductive blowup lemma (`hasRootedBraceletDecomp_succ`) sending an $(r; n_1, \dots, n_k)$-RBD of $K_{r^k+1}$ to an $(r; n_1+1, n_2, \dots, n_k, 2n_1)$-RBD of $K_{r^{k+1}+1}$.
- `Papers.arxiv_2609_17773.DayJohnsonLowerBound`:
  Bridge from $(r; n_1, \dots, n_k)$-RBDs to $L_r(k)$ (`le_chromaticDiamRamsey_of_hasRootedBraceletDecomp`), the iterative Day–Johnson parameter sequence (`djStep`, `djSeq`, `hasRootedBraceletDecomp_djSeq`), potential analysis (`chromaticDiamRamsey_ge_two_pow_of_le`), and explicit and asymptotic lower bounds `chromaticDiamRamsey_lower_bound_explicit` and `chromaticDiamRamsey_lower_bound_omega`.
- `Papers.arxiv_2609_17773.MainResults`:
  Exact $r = 2$ parity and identity $L(k) = 2 L_2(k) + 1$ (`oddCycleRamseyLen_eq_two_mul_add_one`), $r = 2$ odd-cycle upper bounds (`exists_oddCycleAtMost_of_edgeLabeling`, `oddCycleRamseyLen_upper_bound`), combined two-sided bounds (`chromaticDiamRamsey_two_sided_bounds`), intended-domain non-vacuity (`exists_highChromatic_smallDiam_nonvacuity`), exact small evaluations $L_2(1) = 1$ and $L(1) = 3$, and a concrete witness for $B_{3,3}$ (`braceletGraph_three_three_witness`).
- `Papers.arxiv_2609_17773` (`Papers/arxiv_2609_17773.lean`):
  Umbrella entry module publicly re-exporting all paper modules.

## Source Correspondence

| Paper Reference | Formalization |
| :--- | :--- |
| Problem 1.1 ($L(k)$) | `oddCycleRamseyLen` (`Defs.lean`) |
| Problem 1.2 ($L_r(k)$) | `chromaticDiamRamsey` (`Defs.lean`) |
| Section 1 ($r = 2$ equivalence) | `hasSmallHighChromaticSubgraph_two_iff_hasOddCycleAtMost`, `oddCycleRamseyLen_eq_two_mul_add_one` |
| Theorem 1.3 ($L_r(k) = O(k^{3/2} r^{k/2} \log r)$) | `chromaticDiamRamsey_upper_bound`, `chromaticDiamRamsey_upper_bound_exists`, `chromaticDiamRamsey_isBigO` |
| Theorem 1.4 (general $(1+\delta) r^k$ upper bound & $r = 2$) | `exists_highChromatic_smallDiam_of_edgeLabeling`, `chromaticDiam_upper_bound_general`, `exists_oddCycleAtMost_of_edgeLabeling`, `oddCycleRamseyLen_upper_bound` |
| Theorem 1.5 ($L_r(k) \ge 2^{\Omega(\sqrt{\log k})}$) | `chromaticDiamRamsey_lower_bound_explicit`, `chromaticDiamRamsey_lower_bound_omega` |
| Section 2 (balls $B_G(v,\rho)$) | `closedBallVerts`, `closedBall`, `diam_closedBall_le`, `colorable_of_forall_closedBall_colorable` |
| Definitions 2.1–2.2 & Lemmas 2.3–2.5 ($\vartheta(\overline{G})$) | `SimpleGraph.IsOrthonormalRep`, `SimpleGraph.lovaszGramSet`, `SimpleGraph.lovaszTheta_compl_eq_sSup_maxEigenvalue`, `SimpleGraph.lovaszTheta_compl_top_eq_card`, `SimpleGraph.lovaszTheta_compl_sup_le`, `SimpleGraph.card_le_prod_lovaszTheta_compl_labelGraph` |
| Section 2.2 (Chebyshev polynomials $T_\rho$) | `chebyshevT_eval_abs_le_one`, `chebyshevT_eval_eq_rpow_of_one_le`, `chebyshevT_eval_ge_half_pow_of_one_le` |
| Lemma 3.1 (`lem:local-r`) | `maxEigenvalue_induce_le_of_chromaticNumber`, `maxEigenvalue_subgraph_le_of_chromaticNumber` |
| Lemma 3.2 (`lem:poly-local`) | `aeval_lovaszGram_mulVec_single_eq_induce` |
| Lemma 3.3 (`lem:trace`) | `trace_sq_aeval_lovaszGram_le` |
| Lemma 3.4 (`lem:cheb`) | `lovaszTheta_compl_le_chebyshev_bound` |
| Definition 4.1 & Figure 1 ($B_{r,n}$, $B_{3,3}$) | `braceletGraph`, `braceletGraph_two_iso_cycleGraph`, `chromaticNumber_braceletGraph`, `braceletGraph_three_three_witness` |
| Section 4 ($(r; n_1, \dots, n_k)$-RBD) | `HasRootedBraceletDecomp`, `le_diam_of_hom_braceletGraph`, `le_chromaticDiamRamsey_of_hasRootedBraceletDecomp` |
| Lemma 4.2 & Figure 2 (`lem:induct`) | `hasRootedBraceletDecomp_succ` |
| Section 4 (Day–Johnson sequence) | `djStep`, `djSeq`, `hasRootedBraceletDecomp_djSeq`, `chromaticDiamRamsey_ge_two_pow_of_le` |

## Formalization Notes

**Source**: Sammy Luo and Zixuan Xu, *Generalized short monochromatic odd cycles* (`arXiv:2609.17773`).
