# Theoretical Challenges in Learning for Branch-and-Cut

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Theoretical Challenges in Learning for Branch-and-Cut** by Hongyu Cheng
and Amitabh Basu (`arXiv:2601.23249v1`).

## Source & Attribution

- **Title**: *Theoretical Challenges in Learning for Branch-and-Cut*
- **Author(s)**: Hongyu Cheng, Amitabh Basu
- **Copyright**: Copyright © 2026 Hongyu Cheng, Amitabh Basu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.23249 (`arXiv:2601.23249v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, proposition, theorem, remark, and concrete mixed-integer
linear programming (MILP) construction in Sections 1–5 of `arXiv:2601.23249v1` is formalized in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero
`megatheorem` axioms, and zero open-conjecture hypotheses. All paper-specific definitions, lemmas,
theorems, and instances reside inside `namespace Papers.arxiv_2601_23249`.

## Section-to-Module Mapping

| Paper section | Lean module | Mathematical contents |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2601_23249/Preliminaries.lean` | MILP instances $I = (A, \mathbf{b}, \mathbf{c}, n_1)$, LP/MIP feasible sets, $0$–$1$ and pure binary MILPs, root cutting planes, LP bound improvements, efficacy $\phi_{\mathrm{eff}}$ and objective parallelism $\phi_{\mathrm{par}}$, score-based policies $\pi_{\mathrm{Score}, \tau}$, and strong branching $\mathrm{Score}_{\mathrm{SB}}$ / $\pi_{\mathrm{SB}}$. |
| Section 2.3 | `Papers/arxiv_2601_23249/BranchAndBound.lean` | Exact best-bound queue B&B execution (`bbTreeNodes`, `bbInternalNodes`, `bbTreeSize`), lattice-box termination, full-binary node-count identities, best-bound dive chains, and minimum fractional B&B tree size `minBBTreeSize` ($|\mathcal{T}(I; \mathcal{C})|$). |
| Sections 3.1, 5.1.1 & 5.1.2 | `Papers/arxiv_2601_23249/CutSuboptimality.lean` | Two-variable MIP root ranking reversal between LP bound improvement and convex proxy scores (`toy_cut_mismatch_opposite_ranking`), and the $m$-block $0$–$1$ gadget proving $2m + 1$ vs. $1 + 6(2^{\lfloor m/9 \rfloor} - 1)$ strong branching tree size for efficacy vs. LP bound improvement (`global_cut_eff_vs_improve`). |
| Sections 3.2 & 5.1.3 | `Papers/arxiv_2601_23249/CutPerturbation.lean` | Product-gadget variable-disjunction lower bound $2^{m+1} - 1$ (`product_gadget`), disjoint-triangle MILP separating minimum tree sizes $1$ vs. $2^{\lfloor n/3 \rfloor + 1} - 1$ under $\varepsilon'$-perturbed root cut right-hand sides (`cut_stability_gap`), and root proxy-score proximity (`cut_proxy_proximity_gap`). |
| Section 5.2.1 | `Papers/arxiv_2601_23249/BranchingGadget.lean` | Auxiliary triangle-packing polyhedron (`triangle_pack`), binary packing MILPs, the $5n$-variable packing gadget family $I_n$ and scaled family $\widetilde I_n(\alpha)$, and block-separability of node regions, LP values, optimizers, and bound improvements. |
| Section 5.2.1 | `Papers/arxiv_2601_23249/BlockValues.lean` | Single-block LP optimal values and solutions under variable fixings (`block_values`), reachable-node $p_i$-integrality and universal child feasibility, mixed-integer optimum $\mathrm{OPT}(I_n) = n(M + 20)$, strong branching tree size $|\mathcal{T}_{\pi_{\mathrm{SB}}}(I_n)| = 2n + 1$ (`sb_tree_size_InK`), and $y_{i,1}$-prefix nodes. |
| Sections 4.1, 5.2.2 & 5.2.3 | `Papers/arxiv_2601_23249/ScoreInstability.lean` | Exponential tree-size blowup $2n + 1$ vs. $\ge 2^{n+1} - 1$ from $\varepsilon$-uniform score perturbations (`exp_gap_imitation`) and from tie-breaking alone under identical capped strong branching scores (`tiebreak_instability`). |
| Sections 4.2 & 5.2.4 | `Papers/arxiv_2601_23249/DeviationSensitivity.lean` | Strong-branching rollout deviation count (`HasKDeviationsAlongSB`), exponential tree-size growth $\ge 2^{k+1}(n/7)$ from $k$ strong-branching deviations (`k_deviation_linear_gap`), and linear-in-$k'$ separation under own-rollout deviations across $0 \le k' \le 2^n - 1$ (`own_rollout_deviation_gap`). |
| Umbrella | `Papers/arxiv_2601_23249.lean` | Top-level re-export of all modules for `arXiv:2601.23249v1`. |
