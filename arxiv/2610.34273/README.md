# Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds (`arXiv:2610.34273`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Huanyi Zhou**, *Asymptotic Rank of Weighted Graph Tensors via
Completely Positive Bounds*, https://arxiv.org/abs/2610.34273 (`arXiv:2610.34273`).

All definitions, lemmas, propositions, theorems, and corollaries of the paper are formalized in
`namespace Papers.arxiv_2610_34273` without `sorry`, `admit`, or `native_decide`, unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) alone, with zero external
megatheorem axioms. Both supporting geometric/combinatorial foundations — the Lovász–Saks–Schrijver
general-position orthogonal representation theorem for `k`-connected graphs (Appendix B) and the
polynomial-precision weak-validity to weak-membership oracle reduction for well-bounded centered
convex bodies (Section 5.4) — are proved unconditionally in reusable `PaperLib` modules.

## Source & Attribution

- **Title**: *Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds*
- **Author(s)**: Huanyi Zhou
- **Copyright**: Copyright © 2026 Huanyi Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.34273 (`arXiv:2610.34273`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2610_34273/Defs.lean`: Section 2 & Appendix A preliminaries — tensor arrays,
  Kronecker sum/product, restrictions, partial direct sums, leg permutations, degenerations
  (`lem_degeneration_asymptotic`, `lem_rational_specialization`), Strassen asymptotic spectra
  (`thm_spectral_duality`), conic strong duality (`thm_conic_strong_duality`), flattening rank
  (`lem_flattening_properties`), weighted graph tensors `WT(Q)`, graph tensors `GT_q(G)`,
  multiplicative edge pairing (`lem_graph_multiplicative`), base independence
  (`cor_base_independence`), spectral edge weights (`lem_edge_weights`), weighted/unweighted graph
  and edge exponents (`Γ_F(W)`, `Γ_F(G)`), cuts (`MaxCut`, `MinCut`), and the weighted spectral
  formula (`lem_weighted_spectral_formula`).
- `Papers/arxiv_2610_34273/CutBounds.lean`: Appendix A — weighted cut flattenings
  (`lem_cut_flattening`) and weighted maximum-cut lower bounds (`prop_cut`).
- `Papers/arxiv_2610_34273/Separation.lean`: Section 3.1–3.2 — polynomial multiplication tensors
  `polyMulTensor`, asymptotic rank of polynomial multiplication (`lem_polynomial_rank`), and
  simultaneous leg separation (`thm_separation`).
- `Papers/arxiv_2610_34273/Entropy.lean`: Section 3.3 — Shannon entropy, multinomial asymptotics,
  and the entropy inequality for aligned partial direct sums (`cor_entropy`).
- `Papers/arxiv_2610_34273/SpectralProfile.lean`: Section 4.1–4.2 — symmetric spectral profiles
  `symmetricSpectralProfile`, basic profile properties (`lem_profile_basic`), and binary-splitting
  coordinates (`lem_binary_splitting`).
- `Papers/arxiv_2610_34273/ProfileConcavity.lean`: Section 4.2 — two-block polynomial degeneration
  (`lem_concavity_degeneration`) and discrete concavity (`lem_concavity`).
- `Papers/arxiv_2610_34273/ProfileTripling.lean`: Section 4.3 — middle polynomial block
  `middlePolyBlock`, three-sector polynomial degeneration (`lem_tripling_degeneration`), and the
  shifted tripling inequality (`lem_tripling`).
- `Papers/arxiv_2610_34273/CompleteGraph.lean`: Section 4.4–4.5 & Section 1 — diagonal growth
  (`lem_diagonal_growth`), the complete graph bound (`thm_complete_graph_bound`, `thm_main`),
  maximum-cut equality for even complete graphs (`cor_even_cliques`), and edge exponents below two
  thirds (`cor_two_thirds`).
- `Papers/arxiv_2610_34273/WeightedCP.lean`: Section 5.1–5.2 — quadratic spectral constraint
  (`lem_quadratic_spectral_constraint`), completely positive covering bound `U_CP(W)`, and
  covering/copositive conic duality (`prop_cp_duality`).
- `Papers/arxiv_2610_34273/PathAndSDP.lean`: Section 5.3–5.4 — spectral triangle inequalities
  (`lem_spectral_triangle`), path-strengthened completely positive bound `U_CP^Δ(W)`, weighted and
  unweighted graph tensor bounds (`thm_weighted_cp`, `thm_weighted_main`, `cor_intro_graph`), and
  the Goemans–Williamson SDP covering bound (`prop_sdp_gw`).
- `Papers/arxiv_2610_34273/ConicComparison.lean`: Section 5.5 — path-strengthened semidefinite
  bound `U_SDP^Δ(W)`, equality of strengthened bounds in orders `2 ≤ n ≤ 4`
  (`prop_small_order_path_equality`), and complete-graph / five-cycle cone separations
  (`prop_cone_comparison_examples`).
- `Papers/arxiv_2610_34273/CPHardness.lean`: Section 5.4 — Motzkin–Straus identity, weak-membership
  oracle reductions, and NP-hardness of evaluating `U_CP(W)` to prescribed relative accuracy
  (`prop_cp_hardness`, `prop_cp_hardness_evaluator`).
- `Papers/arxiv_2610_34273/Applications.lean`: Section 6.1–6.2 — rectangular matrix multiplication
  exponent `ω_F(a, b, c)` as a weighted triangle and the `Ψ(a, b, c)` bound (`prop_rectangular_cp`),
  plus exactness on bipartite-support weight matrices (`prop_bipartite_weighted`).
- `Papers/arxiv_2610_34273/OddCycles.lean`: Section 6.3 — odd-cycle chord-pairing inequality, exact
  odd-cycle max-cut, and `U_CP^Δ(C_m) = U_SDP^Δ(C_m) = m^2 / (m + 1)` (`thm_odd_cycle_cp`).
- `Papers/arxiv_2610_34273/IndependentBlowup.lean`: Section 6.4 (part 1) — independent blowups
  `H[s_1, ..., s_k]` and the independent-blowup identity (`prop_independent_blowup`).
- `Papers/arxiv_2610_34273/Multipartite.lean`: Section 6.4 (part 2) — complete multipartite graphs
  `K_{s_1, ..., s_k}` and exact/upper CP bounds (`thm_multipartite_cp`).
- `Papers/arxiv_2610_34273/ApplicationsGraphs.lean`: Section 6.5–6.6 — split and complete split
  graphs `J_{a, b}` (`thm_split_cp`) and wheel graphs `W_m` (`thm_wheel_cp`).
- `Papers/arxiv_2610_34273/MultigraphOrthogonal.lean`: Appendix B (part 1) — multigraph line graphs,
  integral general-position orthogonal representations (`lem_integral_orthogonal`), and
  spanning-tree diagonal restrictions (`lem_tree_diagonal`).
- `Papers/arxiv_2610_34273/SubrankMinCut.lean`: Appendix B (part 2) — binary multigraph minimum-cut
  formula (`lem_multigraph_mincut`) and weighted minimum-cut asymptotic subrank equality
  `log_2 aQ_F(WT(Q)) = MinCut(W)` (`thm_mincut_subrank`).
