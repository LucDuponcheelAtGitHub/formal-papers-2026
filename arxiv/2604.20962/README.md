# Sharp Bounds for Covering with Large Cliques and Independent Sets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Veronica Bitonti, Emma Hogan, and Tommy Walker Mackay**, *"Sharp bounds for covering with large cliques and independent sets"* (`arXiv:2604.20962v1`, 2026).

## Formalization Notes

**Paper**: Veronica Bitonti, Emma Hogan, and Tommy Walker Mackay, *"Sharp bounds for covering with large cliques and independent sets"*, `arXiv:2604.20962v1` (2026), https://arxiv.org/abs/2604.20962v1.

None.

## Source & Attribution

- **Title**: *Sharp bounds for covering with large cliques and independent sets*
- **Authors**: Veronica Bitonti, Emma Hogan, and Tommy Walker Mackay (Mathematical Institute, University of Oxford)
- **Copyright**: Copyright © 2026 Veronica Bitonti, Emma Hogan, and Tommy Walker Mackay, retained under the license below.
- **Source**: https://arxiv.org/abs/2604.20962v1 (`arXiv:2604.20962v1`, `math.CO`, 2026-04-22)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided without warranties of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2604_20962/`, `Papers/arxiv_2604_20962.lean`, and `README.md` constitute an AI-generated formalization adapted from the `arXiv:2604.20962v1` LaTeX preprint, translating its mathematical definitions, statements, constructions, and proofs into machine-checked Lean 4 code. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, observations, lemmas, theorems, extremal constructions, and boundary evaluations in `arXiv:2604.20962v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external axiom extensions and zero omitted sections:

1. **Resolution of the Feige–Pauzner Conjecture and Sharp Two-Color Bounds (Sections 1 & 2)**:
   - A nonempty graph $G = (V, E)$ is $(k_1, k_2)$-enabling (`Papers.arxiv_2604_20962.IsBiEnabling`) if every vertex lies in both a $k_1$-clique and a $k_2$-independent set, with minimum vertex count $n(k_1, k_2)$ (`Papers.arxiv_2604_20962.biEnablingOrder`), diagonal specialization `Papers.arxiv_2604_20962.IsEnabling`, and maximum enabling parameter $k(n)$ (`Papers.arxiv_2604_20962.maxEnablingSize`).
   - Boundary formulas $n(1, k_2) = k_2$, $n(k_1, 1) = k_1$, monotonicity of $k(n)$ and $n(k_1, k_2)$, and the balanced $P_4$ blow-up construction (`Papers.arxiv_2604_20962.p4BlowupGraph`).
   - **Theorem 1.2 (`Papers.arxiv_2604_20962.biEnablingOrder_lower_and_eq_of_int`)**: For all $k_1, k_2 \ge 2$,
     $$n(k_1, k_2) \ge \left(\sqrt{k_1 - 1} + \sqrt{k_2 - 1}\right)^2,$$
     with equality whenever $(\sqrt{k_1 - 1} + \sqrt{k_2 - 1})^2$ is an integer, proved via minimax vertex probability measures, linear programming strong duality (`Papers.arxiv_2604_20962.exists_isProbDist_vertexCliqueLoad_le_minimaxCliqueMass`), Sedrakyan's inequality, and an explicit $(g a b, g a^2)$-biregular construction (`Papers.arxiv_2604_20962.biregularEnablingGraph`).
   - **Feige–Pauzner Conjecture 1.1 (`Papers.arxiv_2604_20962.maxEnablingSize_eq_div_four_add_one` and `Papers.arxiv_2604_20962.biEnablingOrder_diag`)**: Unconditionally proved from Theorem 1.2 and `Papers.arxiv_2604_20962.p4BlowupGraph`, establishing $n(k, k) = 4k - 4$ for all $k \ge 2$ and $k(n) = \lfloor n / 4 \rfloor + 1$ for all $n > 0$.

2. **Multicolor Complete Graph Bounds and Affine-Plane Construction (Sections 1, 3, & 4)**:
   - An $r$-edge-coloring of $K_V$ (`SimpleGraph.TopEdgeLabeling V (Fin r)`) is $r$-colored $k$-enabling (`Papers.arxiv_2604_20962.TopEdgeLabeling.IsMulticolorEnabling`) if every vertex lies in a monochromatic $k$-clique of each of the $r$ colors, with minimum order $n_r(k)$ (`Papers.arxiv_2604_20962.multicolorEnablingOrder`) and trivial lower bound $n_r(k) \ge r(k - 1) + 1$ (`Papers.arxiv_2604_20962.trivial_multicolorEnablingOrder_lower_bound`).
   - **Theorem 1.3 (`Papers.arxiv_2604_20962.multicolorEnablingOrder_bounds`)**: For all integers $r, k \ge 2$,
     $$2rk - 2r(r - 1) \le n_r(k) \le 2r(k - 1),$$
     combining the multilinear expectation lower bound (Lemmas 3.1–3.3) with an explicit $(k - 1)$-biregular block coloring on $2r(k - 1)$ vertices (`Papers.arxiv_2604_20962.biregularMulticolorLabeling`, Lemma 3.4).
   - **Open Conjecture 1.4 (`Papers.arxiv_2604_20962.MulticolorEnablingConjectureFor`, `Papers.arxiv_2604_20962.MulticolorEnablingConjecture`)**: Formalizes the authors' open conjecture as a `Prop` predicate asserting that for every $r \ge 2$ there exists $k_0 \ge r$ such that $n_r(k) = 2r(k - 1)$ for all $k \ge k_0$.
   - **Lemma 4.1 (`Papers.arxiv_2604_20962.infinite_multicolorEnablingOrder_succ_lt`)**: Explicit affine-plane slope coloring on $\mathbb{Z}_p \times \mathbb{Z}_p$ (`Papers.arxiv_2604_20962.affineSlopeLabeling`) proving $n_{p + 1}(p) \le p^2 < 2(p + 1)(p - 1)$ for every prime $p$, yielding infinitely many $k$ with $n_{k + 1}(k) < 2(k + 1)(k - 1)$ and ruling out any uniform threshold $k_0$ independent of $r$ (`Papers.arxiv_2604_20962.not_exists_uniform_threshold_multicolorEnablingOrder`).

## Module Guide

| Paper section | Module | Main results |
|:--- |:--- |:--- |
| Section 1 & Conjecture 1.4 | `Papers/arxiv_2604_20962/Defs.lean` | `IsBiEnabling`, `IsEnabling`, `maxEnablingSize`, `biEnablingOrder`, `biEnablingOrder_one_left`, `biEnablingOrder_one_right`, `TopEdgeLabeling.IsMulticolorEnabling`, `multicolorEnablingOrder`, `trivial_multicolorEnablingOrder_lower_bound`, `MulticolorEnablingConjecture` |
| Section 2 (Observation 2.1, Lemmas 2.2–2.5) & Section 3 (Lemma 3.1) | `Papers/arxiv_2604_20962/CliqueOptimization.lean` | `minimaxCliqueMass`, Observation 2.1 (`div_card_le_minimaxCliqueMass`, `minimaxCliqueMass_pos`), Lemma 2.2 (`isClique_support_of_half_lt_minimaxCliqueMass`), Lemma 2.3 (`minimaxCliqueMass_add_le_one_of_disjoint`), Lemma 2.4 (`exists_isProbDist_vertexCliqueLoad_le_minimaxCliqueMass`), Lemma 2.5 (`card_ge_of_disjoint_cliqueFamilies`), Lemma 3.1 (`sum_lt_mul_sub_sum_add_one_nonneg`) |
| Section 1 (Conjecture 1.1, Theorem 1.2) & Section 2 (Lemmas 2.6–2.7) | `Papers/arxiv_2604_20962/TwoColor.lean` | Lemma 2.6 (`sq_sqrt_add_sqrt_le_biEnablingOrder`), Lemma 2.7 (`biregularEnablingGraph`, `exists_fin_isBiEnabling_of_sq_sqrt_add_sqrt_eq`), Theorem 1.2 (`biEnablingOrder_lower_and_eq_of_int`), Feige–Pauzner Conjecture 1.1 (`p4BlowupGraph`, `maxEnablingSize_eq_div_four_add_one`, `biEnablingOrder_diag`), Figure 1 (`biEnablingOrder_three_nine`) |
| Section 1 (Theorem 1.3), Section 3 (Lemmas 3.2–3.4), & Section 4 (Lemma 4.1) | `Papers/arxiv_2604_20962/Multicolor.lean` | Lemma 3.2 (`two_mul_le_sum_inv_minimaxCliqueMass`), Lemma 3.3 (`two_mul_sub_le_multicolorEnablingOrder`), Lemma 3.4 (`biregularMulticolorLabeling`, `multicolorEnablingOrder_le_two_mul_mul_sub_one`), Theorem 1.3 (`multicolorEnablingOrder_bounds`), Lemma 4.1 (`affineSlopeLabeling`, `infinite_multicolorEnablingOrder_succ_lt`), Figures 2 & 3 (`multicolorEnablingOrder_three_three_bounds`, `multicolorEnablingOrder_four_three_le_nine`) |
| Umbrella export | `Papers/arxiv_2604_20962.lean` | Re-exports all modules of `arXiv:2604.20962v1` |
