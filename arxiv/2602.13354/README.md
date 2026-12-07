# Formalization of `arXiv:2602.13354v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Gang Chen, Wenhua Zhao**, *"An affirmative answer to a question on connectivity of $p$-subgroup posets with irreducible characters"* (`arXiv:2602.13354v1`, 13 February 2026), resolving Question 2 of Meng–Yang (`arXiv:2512.22410v1`).

## Overview & Module Map

All declarations live inside `namespace Papers.arxiv_2602_13354` (universe-polymorphic over `G : Type u` with `[Group G] [Finite G]`) and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- [`CharacterBridge.lean`](Papers/arxiv_2602_13354/CharacterBridge.lean): normalized complex character inner product `charInner`, simple `FDRep` realizations (`TauCeti.irreducibleCharacters ℂ H`), and constituent interpolation/transitivity (`exists_intermediate_constituent`, `charInner_res_trans_ne_zero`).
- [`MackeyAndCenter.lean`](Papers/arxiv_2602_13354/MackeyAndCenter.lean): Frobenius reciprocity (`charInner_indFDRep_eq_res`), unified Mackey double-coset inner-product lower bound (`charInner_res_ind_ne_zero_of_charInner_inf_ne_zero`, via `TauCeti.characterPairing_ind_ind_mackey`), unique irreducible constituent over central subgroups (`existsUnique_constituent_of_le_center`), and abelian irreducible character count (`card_irreducibleCharacters_eq_card_of_isMulCommutative`).
- [`SubgroupCharPoset.lean`](Papers/arxiv_2602_13354/SubgroupCharPoset.lean): the poset $\Gamma_{p,e}(G)$ (`SubgroupCharPoset`), comparability graph (`comparabilityGraph`), connected components $\pi_0(\Gamma_{p,e}(G))$ (`piZero`), Meng–Yang Lemma 5 (`card_piZero_le_of_surjective_monotone`), and the intersection subgroup $I = \bigcap_{|H| = p^{e+1}} H$ (`intersectionOrderSucc`).
- [`ChainConnectivity.lean`](Papers/arxiv_2602_13354/ChainConnectivity.lean): induction–restriction constituent bridges (`exists_irr_above_of_le`, `exists_irr_below_of_le`), **Theorem 2.1** (`connectedInPoset_of_charInner_inf_ne_zero`), and **Theorem 2.2** (`connectedInPoset_of_chain_charInner_iInf_ne_zero`).
- [`Connectivity.lean`](Papers/arxiv_2602_13354/Connectivity.lean): **Lemma 2.1** (`piZero_eq_range_of_le_card`) and **Theorem 2.3** (`card_inf_center_le_card_piZero_le_card_irr` and `posetIsConnected_iff_intersectionOrderSucc_eq_bot`).
- [`Witnesses.lean`](Papers/arxiv_2602_13354/Witnesses.lean): non-abelian $2$-group witnesses (`DihedralGroup 4` for $e = 0, 1$ and `DihedralGroup 8` for $e = 2$) instantiating Lemma 2.1 and Theorems 2.1–2.3, together with compiling counterexamples (`dihedral3_counterexample_theorems_2_1_and_2_2` and `dihedral3_counterexample_theorem_2_2_chain` on `DihedralGroup 3`, $p = 2, e = 0$) documenting the omitted local `IsPGroup p G` hypothesis in Theorems 2.1 and 2.2.

## Scope

Formalizes all four formal results of Section 2 of `arXiv:2602.13354v1` (Lemma 2.1, Theorem 2.1, Theorem 2.2, and Theorem 2.3), together with the cited prerequisite lemmas (Meng–Yang Lemma 4, Meng–Yang Lemma 5, Mackey's formula, and Frobenius reciprocity). Whereas Section 1 (lines 225–228) introduces $G$ as a general finite group and Lemma 2.1 and Theorem 2.3 explicitly assume that $G$ is a finite $p$-group, Theorems 2.1 and 2.2 omit this local $p$-group hypothesis; the formalization includes `(hG : IsPGroup p G)` explicitly and records compiling counterexamples without it in [Formalization Notes](#formalization-notes) and [`Witnesses.lean`](Papers/arxiv_2602_13354/Witnesses.lean).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source `An_affirmative_answer.tex` (`arXiv:2602.13354v1`, 13 February 2026) during formalization.

### 1. Omitted Finite $p$-Group Hypothesis in Theorems 2.1 and 2.2

- **Location**: `An_affirmative_answer.tex`, Section 2, Theorem 2.1 (lines 272–289) and Theorem 2.2 (lines 297–341).
- **Statement in source**:
  - Theorem 2.1 states: *"Let $H, K \in \mathcal{S}_{p,e}(G)$, $\alpha \in \mathrm{Irr}(H)$, and $\beta \in \mathrm{Irr}(K)$ such that $[\alpha_{H \cap K}, \beta_{H \cap K}] \ne 0$. Then $(H, \alpha)$ is connected with $(K, \beta)$ in $\Gamma_{p,e}(G)$."*
  - Theorem 2.2 states: *"Suppose that $L_0, L_1, L_2 \ldots L_n, L_{n+1} \in \mathcal{S}_{p,e}(G)$. For each $j$, set $K_j = \bigcap_{i=0}^j L_i$. Let $\alpha_0 \in \mathrm{Irr}(L_0)$, $\alpha_{n+1} \in \mathrm{Irr}(L_{n+1})$ satisfying $[(\alpha_0)_{K_{n+1}}, (\alpha_{n+1})_{K_{n+1}}] \ne 0$. Then $(L_0, \alpha_0)$ is connected with $(L_{n+1}, \alpha_{n+1})$ in $\Gamma_{p,e}(G)$."*
- **Issue**: Section 1 sets $p$ prime and $e \ge 0$ as standing assumptions (line 225) and introduces $G$ as a general finite group (*"Let $G$ be a finite group"*, line 228). Unlike Lemma 2.1 (line 263) and Theorem 2.3 (line 350), which explicitly assume *"Let $G$ be a finite $p$-group"*, Theorems 2.1 (line 273) and 2.2 (line 298) omit this local $p$-group hypothesis even though the proof of Theorem 2.1 (line 286) concludes $(H, \alpha) \le (G, \omega) \ge (K, \beta)$, which requires $G \in \mathcal{S}_{p,e}(G)$ and hence that $G$ is a $p$-group. Under the Section 1 standing assumptions alone, both Theorem 2.1 and Theorem 2.2 are false.
- **Counterexamples (`dihedral3_counterexample_theorems_2_1_and_2_2` and `dihedral3_counterexample_theorem_2_2_chain` in [`Witnesses.lean`](Papers/arxiv_2602_13354/Witnesses.lean))**:
  Let $G = D_3 \cong S_3$ (`DihedralGroup 3`, $|G| = 6$), $p = 2$, and $e = 0$, which satisfy all Section 1 standing assumptions (lines 225–228). Let $H = \langle sr_0 \rangle$ and $K = \langle sr_1 \rangle$ be two distinct reflection subgroups of order $2$:
  1. $H, K \in \mathcal{S}_{2,0}(D_3)$ because $|H| = |K| = 2 = 2^{0+1} > 2^0$.
  2. Taking the trivial characters $\alpha = 1_H \in \mathrm{Irr}(H)$ and $\beta = 1_K \in \mathrm{Irr}(K)$, we have $[\alpha_{H \cap K}, \beta_{H \cap K}] = [1_{H \cap K}, 1_{H \cap K}] = 1 \ne 0$. Similarly, for Theorem 2.2 at $n = 1$, the chain $(L_0, L_1, L_2) = (H, H, K)$ with $K_2 = \bigcap_{i=0}^2 L_i = H \cap K$ and trivial characters $\alpha_0 = 1_{L_0}, \alpha_2 = 1_{L_2}$ satisfies $[(\alpha_0)_{K_2}, (\alpha_2)_{K_2}] = 1 \ne 0$.
  3. Every $2$-subgroup $M \le D_3$ with $|M| > 2^0 = 1$ has order dividing $|D_3| = 6$, hence $|M| = 2$. Consequently, $\Gamma_{2,0}(D_3)$ has no strict order relations $x < y$, so its comparability graph has no edges between distinct elements and $(H, \alpha)$ is **not** connected to $(K, \beta)$ (nor is $(L_0, \alpha_0)$ connected to $(L_2, \alpha_2)$) in $\Gamma_{2,0}(D_3)$.
- **Formalization repair**: Theorems 2.1 (`connectedInPoset_of_charInner_inf_ne_zero`) and 2.2 (`connectedInPoset_of_chain_charInner_iInf_ne_zero`) in [`ChainConnectivity.lean`](Papers/arxiv_2602_13354/ChainConnectivity.lean) include the explicit hypothesis `(hG : IsPGroup p G)` (alongside `[Finite G]`), under which both proofs hold verbatim.

## Source & Attribution

- **Title**: *An affirmative answer to a question on connectivity of $p$-subgroup posets with irreducible characters*
- **Authors**: Gang Chen, Wenhua Zhao
- **Source & Version**: `arXiv:2602.13354v1` (13 February 2026), https://arxiv.org/abs/2602.13354
- **Copyright**: Copyright © 2026 Gang Chen, Wenhua Zhao
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty Disclaimer**: Provided as-is without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation & Modification Notice**: This directory and its `.lean` files constitute an AI-generated Lean 4 formalization adapted from `An_affirmative_answer.tex`, translating the mathematical definitions, theorem statements, and proofs into formal Lean 4 code.
- **Non-Endorsement Notice**: No endorsement of this formalization by the original authors (Gang Chen, Wenhua Zhao) or by arXiv is implied.
