# Products of Co-Sober Spaces Need Not Be Co-Sober (`arXiv:2610.14434v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Xiaoquan Xu** and **Wei Ji**, *Products of co-sober spaces need not be co-sober*, `arXiv:2610.14434v1` (2026).

## Source & Attribution

- **Title**: *Products of co-sober spaces need not be co-sober*
- **Authors / Creators**: Xiaoquan Xu (School of Computer Information Engineering, Nanchang Institute of Technology) and Wei Ji (School of Mathematics and Statistics, Guilin University of Technology)
- **Source**: [https://arxiv.org/abs/2610.14434v1](https://arxiv.org/abs/2610.14434v1) (`arXiv:2610.14434v1`, posted 2026-10-10; MSC 2020: `54B10`, `54D10`, `54D30`, `06B35`)
- **Copyright**: Copyright © 2026 Xiaoquan Xu, Wei Ji; retained under the Creative Commons Attribution 4.0 International license.
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)). The original work is provided without warranties of any kind per Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0.
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2610_14434/`, the umbrella file `Papers/arxiv_2610_14434.lean`, and the accompanying documentation files `README.md` constitute an AI-generated formalization adapted from the source preprint `arXiv:2610.14434v1`.
- **Non-Endorsement Notice**: No endorsement of this adaptation by the original authors is implied.

## Mathematical Scope

Every definition, lemma, proposition, theorem, corollary, and mathematical remark in `arXiv:2610.14434v1` (Sections 2–7) is formalized and proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero additional axioms, and zero open-conjecture or conditional hypotheses. In particular, Kovář's $\omega$-MAD realization of van Douwen's countable compact Fréchet–Urysohn anti-Hausdorff $\mathrm{KC}$-space (Lemma 5.1) and the sharpness counterexample for Remark 5.2 are constructed from first principles under standard Lean axioms rather than assumed as external inputs.

## Mathematical Overview

Escardó, Lawson, and Simpson introduced **co-sobriety** as an order-topological counterpart to sobriety in the setting of the Hofmann–Mislove theorem: a $T_0$-space $X$ is *co-sober* if every $k$-irreducible nonempty compact saturated subset $K \in \mathrm{K\text{-}Irr}(X)$ is the upward specialization saturation $\uparrow x$ of a (necessarily unique) point $x \in X$. In a $T_1$-space, every subset is saturated and $\uparrow x = \{x\}$, so co-sobriety means that all $k$-irreducible compact subsets are singletons.

Xu and Zhao (`Topology Appl.` 301 (2021), Question 9.8) asked whether an arbitrary product of co-sober spaces must be co-sober. Xu and Ji answer this negatively already for binary products and squares:

1. **Co-finite modification and product criterion (Sections 3–4)**: For a closed subset $A$ of a $T_1$-space $(X, \tau)$, the modified topology $\tau_A = \tau_{\mathrm{cof}} \cup \{U \in \tau : U \cap A = \varnothing\}$ is compact (when $A \neq \varnothing$) and $T_1$, preserves the Fréchet–Urysohn and anti-Hausdorff properties, and satisfies
   $$\mathrm{K\text{-}Irr}(X, \tau_A) = \{\{a\} : a \in A\} \cup \{K \in \mathrm{K\text{-}Irr}(X, \tau) : K \cap A = \varnothing\}.$$
   When $A, B \subseteq X$ are disjoint nonempty closed sets meeting every non-singleton member of $\mathrm{K\text{-}Irr}(X, \tau)$, both $(X, \tau_A)$ and $(X, \tau_B)$ are compact $T_1$ co-sober spaces, while $\tau_A \vee \tau_B = \tau$ embeds $(X, \tau)$ as the diagonal of $(X, \tau_A) \times (X, \tau_B)$, making the product non-co-sober whenever $\mathrm{K\text{-}Irr}(X, \tau)$ contains a non-singleton set.
2. **Kovář–van Douwen realization, scope sharpness, and binary counterexample (Section 5)**: Using an $\omega$-nowhere-MAD family on $\mathbb{N}$ and Kovář's proper-closed-set construction, there exists a countably infinite, compact, Fréchet–Urysohn, anti-Hausdorff $\mathrm{KC}$-space $(M, \tau)$ whose only non-singleton $k$-irreducible compact subset is $M$ itself (whereas a modified countably infinite space shows that compactness, Fréchet–Urysohn, $\mathrm{US}$, and anti-Hausdorffness alone do not force this classification). Applying the product criterion to two distinct singletons $A = \{a\}$ and $B = \{b\}$ in $M$ yields two countable, compact, Fréchet–Urysohn, $T_1$, anti-Hausdorff, co-sober spaces whose binary product is not co-sober.
3. **Square counterexample and non-reflectivity of $\mathbf{CoSob}$ (Section 6)**: Adjoining a countably infinite co-finite core $R = \mathbb{N}$ to disjoint copies of the two factors via $Z = P \sqcup Q \sqcup R$ produces a single countable, compact, Fréchet–Urysohn, $T_1$, anti-Hausdorff, co-sober space $Z$ whose square $Z^2$ (and every power $Z^I$ for $|I| \ge 2$) is not co-sober. Consequently, $Z^2$ admits no $\mathbf{CoSob}$-reflection, giving a direct product-based proof that the full subcategory $\mathbf{CoSob}$ is not reflective in $\mathbf{Top}_0$ (Shen–Xi–Zhao, 2024).
4. **Products with a $\mathrm{KC}$ factor (Section 7)**: Conversely, if $X$ and $Y$ are co-sober spaces and one factor is a $\mathrm{KC}$-space (every compact subset is closed) — in particular, if one factor is a Fréchet–Urysohn $\mathrm{US}$-space or a first-countable $\mathrm{US}$-space — then $X \times Y$ is co-sober.

## Section-to-Module Mapping

Paper declarations live in the `Papers.«arxiv_2610_14434».TopologicalSpace` namespace (extending the `TopologicalSpace` domain-topology prerequisites in `PaperLib/Topology/DomainTopology/CoSober.lean`) and are re-exported by `Papers/arxiv_2610_14434.lean`.

| Paper Section & Labels | Module | Key Declarations |
|:--- |:--- |:--- |
| **Section 2**: Preliminaries (`sec:prelim`; Lemma 2.1 `lem-Frechet-US-KC`; Lemma 2.2 `lem:diagonal`) | `PaperLib/Topology/DomainTopology/CoSober.lean` | `nonemptyCompactSaturateds`, `IsKIrreducible`, `kIrreducibles`, `irreducibleCloseds`, `CoSoberSpace`, `CoSoberSpace.existsUnique_eq_nhdsKer_singleton`, `coSoberSpace_iff_forall_isKIrreducible_eq_singleton`, `CoSobTopCat`, `KCSpace`, `USSpace`, `AntiHausdorffSpace`, `KCSpace.of_frechetUrysohnSpace_usSpace`, `kIrreducibles_eq_irreducibleCloseds`, `diagonalJoinHomeomorph` |
| **Section 3**: A co-finite modification (`sec:modification`; Lemma 3.1 `lem:basic`; Theorem 3.2 `thm:classification`; Lemma 3.3 `lem:preservation`) | `Papers/arxiv_2610_14434/CofiniteModification.lean` | `cofiniteMod`, `CofiniteMod`, `le_cofiniteMod`, `t1Space_cofiniteMod`, `compactSpace_cofiniteMod`, `isCompact_cofiniteMod_of_inter_nonempty`, `induced_compl_cofiniteMod_eq`, `isCompact_cofiniteMod_iff`, `kIrreducibles_cofiniteMod_eq`, `coSoberSpace_cofiniteMod_iff`, `frechetUrysohnSpace_cofiniteMod`, `antiHausdorffSpace_cofiniteMod` |
| **Section 4**: A product criterion (`sec:criterion`; Theorem 4.1 `thm:criterion`) | `Papers/arxiv_2610_14434/CofiniteModification.lean` | `cofiniteMod_inf_cofiniteMod_eq`, `CofiniteMod.isEmbedding_prodDiag`, `isKIrreducible_and_ne_nhdsKer_diagonal_cofiniteMod`, `coSoberSpace_and_not_coSoberSpace_prod_cofiniteMod`, `coSoberSpace_and_not_coSoberSpace_prod_cofiniteMod_explicit` |
| **Section 5**: The Kovář–van Douwen example — $\omega$-MAD space (`sec:kv`; Lemma 5.1 `lem:kv`) | `Papers/arxiv_2610_14434/KovarVanDouwen.lean` | `IsNatMadFamily`, `kovarMadFamily`, `kovarLimitMap`, `kovarProperCloseds`, `infinite_sdiff_singleton_mem_kovarProperCloseds`, `KovarVanDouwenSpace`, `irreducibleCloseds_kovarVanDouwenSpace`, `kIrreducibles_kovarVanDouwenSpace`, `exists_kovarVanDouwen_space` |
| **Section 5**: Independence from general van Douwen properties (Remark 5.2 `rem:scope`) | `Papers/arxiv_2610_14434/KovarScope.lean` | `KovarScopeSpace`, `KovarScopeSpace.isClosedEmbedding_inl`, `KovarScopeSpace.isKIrreducible_range_inl`, `kIrreducibles_kovarScopeSpace_ne`, `exists_kovarScope_counterexample`, `not_forall_kIrreducibles_eq_of_compact_frechet_us_antiHausdorff` |
| **Section 5**: Binary product counterexample (Theorem 5.3 `thm:binary`) | `Papers/arxiv_2610_14434/SquareCounterexample.lean` | `KovarFactorLeft`, `KovarFactorRight`, `not_coSoberSpace_kovarFactor_prod`, `exists_binary_prod_not_coSoberSpace` |
| **Section 6**: A co-sober space whose square is not co-sober (`sec:square`; Lemma 6.1 `lem:core`; Theorem 6.2 `thm:square`; Remark 6.3 `rem:powers`; Corollary 6.4 `cor:nonreflective`) | `Papers/arxiv_2610_14434/SquareCounterexample.lean` | `CofiniteCoreSum`, `CofiniteCoreSum.isOpen_iff_exists`, `CofiniteCoreSum.isClosedEmbedding_inl`, `CofiniteCoreSum.isClosedEmbedding_inr`, `CofiniteCoreSum.isCompact_iff`, `CofiniteCoreSum.coSoberSpace`, `KovarCoreSpace`, `kovarSquareWitness`, `not_coSoberSpace_kovarCoreSpace_sq`, `exists_square_not_coSoberSpace`, `not_coSoberSpace_pi_kovarCoreSpace`, `IsCoSoberReflection`, `not_exists_isCoSoberReflection_kovarCoreSpace_sq`, `not_reflective_coSobTopCat`, `isEmpty_reflective_coSobTopCat`, `not_nonempty_reflective_coSobTopCat` |
| **Section 7**: Products with a $\mathrm{KC}$ factor (`sec:kc`; Proposition 7.1 `prop:kc`; Corollary 7.2 `cor:frechet`; Corollary 7.3 `cor:c1`) | `Papers/arxiv_2610_14434/KCFactorProduct.lean` | `IsKIrreducible.image_fst_of_kcSpace`, `CoSoberSpace.prod_of_kcSpace_left`, `CoSoberSpace.prod_of_kcSpace_right`, `CoSoberSpace.prod_of_frechetUrysohnSpace_usSpace_left`, `CoSoberSpace.prod_of_frechetUrysohnSpace_usSpace_right`, `CoSoberSpace.prod_of_firstCountableTopology_usSpace_left`, `CoSoberSpace.prod_of_firstCountableTopology_usSpace_right` |

## Verification

From the repository root, build and check the paper umbrella and domain-topology prerequisites via:

```bash
lake build --no-ansi -q PaperLib.Topology.DomainTopology.CoSober Papers.arxiv_2610_14434
lake exe runLinter --no-build PaperLib.Topology.DomainTopology.CoSober Papers.arxiv_2610_14434
lake exe axioms --module Papers.arxiv_2610_14434
```
