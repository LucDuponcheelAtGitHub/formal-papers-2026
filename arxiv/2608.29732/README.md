# Orthogonal Adjointness in Posets with $0$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michal Botur, Ivan Chajda, and Helmut Länger, *Orthogonal adjointness in posets with $0$* (`arXiv:2608.29732`), proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or conditional hypotheses.

## Source & Attribution

- **Title**: *Orthogonal adjointness in posets with $0$*
- **Author(s)**: Michal Botur, Ivan Chajda, Helmut Länger
- **Copyright**: Copyright © 2026 Michal Botur, Ivan Chajda, Helmut Länger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.29732 (`arXiv:2608.29732v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Shared Carriers

The paper investigates orthogonally adjoint operators and mappings on partially ordered sets with a bottom element $0$, piecewise constructions via $\perp$-closed subsets and $*$-closed elements in pseudocomplemented posets, explicit formulas for orthogonal adjoints via preimages and order-automorphisms, $\perp$-morphisms, and monotone extensions to the Dedekind–MacNeille completion $D(\mathbf{P})$ and the ideal lattice $\mathrm{Id}(\mathbf{P})$.

All definitions and theorems live inside `namespace Papers.arxiv_2608_29732` and are stated on shared upstream carriers:

- **Posets with $0$ and orthogonality**: `[PartialOrder P] [OrderBot P]`, `Disjoint` (`Mathlib.Order.Disjoint`), and formal concept polars `lowerPolar` / `Order.IsExtent` (`Mathlib.Order.Concept`).
- **Ascending chain condition and maximal elements**: `[WellFoundedGT P]` and `Order.maximalElements` (`PaperLib.Order.UpperLower.CompactPoset`).
- **Pseudocomplemented posets**: `Order.HasPosetPCompl`, `Order.posetPCompl`, and `Order.IsPComplClosed` (`PaperLib.Order.SemiHeyting.PseudocomplementedPoset`).
- **Dedekind–MacNeille completion $D(\mathbf{P})$**: `DedekindCut P` and `DedekindCut.principal` (`Mathlib.Order.Completion`, `PaperLib.Order.Lattice.MacNeilleCompletion`).
- **Lattice of poset ideals $\mathrm{Id}(\mathbf{P})$**: `Order.PosetIdeal P`, `Order.PosetIdeal.principal`, and `Order.PosetIdeal.mapMonotone` (`PaperLib.Order.UpperLower.NoetherianPoset`, `PaperLib.Order.UpperLower.PosetIdealLattice`).

## Module Structure

- `Papers/arxiv_2608_29732.lean` — Top-level entry point re-exporting all six submodules.
- `Papers/arxiv_2608_29732/Basic.lean` — Set orthogonality (`SetOrth`), orthogonal complements (`orthCompl`), $\perp$-closed sets (`IsOrthClosed`), set-valued operators (`PosetOp`), orthogonal adjointness (`OrthogonallyAdjoint`, `OrthogonallyAdjointMap`), preimage characterizations, existence and uniqueness theorems, Lemma `\label{lem5}` (`orthCompl_maximalElements_eq`), and Lemma `\label{lem6}` parts (i)–(vii).
- `Papers/arxiv_2608_29732/Constructions.lean` — Piecewise construction Theorem `\label{th1}` (`orthogonallyAdjoint_of_piecewise`, `orthogonallyAdjoint_piecewiseOrthOp`), converse Theorem `\label{th4}` (`orthogonallyAdjoint_and_isOrthClosed_of_conditions`), proper-subset converse lemma (`piecewise_satisfies_conditions_of_ne_univ`), ACC maximal-element identity `(4)` and corollary (`maxOp_orthCompl_opImage_doubleOrthCompl_eq`, `orthogonallyAdjoint_doubleOrthCompl_maxOp`), and bottom-inclusion properties on bounded posets.
- `Papers/arxiv_2608_29732/Pseudocomplemented.lean` — Pseudocomplement bridges (`orthogonallyAdjoint_iff_subset_Iic_posetPCompl`, `orthogonallyAdjointMap_iff_le_posetPCompl`), piecewise Theorem `\label{th3}` (`orthogonallyAdjointMap_of_piecewise_pcompl`, `orthogonallyAdjointMap_piecewisePComplMap`), Lemma `\label{lem1}` (`orthogonallyAdjoint_le_posetPCompl_iff`, `orthogonallyAdjointMap_doublePosetPCompl`), meet-semilattice and order-automorphism lemmas, Proposition `\label{prop1}` (`orthogonallyAdjoint_orthCompl_preimage`), Lemma `\label{lem2}` (`isLeast_orthogonallyAdjointMap_of_equiv_doublePosetPCompl`, `unique_of_orthogonallyAdjointMap_of_equiv_doublePosetPCompl`), and Theorem `\label{th2}` (`unique_orthogonallyAdjointMap_of_orderIso`, `isPComplClosed_implies_orderIso_hyps`).
- `Papers/arxiv_2608_29732/MorphismsAndExtensions.lean` — Single-valued and operator $\perp$-morphisms (`IsOrthMorphism`, `IsOpOrthMorphism`), deflationary and bijective $\perp$-morphism lemmas, meet-semilattice $0$-homomorphism observation, Dedekind–MacNeille extension theorem (`dmExt`, `orthogonallyAdjointMap_dmExt`, `exists_orthogonallyAdjointMap_extensions_dedekindCut`), and poset-ideal extension theorem (`idealExt`, `orthogonallyAdjointMap_idealExt`, `exists_orthogonallyAdjointMap_extensions_posetIdeal`).
- `Papers/arxiv_2608_29732/Examples.lean` — Finite poset models of Figures 1–5 (`Fig1Poset`, `Fig2Poset`, `Fig3Poset`, `Fig4Poset`), verifying Examples `\label{ex2}`, lines 330–332, the non-monotone $\perp$-morphism of Figure 3, and non-extendability of `exFig4F` to `DedekindCut Fig4Poset` (Figure 5).
- `Papers/arxiv_2608_29732/Counterexamples.lean` — Non-transitivity of orthogonal adjointness (`not_transitive_orthogonallyAdjointMap`, `not_transitive_orthogonallyAdjoint`), non-chain witness on `Bool × Bool` for Theorem `\label{th2}`, and formal counterexamples accompanying the notes below.

## Source Correspondence Summary

| Source item (`Bot_Cha_Lae_Orthogonal_adjointness.tex`) | Lean declaration(s) in `Papers.arxiv_2608_29732` |
| :--- | :--- |
| Definitions & eq. `(1)` (lines 99–131) | `SetOrth`, `orthCompl`, `PosetOp`, `singletonOp`, `maxOp`, `opPreimage`, `OrthogonallyAdjoint`, `OrthogonallyAdjointMap`, `orthogonallyAdjoint_zeroOp_self`, `eq_const_bot_of_orthogonallyAdjointMap_zero` |
| Preimage lemma (lines 135–152) | `orthogonallyAdjoint_iff_opPreimage_orthCompl_eq` |
| Existence & uniqueness theorem (lines 156–162) | `exists_orthogonallyAdjointMap_iff`, `existsUnique_orthogonallyAdjointMap_iff`, `exists_orthogonallyAdjoint_iff` |
| Lemma `\label{lem5}` (lines 166–172) | `orthCompl_maximalElements_eq` |
| Lemma `\label{lem6}` (i)–(vii) (lines 176–209) & line 211 | `OrthogonallyAdjoint.symm`, `orthogonallyAdjoint_chain4`, `OrthogonallyAdjoint.comp`, `OrthogonallyAdjoint.pow`, `orthogonallyAdjoint_of_le_of_le`, `orthogonallyAdjoint_maxOp_iff`, `orthogonallyAdjoint_doubleOrthCompl`, `not_transitive_orthogonallyAdjoint` |
| Theorem `\label{th1}` (lines 215–231) | `IsOrthClosed`, `piecewiseOrthOp`, `orthogonallyAdjoint_of_piecewise`, `orthogonallyAdjoint_piecewiseOrthOp` |
| Example `\label{ex2}` & Fig. 1 (lines 233–299) | `Fig1Poset`, `fig1_orthCompl_table`, `orthogonallyAdjointMap_ex2Map`, `orthogonallyAdjoint_ex2Op` |
| Theorem `\label{th4}`, lemma & example (lines 303–332) | `orthogonallyAdjoint_and_isOrthClosed_of_conditions`, `piecewise_satisfies_conditions_of_ne_univ`, `ex2Map_conditions`, `ex2Op_conditions` |
| Identity `(4)` & corollary (lines 334–354) | `maxOp_orthCompl_opImage_doubleOrthCompl_eq`, `orthogonallyAdjoint_doubleOrthCompl_maxOp` |
| Bounded poset lemma (lines 358–373) | `bounded_orthogonallyAdjoint_bot`, `bounded_orthogonallyAdjoint_subset_bot_iff`, `bounded_orthogonallyAdjoint_anti_subset_bot` |
| Pseudocomplement bridge & Theorem `\label{th3}` (lines 377–403) | `orthogonallyAdjoint_iff_subset_Iic_posetPCompl`, `orthogonallyAdjointMap_of_piecewise_pcompl`, `orthogonallyAdjointMap_piecewisePComplMap` |
| Example `\label{ex1}` & Fig. 2 (lines 405–464) | `Fig2Poset`, `fig2_posetPCompl_table`, `orthogonallyAdjointMap_ex1` |
| Lemma `\label{lem1}` & automorphism lemma (lines 466–496) | `orthogonallyAdjoint_le_posetPCompl_iff`, `orthogonallyAdjointMap_doublePosetPCompl`, `orthogonallyAdjointMap_of_map_inf_equiv` |
| Example `\label{ex3}` & Proposition `\label{prop1}` (lines 498–537) | `ex3F`, `ex3F_preimage_table`, `orthogonallyAdjoint_ex3F_preimage`, `orthogonallyAdjoint_orthCompl_preimage` |
| Lemma `\label{lem2}` & Theorem `\label{th2}` (lines 541–571) | `isLeast_orthogonallyAdjointMap_of_equiv_doublePosetPCompl`, `unique_of_orthogonallyAdjointMap_of_equiv_doublePosetPCompl`, `forall_isPComplClosed_of_orderIso_hyp`, `unique_orthogonallyAdjointMap_of_orderIso`, `isPComplClosed_implies_orderIso_hyps` |
| $\perp$-morphisms & Fig. 3 (lines 575–647) | `IsOrthMorphism`, `IsOpOrthMorphism`, `isOpOrthMorphism_of_subset_Iic`, `isOrthMorphism_exFig3F`, `orthogonallyAdjointMap_of_bijective_isOrthMorphism`, `isOrthMorphism_of_map_inf_of_map_bot` |
| Figs. 4–5 & $D(\mathbf{P})$ extension (lines 651–760) | `Fig4Poset`, `dedekindCut_fig4_eq_cases`, `not_exists_orthogonallyAdjointMap_extension_fig4`, `dmExt`, `orthogonallyAdjointMap_dmExt`, `exists_orthogonallyAdjointMap_extensions_dedekindCut` |
| $\mathrm{Id}(\mathbf{P})$ GLB property & extension (lines 762–797) | `principal_isGLB_iff_biInter`, `principal_isGLB_iff_iInf`, `idealExt`, `orthogonallyAdjointMap_idealExt`, `exists_orthogonallyAdjointMap_extensions_posetIdeal` |

## Formalization Notes

All items below refer to the compiled source `Bot_Cha_Lae_Orthogonal_adjointness.tex` (`arXiv:2608.29732`). Each note is paired with both a formal counterexample and a repaired statement proved under standard Lean axioms in `Papers/arxiv_2608_29732/`.

1. **Operator vs. mapping domain in the existence and uniqueness theorem (`Bot_Cha_Lae_Orthogonal_adjointness.tex:156-162`, `arXiv:2608.29732`)**:
   The motivating sentence at line 133 introduces existence and uniqueness of a single-valued mapping $g \in M(P)$, whereas lines 159–160 write $g \in Op(P)$ while quantifying over single elements $y \in P$ with $f^{-1}(x^\perp) = y^\perp$. For set-valued $g \in Op(P)$:
   - In part (i), an orthogonally adjoint operator satisfies $f^{-1}(x^\perp) = (g(x))^\perp$ for a subset $Y = g(x) \subseteq P$, which need not equal $\{y\}^\perp$ for any single element $y \in P$; for the second operator of Example `\label{ex2}` on `Fig1Poset`, `ex2OpG` is orthogonally adjoint to `ex2OpF`, yet $f^{-1}(d^\perp) = \{0, a, d\} \ne y^\perp$ for every $y \in P$ (`Papers.arxiv_2608_29732.ex2OpF_not_exists_singleton_orthCompl`).
   - In part (ii), no operator $f \in Op(P)$ on any poset with $0$ admits a unique orthogonally adjoint operator in $Op(P)$, because toggling whether $0 \in g(0)$ changes $g$ while leaving $(g(0))^\perp$ unchanged (`Papers.arxiv_2608_29732.not_existsUnique_orthogonallyAdjoint`, and on `Bool` for `zeroOp Bool`, `Papers.arxiv_2608_29732.zeroOp_bool_not_existsUnique`).
   - Repaired statements: `Papers.arxiv_2608_29732.exists_orthogonallyAdjointMap_iff` and `Papers.arxiv_2608_29732.existsUnique_orthogonallyAdjointMap_iff` formalize the intended single-valued mapping characterizations ($g : P \to P$), alongside `Papers.arxiv_2608_29732.exists_orthogonallyAdjoint_iff` for set-valued existence.

2. **Omitted orthogonal-adjointness hypothesis in the bounded-poset lemma (`Bot_Cha_Lae_Orthogonal_adjointness.tex:358-365`, `arXiv:2608.29732`)**:
   The lemma statement omits the standing assumption from line 356 that $f$ and $g$ are orthogonally adjoint, which is used in all three parts of the proof (lines 368–372). Without `OrthogonallyAdjoint f g`, all three assertions fail on `Bool` for $f(x) = \{\neg x\}$ and $g(x) = \{1\}$ (`Papers.arxiv_2608_29732.bounded_lemma_omitted_adjoint_counterexample`). The formalized lemmas `Papers.arxiv_2608_29732.bounded_orthogonallyAdjoint_bot`, `Papers.arxiv_2608_29732.bounded_orthogonallyAdjoint_subset_bot_iff`, and `Papers.arxiv_2608_29732.bounded_orthogonallyAdjoint_anti_subset_bot` include `(hadj : OrthogonallyAdjoint f g)` explicitly.

3. **Pseudocomplement of $1$ in Example `\label{ex1}` (`Bot_Cha_Lae_Orthogonal_adjointness.tex:450`, `arXiv:2608.29732`)**:
   In the table for $x^*$ on the eight-element bounded poset of Figure 2, the final column prints $1^* = 1$, whereas $1$ is disjoint only from $0$, so $1^* = 0 \ne 1$. Subsequent calculations in Example `\label{ex1}` use only $a^* = h$, $b^* = c$, $c^* = h$, and $h^* = c$ and are unaffected. `Papers.arxiv_2608_29732.fig2_posetPCompl_table` verifies the table on `Fig2Poset` with `posetPCompl .one = .zero` and `posetPCompl .one ≠ .one`.

4. **Value of $f(1)$ in Example `\label{ex3}` (`Bot_Cha_Lae_Orthogonal_adjointness.tex:504`, `arXiv:2608.29732`)**:
   On the poset of Figure 1, the definition table at line 504 prints $f(1) = 0$, followed by lines 510–517 claiming $f^{-1}(x^\perp) = x^\perp$ (in particular $f^{-1}(1^\perp) = \{0\}$) and $(f^{-1}(x^\perp))^{\perp\perp} = f^{-1}(x^\perp)$. With $f(1) = 0$ (`ex3PrintedF`), $1 \in f^{-1}(1^\perp) = \{0, 1\}$, whose double orthogonal complement is $P \ne \{0, 1\}$, and $g(x) := (f^{-1}(x^\perp))^\perp$ is not orthogonally adjoint to $f$ (`Papers.arxiv_2608_29732.ex3PrintedF_not_isOrthClosed_preimage_one`, `Papers.arxiv_2608_29732.ex3PrintedF_not_orthogonallyAdjoint_preimage`). Setting $f(1) = 1$ (`ex3F`) reproduces every entry of lines 510–517 (`Papers.arxiv_2608_29732.ex3F_preimage_table`, `Papers.arxiv_2608_29732.orthogonallyAdjoint_ex3F_preimage`).

5. **Scope of uniqueness in Lemma `\label{lem2}` vs. Theorem `\label{th2}` (`Bot_Cha_Lae_Orthogonal_adjointness.tex:541-570`, `arXiv:2608.29732`)**:
   Lemma `\label{lem2}` assumes $g \in M(P)$ is orthogonally adjoint to $f \in Op(P)$ and satisfies $\forall a\, b,\; g(b) \le a \iff g(b) \le a^{**}$, concluding that $g$ is uniquely determined by $f$. The proof shows $g(y)$ is the least element $x \in P$ satisfying $f(x^*) \le y^*$, so any competing orthogonally adjoint mapping $g' \in M(P)$ satisfies $g(y) \le g'(y)$, with equality whenever $g'$ also satisfies the comparability condition; without it on $g'$, uniqueness fails on the three-element chain `Fin 3` (`Papers.arxiv_2608_29732.lem2_uniqueness_counterexample_fin3`). In Theorem `\label{th2}`, substituting $b = f(a)$ into the hypothesis for an order-automorphism $f$ forces $a^{**} = a$ for all $a \in P$, so Theorem `\label{th2}` holds unconditionally over all $g' \in M(P)$ (`Papers.arxiv_2608_29732.forall_isPComplClosed_of_orderIso_hyp`, `Papers.arxiv_2608_29732.unique_orthogonallyAdjointMap_of_orderIso`).
