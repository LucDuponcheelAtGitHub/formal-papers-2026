# Fixpoint Semantics for DatalogMTL with Negation (`arXiv:2601.03841v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Samuele Pollaci, *Fixpoint Semantics for DatalogMTL with Negation*, EPTCS 439, 2026, pp. 263–277 (`arXiv:2601.03841v1`).

## Source & Attribution

- **Title**: *Fixpoint Semantics for DatalogMTL with Negation*
- **Author(s)**: Samuele Pollaci
- **Copyright**: Copyright © 2026 Samuele Pollaci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.03841 (`arXiv:2601.03841v1`); DOI: https://doi.org/10.4204/EPTCS.439.19; 41st International Conference on Logic Programming (ICLP 2025), EPTCS 439, 2026, pp. 263–277
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2601_03841.lean`, `Papers/arxiv_2601_03841/*.lean`) and this companion `README.md` (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, theorems, and separating examples from Sections 2–5 of `main.tex` (`arXiv:2601.03841v1`), built on the general order-theoretic Approximation Fixpoint Theory (AFT) and Kleene lattice libraries in `PaperLib/`:

- **Section 2.1 (AFT Preliminaries)**: Chain-complete partial orders, consistent approximation spaces $L^c$ with precision order $\le_p$ and truth preorder $\le_\tau$, consistent approximators, supported fixpoints, Kripke–Kleene fixpoints, stable fixpoints, and well-founded fixpoints (`PaperLib/Order/ApproximationFixpoint/{Defs,Stable}.lean`).
- **Section 2.2 (Timelines, Syntax, and Two-Valued Semantics)**: Integer and rational timelines $\mathbb{Z}, \mathbb{Q}$, nonempty convex intervals with $\pm\infty$ bounds, relational and metric atoms, head atoms, safe rules, grounding, datasets, programs, two-valued semantics, and two-valued monotonicity (`Papers/arxiv_2601_03841/Defs.lean`, `Papers/arxiv_2601_03841/Syntax.lean`, `Papers/arxiv_2601_03841/TwoValSemantics.lean`).
- **Section 3 (Three-Valued Semantics and Immediate Consequence Operators)**: Equivalence between three-valued truth maps into `KleeneThreeChain` and consistent pairs $\mathbb{I}^c$, three-valued evaluation, head expansion $F(M, t)$, two-valued and three-valued immediate consequence operators $T_{\mathcal{D},\Pi}$ and $\Psi_{\mathcal{D},\Pi}$, pre-fixpoint characterizations, and counterexamples plus sharp repairs for Remark 1 and Proposition 3.3 (`Papers/arxiv_2601_03841/TwoValSemantics.lean`, `Papers/arxiv_2601_03841/Semantics.lean`, `Papers/arxiv_2601_03841/SemanticsErrata.lean`; see `## Formalization Notes`).
- **Section 4 (Approximation Fixpoint Theory for DatalogMTL$^\neg$)**: Complete lattice structure of $\mathbb{I}$, precision monotonicity of two- and three-valued evaluation, the consistent approximator theorem for $\Psi_{\mathcal{D},\Pi}$, and AFT-induced supported, stable, Kripke–Kleene, well-founded, and two-valued stable models (`Papers/arxiv_2601_03841/Fixpoint.lean`).
- **Section 5 (Comparison with HT-Models and Stable HT-Models)**: HT-models, inclusion of three-valued models in HT-models, counterexamples to the converse over both $\mathbb{Z}$ and $\mathbb{Q}$, the main equivalence between stable HT-models and two-valued stable models (`Papers.arxiv_2601_03841.isStableHTModel_iff_isTwoValStableModel`), and non-degenerate intended-domain witnesses over $\mathbb{Z}$ and $\mathbb{Q}$ (`Papers/arxiv_2601_03841/Comparison.lean`, `Papers/arxiv_2601_03841/Benchmarks.lean`).

## Module Map

| Source section | Lean module | Key declarations |
| :--- | :--- | :--- |
| Section 2.1 | `PaperLib.Order.ApproximationFixpoint.Defs`, `PaperLib.Order.ApproximationFixpoint.Stable` | `OrderHom.cpoLfp`, `Order.ConsistentPair`, `Order.IsConsistentApproximator`, `Order.IsStableFixpoint`, `Order.kripkeKleeneFixpoint`, `Order.wellFoundedFixpoint` |
| Section 3 (three-valued chain) | `PaperLib.Order.Lattice.InvolutionLattice` | `KleeneThreeChain`, `InvolutionLattice.inv` |
| Section 2.2 & 3 (core types) | `Papers.arxiv_2601_03841.Defs` | `Timeline`, `MetricInterval`, `NonnegMetricInterval`, `RelAtom`, `MetricAtom`, `HeadAtom`, `Rule`, `Program`, `Dataset`, `Interpretation`, `IsDatasetModel`, `threeValNeg`, `threeValInf`, `BodyLit` |
| Section 2.2 (intervals & syntax) | `Papers.arxiv_2601_03841.Syntax` | `MetricInterval.{Icc,singleton,Ici,Iic,univ,Ico,Ioc,Ioo,Ioi,Iio}`, `NonnegMetricInterval.not_exists_isLUB_rat_sqrt_two`, `Rule.isGroundingOf_iff_exists_total` |
| Sections 2.2, 3, & 4 | `Papers.arxiv_2601_03841.TwoValSemantics` | `consistentPairBoolEquivKleene`, `threeValInterpretationEquiv`, `MetricAtom.evalTwoVal`, `MetricAtom.evalTwoVal_mono`, `evalTwoValBody`, `IsTwoValProgramModel`, `IsTwoValModel` |
| Section 3 | `Papers.arxiv_2601_03841.Semantics` | `MetricAtom.evalThreeVal`, `evalThreeValBody`, `evalThreeValBody_eq_pair_of_pos`, `evalThreeValBody_exact`, `IsThreeValModel`, `HeadAtom.expansion`, `headAtom_propertyF_twoVal`, `headAtom_propertyF_threeVal`, `twoValImmed`, `threeValImmed`, `isTwoValModel_iff_prefixpt`, `isThreeValModel_iff_trLE_prefixpt` |
| Section 3 (statement notes) | `Papers.arxiv_2601_03841.SemanticsErrata` | `remark_threevaluedsemantics_counterexample_int`, `remark_threevaluedsemantics_counterexample_rat`, `prop_threevaliffprefixpt_not_le_p_mp`, `prop_threevaliffprefixpt_not_le_p_mpr` |
| Section 4 | `Papers.arxiv_2601_03841.Fixpoint` | `interpretationCompleteLattice`, `MetricAtom.evalThreeVal_mono_precision`, `evalThreeValBody_mono_precision`, `threeValImmedHom`, `isConsistentApproximator_threeValImmed`, `IsThreeValSupportedModel`, `IsThreeValStableModel`, `kripkeKleeneModel`, `wellFoundedModel`, `IsTwoValStableModel`, `isTwoValStableModel_iff_least_prefixpt` |
| Section 5 | `Papers.arxiv_2601_03841.Comparison` | `IsHTModel`, `IsThreeValModel.isHTModel`, `isThreeValModel_iff_ht_conds`, `htModel_not_threeValModel_int`, `htModel_not_threeValModel_rat`, `IsStableHTModel`, `IsHTModel.prefixpt_threeValImmed₁`, `isStableHTModel_iff_isTwoValStableModel` |
| Intended-domain witnesses | `Papers.arxiv_2601_03841.Benchmarks` | `benchInt_two_stableModels`, `benchRat_no_twoValStableModel` |
| Umbrella export | `Papers.arxiv_2601_03841` | Re-exports all paper modules (`namespace Papers.arxiv_2601_03841`) |

## Formalization Notes

Two minor statement discrepancies in Section 3 of `main.tex` (`arXiv:2601.03841v1`) were identified during formalization. Both admit sharp repairs under which all downstream results in Sections 4 and 5 hold unconditionally:

1. **Three-valued body conjunction vs. coordinatewise two-valued evaluation (`main.tex:316-322`, `arXiv:2601.03841v1`, Remark `\ref{remark:threevaluedsemantics}`):**
   - The remark writes $\llbracket E_1 \wedge \dots \wedge E_m \rrbracket(\mathcal{I}, t) = (\llbracket E_1 \wedge \dots \wedge E_m \rrbracket(I_1, t), \llbracket E_1 \wedge \dots \wedge E_m \rrbracket(I_2, t))$ for a general consistent pair $\mathcal{I} = (I_1, I_2) \in \mathbb{I}^c$.
   - Because Kleene negation swaps coordinates via $(a, b)^{-1} = (\neg b, \neg a)$, when a negated atom $\mathsf{not}\; M$ has $M$ undefined at $t$, the left-hand side is $\mathit{undef} = (\mathit{false}, \mathit{true})$, while the right-hand side is $(\mathit{true}, \mathit{false})$.
   - **Counterexamples**: `Papers.arxiv_2601_03841.remark_threevaluedsemantics_counterexample_int` (over $\mathbb{Z}$) and `Papers.arxiv_2601_03841.remark_threevaluedsemantics_counterexample_rat` (over $\mathbb{Q}$), both with $I_1(t) = \emptyset$, $I_2(t) = \{Q\}$, and body $\mathsf{not}\; Q$.
   - **Sharp repairs**: `Papers.arxiv_2601_03841.evalThreeValBody_eq_pair_of_pos` (all purely positive bodies), `Papers.arxiv_2601_03841.evalThreeValBody_exact` (arbitrary bodies on exact pairs $(I, I)$, which is the sole case used in the proof of Theorem `\ref{thm:consistentapprox}`), and the general swapped-coordinate characterizations `Papers.arxiv_2601_03841.evalThreeValBody_fst_eq_true_iff` and `Papers.arxiv_2601_03841.evalThreeValBody_snd_eq_true_iff`.

2. **Truth order vs. precision order in the pre-fixpoint characterization of three-valued models (`main.tex:406-417`, `arXiv:2601.03841v1`, Proposition `\ref{prop:threevaliffprefixpt}`):**
   - The proposition states that $\mathcal{I} \in \mathbb{I}^c$ is a three-valued model of $\mathcal{D}$ and $\Pi$ iff $\mathcal{I}$ is a pre-fixpoint of $\Psi_{\mathcal{D},\Pi}$. Under the precision order $\le_p$ of $\mathbb{I}^c$ (the poset order used in Section 2.1, `main.tex:213`), both implications fail:
     - $(\Rightarrow)$ With $\mathcal{D} = \emptyset$, $\Pi = \emptyset$, and $\mathcal{I} = (\{P\}, \{P\})$, $\mathcal{I}$ is a three-valued model, yet $\Psi_{\mathcal{D},\Pi}(\mathcal{I}) = (\emptyset, \emptyset) \not\le_p \mathcal{I}$.
     - $(\Leftarrow)$ With $\mathcal{D} = \emptyset$, $\Pi = \{Q \leftarrow Q, P \leftarrow Q\}$, and $\mathcal{I} = (\emptyset, \{Q\})$, we have $\Psi_{\mathcal{D},\Pi}(\mathcal{I}) = \mathcal{I} \le_p \mathcal{I}$, yet $\mathcal{I}$ fails to model $P \leftarrow Q$.
   - **Counterexamples**: `Papers.arxiv_2601_03841.prop_threevaliffprefixpt_not_le_p_mp` and `Papers.arxiv_2601_03841.prop_threevaliffprefixpt_not_le_p_mpr`.
   - **Sharp repair**: Matching the paper's proof (`main.tex:410-416`), `Papers.arxiv_2601_03841.isThreeValModel_iff_trLE_prefixpt` proves the exact equivalence under the pointwise truth order $\le_\tau$: `IsThreeValModel I D P ↔ Order.ConsistentPair.trLE (threeValImmed D P I) I` (fixing also the minor proof slip on `main.tex:410` where $\neq \mathit{false}$ was printed as $= \mathit{false}$).
