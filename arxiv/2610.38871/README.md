# Connecting Base-Extension Semantics, Beth Semantics, and Ecumenical Logic (`arXiv:2610.38871v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the propositional ecumenical natural deduction calculus $\mathsf{NEp}$, its proof-theoretic base-extension semantics ($\mathsf{BeS}$), soundness and completeness, and its connection to Beth semantics over unrestricted and consistent bases.

## Formalization Notes

The notes below record two statement/proof discrepancies observed while formalizing Section 4 of Victor Barroso-Nascimento, Joaquim T. Waddington, and Elaine Pimentel, *Connecting Base-Extension Semantics, Beth Semantics, and Ecumenical Logic*, `arXiv:2610.38871v1` (`Ecumenical_Pts.tex`), together with the corresponding Lean 4 counterexamples in [`Errata.lean`](Papers/arxiv_2610_38871/Errata.lean) and repaired proofs in [`BethBridge.lean`](Papers/arxiv_2610_38871/BethBridge.lean).

### 1. Literal Wording of Definition 4.6(1)–(2) vs. Theorems 4.8(1) and 4.9(1) (`arXiv:2610.38871v1`, Section 4)

- **Source location**: `Ecumenical_Pts.tex` (`arXiv:2610.38871v1`), Section 4, Definition 4.6(1)–(2) (lines 1237 and 1239), Theorem 4.8(1) (line 1381), and Theorem 4.9(1) (line 1398).
- **Note**: In Definition 4.6(1)–(2), the mixed $\mathsf{BeS}$–Beth atomic clauses are printed as:
  1. $\Vdash^{\mathfrak{R}}_S p_b$ iff, for all paths $\alpha$ through $F(\varnothing)$, if $S \in \alpha$ and there is an $S' \in \alpha$ such that $\vdash_{S'} p$, then $\Vdash^{\mathfrak{R}}_S p$;
  2. $\Vdash^{\mathfrak{C}}_S p_b$ iff, for all paths $\alpha$ through $C(\varnothing)$, if $S \in \alpha$ and there is an $S' \in \alpha$ such that $\vdash_{S'} p$, then $\Vdash^{\mathfrak{C}}_S p$.

  Here $\Vdash^{\mathfrak{R}}_S p$ and $\Vdash^{\mathfrak{C}}_S p$ stand for atomic derivability $\vdash_S p$ (since $\bot \notin \mathsf{At} - \{\bot\}$ in $p_b$). Under this literal implication from $\exists S' \in \alpha,\, \vdash_{S'} p$ to $\vdash_S p$:
  - Theorem 4.8(1) ($\Vdash^{\mathfrak{R}}_S p_b$ for all $p \in \mathsf{At}$ in any base $S$) fails for $S = \varnothing$ and $p = 0$ over $\mathsf{At} = \mathbb{N}$: the chain $\{\varnothing, \mathscr{R}\}$ extends to a maximal chain $\alpha$ through $F(\varnothing)$ containing $\mathscr{R}$ (where $\vdash_{\mathscr{R}} 0$), yet $\nvdash_\varnothing 0$.
  - Theorem 4.9(1) ($\Vdash^{\mathfrak{C}}_S p_b \iff \forall S' \supseteq S,\, p \nvdash_{S'} \bot$) fails on the consistent base $S = \{\text{from } 0 \text{ infer } \bot\}$ over $\mathsf{At} = \mathbb{N}$: every consistent extension $S'$ of $S$ cannot prove $0$ without deriving $\bot$, so the literal Definition 4.6(2) condition holds vacuously at $S$, whereas $S \supseteq S$ satisfies $0 \vdash_S \bot$.

  By contrast, throughout the proofs of Lemma 4.1 (line 1263), Theorem 4.8(1) (line 1391), Theorem 4.9(1) (lines 1409 and 1415), and Theorem 4.10 (line 1441)—and in the explicit reformulation in item 1 following Theorem 4.10 (line 1447)—the paper uses the standard Beth atomic bar condition: for every path $\alpha$ through $S$, there exists $S' \in \alpha$ such that $\vdash_{S'} p$.
- **Lean counterexamples and amended theorems**:
  - `EcumenicalBeS.erratum_def46_1_counterexample` (`Errata.lean`): refutes `besBethSupportsRLiteral (∅ : UnrestrictedBase ℕ) 0`.
  - `EcumenicalBeS.erratum_def46_2_counterexample` and `EcumenicalBeS.erratum_def46_2_iff_refutation` (`Errata.lean`): show that `contraZeroBase : EcuBase ℕ` satisfies `besBethSupportsCLiteral contraZeroBase 0` while failing `∀ S' : EcuBase ℕ, contraZeroBase ≤ S' → ¬ BaseExtension.AtomicDerives S'.rules {.atom 0} .bot`.
  - `EcumenicalBeS.besBethSupportsR`, `EcumenicalBeS.besBethSupportsC`, `EcumenicalBeS.besBethR_atomB`, and `EcumenicalBeS.besBethC_atomB_iff` (`BethBridge.lean`): formalize the intended Beth bar clause and prove Theorems 4.8(1) and 4.9(1).

### 2. Infinite Chain Union Membership Step in the Proof of Lemma 4.5 (`arXiv:2610.38871v1`, Section 4)

- **Source location**: `Ecumenical_Pts.tex` (`arXiv:2610.38871v1`), Section 4, Lemma 4.5 (`\label{lemma:existenceunionofconsistentpathisconsistent}`, lines 1338–1343).
- **Note**: For an arbitrary (not necessarily finite) base $S$ contained in $\bigcup \alpha$, where $\alpha$ is a maximal chain through $C(\varnothing)$ or $F(\varnothing)$, the proof of Lemma 4.5 chooses one $S^i \in \alpha$ with $R^i \in S^i$ for each rule $R^i \in S$, sets $\Theta = \{S^i \mid R^i \in S\}$, and asserts that because $\alpha$ is totally ordered by inclusion, the union $S'$ of all elements of $\Theta$ belongs to $\Theta$. This implication holds when $\Theta$ is finite and nonempty, but fails in general when $\Theta$ is infinite: over $\mathsf{At} = \mathbb{N}$, the ascending chain $S_n = \{\mathrm{ax}(\mathrm{atom}\ k) \mid k \le n\}$ ($n \in \mathbb{N}$) is a totally ordered family of consistent bases extending to a maximal chain $\alpha$ in $C(\varnothing)$, yet its consistent union $S_\infty = \{\mathrm{ax}(\mathrm{atom}\ k) \mid k \in \mathbb{N}\}$ does not belong to $\{S_n \mid n \in \mathbb{N}\}$.

  The statement of Lemma 4.5 itself remains true: for $F(\varnothing)$ it holds immediately because $\mathscr{R} \in \alpha$ (Lemma 4.4), and for $C(\varnothing)$ it follows by proving finite compactness first (every finite subset of $\bigcup \alpha$ lies in some $T \in \alpha$), deducing that $\bigcup \alpha$ is consistent (Lemma 4.6), and extending $\bigcup \alpha$ to a maximal consistent base $M \in \alpha$ (Lemma 4.7), which contains every $S \subseteq \bigcup \alpha$.
- **Lean counterexample and amended theorem**:
  - `EcumenicalBeS.erratum_lemma45_proof_step_counterexample` (`Errata.lean`): proves that `Set.range prefixAtomBase` is a chain in `EcuBase ℕ`, `infAtomBase.rules = ⋃ T ∈ Set.range prefixAtomBase, T.rules` is consistent, and `infAtomBase ∉ Set.range prefixAtomBase`.
  - `BaseExtension.ConsistentBase.exists_superset_mem_flag` (`PaperLib/Logic/BaseExtension/MaximalConsistent.lean`) and `EcumenicalBeS.exists_superset_mem_maxChain` (`BethBridge.lean`): prove the amended Lemma 4.5 via finite compactness and Lemma 4.7.

## Source & Attribution

- **Title**: Connecting Base-Extension Semantics, Beth Semantics, and Ecumenical Logic
- **Authors**: Victor Barroso-Nascimento, Joaquim T. Waddington, Elaine Pimentel
- **Source**: [`https://arxiv.org/abs/2610.38871`](https://arxiv.org/abs/2610.38871) (`arXiv:2610.38871v1`, submitted 28 October 2026)
- **Copyright**: Copyright © 2026 Victor Barroso-Nascimento, Joaquim T. Waddington, Elaine Pimentel (retained by the authors under the source license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/), full legal code [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source paper and this adapted work are provided as-is and without warranties of any kind, as set out in Section 5 of the CC BY 4.0 license ([`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv-2610.38871.lean` and `Papers/arxiv-2610.38871/*`, together with the reusable base-extension and Beth-frame infrastructure in `PaperLib.Logic.BaseExtension`) is an AI-generated Lean 4 formalization adapted from `arXiv:2610.38871v1`. All mathematical definitions, statements, and proofs were translated and verified in Lean 4; two minor statement/proof discrepancies in Section 4 of `arXiv:2610.38871v1` are documented with compiling counterexamples and repaired formulations in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Covers the complete technical content of `arXiv:2610.38871v1` across Sections 2, 3, and 4:
  - Order-theoretic Beth and Kripke valuations on partially ordered frames, downward linearity on trees, and separating finite counterexamples (Section 2.2);
  - Prawitz's propositional ecumenical language $\mathcal{L}$, natural deduction system $\mathsf{NEp}$, base-extension semantics $\Vdash_S$ over consistent atomic bases, semantic negation collapse, consistency preservation under non-contradictory atomic axioms, atomic context equivalence, monotonicity, and the generalized disjunction lemma (Section 3.1);
  - Soundness of $\mathsf{NEp}$ and syntactic consistency $\nvdash_{\mathsf{NEp}} \bot$ (Section 3.2);
  - Extended ecumenical subformula closures, injective atomic mappings over infinite atomic carriers, Sandqvist-style simulation bases $\mathcal{N}$, consistency of $\mathcal{N}$, the atomic lemma, the main simulation lemma ($\forall S \supseteq \mathcal{N},\ \Vdash_S D \iff \vdash_S p^D$), backward translation of derivations, and completeness $\Gamma \Vdash A \implies \Gamma \vdash_{\mathsf{NEp}} A$ for finite assumption sets $\Gamma$ (Section 3.3);
  - Unrestricted vs. consistent base frames $F(\varnothing), F(S), C(\varnothing), C(S)$, mixed $\mathsf{BeS}$–Beth relations $\Vdash^{\mathfrak{R}}_S$, $\Vdash^{\mathfrak{C}}_S$, and $\Vdash^{\mathfrak{C}^*}_S$, monotonicity, maximal consistent base extensions, maximal-chain properties, triviality of $\Vdash^{\mathfrak{R}}_S p_b$ and $\Vdash^{\mathfrak{R}}_S (A \lor_b B)$, equivalence between $\Vdash^{\mathfrak{C}}_S$ and Prawitz's classical operators, frame relativization from $C(\varnothing)$ to $C(S)$, and path-free extension-diamond characterizations of $p_c$, $A \lor_c B$, and $A \to_c B$ (Section 4).

## Module Structure & Source Correspondence

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| `PaperLib.Logic.BaseExtension.Defs` | §3.1 (Defs. 3.1–3.4) | `BaseExtension.AtomicPremise`, `BaseExtension.AtomicRule`, `BaseExtension.AtomicDerives`, `BaseExtension.IsConsistent`, `BaseExtension.ConsistentBase` |
| `PaperLib.Logic.BaseExtension.MaximalConsistent` | §4 (Lemmas 4.2, 4.5–4.7) | `BaseExtension.isConsistent_sUnion_chain`, `BaseExtension.ConsistentBase.IsMaximalConsistent`, `BaseExtension.ConsistentBase.exists_isMaximalConsistent_superset`, `BaseExtension.ConsistentBase.exists_isMaximalConsistent_mem_flag` |
| `PaperLib.Logic.BaseExtension.BethFrame` | §2.2 (Defs. 2.1–2.2) & §4 | `Order.exists_flag_tail_extension`, `Order.bethClosure`, `Order.bethClosure.mono`, `Order.bethClosure_iff_flag_Ici`, `Order.IsBethValuation`, `Order.IsKripkeValuation`, `Order.IsBethValuation.isKripkeValuation_of_downwardLinear` |
| [`Syntax.lean`](Papers/arxiv_2610_38871/Syntax.lean) | §3.1 & §4 | `EcumenicalBeS.BasicSentence`, `EcumenicalBeS.EcuFormula`, `EcumenicalBeS.NEpDerives`, `EcumenicalBeS.NEpDerives.mono`, `EcumenicalBeS.BethFormula`, `EcumenicalBeS.BethFormula.toEcuFormula` |
| [`Semantics.lean`](Papers/arxiv_2610_38871/Semantics.lean) | §3.1 (Def. 3.5, Lemmas 3.1–3.4) | `EcumenicalBeS.EcuBase`, `EcumenicalBeS.ecuSupports`, `EcumenicalBeS.ecuEntailsIn`, `EcumenicalBeS.ecuEntails`, `EcumenicalBeS.ecuSupports_neg_iff_impC_bot`, `EcumenicalBeS.pc_lemma`, `EcumenicalBeS.lemma_one`, `EcumenicalBeS.ecuSupports.mono`, `EcumenicalBeS.disjunction_lemma` |
| [`Soundness.lean`](Papers/arxiv_2610_38871/Soundness.lean) | §3.2 (Thm. 3.1) | `EcumenicalBeS.nep_soundness`, `EcumenicalBeS.nep_consistent`, `EcumenicalBeS.not_nepDerives_empty_atomI` |
| [`Completeness.lean`](Papers/arxiv_2610_38871/Completeness.lean) | §3.3 (Defs. 3.6–3.8, Thm. 3.2, Lemmas 3.5–3.6, Thm. 3.3) | `EcumenicalBeS.EcuFormula.IsSubformula`, `EcumenicalBeS.EcuFormula.subformulaClosure`, `EcumenicalBeS.AtomicMapping`, `EcumenicalBeS.AtomicMapping.exists_of_finite`, `EcumenicalBeS.simulationBaseRules`, `EcumenicalBeS.simulationBase_consistent`, `EcumenicalBeS.simulationBase`, `EcumenicalBeS.atomic_lemma`, `EcumenicalBeS.completeness_main`, `EcumenicalBeS.nep_completeness` |
| [`BethBridge.lean`](Papers/arxiv_2610_38871/BethBridge.lean) | §4 (Defs. 4.1–4.7, Lemmas 4.1–4.7, Cor. 4.2.1, Thms. 4.8–4.11) | `EcumenicalBeS.UnrestrictedBase`, `EcumenicalBeS.besBethSupportsR`, `EcumenicalBeS.besBethSupportsC`, `EcumenicalBeS.besBethSupportsCStar`, `EcumenicalBeS.besBethSupportsC.mono`, `EcumenicalBeS.exists_maximalConsistent_extension`, `EcumenicalBeS.maximalConsistent_persistency`, `EcumenicalBeS.besBethR_atomB`, `EcumenicalBeS.besBethR_orB`, `EcumenicalBeS.besBethC_atomB_iff`, `EcumenicalBeS.besBethC_orB_iff`, `EcumenicalBeS.besBethC_iff_besBethCStar`, `EcumenicalBeS.ecuSupports_atomC_iff_forall_exists`, `EcumenicalBeS.ecuSupports_orC_iff_forall_exists`, `EcumenicalBeS.ecuSupports_impC_iff_forall_exists`, `EcumenicalBeS.ecuSupports_toEcuFormula_iff_besBethSupportsC` |
| [`Errata.lean`](Papers/arxiv_2610_38871/Errata.lean) | §4 (Def. 4.6(1)–(2), Lemma 4.5 proof) | `EcumenicalBeS.erratum_def46_1_counterexample`, `EcumenicalBeS.erratum_def46_2_counterexample`, `EcumenicalBeS.erratum_def46_2_iff_refutation`, `EcumenicalBeS.erratum_lemma45_proof_step_counterexample` |
