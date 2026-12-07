# Intuitionistic K is a Bisimulation-Invariant Fragment of Intuitionistic First-Order Logic

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2606.31879v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Intuitionistic K is a Bisimulation-Invariant Fragment of Intuitionistic First-Order Logic*
- **Author(s)**: Jim de Groot, João Marcos, Rodrigo Stefanes
- **Copyright**: Copyright © 2026 Jim de Groot, João Marcos, Rodrigo Stefanes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.31879 (`arXiv:2606.31879v1`); DOI: https://doi.org/10.4204/EPTCS.447.26; EPTCS 447, 2026, pp. 464–483.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2606.31879v1`. Mathematical statements and proofs have been translated and formalized in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, example, lemma, proposition, theorem, and corollary in Sections 2–7
and Appendix A of `arXiv:2606.31879v1` (`AiML.tex`) is formalized in
`namespace Papers.arxiv_2606_31879` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no unproved conjecture
hypotheses.

Reusable paper-independent foundations shared with upstream libraries include:

- `FirstOrder.Language`, `FirstOrder.Language.withConstants` (`Mathlib.ModelTheory.LanguageMap`),
  `Filter.Product` / `Filter.productSetoid` (`Mathlib.Order.Filter.Germ.Basic`), and `Ultrafilter`
  (`Mathlib.Order.Filter.Ultrafilter.Basic`).
- `SetRel.succ` (`PaperLib.Logic.Modal.Defs`), `FirstOrder.Language.kripkeLanguage`
  (`PaperLib.Logic.Modal.StandardTranslation`), classical Kripke bisimulation
  `SetRel.BisimilarBetween` (`PaperLib.Logic.Modal.Bisimulation`), and free ultrafilters
  `Ultrafilter.IsFree` / `Ultrafilter.isFree_hyperfilter`
  (`PaperLib.Order.Filter.BoundedUltralimit`).

In Section 7 (Theorem 7.2, `AiML.tex:1276-1280`), the Van Benthem characterization theorem (`van_benthem_ik`,
`van_benthem_ik_locEquivalent1`) is proved for world-local one-variable equivalence
(`DomainLocalEquivalent` / `LocEquivalent1`, evaluating the free variable $x$ over local individuals
$d \in D_w$); `README.md#formalization-notes` documents why unrestricted global `LogicallyEquivalent` across non-local
individuals $d \in D_{\mathfrak{M}} \setminus D_w$ fails on expanding-domain `IL`-structures, with
a compiling counterexample in `VanBenthem.lean`.

## Module Map

| Module | Paper Section | Key Formalized Results |
| :--- | :--- | :--- |
| `Papers/arxiv_2606_31879/Defs.lean` | Section 2, Section 5 (`AiML.tex:909-917`), Section 6 (`AiML.tex:1011-1017`) | `IFOLTerm`, `IFOLFormula`, `CLStructure`, `ILStructure`, `ILStructure.Forces`, persistence `ILStructure.Forces.mono`, `Consecution`, `ILStructure.Separates`, `Entails`, `LogicallyEquivalent`, `LocEntails1`, `LocEquivalent1`, `ILStructure.withConstants` |
| `Papers/arxiv_2606_31879/Birelational.lean` | Sections 3–4 (`AiML.tex:330-422, 660-678`) | `IntModalFormula`, `IsBirelationalFrame`, `BirelationalStructure`, `BirelationalStructure.Forces`, persistence `BirelationalStructure.Forces.mono`, `BirelationalStructure.ModalEquiv`, `BirelationalStructure.Separates`, `BirelationalStructure.IsPositivelySaturatedSet`, `BirelationalStructure.IsSaturatedSet`, `BirelationalStructure.IsModallySaturated` |
| `Papers/arxiv_2606_31879/StandardTranslation.lean` | Section 3 | `countable_symbols_kripkeLanguage`, `standardTranslation`, `standardTranslationSet`, `IKTheorems`, `ILStructure.ModalForces`, `birelational_persistence`, `InducedWorld`, `ILStructure.inducedBirel`, satisfaction equivalence `ILStructure.forcesAt1_standardTranslation_iff_inducedBirel` |
| `Papers/arxiv_2606_31879/Bisimulation.lean` | Section 4 | `IsIKBisimulation`, `IKBisimilar`, modal adequacy `IsIKBisimulation.forces_iff` & `IKBisimilar.modalEquiv`, finite models `exNoHMBirelLeft` & `exNoHMBirelRight` separating `IKBisimilar` from classical `SetRel.BisimilarBetween`, `ILIKBisimilar`, Hennessy–Milner theorem `ikBisimilar_iff_modalEquiv` |
| `Papers/arxiv_2606_31879/FilterProduct.lean` | Section 5 & Appendix A | `Filter.Product` (`FilterProd.mk` / `instPartialOrderFilterProduct`), `filterDom_mono` & `exists_mem_filterDom`, `filterRel_subset_dom` & `filterRel_mono`, `filterProduct`, `ultraproduct`, `prodAssign`, Łoś's theorem `ultraproduct_forces_iff`, `ElementaryEmbedding`, `ultrapowerElementaryEmbedding`, `ultraproduct_compactness`, `entails_compactness` & `locEntails1_compactness` |
| `Papers/arxiv_2606_31879/UltrafilterStage.lean` | Section 6 (`AiML.tex:1104-1243`) | `IsCountablyIncomplete`, `isCountablyIncomplete_iff_isFree_of_countable`, `isCountablyIncomplete_hyperfilter_nat`, `maxStageOfAntitone`, `mem_maxStageOfAntitone`, `le_maxStageOfAntitone_of_mem` |
| `Papers/arxiv_2606_31879/Saturation.lean` | Section 6 | `ILStructure.IsPositivelyOmegaSaturatedSet`, `ILStructure.IsOmegaSaturatedSet`, `ILStructure.IsOmegaSaturated`, `ILStructure.isModallySaturated_inducedBirel`, `ultraproduct_isOmegaSaturated`, `exists_elementaryEmbedding_omegaSaturated` |
| `Papers/arxiv_2606_31879/VanBenthem.lean` | Section 7 | `IsIKBisimulationInvariant`, `DomainLocalEquivalent`, `modalConsequences`, `locEntails1_modalConsequences`, Van Benthem characterization `van_benthem_ik` & `van_benthem_ik_locEquivalent1`, expanding-domain counterexample `not_exists_logicallyEquivalent_standardTranslation_expandingDomain` |

## Formalization Notes

Source: Jim de Groot, João Marcos, and Rodrigo Stefanes, *"Intuitionistic K is a
Bisimulation-Invariant Fragment of Intuitionistic First-Order Logic"*, `arXiv:2606.31879v1`
(`AiML.tex`, EPTCS 447, 2026, pp. 464–483).

### 1. World-Local vs. Global One-Variable Equivalence in Theorem 7.2 (Section 7, `AiML.tex:1276-1280` & `1335-1338`)

- **Compiled source statement and proof step**:
  - In Section 2 (Definition 2.3, `AiML.tex:224-242, 281`), an `IL`-structure
    $\mathfrak{M} = (W, \le, \{\mathfrak{C}_w\}_{w \in W})$ allows local domains to expand strictly
    along world transitions ($w \le w' \implies D_w \subseteq D_{w'}$), while assignments map into
    the union domain $\rho : \mathrm{Var} \to D_{\mathfrak{M}} = \bigcup_{w \in W} D_w$ (with atomic
    formulas refuted at $w$ whenever a term evaluates outside $D_w$).
  - In Section 5 (Definition 5.9, `AiML.tex:909-917`), semantic consequence $\Gamma \models \Delta$ and logical
    equivalence quantify over all worlds $w \in W$ and all assignments
    $\rho : \mathrm{Var} \to D_{\mathfrak{M}}$, without requiring $\rho(x) \in D_w$.
  - In Section 7 (Definition 7.1, `AiML.tex:1263-1274`), invariance of $\varphi(x)$ under `IK`-bisimulations is
    defined exclusively over local individuals $d \in D_w$ and $d' \in D_{w'}$ (the carriers of the
    induced birelational models $\mathfrak{B}_{\mathfrak{M}}$ and $\mathfrak{B}_{\mathfrak{M}'}$).
    Theorem 7.2 (`AiML.tex:1276-1280`) states that $\alpha(x) \in \mathcal{L}$ is
    equivalent to $\mathrm{st}(x, \psi)$ for some $\psi \in \mathcal{L}_{\Box\Diamond}$ if and only
    if $\alpha(x)$ is invariant under `IK`-bisimulations, and its proof (`AiML.tex:1335-1338`)
    infers from $\Gamma(x) \cup \{\alpha(x)\} \not\models \Delta(x)$ the existence of a world
    $v \in V$ and a **local** individual $e \in D_v$ separating
    $\langle \Gamma(x) \cup \{\alpha(x)\} : \Delta(x) \rangle$ under $[x \coloneqq e]$.

- **Why unrestricted global `LogicallyEquivalent` fails on expanding-domain `IL`-structures**:
  Over the correspondence signature $\mathrm{Pred} = \mathrm{Prop} \cup \{R\}$ with any
  propositional letter $P \in \mathrm{Prop}$ and distinct variables $x \ne y$, consider the formula
  $$\alpha(x) \coloneqq (\forall y\, P(y)) \to P(x).$$
  1. For every `IL`-structure $\mathfrak{M}$, world $w \in W$, and local individual $d \in D_w$,
     domain monotonicity ($w \le w' \implies d \in D_{w'}$) ensures
     $\mathfrak{M}, w \Vdash^{[x \coloneqq d]} \alpha(x)$. Hence $\alpha(x)$ is invariant under
     `IK`-bisimulations (and world-locally equivalent on $d \in D_w$ to $\mathrm{st}(x, \top)$).
  2. Now compare two two-world `IL`-structures over $W = \{w_0 < w_1\}$ with empty accessibility
     $\mathscr{I}_w(R) = \emptyset$ and empty interpretations for all $Q \ne P$:
     - Expanding-domain $\mathfrak{M}_{\mathrm{exp}}$: $D_{w_0} = \{a\}$, $D_{w_1} = \{a, b\}$
       ($a \ne b$), with $\mathscr{I}_{w_0}(P) = \{a\} = D_{w_0}$ and
       $\mathscr{I}_{w_1}(P) = \{a, b\} = D_{w_1}$. At $w_0$ under $[x \coloneqq b]$
       ($b \in D_{\mathfrak{M}_{\mathrm{exp}}} \setminus D_{w_0}$), $\forall y\, P(y)$ holds at both
       $w_0$ and $w_1$, whereas $b \notin \mathscr{I}_{w_0}(P)$, so
       $\mathfrak{M}_{\mathrm{exp}}, w_0 \nVdash^{[x \coloneqq b]} \alpha(x)$.
     - Constant-domain $\mathfrak{M}_{\mathrm{const}}$: $D'_{w_0} = D'_{w_1} = \{\star\}$, with
       $\mathscr{I}'_{w_0}(P) = \emptyset$ and $\mathscr{I}'_{w_1}(P) = \{\star\}$. Because
       $\star \in D'_{w_0}$, $\mathfrak{M}_{\mathrm{const}}, w_0 \Vdash^{[x \coloneqq \star]}
       \alpha(x)$.
     By structural induction on $\psi \in \mathcal{L}_{\Box\Diamond}$,
     $\mathfrak{M}_{\mathrm{exp}}, w \Vdash^{[x \coloneqq b]} \mathrm{st}(x, \psi) \iff
     \mathfrak{M}_{\mathrm{const}}, w \Vdash^{[x \coloneqq \star]} \mathrm{st}(x, \psi)$ at both
     worlds $w \in \{w_0, w_1\}$. Therefore no $\psi \in \mathcal{L}_{\Box\Diamond}$ can make
     $\mathrm{st}(x, \psi)$ globally equivalent to $\alpha(x)$ across all assignments
     $\rho : \mathrm{Var} \to D_{\mathfrak{M}}$.

- **Verified counterexample and repaired characterization in Lean**:
  - Counterexample: `expandingDomainCounterexampleFormula`,
    `isIKBisimulationInvariant_expandingDomainCounterexampleFormula`,
    `not_exists_logicallyEquivalent_standardTranslation_expandingDomain`, and
    `exists_ikBisimulationInvariant_not_logicallyEquivalent_st` in
    `Papers/arxiv_2606_31879/VanBenthem.lean`.
  - Repaired characterization: evaluating one-variable consequence and logical equivalence over
    assignments with $\rho(x) \in D_w$ (`LocEntails1`, `LocEquivalent1` in `Defs.lean`, and
    `DomainLocalEquivalent` in `VanBenthem.lean`), the paper's proof of Theorem 7.2 (`AiML.tex:1281-1373`) goes
    through in full (`van_benthem_ik` and `van_benthem_ik_locEquivalent1` in
    `Papers/arxiv_2606_31879/VanBenthem.lean`), while the $(\Rightarrow)$ implication from global
    `LogicallyEquivalent` also holds unconditionally
    (`isIKBisimulationInvariant_of_logicallyEquivalent_standardTranslation`).
