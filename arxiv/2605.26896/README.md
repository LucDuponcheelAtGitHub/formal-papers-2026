# Formalization of *Relating forcing relations* (`arXiv:2605.26896`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Michel Viana Smykalla and Hugo Luiz Mariano, *Relating forcing relations* (`arXiv:2605.26896`,
submitted 2026-05-26).

## Formalization Notes

The following discrepancies were identified when formalizing Michel Viana Smykalla and Hugo Luiz
Mariano, *Relating forcing relations* (`arXiv:2605.26896`, submitted 2026-05-26,
`main.tex`). All statement numbers and line references refer to the
compiled text of `main.tex`.

---

### 1. Biconditional Clause Typo in Boolean-Valued Formula Semantics (Section 1, Line 250)

- **Source location**: `main.tex` (`arXiv:2605.26896`), Section 1
  (*Basic forcing notation*), item 5 following Def 1.16 (line 250).
- **Note**: The inductive clause for the Boolean truth value of a biconditional is written
  as
  $$\|\phi(\vec{u}) \leftrightarrow \psi(\vec{u})\| = \|(\psi(\vec{u}) \to \phi(\vec{u})) \land (\psi(\vec{u}) \to \phi(\vec{u}))\|,$$
  repeating $(\psi(\vec{u}) \to \phi(\vec{u}))$ twice rather than taking the conjunction
  $(\phi(\vec{u}) \to \psi(\vec{u})) \land (\psi(\vec{u}) \to \phi(\vec{u}))$ (compare item 5 of
  Lemma 3.10 on line 584, which writes
  $\llbracket (\phi \to \psi) \land (\psi \to \phi) \rrbracket$).
- **Lean counterexample**: `Papers.arxiv_2605_26896.BooleanValuedModel.evalFormula_iff_typo_ne_bool`
  in `Papers/arxiv-2605.26896/DenseMorphisms.lean`, instantiated on the genuine two-element
  complete Boolean algebra `Bool` (`BVSet.{0, 0} Bool`) with $\phi := (0 = 0)$ and
  $\psi := \bot$, proving that the literal duplicated conjunction evaluates to `true` ($\top$)
  whereas the symmetric biconditional evaluates to `false` ($\bot$).
- **Amended formalization**: `Papers.arxiv_2605_26896.BooleanValuedModel.evalFormula_iff`
  (`Papers/arxiv-2605.26896/DenseMorphisms.lean`) defines
  $\|\phi \leftrightarrow \psi\| = \|(\phi \to \psi) \land (\psi \to \phi)\|$.

---

### 2. Zero-Valued Functions in $V^{\mathbb{B}}$ vs. Functional $(B \setminus \{0\})$-Names (Section 3, Lines 493–533)

- **Source location**: `main.tex` (`arXiv:2605.26896`), Section 3
  (*Forcing as Boolean valuation*), Prop 3.5 (lines 493–533), together
  with Def 1.17 (line 264) and Def 3.1 (line 443).
- **Note**: Def 1.17 (line 264) defines the successor stage of the
  Boolean-valued hierarchy by
  $$V_{\alpha^+}^{\mathbb{B}} = \{ f : f \text{ is a function with } \mathrm{im}(f) \subseteq \mathbb{B} \text{ and } \mathrm{dom}(f) \subseteq V_{\alpha}^{\mathbb{B}} \},$$
  which permits pairs $(u, 0_{\mathbb{B}})$ in $f$, whereas Def 3.1
  (line 443) defines $M^{\mathbb{B}}_{\mathrm{fun}}$ as the class of functional
  $(\mathbb{B} \setminus \{0\})$-names (requiring $p \in \mathbb{B} \setminus \{0\}$ for every
  pair $(\dot{y}, p) \in \dot{x}$). Because $0_{\mathbb{B}}$ may appear in $\mathrm{im}(f)$ for
  $f \in V^{\mathbb{B}}$, $M^{\mathbb{B}}_{\mathrm{fun}}$ is a proper subclass of $V^{\mathbb{B}}$
  rather than equal to $V^{\mathbb{B}}$ under the inclusion $g : M^{\mathbb{B}}_{\mathrm{fun}} \to V^{\mathbb{B}}$
  (lines 521–530); moreover, in the inductive construction on lines 501–502, $f_\alpha(v)$ is
  well-defined only when $0_{\mathbb{B}} \notin \mathrm{im}(v)$.
- **Lean counterexample**: `Papers.arxiv_2605_26896.vb_strictly_contains_fun_bool` in
  `Papers/arxiv-2605.26896/FunctionalNames.lean`, instantiated on the genuine nontrivial
  two-element regular-open complete Boolean algebra $\mathrm{RO}(\{\emptyset\}) = \{\emptyset, \{\emptyset\}\}$
  inside `Set.univ`, showing that $u = \{(\emptyset, \emptyset)\}$ belongs to $V_2^{\mathbb{B}} \subseteq V^{\mathbb{B}}$
  yet does not belong to $M^{\mathbb{B}}_{\mathrm{fun}}$ (and that the retraction `retractName`
  collapses both $\emptyset$ and $u$ to $\emptyset$).
- **Amended formalization**: `Papers.arxiv_2605_26896.vbZeroFree_iff_isFunctionalName`
  (`Papers/arxiv-2605.26896/FunctionalNames.lean`) proves that restricting the cumulative hierarchy
  stages (`vbZeroFreeStage`) to functions taking values in $\mathbb{B} \setminus \{0\}$ yields
  exact equality with $M^{\mathbb{B}}_{\mathrm{fun}}$ inside any transitive `ZF` model $M$.

---

### 3. Minor Proof-Prose Typographical Note (Section 2, Line 411)

- In `main.tex`, Section 2, proof of item 4 of
  Theorem 2.4 (line 411), the hypothesis is written
  $q \Vdash^*_{\mathbb{P}} \phi(\dot{x}_1, \dots, \dot{x}_n)$ as a typographical slip for
  $q \Vdash^*_{\mathbb{Q}} \phi(\dot{x}_1, \dots, \dot{x}_n)$. The theorem statement itself (line 399)
  is stated accurately with $q \Vdash^*_{\mathbb{Q}}$ and is formalized directly in
  `Papers.arxiv_2605_26896.forcingAndDenseMorphism` (`Papers/arxiv-2605.26896/ForcingComparison.lean`).

---

### 4. Functional-Name Hypothesis in Corollary 3.13 (Section 3, Lines 666–672)

- **Source location**: `main.tex` (`arXiv:2605.26896v1`), Section 3, Corollary 3.13 (lines 666–672).
- **Note**: Corollary 3.13 states $\llbracket \phi \rrbracket = \|\phi\|$ for formulas with
  $(\mathbb{B} \setminus \{0\})$-names, omitting the word "functional" even though its proof
  invokes Lemma 3.12 (stated for $\dot{x}, \dot{y} \in M^{\mathbb{B}}_{\mathrm{fun}}$).
- **Formalization**: `Papers.arxiv_2605_26896.forcingBoolVal_eq_bvEvalM`
  (`Papers/arxiv_2605_26896/BooleanForcingEquiv.lean`) makes the intended
  `IsFunctionalName (bPoset bSet bZero)` hypothesis explicit on the parameter names.

---

### 5. Category-Swap Typo in Beilinson's Lemma (Section 4, Lemma 4.18)

- **Source location**: `main.tex` (`arXiv:2605.26896v1`), Section 4, Lemma 4.18, item (2).
- **Note**: For a functor $F : \mathcal{C} \to \mathcal{D}$ and a Grothendieck topology $J$ on
  $\mathcal{D}$ with induced topology $J_F$ on $\mathcal{C}$, item (2) writes
  $\mathrm{Sh}_{J_F}(\mathcal{D}) \simeq \mathrm{Sh}_J(\mathcal{C})$, swapping $\mathcal{C}$
  and $\mathcal{D}$.
- **Formalization**: `Papers.arxiv_2605_26896.beilinsonLemma`
  (`Papers/arxiv_2605_26896/SheafForcingEquiv.lean`) states the intended equivalence
  `Sheaf (F.inducedTopology J) (Type w) ≃ Sheaf J (Type w)`.

---

### 6. Cover-Density Hypothesis in the Comparison Lemma (Section 4, Corollary 4.19)

- **Source location**: `main.tex` (`arXiv:2605.26896v1`), Section 4, Corollary 4.19.
- **Note**: Corollary 4.19 asks that every $d \in \mathrm{Obj}(\mathcal{D})$ admit a sieve
  generated by morphisms $(F(C_i) \to d)_{i \in I}$, omitting the requirement that the generated
  sieve covers $d$ in $J$.
- **Formalization**: `Papers.arxiv_2605_26896.comparisonLemma`
  (`Papers/arxiv_2605_26896/SheafForcingEquiv.lean`) includes the intended `[F.IsCoverDense J]`
  condition.

## Source & Attribution

- **Title**: *Relating forcing relations*
- **Author(s)**: Michel Viana Smykalla, Hugo Luiz Mariano
- **Copyright**: Copyright © 2026 Michel Viana Smykalla, Hugo Luiz Mariano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.26896v1 (`arXiv:2605.26896v1`, submitted 2026-05-26); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, examples, lemmas, propositions, theorems, and corollaries
in Sections 1–4 (`main.tex`, lines 96–975) of `arXiv:2605.26896`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms:

1. **Section 1 (`Basic forcing notation`, lines 96–357)**: forcing posets (`(ℕ, ≥, 0)` and Cohen
   forcing $\mathbb{P}_\kappa$), dense/predense/dense-below subsets, filters and $M$-generic
   filters, $\mathbb{P}$-names, generic valuations $\dot{x}_G$ and extensions $M[G]$, the
   9-clause forcing relation $\Vdash^*$, the Truth Lemma, generic extension properties, Boolean
   algebras and Boolean-valued models $V^{\mathbb{B}}$, dense morphisms, and the canonical dense
   morphism $i : \mathbb{P} \to \mathrm{RO}(\mathbb{P}) \setminus \{\emptyset\}$.
2. **Section 2 (`Relating forcing in posets`, lines 359–418)**: recursive name pushforward
   $i_*(\dot{x})$, preimage generic filters $H = i^{-1}(G)$ and $M[H] \subseteq M[G]$, inclusion
   rigidity $G \subseteq H \implies G = H$ for generic filters, and the dense-morphism forcing
   equivalence (Theorem 2.4).
3. **Section 3 (`Forcing as Boolean valuation`, lines 420–698)**: functional names
   $M^{\mathbb{P}}_{\mathrm{fun}}$ and $M^{\mathbb{B}}_{\mathrm{fun}}$, the retraction
   $r : M^{\mathbb{B} \setminus \{0\}} \to M^{\mathbb{B}}_{\mathrm{fun}}$ with $r \circ s = \mathrm{id}$,
   $\mathbf{1} \Vdash^* \dot{x} = r(\dot{x})$, forcing invariance under $r$, Boolean truth values
   $\llbracket \phi \rrbracket$, coincidence $\llbracket \phi(\vec{\dot{x}}) \rrbracket = \|\phi(\vec{\dot{x}})\|_{\mathbb{B}}$
   on functional names, and the first main theorem (Theorem 3.14):
   $$p \Vdash^*_{\mathbb{P}} \phi(\dot{x}_1, \dots, \dot{x}_n) \iff p \Vdash_{\mathbb{B}} \phi(r(i_*(\dot{x}_1)), \dots, r(i_*(\dot{x}_n))).$$
4. **Section 4 (`Forcing, Boolean-valued models and sheaves over Boolean algebras`, lines 703–975)**:
   quotient category objects $\mathrm{Set}^{(\mathbb{B})}$, Grothendieck topologies ($J_{\neg\neg}$
   and $J_{\bigvee}$), Grothendieck toposes, separative posets, Beilinson's lemma, the Comparison
   Lemma, $\mathrm{Sh}_{\neg\neg}(\mathbb{P}) \simeq \mathrm{Sh}_{\neg\neg}(\mathbb{B} \setminus \{\emptyset\})$,
   $\mathrm{Sh}_{\neg\neg}(\mathbb{B} \setminus \{\emptyset\}) \simeq \mathrm{Sh}_{\bigvee}(\mathbb{B})$,
   and the second main theorem (Theorem 4.22):
   $$\mathrm{Sh}_{\neg\neg}(\mathbb{P}) \simeq \mathrm{Sh}_{\bigvee}(\mathbb{B}).$$

Section 5 (`Final remarks and future work`, lines 983–1118) consists of expository commentary and
open research questions on Heyting-valued models, internal von Neumann hierarchies in toposes, and
stack semantics, and contains no theorem statements.

## Module Structure

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Root umbrella | `Papers/arxiv-2605.26896.lean` | Imports and summarizes all 9 modules |
| §1 (first half, L99–206) | `Papers/arxiv-2605.26896/PosetForcing.lean` | `NatDualForcing`, `CohenForcing`, `IsZFDense`, `IsZFPredense`, `IsZFDenseBelow`, `IsZFFilter`, `IsPName`, `PNameForces`, `pNameForces_iff_forces`, `forcingWithPosets_sound_and_complete`, `genericExtension_properties` |
| §1 (second half, L211–357) | `Papers/arxiv-2605.26896/DenseMorphisms.lean` | `PaperBooleanAlgebra`, `BooleanValuedModel`, `lowerPrincipalTopology`, `TopologicalRegularOpen`, `IsDenseMorphism`, `isDenseMorphism_toNonzeroTopologicalRegularOpen`, `IsZFDenseMorphism` |
| §1.2 & §3 support | `Papers/arxiv-2605.26896/InternalBooleanAlgebras.lean` | `IsModelCBA`, `bPoset`, `bSup`, `bInf`, `roSet`, `roLe`, `toRoSetMap`, `isModelCBA_roSet`, `isZFDenseMorphism_toRoSetMap` |
| §2 (L359–418) | `Papers/arxiv-2605.26896/ForcingComparison.lean` | `iPush`, `isGenericFilter_preimage`, `ZFSet.nameVal_iPush`, `completeMorphismExtensions`, `eq_of_isGenericFilter_subset`, `forcingAndDenseMorphism` |
| §3 (first half, L420–533) | `Papers/arxiv-2605.26896/FunctionalNames.lean` | `IsFunctionalName`, `retractName`, `retractName_eq_self_of_isFunctionalName`, `forcesEq_one_retractName`, `retractionPreservesForcing`, `vbStage`, `vbZeroFreeStage`, `vbZeroFree_iff_isFunctionalName` |
| §1.2 & §3 support | `Papers/arxiv-2605.26896/InternalBooleanSemantics.lean` | Internal CBA laws & definability, mutually recursive atomic Boolean truth values `bvEqM` and `bvMemM` |
| §1.2 & §3 support | `Papers/arxiv-2605.26896/InternalBooleanModels.lean` | `bvEqM_refl`, `bvEqM_symm`, `bvEqM_trans`, `bvMemM_congr`, `bvEvalM`, `bvMemM_maxPrinciple`, `maxPrinciple_iSup` |
| §3 (second half, L536–698) & L354–357 | `Papers/arxiv-2605.26896/BooleanForcingEquiv.lean` | `forcingBoolVal`, `pNameForces_iff_le_forcingBoolVal`, `forcingBoolVal_atomic_eq_bv`, `forcingBoolVal_eq_bvEvalM`, `BooleanForces`, `hugoMichelTheorem1`, `hugoMichelTheorem1_omega` |
| §4 (L703–975) | `Papers/arxiv-2605.26896/SheafForcingEquiv.lean` | `BoolQuotObj`, `IsBVFunction`, `doubleNegationTopology`, `IsGrothendieckTopos`, `isSeparative_iff_paper`, `beilinsonLemma`, `comparisonLemma`, `sheavesPosetAlgebraNeBot`, `sheavesNegationAndSup`, `hugoMichelTheorem2`, `sheafDenseNatDualEquivSupRegularOpen` |

Reusable site-theoretic prerequisites extracted during this formalization are placed in:
- `PaperLib/CategoryTheory/Sites/SupTopology.lean` (`CategoryTheory.GrothendieckTopology.supTopology` and the dense-to-sup sheaf equivalence `sheafDenseEquivSupTopology`),
- `PaperLib/CategoryTheory/Sites/BeilinsonComparison.lean` (Beilinson's covering-refinement property `CategoryTheory.Functor.HasBeilinsonProperty`, the Comparison Lemma `sheafComparisonEquiv`, and dense preorder sheaf equivalences `Monotone.sheafDenseEquivOfDenseMorphism`).
