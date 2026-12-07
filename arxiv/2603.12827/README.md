# Formalization of *Are Dependent Types in Set Theory Feasible?* (`arXiv:2603.12827`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Are Dependent Types in Set Theory Feasible?*
- **Author(s)**: Yunsong Yang, Simon Guilloud, Viktor Kunčak
- **Copyright**: Copyright © 2026 Yunsong Yang, Simon Guilloud, and Viktor Kunčak
- **Source**: https://arxiv.org/abs/2603.12827 (`arXiv:2603.12827v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the set-theoretic embedding of dependent function types with universes, universe closure results, bidirectional proof-generation calculus, and polymorphic composition case study from *Are Dependent Types in Set Theory Feasible?* (`arXiv:2603.12827`) in Lean 4 on Mathlib's `ZFSet`.

All proofs are verified with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Tarski's universe axiom (`main.tex:224-226`) is an independent set-theoretic principle beyond ZFC and is represented as an explicit `Prop` hypothesis `Papers.arxiv_2603_12827.TarskiAxiom` passed to the theorems that use it (`thm:T_sort`, the iterated-`universeOf` identity in `thm:T_form`, bidirectional soundness with `universeOf`, and `function_id_comp`). All Section 2 results, Lemma `lem:GrothendieckImpliesIsUniverse`, Lemma `lem:universePiClosure`, the universe-join closure part of Theorem `thm:T_form`, Lemma `lem:pi-subtyping`, concrete infinite Grothendieck universes (`V_ω` and `embeddedUniverse`), and the finite-tower companion of Section 5 are proved unconditionally under standard Lean axioms. Two literal statement discrepancies in `main.tex` are documented in `## Formalization Notes` below, each paired with a compiling counterexample and its sharp repair.

## Module Structure

- `Papers/arxiv_2603_12827.lean`: Root export module re-exporting all three submodules.
- `Papers/arxiv_2603_12827/DependentProduct.lean`: Section 2 set-theoretic embedding (`abs`, `app`, `isFuncOn`, `pi`, `arrow`, `PTSTerm`, `embedTerm`), $\beta$-reduction, `T_abs` (literal counterexample + sharp repair), `T_app`, conversion, Section 4 Lemma `lem:pi-subtyping`, failure of set-theoretic contravariance, and non-vacuity witness.
- `Papers/arxiv_2603_12827/Universes.lean`: Section 3 universe management (`IsGrothendieckUniverse`, `TarskiAxiom`, `IsUniverseLiteral`, repaired `IsUniverse`, `universeOf`, `typeUniverse`, `universeJoin`), Lemma `lem:GrothendieckImpliesIsUniverse` (and full equivalence), counterexample to `lem:universePiClosure` under `IsUniverseLiteral`, repaired Lemma `lem:universePiClosure`, the structure theorem `U = V_{rank U}` and total ordering of universes, `T_sort`, `T_form`, and unconditional concrete Grothendieck universes (`V_ω`, `liftZFSet`, `embeddedUniverse`).
- `Papers/arxiv_2603_12827/Bidirectional.lean`: Section 4 de Bruijn bidirectional proof-generation calculus (`BTerm`, `BCtx`, `BIsUniv`, `BCheck`, `BInfer`, `BSub`, `bidirectional_sound`) and Section 5 polymorphic composition example (`polyComp`, `polyId`, `compIdDerivation`, `function_id_comp`, `function_id_comp_eq`, plus unconditional finite-tower companion `function_id_comp_of_tower` and concrete 6-universe witness in `ZFSet.{5}`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2603_12827.*`) | Notes |
| :--- | :--- | :--- |
| Definition (embedding, `main.tex:166-187`) | `abs`, `app`, `isFuncOn`, `pi`, `arrow`, `PTSTerm`, `embedTerm` | Exact set-theoretic definitions on `ZFSet` |
| Theorem ($\beta$-reduction, `main.tex:194-196`) | `beta_reduction`, `embedTerm_beta` | Unconditional under standard Lean axioms |
| Theorem ($T_{\mathrm{abs}}$, `main.tex:198-202`) | `tAbs`, `tAbs_const`, `embedTerm_tAbs`, `tAbs_literal_false` | Repaired statement + literal counterexample (see Formalization Notes) |
| Theorem ($T_{\mathrm{app}}$, `main.tex:204-208`) | `tApp`, `embedTerm_tApp` | Unconditional under standard Lean axioms |
| Conversion rule (`main.tex:211`) | `conversion` | Equality transport |
| Definition (`def:Grothendieck`, `main.tex:217-222`) | `IsGrothendieckUniverse` | Transitivity, pairing, union, powerset, replacement |
| Definition (Tarski's axiom, `main.tex:224-226`) | `TarskiAxiom` | Explicit `Prop` hypothesis |
| Definition (`isUniverse`, `main.tex:231-240`) | `IsUniverse`, `IsUniverseLiteral` | Repaired unbounded `∀ f` matching `main.tex:229` (see Formalization Notes) |
| Lemma (`lem:GrothendieckImpliesIsUniverse`, `main.tex:243-246`) | `grothendieck_implies_isUniverse`, `isUniverse_iff_isGrothendieckUniverse` | Plus `grothendieck_implies_isUniverseLiteral` |
| `universeOf` & `Type_n` (`main.tex:247-252`) | `universeOf`, `typeUniverse` | Defined via `Classical.epsilon` |
| Lemma (`lem:universePiClosure`, `main.tex:256-259`) | `IsUniverse.pi_mem`, `universePiClosure_literal_false` | Repaired under `IsUniverse` + counterexample under `IsUniverseLiteral` |
| Theorem (`thm:T_sort`, `main.tex:262-264`) | `tSort`, `mem_universeOf` | Conditional on `TarskiAxiom`; local witness `universeOf_spec_of_exists` |
| Theorem (`thm:T_form`, `main.tex:266-272`) | `universeJoin`, `tForm_pi`, `tForm_join_iterate`, `tForm` | Total ordering `isUniverse_subset_total` yields `U₁ ⊔ U₂ = U₁ ∪ U₂` |
| Section 4 bidirectional modes (`main.tex:279-299`) | `BCheck`, `BInfer`, `BSub`, `bidirectional_sound` | Soundness into `ZFSet` membership and inclusion |
| Lemma (`lem:pi-subtyping`, `main.tex:303-306`) | `pi_subtyping`, `not_pi_contravariant` | Covariant codomain + failure of domain contravariance |
| Section 5 example (`main.tex:312-345`) | `polyComp`, `polyId`, `compIdDerivation`, `function_id_comp`, `function_id_comp_eq`, `function_id_comp_of_tower` | End-to-end derivation + unconditional 6-universe witness `function_id_comp_tower_nonvacuity` |

## Formalization Notes

1. **Theorem `thm:T_abs` (`main.tex:198-202`, `arXiv:2603.12827`) — clarified abstraction body vs. codomain family**:
   The printed statement reads: *"If $\forall x \in T_1.\, u \in L(x)$ then $\operatorname{abs}(T_1)(L) \in \operatorname{Pi}(T_1)(L)$."* Taken literally, the symbol $u$ is not bound to the abstraction body and the same function $L$ appears on both sides of $\in$, so whenever $T_1$ is nonempty, $\operatorname{abs}(T_1)(L) \in \operatorname{Pi}(T_1)(L)$ implies $L(x) = \operatorname{app}(\operatorname{abs}(T_1)(L))(x) \in L(x)$ by $\beta$-reduction, contradicting Foundation (`ZFSet.mem_irrefl`). We record this refutation under standard Lean axioms in `Papers.arxiv_2603_12827.abs_notMem_pi_self` and `Papers.arxiv_2603_12827.tAbs_literal_false` (on $T_1 = \{\emptyset\}$, $u = \emptyset$, $L(x) = \{\emptyset\}$), and formalize the intended typing rule in `Papers.arxiv_2603_12827.tAbs`: for a body family $F$ and codomain family $L$, if $\forall x \in T_1.\, F(x) \in L(x)$, then $\operatorname{abs}(T_1)(F) \in \operatorname{Pi}(T_1)(L)$ (together with the constant-body specialization `tAbs_const`).

2. **Definition `isUniverse` (`main.tex:231-240`) and Lemma `lem:universePiClosure` (`main.tex:256-259`, `arXiv:2603.12827`) — clarified quantifier scope in functional replacement**:
   The prose at `main.tex:229` motivates `isUniverse` as requiring *"closure under images of functions $f : A \to U$"*, while the displayed formula at `main.tex:237` writes $\forall A \in U.\; \forall f \in U.\; (f : A \to U \Rightarrow \mathrm{range}(f) \in U)$ with $f$ restricted to $U$. Because $\mathrm{range}(f) \subseteq \bigcup\bigcup f$, any transitive set closed under $\bigcup$ and $\mathcal{P}$ automatically satisfies this bounded clause (`isUniverseLiteral_iff_no_replacement`). In particular, $U = V_{\omega + \omega}$ satisfies the literal predicate `IsUniverseLiteral` (`isUniverseLiteral_vonNeumann_omega_add_omega`), yet fails closure under dependent products: for $T_1 = \omega \in V_{\omega + \omega}$ and $T_2(x) = V_{\omega + \mathrm{rank}(x) + 1} \in V_{\omega + \omega}$, the dependent product $\Pi(x : T_1).\, T_2(x)$ does not belong to $V_{\omega + \omega}$ (`Papers.arxiv_2603_12827.universePiClosure_literal_false`). Dropping the spurious $f \in U$ restriction in `Papers.arxiv_2603_12827.IsUniverse` (quantifying over all set functions $f : A \to U$) matches the prose at `main.tex:229`, is equivalent to `IsGrothendieckUniverse` (`isUniverse_iff_isGrothendieckUniverse`), proves `lem:universePiClosure` (`IsUniverse.pi_mem`), and yields total ordering of universes via `U = V_{\mathrm{rank}(U)}` (`IsUniverse.eq_vonNeumann_rank`, `isUniverse_subset_total`), allowing `U₁ ⊔ U₂ := U₁ ∪ U₂` directly as noted at `main.tex:273`.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Papers.arxiv_2603_12827.TarskiAxiom` (`Papers.arxiv_2603_12827.Universes`) — Tarski's universe axiom (`main.tex:224-226`, independent of ZFC). Used by: `Papers.arxiv_2603_12827.universeOf_spec`, `Papers.arxiv_2603_12827.isUniverse_universeOf`, `Papers.arxiv_2603_12827.mem_universeOf`, `Papers.arxiv_2603_12827.subset_universeOf`, `Papers.arxiv_2603_12827.tSort`, `Papers.arxiv_2603_12827.isUniverse_universeOf_iterate`, `Papers.arxiv_2603_12827.isUniverse_universeOf_iterate_of_isUniverse`, `Papers.arxiv_2603_12827.universeOf_iterate_subset`, `Papers.arxiv_2603_12827.universeOf_iterate_mem`, `Papers.arxiv_2603_12827.tForm_join_iterate`, `Papers.arxiv_2603_12827.tForm`, `Papers.arxiv_2603_12827.BIsUniv.sound`, `Papers.arxiv_2603_12827.bidirectional_sound`, `Papers.arxiv_2603_12827.BCheck.sound`, `Papers.arxiv_2603_12827.BInfer.sound`, `Papers.arxiv_2603_12827.BSub.sound`, `Papers.arxiv_2603_12827.function_id_comp`, `Papers.arxiv_2603_12827.function_id_comp_eq`.
