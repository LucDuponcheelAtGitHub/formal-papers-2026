# Weakly Q-ideals of commutative rings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Mahdi Anbarloei**, *"Weakly Q-ideals of commutative rings"*, `arXiv:2606.08055v1` (submitted 2026-06-06).

## Formalization Notes

All references below are to the compiled text of `wQideals.tex` (`arXiv:2606.08055v1`).

### 1. Missing Properness Hypothesis $I \neq A$ in Colon/Product and Radical Criteria

#### Source Locations (`arXiv:2606.08055v1`)
- **Theorem `\label{4}` (`wQideals.tex`, lines 148–157)**: Five-fold equivalence between (1) $I$ being a weakly $Q$-ideal and (2)–(5) colon/product conditions over ideals $I$ and $Q$ of $A$, without assuming $I \neq A$.
- **Unlabelled Proposition, part (2) (`wQideals.tex`, line 176)**: Asserts that if $I$ is a weakly $Q$-ideal for every ideal $Q$ strictly containing $\sqrt{I}$ and $0$ is a quasi-prime ideal of $A$, then $\sqrt{I}$ is a weakly prime ideal, without assuming $I \neq A$.

#### Note
Both statements omit the hypothesis $I \neq A$ (required by the definition of weakly $Q$-ideal and weakly prime ideal, which insists that the ideal be proper). Taking $A = \mathbb{Z}$ and $I = \mathbb{Z}$:
- In Theorem `\label{4}` with $Q = \langle 0 \rangle$ (indeed any ideal $Q$), conditions (2)–(5) hold (either $(A : x) = A$ and $A \notin A$ makes (3) vacuous, while $x \in A$ makes (4) and $I_2 \subseteq A$ makes (5) trivial), yet $I = A$ is not a weakly $Q$-ideal.
- In the unlabelled Proposition, part (2), $\langle 0 \rangle \le \mathbb{Z}$ is quasi-prime and $\sqrt{\mathbb{Z}} = \mathbb{Z}$ has no strictly larger ideals $Q$, so the universal hypothesis holds vacuously, yet $\sqrt{\mathbb{Z}} = \mathbb{Z}$ is not weakly prime.

#### Lean Counterexamples & Repairs
- Counterexamples: `Papers.arxiv_2606_08055.erratum_tfae_isWeaklyQIdeal_top_int` and `Papers.arxiv_2606_08055.erratum_isWeaklyPrime_radical_top_int` in [`Characterizations.lean`](Papers/arxiv_2606_08055/Characterizations.lean).
- Amended theorems: `Papers.arxiv_2606_08055.tfae_isWeaklyQIdeal` and `Papers.arxiv_2606_08055.isWeaklyPrime_radical_of_forall_gt` (both adding `hI : I ≠ ⊤`).

### 2. Omitted Hypotheses in Direct Product Characterization

#### Source Location (`arXiv:2606.08055v1`)
- **Theorem `\label{8}` (`wQideals.tex`, lines 233–247)**: States that for rings $A_1, A_2$ and ideals $I_i, Q_i \le A_i$ with $I_1 \times I_2$ a nonzero proper ideal of $A_1 \times A_2$, the following are equivalent:
  1. $I_1 \times I_2$ is a weakly $(Q_1 \times Q_2)$-ideal of $A_1 \times A_2$;
  2. ($I_1$ is a $Q_1$-ideal of $A_1$ and $I_2 = A_2$) or ($I_2$ is a $Q_2$-ideal of $A_2$ and $I_1 = A_1$);
  3. $I_1 \times I_2$ is a $(Q_1 \times Q_2)$-ideal of $A_1 \times A_2$.

#### Discrepancies
Two independent conditions are omitted from the statement:
1. **(2) requires $Q_2 = A_2$ (resp. $Q_1 = A_1$)**: when $I_1$ is a $Q_1$-ideal and $I_2 = A_2$, condition (2) holds even if $Q_2 \neq A_2$. In that case $I_1 \times A_2 \nsubseteq Q_1 \times Q_2$, violating both (1) and (3). For instance, on $\mathbb{Z} \times \mathbb{Z}$ with $Q_1 = I_1 = \langle 2 \rangle$, $Q_2 = \langle 2 \rangle$, and $I_2 = \mathbb{Z}$, $I_1 \times I_2$ is nonzero and proper and (2) holds, while $(0, 1) \in I_1 \times I_2 \setminus Q_1 \times Q_2$ refutes both (1) and (3).
2. **Ambient top ideal $Q_1 = A_1, Q_2 = A_2$**: every proper ideal of a ring is an $A$-ideal (for $Q = A$, the condition $x \notin A$ is vacuous). Hence on $\mathbb{Z} \times \mathbb{Z}$ with $Q_1 = Q_2 = \mathbb{Z}$ and $I_1 = I_2 = \langle 2 \rangle$, $I_1 \times I_2$ is a nonzero proper ideal satisfying (1) and (3) while neither $I_1 = \mathbb{Z}$ nor $I_2 = \mathbb{Z}$ holds.

#### Lean Counterexamples & Repairs
- Counterexamples: `Papers.arxiv_2606_08055.erratum_prod_qideal_without_top_int` and `Papers.arxiv_2606_08055.erratum_prod_top_ambient_int` in [`Constructions.lean`](Papers/arxiv_2606_08055/Constructions.lean).
- Amended theorems: `Papers.arxiv_2606_08055.tfae_isWeaklyQIdeal_prod` (under `[Nontrivial A₁] [Nontrivial A₂]`, adding `Q₂ = ⊤` / `Q₁ = ⊤` to the first two disjuncts and including the `Q₁ = ⊤ ∧ Q₂ = ⊤` branch in (2)) and `Papers.arxiv_2606_08055.tfae_isWeaklyQIdeal_prod_of_prod_ne_top` (which drops the third disjunct under the additional hypothesis `Q₁.prod Q₂ ≠ ⊤`).

### 3. Routine Minor Formalization Notes (Non-Substantive)

- **Proposition, part (1) (`wQideals.tex`, line 175)**: As evidenced by the printed proof ("Assume that $I$ is not radical", line 185), the non-radical assumption is an outer hypothesis (`¬ I.IsRadical`) rather than part of the universal condition on $Q$. The witness `not_isWeaklyPrimary_span_six_int` in [`Characterizations.lean`](Papers/arxiv_2606_08055/Characterizations.lean) confirms that `¬ I.IsRadical` cannot be moved inside the universal quantifier over $Q$ (dropping it outright as an outer hypothesis fails only at $I = A$, and holds for every proper ideal $I \neq A$).
- **Routine nontrivial-ring assumptions**: Since Lean's `CommRing` typeclass includes the zero ring `{0}`, the standard nontrivial-ring assumption (`A ≠ {0}`) is made explicit via `[Nontrivial A]` in Theorem `\label{2}` (`isWeaklyJIdeal_iff_forall_isMaximal`, so $\mathrm{Max}(A)$ is nonempty) and via `[Nontrivial A₁] [Nontrivial A₂]` in Theorem `\label{8}` (`tfae_isWeaklyQIdeal_prod`, whose printed proof uses $(I_1 \times A_2)^2 \neq 0$; `isWeaklyQIdeal_prod_not_isQIdeal_subsingleton_factor` in [`Constructions.lean`](Papers/arxiv_2606_08055/Constructions.lean) documents why Lean's `[CommRing]` requires these typeclasses over `RatDual2 × PUnit`).
- **Minor notation typos**: Corollary `\label{6}` (line 215) writes "$R$-module" for "$A$-module", Theorem `\label{7}`(1) (line 229) writes $x/s_1 \notin Q$ for $x/s_1 \notin S^{-1}Q$, Theorem `\label{8}` proof (line 244) writes $I_1 \times A_1$ for $I_1 \times A_2$, and Theorem `\label{10}` (lines 262–272) declares an unused submodule $N$ and writes $R(+)M$ / "$Q$-ideal" for $A(+)M$ / "weakly $Q$-ideal"; these are formalized cleanly with the intended mathematical types and statements.

## Source & Attribution

- **Title**: *Weakly Q-ideals of commutative rings*
- **Author(s)**: Mahdi Anbarloei
- **Copyright**: Copyright © 2026 Mahdi Anbarloei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.08055 (`arXiv:2606.08055v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source coverage**: Formalizes every definition, example, proposition, theorem, and corollary from Sections 1–2 of `wQideals.tex` (`arXiv:2606.08055v1`, strictly before `\end{document}` and excluding `%`-commented draft lines), on canonical Mathlib ideals, local rings, localizations, direct products, and trivial square-zero extensions (`TrivSqZeroExt`).
- **Statement clarifications & repairs**: Routine nontrivial-ring assumptions are made explicit (`[Nontrivial A]` in the maximal-ideal characterization of weakly $J$-ideals and `[Nontrivial A₁] [Nontrivial A₂]` in the direct-product characterization); redundant hypotheses ($B$ nonempty when $B \nsubseteq I$, $Q \cap S = \varnothing$ in the backward localization theorem, and unused properness/submodule parameters in the idealization theorems) are omitted cleanly so those Lean results strictly generalize the printed statements; missing hypotheses in the colon/product characterization, the weakly prime radical criterion, and the direct-product characterization are repaired and documented with compiling Lean counterexamples in `## Formalization Notes`.

## Module Map

| Source section / result (`wQideals.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| §1–§2 Def. 2.1, Ex. 2.2, Prop. `\label{1}`, `Z_I(A)` | [`Defs.lean`](Papers/arxiv_2606_08055/Defs.lean) | `IsWeaklyPrime`, `IsWeaklyPrimary`, `IsWeaklyJIdeal`, `IsWeaklyNIdeal`, `IsQIdeal`, `IsQuasiPrime`, `IsWeaklyQIdeal`, `idealZeroDivisors`, `IsWeaklyQIdeal.le`, `isWeaklyQIdeal_bot_zmod_thirty`, `not_isQIdeal_bot_zmod_thirty` |
| §2 Thms. `\label{2}`–`\label{4}`, unlabelled Props., Thm. `\label{5}`, Cor. `\label{6}` | [`Characterizations.lean`](Papers/arxiv_2606_08055/Characterizations.lean) | `isWeaklyJIdeal_iff_forall_isMaximal`, `tfae_isLocalRing_isWeaklyQIdeal`, `tfae_isWeaklyQIdeal`, `isWeaklyPrimary_of_not_isRadical`, `isWeaklyPrime_radical_of_forall_gt`, `tfae_isWeaklyPrimary`, `isWeaklyQIdeal_iInf`, `isWeaklyQIdeal_colon`, `sq_eq_bot_of_isWeaklyQIdeal_not_isQIdeal`, `subsingleton_of_isWeaklyQIdeal_not_isQIdeal_of_smul_top` |
| §2 Thms. `\label{7}`–`\label{10}`, Nagata idealization | [`Constructions.lean`](Papers/arxiv_2606_08055/Constructions.lean) | `isWeaklyQIdeal_map_localization`, `isWeaklyQIdeal_of_map_localization`, `tfae_isWeaklyQIdeal_prod`, `tfae_isWeaklyQIdeal_prod_of_prod_ne_top`, `isIdeal_prodSet_iff_smul_le`, `isWeaklyQIdeal_of_prodIdeal`, `isWeaklyQIdeal_prodIdeal_top_iff` |
| Umbrella module | [`../arxiv-2606.08055.lean`](Papers/arxiv_2606_08055/) | Re-exports `Defs`, `Characterizations`, and `Constructions` |
