# A Typing System for the Linear Lambda-Calculus in de Bruijn Notation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source inspected: `LSFA9.tex` (`arXiv:2607.20181`, EPTCS 449, 2026,
pp. 71–87, DOI: `10.4204/EPTCS.449.5`).

### 1. Empty-Environment Boundary Case in Environment Minimality and Proposition 6

- **Source location**: `LSFA9.tex`, Section 4, lines 817–823 (definition of
  minimality of an environment with respect to a term and Proposition 6) and lines 825–828 (proof
  of Proposition 6), in `arXiv:2607.20181`.
- **Statement in source**: For $\Gamma \in \mathbf{env}$ and $t \in \mathbf{lt}$, $\Gamma$ is
  defined to be *minimal with respect to $t$* if and only if $(|\Gamma| - 1) \in \mathrm{fv}(t)$
  and for all $i \in \mathrm{fv}(t)$, $i < |\Gamma|$. Proposition 6 then states that for every
  $\Gamma \in \mathbf{env}$, $t \in \mathbf{lt}$, and $\alpha \in \mathbf{ty}$,
  $$\vdash_{\textsc{ll}} \{\Gamma\}\; t : \alpha\; \{\bot\bot\}$$
  holds if and only if $t$ is a linear $\lambda$-term, $\Gamma$ is minimal with respect to $t$, and
  $\vdash_{\textsc{st}} \Gamma \vdash t : \alpha$.
- **Discrepancy on $\Gamma = ()$**: By Definition 3 (`LSFA9.tex`, lines 266–271),
  $\mathbf{env} = \bigcup_{n \in \mathbb{N}} \mathbf{ty}^n$ includes the empty environment
  $\Gamma = () \in \mathbf{ty}^0$ of length $|\Gamma| = 0$ (used in the paper, e.g., in
  Equation `(8)`, lines 420–422, to type closed linear combinators). For
  $\Gamma = ()$, the unguarded condition $(|\Gamma| - 1) \in \mathrm{fv}(t)$ becomes
  $-1 \in \mathrm{fv}(t)$ over $\mathbb{Z}$, whereas $\mathrm{fv}(t) \subseteq \mathbb{N}$ by
  Definition 5 (and for any closed term, $\mathrm{fv}(t) = \emptyset$ has no elements at all).
  In the proof of Proposition 6 (lines 826–827), the step deducing $(|\Gamma| - 1) \in \mathrm{fv}(t)$
  from $\forall i,\, 0 \le i < |\Gamma| \implies i \in \mathrm{fv}(t)$ requires $|\Gamma| \ge 1$ so
  that $0 \le |\Gamma| - 1 < |\Gamma|$.
- **Formal counterexample**: `Papers.arxiv_2607_20181.llTyping_nil_id_not_isMinimalEnvLiteral` in
  `Papers/arxiv_2607_20181/LinearTyping.lean`. For any constant typing assignment
  `τ : C → Ty A` and atomic type `a : A`, taking the empty environment `Γ = []`, the closed linear
  identity term `t = .abs (.var 0)` ($\lambda\, 0$), and the simple type `α = .arr (.atom a) (.atom a)`
  ($a \to a$), one has:
  1. `LLTyping τ (envToFEnv []) (.abs (.var 0)) (.arr (.atom a) (.atom a)) (minEnv 0)` and
     `IsMinEnv (minEnv 0)`;
  2. `IsLinear (.abs (.var 0))` and `STTyping τ [] (.abs (.var 0)) (.arr (.atom a) (.atom a))`;
  3. `¬ IsMinimalEnvLiteral [] (.abs (.var 0))`, where `IsMinimalEnvLiteral` encodes the unguarded
     condition `((Γ.length : ℤ) - 1 ∈ (Nat.cast : ℕ → ℤ) '' fv t) ∧ ∀ i ∈ fv t, i < Γ.length`.
- **Formalized statement**: `Papers.arxiv_2607_20181.IsMinimalEnv` in
  `Papers/arxiv_2607_20181/LinearTyping.lean` guards the top-index membership condition by
  `0 < Γ.length`:
  `(0 < Γ.length → Γ.length - 1 ∈ fv t) ∧ ∀ i ∈ fv t, i < Γ.length`.
  With `IsMinimalEnv`, Proposition 6 holds unconditionally for all $\Gamma \in \mathbf{env}$,
  including closed linear $\lambda$-terms (`Papers.arxiv_2607_20181.llTyping_minEnv_iff` and
  `Papers.arxiv_2607_20181.exists_llTyping_isMinEnv_iff`), while
  `Papers.arxiv_2607_20181.llTyping_minEnv_iff_isMinimalEnvLiteral_of_ne_nil` establishes the
  literal unguarded equivalence for every nonempty environment `Γ ≠ []`.

## Source & Attribution

- **Title**: *A Typing System for the Linear Lambda-Calculus in de Bruijn Notation*
- **Author(s)**: Philippe de Groote, Vincent Tourneur
- **Copyright**: Copyright © 2026 Philippe de Groote, Vincent Tourneur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.20181 (`arXiv:2607.20181v1`); DOI: https://doi.org/10.4204/EPTCS.449.5; EPTCS 449, 2026, pp. 71-87
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This directory formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
all mathematical definitions, typing systems, lemmas, propositions, and worked examples in
Sections 2–6 of `arXiv:2607.20181` (no external axiomatizations or unproven assumptions are used).
All declarations reside in `namespace Papers.arxiv_2607_20181` and are re-exported by
`Papers/arxiv_2607_20181.lean`.

De Groote and Tourneur study typing disciplines for the implicative linear $\lambda$-calculus when
terms are represented in nameless de Bruijn notation:

1. **Syntactic linearity vs. quasi-linearity (Section 2)**: Because free de Bruijn indices point
   right-to-left into a typing environment, a linear $\lambda$-term must use every bound variable
   once, use every free index at most once, and have downward-closed free indices (`IsLinear`),
   whereas arbitrary subterms satisfy only the first two conditions (`IsQuasiLinear`).
2. **Fragmentary environments and `⊢_fll` (Section 3)**: Extending simple types by a placeholder
   $\bot$ for discarded declarations yields quasi-types (`QTy`) and fragmentary environments
   (`FEnv`) equipped with partial addition, partial subtraction, and a flat partial order $\sqsubseteq$.
   The multiplicative-flavoured system `FLLTyping` (`⊢_fll`) types all and only the quasi-linear
   simply typed $\lambda$-terms.
3. **Resource-consumption typing `⊢_ll` (Section 4)**: Following Hodas and Miller's input/output
   resource management, `LLTyping` derives judgements $\{ \Gamma \}\; t : \alpha\; \{ \Delta \}$
   without disjointness provisos or non-deterministic context splitting. Derivability in `LLTyping`
   characterizes quasi-linear simply typed $\lambda$-terms in general, and linear simply typed
   $\lambda$-terms when the residual environment is minimal (`minEnv`).
4. **De Bruijn $\beta$-reduction and subject reduction (Sections 5–6)**: De Bruijn index lifting
   $\uparrow^k_i(t)$, capture-avoiding index substitution $t[i := u]$, $\beta$-contraction
   $t \to_\beta u$, and its reflexive-transitive closure preserve `LLTyping` derivations
   (`LLTyping.subject_reduction`, `LLTyping.subject_reduction_betaReduce`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2: Simply typed $\lambda$-calculus and linearity (Defs. 1–6, Fig. 2) | `Papers/arxiv_2607_20181/Syntax.lean` | `Term`, `Ty`, `Env`, `envGet`, `STTyping`, `occ`, `fv`, `IsSubterm`, `IsQuasiLinear`, `IsLinear`, `parseTreeExample`, `isLinear_abs_app_var_one_zero`, `not_isLinear_abs_app_var_two_zero` |
| Section 3: Fragmentary environments and `⊢_fll` (Defs. 7–14, Fig. 3, Lemmas 1–3, Props. 1–2) | `Papers/arxiv_2607_20181/FragmentaryEnv.lean` | `QTy`, `FEnv`, `envToFEnv`, `qtyAdd`, `qtySub`, `QTyLE`, `fenvAdd`, `fenvSub`, `FEnvLE`, `FEnvDisjoint`, `minEnv`, `IsMinEnv`, `FLLTyping`, `FLLTyping.occ_cases`, `exists_fllTyping_of_stTyping`, `isQuasiLinear_and_exists_stTyping_of_fllTyping`, `fenvAdd_fenvSub_eq_fenvSub_fenvSub`, `fenvAdd_fenvSub`, `fenvSub_fenvSub_self`, `compCombinator` |
| Section 4: Linear typing system `⊢_ll` (Fig. 4, Lemmas 4–7, Props. 3–6) | `Papers/arxiv_2607_20181/LinearTyping.lean` | `LLTyping`, `LLTyping.fenvLE`, `LLTyping.occ_cases`, `LLTyping.isQuasiLinear`, `LLTyping.exists_stTyping`, `IsCompatible`, `exists_llTyping_of_stTyping`, `IsMinimalEnv`, `IsMinimalEnvLiteral`, `llTyping_minEnv_iff`, `llTyping_minEnv_iff_isMinimalEnvLiteral_of_ne_nil`, `llTyping_nil_id_not_isMinimalEnvLiteral`, `fenvAdd_isSome_of_fenvLE`, `fenvSub_isSome_of_fenvLE`, `LLTyping.fenvAdd`, `LLTyping.fenvSub` |
| Section 5: $\beta$-reduction with de Bruijn indices (Defs. 15–17) | `Papers/arxiv_2607_20181/Reduction.lean` | `lift`, `subst`, `BetaContract`, `BetaReduce`, `STTyping.lift_insert` |
| Section 6: Substitution lemmas and subject reduction (Lemmas 8–10, Prop. 7) | `Papers/arxiv_2607_20181/SubjectReduction.lean` | `LLTyping.subst_unused`, `LLTyping.lift_insert`, `LLTyping.subst_consumed`, `LLTyping.subject_reduction`, `LLTyping.subject_reduction_betaReduce`, `isLinear_and_isMinimalEnv_and_stTyping_of_betaReduce`, `subjectReduction_compCombinator_benchmark` |
