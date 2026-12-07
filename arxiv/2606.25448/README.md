# Towards an HRS Category in TermCOMP (`arXiv:2606.25448`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 (`v4.36.0`) formalization under standard Lean axioms of
Johannes Niederhauser and Aart Middeldorp, *Towards an HRS Category in TermCOMP*
(`arXiv:2606.25448`), proving every definition, lemma, theorem, corollary, and concrete example
in the paper.

## Source & Attribution

- **Title**: *Towards an HRS Category in TermCOMP*
- **Author(s)**: Johannes Niederhauser, Aart Middeldorp
- **Copyright**: \Copyright{Johannes Niederhauser and Aart Middeldorp}
- **Source**: https://arxiv.org/abs/2606.25448 (`arXiv:2606.25448v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live under `namespace Papers.arxiv_2606_25448` and are re-exported by
[`Papers/arxiv_2606_25448.lean`](Papers/arxiv_2606_25448/).

| Module | Contents |
| :--- | :--- |
| [`Syntax.lean`](Papers/arxiv_2606_25448/Syntax.lean) | Church-style locally nameless simply-typed $\lambda$-terms (`TTerm`) over `Cslib`'s `Stlc.Ty`, higher-order signatures (`Signature`), spine decomposition (`multiApp`/`spineHead`/`spineArgs`), opening/closing, and simultaneous capture-avoiding substitution (`psubst`). |
| [`Typing.lean`](Papers/arxiv_2606_25448/Typing.lean) | Typing relation (`HasType`), strong normalization bridge to `Cslib`'s `Stlc.strong_norm`, full $\beta$- and $\eta$-reduction (`FullBetaStep`, `FullEtaStep`), subject reduction, subterms (`Subterm`), capturing contexts (`Ctx`), and finite substitutions (`Subst`). |
| [`Confluence.lean`](Papers/arxiv_2606_25448/Confluence.lean) | Parallel $\beta$-reduction (`ParBetaStep`), diamond property (`parBetaStep_diamond`) and Church–Rosser confluence (`confluent_fullBetaStep`) via `Cslib`'s `Relation.Diamond.to_confluent`, unique $\beta$-normal forms (`betaNF`), and $\beta$/$\eta$ commutation. |
| [`EtaLong.lean`](Papers/arxiv_2606_25448/EtaLong.lean) | $\eta$-long normal forms (`IsEtaLong`), closure under substitution and $\beta$-reduction (`IsEtaLong.subst`, `IsEtaLong.fullBeta_steps`), and Akama's restricted $\eta$-expansion characterization (`RestrictedEtaExpStep`, `isEtaLong_iff_normal_restrictedEtaExp`). |
| [`NormalForms.lean`](Papers/arxiv_2606_25448/NormalForms.lean) | $\beta\eta$-long normal forms (`IsBetaEtaLongNF`), **Lemma 1** (`betaNF_subst_mem_betaEtaLongNF`), canonical $\eta$-long expansion (`etaExpand`, `etaLong`, `betaEtaLongNF`), and context extraction/replacement. |
| [`Rewriting.lean`](Papers/arxiv_2606_25448/Rewriting.lean) | HRS rules and steps (`IsHRSRule`, `IsHRS`, `HRSStep`), **Definitions 1–8** (`IsEPAT`, `IsEPRS`, `IsConsistentArity`, `IsSTMRSRule`, `MetaSubst`, `metaSubst`, `IsSTMRS`, `STMRSStep`, `BetaNormStep`, `IsWellBehavedTerm`, `IsQuasiWellBehavedTerm`, `IsWellBehavedSTMRS`, `MetaSubst.toSubst`, `Subst.toMetaSubst`), and soundness of $\theta^\lambda$/$\gamma^{-\lambda}$. |
| [`Main.lean`](Papers/arxiv_2606_25448/Main.lean) | **Lemmas 2–5** (`lhs_metaSubst_mem_betaEtaLongNF`, `im_metaSubst_subset_betaEtaLongNF`, `lhs_toMetaSubst_toSubst_betaEtaLongNF`, `metaSubst_betaNF_eq_toSubst_betaNF`), **Theorem 1** (`stmrs_betaNorm_iff_eprs`), and **Corollary 1** (`terminating_betaNorm_stmrs_iff_eprs`). |
| [`Examples.lean`](Papers/arxiv_2606_25448/Examples.lean) | **Examples 1, 3, and 5**, plus concrete joint non-vacuity witnesses for Theorem 1 (`example5_stmrs_and_hrs_step`) and Corollary 1 (`corollary1_nonvacuous_witness`). |
| [`ExamplesExtra.lean`](Papers/arxiv_2606_25448/ExamplesExtra.lean) | **Examples 2 and 4** (the 3-rule disjoint-union `case`/`inl`/`inr` system and all seven well-behaved / quasi-well-behaved / neither classifications). |

## Upstream Library Reuse

This formalization directly reuses the following upstream `Cslib` and `Mathlib` components:

- **Simple types (`Cslib`)**: `Cslib.LambdaCalculus.LocallyNameless.Stlc.Ty` (with `Ty.base`, `Ty.arrow`, and `⤳` notation).
- **Untyped locally nameless terms & STLC strong normalization (`Cslib`)**: `Cslib.LambdaCalculus.LocallyNameless.Untyped.Term`, `Cslib.LambdaCalculus.LocallyNameless.Stlc.Typing`, and `Cslib.LambdaCalculus.LocallyNameless.Stlc.strong_norm` (bridged via type erasure `TTerm.erase` and `HasType.to_cslib_typing`).
- **Abstract rewriting relations (`Cslib` & `Mathlib`)**: `Relation.Diamond`, `Relation.Diamond.to_confluent`, `Relation.Confluent`, `Relation.Normal`, `Relation.SN`, `Relation.Terminating`, `Relation.ReflTransGen`, and `Relation.EqvGen`.

## Formalized Results (1:1 Mapping)

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2606_25448` | Notes |
| :--- | :--- | :--- |
| Section 2: Simple types, signatures, $\lambda$-terms, subterms, contexts, substitutions (`338–425`) | `Signature`, `TTerm`, `HasType`, `Subterm`, `Ctx`, `Subst`, `FullBetaStep`, `FullEtaStep`, `IsBetaNF`, `betaNF`, `IsEtaLong`, `IsBetaEtaLongNF`, `etaLong`, `betaEtaLongNF` | Church-style locally nameless STLC with strong normalization from `Cslib`. |
| **Lemma 1** (`lem:nfbelsubst`, `426–430`) | `betaNF_subst_mem_betaEtaLongNF` | $s \in \mathrm{NF}(\beta\eta^{-1})$ and $\mathrm{Im}(\gamma) \subseteq \mathrm{NF}(\beta\eta^{-1}) \implies s\gamma{\downarrow_\beta} \in \mathrm{NF}(\beta\eta^{-1})$. |
| Section 2: HRS rules and rewrite relation (`432–446`) | `Rule`, `IsHRSRule`, `IsHRS`, `HRSStep` | Mayr–Nipkow HRS rewrite step ${\to_{\mathcal{R}}} \subseteq \mathrm{NF}(\beta\eta^{-1}) \times \mathrm{NF}(\beta\eta^{-1})$. |
| **Definition 1** (`def:epat`, `462–468`) | `IsEPATWith`, `IsEPAT` | Extended patterns (EPATs) via `SubtermAvoiding` and `Relation.EqvGen FullEtaStep`. |
| **Example 1** (`470–480`) | `example1_epat1`, `example1_epat2`, `example1_epat3`, `example1_not_epat1`, `example1_not_epat2` | All three positive EPATs and both negative non-EPATs proved. |
| **Definition 2** (`482–486`) | `IsEPRSRule`, `IsEPRS` | Extended pattern rules and extended pattern rewrite systems (EPRSs). |
| **Example 2** (`exa:eprs`, `488–519`) | `example2_rule1_wb`, `example2_rule2_wb`, `example2_rule3_wb`, `example2_isWellBehavedSTMRS`, `example2_isEPRS` | Disjoint-union `case`/`inl`/`inr` 3-rule system verified as well-behaved STMRS and EPRS. |
| **Definition 3** (`548–573`) | `HasExactArity`, `HasMinArity`, `IsConsistentArity`, `IsSTMRSRule` | STMRS rules and consistent arity functions (`unique_on_fvVars`, `ar_le_typeArity`). |
| **Definition 4** (`579–611`) | `MetaSubst`, `MetaSubst.im`, `metaSubst` | Meta-substitutions $\theta$ and application $s\theta$ via simultaneous bound-variable substitution `substBvars`. |
| **Example 3** (`exa:subst`, `619–633`) | `example3_lhs_metaSubst`, `example3_rhs_metaSubst`, `example3_isWellBehavedSTMRS` | Exact equality for $\ell\theta$ and $r\theta$ plus well-behavedness of the rule. |
| **Definition 5** (`647–662`) | `IsSTMRS`, `STMRSStep`, `BetaNormStep`, `RelComp` | STMRSs, ${\Rightarrow_{\mathcal{R}}}$, $\beta$-normalization ${\Rightarrow_\beta^!}$, and relational composition. |
| **Definition 6** (`703–726`) | `IsWellBehavedTerm`, `IsQuasiWellBehavedTerm`, `IsWellBehavedTerm.toQuasi` | (Quasi-)well-behaved terms with respect to $W$ and $\mathrm{ar}$. |
| **Example 4** (`728–749`) | `example4_wellBehaved`, `example4_quasiOnly`, `example4_neither` | All 7 terms classified (4 well-behaved, 2 strictly quasi-well-behaved, 1 neither). |
| **Definition 7** (`765–775`) | `IsWellBehavedSTMRSRule`, `IsWellBehavedSTMRS`, `IsWellBehavedSTMRS.toEPRS` | Well-behaved STMRS rules and systems, with inclusion into EPRSs. |
| **Definition 8** (`783–802`) | `MetaSubst.toSubst`, `Subst.toMetaSubst`, `Subst.toMetaSubst_im_subset_betaEtaLongNF` | Bidirectional translations $\theta^\lambda$ and $\gamma^{-\lambda}$. |
| **Example 5** (`exa:stmrsVSeprs`, `804–818`) | `example5_stmrs_and_hrs_step` | Concrete step comparison for Theorem 1; also serves as a joint non-vacuity witness for Theorem 1. |
| **Theorem 1** (`thm:main`, `823–828`, `1070–1102`) | `stmrs_betaNorm_iff_eprs` | For a well-behaved STMRS $\mathcal{R}$ and $s \in \mathrm{NF}(\beta\eta^{-1})$, $s \Rightarrow_{\mathcal{R}} \cdot \Rightarrow_\beta^! t \iff s \to_{\mathcal{R}} t$. |
| **Lemma 2** (`lem:lhs`, `837–887`) | `lhs_metaSubst_mem_betaEtaLongNF` | $\mathrm{Im}(\theta) \subseteq \mathrm{NF}(\beta\eta^{-1}) \implies \ell\theta \in \mathrm{NF}(\beta\eta^{-1})$. |
| **Lemma 3** (`lem:metasubstbelnf`, `889–927`) | `im_metaSubst_subset_betaEtaLongNF` | $\ell\theta \in \mathrm{NF}(\beta\eta^{-1}) \implies \mathrm{Im}(\theta) \subseteq \mathrm{NF}(\beta\eta^{-1})$. |
| **Lemma 4** (`lem:minuslam`, `929–978`) | `lhs_toMetaSubst_toSubst_betaEtaLongNF`, `term_toMetaSubst_toSubst_betaEtaLongNF` | $\mathrm{Im}(\gamma) \subseteq \mathrm{NF}(\beta\eta^{-1}) \implies \ell(\gamma^{-\lambda})^\lambda{\updownarrow_\beta^\eta} = \ell\gamma{\updownarrow_\beta^\eta}$. |
| **Lemma 5** (`lem:both`, `987–1066`) | `metaSubst_betaNF_eq_toSubst_betaNF` | For $t \in \{\ell, r\}$ and $\mathrm{Im}(\theta) \subseteq \mathrm{NF}(\beta\eta^{-1})$, $t\theta^\lambda{\downarrow_\beta} = t\theta{\downarrow_\beta} \in \mathrm{NF}(\beta\eta^{-1})$. |
| **Corollary 1** (`cor:result`, `1115–1121`) | `terminating_betaNorm_stmrs_iff_eprs`, `corollary1_nonvacuous_witness` | Termination of ${\Rightarrow_\beta^!} \cdot {\Rightarrow_{\mathcal{R}}}$ on $\mathrm{NF}(\eta^{-1})$ coincides with termination of ${\to_{\mathcal{R}}}$ as an EPRS. |

## Formalization Notes

All definitions, lemmas, Theorem 1, Corollary 1, and Examples 1–5 in `arXiv:2606.25448` are
mathematically sound and are formalized verbatim without repairs or refutations.

- **Church-style locally nameless representation**: Following standard practice in mechanized
  $\lambda$-calculus, bound variables are represented by de Bruijn indices inside `TTerm S F V`,
  with explicit binder type annotations so `HasType` uniquely determines types (`HasType.unique`)
  and erases cleanly (`TTerm.erase`) to `Cslib`'s untyped locally nameless STLC for strong
  normalization (`HasType.strong_norm`).
- **Variable convention for subterms**: In Definitions 1 and 3, opening a $\lambda$-binder along
  a subterm path uses `SubtermAvoiding sig W`, choosing a fresh variable $x \notin W$ (Barendregt
  variable convention) so bound variables never collide with the free variables $W = \mathrm{FV}(\ell)$
  of the surrounding term.
- **Uniqueness of consistent arities**: `IsConsistentArity.unique_on_fvVars` proves that any two
  consistent arity functions for an STMRS rule agree on $\mathrm{FV}(\ell)$, justifying the
  paper's reference to "the induced arity function" in Definitions 4, 7, and 8 and Lemmas 2–5.
