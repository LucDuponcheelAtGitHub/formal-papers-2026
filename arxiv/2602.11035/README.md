# Towards Term-based Verification of Diagrammatic Equivalence (`arXiv:2602.11035`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of *Towards Term-based Verification of Diagrammatic Equivalence* by Julie Cailler, Noé Delorme, Simon Perdrix, and Sophie Tourret (`arXiv:2602.11035v1`). Every compiled definition, lemma, proposition, theorem, and example in the source paper is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with two minor source typographical repairs and one formalization clarification documented in [Formalization Notes](#formalization-notes) alongside compiling counterexamples and repaired definitions.

## Source & Attribution

- **Title**: *Towards Term-based Verification of Diagrammatic Equivalence*
- **Author(s)**: Julie Cailler, Noé Delorme, Simon Perdrix, Sophie Tourret
- **Copyright**: Copyright © 2026 Julie Cailler, Noé Delorme, Simon Perdrix, Sophie Tourret (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.11035 (`arXiv:2602.11035v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2602_11035` across the seven modules below:

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2602_11035/Syntax.lean` | Section 2 | Signatures, `StateEffectFree`, well-formed terms `⟨Σ⟩`, single-hole contexts `K[·]`, PRO equations `(1)–(6)`, symmetry signature `Σ₀`, and PROP equations `E₀` (`(7)–(10)`). |
| `Papers/arxiv_2602_11035/NormalForm.lean` | Section 3.1 | Normal forms `⟨Σ⟩^nf` (Def. 1), normalizing map `NF` (Def. 2), and idempotence `NF(t) = t` on normal forms (Lemma 1). |
| `Papers/arxiv_2602_11035/Preprocessing.lean` | Section 3.1 | Preprocessed fragment `⟨Σ⟩^pp`, preprocessing map `preprocess`, `⟨Σ⟩^nf ⊂ ⟨Σ⟩^pp`, literal-image counterexample, and Example 1. |
| `Papers/arxiv_2602_11035/ProRewriting.lean` | Section 3.2 | Rewrite system `R` (`(R1)–(R11)`), soundness (Prop. 1), termination via `(β, δ_D)` (Prop. 2), invariance of `NF` (Lemma 2), normal-form characterization (Lemma 3), confluence (Prop. 3), and Theorem 1. |
| `Papers/arxiv_2602_11035/PermCanonical.lean` | Section 4.1 | Permutation interpretation `⟦·⟧` (Def. 3, repaired), toboggans `τ_d := σ_{d-1,1}` and canonical forms `⟨Σ₀⟩^cf` (Def. 4), canonizing map `CF` (Def. 5), `CF(⟦t⟧) = t` on canonical forms (Lemma 4), Example 2, and counterexamples for the verbatim `⟦σ_{n,m}⟧` formula. |
| `Papers/arxiv_2602_11035/PermRules.lean` | Section 4.2 | Rewrite system `R₀` (`(R1)–(R9), (R12)–(R22)`, with repaired `(R22)`), soundness in `PRO_{Σ₀, E₀}` (Prop. 4), and non-termination counterexamples for verbatim `(R22)`. |
| `Papers/arxiv_2602_11035/PermRewriting.lean` | Section 4.2 | Termination of `R₀` via `(α, β, γ, δ_2)` (Prop. 5), invariance of `⟦·⟧` (Lemma 5), canonical-form characterization (Lemma 6), confluence (Prop. 6), Theorem 2, and full soundness/completeness of `PRO_{Σ₀, E₀}`. |

Upstream libraries reused directly include `Cslib.Foundations.Relation.{Defs,Termination,Confluence}` (`Relation.Terminating`, `Relation.Confluent`, `Relation.Normal`, `Relation.Join`, `Relation.Terminating.to_normalizing`), `Mathlib.Logic.Relation` (`Relation.ReflTransGen`, `Relation.EqvGen`), `Mathlib.GroupTheory.Perm.Fin` (`Equiv.Perm (Fin n)`), and `Mathlib.Order.Prod.Lex.Basic` (`Prod.Lex`).

## Formalized Results

| Paper item (`arXiv:2602.11035v1`) | Lean declaration (`Papers.arxiv_2602_11035.*`) |
| :--- | :--- |
| Section 2 (`main.tex:148-314`): PRO/PROP syntax, contexts, equations `(1)–(10)` | `Signature`, `Signature.StateEffectFree`, `Term`, `Context`, `ProEq`, `FreeProEq`, `symSignature`, `PropEq0`, `PermProEq`, `FreePropEq` |
| Definition 1 (`main.tex:339-341`): Normal forms `⟨Σ⟩^nf` | `Term.IsNormalForm`, `RawTerm.IsNormalForm`, `RawTerm.IsNFLayers` |
| Example 1 (`main.tex:343-348`): Six-layer normal form in `{A : 1 → 1, B : 2 → 2}` | `Example1Gen`, `example1Sig`, `example1Sig_stateEffectFree`, `example1_nf` |
| Definition 2 (`main.tex:351-376`): Normalizing map `NF` | `nf`, `nfSeq`, `nfPar`, `nf_isNormalForm` |
| Lemma 1 (`main.tex:381-391`): `t ∈ ⟨Σ⟩^nf → NF(t) = t` | `nf_of_isNormalForm` |
| Preprocessing `⟨Σ⟩^pp` (`main.tex:393`) | `Term.IsPreprocessed`, `PreprocessedTerm`, `preprocess`, `preprocess_isPreprocessed`, `freeProEq_preprocess`, `Term.IsNormalForm.isPreprocessed`, `exists_isPreprocessed_not_isNormalForm` |
| Figure 2 (`main.tex:406-496`): Rewrite system `R` (`(R1)–(R11)`) | `CommonRootRule`, `ProRootRule`, `CtxStep`, `ProStep`, `ProStepPP` |
| Proposition 1 (`main.tex:399-404`): Soundness of `R` | `pro_soundness` |
| Proposition 2 (`main.tex:500-513`): Termination of `R` | `pro_terminating`, `pro_terminating_pp` |
| Lemma 2 (`main.tex:526-532`): `t₁ →*_R t₂ → NF(t₁) = NF(t₂)` | `nf_preserved` |
| Lemma 3 (`main.tex:589-598`): `R`-normal terms in `⟨Σ⟩^pp` lie in `⟨Σ⟩^nf` | `isNormalForm_of_proNormal` |
| Proposition 3 (`main.tex:600-607`): Confluence of `R` in `⟨Σ⟩^pp` | `pro_confluent`, `pro_confluent_of_isPreprocessed` |
| Theorem 1 (`main.tex:609-614`): `NF(t₁) = NF(t₂) → t₁ ↔*_R t₂` in `⟨Σ⟩^pp` | `pro_eqv_of_nf_eq`, `pro_join_of_nf_eq` |
| Definition 3 (`main.tex:638-646`): Permutation interpretation `⟦·⟧` (repaired) | `PermObj`, `interpPerm`, `interp`, `permDirectSum`, `permSwap` |
| Definition 4 (`main.tex:658-660`): Canonical forms `⟨Σ₀⟩^cf` | `toboggan`, `tobogganLayer`, `Term.IsCanonicalForm`, `RawTerm.IsCanonicalForm`, `RawTerm.IsCFLayers` |
| Example 2 (`main.tex:662-667`): 5-wire permutation equivalent to `C⃗^{[0,1,2,3]}_{[2,0,1,0]}([3,4,2,2])` | `example2_cf` |
| Definition 5 (`main.tex:669-681`): Canonizing map `CF` | `cf`, `cfRep`, `cf_isCanonicalForm` |
| Lemma 4 (`main.tex:685-698`): `t ∈ ⟨Σ₀⟩^cf → CF(⟦t⟧) = t` | `cf_interp_of_isCanonicalForm` |
| Figure 4 (`main.tex:711-825`): Rewrite system `R₀` (`(R1)–(R9), (R12)–(R22)`, repaired) | `PermRootRule`, `PermStep`, `PermStepPP` |
| Proposition 4 (`main.tex:704-709`): Soundness of `R₀` | `perm_soundness`, `perm_soundness_eqv` |
| Proposition 5 (`main.tex:841-846`): Termination of `R₀` | `perm_terminating`, `perm_terminating_pp` |
| Lemma 5 (`main.tex:848-853`): `t₁ →*_{R₀} t₂ → ⟦t₁⟧ = ⟦t₂⟧` | `interp_preserved` |
| Lemma 6 (`main.tex:855-860`): `R₀`-normal terms in `⟨Σ₀⟩^pp` lie in `⟨Σ₀⟩^cf` | `isCanonicalForm_of_permNormal` |
| Proposition 6 (`main.tex:862-867`): Confluence of `R₀` in `⟨Σ₀⟩^pp` | `perm_confluent`, `perm_confluent_of_isPreprocessed` |
| Theorem 2 (`main.tex:871-876`): `⟦t₁⟧ = ⟦t₂⟧ → t₁ ↔*_{R₀} t₂` in `⟨Σ₀⟩^pp` | `perm_eqv_of_interp_eq`, `perm_join_of_interp_eq` |
| Section 4 synthesis (`main.tex:623-626, 869-876`): Soundness & completeness of `PRO_{Σ₀, E₀}` | `interp_eq_of_permProEq`, `permProEq_of_interp_eq`, `permProEq_iff_interp_eq` |

## Formalization Notes

Two localized typographical discrepancies and one informal fragment characterization in `arXiv:2602.11035v1` (`main.tex`) were identified during formalization, verified with compiling counterexamples under standard Lean axioms, and handled so that every downstream theorem holds unconditionally as intended:

1. **Generator interpretation `⟦σ_{n,m}⟧` in Definition 3 (`main.tex:642`, `arXiv:2602.11035v1`).**
   The source text writes `⟦σ_{n,m}⟧ := (n+1, …, n+m, 1, …, n)` alongside the composition convention `⟦u ; v⟧ = ⟦v⟧ ∘ ⟦u⟧` (`main.tex:643`), which sends input wire `i` of `u` to output wire `⟦u⟧(i)`. Under that convention, `σ_{n,m}` crosses the top `n` wires below the bottom `m` wires, so its permutation in one-line notation is `(m+1, …, m+n, 1, …, m)` (the inverse of `(n+1, …, n+m, 1, …, n)` when `n ≠ m`). Keeping the verbatim formula `literalInterp` (`Papers.arxiv_2602_11035.literalInterp`) violates four statements of the paper, each disproved under standard Lean axioms in `Papers/arxiv_2602_11035/PermCanonical.lean`:
   - Naturality (equation `(9)`, `main.tex:280`): `Papers.arxiv_2602_11035.literalInterp_not_naturality` (witnessed on `t = σ_{1,1}`, `k = 1`, and `σ_{2,1}`);
   - Toboggan action (`main.tex:648`, where `τ_3 = σ_{2,1}` is described as `(2, 3, 1)`): `Papers.arxiv_2602_11035.literalInterp_toboggan3_ne`;
   - Lemma 4 (`main.tex:685`): `Papers.arxiv_2602_11035.literalInterp_cf_counterexample` (witnessed on `L^0_0(τ_3) ∈ ⟨Σ₀⟩^cf`);
   - Lemma 5 (`main.tex:848`) on rule `(R14)`: `Papers.arxiv_2602_11035.literalInterp_r14_counterexample` (witnessed on `σ_{1,2}`).

   In `Papers.arxiv_2602_11035.interp` (`PermCanonical.lean`), `⟦σ_{n,m}⟧` is defined via `permSwap n m` as `(m+1, …, m+n, 1, …, m)`, restoring consistency with equation `(9)`, `τ_d`, Example 2, Lemma 4, Proposition 4, Lemma 5, and Theorem 2.

2. **Right-hand side of rule `(R22)` in Figure 4 (`main.tex:816`, `arXiv:2602.11035v1`).**
   The source text prints `(R22)` as
   `L^{k₁}_{ℓ₁}(τ_{d₁}) ; (L^{k₂}_{ℓ₂}(τ_{d₂}) ; t) → L^{k₁}_{ℓ₁}(τ_{d₁}) ; (L^{k₂}_{ℓ₂}(τ_{d₂}) ; t)`
   with identical left- and right-hand sides instead of swapping the two commuting layers as in `(R21)` (`main.tex:805`), the remark at `main.tex:830`, the termination table at `main.tex:582`, and the proof of Lemma 6 (`main.tex:859`). Keeping the verbatim rule creates an immediate self-loop on preprocessed terms satisfying all side conditions (`d₁ = d₂ = 2`, `k₁ = 2`, `k₂ = 0`), refuting termination (Proposition 5) both on `⟨Σ₀⟩` and on `⟨Σ₀⟩^pp`:
   - `Papers.arxiv_2602_11035.not_terminating_literalPermStep` (`PermRules.lean`);
   - `Papers.arxiv_2602_11035.not_terminating_literalPermStepPP` (`PermRules.lean`).

   In `Papers.arxiv_2602_11035.PermRootRule.layer_com_ctx` (`PermRules.lean`), the right-hand side swaps the two layers to `L^{k₂}_{ℓ₂}(τ_{d₂}) ; (L^{k₁}_{ℓ₁}(τ_{d₁}) ; t)`, restoring Proposition 4, Proposition 5, Lemma 5, Lemma 6, Proposition 6, and Theorem 2.

3. **Characterization of the preprocessed fragment `⟨Σ⟩^pp` (`main.tex:393`, `arXiv:2602.11035v1`).**
   The source text introduces `⟨Σ⟩^pp` informally via the preprocessing map `g ↦ L^0_0(g)` while asserting `⟨Σ⟩^nf ⊂ ⟨Σ⟩^pp ⊂ ⟨Σ⟩` (`main.tex:393`), rewrite closure under `R` and `R₀` (Propositions 3 and 6), and the structural deduction in Lemma 3 (`main.tex:596`). Defining `⟨Σ⟩^pp` literally as the range of `preprocess` violates both `⟨Σ⟩^nf ⊆ ⟨Σ⟩^pp` and rewrite closure under `(R6)`:
   - `Papers.arxiv_2602_11035.not_in_preprocess_image_of_nf` (`Preprocessing.lean`): `L^1_0(g) ∈ ⟨Σ⟩^nf` does not lie in the image of `preprocess`;
   - `Papers.arxiv_2602_11035.proStep_not_closed_on_preprocess_image` (`ProRewriting.lean`) and `Papers.arxiv_2602_11035.permStep_not_closed_on_preprocess_image` (`PermRules.lean`): `preprocess (id_1 ⊗ g)` reduces in one `(R6)` step to `L^1_0(g)`, outside the image of `preprocess`.

   Accordingly, `Term.IsPreprocessed` (`Preprocessing.lean`) characterizes `⟨Σ⟩^pp` via the parallel-shielding invariant `RawTerm.Shielded false false` (every generator occurrence sits inside a `⊗` on both its left and right), which contains every `preprocess t`, satisfies the strict inclusion `⟨Σ⟩^nf ⊂ ⟨Σ⟩^pp` (`Term.IsNormalForm.isPreprocessed`, `exists_isPreprocessed_not_isNormalForm`), is closed under `R` (`ProStep.preserves_isPreprocessed`) and `R₀` (`PermStep.preserves_isPreprocessed`), and validates Lemma 3, Proposition 3, Theorem 1, Lemma 6, Proposition 6, and Theorem 2. Note also that `toboggan d := (d - 1, 1)` matches `τ_d := σ_{d-1,1}` verbatim in `arXiv:2602.11035v1` (`main.tex:648`, with `d ≥ 2` in Definition 4 and `R₀` and `C⃗^{[0,1,2,3]}_{[2,0,1,0]}([3,4,2,2])` in Example 2 at `main.tex:663`).

## Related formalizations

- **Zenodo 20294284 — PRO_SaEF and PRO_Perm (Isabelle/HOL formalization by Noé Delorme and Sophie Tourret)** ([https://zenodo.org/records/20294284](https://zenodo.org/records/20294284)) — Authors' original Isabelle/HOL companion theories (DOI 10.5281/zenodo.20294284) accompanying arXiv:2602.11035 (IJCAR 2026); this Lean 4 package is an independent AI-generated formalization from the paper.
