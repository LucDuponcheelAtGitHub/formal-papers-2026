# Formalization of *A Formalization of Abstract Rewriting in Agda* (`arXiv:2603.10936v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, theorems, implication hierarchies, counterexamples, constructive vs. classical well-foundedness comparisons, and untyped $\lambda$-calculus application in Sam Arkle and Andrew Polonsky, *A Formalization of Abstract Rewriting in Agda* (`arXiv:2603.10936v1`).

## Source & Attribution

- **Title**: *A Formalization of Abstract Rewriting in Agda*
- **Author(s)**: Sam Arkle, Andrew Polonsky
- **Copyright**: `\Copyright{Samuel Arkle and Andrew Polonsky}`
- **Source**: https://arxiv.org/abs/2603.10936 (`arXiv:2603.10936v1`); arXiv cs.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Constructive and Classical Split

- **Constructive core (`@[constructive_zf]`)**: Core ARS closures, Newman's Lemma, Theorem 1.2.2 (including `CR → UN^=` and closed-subrelation confluence), the minimal-form hierarchy (`SM → SMseq`), Generalized Newman's Lemma, `dec ∧ FB → SN ⊆ WN` (both `Prop`-decidable and `DecidableRel`), all constructive arrows and taboos in Section 5 (including `(∀ r : ℕ → ℕ → Prop, gSN r → gWN r) → EM` and `EM ↔ WFmin (<)` on `ℕ`), all nine Figure 1 counterexamples, and Section 6 (`Lam`, `BetaStep`, `completeDev`, `CR`, `UN^=`, `dec NF_β`, `SN → WN`) are verified free of `Classical.choice` via `@[constructive_zf]`.
- **Classical results**: Results that inherently rely on classical principles in the paper—such as `Quot` normal-form choice in Example 2, classical Theorem 1.2.3(ii)/(iii) (`iii` via `dec(SN)`), countable `CR → CP` and its uncountable counterexample, the classical reverse implications `SMseq → SM` and `gBP ∧ gRP → gSM`, the 11-way equivalence `wfNotions_tfae`, and the non-witness `WFSeq → WFCorNeg` implications for `Prop`-valued coreductivity—are proved classically.

## Module Architecture

Every declaration lives inside `namespace Papers.arxiv_2603_10936`, exported via `Papers/arxiv_2603_10936.lean`:

| Module | Paper Coverage |
| :--- | :--- |
| `Defs.lean` | Section 2 ARS structure, closure identities, local/global `NF`, `WN`, `SN`, `WCR`, `CR`, `CR^{≤1}`, `NP`, `UN`, and basic equivalences (`NP^= ↔ NP^→`, `UN^= → UN^→`). |
| `SequenceDefs.lean` | Sections 2 & 4 sequences, `CP` (with confluent normalizing repair and non-confluent counterexample), `BP`, `RP`, `RP^-`, `Inc`, `FB`, `dec(SN)`, `isMinDec`, and minimal-form predicates (`MF`, `WM`, `SM`, `SMseq`, `MP`), plus `Inc → RP` and `RP ↔ RP^-`. |
| `Theorems.lean` | Example 2 (convergent quotients & decidable equality), constructive local/global Newman's Lemma + bridge to `PaperLib.Logic.ProofTheory.Rewriting`, Theorem 1.2.2 (`CR → NP^→ → UN^→`, `CR → UN^=`, `WN ∧ UN^→ → CR`, `CR^{≤1} → CR`, closed-subrelation confluence), and Theorem 1.2.3 (including countable `CR → CP` and `(Finset (ℕ → Bool), ⊂)` counterexample). |
| `Hierarchy.lean` | Section 4 hierarchy (`NF ⊆ MF`, `SMseq ↔ RP ∧ BP`, `SMseq ↔ SM`, `gBP ∧ gRP → gSM`, `MF ∧ WN ↔ NF`, `MF ∧ SN ↔ NF`, `SN ⊆ SM ∩ WN`), Generalized Newman's Lemma (`gWCR ∧ SM → CR`), `PaperTrsStep` refutation & `RepairedTrsStep` repair, `SM ∧ WN → SN`, `(∀ r : ℕ → ℕ → Prop, gSN r → gWN r) → EM`, `RDec`/`DecidableRel ∧ FB → SN ⊆ WN`, and positive cells of Tables 1–2. |
| `WellFoundedness.lean` | Section 5 eleven formulations of well-foundedness (`WFacc`, `WFind`, `WFcor`, `WFmin`, `WFminDNE`, `WFseq`, and `¬¬`-counterparts), semi-classical hypotheses (`RDec`, `FBPred`, `MPEq`, `CorDNE`, `AccDNE`, `AccCor`, `WeakDecAcc`), Observations 1–5, `wfNotions_tfae`, and constructive taboos on `(ℕ, <)` (`EM ↔ WFmin`, `EM ↔ (WFacc → WFmin)`, `WEM ↔ WFminDNE`, `WEM → (WFacc → WFminDNE)`). |
| `Counterexamples.lean` | Section 4.1 Figure 1 counterexamples (`CE-1`–`CE-9`, where `CE-9` is labeled `CE:11` in `.tex` and formalized as `ce11Rel`), `UN^→ ⇏ UN^=`, `SM ∩ WN ⊈ SN`, local `WCR ∧ WN ∧ UN^→ ⇏ CR` (Remark 4.5, item 3), `CE-7` refutation & `CE-6` repair, and all counterexample cells of Tables 1–2. |
| `LambdaApp.lean` | Section 6 nested-type λ-calculus `Lam : Type u → Type (u + 1)`, functorial renaming/substitution, decidable equality, `Lam.reducts`, `BetaStep`, `dec NF_β`, `SN → WN`, Takahashi's `ParBeta` & `completeDev` confluence, `UN^=`, equational consistency, and Section 5 well-foundedness equivalences for `flip BetaStep`. |

## Formalization Notes

All numbered theorems and propositions of Sam Arkle and Andrew Polonsky, *A Formalization of Abstract Rewriting in Agda* (`arXiv:2603.10936v1`), hold as stated. Three minor remarks/illustrative entries in `arXiv:2603.10936v1` fail under all standing assumptions and are constructively disproved and sharply repaired:

1. **Normalizing Elements and the Cofinality Property (`Definitions.tex:142`, `arXiv:2603.10936v1`)**:
   - *Compiled remark*: In Section 2, following the definition of the cofinality property (`CP_R`), the text states parenthetically: *"(In particular, normalizing $x$ have the cofinality property.)"*
   - *Mathematical issue*: Local cofinality `HasCofinalityAt r x` implies local confluence `IsConfluentAt r x` (`Papers.arxiv_2603_10936.hasCofinalityAt_imp_isConfluentAt`). On `Fin 3` with `0 → 1` and `0 → 2`, element `0` is both strongly and weakly normalizing yet reduces to two distinct normal forms `1` and `2`, so `CP_R` fails at `0`.
   - *Disproof and repair*: `Papers.arxiv_2603_10936.exists_normalizing_not_hasCofinalityAt` (`SequenceDefs.lean`) constructs `r : Fin 3 → Fin 3 → Prop` with `IsStronglyNormalizingAt r 0 ∧ IsWeaklyNormalizingAt r 0 ∧ ¬ HasCofinalityAt r 0` without `Classical.choice`. Sharply repaired in `Papers.arxiv_2603_10936.hasCofinalityAt_of_isNormalForm` (`NF_x → CP_x`) and `Papers.arxiv_2603_10936.hasCofinalityAt_of_isWeaklyNormalizingAt_of_isConfluentAt` (`WN_x ∧ CR_x → CP_x`, giving `CP_x ↔ CR_x` for normalizing `x` in `hasCofinalityAt_iff_isConfluentAt_of_isWeaklyNormalizingAt`).

2. **Table 2 `(gCR, gWN)` Termination Cell (`Implications.tex:196`, `arXiv:2603.10936v1`)**:
   - *Compiled entry*: In Table 2 (`Implications.tex:196`), the cell at row `gCR`, column `gWN` (counterexample to `gSN`) cites Counterexample 7 (`CE-7`, Figure 1 at `Implications.tex:296-300`).
   - *Mathematical issue*: `CE-7` (`Papers.arxiv_2603_10936.ce7Rel` on `Bool × ℕ`, with `(false, k) → (false, k + 1)` and `(false, k) → (true, k)`) satisfies global weak normalization (`gWN`), as every `(false, k)` steps to `(true, k)`, but `(false, 0)` reaches two distinct normal forms `(true, 0)` and `(true, 1)`, so `ce7Rel` fails `gWCR`, `gCR`, and `gUN^→`.
   - *Disproof and repair*: `Papers.arxiv_2603_10936.ce7_not_locallyConfluent_and_not_confluent` (`Counterexamples.lean`) proves `IsWeaklyNormalizing ce7Rel ∧ ¬ Relation.IsLocallyConfluent ce7Rel ∧ ¬ Relation.IsConfluent ce7Rel ∧ ¬ HasUniqueNormalFormRed ce7Rel` without `Classical.choice`. Counterexample 6 (`Papers.arxiv_2603_10936.ce6Rel` on `Option ℕ`, where `f_k → f_{k+1}` and `f_k → n`) collapses all normal forms to the single sink `none`, sharply witnessing the `(gCR, gWN)` cell in `Papers.arxiv_2603_10936.ce6_repairs_table2_cr_wn_cell` (and `table2_counterexamples`).

3. **Illustrative Ground TRS for Generalized Newman's Lemma (`Implications.tex:383-386`, `arXiv:2603.10936v1`)**:
   - *Compiled example*: In Subsection 4.2 (`Implications.tex:383-386`), Generalized Newman's Lemma (`gWCR ∧ gSM → gCR`) is illustrated by the ground term rewrite system `p(a) → p(b)`, `p(b) → p(a)`, `f(p(a), p(a)) → k`, `f(p(b), p(b)) → k`, stating that `gSN` fails while `gWCR` and `gSM` hold.
   - *Mathematical issue*: Under contextual congruence (`Papers.arxiv_2603_10936.PaperTrsStep` on `PaperTerm`), rewriting inside the first argument of `f` yields the infinite cycle `f(p(a), p(a)) → f(p(b), p(a)) → f(p(a), p(a))`. Because `f(p(a), p(a)) → k` reaches normal form `k` while `k` cannot reach `f(p(a), p(a))` or `f(p(b), p(a))`, neither cyclic term is a minimal form, so `f(p(a), p(a))` admits an infinite reduction along non-minimal terms, violating `SM` and `gSM`.
   - *Disproof and repair*: `Papers.arxiv_2603_10936.paperTrs_not_sm` and `Papers.arxiv_2603_10936.paperTrs_not_isStronglyMinimalizingGlobal` (`Hierarchy.lean`) prove `¬ IsStronglyMinimalizing PaperTrsStep (.f (.p .a) (.p .a))` and `¬ IsStronglyMinimalizingGlobal PaperTrsStep` without `Classical.choice` (while `paperTrs_isConfluent`, `paperTrs_isLocallyConfluent`, and `paperTrs_not_isTerminating` verify confluence and non-termination). The ground TRS `Papers.arxiv_2603_10936.RepairedTrsStep` on `RepairedTerm` (`p(a) ↔ p(b)`, `c → p(a)`, `c → p(b)`) sharply repairs the example: it fails termination (`repairedTrs_not_isTerminating`), satisfies `gWCR` (`repairedTrs_isLocallyConfluent`) and `gSM` (`repairedTrs_isStronglyMinimalizingGlobal`), and deduces `gCR` (`repairedTrs_isConfluent`) via Generalized Newman's Lemma.

## Notation and Design Notes

- **Figure 1 counterexample numbering (`Implications.tex:347-357`)**: Figure 1's ninth counterexample is labeled `CE:11` in the source `.tex` (after commented-out drafts `CE:9` and `CE:10`) and renders as `CE-9` in the compiled paper; it is formalized as `ce11Rel` in `Counterexamples.lean`.
- **Subcommutativity premise (`Definitions.tex:67-68`)**: The paper writes `c ←*_R a →*_R b ⟹ ∃ d, c →^r_R d ←^r_R b` (`IsLiteralSubcommutative`) instead of the standard one-step diamond premise `c ←_R a →_R b` (`IsSubcommutative`). Both predicates are formalized in `Defs.lean`, separated in `exists_isSubcommutative_not_isLiteralSubcommutative`, and shown to imply global confluence in `Theorems.lean` (`isSubcommutative_imp_isConfluent`, `isLiteralSubcommutative_imp_isConfluent`).
- **Predecessor-finite branching (`Well-foundedness.tex:314-315`)**: Section 5 reverses the relation convention (`r y x` for `x → y`), whereas Figure 3 displays `FB` with `R a b → b ∈ xs`. Both `WFMinDNENeg ∧ FB → WFAccNeg` and Observation 5 require finitely many `r`-predecessors, formalized as `FBPred r := IsFinitelyBranching (flip r)`.
- **Nested-type universe level (`Applications.tex:11-16`)**: Because `Lam.abs` applies `Lam` to `Option X` inside a universe-polymorphic inductive family (`X : Type u`), Lean 4's predicative universe rules place `Lam : Type u → Type (u + 1)`, preserving full universe polymorphism and Agda-style `Lam.rec` induction.

## Related formalizations

- **Original Rocq/Coq/Isabelle/AFP formalization (Sam Arkle, Andrew Polonsky)** — Original Rocq/Coq/Isabelle/AFP formalization described in arXiv:2603.10936; this Lean 4 package is an independent AI-generated formalization from the paper.
