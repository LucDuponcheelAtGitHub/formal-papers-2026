# Formalization of *Hallucination, abstention, and computable inseparability*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Takuma Imamura**, *Hallucination, abstention, and computable inseparability* (`hallucination.tex`, `arXiv:2604.28067v2`, updated 2026-05-07).

## Source & Attribution

- **Title**: *Hallucination, abstention, and computable inseparability*
- **Author(s)**: Takuma Imamura
- **Copyright**: Copyright © 2026 Takuma Imamura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.28067 (`arXiv:2604.28067v2`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope

All definitions, facts, lemmas, theorems, corollaries, and remarks from the mathematical sections of `hallucination.tex` (`arXiv:2604.28067v2`, Sections 2–4) are formalized cleanly and proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms:

- **Section 2 (Formal model of hallucination and abstention)**: Extensional abstaining systems `F : List α → Answer` (`{.yes, .no, .abstain}`), formal hallucination (`IsHallucination`), soundness (`IsSoundOn`), restricted completeness / coverage (`IsCompleteOn`, $F(q_A(D)) \subseteq \{\mathrm{Yes}, \mathrm{No}\}$), the forced-answer impossibility `Fact` (`forcedToAnswer`, `not_soundOn_forcedToAnswer_of_not_computablePred`, `not_soundOn_of_computable_completeOn_univ`), yes-answer sets (`yesSet`), induced separators (`separatorOf`), arithmetical-hierarchy conventions ($\Delta^0_1$ as computable predicates, $\Delta^0_n$ as $0^{(n-1)}$-computability, Shoenfield's $0'$ limit lemma), and non-vacuity witnesses over `Bool`.
- **Section 3 (Abstention, coverage, and inseparability)**:
  - **Fact** (Odifreddi): existence of $\Delta^0_n$-inseparable disjoint $\Sigma^0_n$ pairs $(A, B)$ with $\Pi^0_n$ separator $B^c$ for every $n \ge 1$.
  - **Lemma (`lem:induced-separator`)**: any system answering `.yes` on `A` and `.no` on `B` along `q` induces a separator `separatorOf q F`.
  - **Theorem (`thm:coverage-trade-off-total`)**: for any $n \ge 1$, $\Delta^0_n$-inseparable pair $(A, B)$, separator `S` of $(A, B)$, and $0^{(n-1)}$-computable query family `q`, `separatorOf q F` is not $\Delta^0_n$ (when `F` answers `.yes` on `A` and `.no` on `B`), `yesSet F` is not $\Delta^0_n$, `F` is not $0^{(n-1)}$-computable, and no $0^{(n-1)}$-computable `F` is both sound for `S` on `q` and covers $A \cup B$; moreover, every sound $0^{(n-1)}$-computable `F` abstains on infinitely many query indices in $A \cup B$ (and infinitely many distinct strings when `q` is injective).
  - **Corollary (Coverage trade-off, partial case)**: simultaneous r.e. enumeration on disjoint computably enumerable sets (over `ℕ` and over `List α`) via `Partrec.rfindOpt`, plus the $n \ge 2$ partial-function trade-off (`IsPartialSoundOn`, `IsPartialCompleteOn`, `totalizeAbstain` via `RecursiveIn.totalize`): no $0^{(n-2)}$-computable partial system `F : List α →. Answer` is both sound for `S` on a $0^{(n-1)}$-computable `q` and covers $A \cup B$ (specializing at $n = 2$ to partial computable systems).
- **Section 4 (Formal theories as examples)**:
  - Gödel-code sets `theoremSet T` ($A_T$) and `refutationSet T` ($B_T$) linked to both semantic entailment (`T ⊨ᵇ σ`) and first-order provability (`T.Provable σ`), syntactic consistency bridge (`isSatisfiable_iff_not_provable_bot`), disjointness under consistency/satisfiability, $\Sigma^0_1$ / r.e. definability for RE theories, and $\Delta^0_1$-inseparability for consistent theories extending or interpreting `theoryR`, `robinsonQ`, or `paMinusTheory`, with the resulting `thm:coverage-trade-off-total` abstention obstruction.
  - **Remark (decidable theories)**: $\Delta^0_1$ / decidability of `theoremSet T` and `refutationSet T` when `T.IsDecidable`, explicit computable sound responders for decidable theories (complete on all sentences when `T` is complete), and concrete instantiations on Presburger arithmetic (`Language.presburger.completeTheory ℕ`, `OrderedPresburger.orderedPresburgerTheory`) and real closed fields (`Theory.RCF`, `Language.ring.completeTheory ℝ`).

Section 1 (background motivation) and Section 5 (discussion of empirical ML literature and LLM evaluation benchmarks) contain no formal mathematical definitions or proofs.

## Module Structure

### Paper Modules (`Papers/arxiv_2604_28067/`)

| Module | Contents |
| --- | --- |
| [`Papers.arxiv_2604_28067`](Papers/arxiv_2604_28067/) | Top-level umbrella importing all paper modules |
| [`Papers.arxiv_2604_28067.Model`](Papers/arxiv_2604_28067/Model.lean) | Section 2 three-valued response model, soundness, coverage, forced-answer fact, hierarchy bridges, `Bool` witnesses |
| [`Papers.arxiv_2604_28067.Inseparability`](Papers/arxiv_2604_28067/Inseparability.lean) | Section 3 Kleene inseparability, induced separator, total & partial coverage trade-offs, abstention infinitude |
| [`Papers.arxiv_2604_28067.TheoryResponders`](Papers/arxiv_2604_28067/TheoryResponders.lean) | Section 4 Gödel-code sets `theoremSet`/`refutationSet`, consistency bridge, general decidable responders |
| [`Papers.arxiv_2604_28067.FormalTheories`](Papers/arxiv_2604_28067/FormalTheories.lean) | Section 4 weak-arithmetic theory obstructions and Presburger decidable responders |
| [`Papers.arxiv_2604_28067.RealClosedCompleteness`](Papers/arxiv_2604_28067/RealClosedCompleteness.lean) | Self-contained satisfiability and completeness of `Theory.RCF` via model completeness and real closures |
| [`Papers.arxiv_2604_28067.RealClosedSupport`](Papers/arxiv_2604_28067/RealClosedSupport.lean) | Self-contained decidability of `Theory.RCF` via `ProofCalculus` and Post's theorem |
| [`Papers.arxiv_2604_28067.RealClosedTheories`](Papers/arxiv_2604_28067/RealClosedTheories.lean) | Section 4 Remark decidable responders for real closed fields (`Theory.RCF`, `Language.ring.completeTheory ℝ`) |

### Supporting Library Modules (`PaperLib/`)

| Module | Reusable Foundation |
| --- | --- |
| `PaperLib.Computability.TuringDegree.ArithmeticalInseparability` & `Approximation.DeltaTwo` | Arithmetical/computable inseparability, Kleene existence for $\Delta^0_n$-inseparable $\Sigma^0_n$ pairs, finite symmetric-difference stability, `RecursiveIn.totalize` jump computability, and Shoenfield limit bridges |
| `PaperLib.ModelTheory.SequentialTheory.RecursiveInseparability` | Refutation Gödel codes, transitivity of syntactic theory interpretability, Smullyan's recursive inseparability for theories interpreting `theoryR`/`robinsonQ`/`paMinusTheory`, and decidable converse |
| `PaperLib.ModelTheory.Arithmetic.PresburgerDecidability` | Presburger arithmetic and ordered Presburger decidability |
| `PaperLib.ModelTheory.Decidability.EffectiveSyntax` & `EffectiveProof` | Gödel coding, computably enumerable theories, Post's decidability theorem, and decidability transfer along `LHom` |
| `PaperLib.FieldTheory.IsRealClosed.RealClosure` & `ModelTheory.Algebra.ModelCompleteness` | Real closures and model completeness infrastructure used for `Theory.RCF` |
| `PaperLib.ModelTheory.Algebra.IsRealClosed.Defs` & `ProofCalculus` | First-order `Theory.RCF`, real-closed field equivalence, and computable `computableRCFTheory` axiomatization |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2604_28067'
```
