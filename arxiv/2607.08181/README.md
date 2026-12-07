# Finite Convergence of the Modal μ-Calculus on Almost-Periodic Words (`arXiv:2607.08181v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Fabian Lehr and Florian Bruse, *"Finite Convergence of the
Modal μ-Calculus on Almost-Periodic Words"* (`arXiv:2607.08181v1`), proved unconditionally under
standard Lean axioms with zero `sorry`s.

## Source & Attribution

- **Title**: *Finite Convergence of the Modal Mu-Calculus on Almost-Periodic Words*
- **Author(s)**: Fabian Lehr, Florian Bruse
- **Copyright**: Copyright © 2026 Fabian Lehr, Florian Bruse (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.08181 (`arXiv:2607.08181v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Formalized Results

All definitions and theorems live inside `namespace Papers.arxiv_2607_08181` across the modules
under [`Papers/arxiv_2607_08181/`](Papers/arxiv_2607_08181/).
Canonical upstream carriers are reused throughout: `Cslib.ωSequence`, `Cslib.ωLanguage`,
`Cslib.ωLanguage.IsRegular`, `Cslib.Automata.NA.Buchi`, `Cslib.LTS.OmegaExecution`, `Language`,
`RegularExpression`, `InformationTheory.IsPrefixFree`, `OrderHom.lfp`/`OrderHom.gfp`,
`Computable`, `ComputablePred`, and `Primrec`.

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2607_08181.*`) | Module |
| :--- | :--- | :--- |
| Factors, recurrent factors, periodicity, almost-periodicity, recurrence distance, effective almost-periodicity (`main.tex:149-179`) | `factors`, `infFactors`, `IsUltimatelyPeriodic`, `IsUniformlyRecurrentFactor`, `AbsentAfter`, `IsUniformlyRecurrent`, `IsAlmostPeriodic`, `recurrenceDist`, `EffectivelyConstructible`, `EffectivelyAlmostPeriodic` | `Words.lean` |
| `NFA_reg`, runs, languages (`main.tex:195-211`) | `NFAreg`, `NFAreg.Path`, `NFAreg.langFrom`, `NFAreg.lang` | `NFAreg.lean` |
| Trivial Automata & bounded runs (`main.tex:213-227`) | `TrivialAutomaton`, `TrivialAutomaton.StopsAt`, `TrivialAutomaton.HasFiniteRun`, `TrivialAutomaton.Accepts`, `TrivialAutomaton.HasBoundedRuns`, `WordHasBoundedRuns` | `TrivialAutomata.lean` |
| Linear-Time μ-calculus `L_μ` syntax, semantics, bottom-up unfolding (Definition 1, `main.tex:232-295`) | `FixpointOp`, `Formula`, `Formula.WellFormed`, `Formula.IsClosed`, `Formula.sem`, `Formula.semClosed`, `Formula.unfold` | `MuCalculus.lean` |
| Finite convergence (Definition 2, `main.tex:298-305`) | `EquivToUnfolding`, `HasFiniteConvergence`, `HasUniformFiniteConvergence` | `MuCalculus.lean` |
| Lemma 3 (`main.tex:308-320`) | `isUltimatelyPeriodic_of_uniformFiniteConvergence`, `exists_uniformFiniteConvergence_of_isUltimatelyPeriodic` | `MuConvergence.lean` |
| Proposition 4 (`main.tex:325-329`) | `hasFiniteConvergence_of_wordHasBoundedRuns` | `ParityGames.lean` |
| Lemma 5 & Bekić's Lemma (`main.tex:331-345`) | `bekic_lfp`, `wordHasBoundedRuns_of_hasFiniteConvergence` | `MuConvergence.lean` |
| Lemma 6 (`main.tex:348-357`) | `isAlmostPeriodic_of_wordHasBoundedRuns` | `TrivialAutomata.lean` |
| Main Characterization (`main.tex:123-124, 358-359`) | `hasFiniteConvergence_iff_isAlmostPeriodic` | `ParityGames.lean` |
| Lemma 7 (`main.tex:371-406`) | `lemma_fac_finite_literal_false` (counterexample), `lemma_fac_finite` (repaired; see Formalization Notes) | `Words.lean` |
| Definition 8 (`main.tex:411-421`) | `JoinStep` | `NFAreg.lean` |
| Definition 9 (`main.tex:425-436`) | `RemoveStepLiteral`, `removeStepLiteral_not_preserve_lang` (counterexample), `RemoveStep`, `ConvStep` (repaired; see Formalization Notes) | `NFAreg.lean` |
| Lemma 10 (`main.tex:443-451`) | `convStep_langFrom_eq`, `convStep_lang_eq`, `exists_conv_to_init_final` | `NFAreg.lean` |
| Minimal, good, simple `NFA_reg` (Definition 11, `main.tex:456-476`) | `NFAreg.outExprs`, `NFAreg.outLang`, `NFAreg.IsMinimal`, `NFAreg.IsGood`, `NFAreg.IsSimple` | `NFAreg.lean` |
| Lemma 12 (`main.tex:481-497`) | `lemma_keep_minimal` | `NFAreg.lean` |
| Lemma 13 (`main.tex:499-541`) | `lemma_keep_goodness` | `NFAreg.lean` |
| Lemma 14 (`main.tex:543-561`) | `lemma_keep_simple` | `NFAreg.lean` |
| Theorem 15 (`main.tex:565-592`) | `trivialAutomaton_hasBoundedRuns_of_isAlmostPeriodic`, `wordHasBoundedRuns_of_isAlmostPeriodic`, `wordHasBoundedRuns_iff_isAlmostPeriodic` | `TrivialAutomata.lean` |
| Proposition 16 (Decidability, `main.tex:595-598`) | `muCalculus_decidable_of_effectivelyAlmostPeriodic`, `exists_computable_decider_of_effectivelyAlmostPeriodic` | `Decidability.lean` |
| Remark 17 (`main.tex:608-611`) | `omegaRegexLang`, `prefixOmegaLang`, `remark_nf_literal_false` (counterexample), `remark_nf_per_word` (repaired; see Formalization Notes) | `OmegaNormalForm.lean` |
| Non-degenerate joint witnesses | `altWord`, `altWord_effectivelyAlmostPeriodic`, `evTrueFormula`, `stopOnTrueTrA`, `altWord_joint_witness` | `Decidability.lean` |

## Module Architecture

- `Words.lean`: infinite-word factors, uniform recurrence, almost periodicity, recurrence distances,
  effective constructibility, sliding-window preservation, Lemma 7, and the finite
  3-clique Ramsey lemma.
- `NFAreg.lean`: `NFAreg`, parallel-edge join and state-elimination steps, and preservation of
  languages, minimality, goodness, and simplicity.
- `TrivialAutomata.lean`: trivial automata, Theorem 15, KMP construction for
  Lemma 6, and DFA-run almost-periodicity.
- `MuCalculus.lean` & `MuConvergence.lean`: `L_μ` syntax, Knaster–Tarski semantics, bottom-up
  unfoldings, Lemma 3, Bekić's lemma, and Lemma 5.
- `SemigroupFactorization.lean`: bounded-gap idempotent factorization over almost-periodic words.
- `NNF.lean`, `UnfoldMu.lean`, `FinParityGames.lean`, `BddStratEval.lean`, `GameProfiles.lean`,
  `ParityGames.lean`: negation normal form, unique-binder renaming, partial `μ`-unfolding, finite
  parity game determinacy, bounded-visit strategy evaluation, word game profiles, Proposition 4,
  and the main characterization `hasFiniteConvergence_iff_isAlmostPeriodic`.
- `OmegaNormalForm.lean`: ω-regular expressions, Büchi-to-`L_μ` translation, and Remark 17.
- `FormulaEncoding.lean`, `NNFCodes.lean`, `CertVerifier.lean`, `Decidability.lean`:
  primitive-recursive Gödel numberings, computable factor enumeration, sound and complete
  finite-window bounded-visit certificate verification, Semenov's decidability proposition
  (Proposition 16), and joint non-vacuity witnesses.

## Formalization Notes

Three minor formulation discrepancies in the compiled source preprint (`arXiv:2607.08181v1`) were
identified during formalization. In each case, the literal statement is refuted by an unconditional
counterexample theorem under standard Lean axioms, and the intended corrected statement is proved
and used throughout all downstream results.

1. **Lemma 7 (`main.tex:374`, `arXiv:2607.08181v1`)**:
   The printed statement concludes that $L^* L \cap F(w)$ is finite under the hypothesis that $L$
   and $L'$ are finite and $L^* L'$ is prefix-free, whereas the proof (`main.tex:377-405`) and all
   downstream applications (Lemma 14, Theorem 15) establish and use
   finiteness of $L^* L' \cap F(w)$. Over `Bool`, taking $w = \mathrm{false}^\omega$,
   $L = \{[\mathrm{false}]\}$, and $L' = \{[\mathrm{true}]\}$ satisfies all hypotheses while
   $L^* L \cap F(w) = \{\mathrm{false}^{n+1} \mid n \in \mathbb{N}\}$ is infinite.
   - Disproof of literal statement: `Papers.arxiv_2607_08181.lemma_fac_finite_literal_false` (`Words.lean`).
   - Repaired theorem: `Papers.arxiv_2607_08181.lemma_fac_finite` (`Words.lean`), proving
     `Set.Finite (L∗ * L' ⊓ factors w)`.

2. **Definition 9 (`main.tex:434`, `arXiv:2607.08181v1`)**:
   The transition update in Definition 9 requires a self-loop $(q, r_2, q) \in \delta$ in order to
   add bypass transitions $(p, r_1 r_2^* r_3, p')$. When the eliminated state $q$ has no self-loop,
   no bypass transition is added, so paths traversing $q$ once are lost and language preservation
   (Lemma 10) fails.
   - Disproof of literal variant: `Papers.arxiv_2607_08181.removeStepLiteral_not_preserve_lang` (`NFAreg.lean`).
   - Repaired definition and language preservation: `Papers.arxiv_2607_08181.RemoveStep` (adding
     `(p, r₁ * r₃, p')` when `q` has no self-loop and `(p, r₁ * r₂.star * r₃, p')` when `(q, r₂, q) ∈ δ`)
     and `Papers.arxiv_2607_08181.convStep_lang_eq` / `exists_conv_to_init_final` (`NFAreg.lean`).

3. **Remark 17 (`main.tex:608-611`, `arXiv:2607.08181v1`)**:
   The literal wording states that any ω-regular expression $\bigcup_{i=0}^{n-1} r_i s_i^\omega$
   can be rewritten into a single expression $r \Sigma^\omega$ agreeing with it simultaneously on
   the entire set of almost-periodic words. Because $r \Sigma^\omega$ is open in the Cantor
   topology, any expression $r \Sigma^\omega$ accepting the almost-periodic word
   $\mathrm{false}^\omega$ must accept some finite prefix $\mathrm{false}^k$, hence also the
   ultimately periodic (therefore almost-periodic) word $\mathrm{false}^k \mathrm{true}^\omega$,
   which does not belong to $\{\mathrm{false}^\omega\} = \epsilon \cdot \mathrm{false}^\omega$.
   For any *fixed* almost-periodic word $w$ over a finite alphabet, however, a finite-word regular
   expression $e$ does exist such that $e \Sigma^\omega$ agrees with the given ω-regular expression
   on $w$ and every suffix $w^i$ of $w$.
   - Disproof of uniform literal reading: `Papers.arxiv_2607_08181.remark_nf_literal_false` (`OmegaNormalForm.lean`).
   - Repaired per-word normal form: `Papers.arxiv_2607_08181.remark_nf_per_word` (`OmegaNormalForm.lean`).

4. **Lean representation and typeclass conventions**:
   - **Distinct outgoing transitions in `NFAreg.IsGood`** (`NFAreg.lean`): Item 3 of Definition 11
     (`main.tex:472`) is stated for distinct outgoing transitions `(r₁, q₁) ≠ (r₂, q₂)` rather than
     literally for all $r_1, r_2 \in \mathrm{out}(q)$, matching the intended disjointness condition
     used in Lemma 13 (`main.tex:529-531`; self-comparison $r_1 = r_2$ would otherwise force all
     outgoing languages to be empty).
   - **Total `step` ignored on `final` states in `TrivialAutomaton`** (`TrivialAutomata.lean`):
     `step : Q → α → Q` is a total function on `Q` whose transitions out of `final` states are
     ignored by `StopsAtFrom`, `StopsOnList`, `HasFiniteRunFrom`, and `HasBoundedRuns`, faithfully
     modeling a transition function deterministic on $Q \setminus F$ (`main.tex:214-220, 338`).
   - **Canonical typeclasses**: `[Primcodable α]` is used for computability (`EffectivelyConstructible`,
     `EffectivelyAlmostPeriodic` in `Words.lean`, and Proposition 16 in `Decidability.lean`), and
     `[Inhabited α]` is required by `Cslib`'s `^ω` (`omegaPow`) in `omegaRegexLang` and Remark 17
     (`OmegaNormalForm.lean`).
