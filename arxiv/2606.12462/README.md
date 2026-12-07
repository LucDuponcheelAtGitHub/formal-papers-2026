# Auto formalisation of Chaitin and of the surprise incompleteness Theorem (`arXiv:2606.12462`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thierry Coquand, *"Auto formalisation of Chaitin and of the surprise
incompleteness Theorem"* (`arXiv:2606.12462`). All definitions, internal derivations, and
metatheorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) using only Lean core (`Init`), with zero `sorry`s and zero
external axiom dependencies.

## Source & Attribution

- **Title**: *Auto formalisation of Chaitin and of the surprise incompleteness Theorem*
- **Author(s)**: Thierry Coquand
- **Copyright**: Copyright © 2026 Thierry Coquand (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.12462 (`arXiv:2606.12462v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Working inside Guard's quantifier-free Basic Recursive Arithmetic $T$ (with Shoenfield's
notation), the formalization establishes Gödel's Second Incompleteness Theorem via Chaitin's
incompleteness theorem and the Kritchman–Raz / sorites descent without counting:

1. **System $T$, Gödel coding, proof verification, and internal derivability**:
   Constructs `Fun`, `Term`, `Formula`, Hilbert derivations `Deriv`, standard model soundness
   `Deriv.sound` / `T_consistent`, injective Gödel coding, stack-based syntax and substitution
   machines, the internal proof verifier `thComb` ($\mathbf{th}$), internal modus ponens
   `dThMkMP`, Theorem 12 (`dTheorem12` and `dSigma1Complete`), and Theorem 13 (`dTheorem13`).
2. **Base-3 programs and internal parser**:
   Encodes combinators as ternary numbers `encodeProg` satisfying
   $|p| \le n \iff p < 3^{n+1}$ (`progLen_le_iff`), with an object-level parser `parseComb`
   ($\mathbf{parse}$) verified both semantically and inside $T$ (`dParseEncodeProg`).
3. **Landin CK machine, bounded $\mu$-search, and Gandy–Howard majorants**:
   Builds a continuation-stack evaluator `ckStepComb`, wraps it in an outer bounded $\mu$-search
   interpreter `evalUComb` ($\mathbf{U}$) with run-monotonicity `dEvalUMono`, defines
   `defComb` ($\mathbf{def}_p$), `ckUnivComb` ($\mathbf{CK}$), and `kolmGtFormula`
   ($K(r) > L$), and proves term-valued evaluator completeness inside $T$ (`dCKComplete` and
   `dEvalUFirstHitComplete`) using Gandy–Howard majorants `fuelComb` ($\mathbf{fuel}$) and
   `fuelMuComb` ($\mathbf{fuel}_\mu$).
4. **Internalised Chaitin implication `(C)`**:
   Constructs a computable threshold `LStar`, short diagonal program `gStar` with
   `progLen pStar ≤ LStar` and `pStar < NStar` ($N = 3^{L^\star + 1}$), read-back combinator
   `outComb` ($\mathbf{out}$), and closed object proof-transformer `GComb` ($G \in \mathit{Fun}_1$)
   realizing Chaitin's implication `(C)` inside $T$ with no consistency premise
   (`chaitin_internal_deriv`, `chaitin_internal`, `chaitin_proof_transformer`), plus Kikuchi-form
   corollaries (`chaitin_unprovable`, `chaitin_refute_of_con`).
5. **Sorites / surprise examination descent and Second Incompleteness**:
   Defines the day-conjunction combinator `dayConjFrom` ($K_r$) and stage predicate `Stage r`
   ($S(r)$), proves the hypothesis-free pigeonhole base case `stage_zero` ($S(0)$), the six-step
   inductive block `stage_step` ($S(r) \to S(r+1)$) consuming $\mathrm{Con}_T$ once per step,
   external recursion `stage_all`, and the final clash yielding the constructive proof-transformer
   `second_incompleteness_deriv : Deriv conFormula → Deriv falseFormula`, headline theorem
   `second_incompleteness : Thm conFormula → Thm falseFormula`, and `not_thm_con : ¬ Thm conFormula`.

## Statement Correspondence

All declarations live in `namespace Papers.arxiv_2606_12462` and are exported via
`Papers/arxiv_2606_12462.lean`. Section and line references refer to compiled
`main.tex` (`arXiv:2606.12462`).

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| §6 (`main.tex:161–174`): System $T$, numerals $\mathbf{k}_n$, $\mathit{code}(\cdot)$, $\mathit{Thm}(A)$ | `Fun`, `Term`, `Formula`, `numeral`, `Deriv`, `Thm`, `Deriv.sound`, `T_consistent`, `codeFun`, `codeTerm`, `codeFormula` | `Syntax.lean` |
| §6 (`main.tex:166–170`): Proof verifier $\mathbf{th}$, numeral functor $\mathbf{num}$, soundness | `numComb`, `dNumNumeral`, `thComb`, `compileDeriv`, `evalFun_thComb_compileDeriv`, `dThDeriv`, `thComb_sound` | `Coding.lean`, `ProofMachine.lean`, `Verifier.lean` |
| §6 (`main.tex:169–171`): Internal derivability (Theorems 12 and 13) & $\Sigma_1$-completeness | `derivBuilder`, `dTheorem12`, `dSigma1Complete`, `substNumProofComb`, `dTheorem13`, `dThMkMP` | `Verifier.lean`, `Internalize.lean` |
| §6 (`main.tex:175–182`): Open consistency formula $\mathrm{Con}_T$ and falsehood $\mathbf{O}=\mathbf{s}\,\mathbf{O}$ | `conFormula`, `falseFormula` | `Syntax.lean`, `ProofMachine.lean` |
| §6 (`main.tex:186–194`): Boxed headline theorem $\mathit{Thm}(\mathrm{Con}_T) \Longrightarrow \mathit{Thm}(\mathbf{O}=\mathbf{s}\,\mathbf{O})$ | `second_incompleteness_deriv`, `second_incompleteness`, `not_thm_con` | `Sorites.lean` |
| §7.1 (`main.tex:207–226`): Ternary programs, length equivalence $|p| \le n \iff p < 3^{n+1}$, parser $\mathbf{parse}$ | `progLen`, `progLen_le_iff`, `encodeProg`, `parseComb`, `evalFun_parseComb_encodeProg`, `dParseEncodeProg` | `Pairing.lean`, `Parser.lean` |
| §7.2 (`main.tex:228–248`): Landin CK evaluator $\mathbf{step}$ and bounded $\mu$-search interpreter $\mathbf{U}$ | `ckStepComb`, `stepUComb`, `evalUComb`, `dEvalUMono` | `CKMachine.lean`, `UniversalEval.lean` |
| §7.2 (`main.tex:249–267`): $\mathbf{def}_p$, bounded disjunction $\mathbf{CK}$, and $K(r) > L$ | `defComb`, `ckUptoComb`, `ckUnivComb`, `ckComb`, `kolmGtFormula`, `evalFun_defComb_eq_zero_iff`, `evalFun_ckUnivComb_eq_zero_iff`, `evalForm_kolmGtFormula_iff`, `dCKUnivIntro`, `foldCKUniv` | `UniversalEval.lean` |
| §7.3 (`main.tex:269–304`): Gandy–Howard term-valued majorants $\mathbf{fuel}$, $\mathbf{fuel}_\mu$, internal completeness | `fuelComb`, `dCKComplete`, `fuelMuComb`, `dEvalUFirstHitComplete` | `CKMachine.lean`, `UniversalEval.lean` |
| §3 & §7.4 (`main.tex:118–126`, `306–332`): Threshold $L^\star$, short program $g_{L^\star}$, read-back $\mathbf{out}$, combinator $G$, internal Chaitin theorem `(C)` | `LStar`, `NStar`, `gStar`, `pStar`, `progLen_pStar_le_LStar`, `pStar_lt_NStar`, `outComb`, `GComb`, `chaitin_internal_deriv`, `chaitin_internal`, `chaitin_internal_numeral`, `chaitin_proof_transformer` | `Chaitin.lean` |
| Remark 7.1 (`main.tex:334–365`): Kikuchi-form corollaries | `chaitin_unprovable`, `chaitin_refute_of_con` | `Chaitin.lean` |
| §4 & §8.1–8.2 (`main.tex:130–142`, `367–498`): Day conjunction $K_r$, stage $S(r)$, base case $S(0)$, six-step block $S(r) \to S(r+1)$ | `dayConjRangeComb`, `dayConjFrom`, `dDayConjElim`, `dDayConjMono`, `Stage`, `StageProp`, `stage_zero`, `stage_step1`, `stage_step` | `Sorites.lean` |
| §8.2 (`main.tex:499–513`): External recursion $S(0) \to \dots \to S(N+1)$ and final clash | `stage_all`, `second_incompleteness_deriv`, `second_incompleteness` | `Sorites.lean` |

## Non-Vacuity Witnesses

`Sorites.lean` includes explicit unconditional witnesses showing that the underlying system and
objects are non-degenerate:

- `witness_T_sound_and_nontrivial`: `¬ Thm falseFormula` and
  `evalFun thComb (compileDeriv (.axRefl .zero)) = codeFormula (.eq .zero .zero)`.
- `witness_gStar_short_and_parses`: `progLen pStar ≤ LStar`, `pStar < NStar`, and
  `evalFun parseComb pStar = codeFun gStar`.
- `witness_stage_zero`: unconditional `StageProp 0` (without `conFormula`).
- `witness_chaitin_unconditional`: unconditional internal Chaitin implication `(C)` for `GComb`.

## Module Structure

- `Papers/arxiv_2606_12462.lean`: top-level re-export umbrella.
- `Papers/arxiv_2606_12462/Pairing.lean`: bijective Cantor pairing, list coding, ternary length
  `progLen`, and finite pigeonhole lemma.
- `Papers/arxiv_2606_12462/Syntax.lean`: Guard's Basic Recursive Arithmetic $T$, standard semantics,
  soundness, Gödel coding, and bracket abstraction.
- `Papers/arxiv_2606_12462/Deduction.lean`: Hilbert deduction with contexts, substitution,
  congruence, induction, and bracket-abstraction derivations.
- `Papers/arxiv_2606_12462/Arithmetic.lean`: primitive recursive arithmetic combinators
  (`predComb`, `addComb`, `subComb`, `ifZeroComb`, `eq0Comb`, `constBinComb`, `mulComb`,
  `pow3Comb`, `div3Comb`, `mod3Comb`, `iterComb`, and list combinators).
- `Papers/arxiv_2606_12462/ListAppend.lean`: list append/drop/length, Boolean combinators, bounded
  `firstHitComb`, and strict stack-framing (`dStrictFrame`).
- `Papers/arxiv_2606_12462/Coding.lean`: tagged syntax constructors, `numComb`, `isNumComb`, and
  `unnumComb`.
- `Papers/arxiv_2606_12462/WellFormed.lean`: strict stack recognizers `isFunComb`, `isTermComb`,
  and `isFormulaComb` with internal closure and soundness.
- `Papers/arxiv_2606_12462/SubstMachine.lean`: two-stack term/formula substitution machine.
- `Papers/arxiv_2606_12462/Substitution.lean`: `substTermComb`, `substFormComb`, concrete
  substitution equations, and numeral substitution.
- `Papers/arxiv_2606_12462/AxiomChecker.lean`: object-level checker `axComb` for all 28 axiom
  schemas of $T$ and soundness `axComb_sound`.
- `Papers/arxiv_2606_12462/ProofMachine.lean`: tree-stack proof checker `stepProofComb`,
  `runProofComb`, `thComb`, and `conFormula`.
- `Papers/arxiv_2606_12462/Verifier.lean`: internal proof builders (`mkAxComb`, `mkMPComb`,
  `mkSubstComb`, `mkIndComb`), `compileDeriv`, Theorem 13 (`dTheorem13`), and `thComb_sound`.
- `Papers/arxiv_2606_12462/Internalize.lean`: equality-proof combinators, Theorem 12
  (`derivBuilder`, `dTheorem12`), and $\Sigma_1$-completeness (`dSigma1Complete`).
- `Papers/arxiv_2606_12462/Parser.lean`: reverse-Polish base-3 encoder `encodeProg` and internal
  parser `parseComb`.
- `Papers/arxiv_2606_12462/CKMachine.lean`: Landin CK machine `ckStepComb`, Gandy–Howard majorant
  `fuelComb`, and internal completeness `dCKComplete`.
- `Papers/arxiv_2606_12462/UniversalEval.lean`: bounded $\mu$-search interpreter `evalUComb`,
  run-monotonicity `dEvalUMono`, outer majorant `fuelMuComb`, `dEvalUFirstHitComplete`,
  `defComb`, `ckUnivComb`, `kolmGtFormula`, and bounded folding `foldCKUniv`.
- `Papers/arxiv_2606_12462/Chaitin.lean`: computable threshold `LStar`, short diagonal program
  `gStar`, object combinator `GComb`, internal Chaitin theorem `(C)`, and Kikuchi corollaries.
- `Papers/arxiv_2606_12462/Sorites.lean`: day-conjunction `dayConjFrom`, stage `Stage`, base case
  `stage_zero`, six-step block `stage_step`, external recursion `stage_all`, headline Second
  Incompleteness theorems, and non-vacuity witnesses.
