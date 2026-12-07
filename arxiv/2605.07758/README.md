# SMT-Based Active Learning of Weighted Automata (`arXiv:2605.07758`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Tiago Ferreira, Kevin Batz, and Alexandra Silva,
*"SMT-Based Active Learning of Weighted Automata"* (`arXiv:2605.07758`), covering every
definition, theorem, corollary, algorithm, equation-system encoding, SMT theory reduction, and
worked example in `main.tex`. All theorems are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *SMT-Based Active Learning of Weighted Automata*
- **Author(s)**: Tiago Ferreira, Kevin Batz, Alexandra Silva
- **Copyright**: Copyright © 2026 Tiago Ferreira, Kevin Batz, Alexandra Silva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.07758 (`arXiv:2605.07758`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2605_07758` and are exported via
`Papers/arxiv_2605_07758.lean`:

- `Papers/arxiv_2605_07758/Semirings.lean` — the Boolean (`𝔹`), Tropical (`𝕋`), Bounded Tropical
  (`𝕋_b`), and Bottleneck (`𝔹ot`) commutative semirings, their ring homomorphisms, and
  primitive-recursive encodings and arithmetic operations.
- `Papers/arxiv_2605_07758/Automata.lean` — weighted finite automata (WFAs) over arbitrary
  (not necessarily commutative) semirings, matrix-product and state-language semantics, NFA
  correspondence over `𝔹`, minimal WFAs, language dimension `|ℒ|`, suffix closure, and
  Example `ex:aut1`.
- `Papers/arxiv_2605_07758/Witness.lean` — `O`-correctness, `O`-witnesses (`def:wit`), the
  bijection between `O`-correct WFAs and `O`-witnesses (Theorem `thm:wfa_wit_corr`), and
  Corollary `cor:wfa_exists`.
- `Papers/arxiv_2605_07758/Learning.lean` — `MAT` teachers (`def:teacher`), `getAutomaton`
  soundness and completeness (`def:getaut`), Algorithm 1 (`alg:learn`) via `PFun.fix`,
  partial correctness (Theorem `thm:flearn_correct`), termination (Theorem `thm:flearn_terminate`),
  finite-semiring termination (Corollary 1), brute-force `getAutomaton` (Remark 1), and minimal
  NFA learning.
- `Papers/arxiv_2605_07758/Equations.lean` — semiring terms and equation systems,
  `DecidableSemiring` (`def:decidable`) with genuine Turing computability (`Computable`),
  small-model and finite-semiring decidability constructors, the naive (`naiveEqSys`) and SWAL
  (`swalEqSys`) encodings, Theorem `thm:getaut_for_decidable`, and Examples `ex:enc-naive`,
  `ex:enc-swal`, and incremental suffix sharing.
- `Papers/arxiv_2605_07758/TropicalDecidable.lean` — Section 5.1 QF-LIA encoding of the
  infinite Tropical semiring `𝕋 = MinTropical ℕ∞`, linear-form small-model bound via
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.IntegerSolution`, and computable
  `DecidableSemiring TropicalSemiring`.
- `Papers/arxiv_2605_07758/DecidableSemirings.lean` — Section 5 SMT encodings and computable
  `DecidableSemiring` instances for `𝔹`, `𝕋_b` (both QF-LIA and overflow-free QF-BV), and
  `𝔹ot` (QF-LIA and clamping small-model bound), plus end-to-end non-vacuity witnesses.

## Formalized Results

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2605_07758.*`) |
| :--- | :--- |
| Section 2, semirings `𝔹, 𝕋, 𝕋_b, 𝔹ot` (lines 320–365) | `BoolSemiring`, `TropicalSemiring`, `BoundedTropical`, `BottleneckSemiring` |
| Section 2, WFAs & semantics (lines 367–405) | `WFA`, `WFA.semantics`, `WFA.semantics_eq_list_prod`, `WFA.toNFA`, `WFA.ofNFA`, `WFA.toNFA_mem_accepts_iff`, `WFA.ofNFA_semantics_eq_one_iff` |
| Example `ex:aut1` (lines 406–495, 746–762) | `ExAlpha`, `exampleAut1`, `exampleAut1_semantics_ab`, `exampleAut1_stateLang_*` |
| Minimal WFAs & language dimension `|ℒ|` (lines 497–505) | `WFA.IsMinimal`, `SizedWFA`, `IsRecognizable`, `langDim`, `wfa_isMinimal_iff_card_eq_langDim` |
| Definition `def:teacher` (lines 506–521) | `Teacher` |
| Algorithm 1 `alg:learn` (lines 525–566) | `LearnState`, `learnStep`, `learn` |
| Definition `def:getaut` (lines 567–583) | `GetAutomaton`, `GetAutomaton.IsSound`, `GetAutomaton.IsComplete` |
| Theorem `thm:flearn_correct` (lines 590–602) | `learn_partial_correct` |
| Theorem `thm:flearn_terminate` (lines 606–622) | `learn_terminate`, `learn_terminate_set`, `learn_terminate_literal`, `literal_termination_cond_false_of_nonempty` |
| Corollary: termination for finite semirings (lines 624–630) | `learn_terminate_of_finite`, `learn_correct_and_terminates_of_finite`, `learn_minimal_nfa` |
| Remark 1: brute-force `getAutomaton` (line 632) | `getAutomatonBruteForce`, `getAutomatonBruteForce_sound`, `getAutomatonBruteForce_complete` |
| Section 4, equation systems & `def:decidable` (lines 645–675) | `SemiringTerm`, `EquationSystem`, `DecidableSemiring`, `decidableSemiringOfSmallModel`, `decidableSemiringOfFinite` |
| Section 4.1, naive encoding & `ex:enc-naive` (lines 682–720) | `naiveEqSys`, `getAutomatonNaive`, `getAutomatonNaive_sound`, `getAutomatonNaive_complete`, `example_enc_naive_satisfies` |
| Theorem `thm:autsem_alt` (lines 735–741) | `WFA.stateLang`, `WFA.semantics_eq_sum_init_mul_stateLang` |
| Definition `def:wit` (lines 765–795) | `IsOCorrect`, `OWitness` |
| Theorem `thm:wfa_wit_corr` (lines 797–828) | `OWitness.toWFA`, `OWitness.ofWFA`, `wfaWitnessEquiv` |
| Corollary `cor:wfa_exists` (lines 830–841) | `nonempty_oWitness_iff_exists_oCorrect_wfa`, `nonempty_oWitness_iff_exists_oCorrect_sizedWFA` |
| Section 4.2, `fig:eqsys`, `thm:getaut_for_decidable`, `ex:enc-swal` (lines 844–920) | `swalEqSys`, `getAutomatonSWAL`, `getAutomatonSWAL_sound`, `getAutomatonSWAL_complete`, `exists_sound_complete_getAutomaton_of_decidable`, `swalEqSys_toList_subset`, `example_enc_swal_satisfies`, `example_incremental_shared_suffix` |
| Section 5, Boolean SAT encoding (line 926) | `boolSemiring_sat_iff_propSat`, `instDecidableSemiringBool` |
| Section 5.1, Tropical QF-LIA & decidability (lines 928–945) | `tropical_sat_iff_liaSat`, `tropicalSolutionBound`, `tropical_small_model`, `instDecidableSemiringTropical` |
| Section 5.2, Bounded Tropical QF-LIA & QF-BV (lines 946–971) | `boundedTropical_sat_iff_liaSat`, `bvWidth`, `boundedTropical_bv_no_overflow`, `boundedTropical_sat_iff_bvSat`, `instDecidableSemiringBoundedTropical` |
| Section 5.3, Bottleneck QF-LIA & decidability (lines 972–989) | `bottleneck_sat_iff_liaSat`, `bottleneck_small_model`, `instDecidableSemiringBottleneck` |
| End-to-end non-vacuity witnesses | `witness_swal_learns_bool_wfa`, `witness_swal_learns_boundedTropical_wfa`, `witness_swal_tropical_getAutomaton`, `witness_swal_bottleneck_getAutomaton` |

## Upstream Reuse

This formalization directly builds on canonical upstream declarations across `Mathlib`, `TauCeti`,
and `CslibFrontier`:

- **`Mathlib`**: `MinTropical ℕ∞` (`Mathlib.Algebra.Tropical.Basic`, `Mathlib.Data.ENat.Lattice`)
  for `TropicalSemiring`, `Matrix` for WFA weights and runs, `NFA` (`Mathlib.Computability.NFA`)
  for the Boolean WFA / NFA equivalence, `PFun.fix` (`Mathlib.Data.PFun`) for the partial
  learning loop `learn`, `Primcodable` / `Primrec` / `Computable` (`Mathlib.Computability.Partrec`)
  for genuine decidability of semirings, and `BitVec` / `Nat.clog` (`Mathlib.Data.BitVec`,
  `Mathlib.Data.Nat.Log`) for the Section 5.2 QF-BV encoding.
- **`TauCeti`**: `FirstOrder.Language.Term.primcodable` and `primrec₂_of_rec`
  (`TauCeti.ModelTheory.Encoding.Term`) for primitive-recursive AST encodings of `SemiringTerm`
  and `EquationSystem`, `TauCeti.Computability.Primrec.List` (`Primrec.list_map`,
  `Primrec.list_find?`, etc.), and `Primrec.nat_pow` (`TauCeti.Computability.Primrec.Bitwise`).
- **`CslibFrontier`**: `Matrix.nonnegIntSolutionBound` and
  `Matrix.exists_int_mulVec_le_abs_le`
  (`CslibFrontier.Foundations.LinearAlgebra.Matrix.IntegerSolution`) for the linear-integer
  programming small-model bound proving primitive-recursive decidability of `TropicalSemiring`.

## Formalization Notes

- **Termination condition in Theorem `thm:flearn_terminate` (`main.tex:606–622`, `629`, `arXiv:2605.07758`)**:
  The informal statement of Theorem 2 (`main.tex:608–614`) assumes that for every $n \ge 1$ there
  is no infinite sequence $(O_1, \mathcal{H}_1), (O_2, \mathcal{H}_2), \dots$ of $n$-state
  $O_i$-correct WFAs with $O_1 \subsetneq O_2 \subsetneq \dots$, whereas its proof
  (`main.tex:618`) describes the sequence produced by non-termination as *increasingly*
  $O$-correct (at each step $\mathcal{H}_i$ fails on the counterexample added to $O_{i+1}$, so
  $\mathcal{H}_i$ is not $O_{i+1}$-correct). Without that clause, whenever the alphabet $\Sigma$
  is nonempty and $\mathcal{L}$ is recognizable (even over a finite semiring such as $\mathbb{B}$),
  the literal hypothesis of Theorem 2 does not hold: fixing a $|\mathcal{L}|$-state WFA
  $\mathcal{A}$ recognizing $\mathcal{L}$ and setting $O_i = \{a^0, \dots, a^i\}$ and
  $\mathcal{H}_i = \mathcal{A}$ gives an infinite strictly increasing sequence of
  $|\mathcal{L}|$-state $O_i$-correct WFAs (witnessed under standard Lean axioms by
  `Papers.arxiv_2605_07758.literal_termination_cond_false_of_nonempty`). In particular,
  the invocation of Theorem 2 in the proof of Corollary 1 (`main.tex:629`) relies on the
  stronger property that the hypotheses $\mathcal{H}_i$ are pairwise distinct (because
  $\mathcal{H}_i$ is not $O_{i+1}$-correct). In the formalization,
  `Papers.arxiv_2605_07758.learn_terminate` makes the clause
  `∀ i, ¬ IsOCorrect L (O (i + 1) : Set (List α)) (H i)` explicit, from which both
  Corollary 1 (`Papers.arxiv_2605_07758.learn_terminate_of_finite`) and the literal implication
  (`Papers.arxiv_2605_07758.learn_terminate_literal`) follow directly.
