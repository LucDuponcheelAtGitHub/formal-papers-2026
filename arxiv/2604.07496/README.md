# SMT with Uninterpreted Functions and Monotonicity Constraints in Systems Biology (`arXiv:2604.07496`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all mathematical definitions, theorems, decision procedures,
biological model-inference encodings, and worked examples from Ondřej Huvar, Martin Jonáš, and
Samuel Pastva, *"SMT with Uninterpreted Functions and Monotonicity Constraints in Systems
Biology"* (`arXiv:2604.07496`). Section 6 of the paper reports empirical runtime benchmarks and
tool comparisons, which are experimental evaluations rather than mathematical theorems.

Every declaration lives in `namespace Papers.arxiv_2604_07496` and is proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero external axioms.

## Source & Attribution

- **Title**: *SMT with Uninterpreted Functions and Monotonicity Constraints in Systems Biology*
- **Author(s)**: Ondřej Huvar, Martin Jonáš, Samuel Pastva
- **Copyright**: Copyright © 2026 Ondřej Huvar, Martin Jonáš, and Samuel Pastva (`\Copyright{Ondřej Huvar and Martin Jonáš and Samuel Pastva}`)
- **Source**: https://arxiv.org/abs/2604.07496 (`arXiv:2604.07496v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2604_07496.Defs` | Sections 2–3 | Coordinatewise monotonicity/anti-monotonicity, `ArgMonoSpec`, `MonoSpec`, `SemTheory`, uninterpreted symbols, `IsTSatisfiable`, `IsTMSatisfiable` |
| `Papers.arxiv_2604_07496.Quantified` | Section 5.1 | Per-argument axioms `ψ^f_i`, `monoAxiomsTheory`, `quantifiedEncoding` (`φ^quant_M`), model and satisfiability equivalence |
| `Papers.arxiv_2604_07496.Eager` | Section 5.2 | Joint formula `ψ(f, t̄, s̄)` (`eq:reformulation`), Theorem 1 (`thm:reformulation`), `monotoneExtend`, `monotonizeStructure` (`A^↑`), Theorem 2 (`thm:eager`), quadratic lemma bound, lattice generalization, disjointness counterexamples |
| `Papers.arxiv_2604_07496.Lazy` | Sections 5.2–5.3 | `ModelAssignment`, `QFSolver`, `solveEager`, Algorithm 1 (`solveLazy` / `alg:lazy`), loop invariant, soundness, completeness, and `O(\|φ\|²)` iteration bound |
| `Papers.arxiv_2604_07496.Inference` | Section 4 | `InfluenceGraph`, `InferenceProblem`, essentiality `η`, fixed-point observations `τ_F`, SMT encoding, Boolean essentiality and propagation simplifications, fresh-constant Skolemization |
| `Papers.arxiv_2604_07496.Examples` | Sections 1, 3, 4, 5 | Worked verifications of Example 1 (`ex:running`), Figure 1 & Example 2 (`ex:inference-encoding`), Example 3, Example 4 (including non-equivalence and `A^↑`), and joint non-vacuity on LIA over `ℤ` |

## Main Results Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2604_07496.*`) | Summary |
| :--- | :--- | :--- |
| Definition 1 (`def:monotonicity`, L434–454) | `ArgMonoSpec`, `MonoSpec`, `SatisfiesArgSpec`, `SatisfiesMonoSpec` | Monotonicity specification `(f_m, f_a)` and structure satisfaction `A ⊨ M` |
| Definition 2 (L456–461) | `IsTMSatisfiable` | `(T, M)`-satisfiability of a formula modulo `T` |
| Example 1 (`ex:running`, L474–506) | `running_example_M_unsat`, `running_example_M'_sat` | `φ` is `(LIA, M)`-unsatisfiable and `(LIA, M')`-satisfiable |
| Section 4 constraints & simplifications (L528–557) | `bool_essentiality_simplification`, `zeroOne_essentiality_simplification`, `fixedPoint_propagation_simplification`, `complete_fixedPoint_propagation`, `realize_essentialitySentence_iff`, `realize_fixedPointSentence_iff`, `realize_propagatedFixedPointSentence_iff`, `skolemize_equisatisfiable` | Biological inference encoding, Boolean essentiality instantiation, fixed-point propagation, and Footnote 2 Skolemization |
| Figure 1 & Example 2 (`ex:inference-encoding`, L182–281, L559–596) | `bio_example_is_solution_bounded`, `bio_example_is_solution_int`, `bio_example_satisfies_smt_encoding` | Verification of the 3-gene solution `(f_a, f_b, f_c)` on `{0, ..., 3}` and `ℤ` |
| Section 5.1 quantified encoding (L606–650) | `realize_monoAxiomsTheory_iff`, `realize_quantifiedEncoding_iff`, `isTSatisfiable_quantifiedEncoding_iff`, `running_example_quant_verdicts` | Exact model and satisfiability equivalence of `φ^quant_M` (valid for arbitrary partial orders) |
| Theorem 1 (`thm:reformulation`, L674–691) | `reformulation_theorem`, `reformulation_theorem_of_mem_theory`, `satisfiesArgSpec_iff_total_nonDisjoint` | Equivalence of `A ⊨ M` and `∀ x̄, ȳ. ψ(f, x̄, ȳ)` (under `M.IsDisjoint`; see Formalization Notes) |
| Theorem 2 (`thm:eager`, L698–707) | `eager_equisatisfiable`, `eager_equisatisfiable_of_finite_support`, `eager_equisatisfiable_lattice`, `card_monoLemmaPairs_le_size_sq` | Equisatisfiability of `φ` modulo `(T, M)` with `φ^inst_M` modulo `T`, quadratic bound, and Footnote 1 lattice generalization |
| Example 4 & non-equivalence (L716–771) | `running_example_eager_verdicts`, `running_example_eager_not_equiv_quant`, `running_example_monotonized_model` | Eager instantiation verdicts, non-monotone model of `φ^inst_{M'}`, and globally monotonized model `A^↑` |
| `SolveEager` & Algorithm 1 (`alg:lazy`, L709–714, L786–820) | `solveEager_eq_true_iff`, `eagerInstFormula_entails_partialInstFormula`, `solveLazy_sound_sat`, `solveLazy_sound_unsat`, `solveLazy_eq_true_iff`, `solveLazy_iterations_le_pairs`, `solveLazy_iterations_le_size_sq` | Full soundness, completeness, loop invariant, and `O(\|φ\|²)` termination bound |

## Formalization Notes

1. **Disjointness of monotone and anti-monotone indices (`main.tex:434–454, 674–707`, `arXiv:2604.07496`)**:
   Definition 1 (`def:monotonicity`, `main.tex:437–438`) defines a monotonicity specification for an
   `n`-ary symbol `f` as a pair `(f_m, f_a)` of subsets `f_m, f_a ⊆ {1, ..., n}` without explicitly
   requiring `f_m ∩ f_a = ∅`, whereas the surrounding prose (`main.tex:415–417`) partitions
   arguments into monotone, anti-monotone, and unrestricted, and the piecewise definition of
   `ψ^f_i` (`main.tex:617–622`) treats `i ∈ f_m` and `i ∈ f_a` as mutually exclusive cases.
   When `i ∈ f_m ∩ f_a`, Definition 1 requires `f` to be both monotone and anti-monotone in
   argument `i` (hence constant in `i` on any total order), whereas the antecedent of
   `ψ(f, x̄, ȳ)` in Equation (1) (`eq:reformulation`, `main.tex:683–689`) conjoins both
   `x_i ≤ y_i` and `y_i ≤ x_i`, forcing `x_i = y_i` and thereby treating argument `i` as
   unrestricted. As a result, the literal statements of Theorem 1 (`thm:reformulation`) and
   Theorem 2 (`thm:eager`) fail without disjointness:
   - `Papers.arxiv_2604_07496.reformulation_fails_without_disjoint` proves that on `(ℤ, ≤)` with
     unary `f(x) = x` and `M(f) = ({0}, {0})` (satisfying all standing assumptions of Section 3,
     certified by `Papers.arxiv_2604_07496.overlapIntTheory_standing_hyps`), every function symbol
     satisfies `∀ x̄, ȳ. ψ(f, x̄, ȳ)`, yet `A ⊭ M`.
   - `Papers.arxiv_2604_07496.eager_fails_without_disjoint` proves that for the quantifier-free
     formula `φ ≡ (f(0) = 0) ∧ (f(1) = 1)` and `M(f) = ({0}, {0})` over `(ℤ, ≤)`, `φ^inst_M` is
     satisfiable while `φ` is not `(T, M)`-satisfiable.

   Under the natural disjointness hypothesis `M.IsDisjoint` (`∀ f, Disjoint (M.spec f).mono (M.spec f).anti`),
   both Theorem 1 (`reformulation_theorem`) and Theorem 2 (`eager_equisatisfiable`) hold verbatim
   for Equation (1). In addition, `satisfiesArgSpec_iff_total_nonDisjoint` records the total-order
   generalization that omits `f_m ∩ f_a` from the ordered premise of `ψ` and remains exact even
   when `f_m ∩ f_a ≠ ∅`.

2. **Joint vs. single-symbol uninterpretedness (`main.tex:396–401, 698–707`)**:
   Section 2 defines a single function symbol `f` to be uninterpreted in `T` when modifying only
   `f` preserves membership in `T`. When `M` constrains finitely many function symbols
   (`M.support.Finite`, as in every concrete SMT query), `isJointlyUninterpreted_of_finite` proves
   by induction that per-symbol uninterpretedness implies simultaneous replacement invariance
   `IsJointlyUninterpreted T M.support`, yielding `eager_equisatisfiable_of_finite_support`. For
   arbitrary (possibly infinite) signatures, `eager_equisatisfiable` assumes
   `IsJointlyUninterpreted T M.support` directly so that all constrained symbols can be
   monotonized simultaneously.
