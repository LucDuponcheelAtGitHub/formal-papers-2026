# A Coalgebraic Higher-Order Modal Fixed-Point Logic

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of **A coalgebraic higher-order modal fixed-point logic** (`arXiv:2607.19160`, pinned to version `v1`) by Ryan Tay, Harsh Beohar, and Charles Grellois.

## Source & Attribution

- **Title**: *A coalgebraic higher-order modal fixed-point logic*
- **Author(s)**: Ryan Tay, Harsh Beohar, Charles Grellois
- **Copyright**: Copyright © 2026 Ryan Tay, Harsh Beohar, Charles Grellois (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.19160 (`arXiv:2607.19160`, pinned to version `v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All public declarations live in `namespace Papers.arxiv_2607_19160` and are re-exported by `Papers/arxiv_2607_19160.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2607_19160.Syntax` | Simple types, type order, finite variable contexts, locally nameless terms, $\alpha$-equivalence quotient `Formula`, iterated application, and finite disjunctions (`main.tex:174-205`). |
| `Papers.arxiv_2607_19160.Typing` | Typing judgement `HasType`, uniqueness of types and typing derivations up to $\alpha$-equivalence, formula order (Definition 2.3), and all four order examples (Example 2.4) (`main.tex:214-320`). |
| `Papers.arxiv_2607_19160.Semantics` | Pointed $F$-coalgebras, monotone predicate liftings as Mathlib natural transformations, higher-order semantic complete lattices `SemDomain` (Definition 2.5), denotational semantics with all ten semantic equations (Definition 2.6), satisfaction, and the upper-set predicate lifting construction (`main.tex:322-369`, `430-451`). |
| `Papers.arxiv_2607_19160.Support` | Weak wide pullbacks, weak binary pullbacks and arbitrary intersections, support $\mathrm{suppt}(A)$ (Definition 3.1), canonical modalities $\Box$ and $\Diamond$ (Definition 3.2), Proposition 3.5, covariant power set and `PMF` instances, and `not_preservesWeakWidePullbacks_pmf` (`main.tex:496-515`, `546`, `645-694`). |
| `Papers.arxiv_2607_19160.TopValue` | $(F, \mathbb{B})$-automata (Definition 3.3), run values, $\mathrm{val}(\mathbb{A})$, extended modalities $\widetilde{\mathrm{Mod}}$, Theorem 3.4 (generalized and specialized to weak wide pullbacks), Section 4 language non-emptiness characterization (Question 4.3), and concrete NFA and probabilistic automaton witnesses (`main.tex:518-633`, `806-817`). |
| `Papers.arxiv_2607_19160.Adjunctions` | Proposition 3.6: functors $L, R, H, K$, adjunctions $L \dashv R$ and $H \dashv K$, composite adjunction $(H \circ L) \dashv (R \circ K)$, colimit preservation of $H \circ L$, and object-level agreement with `topValueCoalgebra` (`main.tex:698-785`). |
| `Papers.arxiv_2607_19160.Examples` | All three Section 2 worked semantic examples: labelled transition systems (Example 2.7, non-regular $a b^1 a b^2 \dots$ paths), Markov chains (Example 2.8, PHFL reachability supremum and $\varepsilon$-characterization), and binary/unary trees over $\omega + 1$ (Example 2.9) (`main.tex:374-428`, `454-491`). |

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2607_19160.*`) |
| :--- | :--- |
| Simple types & order (`main.tex:174-191`) | `Ty`, `Ty.order`, `Ty.arrowMany`, `Ty.order_arrowMany_base` |
| Definition 2.1: Syntax (`main.tex:195-205`) | `RawFormula`, `AlphaEquiv`, `Formula`, `Formula.appMany`, `Formula.bigOr` |
| Definition 2.2: Typing (`main.tex:214-299`) | `Ctx`, `HasType` |
| Uniqueness of types & derivations (`main.tex:301`) | `unique_types`, `unique_derivation_up_to_alpha` |
| Definition 2.3: Order of a formula (`main.tex:303-310`) | `Formula.order` |
| Example 2.4: Order examples 1–4 (`main.tex:312-320`) | `order_example_one`, `order_example_two`, `order_example_three`, `order_example_four` |
| Pointed coalgebras & predicate liftings (`main.tex:328-338`) | `PointedCoalgebra`, `PredicateLifting`, `MonotonePredicateLifting` |
| Definitions 2.5–2.6: Semantic domains & denotational semantics (`main.tex:340-369`) | `SemDomain`, `Env`, `denote`, `denoteClosed`, `Satisfies`, `denote_top`, `denote_bot`, `denote_var`, `denote_and`, `denote_or`, `denote_modal`, `denote_abs`, `denote_app`, `denote_mu`, `denote_nu` |
| Example 2.7: Labelled transition systems (`main.tex:374-392`) | `ltsFunctor`, `ltsDiamond`, `ltsExampleFormula`, `ltsExampleFormula_hasType`, `HasGrowingABPath`, `lts_example_satisfies_iff` |
| Example 2.8: Markov chains (`main.tex:395-428`) | `markovFunctor`, `markovProp`, `markovCircle`, `markovExampleFormula`, `markovExampleFormula_hasType`, `markovStepHitProb`, `markov_example_satisfies_iff`, `markov_example_satisfies_iff_eps` |
| Remark: Upper-set predicate liftings (`main.tex:430-451`) | `upperSetOperator`, `upperSetOperator_apply`, `upperSetPredicateLifting` |
| Example 2.9: Binary/unary trees over $\omega + 1$ (`main.tex:454-491`) | `treeFunctor`, `treeLeft`, `treeRight`, `treeExampleFormula`, `treeExampleFormula_hasType`, `leftmostBranchLen`, `rightmostBranchLen`, `tree_example_denote_eq_min` |
| Definition 3.1: Support $\mathrm{suppt}(A)$ (`main.tex:498-505`) | `PreservesWeakWidePullbacks`, `PreservesWeakPullbacksAndIntersections`, `InSubobject`, `suppt`, `inSubobject_suppt`, `suppt_map` |
| Definition 3.2: Canonical modalities $\Box$ and $\Diamond$ (`main.tex:507-515`) | `boxLifting`, `boxLifting_apply`, `diamondLifting`, `diamondLifting_apply` |
| Definition 3.3: $(F, \mathbb{B})$-automata (`main.tex:518-546`) | `automatonEndofunctor`, `FBAutomaton`, `FBAutomaton.IsFinite`, `FBAutomaton.runValue`, `FBAutomaton.val`, `nfa_topValue_witness_accept`, `nfa_topValue_witness_empty`, `probAutomaton_topValue_witness` |
| Theorem 3.4: Reduction of top-value problem to HFL (`main.tex:569-633`) | `powersetLabelledEndofunctor`, `liftModality`, `propModality`, `ExtendedMod`, `extendedInterp`, `topValueCoalgebra`, `topValueFormula`, `topValueFormula_hasType`, `topValueProblem_to_HFL`, `topValueProblem_to_HFL_of_widePullbacks`, `topValueProblem_iff_satisfies` |
| Proposition 3.5: Canonical object with finite support (`main.tex:645-694`) | `NonemptyFiniteSet`, `nonemptyFinPowersetFunctor`, `canonicalObjectWithFiniteSupport` |
| Proposition 3.6: Adjunctions between automata and transition systems (`main.tex:698-785`) | `labelledEndofunctor`, `functorL`, `functorR`, `functorH`, `functorK`, `adjunctionLR`, `adjunctionHK`, `adjunctionCompLH_KR`, `instPreservesColimitsCompLH`, `compLH_obj_eq_topValueCoalgebra`, `adjunctions_powerset_witness` |
| Question 4.3 & Section 4 remark: Language non-emptiness (`main.tex:806-817`) | `FBAutomaton.language`, `FBAutomaton.language_nonempty_iff_val_eq_top` |

## Upstream Libraries Reused

- **Mathlib**: `CategoryTheory.Endofunctor.Coalgebra`, `CategoryTheory.NatTrans`, `CategoryTheory.Adjunction`, `CategoryTheory.Limits.WeakLimits.Basic`, `CategoryTheory.Limits.Shapes.WidePullbacks`, `OrderHom.lfp` / `OrderHom.gfp`, `Set.Icc.completeLattice`, `ENat`, and `PMF`.
- **Cslib**: `Cslib.Probability.PMF.uniformOfFintype` (used to construct uniform distributions on non-empty finite subsets in `Support.lean` and the probabilistic automaton witness in `TopValue.lean`).

## Formalization Notes

- **Discrete probability distributions (`PMF`) and weak wide pullbacks (`main.tex:496`, `546`, `arXiv:2607.19160v1`)**: Section 3 assumes as a standing hypothesis (`main.tex:496`) that the endofunctor $F : \mathbf{Set} \to \mathbf{Set}$ preserves weak wide pullbacks, and `main.tex:546` instantiates Section 3 with probabilistic automata over the discrete probability distribution functor `PMF`. However, `PMF` does not preserve countable weak wide pullbacks (for instance, the product $\prod_{n \in \mathbb{N}} \mathrm{Fin}(n+1)$ with uniform marginals admits no discrete joint `PMF`, since any single sequence has probability at most $1/(n+1)$ for every $n$ and hence zero). We formalize this counterexample as `Papers.arxiv_2607_19160.not_preservesWeakWidePullbacks_pmf` under standard Lean axioms. At the same time, every construction and theorem in Section 3—`inSubobject_suppt`, `suppt_map`, `boxLifting`, `diamondLifting`, `topValueProblem_to_HFL`, and `topValueProblem_iff_satisfies`—requires only the strictly weaker hypothesis `PreservesWeakPullbacksAndIntersections F` (preservation of weak binary pullbacks and arbitrary intersections of subobjects), which is implied by `PreservesWeakWidePullbacks F` (`preservesWeakPullbacksAndIntersections_of_widePullbacks`) and holds for both the covariant power set functor (`instPreservesWeakPullbacksAndIntersectionsPowerset`) and `PMF` (`instPreservesWeakPullbacksAndIntersectionsPMF`). We prove `topValueProblem_to_HFL` under `PreservesWeakPullbacksAndIntersections F` (covering probabilistic automata directly, witnessed by `probAutomaton_topValue_witness`) and also provide `topValueProblem_to_HFL_of_widePullbacks` under the paper's literal `PreservesWeakWidePullbacks F` assumption.
