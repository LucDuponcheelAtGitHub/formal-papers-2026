# Finite $\mathbf{BM}$-Algebras and Fixed-Point Combinators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Author**: Takuma Imamura
- **Title**: *Finite $\mathbf{BM}$-algebras and fixed-point combinators*
- **Source**: `arXiv:2610.37108v1` (`math.LO`, October 2026)

## Formalization Notes

- **Title**: *Finite $\mathbf{BM}$-algebras and fixed-point combinators*
- **Author**: Takuma Imamura
- **Source version**: `arXiv:2610.37108v1`

None.

## Source & Attribution

- **Title**: *Finite $\mathbf{BM}$-algebras and fixed-point combinators*
- **Author(s)**: Takuma Imamura
- **Copyright**: Copyright © 2026 Takuma Imamura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.37108 (`arXiv:2610.37108v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope and Foundations

This directory contains a complete formalization of `arXiv:2610.37108v1` in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional
conjecture hypotheses.

Every compiled definition, fact, observation, lemma, proposition, theorem, corollary, example,
diagram, and open-problem reduction in the paper is formalized:

1. **Infinite $\mathbf{BMI}$-algebras without $\mathbf{Y}$-elements (Introduction, Section 1, and
   Section 2)**:
   Syntactic $\mathbf{BM}$- and $\mathbf{BMI}$-term calculi, weak and leftmost-innermost reduction,
   free quotient algebras $\mathcal{T}_{\mathbf{BM}} / {=_w}$ and
   $\mathcal{T}_{\mathbf{BMI}} / {=_w}$, desynchronized tail equivalence $\sim_{\mathrm{tail}}$ on
   $(\mathbb{N} \times \mathbb{N})^{\mathbb{N}}$, the $x$-trace invariant $\mathrm{Tr}_x$, and the
   infinite trace $\mathbf{BMI}$-algebra $\mathcal{A}_{\mathbf{BMI}}$; proof of syntactic trace
   separation $\mathrm{Tr}_x(Y x) \neq \mathrm{Tr}_x(x^r (Y x))$ for $x$-free $\mathbf{BMI}$-terms
   $Y$ and $r \ge 1$, proof that $\mathcal{A}_{\mathbf{BMI}}$ has cardinality $2^{\aleph_0}$ and
   contains no $\mathbf{Y}$-element (resolving the algebraic Smullyan problem negatively), and
   deduction via the Löwenheim–Skolem theorem that every infinite cardinality $\kappa$ admits a
   $\mathbf{BMI}$-algebra of cardinality $\kappa$ with no $\mathbf{Y}$-element.
2. **Characterization of finite $\mathbf{BI}$- and $\mathbf{BMI}$-algebras (Section 3)**:
   Characterization of finite $\mathbf{BI}$-algebras as finite semigroups equipped with two left
   units $B$ and $I$, characterization of finite $\mathbf{BMI}$-algebras as finite idempotent
   semigroups (bands) equipped with three left units $B$, $M$, and $I$, existence of
   $\mathbf{Y}$-elements in all finite $\mathbf{BMI}$-algebras, and non-existence of finite-valued
   homomorphic invariants separating $Y x$ from $x (Y x)$ across closed terms.
3. **Structure of finite $\mathbf{BM}$-algebras and failure of finite generation (Section 4)**:
   Construction of the three-element finite $\mathbf{BM}$-algebra that is neither idempotent nor
   associative; theory of the composition operation $a \bullet b = B a b$, descending iterated
   square ideals $A_i$ and idempotent limit left ideal $A_\infty$, eventual left-translation images
   $L_a^\infty[A]$, extensional equivalences $\sim_n$, bijectivity of $\beta$, and the quotient
   $\mathbf{BI}$-algebra $\mathcal{Q} = A_\infty / {\sim}$; proof that $L_a^\infty[A]$ coincides
   with the fixed-point set of $L_a$ in any finite $\mathbf{BM}$-algebra; triangular weak reduction
   of Statman's non-standard fixed-point combinator
   $T = \mathbf{B}\mathbf{M}(\mathbf{B}(\mathbf{B}\mathbf{M})\mathbf{B})$; proof that every
   non-standard fixed-point combinator interprets to a stabilizer in every $\mathbf{BM}$-algebra and
   hence to a $\mathbf{Y}$-element in every finite $\mathbf{BM}$-algebra (affirming the finite
   algebraic Smullyan problem, including the cardinality $\le 12$ observation noted in Appendix A);
   and proof via Birkhoff's variety theorem that the variety of $\mathbf{BM}$-algebras is not
   generated under direct products, subalgebras, and homomorphic images by finite
   $\mathbf{BM}$-algebras.
4. **Permutative effects, Curry's $\mathbf{BWI}$ combinator, and Turing-type problems (Section 5)**:
   Labelled binary right-hand-side trees and permutative effects for combinator reduction rules
   (verifying that $\mathbf{B}$, $\mathbf{M}$, $\mathbf{I}$, and $\mathbf{W}$ have no permutative
   effect whereas $\mathbf{C}$ and $\mathbf{S}$ do), Curry's fixed-point combinator
   $Y_{\mathbf{BWI}} = \mathbf{B}(\mathbf{W}\mathbf{I})(\mathbf{B}\mathbf{W}\mathbf{B})$ satisfying
   $Y_{\mathbf{BWI}} x =_w x (Y_{\mathbf{BWI}} x)$ while failing directional reduction
   $Y_{\mathbf{BWI}} x \to_w^* x (Y_{\mathbf{BWI}} x)$, Turing's combinator $\Theta = \theta\theta$
   in $\mathbf{BSWI}$, partially ordered $\mathbf{BWI}$-algebras, and equivalence between existence
   of a closed Turing-type fixed-point combinator in $\mathbf{BWI}$ and universal existence of
   $\Theta$-elements across partially ordered $\mathbf{BWI}$-algebras.

## Module Layout

| File | Paper Coverage | Description |
|:--- |:--- |:--- |
| `Papers/arxiv_2610_37108.lean` | Umbrella | Re-exports all modules of the formalization |
| `Papers/arxiv_2610_37108/Defs.lean` | Intro & Section 1 | Combinator element predicates, fragment algebra classes, homomorphisms, term calculi, and free quotients |
| `Papers/arxiv_2610_37108/TraceInvariant.lean` | Section 2.1 | Tail equivalence, shift operators, leftmost-innermost reduction, traces, $\mathcal{A}_{\mathbf{BMI}}$, and multiplicativity/invariance of $\mathrm{Tr}_x$ |
| `Papers/arxiv_2610_37108/InfiniteBMI.lean` | Intro & Section 2 | Trace separation, absence of periodic/$\mathbf{Y}$-elements in $\mathcal{T}_{\mathbf{BMI}}$ and $\mathcal{A}_{\mathbf{BMI}}$, cardinality $2^{\aleph_0}$, and Löwenheim–Skolem spectrum |
| `Papers/arxiv_2610_37108/FiniteBMI.lean` | Section 3 | Semigroup and band characterizations of finite $\mathbf{BI}$- and $\mathbf{BMI}$-algebras and existence of $\mathbf{Y}$-elements |
| `Papers/arxiv_2610_37108/LeftIdeals.lean` | Section 4.1–4.3 | Three-element non-semigroup $\mathbf{BM}$-algebra, left ideals $A_i, A_\infty$, eventual images, extensional congruence, and quotient $\mathcal{Q} = A_\infty / {\sim}$ |
| `Papers/arxiv_2610_37108/FiniteBM.lean` | Intro, Sec. 4.3–4.4, App. A | Fixed-point characterization of $L_a^\infty[A]$, Statman's combinator, stabilizers, and $\mathbf{Y}$-elements in finite $\mathbf{BM}$-algebras |
| `Papers/arxiv_2610_37108/VarietyBM.lean` | Section 4.4 | First-order variety of $\mathbf{BM}$-algebras and proof that it is not `HSP`-generated by finite $\mathbf{BM}$-algebras |
| `Papers/arxiv_2610_37108/OpenProblems.lean` | Section 5 | Permutative effects, Curry's $Y_{\mathbf{BWI}}$, Turing's $\Theta$ in $\mathbf{BSWI}$, and partially ordered $\mathbf{BWI}$-algebras |

## Selected Headline Declarations

| Paper Item | Lean Declaration(s) |
|:--- |:--- |
| Fact (no periodic-point combinator in $\mathbf{BMI}$) | `CombinatoryLogic.not_weakEq_iterMulLeft_of_isFreeOf`, `CombinatoryLogic.not_exists_closed_bmi_fpc` |
| Fact (trace separation) | `CombinatoryLogic.traceInv_mul_var_ne_iterMulLeft` |
| Theorem ($\mathcal{A}_{\mathbf{BMI}}$ has no $\mathbf{Y}$-element) | `CombinatoryLogic.ABMI.exists_mul_ne_iterMulLeft`, `CombinatoryLogic.ABMI.not_hasYElement`, `CombinatoryLogic.exists_infinite_bmiAlgebra_not_hasYElement` |
| Proposition ($|\mathcal{A}_{\mathbf{BMI}}| = 2^{\aleph_0}$) | `CombinatoryLogic.card_abmi` |
| Corollary ($\mathbf{Y}$-free $\mathbf{BMI}$-algebras of every infinite $\kappa$) | `CombinatoryLogic.exists_bmiAlgebra_card_eq_and_not_hasYElement` |
| Propositions (finite $\mathbf{BI}$-algebras $\leftrightarrow$ semigroups with $2$ left units) | `CombinatoryLogic.finite_biAlgebra_semigroup_and_leftUnits`, `CombinatoryLogic.biAlgebraOfSemigroupLeftUnits`, `CombinatoryLogic.isBElement_and_isIElement_iff_of_finite` |
| Theorems (finite $\mathbf{BMI}$-algebras $\leftrightarrow$ bands with $3$ left units) | `CombinatoryLogic.finite_bmiAlgebra_isBand_and_leftUnits`, `CombinatoryLogic.bmiAlgebraOfIdempotentSemigroupLeftUnits`, `CombinatoryLogic.isBElement_and_isMElement_and_isIElement_iff_of_finite` |
| Corollary (every finite $\mathbf{BMI}$-algebra has a $\mathbf{Y}$-element) | `CombinatoryLogic.hasYElement_of_finite_bmiAlgebra`, `CombinatoryLogic.no_finite_bmi_separating_invariant` |
| Proposition (non-idempotent, non-associative finite $\mathbf{BM}$-algebra) | `CombinatoryLogic.ThreeElemBMMagma`, `CombinatoryLogic.exists_finite_bmAlgebra_not_idempotent_not_assoc` |
| Theorem ($\mathcal{Q} = A_\infty / {\sim}$ is a $\mathbf{BI}$-algebra with $\beta = \mathrm{id}$) | `CombinatoryLogic.LimitQuot.instBIAlgebra`, `CombinatoryLogic.LimitQuot.betaMap_eq_id`, `CombinatoryLogic.LimitQuot.exists_isMElement` |
| Corollary ($L_a^\infty[A]$ equals fixed points of $L_a$ in finite $\mathbf{BM}$-algebras) | `CombinatoryLogic.eventualImage_eq_fixedPoints`, `CombinatoryLogic.mem_eventualImage_iff_mul_eq_self` |
| Theorems & Corollary (non-standard FPCs and $\mathbf{Y}$-elements in finite $\mathbf{BM}$-algebras) | `CombinatoryLogic.isNonStandardFPC_statmanCombinator`, `CombinatoryLogic.isStabilizer_interp_of_isNonStandardFPC`, `CombinatoryLogic.isYElement_interp_of_finite_bmAlgebra_of_isNonStandardFPC`, `CombinatoryLogic.hasYElement_of_finite_bmAlgebra` |
| Corollary (variety of $\mathbf{BM}$-algebras not generated by finite $\mathbf{BM}$-algebras) | `CombinatoryLogic.bmVariety_ne_classHSP_finiteBMClass`, `CombinatoryLogic.classHSP_finiteBMClass_ssubset_bmVariety`, `CombinatoryLogic.exists_bmAlgebra_not_isGeneratedByFiniteBM` |
| Section 5 ($Y_{\mathbf{BWI}}$ and ordered $\mathbf{BWI}$ Turing equivalence) | `CombinatoryLogic.curryBWIFPC_weakEq`, `CombinatoryLogic.not_curryBWIFPC_weakRed`, `CombinatoryLogic.turingBWIProblem_iff_algebraicTuringBWIProblem` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2610_37108'
```
