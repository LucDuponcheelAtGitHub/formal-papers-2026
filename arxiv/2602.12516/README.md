# Formalization of *Jacobi algebras and Jacobi Novikov-Poisson algebras* (`arXiv:2602.12516`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Jacobi algebras and Jacobi Novikov-Poisson algebras*
- **Author(s)**: Chengyang Lu, Yanyong Hong
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2602.12516 (`arXiv:2602.12516v1`, submitted 2026-02-13); arXiv math.RA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled definitions, remarks, lemmas, propositions, theorems, corollaries, and examples of `arXiv:2602.12516` (`Jacobi_algebras_and_Jacobi_Novikov_Poisson_algebras_Lu_Hong_Final_add.tex`, submitted 2026-02-13; text wrapped in `\delete{...}` is excluded by the TeX macro `\newcommand{\delete}[1]{}` and does not appear in the compiled document).

- **Namespace**: All declarations live inside `namespace Papers.arxiv_2602_12516` and are exported via `Papers/arxiv_2602_12516.lean`.
- **Canonical carriers**: Built directly on `CommRing`, `Algebra`, `Derivation`, `Polynomial`, `LaurentPolynomial`, `Algebra.TensorProduct`, `LinearMap.BilinForm`, `Module.Dual`, `LinearMap.IsJacobiBracket`, `LinearMap.jacobiConformalGauge`, `LinearMap.IsPoissonBracket`, `LinearMap.IsTransposedPoissonBracket`, `LinearMap.IsLieBracket`, `LeftNovikovAlgebra`/`RightNovikovAlgebra`, and `LinearMap.IsFrobeniusFunctional`.
- **Discrepancies documented in [Formalization Notes](#formalization-notes)**:
  1. **Proposition 2.11** (lines 861–946): on `A₄ = ℂ[s, t]/(s², st, t²)`, the 16 families `(J8)`–`(J23)` do not exhaust all 3-dimensional complex Jacobi Novikov-Poisson algebras; a compiling counterexample (`prop_3dim_counterexample`) and the complete repaired Jordan-normal-form classification (`classification_3dim_repaired`) are proved in `Classifications3D.lean`. Proposition 3.12 is unaffected because `A₄` admits no nondegenerate associative bilinear form (`not_exists_nondegenerate_assoc_alg3C4`).
  2. **Proposition 2.12** (lines 954–964): the statement omits the hypothesis that the base field `k` of characteristic `3` is algebraically closed; a compiling counterexample over `ZMod 3` (`prop_simple_char3_counterexample`) and the repaired classification under `[IsAlgClosed k] [CharP k 3]` (`classification_3dim_simple_char3`) are proved in `SimpleCharP.lean`.

## Module Map

| Module | Paper Sections & Results |
| :--- | :--- |
| `Papers/arxiv_2602_12516.lean` | Top-level umbrella re-exporting all submodules. |
| `Papers/arxiv_2602_12516/Defs.lean` | Core definitions (Defs 2.1, 2.3, 3.4, 3.6), canonical bridges to `LeftNovikovAlgebra`/`RightNovikovAlgebra`/`IsFrobeniusFunctional`, `(P, ξ)` decomposition (`isJacobiNovikovPoisson_iff_exists_derivation_and_shift`), Remarks 2.2 & 2.4, Proposition 2.5. |
| `Papers/arxiv_2602_12516/Affinization.lean` | Section 1 Theorem 1.1 (`isLieBracket_affBracket_iff`); Section 2.1 Theorem 2.6(1)–(2), Remark 2.7, Theorem 2.8 (`isBilinJacobiAlg_aff_iff`), Laurent right JNPA, Theorem 2.9 (`isJacobiBracket_tensorJacobiBracket`); Section 2.3 Propositions 2.14, 2.15, 2.18, 2.21, Corollary 2.16, Remark 2.19, Examples 2.17 & 2.20. |
| `Papers/arxiv_2602_12516/Classifications2D.lean` | Study's 2D complex commutative associative algebra classification (`exists_algEquiv_alg2A1_or_alg2A2`); Section 2.2 Proposition 2.10 (`classification_2dim`); Section 3.1 Proposition 3.11 (`classification_2dim_quadratic`). |
| `Papers/arxiv_2602_12516/Algebras3D.lean` | Study's (1890) classification of 3-dimensional complex unital commutative associative algebras (`Alg3C1`–`Alg3C4`, `exists_algEquiv_alg3`). |
| `Papers/arxiv_2602_12516/Classifications3D.lean` | Section 2.2 Proposition 2.11 families `(J1)`–`(J23)` (`circ3DJ1`–`circ3DJ23`), equivalence `circ3DJ3_equiv_circ3DJ4`, counterexample `prop_3dim_counterexample`, and complete repaired classification `classification_3dim_repaired`. |
| `Papers/arxiv_2602_12516/SimpleCharP.lean` | Section 2.2 Example 2.13 (`DividedPowerAlg`, `xuSimpleCirc`, `isJacobiNovikovPoisson_xuSimpleCirc`, `isSimpleBilin_xuSimpleCirc` in general prime characteristic `p > 2`); Proposition 2.12 model (`SimpleChar3Alg`, `xuSimpleCirc3`), counterexample over `ZMod 3` (`prop_simple_char3_counterexample`), and repaired classification under `[IsAlgClosed k] [CharP k 3]` (`classification_3dim_simple_char3`). |
| `Papers/arxiv_2602_12516/Frobenius.lean` | Section 3.1 Definitions 3.1, 3.3, 3.4, Proposition 3.2 (`IsJNPAModule.dual`), Remark 3.5, Proposition 3.7 (`isQuadraticJNPA_admissibleDeform_iff`), Example 3.8, Lemma 3.9 (`integralEquivInvariantSymmBilinForm`), Theorem 3.10 (`frobeniusJNPA_tfae`); Section 3.2 Theorem 3.13 (`isFrobeniusJacobiAlgebra_tensor`), Example 3.14. |
| `Papers/arxiv_2602_12516/Quadratic3D.lean` | Nonexistence of nondegenerate associative bilinear forms on `Alg3C4` (`not_exists_nondegenerate_assoc_alg3C4`, `not_isQuadraticJNPA_alg3C4`); Section 3.1 Proposition 3.12 (all 11 metric-matrix families and `classification_3dim_quadratic`). |

## Formalization Notes

All line references below refer to the compiled LaTeX source
`Jacobi_algebras_and_Jacobi_Novikov_Poisson_algebras_Lu_Hong_Final_add.tex` of
`arXiv:2602.12516` (submitted 2026-02-13).

### 1. Proposition 2.11 (`\label{3-dim-classi}`, lines 861–946): Incomplete Case List on `ℂ[s, t]/(s², st, t²)`

### Discrepancy

Proposition 2.11 states that every 3-dimensional complex Jacobi Novikov-Poisson algebra is isomorphic to one of the 23 families `(J1)`–`(J23)`. On the fourth 3-dimensional complex unital commutative associative algebra
$A_4 = \mathbb{C} e_1 \oplus \mathbb{C} e_2 \oplus \mathbb{C} e_3$ with $e_1 = 1$ and $e_2^2 = e_2 e_3 = e_3^2 = 0$ (`Alg3C4`), every Jacobi Novikov-Poisson product is determined by $1 \circ 1 = k_1 e_1 + u_2 e_2 + u_3 e_3$ and the $2 \times 2$ matrix $M$ of $L_{1, \circ}$ restricted to the maximal ideal $\mathfrak{m} = \operatorname{span}_{\mathbb{C}}\{e_2, e_3\}$. Under $\operatorname{Aut}_{\mathbb{C}}(A_4) \cong \mathrm{GL}_2(\mathbb{C})$, $M$ transforms by conjugation, so its eigenvalues (and scalar multiples of the identity) are isomorphism invariants.

In cases `(J8)`–`(J23)` of Proposition 2.11, one column of $M$ is always normalized to one of the four vectors $0, e_2, e_3, e_2 + e_3$. Consequently, any structure for which $M$ has no column in $\{0, e_2, e_3, e_2 + e_3\}$ in any basis of $\mathfrak{m}$ — in particular, any scalar operator $M = \lambda I_2$ with $\lambda \notin \{0, 1\}$ — does not appear up to isomorphism among `(J1)`–`(J23)`.

(In addition, on the first algebra $A_1 = \mathbb{C}[t]/(t^3)$, every member of family `(J3)` is isomorphic to a member of family `(J4)` via the algebra automorphism $e_2 \mapsto e_2 - e_3$, $e_3 \mapsto e_3$; see `circ3DJ3_equiv_circ3DJ4`.)

### Compiling Counterexample

In `Papers/arxiv_2602_12516/Classifications3D.lean`:

- `circ3DCounterexample` defines the product on `Alg3C4` with $1 \circ 1 = 0$, $1 \circ e_2 = 2 e_2$, and $1 \circ e_3 = 2 e_3$ (so $M = 2 I_2$).
- `isJacobiNovikovPoisson_circ3DCounterexample` proves that `(Alg3C4, ·, circ3DCounterexample)` is a 3-dimensional complex Jacobi Novikov-Poisson algebra.
- `not_equiv_paper_3dim_list` and `prop_3dim_counterexample` prove that for every $k_1, k_2, k_3 \in \mathbb{C}$, `(Alg3C4, ·, circ3DCounterexample)` is not isomorphic as a Jacobi Novikov-Poisson algebra to any of `(J1)`–`(J23)`.

### Repaired Statement

In `Papers/arxiv_2602_12516/Classifications3D.lean`:

- `circ3DC4Diag` and `circ3DC4Jordan` parameterize the complete Jordan normal forms of $M = L_{1, \circ}|_{\mathfrak{m}}$ together with the normalized shift $(u_2, u_3)$.
- `classification_3dim_on_C4` classifies all Jacobi Novikov-Poisson structures on `Alg3C4`, and `classification_3dim_repaired` gives the complete classification of all 3-dimensional complex Jacobi Novikov-Poisson algebras.

Note that Proposition 3.12 (classification of 3-dimensional complex quadratic Jacobi Novikov-Poisson algebras, lines 1539–1570) is unaffected by this omission on `Alg3C4`, because `Alg3C4` admits no nondegenerate associative bilinear form (`not_exists_nondegenerate_assoc_alg3C4` and `not_isQuadraticJNPA_alg3C4` in `Papers/arxiv_2602_12516/Quadratic3D.lean`).

---

### 2. Proposition 2.12 (lines 954–964): Missing Algebraic-Closure Hypothesis

### Discrepancy

Under the standing notation on line 357 ("Throughout this paper, let $\mathbf{k}$ be an arbitrary field, except where otherwise specified"), Proposition 2.12 states that any 3-dimensional Jacobi Novikov-Poisson algebra $(A, \cdot, \circ)$ over a field $\mathbf{k}$ with $\operatorname{char} \mathbf{k} = 3$ whose Novikov algebra $(A, \circ)$ is simple is isomorphic to the explicit 3-dimensional family with basis $\{y_{-1}, y_0, y_1\}$ where $y_1^2 = 0$.

The argument on line 950 invokes the classification of finite-dimensional simple Novikov algebras in prime characteristic from Xu (1996, *J. Algebra* 185, 905–934), which assumes that the base field $\mathbf{k}$ is algebraically closed. Without algebraic closure, Proposition 2.12 does not hold: a cubic field extension $K/\mathbf{k}$ with $a \circ b = a \cdot b$ yields a 3-dimensional Jacobi Novikov-Poisson algebra whose Novikov algebra is simple (as $K$ is a field), yet $K$ has no nonzero nilpotent elements and therefore cannot be isomorphic to the model algebra (in which $y_1 \neq 0$ satisfies $y_1 \cdot y_1 = 0$).

### Compiling Counterexample

In `Papers/arxiv_2602_12516/SimpleCharP.lean`:

- `Char3CubicFieldAlg` constructs the cubic field extension $\mathbb{F}_3[X]/(X^3 - X + 1)$ over `ZMod 3` (`irreducible_char3IrredCubic`) equipped with the Jacobi Novikov-Poisson product `a ∘ b = a * b`.
- `prop_simple_char3_counterexample` proves that `Char3CubicFieldAlg` has `Module.finrank (ZMod 3) Char3CubicFieldAlg = 3`, satisfies `IsJacobiNovikovPoisson` and `IsSimpleBilin`, and is not isomorphic to `SimpleChar3Alg (ZMod 3) k₁ k₂ k₃` with `xuSimpleCirc3 (ZMod 3) a b` for any `k₁ : (ZMod 3)ˣ` and `k₂, k₃, a, b : ZMod 3`.

### Repaired Statement

In `Papers/arxiv_2602_12516/SimpleCharP.lean`:

- `classification_3dim_simple_char3` proves the repaired classification of Proposition 2.12 under the additional hypothesis `[IsAlgClosed k]` (together with `[Field k] [CharP k 3]`): every 3-dimensional Jacobi Novikov-Poisson algebra over an algebraically closed field of characteristic `3` with simple Novikov structure is isomorphic to `(SimpleChar3Alg k k₁ k₂ k₃, xuSimpleCirc3 k a b)` for some `k₁ : kˣ` and `k₂, k₃, a, b : k`.
