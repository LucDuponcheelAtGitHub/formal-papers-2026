# Vector Invariance and Structural Closure of Julia-Type Iterations in Clifford Algebra

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, proved under standard Lean axioms `propext`,
`Classical.choice`, `Quot.sound`) of Orgest Zaka's preprint *Vector Invariance and Structural
Closure of Julia-Type Iterations in Clifford Algebra* (`arXiv:2605.20252v1`).

## Source & Attribution

- **Title**: *Vector Invariance and Structural Closure of Julia-Type Iterations in Clifford Algebra*
- **Author(s)**: Orgest Zaka
- **Copyright**: Copyright © 2026 Orgest Zaka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.20252 (`arXiv:2605.20252v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All formalizable definitions, propositions, lemmas, the main theorem, and the dynamical
corollary from the compiled manuscript
`Zaka_Paper_15_May_2026..tex` (lines 1–1633, ending at
`\end{document}`) are formalized unconditionally under standard Lean axioms on canonical real
inner-product spaces and Euclidean Clifford algebras:

- **Canonical Euclidean Clifford carrier**: Any real inner-product space $V$ carries the positive-definite quadratic form `QuadraticForm.ofRealInner V` ($x \mapsto \langle x, x\rangle = \|x\|^2$), with Clifford algebra `CliffordAlgebra (QuadraticForm.ofRealInner V)`, vector embedding $\iota_Q \colon V \to \mathrm{Cl}(V, Q)$, and linear vector retraction `CliffordAlgebra.ιInv Q`.
- **Clifford Julia operator and orbits**: For a unit vector $n \in V$ ($\|n\| = 1$, equivalently $\iota_Q(n)^2 = 1$), shift $c \in V$, and integer exponent $p \ge 2$, the Clifford-algebra expression
  $$\mathrm{cliffordJuliaCl}(n, c, p, x) = (\iota_Q(x)\iota_Q(n))^p \iota_Q(n) + \iota_Q(c)$$
  always lands in the grade-1 vector subspace $\mathrm{range}(\iota_Q)$, defining a well-posed vector map `cliffordJulia n c p : V → V` and confining the entire discrete orbit `cliffordJuliaOrbit n c p x₀` to $V$.
- **Explicit low-dimensional cases (`ℝ²` and `ℝ³`)**: Verifies the explicit $p = 2$ coordinate expansions (reproducing complex squaring in $\mathbb{R}^2$ and trivector antisymmetry cancellation in $\mathbb{R}^3$) as well as full vector invariance for all $p \ge 2$ (Propositions 1 and 2).
- **General grade-reduction mechanism and arbitrary-dimension closure**: Establishes the bivector-vector grade reduction $(x \wedge_Q n)\iota_Q(n) = \iota_Q(x - \langle x, n\rangle n)$ (Lemma 1), structural closure in $\mathbb{R}^n$ for all $p \ge 1$ along an orthonormal basis vector (Proposition 3), scalar-plus-bivector grade splitting of $\iota_Q(x)\iota_Q(n)$ (Lemma 2), vector invariance in arbitrary real inner-product spaces for all $p \ge 2$ (Theorem 1), and global well-definedness of the discrete Clifford Julia dynamical system (Corollary 1).

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations (`Papers.arxiv_2605_20252.*`) |
|:--- |:--- |:--- |
| §1–§3 Operator & Orbit Definitions | `Papers/arxiv_2605_20252/Defs.lean` | `cliffordJuliaCl`, `cliffordJulia`, `ι_cliffordJulia`, `cliffordJuliaOrbit`, `cliffordJuliaClOrbit`, `ι_cliffordJuliaOrbit` |
| §2 Proposition 1 & $\mathbb{R}^2$ ($p=2$) Coordinates | `Papers/arxiv_2605_20252/LowDim.lean` | `cliffordJulia_sq_coord_real2`, `cliffordJulia_sq_real2`, `proposition1_vectorInvariance_real2` |
| §2 Proposition 2 & $\mathbb{R}^3$ ($p=2$) Coordinates | `Papers/arxiv_2605_20252/LowDim.lean` | `cliffordJulia_trivector_cancel_real3`, `cliffordJulia_sq_coord_real3`, `cliffordJulia_sq_real3`, `proposition2_vectorInvariance_real3` |
| §3 Lemma 1 (Grade Reduction Mechanism) | `Papers/arxiv_2605_20252/General.lean` | `lemma1_grade_reduction` |
| §3 Proposition 3 (Structural Closure in $\mathbb{R}^n$) | `Papers/arxiv_2605_20252/General.lean` | `proposition3_sq_coord_realN`, `proposition3_structural_closure` |
| §3 Lemma 2 (Grade Structure) | `Papers/arxiv_2605_20252/General.lean` | `lemma2_grade_structure` |
| §3 Theorem 1 (`\label{my-Thm}`, Main Invariance) | `Papers/arxiv_2605_20252/General.lean` | `theorem1_vector_invariance` |
| §3 Corollary 1 (Well-Defined Dynamics) | `Papers/arxiv_2605_20252/General.lean` | `corollary1_wellDefined_dynamics` |
| Intended-Domain & Sharpness Witnesses | `Papers/arxiv_2605_20252/General.lean` | `intended_domain_witness_real3`, `sharpness_nonunit_grade_reduction` |
| Umbrella Export | `Papers/arxiv_2605_20252.lean` | Re-exports `Defs`, `LowDim`, and `General` |

Reusable inner-product Clifford algebra infrastructure developed alongside this formalization lives
in `PaperLib/LinearAlgebra/CliffordAlgebra/InnerProduct.lean` (exported by
`PaperLib/LinearAlgebra/CliffordAlgebra.lean`).

## Verification

- Target build: `lake build`
- Linter: `lake exe runLinter --no-build`
- Module system: `lake exe module-system 'Papers.arxiv_2605_20252'`
- Axiom audit: `lake exe axioms --module 'Papers.arxiv_2605_20252'` (`propext`, `Classical.choice`, `Quot.sound`)
