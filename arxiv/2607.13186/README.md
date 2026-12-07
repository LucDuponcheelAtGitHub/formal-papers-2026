# Quantum Determinants in Polynomial Time (`arXiv:2607.13186v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Igor Pak and Daniel Soskin, *Quantum determinants in polynomial time*
(`arXiv:2607.13186v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with no external axioms or `sorry`s.

## Formalization Notes

The following discrepancies between the compiled LaTeX source of *Quantum determinants in
polynomial time* (`arXiv:2607.13186v1`, `main.tex`) and the
verified mathematical statements were encountered during formalization. Each entry includes a
compiling counterexample on genuine carriers under the paper's standing assumptions and the
corresponding amended theorem proved under standard Lean axioms.

### 1. Omitted $\mathbf{q}$ Subscript in Lemma 3.1 (`\label{lem:equal-columns}`, `main.tex:1488-1492`)

- **Compiled statement**: The first sentence states that $\mathrm{Cdet}(A) = 0$ for an RQ matrix
  $A \in \mathcal{B}_n$ with two equal columns (which holds verbatim). The second sentence states:
  *"More generally, let $A = (a_{ij}) \in \mathcal{B}_n^{\mathbf{q}}$ be a $\mathbf{q}$-RQ matrix
  with two equal columns. Then $\mathrm{Cdet}(A) = 0$."*
- **Note**: The conclusion omits the subscript $\mathbf{q}$; for a $\mathbf{q}$-RQ matrix
  with two equal columns and $q \notin \{0, 1\}$, the un-deformed Cayley determinant
  $\mathrm{Cdet}(A)$ is generally nonzero. (In the proof of Lemma 9.6 at `main.tex:3127-3130`, the
  paper applies Lemma 3.1 to $\mathrm{Cdet}_{\mathbf{q}}$ as intended.)
- **Counterexample**: `Papers.arxiv_2607_13186.exists_qrqMatrix_equal_cols_cdet_ne_zero` (and
  its rational specialization `exists_qrqMatrix_equal_cols_cdet_ne_zero_rat` over $\mathbb{Q}$ at
  $q = 2$) in `Papers/arxiv_2607_13186/QuantumMatrices.lean` constructs a $2 \times 2$ matrix
  $Q$ over `QRQAlgebra 𝕜 2 (constParam 2 q)` satisfying `IsQRQMatrix (constParam 2 q) Q` with two
  equal columns such that `cdetQ (constParam 2 q) Q = 0` while `cdet Q ≠ 0`.
- **Formalized statement**: `cdetQ_eq_zero_of_equal_cols` (and its biparameter generalization
  `cdetQ_eq_zero_of_biparam_equal_cols`) in `Papers/arxiv_2607_13186/QuantumMatrices.lean` proves
  $\mathrm{Cdet}_{\mathbf{q}}(A) = 0$ for every $\mathbf{q}$-RQ matrix with two equal columns and
  everywhere-nonzero $\mathbf{q}$.

### 2. Multiparameter Matrix Class of $Q$ in the Proof of Lemma 9.6 (`\label{l:type3-qij}`, `main.tex:3112-3115`)

- **Compiled proof step**: In the proof of Lemma 9.6, the matrix $Q = (Q_{cr})$ is formed from
  $A \in \mathcal{B}_n^{\mathbf{q}}$ by replacing column $1$ with column $k$ ($Q_{1r} = a_{kr}$,
  $Q_{cr} = a_{cr}$ for $2 \le c \le n$), and the proof asserts that *"the entries of $Q$ satisfy
  the same column and crossing relations (3.2) (`\eqref{eq:bq-RQ}`), so $Q \in
  \mathcal{B}_n^{\mathbf{q}}$ is again a $\mathbf{q}$-RQ matrix."*
- **Note**: When $k \ge 3$ and $1 < c < k$, moving column $k$ ahead of column $c$ reverses
  their column order, so the crossing relation between columns $1$ and $c$ of $Q$ carries column
  parameter $q_{ck}^{-1}$ rather than $q_{1c}$. Consequently, $Q$ does not in general satisfy the
  $\mathbf{q}$-RQ relations with the original parameter array $\mathbf{q}$.
- **Counterexample**: `Papers.arxiv_2607_13186.exists_qrqMatrix_replaceColZero_not_isQRQMatrix`
  in `Papers/arxiv_2607_13186/MooreValiant.lean` constructs the everywhere-nonzero parameter array
  $q_{12} = q_{13} = 1$, $q_{23} = 2$ over $\mathbb{Q}$ and proves that for $n = 3$ and $k = 3$
  (0-indexed `k₀ = 2`), `replaceColZero 2 (qrqGenMatrix ℚ 3 q)` does not satisfy `IsQRQMatrix q`.
- **Amended proof & theorem**: `isBiparamRQMatrix_replaceColZero` in
  `Papers/arxiv_2607_13186/Type3Reduction.lean` proves that $Q$ satisfies the biparameter relation
  `IsBiparamRQMatrix (replaceColZeroParam k₀ q) q Q`. Combining this with the biparameter
  Cayley–Moore equality (`mdetBiparam_eq_cdetQ_of_isBiparamRQMatrix` in `CayleyMoore.lean`), the
  biparameter equal-columns theorem (`cdetQ_eq_zero_of_biparam_equal_cols` in
  `QuantumMatrices.lean`), and `mdetBiparam_replaceColZeroParam_eq_mdetQ` (`Type3Reduction.lean`)
  establishes Lemma 9.6 verbatim (`sum_type3_bqWeight_eq_zero_of_isQRQMatrix` in
  `MooreValiant.lean`).

### 3. Algebra Symbol Typo in Lemma 7.4 (`\label{t:clow-cf-qij}`, `main.tex:2216-2221`)

- **Compiled statement**: States *"Let $A = (a_{ij}) \in \mathcal{A}_n^{\mathrm{cf}}$ be a
  $\mathbf{q}$-CF matrix. Then we have: $\mathrm{Mdet}_{\mathbf{q}}(A) =
  \mathrm{Vdet}_{\mathbf{q}}(A)$."*
- **Note**: The displayed membership symbol $\mathcal{A}_n^{\mathrm{cf}}$ denotes ordinary
  ($q = 1$) Cartier–Foata matrices rather than $\mathcal{A}_n^{\mathbf{q}}$ (as used in the prose
  *"be a $\mathbf{q}$-CF matrix"* and in the proof at `main.tex:2258`). For an ordinary CF matrix
  in $\mathcal{A}_n^{\mathrm{cf}}$, $\mathrm{Mdet}_{\mathbf{q}}(A) =
  \mathrm{Vdet}_{\mathbf{q}}(A)$ fails in general when $q \neq 1$.
- **Counterexample**: `Papers.arxiv_2607_13186.mdetQ_cfGenMatrix_ne_vdetQ_fin3` in
  `Papers/arxiv_2607_13186/MainTheorem.lean` proves that in `CFAlgebra ℚ 3` with
  `q = constParam 3 2`, `mdetQ q (cfGenMatrix ℚ 3) ≠ vdetQ q (cfGenMatrix ℚ 3)`.
- **Formalized statement**: `mdetQ_eq_vdetQ_of_isQCFMatrix` and `mdetQ_eq_vdetQ_qcfGenMatrix` in
  `Papers/arxiv_2607_13186/CartierFoata.lean` prove $\mathrm{Mdet}_{\mathbf{q}}(A) =
  \mathrm{Vdet}_{\mathbf{q}}(A)$ for every $\mathbf{q}$-CF matrix $A \in
  \mathcal{A}_n^{\mathbf{q}}$ (and `mdet_eq_vdet_cfGenMatrix` proves $\mathrm{Mdet}(A) =
  \mathrm{Vdet}(A)$ in $\mathcal{A}_n^{\mathrm{cf}}$).

### 4. Free-Algebra Separation Threshold in Subsection 4.1 (`\label{ss:outline-det}`, `main.tex:1759-1763`)

- **Compiled remark**: States that $\mathrm{Cdet}(A) = \mathrm{Mdet}(A)$ and
  $\mathrm{Mdet}(A) = \mathrm{Vdet}(A)$ fail in the free associative algebra $\mathcal{F}_n$ for
  $n \ge 2$.
- **Note**: At $n = 2$, every clow has length at most $2$ and distinct vertices, and
  $\mathcal{C}_2 = \mathcal{S}_2 = \{(1)(2), (1\ 2)\}$, so both equalities hold identically in
  $\mathcal{F}_2$ (and over every ring with no commutation relations). Separation starts at
  $n = 3$.
- **Counterexample**: `Papers.arxiv_2607_13186.cdet_eq_mdet_fin2` and `mdet_eq_vdet_fin2` in
  `Papers/arxiv_2607_13186/MainTheorem.lean` prove $\mathrm{Cdet}(M) = \mathrm{Mdet}(M) =
  \mathrm{Vdet}(M)$ for every $2 \times 2$ matrix $M$ over any ring.
- **Amended threshold**: `cdet_freeGenMatrix_ne_mdet_fin3` and
  `mdet_freeGenMatrix_ne_vdet_fin3` in `Papers/arxiv_2607_13186/MainTheorem.lean` establish both
  strict separations in $\mathcal{F}_3$.

## Source & Attribution

- **Title**: *Quantum determinants in polynomial time*
- **Author(s)**: Igor Pak, Daniel Soskin
- **Copyright**: Copyright © 2026 Igor Pak, Daniel Soskin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.13186 (`arXiv:2607.13186v1`); arXiv math.QA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

Every theorem, lemma, corollary, and definition in the compiled source (`arXiv:2607.13186v1`) is
formalized under standard Lean axioms on canonical shared carriers:

- **Algebraic branching programs**: `Computability.AlgebraicBranchingProgram` in
  `PaperLib.Computability.Circuit.AlgebraicBranchingProgram` models layered homogeneous
  algebraic branching programs evaluated in arbitrary (not necessarily commutative) associative
  unital algebras and universally in `FreeAlgebra`.
- **Quantum matrix classes & universal algebras**: Cartier–Foata (CF, $q$-CF, $\mathbf{q}$-CF),
  right-quantum (RQ, ARQ, $q$-RQ, $\mathbf{q}$-RQ), and biparameter $(\mathbf{p}, \mathbf{q})$-RQ
  matrices over arbitrary rings and field algebras, together with their universal `RingQuot`
  quotient algebras and two-sided ideals.
- **Determinantal and permanental equalities (Theorem 4.1)**:
  - $\mathrm{Cdet}_{\mathbf{q}}(M) = \mathrm{Mdet}_{\mathbf{q}}(M) =
    \mathrm{Vdet}_{\mathbf{q}}(M)$ for every $\mathbf{q}$-RQ matrix $M$ over any algebra over a
    field $\mathbb{k}$ with everywhere-nonzero parameters $\mathbf{q}$
    (`determinantal_equality_of_isQRQMatrix`, `determinantal_equality_qrqGenMatrix`).
  - $\mathrm{Cdet}(M) = \mathrm{Mdet}(M) = \mathrm{Vdet}(M)$ for every RQ matrix $M$ over an
    arbitrary ring (`determinantal_equality_of_isRQMatrix`, `determinantal_equality_rqGenMatrix`).
  - $\mathrm{Cper}(M) = \mathrm{Mper}(M) = \mathrm{Vper}(M)$ for every ARQ matrix $M$ over an
    arbitrary ring (`permanental_equality_of_isARQMatrix`, `permanental_equality_arqGenMatrix`).
- **Cubic-size ABP algorithm (Main Theorem 1.1 & Lemma 4.4)**:
  - An explicit homogeneous degree-$n$ algebraic branching program `valiantABP 𝕜 n q` of size at
    most $n^3 + 1$ (at most $2n^3$ for $n \ge 1$ and at most $n^3$ for $n \ge 2$) universally
    computes $\mathrm{Vdet}_{\mathbf{q}}$ in the free associative algebra `FreeMatrixAlg 𝕜 n`
    (`valiantABP_computes`, `exists_abp_vdetQ`), and hence computes $\mathrm{Cdet}_{\mathbf{q}}$
    for all $\mathbf{q}$-RQ matrices (`main_theorem`), $\mathrm{Cdet}$ for all RQ matrices
    (`main_theorem_rq`), and $\mathrm{Cper}$ for all ARQ matrices (`main_theorem_arq`).
- **Intended-domain witnesses & separations**: concrete non-commuting $2 \times 2$ rational matrix
  representations inhabit `IsRQMatrix` (strictly outside `IsCFMatrix`), `IsQRQMatrix`, and
  `IsARQMatrix` with nonzero determinants/permanents (`exists_noncomm_rqMatrix_fin2`,
  `exists_noncomm_qrqMatrix_fin2`, `exists_noncomm_arqMatrix_fin2`), alongside free-algebra
  separation witnesses at $n = 3$ (`cdet_freeGenMatrix_ne_mdet_fin3`,
  `mdet_freeGenMatrix_ne_vdet_fin3`).

Four minor statement/proof discrepancies found in `arXiv:2607.13186v1` are documented with
compiling counterexamples and repairs in `## Formalization Notes`.

## Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2607_13186` and are exported
by `Papers/arxiv_2607_13186.lean`.

| Module | Contents | Source Correspondence (`arXiv:2607.13186v1`) |
|:--- |:--- |:--- |
| `PaperLib/Computability/Circuit/AlgebraicBranchingProgram.lean` | Reusable layered homogeneous ABPs, noncommutative algebra evaluation, and dynamic programming evaluation | Background ABP model |
| `Papers/arxiv_2607_13186/QuantumMatrices.lean` | Multiparameter $\mathbf{q}$-arrays, word inversion products, CF/RQ/ARQ/biparameter predicates, universal `RingQuot` algebras, Cayley determinants/permanents, equal-columns vanishing | §3.1–§3.3, Lemma 3.1 |
| `Papers/arxiv_2607_13186/Clows.lean` | Clows, clow sequences, canonical cycle decompositions `permEquivCycleDecomp`, word-inversion difference identity, order-embedding functoriality | §3.4, §3.6, Lemma 3.2, Remark 8.13 |
| `Papers/arxiv_2607_13186/ClowInvolution.lean` | Right-to-left first-repeat involution `mvInvolution`, distinct-row adjacent arc swaps, orbit classification into types `1`, `2`, `3`, unique-repeat characterization of type `3` | §7.2, §8.3, Definitions 8.7, 8.9, 8.11, Remark 8.17 |
| `Papers/arxiv_2607_13186/Factorization.lean` | Clow and clow-sequence $\mathbf{q}$-weights, single-clow formula, Factorization Lemma, Moore and Valiant determinants/permanents | §3.5, §3.7, §3.8, Lemmas 5.1–5.2 |
| `Papers/arxiv_2607_13186/DynamicProgramming.lean` | Partial clow sequences, partial $\mathbf{q}$-weights, cubic-size `valiantABP`, vertex-value invariant, free-algebra evaluation | Lemma 4.4, §6 |
| `Papers/arxiv_2607_13186/CartierFoata.lean` | Adjacent-interchange invariance, cycle-decomposition weight identity, Cayley–Moore–Valiant equalities for $\mathbf{q}$-CF and CF matrices | §7, Lemmas 7.1–7.2, Corollary 7.3, Lemma 7.4 |
| `Papers/arxiv_2607_13186/CayleyMoore.lean` | Balanced sequences, Konvalinka–Pak bijection $\Psi$, partner involution, biparameter/$\mathbf{q}$-RQ/RQ/ARQ Cayley–Moore equalities | §8.1, §9.1, Lemma 8.1, Theorem 9.1 (= Lemma 4.2) |
| `Papers/arxiv_2607_13186/Type3Reduction.lean` | Unified fiberwise defected-family decomposition, column-zero replacement matrix/parameters, compression bijection, exact weight factorization across all three defected types | §8.4, §9.2 |
| `Papers/arxiv_2607_13186/MooreValiant.lean` | ARQ equal-columns vanishing, vanishing of types `1`, `2`, `3`, and Moore–Valiant equalities for $\mathbf{q}$-RQ, RQ, and ARQ matrices | §8.2, §8.4, §9.2, Lemma 8.4, Lemmas 8.15, 8.16, 8.18, Theorem 9.2 (= Lemma 4.3), Lemmas 9.3, 9.5, 9.6 |
| `Papers/arxiv_2607_13186/MainTheorem.lean` | Determinantal/permanental equality, Main Theorem ABP bounds, non-commuting $2 \times 2$ witnesses, free-algebra and CF separations | Theorem 1.1, Remark 1.2, Theorem 4.1 |
| `Papers/arxiv_2607_13186.lean` | Paper export module re-exporting all modules above | All sections |

## Building

```bash
lake build
```
