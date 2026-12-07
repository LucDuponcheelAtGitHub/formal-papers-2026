# Formalization of `arXiv:2605.27214`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Sebastian Caballero and Diego Villamizar,
*"On the cycle structure of the symmetric tensor power of permutations"* (`arXiv:2605.27214v1`),
with all declarations placed inside `namespace Papers.arxiv_2605_27214` and proved strictly
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All compiled definitions, propositions, lemmas, theorems, corollaries, remarks, tables, and
examples in `main.tex` are formalized on canonical shared carriers
(`Sym α k`, `Matrix α α ℂ`, `Matrix α α ℝ`, `Equiv.Perm α`, `Equiv.Perm.fullCycleType`,
`MvPolynomial.hsymm`, `ArithmeticFunction.moebius`, `MvPowerSeries (Fin 2) ℚ`), including
first-principles proofs of the two cited propositions of Astaiza et al. (2026). Minor statement
and intermediate-equation discrepancies in the source preprint are repaired and accompanied by
compiling counterexamples in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2605_27214/Errata.lean).

## Formalization Notes

The notes below record minor statement and intermediate-equation discrepancies observed in the
compiled LaTeX source `main.tex` of Sebastian Caballero and
Diego Villamizar, *"On the cycle structure of the symmetric tensor power of permutations"*
(`arXiv:2605.27214v1`), together with the compiling counterexamples in
[`Papers/arxiv_2605_27214/Errata.lean`](Papers/arxiv_2605_27214/Errata.lean) and exact repairs across the formalization.

---

### 1. Eigenvalue index upper bound (`main.tex:231, 235`, Lemma 2.2)

- **Compiled statement**: Lemma 2.2 writes that an $\ell$-cycle
  contributes once to the multiplicity of $\exp(2\pi i k / \ell)$ for $0 \le k < \ell - 1$ (and
  repeats $0 \le k < \ell - 1$ in the proof on `main.tex:235`).
- **Note**: The strict inequality $k < \ell - 1$ omits $k = \ell - 1$. In particular, for
  a transposition ($\ell = 2$), the eigenvalue $-1 = \exp(2\pi i \cdot 1 / 2)$ is excluded by
  $0 \le k < 1$, contradicting the eigenvector-count argument on `main.tex:243`, the multiplicity
  remark on `main.tex:246`, and Example 3 on `main.tex:248` (which uses
  $k \in \{0, 1, 2, 3\}$ for $\ell = 4$ and $k \in \{0, \dots, 5\}$ for $\ell = 6$).
- **Counterexample**: [`Papers.arxiv_2605_27214.erratum_eigenvalues_strict_bound_fin_two`](Papers/arxiv_2605_27214/Errata.lean)
  proves that for $\sigma = (0\,1) \in \mathfrak{S}_2$, $-1$ has multiplicity $1$ in
  `(σ.permMatrix ℂ).charpoly.roots`, while no $k < 2 - 1$ satisfies `cycleRootOfUnity 2 k = -1`.
- **Formalization**: [`Papers.arxiv_2605_27214.roots_charpoly_permMatrix_complex`](Papers/arxiv_2605_27214/EigenvaluesTrace.lean)
  and [`Papers.arxiv_2605_27214.count_roots_charpoly_permMatrix_complex`](Papers/arxiv_2605_27214/EigenvaluesTrace.lean)
  use the full range $0 \le k < \ell$ (`Multiset.range ℓ`). (Note also on `main.tex:248` that
  the intermediate display $e^{2\pi k/4}$ omits $i$, while the simplified list immediately
  following gives $e^{\pi i/2}$ and $e^{3\pi i/2}$; `example_roots_charpoly_permMatrix_fin10`
  uses $e^{2\pi i k / 4}$.)

---

### 2. Two-cycle count of a transposition at $n = 2$ (`main.tex:283–288`, Corollary 3.1)

- **Compiled statement**: For $1 \le a < b \le n$, Corollary 3.1 writes
  $$C_2((ab)^{\odot k}) = \frac{1}{2}\left(\binom{n+k-1}{n-1} - \sum_{\ell=0}^{\lfloor k/2 \rfloor} \binom{k - 2\ell + n - 3}{n - 3}\right).$$
- **Note**: When $n = 2$ ($a = 1 < b = 2 \le 2$), the lower binomial index is $n - 3 = -1$.
  At $k = 2$, the actual $2$-cycle count of $(0\,1)^{\odot 2}$ on $\mathcal{C}_{2,2}$ is $1$,
  whereas the printed right-hand side yields $3/2 \ne 1$ under the standard negative-index
  convention $\binom{m}{-1} = 0$ and yields $1/2 \ne 1$ under truncated natural-number
  subtraction $2 - 3 = 0$. (Note also on `main.tex:282, 284` that $(ab)^{\odot k}$ acts on
  $\binom{n+k-1}{k}$ compositions rather than $\mathfrak{S}_n$, and in the proof of Theorem 3.1
  on `main.tex:268`, writing the lower index as $(n - 2r) - 1$ assumes $2r < n$, whereas the
  theorem statement's lower index $k - 2\ell$ holds for all $2r \le n$.)
- **Counterexample**: [`Papers.arxiv_2605_27214.erratum_cor_three_two_counterexample_fin_two`](Papers/arxiv_2605_27214/Errata.lean)
  verifies $C_2((0\,1)^{\odot 2}) = 1$ in $\mathfrak{S}_{\mathcal{C}_{2,2}}$ and proves both
  $3/2 \ne 1$ and $1/2 \ne 1$.
- **Formalization**: [`Papers.arxiv_2605_27214.cycleCount_permSymTensorPower_swap_two`](Papers/arxiv_2605_27214/FixedPoints.lean)
  proves the sharp formula with lower index $k - 2\ell$ for all $2 \le n$, and
  [`Papers.arxiv_2605_27214.cycleCount_permSymTensorPower_swap_two_of_three_le`](Papers/arxiv_2605_27214/FixedPoints.lean)
  establishes the printed lower-index $n - 3$ formula under the needed hypothesis $3 \le n$.

---

### 3. Intermediate divisor identities when $s \nmid \ell$ (`main.tex:393, 400`, Proof of Theorem 4.1)

- **Compiled statements**: Equation (7) (`main.tex:393`) writes
  $$\sum_{e \mid s} e \cdot C^{(\ell,e)}_{\ell,k} = \left[s \mid \ell \text{ and } \frac{\ell}{s} \mid k\right]\binom{s + \frac{k}{\ell/s} - 1}{s - 1},$$
  and Equation (8) (`main.tex:400`) applies Möbius inversion to obtain
  $$s \cdot C^{(\ell,s)}_{\ell,k} = \sum_{e \mid s} \mu(e) \left[\frac{s}{e} \mid \ell \text{ and } \frac{\ell}{s/e} \mid k\right]\binom{\frac{s}{e} + \frac{k}{\ell/(s/e)} - 1}{\frac{s}{e} - 1}.$$
- **Note**: Neither identity holds in general when $s \nmid \ell$, because $\sigma^s$
  breaks the $\ell$-cycle into $\gcd(\ell, s)$ cycles rather than $s$ cycles. Taking $\ell = 6$,
  $s = 4$, $k = 3$ (which satisfies $1 \le s \le \ell$, $1 < \ell$, $k > 1$), the left-hand side
  of Equation (7) equals $2$ (from $C^{(6,2)}_{6,3} = 1$) while its right-hand side is $0$;
  the left-hand side of Equation (8) equals $4 \cdot C^{(6,4)}_{6,3} = 0$ while its
  right-hand side equals $-2$ (from $e = 2$, $4/2 = 2 \mid 6$, $6/2 = 3 \mid 3$). Note that the
  final recursion in Theorem 4.1 (`main.tex:367–373`) remains valid as stated
  because it multiplies by $[s \mid \ell \text{ and } \frac{\ell}{s} \mid k]$.
- **Counterexamples**: [`Papers.arxiv_2605_27214.erratum_eq_divBin_counterexample`](Papers/arxiv_2605_27214/Errata.lean)
  and [`Papers.arxiv_2605_27214.erratum_eq_inverse_counterexample`](Papers/arxiv_2605_27214/Errata.lean).
- **Formalization**: [`Papers.arxiv_2605_27214.sum_divisors_mul_initialCycleCount_diag`](Papers/arxiv_2605_27214/CycleStructure.lean)
  proves the general identity using $\gcd(\ell, s)$ in place of $s$, and
  [`Papers.arxiv_2605_27214.initialCycleCount_diag_moebius_of_dvd`](Papers/arxiv_2605_27214/CycleStructure.lean) proves
  Equation (8) under the needed hypothesis $s \mid \ell$.

---

### 4. Boundary generating series $\mathcal{A}_{s,\ell}$ and $\mathcal{B}_{s,\ell}$ (`main.tex:434–440`, Corollary 4.1)

- **Compiled statements**: In Corollary 4.1 (`main.tex:438–439`), the boundary series are printed as
  $$\mathcal{A}_{s,\ell}(x, y) = [s = \ell]x^\ell y + \frac{[s \mid \ell]}{s}x^\ell \sum_{e \mid s} \mu(s/e) \left(\frac{1}{(1 - y^{\frac{e\ell}{s}})^e} - \sum_{r=0}^{\lceil 2e/\ell\rceil - 1}\binom{e+r-1}{e-1}y^{re\ell/s}\right),$$
  $$\mathcal{B}_{s,\ell}(x, y) = [s = \ell]x^\ell y + [s = 1]\frac{x^{\ell+1}y}{(1 - x)^2}.$$
- **Discrepancies**:
  1. In $\mathcal{A}_{s,\ell}(x,y)$, the exponents $e\ell/s$ and $re\ell/s$ invert the divisor
     ratio; the true period exponent is $\ell/e$ and $r(\ell/e)$. For $s = \ell = 2$, the actual
     series has $x^2 y$-coefficient $C^{(2,2)}_{2,1} = 1$, whereas the printed expression has
     $x^2 y$-coefficient $1/2$.
  2. In $\mathcal{B}_{s,\ell}(x,y)$, the term $[s = \ell]x^\ell y$ omits the factor $(1 - x)^{-1}$
     coming from $C^{(\ell,\ell)}_{n,1} = 1$ for all $n \ge \ell$. For $s = \ell = 2$, the actual
     series has $x^3 y$-coefficient $C^{(2,2)}_{3,1} = 1$, whereas the printed expression has
     $x^3 y$-coefficient $0$.
  3. Because Equation (9) (`main.tex:434`) multiplies $\mathcal{B}_{s,\ell}(x,y)$ by
     $(1 - x)$, the error in $\mathcal{B}_{s,\ell}$ still leaves an $x^2 y$-coefficient mismatch
     of $1/2 \ne 1$ when substituting the printed $\mathcal{A}_{2,2}$ and $\mathcal{B}_{2,2}$ into
     Equation (9) (which also writes $\mathcal{A}_s(x,y)$ for $\mathcal{A}_{s,\ell}(x,y)$).
- **Counterexamples**: [`Papers.arxiv_2605_27214.erratum_boundaryK_counterexample`](Papers/arxiv_2605_27214/Errata.lean),
  [`Papers.arxiv_2605_27214.erratum_boundaryN_counterexample`](Papers/arxiv_2605_27214/Errata.lean), and
  [`Papers.arxiv_2605_27214.erratum_genFunc_printed_rhs_counterexample`](Papers/arxiv_2605_27214/Errata.lean).
- **Formalization**: [`Papers.arxiv_2605_27214.cycleCountBoundaryK_eq_closedForm`](Papers/arxiv_2605_27214/CycleStructure.lean),
  [`Papers.arxiv_2605_27214.cycleCountBoundaryN_eq_closedForm`](Papers/arxiv_2605_27214/CycleStructure.lean), and
  [`Papers.arxiv_2605_27214.cycleCountGenSeries_eq_closedForm`](Papers/arxiv_2605_27214/CycleStructure.lean) establish
  all three bivariate power-series identities in `MvPowerSeries (Fin 2) ℚ` with the repaired
  exponents $\ell/e$, $r(\ell/e)$ and factor $(1 - x)^{-1}$. The closed-form coefficient formula
  Equation (10) (`main.tex:445`) holds verbatim as printed
  ([`Papers.arxiv_2605_27214.initialCycleCount_eq_exactForm`](Papers/arxiv_2605_27214/CycleStructure.lean)).

## Source & Attribution

- **Title**: *On the cycle structure of the symmetric tensor power of permutations*
- **Author(s)**: Sebastian Caballero, Diego Villamizar
- **Copyright**: Copyright © 2026 Sebastian Caballero, Diego Villamizar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.27214 (`arXiv:2605.27214v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2605_27214.lean`](Papers/arxiv_2605_27214/): top-level umbrella module exporting
  all paper submodules.
- [`Compositions.lean`](Papers/arxiv_2605_27214/Compositions.lean): weak compositions $\mathcal{C}_{n,k}$ as `Sym α k`
  and monotone tuples `monotoneTupleEquiv`, multiplicity vectors `multiplicityVec`, stars-and-bars
  counts, permutation orbits `orbitFinset` with multinomial cardinality
  `card_orbitFinset_eq_multinomial`, and the Astaiza total order `astaizaFinEquiv`.
- [`SymTensorPower.lean`](Papers/arxiv_2605_27214/SymTensorPower.lean): normalized matrix symmetric tensor power
  `matrixSymTensorPower` ($A^{\odot k}$, Eq. (1)), monomial-basis conjugation
  `matrixSymScaleDiag`, graph adjacency symmetric powers, permutation power `permSymTensorPower`
  (Def. 2.1, Prop. 2.1), order preservation `orderOf_permSymTensorPower` (Thm. 2.1), cycle counts
  `cycleCount`/`fixCount`, canonical $\ell$-cycles `initialCycle`, and $\mathcal{C}_{3,2}$ /
  $\mathfrak{S}_3$ table benchmarks.
- [`EigenvaluesTrace.lean`](Papers/arxiv_2605_27214/EigenvaluesTrace.lean): Section 1 concrete examples, complete
  homogeneous symmetric polynomials `MvPolynomial.hsymm` and their deletion recursion (Def. 2.2,
  Lemma 2.1), the trace identity `trace_matrixSymTensorPower_eq_hsymm_roots_charpoly` (Prop. 2.2
  via Schur triangularization), permutation matrix eigenvalues/eigenvectors (Lemma 2.2),
  roots-of-unity `hsymm` vanishing, and the $\mathfrak{S}_{10}$ eigenvalue-multiplicity example
  (Ex. 3).
- [`FixedPoints.lean`](Papers/arxiv_2605_27214/FixedPoints.lean): Section 3 fixed-point counts, involution formula
  `fixCount_permSymTensorPower_of_involution` (Thm. 3.1), transposition specializations and
  two-cycle counts (Rem. 1, Cor. 3.1), single-cycle recursion `cycleFixCount_rec` (Thm. 3.2,
  Ex. 4), and general cycle-type formula `fixCount_permSymTensorPower_eq_sum_cycleType` (Thm. 3.3).
- [`CycleStructure.lean`](Papers/arxiv_2605_27214/CycleStructure.lean): Section 4 $s$-cycle counts `initialCycleCount`
  ($C^{(\ell,s)}_{n,k}$), general $\gcd(\ell,s)$ divisor identity, Möbius inversion, five-branch
  recursion `initialCycleCount_rec` (Thm. 4.1), 54-entry Table 3 verification, exact closed form
  `initialCycleCount_eq_exactForm` (Eq. (10)), and bivariate formal power series identities in
  `MvPowerSeries (Fin 2) ℚ` (Cor. 4.1, Eq. (9)).
- [`Errata.lean`](Papers/arxiv_2605_27214/Errata.lean): compiling counterexamples on genuine canonical carriers for the
  statement and intermediate-equation discrepancies recorded in `## Formalization Notes`.
- `## Formalization Notes`: formalization notes and exact repairs for compiled source
  discrepancies.

## Verification

Built and checked on a frozen commit using:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2605_27214`
- `lake exe axioms --module Papers.arxiv_2605_27214`
