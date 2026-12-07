# Degenerate Generalized Stirling Operators of the First Kind Arising from Generalized Heisenberg Algebra

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Degenerate generalized Stirling operators of the first kind arising from generalized Heisenberg algebra* by Taekyun Kim and Dae San Kim (`arXiv:2606.09015v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Compiled source checked: `TK_Kim_151.tex` (`arXiv:2606.09015v1`, submitted 2026-06-08). In `TK_Kim_151.tex`, the source `\label` keys begin at `0` (line 95) and include `19-1` (line 258), so the compiled LaTeX equation counter runs from `Eq. (1)` through `Eq. (32)` (with source labels `0` through `30`). Citations below use the compiled TeX equation numbers together with `TK_Kim_151.tex` line spans.

### 1. Theorem 3.4 (`TK_Kim_151.tex`, lines 345--350)

#### Source Statement

Theorem 3.4 (`TK_Kim_151.tex`, line 348, in `arXiv:2606.09015v1`) prints:
$$[m]_{f,n}(\alpha_0) = \sum_{k=0}^{m} S_{f,\lambda}(n, k, H) \Big([m]_f(\alpha_0)\Big)_{n,\lambda}.$$

#### Note

Comparing line 348 with the two preceding equations in its derivation—compiled Eq. `(28)` (source label `26`, `TK_Kim_151.tex`, line 320),
$$(a^\dagger)^n a^n |m\rangle = \sum_{k=0}^{n} S_{f,\lambda}(n, k, H) \Big([m]_f(\alpha_0)\Big)_{k,\lambda} |m\rangle,$$
and compiled Eq. `(29)` (source label `27`, `TK_Kim_151.tex`, line 334),
$$(a^\dagger)^n a^n |m\rangle = [m]_{f,n}(\alpha_0) |m\rangle$$
—the displayed equation in Theorem 3.4 contains three typographical discrepancies:

1. **Upper summation limit**: printed as $m$ instead of $n$.
2. **Degenerate falling factorial subscript**: printed as $n, \lambda$ instead of $k, \lambda$.
3. **Operator vs. eigenvalue evaluation**: $S_{f,\lambda}(n, k, H)$ is an operator whose eigenvalue on $|m\rangle$ (where $H |m\rangle = \alpha_m |m\rangle$ with $\alpha_m = f^m(\alpha_0)$) is $S_{f,\lambda}(n, k, \alpha_m)$, whereas $[m]_{f,n}(\alpha_0)$ is a scalar.

#### Counterexamples

On the standard real Heisenberg Fock space ($f_0(x) = x + 1$ on $\mathbb{R}$, ground-state energy $\alpha_0 = 0$, nonzero parameter $\lambda = 2 \in \mathbb{R}$) at $n = 2$ and $m = 1$:
- All generalized Heisenberg algebra relations and real square-root Fock ladder positivity conditions ($[m]_{f_0}(0) = m \ge 0$) hold simultaneously.
- The left-hand side evaluates to $[1]_{f_0, 2}(0) = [1]_{f_0}(0)[0]_{f_0}(0) = 1 \cdot 0 = 0$ (and $0 \cdot |1\rangle = 0$ on $\mathbb{N} \to_0 \mathbb{R}$).
- The unedited right-hand side (with upper limit $m = 1$ and falling factorial order $n = 2$) evaluates to
  $$\sum_{k=0}^{1} S_{f_0, 2}(2, k, 1) \Big([1]_{f_0}(0)\Big)_{2, 2} = (0 + 1) \cdot \big(1 \cdot (1 - 2)\big) = -1 \ne 0$$
  as a real scalar, and to $-|1\rangle \ne 0$ when applied as a Fock-space operator to $|1\rangle$.

Both disproofs are formalized and verified in `Papers/arxiv_2606_09015/FockSpace.lean` as `Papers.arxiv_2606_09015.theorem_3_4_printed_counterexample` and `Papers.arxiv_2606_09015.theorem_3_4_printed_fockReal_counterexample`.

#### Amended Statements

- **Fock-state operator identities** (`Papers.arxiv_2606_09015.theorem_3_4_fock` and `Papers.arxiv_2606_09015.theorem_3_4_real_fock` in `Papers/arxiv_2606_09015/FockSpace.lean`):
  $$\Bigg(\sum_{k=0}^{n} S_{f,\lambda}(n, k, H) \Big([m]_f(\alpha_0)\Big)_{k,\lambda}\Bigg) |m\rangle = [m]_{f,n}(\alpha_0) |m\rangle.$$
- **Scalar eigenvalue identity** (`Papers.arxiv_2606_09015.theorem_3_4_scalar` in `Papers/arxiv_2606_09015/FockSpace.lean`):
  $$[m]_{f,n}(\alpha_0) = \sum_{k=0}^{n} S_{f,\lambda}(n, k, \alpha_m) \Big([m]_f(\alpha_0)\Big)_{k,\lambda}, \qquad \alpha_m = f^m(\alpha_0).$$

### 2. Algebraic Modeling of $\mathrm{GHA}_f$, Real Fock Positivity, and Coefficient Generalization

- **Generalized Heisenberg algebra interface (`IsGenHeisenbergTriple` in `Papers/arxiv_2606_09015/Defs.lean`, lines 220--230)**: In Section 2 (`TK_Kim_151.tex`, lines 142--154), $f$ is an analytic function with compositional inverse $f^{-1}$, and $f^j(H)$ is treated via functional calculus. To formalize this faithfully over an arbitrary associative ring $\mathcal{A}$ without assuming an analytic functional calculus structure on $\mathcal{A}$, `IsGenHeisenbergTriple` models $f$ as a bijection `Equiv.Perm 𝒜` and records the shifted commutation relations $a f^j(H) = f^{j+1}(H) a$, $f^j(H) a^\dagger = a^\dagger f^{j+1}(H)$, and $\mathrm{Commute}(f^j(H), f^k(H))$ for all $j, k \in \mathbb{Z}$ alongside $[a, a^\dagger] = f(H) - H$. `IsGenHeisenbergTriple.ofAddOne` derives all four conditions from the classical relations $a H = (H + 1) a$, $H a^\dagger = a^\dagger (H + 1)$, $[a, a^\dagger] = 1$, and `isGenHeisenbergTriple_fockAlg` / `isGenHeisenbergTriple_fockReal` / `exists_fockReal_nonlinear_heisenberg_witness` construct concrete infinite-dimensional linear and nonlinear witnesses.
- **Real square-root Fock space positivity (`Papers/arxiv_2606_09015/FockSpace.lean`, lines 480--516, 655--665, 809--819)**: Compiled Eqs. `(14)`--`(15)` (`TK_Kim_151.tex`, lines 190, 194) define $a |m\rangle = \sqrt{[m]_{f_0}(\alpha_0)} |m-1\rangle$ and $a^\dagger |m\rangle = \sqrt{[m+1]_{f_0}(\alpha_0)} |m+1\rangle$. Because `Real.sqrt` is totalized to $0$ on negative reals, the real Fock theorems (`fockRealNumberOp_apply_ket`, `isGenHeisenbergTriple_fockReal`, `fockReal_normalOrder_apply_ket`, `fockReal_degFallingFactorial_apply_ket`, `theorem_3_4_real_fock`, `theorem_3_5_real_fock`) explicitly assume `∀ m : ℕ, 0 ≤ quantumOpFirst f₀ (m : ℤ) α₀`. By contrast, the algebraic Fock representation (`fockAlg*`, `theorem_3_4_fock`, `theorem_3_4_scalar`, `theorem_3_5_fock`) holds unconditionally over any commutative ring $R$ with no positivity assumption.
- **Generalization of $\lambda$ and coefficients**: Section 2 (`TK_Kim_151.tex`, line 113) takes $\lambda$ to be a fixed nonzero real number. All operator and scalar theorems are proved over an arbitrary commutative ring $R$ and arbitrary $\lambda \in R$ (while the Theorem 3.4 counterexamples use nonzero $\lambda = 2 \in \mathbb{R}$).

### 3. Minor Typographical Notes in Prose Recaps and Intermediate Displays

- In Section 2, compiled Eq. `(3)` (source label `2`, `TK_Kim_151.tex`, line 131, `arXiv:2606.09015v1`), the background recap of the degenerate Stirling numbers of the second kind is printed as $(x)_{n,\lambda} = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda (x)_n$, with $(x)_n$ in place of $(x)_k$.
- In Section 3, compiled Eq. `(26)` (source label `24`, `TK_Kim_151.tex`, line 301, `arXiv:2606.09015v1`), the final line of the intermediate double-sum rearrangement prints $(a^\dagger)^j a^n$ in place of $(a^\dagger)^j a^j$; Theorem 3.3 itself (`TK_Kim_151.tex`, lines 309--315) is unaffected and holds as stated (`theorem_3_3_left`, `theorem_3_3_right`).
- In Section 3 (`TK_Kim_151.tex`, line 353, `arXiv:2606.09015v1`), the background recap of the degenerate $r$-Stirling numbers of the first kind is printed as $(x)_n = \sum_{k=0}^{n} S_{1,\lambda}(n+r, k+r) (x+r)_{n,\lambda}$, with $(x+r)_{n,\lambda}$ in place of $(x+r)_{k,\lambda}$ (and $S_{1,\lambda}^{(r)}$); the paper's own definition in compiled Eq. `(30)` (source label `28`, `TK_Kim_151.tex`, lines 357--358) and Theorem 3.5 (`TK_Kim_151.tex`, lines 378--383) use the intended subscript $k,\lambda$ and superscript $(r)$ and hold as stated (`degFallingFactorial_numberOp_one_eq_sum_degGenRStirlingFirst`, `theorem_3_5`).

## Source & Attribution

- **Title**: *Degenerate generalized Stirling operators of the first kind arising from generalized Heisenberg algebra*
- **Author(s)**: Taekyun Kim, Dae San Kim
- **Copyright**: Copyright © 2026 Taekyun Kim, Dae San Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.09015 (`arXiv:2606.09015v1`); arXiv math.NT (2026), submitted 2026-06-08
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

This formalization covers all definitions, operator identities, and main theorems (Theorems 3.1--3.5) of the compiled source `TK_Kim_151.tex` (`arXiv:2606.09015v1`) over arbitrary commutative coefficient rings $R$ and associative $R$-algebras $\mathcal{A}$ (specializing directly to $\mathbb{R}$ and any nonzero $\lambda \in \mathbb{R}$), together with infinite-dimensional Fock space representations on finitely supported sequences $\mathbb{N} \to_0 R$ and $\mathbb{N} \to_0 \mathbb{R}$, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms:

- **Generalized Heisenberg algebra $\mathrm{GHA}_f$, quantum operator functions & Theorem 3.1 (Section 2, compiled Eqs. `(5)`--`(11)` [`TK_Kim_151.tex`, lines 144--173]; Section 3, compiled Eqs. `(17)`--`(18)`, `(23)`--`(24)` [`TK_Kim_151.tex`, lines 219--240, 266--282])**:
  - Associative-algebra degenerate falling factorials built directly on `degFallingFactorial` and bridged to `degenerateDescFactorial` (`degFallingFactorial_algebraMap_scalar`, `degFallingFactorial_eq_degenerateDescFactorial`, `degFallingFactorial_succ_left_algebraMap`).
  - `quantumOpFirst`, `quantumOpSecond`, `IsGenHeisenbergTriple`, `IsGenHeisenbergTriple.ofAddOne`: quantum operator functions $[k]_f(H) = f^k(H) - H$ and $(k)_f[H] = [k]_f(f^{-k}(H)) = H - f^{-k}(H)$, defining commutation relations $a f^j(H) = f^{j+1}(H) a$, $f^j(H) a^\dagger = a^\dagger f^{j+1}(H)$, $[a, a^\dagger] = f(H) - H$, shift and commutator laws (`a_pow_mul_quantumOpFirst`, `quantumOpFirst_mul_aDag_pow`, `a_mul_aDag_pow_sub`, `a_pow_mul_aDag_sub`, `commute_quantumOpFirst_numberOp`), and normal-ordering step reductions (`aDag_pow_mul_a`, `aDag_pow_mul_a_sum_eq`, `aDag_pow_mul_a_expansion`, `aDag_pow_succ_mul_a_pow_succ`).
  - `theorem_3_1`, `theorem_3_1_reverse`: ascending and descending normal-ordering product factorizations $(a^\dagger)^k a^k = \prod_{l=0}^{k-1} (a^\dagger a - (l)_f[H])$.
- **Non-circular degenerate generalized Stirling operators, Theorem 3.2 & Theorem 3.3 (Section 2, compiled Eqs. `(2)`, `(16)` [`TK_Kim_151.tex`, lines 127, 207]; Section 3, Theorems 3.2--3.3, compiled Eqs. `(19)`--`(27)` [`TK_Kim_151.tex`, lines 242--315])**:
  - `monicBasisDecomp`, `orderedEval`, `degGenStirlingFirst`, `degGenStirlingSecond`: non-circular definitions of $S_{f,\lambda}(n, k, H)$ and $\genfrac{\{}{\}}{0pt}{}{n}{k}_{f,\lambda}(H)$ from universal monic polynomial basis expansions of $\prod_{j=0}^{n-1}(X - q_j)$ and $(X)_{n,\lambda}$ evaluated in $\mathcal{A}$, satisfying the inverse and direct degenerate boson normal-ordering expansions (`normalOrder_eq_sum_degGenStirlingFirst`, `degFallingFactorial_numberOp_eq_sum`) and shift/commutation relations (`a_pow_mul_degGenStirlingFirst`, `degGenStirlingFirst_mul_aDag_pow`, `commute_degGenStirlingFirst_numberOp`).
  - `theorem_3_2`, `theorem_3_2_zero`: fundamental triangular recurrence $S_{f,\lambda}(n+1, k, H) = S_{f,\lambda}(n, k-1, H) + (k\lambda - (n)_f[H]) S_{f,\lambda}(n, k, H)$ derived non-circularly from basis uniqueness.
  - `theorem_3_3_left`, `theorem_3_3_right` (and `theorem_3_3_range_left`, `theorem_3_3_range_right`): bidirectional orthogonality relations between $S_{f,\lambda}$ and $\genfrac{\{}{\}}{0pt}{}{n}{k}_{f,\lambda}$.
  - Classical Heisenberg specializations ($f(x) = x + 1$) bridging to `degenerateStirlingSecond`, `descPochhammer`, `degenerateDescPochhammer`, `Nat.signedStirlingFirst`, and `Nat.stirlingSecond` (`degGenStirlingSecond_addRight_one`, `descPochhammer_eq_sum_degGenStirlingFirst`, `degGenStirlingFirst_addRight_one_zero`, `degGenStirlingSecond_addRight_one_zero`).
- **Degenerate generalized $r$-Stirling operators & Theorem 3.5 (Section 3, Theorem 3.5, compiled Eqs. `(30)`--`(32)` [`TK_Kim_151.tex`, lines 356--383])**:
  - `degGenRStirlingFirst`, `degFallingFactorial_numberOp_one_eq_sum_degGenRStirlingFirst`, `degFallingFactorial_numberOp_mul_aDag_pow`, `theorem_3_5`: non-circular definition of $S_{f,\lambda}^{(r)}(n, k, H)$ via universal monic basis decomposition, commutation shift $(a^\dagger a)_{n,\lambda}(a^\dagger)^r = (a^\dagger)^r (a^\dagger a + [r]_f(H))_{n,\lambda}$, operational shifting identity $(a^\dagger)^r (a^\dagger a)_n = \sum_{k=0}^n S_{f,\lambda}^{(r)}(n+r, k+r, f^{-r}(H)) (a^\dagger a)_{k,\lambda} (a^\dagger)^r$, and classical specialization `degGenRStirlingFirst_addRight_one_zero` recovering `Nat.signedRStirlingFirst`.
- **Fock space representations & Theorem 3.4 (Section 2, compiled Eqs. `(12)`--`(15)` [`TK_Kim_151.tex`, lines 176--195]; Section 3, Theorem 3.4, compiled Eqs. `(28)`--`(29)`, `(32)` [`TK_Kim_151.tex`, lines 317--350, 371--376])**:
  - `fockH`, `fockAlgA`, `fockAlgADag`, `fockRealA`, `fockRealADag`, `exists_fockReal_heisenberg_witness`, `exists_fockReal_nonlinear_heisenberg_witness`: algebraic Fock representation on $\mathbb{N} \to_0 R$, real square-root Fock representation on $\mathbb{N} \to_0 \mathbb{R}$ ($a |m\rangle = \sqrt{[m]_f(\alpha_0)} |m-1\rangle$, $a^\dagger |m\rangle = \sqrt{[m+1]_f(\alpha_0)} |m+1\rangle$), and infinite-dimensional real Fock witnesses for both classical ($f_0(x) = x + 1$) and nonlinear $q$-deformed ($f_0(x) = 2x + 1$) systems.
  - `theorem_3_4_fock`, `theorem_3_4_real_fock`, `theorem_3_4_scalar`, `theorem_3_4_printed_counterexample`, `theorem_3_4_printed_fockReal_counterexample`, `theorem_3_5_fock`, `theorem_3_5_real_fock`: repaired Fock-state and scalar identities for $[m]_{f,n}(\alpha_0)$, concrete scalar and real-Fock counterexamples to the unedited formula printed in Theorem 3.4 (see `## Formalization Notes`), and Fock-state shifting evaluations.

## Module Structure

- [`Papers/arxiv_2606_09015/Defs.lean`](Papers/arxiv_2606_09015/Defs.lean): associative-algebra `degFallingFactorial` bridges, quantum operator functions $[k]_f(H)$ and $(k)_f[H]$, and `IsGenHeisenbergTriple` (Section 2, compiled Eqs. `(5)`--`(8)`).
- [`Papers/arxiv_2606_09015/PolyBasis.lean`](Papers/arxiv_2606_09015/PolyBasis.lean): universal monic polynomial basis decomposition `monicBasisDecomp` and ordered multivariate evaluation `orderedEval`.
- [`Papers/arxiv_2606_09015/GenHeisenberg.lean`](Papers/arxiv_2606_09015/GenHeisenberg.lean): $\mathrm{GHA}_f$ shift and commutator identities, normal-ordering step reductions, and Theorem 3.1 (Section 2, compiled Eqs. `(9)`--`(11)`; Section 3, compiled Eqs. `(17)`--`(18)`, `(23)`--`(24)`).
- [`Papers/arxiv_2606_09015/StirlingOperators.lean`](Papers/arxiv_2606_09015/StirlingOperators.lean): non-circular degenerate generalized Stirling operators of both kinds, Theorems 3.2--3.3, and classical Stirling specializations (Section 2, compiled Eqs. `(2)`, `(16)`; Section 3, Theorems 3.2--3.3, compiled Eqs. `(19)`--`(27)`).
- [`Papers/arxiv_2606_09015/RStirlingOperators.lean`](Papers/arxiv_2606_09015/RStirlingOperators.lean): non-circular degenerate generalized $r$-Stirling operators of the first kind, Theorem 3.5, and bridge to `Nat.signedRStirlingFirst` (Section 3, Theorem 3.5, compiled Eqs. `(30)`--`(32)`).
- [`Papers/arxiv_2606_09015/FockSpace.lean`](Papers/arxiv_2606_09015/FockSpace.lean): algebraic and real square-root Fock representations, linear and nonlinear non-vacuity witnesses, Theorem 3.4 (with scalar and real-Fock counterexamples), and Fock-state compiled Eq. `(32)` (Section 2, compiled Eqs. `(12)`--`(15)`; Section 3, Theorem 3.4, compiled Eqs. `(28)`--`(29)`, `(32)`).
- `## Formalization Notes`: formalization notes and statement discrepancies in the source preprint.
