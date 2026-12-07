# A Quadratic Lower Bound for Noncommutative Circuits

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of `arXiv:2604.20575v2`, proving an unconditional $\Omega(n^2)$
size lower bound for general fan-in 2 noncommutative arithmetic circuits computing the palindrome
polynomial $\mathrm{Pal}_{n,n}(X, Y) \in F\langle X, Y\rangle$ over an arbitrary field $F$.

## Source & Attribution

- **Title**: *A Quadratic Lower Bound for Noncommutative Circuits*
- **Author(s)**: Pratik Shastri
- **Copyright**: Copyright © 2026 Pratik Shastri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.20575 (`arXiv:2604.20575v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holder is implied.

## Module Structure

### Reusable `PaperLib` Leaves

- [`PaperLib/Algebra/FreeAlgebra/MinDegree.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/FreeAlgebra/MinDegree.lean):
  Homogeneous components $\pi_d$, `FreeAlgebra.IsHomogeneous`, minimum degree `minDeg`, and the
  product identity $\mathrm{mindeg}(fg) = \mathrm{mindeg}(f) + \mathrm{mindeg}(g)$ over
  `[NoZeroDivisors R]` (**Lemma 2.1**).
- [`PaperLib/Algebra/Polynomial/ElementarySymmetricBound.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Polynomial/ElementarySymmetricBound.lean):
  Elementary symmetric polynomial inequality
  $e_r(a_1, \dots, a_t) \le \frac{1}{r!}(\sum_{i=1}^t a_i)^r$ for nonnegative reals (**Lemma 4.5**).

### Paper Modules (`Papers/arxiv_2604_20575/`)

- [`Papers/arxiv_2604_20575/Circuit.lean`](Papers/arxiv_2604_20575/Circuit.lean): Weighted fan-in 2 noncommutative
  arithmetic circuit DAG model (`GateKind`, `NoncommCircuit`), evaluation (`evalGate`, `eval`),
  syntactic degree (`synDeg`, `circuitSynDeg`), depth (`gateDepth`), normalization
  (`IsNormalized`, `normalize`) preserving size and evaluation, variable-dependence lemma, and the
  bridge `ofCslibCircuit` from `Cslib.Circuits.Circuit (arithSignature F) m 1`.
- [`Papers/arxiv_2604_20575/XYDecomposition.lean`](Papers/arxiv_2604_20575/XYDecomposition.lean): Palindrome polynomial
  `palPoly F n d`, five-part $X,Y$-monomial decomposition
  (`partOne`, `partX`, `partY`, `partXY`, `partOther`), exact product identities (`partOne_mul`,
  `partX_mul`, `partY_mul`, `partXY_mul`), coefficient linear map `coeffY` and set `coeffXSet`,
  and the dimension identity
  $\dim_F \mathrm{span}(\mathrm{Coeff}_X(\mathrm{Pal}_{n,n}(X,Y))) = n^n$.
- [`Papers/arxiv_2604_20575/SpanningSet.lean`](Papers/arxiv_2604_20575/SpanningSet.lean): Syntactic-degree classes
  `gateClass`, `prodClass`, left-multiplier sets `leftMultipliers`, inductive spanning sets
  `spanningSet`, **Claim 3.1** (`claim_spanning`), **Definition 4.1** (`ValidParam`),
  **Lemmas 4.2–4.5**, and **Theorem 4.6** (`thm_surviving_generators`).
- [`Papers/arxiv_2604_20575/Main.lean`](Papers/arxiv_2604_20575/Main.lean): Master inequality (`master_inequality`),
  variable-dependence bound $s \ge 2n$ (`two_mul_le_size_of_eval_eq_palPoly`), explicit bound
  $s > n^2 / (2e)$ (`size_gt_sq_div_two_mul_exp`), **Theorem 5.1** (`thm_main`), **Theorem 1.2**
  (`thm_intro_main`), **Theorem 1.1** (`thm_low_syn_deg`), `Cslib.Circuits.Circuit` corollary
  (`cslib_circuit_size_gt`, `cslib_circuit_quadratic_lower_bound`), and the matching $O(n^2)$
  homogeneous circuit construction (`palCircuitWeighted`, `nonvacuity_circuit_computes_palPoly`).

## Claim Fidelity Table

| Paper Item | Source (`main.tex`) | Lean Declaration | Carrier & Signature Fidelity | Axioms | Notes |
|---|---|---|---|---|---|
| Lemma 2.1 (`lem:mindeg-product`) | `main.tex:274-279` | `PaperLib.FreeAlgebra.minDeg_mul` | Exact over `[Semiring R] [NoZeroDivisors R]` | Standard Lean axioms | Upstreamed to `PaperLib` |
| Circuit model & normalization | `main.tex:307-312, 325-330` | `NoncommCircuit`, `IsNormalized`, `normalize` | Exact fan-in 2 DAG with scalar-weighted edges | Standard Lean axioms | In-place size-preserving normalization |
| Claim 3.1 (`claim:spanning`) | `main.tex:401-413` | `claim_spanning`, `coeffXSet_palPoly_subset_span` | Exact 5-part decomposition & $\mathcal{B}_k$ recursion | Standard Lean axioms | Includes `partXY_mul` and all 4 parts |
| Definition 4.1 (Valid parameterization) | `main.tex:591-611` | `ValidParam`, `ValidParam.val` | Exact $v = p_1 \cdots p_r q$ with $m_1 > \dots > m_r$ | Standard Lean axioms | Strictly decreasing `Fin r → Fin d'` |
| Lemma 4.2 (`lem:parametrization`) | `main.tex:613-616` | `lem_parametrization` | Exact induction on $k$ | Standard Lean axioms | Returns all indices $\le k$ |
| Lemma 4.3 (`lem:min-degree-multiplier`) | `main.tex:646-652` | `lem_min_degree_multiplier` | Exact: $\widehat g_X = 0 \lor \mathrm{mindeg}(\widehat g_X) \ge 1$ | Standard Lean axioms | Covers both gates and $\mathcal{M}_k$ |
| Lemma 4.4 (`lem:degree-truncation`) | `main.tex:660-669` | `lem_degree_truncation` | Exact: $r > n \implies \pi_n(v) = 0$ | Standard Lean axioms | Uses `PaperLib.FreeAlgebra.minDeg_mul` |
| Lemma 4.5 (`lem:elementary-symmetric`) | `main.tex:697-705` | `lem_elementary_symmetric` | Exact over `ℝ` via `PaperLib.MvPolynomial.esymm_le_sum_pow_div_factorial` | Standard Lean axioms | Upstreamed to `PaperLib` |
| Theorem 4.6 (`thm:surviving-generators`) | `main.tex:728-735` | `thm_surviving_generators` | Exact: $|\{v \in \mathcal{B}_{d'} \mid \pi_n(v) \neq 0\}| \le (s+n+1)\sum_{r=0}^n s^r/r!$ | Standard Lean axioms | Direct surjection from `ParamChoice` |
| Equation (5.1) | `main.tex:825-829` | `master_inequality` | Exact: $n^n \le (s+n+1)\sum_{r=0}^n s^r/r!$ | Standard Lean axioms | Combines `finrank = n^n` and Thm 4.6 |
| Theorem 5.1 (`thm:main`) | `main.tex:789-795` | `size_gt_sq_div_two_mul_exp`, `thm_main` | Exact: $s > n^2/(2e)$ for all $n \ge 1$; $\exists c > 0$ | Standard Lean axioms | Combines $s \ge 2n$ ($n \le 10$) and $n \ge 11$ |
| Theorem 1.2 (Intro) | `main.tex:186-189` | `thm_intro_main` | Exact asymptotic `IsBigO` form $n^2 = O(s)$ | Standard Lean axioms | Also proved for `Cslib.Circuits.Circuit` |
| Theorem 1.1 (`thm:low-syn-deg`) | `main.tex:180-182` | `thm_low_syn_deg` | Exact: low syntactic degree $\implies \Omega(n^{1+c})$ | Standard Lean axioms | Immediate corollary with $c = 1$ |
| Tightness & non-vacuity | `main.tex:171-174` | `palCircuitWeighted`, `nonvacuity_circuit_computes_palPoly` | Explicit circuit of size $3n^2 + 4n + 1$ | Standard Lean axioms | Witnesses joint non-vacuity for all $n$ |

## Formalization Notes

- All theorems hold over an arbitrary field `F : Type*` (`[Field F]`) with no characteristic
  restrictions.
- In `main.tex:164-169` (line 168), the display for general
  $\mathrm{Pal}_{n,d}(X,Y)$ writes $y_{i_{n+1-j}}$ where the recursive definition (line 173) and
  all theorems use $d = n$; `palPoly F n d` uses `Fin.rev` (corresponding to $d + 1 - j$), which
  matches the recursion for all $d$ and agrees identically at $d = n$.
- The `Cslib.Circuits.Circuit` bridge (`ofCslibCircuit`, `cslib_circuit_size_gt`,
  `cslib_circuit_quadratic_lower_bound`) transfers the lower bound directly to unweighted circuits
  over `Cslib.Circuits.arithSignature F` in `Cslib` / `CslibFrontier`.
