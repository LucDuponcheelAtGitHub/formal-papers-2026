# Inverse Trigonometric and Hyperbolic Identities, Series and Products for Lucas Sequences (`arXiv:2610.24667`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of every compiled definition, lemma, theorem, corollary, and specialization remark from `Trig1_arxiv_final.tex` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom or external megatheorem axioms. All numbered statements hold as written; one $0 < x < 1$ prose exhaustion remark in Section 6 (`Trig1_arxiv_final.tex:240`) is shown not to hold as stated via counterexample and amended in `Duplication.lean` and `## Formalization Notes`.

## Formalization Notes

1. **Section 6, circular $\pi/8$ exhaustion for $0 < x < 1$ (`Trig1_arxiv_final.tex:240`, `arXiv:2610.24667`)**
   - **Compiled source statement**: Following Theorem 6.2, line 240 asserts that the circular series equals $\pi/8$ *"exactly when $W_{i,s+r}=2$, that is, for $x\geq 1$, for $i=2$, $s=1$, $r=0$ and $x=2$ (the Pell numbers), and, for $0<x<1$, for $i=1$, $s+r=2$ and $x^{2}=2\sqrt{2}-2$."*
   - **Note**: While the $x \ge 1$ classification is exact (`Papers.arxiv_2610_24667.tsum_arctan_dup_binetW_eq_pi_div_eight_iff_of_one_le`), the $0 < x < 1$ classification is incomplete: on the circular branch $(-1)^{s+r+i-1} = 1$, $W_{i,s+r}(x) = \alpha(x)^{s+r} - \alpha(x)^{-(s+r)}$ equals $2$ if and only if $\alpha(x)^{s+r} = 1 + \sqrt{2}$, i.e., $x = 2\sinh(\log(1 + \sqrt{2})/(s+r))$. Every $l = s + r \ge 2$ with $(-1)^{l+i-1} = 1$ therefore yields a parameter $x \in (0, 1)$ achieving sum $\pi/8$, not only $(i, s+r) = (1, 2)$.
   - **Counterexample & adjusted formulation (under standard Lean axioms)**:
     - Counterexample: `Papers.arxiv_2610_24667.exists_small_param_tsum_arctan_dup_eq_pi_div_eight_ne` (witnessing $(x, i, \eta, s, r) = (2\sinh(\log(1+\sqrt{2})/3), 2, 1, 2, 1)$ with $0 < x < 1$, $1 \le s$, $r < 2s$, $(-1)^{s+r+i-1} = 1$, sum $\pi/8$, and $i \neq 1, s+r \neq 2$) and `Papers.arxiv_2610_24667.not_small_param_pi_div_eight_iff`.
     - Sharp characterizations: `Papers.arxiv_2610_24667.tsum_arctan_dup_binetW_eq_pi_div_eight_iff_eq_two_mul_sinh` (all $x > 0$) and `Papers.arxiv_2610_24667.tsum_arctan_dup_binetW_eq_pi_div_eight_iff_of_lt_one` ($0 < x < 1$, giving $s+r \ge 2$ and $x = 2\sinh(\log(1+\sqrt{2})/(s+r))$), together with the $(1, 2)$ specialization `Papers.arxiv_2610_24667.binetW_one_two_eq_two_iff`.

## Source & Attribution

- **Title**: *Inverse trigonometric and hyperbolic identities, series and products for Lucas sequences*
- **Author(s)**: Hacène Belbachir
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2610.24667 (`arXiv:2610.24667v1`); arXiv math.NT (2026-10-17)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: 100% of compiled definitions, lemmas, theorems, corollaries, and remarks (Sections 1–7 of `Trig1_arxiv_final.tex`, lines 1–437), with the Section 6 $0 < x < 1$ $\pi/8$ prose remark (line 240) refuted via `exists_small_param_tsum_arctan_dup_eq_pi_div_eight_ne` and amended via `tsum_arctan_dup_binetW_eq_pi_div_eight_iff_of_lt_one` (see `## Formalization Notes`).
- **Namespace**: All paper declarations live inside `Papers.arxiv_2610_24667`, built on canonical `Mathlib` (`Real.arctan`, `Real.artanh`, `Real.arcosh`, `Real.goldenRatio`, `Polynomial.Chebyshev`, `mersenne`) and `PaperLib` (`LinearRecurrence`, `Int.fib`, `Int.lucas`, `Int.pell`, `Int.pellLucas`, `Nat.jacobsthal`, `Nat.jacobsthalLucas`) carriers.

## Module Overview

| Module | Source Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2610_24667.lean` | Umbrella | Public root module re-exporting all 9 leaf modules |
| `Papers/arxiv_2610_24667/Preliminaries.lean` | Sections 1–2 | Unified `invTrig`, Binet sequence $W_{i,n}(x)$, Lemma 2.1 (equations (3)–(5)), equation (6), $x = 2\sinh\tau$, scaling & Chebyshev reductions, telescoping & product convergence |
| `Papers/arxiv_2610_24667/TwoTermSeries.lean` | Sections 3–4 | Theorems 3.1, 3.2, 4.1, `startIndexT3`, Corollary 4.2, $\tau = 1$ evaluation, explicit remainder |
| `Papers/arxiv_2610_24667/Products.lean` | Section 5 | Theorems 5.1, 5.2, unit evaluations, $x \ge 1$ admissibility, $\eta = 1$ equivalence & limits, $\eta = -1$ non-convergence |
| `Papers/arxiv_2610_24667/Duplication.lean` | Section 6 | Theorems 6.1, 6.2, Corollary 6.3, Theorem 6.4, equation (11), sharp $\pi/8$ characterizations, and line-240 $0 < x < 1$ counterexample/repair |
| `Papers/arxiv_2610_24667/FibonacciTwoTerm.lean` | Section 7.1 | Corollaries 7.1 and 7.2 (32 Fibonacci/Lucas two-term identities) |
| `Papers/arxiv_2610_24667/FibonacciSeries.lean` | Section 7.2 | Corollary 7.3 (24 Fibonacci/Lucas series in `HasSum` and `tsum` forms, including Lehmer's series) |
| `Papers/arxiv_2610_24667/FibonacciDupSeries.lean` | Section 7.2 | Corollary 7.4 (24 Fibonacci/Lucas constant-numerator duplication series in `HasSum` and `tsum` forms) |
| `Papers/arxiv_2610_24667/FibonacciProducts.lean` | Section 7.3 | Corollary 7.5 (infinite products, finite partial product, and paired quotient identities) |
| `Papers/arxiv_2610_24667/OtherSequences.lean` | Sections 2 & 7.3 | Bisections (line 76) and Remarks 7.6 & 7.7 (Pell, Pell–Lucas, Chebyshev, Jacobsthal, Mersenne, balancing, Lucas-balancing) |
