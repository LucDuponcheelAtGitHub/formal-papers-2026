# Formalization of *Resultants, Recursive Formulas and Binet Formulas for $\mathrm{SU}(N)$ Verlinde Sums*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jay Jorgenson, Anders Karlsson, and Lejla Smajlović, *Resultants,
Recursive Formulas and Binet Formulas for $\mathrm{SU}(N)$ Verlinde Sums* (`arXiv:2609.36088v1`),
verified completely with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Resultants, Recursive Formulas and Binet Formulas for $\textrm{SU}(N)$ Verlinde Sums*
- **Author(s)**: Jay Jorgenson, Anders Karlsson, Lejla Smajlović
- **Copyright**: Copyright © 2026 Jay Jorgenson, Anders Karlsson, Lejla Smajlović (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.36088 (`arXiv:2609.36088v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in this formalization live inside `namespace Papers.arxiv_2609_36088` and build
on canonical `Mathlib`, `TauCeti`, and `PaperLib` foundations (`PaperLib.Algebra.LinearRecurrence.Basic`,
`PaperLib.Algebra.LinearRecurrence.Lucas`, `PaperLib.Data.Nat.Zeckendorf`) under standard Lean
axioms, with no external axiomatized theorems or open-conjecture hypotheses:

- **Main Theorem (`thm:main`) & Algorithm (`sec:algorithm`)**:
  - Iterated resultant decomposition $\widetilde{D}_N(w) = \varepsilon_{N,m} w^{m^{N-1}-M_N(m)(N-1)!} D_N(w)^{(N-1)!}$ and $(N-1)!$-th root extraction for $N \ge 3$.
  - Formal power series generating function $\sum_{n \ge 0} V_n(N,m)\tau^n = P_N(\tau)/Q_N(\tau)$, plus uniform and absolute convergence on closed balls and compact subsets inside $|\tau| < \min_x r_x / c_{N,m}$.
  - Unreduced constant-coefficient linear recurrence of order at most $M_N(m) = \binom{m-1}{N-1}$.
  - Binet closed form $V_n(N,m) = 2 \sum_a \mu(a) y_a^n$ for $n \ge 1$ with algebraic rescaled reciprocals $y_a = c_{N,m}/a$, alongside the classical Fibonacci Binet formula (`eq:Classical_Binet`).
- **Symmetry, Minimal Recursion, and Bounds**:
  - Burnside's lemma and Gupta's totient formula for binary bracelet counts $B(N,m)$ (`prop:bracelet`, Appendix).
  - Birthday-ratio asymptotics $\pi_{N,m} \to e^{-c^2/2}$ (`rem:rel_size`) and comparison with the twisted $\mathrm{SU}(3)$ resultant of `[JKS26]` (Section 3.3).
  - Cyclotomic Galois action over $\mathbb{Q}(\zeta_m)^+$ showing $D_N \in \mathbb{Z}[w]$ and $\deg(q) \mid \varphi(m)/2$ for every $\mathbb{Q}$-irreducible factor $q \mid D_N$ (`lem:galois`), dihedral invariance (`lem:dihedral`), and exact minimal recursion order $K_{\min}(N,m) \le B(N,m)$ (`thm:minrec`, `cor:kmin-bound`) with asymptotic expansion `rem:growth` and Table 1 bounds.
- **Explicit Worked Examples (Section 6)**:
  - Resonance coincidence at $(N,m) = (4,13)$ (`ex:resonance-N4m13`), Table 1 values (`tab:bracelet`), and all explicit spectral factorizations, $\mathbb{Q}$-irreducibility certificates, minimal recursions, initial seeds, Binet formulas, and Lucas/Fibonacci identities for $(3,4)$, $(2,5)$, $(2,7)$, $(3,5)$, $(3,6)$, $(4,5)$, $(4,6)$, $(4,7)$, $(5,6)$, $(5,7)$, $(5,8)$, $(5,9)$, $(5,10)$ (`eq:Vn5,10`), $(6,8)$ (`ex:N6m8`, `ex:N6m8-full`), and $(8,10)$ (`ex:N8m10`, `eq:Vn8,10`).

## Module Map

- `Papers/arxiv-2609.36088.lean` — Root export umbrella importing all 13 submodules.
- `Papers/arxiv-2609.36088/Defs.lean` — Ordered Vandermonde $\Delta(u)$, alcove $\mathcal{A}(m,N)$, $M_N(m)$, $c_{N,m}$, roots of unity, trigonometric alcove roots $r_x$, $V_n(N,m)$, $D_N(w)$, $Q_N(\tau)$, $P_N(\tau)$, distinct roots, multiplicities, $K_{\min}(N,m)$, and Binet bases $y_a$.
- `Papers/arxiv-2609.36088/Bracelet.lean` — Dihedral group action $D_m$ on $N$-subsets of $\mathbb{Z}/m\mathbb{Z}$, binary bracelet count $B(N,m)$, Burnside proof, and Gupta totient equivalence (`prop:bracelet`, Appendix).
- `Papers/arxiv-2609.36088/Resultant.lean` — Resultant preliminaries (`lem:resultant-basics`), iterated resultant elimination (`rem:iterated`), unit-circle sign lemma (`lem:sign`), non-degenerate/degenerate dichotomy (`lem:master`, `cor:count`), and resultant decomposition (`thm:resultant`, `cor:extract`).
- `Papers/arxiv-2609.36088/ResultantComparison.lean` — Birthday-ratio asymptotic limit (`rem:rel_size`) and Section 3.3 comparison with the twisted $\mathrm{SU}(3)$ resultant (`eq:resultant_comparisons`).
- `Papers/arxiv-2609.36088/RecursionBinet.lean` — Positivity and algebraic integrality of $r_x$ (`lem:vandermonde`), formal and analytic generating function (`prop:gf`, `eq:gf`), unreduced linear recursion (`thm:recursion`), and Binet formula (`thm:binet`).
- `Papers/arxiv-2609.36088/Reduction.lean` — Cyclotomic Galois action over $\mathbb{Q}(\zeta_m)^+$ and $\mathbb{Z}[w]$-integrality (`lem:galois`), dihedral $D_m$-invariance (`lem:dihedral`), and minimal rational recurrence order $K_{\min}(N,m)$ (`thm:minrec`).
- `Papers/arxiv-2609.36088/CyclotomicEval.lean` — Computable alcove enumeration and exact cyclotomic normal-form reduction in $\mathbb{Z}[X]/(\Phi_m(X))$ with annihilators for $m \in \{4,\dots,10,13\}$ and primes.
- `Papers/arxiv-2609.36088/FactorBridge.lean` — Verified Vieta polynomial checker, spectral extraction bridge, reciprocal integer characteristic polynomials, Newton power-sum recurrence evaluation, and modular $\mathbb{Q}$-irreducibility certificates.
- `Papers/arxiv-2609.36088/ReductionBounds.lean` — Dihedral upper bound (`cor:kmin-bound`), asymptotic error term (`rem:growth`, `eq:K bound`), exact Table 1 values and gaps (`tab:bracelet`), and $(4,13)$ resonance coincidence (`ex:resonance-N4m13`).
- `Papers/arxiv-2609.36088/ExamplesSmall.lean` — Explicit worked examples for $N \in \{2,3,4\}$: `(3,4)`, `(2,5)`, `(2,7)`, `(3,5)`, `(3,6)`, `(4,5)`, `(4,6)`, `(4,7)`.
- `Papers/arxiv-2609.36088/ExamplesRankFive.lean` — Explicit worked examples for $N = 5$ and $6 \le m \le 10$, including the Lucas expression `eq:Vn5,10`.
- `Papers/arxiv-2609.36088/ExamplesHighRank.lean` — Explicit worked examples for $(6,8)$ and $(8,10)$, including the Fibonacci–Lucas formula `eq:Vn8,10`.
- `Papers/arxiv-2609.36088/MainTheorem.lean` — Classical Fibonacci Binet formula (`eq:Classical_Binet`), Main Theorem (`thm:main`, parts (i)–(iv)), seed uniqueness, and the end-to-end algorithm (`sec:algorithm`).
