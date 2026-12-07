# Fast State Transfer via Loop Weights (`arXiv:2601.20237v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gabor Lippner and Yujia Shi, *Fast state transfer via loop weights*
(`arXiv:2601.20237v1`), proving every compiled mathematical definition, claim, lemma, corollary,
and theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Gabor Lippner and
Yujia Shi, *Fast state transfer via loop weights* (`arXiv:2601.20237v1`),
`lippner_shi_fast_transfer_arxiv.tex`.

### Note

#### 1. Excluded $\lambda = 0$ eigenvalue in Lemmas 2.2 and 2.5 (`lem:sym_case`, `lem:alt_case`)

- **Source location**: `lippner_shi_fast_transfer_arxiv.tex:380-386` (Lemma 2.2, `lem:sym_case`) and
  `lippner_shi_fast_transfer_arxiv.tex:404-410` (Lemma 2.5, `lem:alt_case`), `arXiv:2601.20237v1`.
- **Note**: The forward direction of Lemma 2.2 states that for $Q > 2$, *any* eigenvalue
  $\lambda \in (-2, 2)$ corresponding to a symmetric eigenvector can be written as
  $\lambda = 2\cos\theta$ solving $S(\theta) = Q$ (and Lemma 2.5 makes the analogous claim for
  alternating eigenvectors and $A(\theta) = Q$). In the derivation (Equation (2.5),
  `lippner_shi_fast_transfer_arxiv.tex:342-350`), the proof divides by $\lambda = \rho + \bar{\rho}$,
  which implicitly requires $\lambda \ne 0$. When $\lambda = 0 \in (-2, 2)$:
  - for $k \equiv 2 \pmod{4}$ (e.g., $k = 2$, $n = 5$, for **any** $Q > 2$),
    $\varphi = (1, 0, -1, 0, 1)$ is a nonzero symmetric eigenvector of
    $H = A_{\mathrm{path}} + Q D_{2, n-1}$ with eigenvalue $0 \in (-2, 2)$, yet any $\theta$
    satisfying $2\cos\theta = 0$ has $\cos\theta = 0$, making the term $-1/(2\cos\theta)$ in
    $S(\theta)$ (and $\cos(k\theta/2)/\lambda$ in the eigenvector formula) singular;
  - for $k \equiv 0 \pmod{4}$ (e.g., $k = 4$, $n = 7$, for **any** $Q > 2$),
    $\varphi = (1, 0, -1, 0, 1, 0, -1)$ is a nonzero alternating eigenvector of $H$ with eigenvalue
    $0 \in (-2, 2)$, yet $2\cos\theta = 0$ again makes $-1/(2\cos\theta)$ in $A(\theta)$ (and
    $\sin(k\theta/2) = \sin(2\theta) = 0$) singular.
- **Resolution and formal counterexamples**:
  - The forward theorems `Papers.arxiv_2601_20237.sym_eigenvector_char_eq` and
    `Papers.arxiv_2601_20237.alt_eigenvector_char_eq` include the sharp guard `lam ≠ 0`.
  - Under standard Lean axioms, `Papers.arxiv_2601_20237.sym_case_zero_eigenvalue_counterexample`
    and `Papers.arxiv_2601_20237.alt_case_zero_eigenvalue_counterexample` prove that the
    unconditional statements fail at $k = 2$ and $k = 4$ for every $Q > 2$ (including arbitrarily
    large $Q \gg 1$) at $\lambda = 0$.
  - Downstream results (`transfer_of_char_roots`, `exists_char_roots`, `fast_state_transfer`) use
    only the converse direction of Lemmas 2.2 and 2.5 at angles $\theta \in (\pi/2, 3\pi/4)$ where
    $\cos\theta < 0$ (hence $\lambda = 2\cos\theta \ne 0$) and are completely unaffected.

### Minor Typographical Notes

These local notation issues and implicit domain conventions in the preprint text do not alter the
truth of any downstream result:

- `lippner_shi_fast_transfer_arxiv.tex:472` (Corollary 3.3): `transfer_of_char_roots` records the
  natural non-singularity guards `Real.cos θ₁ ≠ 0` and `Real.cos θ₂ ≠ 0` matching the denominator
  $2\cos\theta$ in $S(\theta)$ and $A(\theta)$; the non-degeneracy $\cos\theta_1 \ne \cos\theta_2$
  is proved from $S(\theta_1) = A(\theta_2)$ when $\varepsilon < 1$, and for $1 \le \varepsilon$
  the transfer bound holds trivially.
- `lippner_shi_fast_transfer_arxiv.tex:519` (Claim 3.6): `deriv_baseCharFn_bound` records the
  natural hypothesis $1 \le k$ so that $\sqrt{k} > 0$ and $x \le \pi/2 + 1/(2\sqrt{k}) < \pi$.
- `lippner_shi_fast_transfer_arxiv.tex:538-539` (proof of Theorem 3.4): writes
  $\tan\hat{\theta}_1$, $\cot\hat{\theta}_2$, and $/ \sqrt{2}$ in place of
  $\tan(k\hat{\theta}_1/2) = \cot(k\hat{\theta}_2/2) = \sqrt{2} - 1$; the bound
  $S(\hat{\theta}_1) \ge F(\hat{\theta}_1) - (\sqrt{2}-1)$ holds and is proved in
  `exists_char_roots`.
- `lippner_shi_fast_transfer_arxiv.tex:567, 574` (Section 3.3): line 567 omits a factor of $\pi$ in
  the upper bound $\frac{\pi}{2} + \frac{\sqrt{\varepsilon}}{18\sqrt{k}}$ (line 571 uses the exact
  bound $\frac{\pi\sqrt{\varepsilon}}{18\sqrt{k}}$), and line 574 writes $\ge \Omega(k/\varepsilon)$
  in place of the upper bound $\le O(k/\varepsilon)$ stated in Theorem 1.2 (`thm:main`).

## Source & Attribution

- **Title**: *Fast state transfer via loop weights*
- **Author(s)**: Gabor Lippner, Yujia Shi
- **Copyright**: Copyright © 2026 Gabor Lippner, Yujia Shi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.20237 (`arXiv:2601.20237v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All mathematical claims in `lippner_shi_fast_transfer_arxiv.tex`
are formalized in `namespace Papers.arxiv_2601_20237` under standard Lean axioms on canonical
`Mathlib` carriers (`SimpleGraph.pathGraph`, `SimpleGraph.adjMatrix`, `Matrix`, `NormedSpace.exp`,
and `OrthonormalBasis` on `EuclideanSpace ℝ (Fin n)`).

- **Statement discrepancies and domain guards**: See `## Formalization Notes`. In particular,
  Lemmas 2.2 (`lem:sym_case`) and 2.5 (`lem:alt_case`) omit the nonzero-eigenvalue guard
  $\lambda \ne 0$ in the forward direction; explicit $\lambda = 0$ counterexamples valid for
  every $Q > 2$ are formally proved alongside the sharpened lemmas with $\lambda \ne 0$.
- **Unformalized prose/plots**: Numerical simulation plots (`fig:feder`, `fig:us`) and informal
  introductory commentary (including the unproved remark invoking the Gershgorin Circle Theorem in
  Section 2, which is unused in the paper's proofs) are outside the theorem scope.

## Module Map

- `Papers/arxiv_2601_20237.lean` — Top-level module re-exporting the formalization.
- `Papers/arxiv_2601_20237/Hamiltonian.lean` — Loop-weight matrix `loopWeightDiag`, Hamiltonian
  `chainHamiltonian`, continuous-time quantum walk `quantumWalk`, `HasStateTransfer` (Def. 1.1),
  symmetry predicates `IsSymmetricVec` and `IsAlternatingVec`, spectral expansion, and
  `transfer_fidelity_bound` (Lemma 3.1).
- `Papers/arxiv_2601_20237/Eigenvectors.lean` — Characteristic functions `symCharFn` and
  `altCharFn`, unnormalized eigenvectors `symEigVec` and `altEigVec`, `sym_coeff_form` (Claim 2.1),
  `alt_coeff_form`, `symEigVec_isEigenvector` / `sym_eigenvector_char_eq` (Lemma 2.2),
  `altEigVec_isEigenvector` / `alt_eigenvector_char_eq` (Lemma 2.5), and the $\lambda = 0$
  counterexamples `sym_case_zero_eigenvalue_counterexample` and
  `alt_case_zero_eigenvalue_counterexample`.
- `Papers/arxiv_2601_20237/Transfer.lean` — Endpoint amplitude bounds
  `symEigVec_endpoint_weight_sq` and `altEigVec_endpoint_weight_sq` (Claim 3.2), orthogonality
  `symmetric_inner_alternating_eq_zero`, eigenbasis extension
  `exists_orthonormal_eigenbasis_of_two`, and `transfer_of_char_roots` (Corollary 3.3).
- `Papers/arxiv_2601_20237/Calculus.lean` — Base characteristic function `baseCharFn`,
  monotonicity and convexity results `baseCharFn_strictAntiOn`, `baseCharFn_strictConvexOn`,
  `symDiff_strictAntiOn`, `altDiff_strictAntiOn` (Claim 3.5), derivative bounds
  `deriv_baseCharFn_bound` (Claim 3.6), and root-selection theorem `exists_char_roots`
  (Theorem 3.4).
- `Papers/arxiv_2601_20237/FastTransfer.lean` — Explicit quantitative estimates
  `fast_state_transfer_of_ge` (Section 3.3), `fast_state_transfer_lt_one`, main theorem
  `fast_state_transfer` (Theorem 1.2), and concrete non-vacuity checks
  `picktheta_concrete_witness` and `fast_state_transfer_concrete_witness`.

## Correspondence with Source

| Source Item | File / Line | Lean Declaration(s) |
|:--- |:--- |:--- |
| Definition 1.1 | `lippner_shi_fast_transfer_arxiv.tex:161` | `loopWeightDiag`, `chainHamiltonian`, `quantumWalk`, `HasStateTransfer` |
| Theorem 1.2 (`thm:main`) | `lippner_shi_fast_transfer_arxiv.tex:165` | `fast_state_transfer`, `fast_state_transfer_lt_one` |
| Claim 2.1 | `lippner_shi_fast_transfer_arxiv.tex:285` | `sym_coeff_form` (and `alt_coeff_form`) |
| Lemma 2.2 (`lem:sym_case`) | `lippner_shi_fast_transfer_arxiv.tex:380` | `symEigVec_isEigenvector`, `sym_eigenvector_char_eq` |
| Lemma 2.5 (`lem:alt_case`) | `lippner_shi_fast_transfer_arxiv.tex:404` | `altEigVec_isEigenvector`, `alt_eigenvector_char_eq` |
| Lemma 3.1 (`lem:transfer_fidelity`) | `lippner_shi_fast_transfer_arxiv.tex:448` | `transfer_fidelity_bound` |
| Claim 3.2 (`cl:psi_bound`) | `lippner_shi_fast_transfer_arxiv.tex:462` | `symEigVec_endpoint_weight_sq`, `altEigVec_endpoint_weight_sq` |
| Corollary 3.3 (`cor:transfer`) | `lippner_shi_fast_transfer_arxiv.tex:472` | `transfer_of_char_roots` |
| Theorem 3.4 (`thm:picktheta`) | `lippner_shi_fast_transfer_arxiv.tex:485` | `exists_char_roots` |
| Claim 3.5 (`cl:monotone`) | `lippner_shi_fast_transfer_arxiv.tex:502` | `baseCharFn_strictAntiOn`, `baseCharFn_strictConvexOn`, `symDiff_strictAntiOn`, `altDiff_strictAntiOn` |
| Claim 3.6 (`cl:F'`) | `lippner_shi_fast_transfer_arxiv.tex:519` | `deriv_baseCharFn_bound` |
| Section 3.3 (`sec:time`) | `lippner_shi_fast_transfer_arxiv.tex:561` | `fast_state_transfer_of_ge` |
