# Improved Constant Factors for Qubitized Hamiltonian Simulation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes Matthew Pocrnic and Danial Motlagh, *Improved constant factors for qubitized Hamiltonian simulation* (`arXiv:2608.02734v1`), in Lean 4 (`v4.36.0`) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems and zero `sorry`s.

All five compiled statements of `arXiv:2608.02734v1`—Theorems 1–2 and Lemmas 3–5—are proved end-to-end from first principles on Mathlib carriers, including self-contained proofs of the Jacobi–Anger Chebyshev expansion, Watson's and Kapteyn's Bessel-function inequalities via Debye's steepest-descent contour, the sharp degree-$d$ Abel-summation remainder bound, the Fejér–Riesz spectral factorization theorem, universal $U(4)$ matrix-polynomial factorization, and the $H$-independent $(d+2)$-query generalized quantum signal processing (GQSP) block-encoding circuit. Two mild side conditions identified during formalization (the logarithmic positivity domain `1 < thetaLoArg τ ε` for Lemma 5 / Theorem 2, and separating the ceiling offset from the $\tilde{O}(\tau^{-1/3})$ expansion in Theorem 1) are documented with compiling Lean witnesses in `## Formalization Notes` below.

## Source & Attribution

- **Title**: *Improved constant factors for qubitized Hamiltonian simulation*
- **Author(s)**: Matthew Pocrnic, Danial Motlagh
- **Copyright**: Copyright © 2026 Matthew Pocrnic, Danial Motlagh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.02734v1 (`arXiv:2608.02734v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All declarations live in `namespace Papers.arxiv_2608_02734` and are re-exported by `Papers.arxiv_2608_02734`.

| Source item (`main.tex`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Lemma 3 (`lem:error`, L220–229) | `Papers.arxiv_2608_02734.jacobiAngerTruncationError_le` | Exact Kapteyn majorant tail bound for $d \in \mathbb{Z}_+$, $0 < \tau < d$. |
| Eq. (28) (Watson tail bound, L336–357) | `Papers.arxiv_2608_02734.jacobiAngerTruncationError_watson_le` | Exact Watson majorant tail bound proved from self-contained `watson_inequality`. |
| Lemma 4 (`lem:degree`, L274–284) | `Papers.arxiv_2608_02734.jacobiAngerTruncationError_kapteynDegree_le`, `jacobiAngerTruncationError_le_of_kapteynDegree_le` | Analytic Kapteyn truncation degree $d_{\mathrm{Kapteyn}}(\tau, \epsilon)$ for $\tau > 0, \epsilon \in (0, 1/2)$. |
| Lemma 5 (`lem:watson_degree`, L339–351) | `Papers.arxiv_2608_02734.jacobiAngerTruncationError_watsonDegree_le`, `watsonDegree_ge_sqrt`, `watson_thetaLoArg_lt_one_counterexample` | Analytic Watson truncation degree $d_{\mathrm{Watson}}(\tau, \epsilon)$ under the sharp domain hypothesis `1 < thetaLoArg τ ε` (see `## Formalization Notes`). |
| Theorem 1 (`thm:hamsim`, L188–193) | `Papers.arxiv_2608_02734.walk_operator_queries_kapteyn`, `kapteynDegreeReal_asymptotic`, `kapteynDegree_ceiling_gap_not_tendsto_zero` | $H$-independent `OracleCircuit m 2` with `queryCount = kapteynDegree (α * t) ε + 2` producing a $(1, m + 2, \epsilon)$-block encoding of $e^{-i H t}$, plus $\tilde{O}(\tau^{-1/3})$ expansion of `kapteynDegreeReal` and ceiling note. |
| Theorem 2 (`thm:hamsim2`, L201–206) | `Papers.arxiv_2608_02734.walk_operator_queries_watson` | $H$-independent `OracleCircuit m 2` with `queryCount = watsonDegree (α * t) ε + 2` producing a $(1, m + 2, \epsilon)$-block encoding of $e^{-i H t}$ under `1 < thetaLoArg (α * t) ε`. |
| Joint non-vacuity witness | `Papers.arxiv_2608_02734.joint_nonvacuity_witness`, `thetaLoArg_two_one_hundredth_gt_one` | Concrete $n = 1, m = 1$ non-diagonal Hermitian Pauli-$X$ Hamiltonian with explicit $(2, 1, 0)$-block encoding, $t = 1$, $\epsilon = 1/100$, jointly inhabiting all hypotheses of Theorems 1 and 2. |

## Module Structure

- `Papers/arxiv_2608_02734.lean`: Root re-export module.
- `Papers/arxiv_2608_02734/Defs.lean`: Core definitions (`jacobiAngerApprox`, `jacobiAngerTruncationError`, `theta0`, `thetaUp`, `kapteynDegree`, `thetaLoArg`, `thetaLo`, `thetaWatson`, `watsonDegree`, `IsBlockEncoding`, `OracleOp`, `OracleCircuit`, `OracleCircuit.queryCount`, `OracleCircuit.eval`).
- `Papers/arxiv_2608_02734/Bessel.lean`: Jacobi–Anger cosine and Chebyshev expansions (`hasSum_jacobiAnger_cos`, `hasSum_jacobiAnger_chebyshev`, `jacobiAnger_tail_eq`, `jacobiAnger_neg_tail_eq`) and shifted circle integral representation (`besselJ_eq_circleIntegral`, `pi_mul_besselJReal_eq_re_integral`).
- `Papers/arxiv_2608_02734/WatsonKapteyn.lean`: Self-contained Debye steepest-descent proof of Watson's inequality (`watson_inequality`), Kapteyn's inequality (`kapteyn_inequality`, `kapteyn_inequality_exp`), positivity (`besselJReal_pos`), and monotonicity (`besselJReal_antitone`) of $J_k(\tau)$ for $k > \tau > 0$.
- `Papers/arxiv_2608_02734/TruncationBounds.lean`: Lemmas 3–5, the unrounded Theorem 1 asymptotic expansion, the ceiling rounding note, and the Lemma 5 domain counterexample.
- `Papers/arxiv_2608_02734/SharpTail.lean`: Sharp degree-$d$ Abel-summation remainder bound (`< ε / 2`) using a Dirichlet partial-sum estimate, and rescaled bounded real even/odd parity polynomial decomposition (`exists_bounded_parity_poly_kapteyn`, `exists_bounded_parity_poly_watson`).
- `Papers/arxiv_2608_02734/FejerRiesz.lean`: Self-contained proof of the Fejér–Riesz spectral factorization theorem (`fejer_riesz`).
- `Papers/arxiv_2608_02734/MatrixPoly.lean`: $4 \times 4$ unitary matrix polynomial completion from bounded parity polynomials (`exists_unitary_matrix_poly_of_parity_polys`) and universal $U(4)$ diagonal-phase factorization (`unitary_matrix_poly_factorization`).
- `Papers/arxiv_2608_02734/GQSP.lean`: Realization of any factored $U(4)$ matrix polynomial as an $H$-independent $(d + 2)$-query `OracleCircuit m 2` on $(m + 2)$ ancilla qubits and spectral-norm block-encoding bound (`exists_hamiltonian_sim_circuit_of_parity_polys`).
- `Papers/arxiv_2608_02734/MainResults.lean`: Theorems 1 and 2 (`walk_operator_queries_kapteyn`, `walk_operator_queries_watson`) and concrete non-degenerate joint non-vacuity witness (`joint_nonvacuity_witness`).

## Formalization Notes

1. **Logarithmic positivity domain in Lemma 5 (`lem:watson_degree`, `main.tex:339-351`) and Theorem 2 (`thm:hamsim2`, `main.tex:201-206`)**:
   In the proof of Lemma 5 (`main.tex:366`), the lower bound
   $$\theta_{\mathrm{lo}}(\tau, \epsilon) = \left[\frac{3}{\tau} \ln\!\left(\frac{2}{\epsilon (1 - e^{-\theta_{\mathrm{up}}}) \sqrt{2\pi \tau \sinh(\theta_{\mathrm{up}})}}\right)\right]^{1/3}$$
   is treated as strictly positive for all $\tau > 0$ and $\epsilon \in (0, 1/2)$. However, when $\tau$ is very small and $\epsilon$ is moderate, $\theta_{\mathrm{up}} = \Theta(\tau^{-1/3})$ is large enough that $\sqrt{2\pi \tau \sinh(\theta_{\mathrm{up}})}$ overwhelms $2/\epsilon$, making the logarithm argument `thetaLoArg τ ε` strictly less than $1$ (and its logarithm negative). `Papers.arxiv_2608_02734.watson_thetaLoArg_lt_one_counterexample` verifies this concretely at $(\tau, \epsilon) = (1/1000, 1/4)$ under standard Lean axioms. Adding the sharp domain hypothesis `1 < thetaLoArg τ ε` ensures $\theta_{\mathrm{lo}} > 0$ and recovers the full conclusions of Lemma 5 (`jacobiAngerTruncationError_watsonDegree_le`) and Theorem 2 (`walk_operator_queries_watson`); moreover, under this condition the side inequality $d \ge \sqrt{\tau^2 + 1/(4\pi^2)}$ follows automatically (`watsonDegree_ge_sqrt`). In the intended parameter regime the hypothesis holds comfortably—for example, `thetaLoArg_two_one_hundredth_gt_one` verifies `1 < thetaLoArg (2 * 1) (1 / 100)`.

2. **Integer ceiling versus $\tilde{O}((\alpha t)^{-1/3})$ remainder in Theorem 1 (`thm:hamsim`, `main.tex:190`)**:
   Equation (2) writes the ceiling $d = \lceil \alpha t \cosh(\theta_{\mathrm{up}}(\alpha t, \epsilon)) \rceil$ together with the expansion $\alpha t + \frac{(\alpha t)^{1/3}}{2}(3 \ln(\cdots))^{2/3} + \tilde{O}((\alpha t)^{-1/3})$. The $\tilde{O}(\tau^{-1/3})$ remainder holds rigorously for the unrounded quantity `kapteynDegreeReal τ ε = τ * cosh(thetaUp τ ε)` (`Papers.arxiv_2608_02734.kapteynDegreeReal_asymptotic`), while taking the integer ceiling $\lceil \cdot \rceil$ introduces a rounding term in $[0, 1)$ that stays at least $1/2$ for arbitrarily large $\tau$ (`Papers.arxiv_2608_02734.kapteynDegree_ceiling_gap_not_tendsto_zero`).
