# Reducing the Lipschitz Constant in Tseng Algorithm and the Convergence Analysis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Ba Khiet Le, Minh Thuan Tran, Thi Thanh Tien Pham, and Kim Thuong Vo
- **Source**: `arXiv:2609.29552v1` (`LTTT_2026.tex`)
- **Umbrella module**: `Papers/arxiv_2609_29552.lean` (`Papers.arxiv_2609_29552`)

## Formalization Notes

Source: Ba Khiet Le, Minh Thuan Tran, Thi Thanh Tien Pham, and Kim Thuong Vo,
*Reducing the Lipschitz Constant in Tseng Algorithm and the Convergence Analysis*,
`arXiv:2609.29552v1` (`LTTT_2026.tex`).

### 1. Strong-Monotonicity and Lipschitz Constants in Section 4, Example 1

- **Source location**: `LTTT_2026.tex`, Section 4,
  Example 1, line 540 (`arXiv:2609.29552v1`).
- **Statement in the paper**: For
  $$A = \begin{bmatrix} 8 & 2 & 1 \\ 2 & 6 & 1 \\ 1 & 1 & 5 \end{bmatrix}, \qquad B(x) = \begin{bmatrix} 0.2\sin(x_1) \\ 0.1\cos(x_3) \\ 0.2\cos(x_2) \end{bmatrix}$$
  on $\mathbb{R}^3$ equipped with the Euclidean norm (`EuclideanSpace ℝ (Fin 3)`), line 540 states:
  *"Then $A + B$ is $4.33$-strongly monotone, $9.67$-Lipschitz continuous and $B$ is
  $0.2$-Lipschitz continuous."*
- **Mathematical note**:
  - The Lipschitz bound $0.2$ (`1 / 5`) for $B$ holds and is exact
    (`Papers.arxiv_2609_29552.lipschitzWith_exampleTrigOp`,
    `Papers.arxiv_2609_29552.isLeast_lipschitzWith_exampleTrigOp`).
  - However, the symmetric matrix $A$ has eigenvalues $7 - \sqrt{7} \approx 4.3542$, $5$, and
    $7 + \sqrt{7} \approx 9.6458$, and the nonlinear perturbation $B$ shifts the global
    strong-monotonicity modulus of $A + B$ below $4.21$ and its global Lipschitz constant above
    $9.82$. Specifically, at explicit pairs of points in `EuclideanSpace ℝ (Fin 3)`:
    $$\langle (A + B)(x) - (A + B)(y),\, x - y \rangle < 4.21 \|x - y\|^2 < 4.33 \|x - y\|^2$$
    and
    $$\|(A + B)(u) - (A + B)(v)\| > 9.82 \|u - v\| > 9.67 \|u - v\|.$$
- **Lean counterexamples**:
  - `Papers.arxiv_2609_29552.not_isStronglyMonotoneOperator_example1SumOp_433` and
    `Papers.arxiv_2609_29552.not_isSetStronglyMonotone_example1SumOp_433` (together with the tighter bound
    `Papers.arxiv_2609_29552.not_isStronglyMonotoneOperator_example1SumOp_421`) in
    `Papers/arxiv_2609_29552/ExampleOperators.lean`.
  - `Papers.arxiv_2609_29552.not_lipschitzWith_example1SumOp_967` (together with the tighter bound
    `Papers.arxiv_2609_29552.not_lipschitzWith_example1SumOp_982`) in
    `Papers/arxiv_2609_29552/ExampleOperators.lean`.
- **Amended bounds and impact on Example 1**:
  - `Papers.arxiv_2609_29552.isStronglyMonotoneOperator_example1SumOp` and
    `Papers.arxiv_2609_29552.isGreatest_isStronglyMonotoneOperator_example1SumOp` establish that $A + B$
    is $\frac{21}{5}$-strongly monotone ($4.20$) and that its greatest strong-monotonicity modulus
    `Papers.arxiv_2609_29552.example1SharpStrongMono` satisfies
    $\frac{21}{5} \le \mu_{\max} < \frac{421}{100}$.
  - `Papers.arxiv_2609_29552.lipschitzWith_example1SumOp` and
    `Papers.arxiv_2609_29552.isLeast_lipschitzWith_example1SumOp` establish that $A + B$ is
    $\frac{983}{100}$-Lipschitz ($9.83$) and that its least Lipschitz constant
    `Papers.arxiv_2609_29552.example1SharpLipschitz` satisfies
    $\frac{982}{100} < L_{\min} \le \frac{983}{100}$.
  - All algorithmic conclusions in Example 1 remain valid under the repaired moduli: both the
    non-monotone decomposition $(A, B)$ with $\gamma = 2$
    (`Papers.arxiv_2609_29552.existsUnique_example1_tseng_linear_convergence`) and the classical
    decomposition $(0, A + B)$ with $\gamma = 0.05$
    (`Papers.arxiv_2609_29552.existsUnique_example1_classical_tseng_linear_convergence`) satisfy the
    step-size condition $\gamma^2 L^2 \le 1 - 2 \gamma \alpha$ of Theorem 4 and converge linearly
    to the unique zero of $A + B$.

## Source & Attribution

- **Title**: *Reducing the Lipschitz Constant in Tseng Algorithm and the Convergence Analysis*
- **Author(s)**: Ba Khiet Le, Minh Thuan Tran, Thi Thanh Tien Pham, Kim Thuong Vo
- **Copyright**: Copyright © 2026 Ba Khiet Le, Minh Thuan Tran, Thi Thanh Tien Pham, Kim Thuong Vo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.29552 (`arXiv:2609.29552v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical results and exact three-dimensional operator-splitting
theorems of `arXiv:2609.29552v1` in Lean under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). No external megatheorems, custom axioms, or unproven conjecture hypotheses are used.

The formalization covers:
- **Section 1 (Introduction)**: reflected resolvents, the equivalence between the monotone
  inclusion $0 \in (A + B)(x)$ and the Douglas–Rachford fixed-point system, and the planar
  skew-symmetric rotation $B(x_1, x_2) = (x_2, -x_1)$ on `EuclideanSpace ℝ (Fin 2)` for which
  forward-backward splitting with $A = 0$ diverges in norm to $+\infty$ for every $\gamma > 0$ and
  $x_0 \neq 0$.
- **Section 2 (Preliminaries)**: the strict-supergraph characterization of maximal monotonicity,
  Opial's weak-convergence lemma on general real Hilbert spaces (`toWeakSpace ℝ H`), and Remark 1
  and Lemma 2 evaluating the resolvent of $N_K + A$ on `EuclideanSpace ℝ (Fin n)` in closed form via
  the factorization $I + \gamma A = B^T B$ and metric projection onto $B K$.
- **Section 3 (Main Results)**: Tseng's forward-backward-forward operator-splitting algorithm for
  $0 \in (A + B)(x)$ when $A + B$ is maximally monotone without requiring monotonicity of $A$ or
  $B$ individually — including Theorem 3 (weak convergence on arbitrary real Hilbert spaces and
  norm convergence in finite dimensions), Remark 2(i) (multi-valued resolvents), Remark 2(ii)
  (variable step-size line search and uniform step-size intervals), and Theorem 4 (global linear
  convergence with contraction factor $\sqrt{1 - \gamma \alpha}$ when $A + B$ is $\alpha$-strongly
  monotone).
- **Section 4 (Numerical Examples)**: exact three-dimensional splitting operators on
  `EuclideanSpace ℝ (Fin 3)` for Examples 1–4, sharp Lipschitz and strong-monotonicity moduli (see
  `## Formalization Notes` for a parameter note on Example 1), classical step-size upper bounds explaining the
  stiffness bottleneck when putting $A + B$ into the forward step, closed-form evaluation of
  $J_{2(N_C + A)}$ on $C = [-1, 1]^3$ via Lemma 2, and end-to-end asymptotic and linear convergence
  theorems instantiating Theorems 3 and 4 on both the non-monotone and classical decompositions.

**Non-theorem experimental outputs**: Section 4's empirical floating-point benchmark outputs —
Figures 1–8 (`Figure_1`–`Figure_8`), Tables 1–3 (`tab:ex1`, `tab:ex2`, `tab:ex4`), stopping-criterion
iteration counts (`22`/`85`/`43`/`500`/`171` under $\|x_{k+1} - x_k\| \le 10^{-8}$ or max `500`
iterations), and rounded decimal terminal vectors ($x_1$, $x_2$, $x_{\mathrm{final}}$) — are
non-theorem simulation artifacts outside the scope of formal Lean proof and are not numerically
replicated or checked in Lean.

## Section-to-Module Mapping

| Paper section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 | `Papers/arxiv_2609_29552/Preliminaries.lean` | `Papers.arxiv_2609_29552.reflectedResolvent`, `Papers.arxiv_2609_29552.mem_zeroSet_opAdd_iff_exists_resolvent_reflectedResolvent`, `Papers.arxiv_2609_29552.forwardBackwardSeq`, `Papers.arxiv_2609_29552.planarSkewRot`, `Papers.arxiv_2609_29552.tendsto_norm_forwardBackwardSeq_planarSkewRot_atTop` |
| Section 2 | `Papers/arxiv_2609_29552/Preliminaries.lean` | `Papers.arxiv_2609_29552.isMaximalMonotone_iff_not_exists_strictSupergraph`, `Papers.arxiv_2609_29552.exists_mem_and_tendsto_toWeakSpace_of_opial`, `Papers.arxiv_2609_29552.existsUnique_mem_and_tendsto_toWeakSpace_of_opial`, `Papers.arxiv_2609_29552.eq_resolvent_convexNormalCone_add_posSemidef_iff`, `Papers.arxiv_2609_29552.resolvent_convexNormalCone_add_posSemidef_one`, `Papers.arxiv_2609_29552.resolvent_convexNormalCone_add_posSemidef`, `Papers.arxiv_2609_29552.resolvent_convexNormalCone_add_zero_one` |
| Section 3.1 (`\label{det}`, Remark 2) | `Papers/arxiv_2609_29552/Convergence.lean` | `Papers.arxiv_2609_29552.tsengSplitMid`, `Papers.arxiv_2609_29552.tsengSplitStep`, `Papers.arxiv_2609_29552.tsengSplitSeq`, `Papers.arxiv_2609_29552.exists_mem_zeroSet_and_tendsto_toWeakSpace_tsengSplitSeq`, `Papers.arxiv_2609_29552.existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_tsengSplitSeq`, `Papers.arxiv_2609_29552.exists_mem_zeroSet_and_tendsto_tsengSplitSeq_of_finiteDimensional`, `Papers.arxiv_2609_29552.exists_mem_zeroSet_and_tendsto_toWeakSpace_of_setResolvent`, `Papers.arxiv_2609_29552.exists_mem_zeroSet_and_tendsto_toWeakSpace_of_varStep`, `Papers.arxiv_2609_29552.exists_step_interval_of_lipschitzWith` |
| Section 3.2 (Theorem 4) | `Papers/arxiv_2609_29552/Convergence.lean` | `Papers.arxiv_2609_29552.existsUnique_mem_zeroSet_of_isSetStronglyMonotone`, `Papers.arxiv_2609_29552.tsengSplitSeq_norm_sub_sq_le_pow_of_isSetStronglyMonotone`, `Papers.arxiv_2609_29552.tsengSplitSeq_norm_sub_le_pow_sqrt_of_isSetStronglyMonotone`, `Papers.arxiv_2609_29552.existsUnique_zeroSet_and_linear_convergence_tsengSplitSeq` |
| Section 4 (`\label{sec5}`, operators & moduli) | `Papers/arxiv_2609_29552/ExampleOperators.lean` | `Papers.arxiv_2609_29552.exampleTrigOp`, `Papers.arxiv_2609_29552.not_isMonotoneOperator_exampleTrigOp`, `Papers.arxiv_2609_29552.isLeast_lipschitzWith_exampleTrigOp`, `Papers.arxiv_2609_29552.example1SumOp`, `Papers.arxiv_2609_29552.isGreatest_isStronglyMonotoneOperator_example1SumOp`, `Papers.arxiv_2609_29552.isLeast_lipschitzWith_example1SumOp`, `Papers.arxiv_2609_29552.exampleStiffDiagOp`, `Papers.arxiv_2609_29552.exampleStiffSumOp`, `Papers.arxiv_2609_29552.existsUnique_zero_exampleStiffSumOp` |
| Section 4 (`\label{sec5}`, Examples 1–4 convergence) | `Papers/arxiv_2609_29552/Examples.lean` | `Papers.arxiv_2609_29552.existsUnique_example1_tseng_linear_convergence`, `Papers.arxiv_2609_29552.existsUnique_example1_classical_tseng_linear_convergence`, `Papers.arxiv_2609_29552.existsUnique_stiffDiag_tseng_convergence`, `Papers.arxiv_2609_29552.existsUnique_example2_tseng_convergence`, `Papers.arxiv_2609_29552.existsUnique_example3_tseng_convergence`, `Papers.arxiv_2609_29552.resolvent_example4SetOp_two`, `Papers.arxiv_2609_29552.existsUnique_example4_tseng_convergence`, `Papers.arxiv_2609_29552.existsUnique_example4_classical_tseng_convergence` |
