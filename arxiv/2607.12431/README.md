# Local Maxima of the Entrywise $\ell_4$ Norm on the Orthogonal Group (`arXiv:2607.12431v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Local Maxima of the Entrywise $\ell_4$ Norm on the Orthogonal Group*
- **Author(s)**: Dian Jin
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2607.12431 (`arXiv:2607.12431v2`); arXiv eess.SP (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, main theorems, analytic and algebraic proofs, and
edge-case checks of `arXiv:2607.12431v2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no `sorry`s, no custom axioms, and no external
postulates.

Specifically, for every dimension $r \ge 1$ (and generalizing verbatim to $r : \mathbb{N}$), the
formalization establishes the complete local-maximality landscape of the entrywise fourth-power
objective
$$f_r(Q) = \|Q\|_4^4 = \sum_{i,j=1}^r q_{ij}^4, \qquad Q \in \mathrm{O}(r),$$
inside `namespace Papers.arxiv_2607_12431`:

1. **Global optimality and strict local maximality of signed permutations**:
   $f_r(Q) \le r$ for all $Q \in \mathrm{O}(r)$, with equality if and only if $Q$ is a signed
   permutation matrix; moreover, every signed permutation is a strict local maximizer on
   $\mathrm{O}(r)$ (vacuously an isolated-point strict maximum when $r = 1$).
2. **First- and second-order Riemannian calculus on $\mathrm{O}(r)$**:
   Every exponential curve $t \mapsto Q \exp(t\Omega)$ with skew-symmetric $\Omega^\top = -\Omega$
   remains in $\mathrm{O}(r)$; $Q$ is first-order stationary if and only if
   $A(Q) = Q^\top Q^{\circ 3}$ is symmetric; at stationary points,
   $\left.\frac{d^2}{dt^2} f_r(Q \exp(t\Omega))\right|_{t=0} = 4 \mathcal{H}_Q(\Omega)$ with
   second-order Taylor remainder $o(t^2)$, yielding the local-maximum obstruction
   $\mathcal{H}_Q(\Omega) \le 0$.
3. **Maximum-entry orthostochastic pivot and block peeling**:
   $M = Q^{\circ 2}$ is doubly stochastic; for any $(i, j)$ with $q_{ij}^2 < 1$, the rank-two
   skew-symmetric pivot direction $\Omega = x v^\top - v x^\top$ satisfies the exact identity
   $\mathcal{H}_Q(\Omega) = N_{ij}(M) / (1 - M_{ij})$; at a maximum entry $m = M_{ij} \in (0, 1)$,
   $\mathcal{H}_Q(\Omega) \ge 3m(1 - m)$ when $m \ge 1/3$ and
   $\mathcal{H}_Q(\Omega) \ge m(1 + 3m)$ when $m \le 1/3$; removing unit entries ($q_{ij}^2 = 1$)
   via singleton block peeling and lifting gives an explicit rank-two skew-symmetric direction
   `escapingDirection Q` with strictly positive second variation and strict local ascent whenever
   $Q \in \mathrm{O}(r)$ is stationary and not a signed permutation.
4. **Edge cases and concrete witnesses**:
   Covers $r = 1$ ($\mathrm{O}(1) = \{1, -1\}$), $r = 2$ planar rotations
   $f_2(R_\theta) = 2(\cos^4\theta + \sin^4\theta)$ and the $\theta = \pi/4$ ascent witness,
   arbitrary normalized real Hadamard matrices $Q = r^{-1/2} H$ ($r > 1$) with
   $\mathcal{H}_Q(\Omega) = 4/r > 0$, concrete Hadamard witnesses at $r = 2$ ($m = 1/2 \ge 1/3$)
   and $r = 4$ ($m = 1/4 \le 1/3$), a reducible $r = 3$ block-peeling witness $(1) \oplus (2^{-1/2} H_2)$,
   and an $r = 8$ Householder witness $I_8 - \frac{1}{4} J_8$ whose coordinate Givens second
   derivatives are all $-1/2 < 0$ while `escapingDirection` gives strictly positive curvature.

## Section-to-Module Mapping

| Paper section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Notation & Sec. 1, 3, 6.4, 7(a) | [`Objective.lean`](Papers/arxiv_2607_12431/Objective.lean) | `entrywiseSq`, `entrywiseCube`, `l4FourthPower`, `IsSkewSymm`, `stationarityMatrix`, `riemannianHessian`, `IsSignedPermutation`, `orthogonalGroup_fin_one_eq`, `l4FourthPower_le_card`, `l4FourthPower_eq_card_iff`, `IsStrictLocalMaxOn`, `isStrictLocalMaxOn_l4FourthPower_of_isSignedPermutation` |
| Sec. 4, 5, 6.3–6.4 | [`Calculus.lean`](Papers/arxiv_2607_12431/Calculus.lean) | `mul_exp_smul_mem_orthogonalGroup`, `IsStationary`, `isStationary_iff_isSymm`, `isLocalMaxOn_imp_isStationary`, `secondDeriv_l4FourthPower_curve_zero`, `iteratedDeriv_two_l4FourthPower_curve_zero`, `l4FourthPower_curve_taylor`, `not_isLocalMaxOn_of_isStationary_of_riemannianHessian_pos`, `givensRot`, `givens_first_deriv`, `givens_second_deriv` |
| Sec. 6, 6.1–6.3, 7(c)–(e) | [`Pivot.lean`](Papers/arxiv_2607_12431/Pivot.lean) | `entrywiseSq_mem_doublyStochastic`, `pivotDirection`, `rank_pivotDirection`, `riemannianHessian_pivotDirection`, `riemannianHessian_pivotDirection_ge_of_one_third_le`, `riemannianHessian_pivotDirection_ge_of_le_one_third`, `singleton_block_peel`, `blockLift`, `escapingDirection`, `exists_escaping_direction_of_not_isSignedPermutation` |
| Sec. 1, 3, 7(a)–(g) | [`MainTheorem.lean`](Papers/arxiv_2607_12431/MainTheorem.lean) | `complete_local_maximum_classification`, `isLocalMaxOn_l4FourthPower_iff_isSignedPermutation`, `escapingDirection_strict_ascent`, `fin_one_classification`, `rot2`, `exists_signedPerm_mul_rot2_of_mem_orthogonalGroup`, `isLocalMaxOn_rot2_iff`, `rot2_pi_div_four_ascent`, `normalizedHadamard_riemannianHessian`, `hadamard2`, `hadamard4`, `peelWitness3`, `pairwiseStableWitness8` |

## Building

```bash
lake build
```
