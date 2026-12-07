# Formalization of `arXiv:2608.11921`: Products of Two Integers Avoiding Perfect Powers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source evaluated: Quan-Hui Yang and Lilu Zhao, *Products of Two Integers Avoiding Perfect Powers*,
[`arXiv:2608.11921v1`](https://arxiv.org/abs/2608.11921) (`YangZhao20260810.tex`,
submitted `2026-08-12`, updated `2026-08-13`).

### Summary

All theorem, proposition, lemma, and corollary statements in the paper (Theorem 1.1,
Problem 1 / FJKPS Problem 35, Problem 2 / FJKPS Problem 34, Theorem 1.2, Corollary 1.3,
Corollary 1.4, Lemma 2.1, Proposition 2.2, Lemma 3.1, Lemma 3.2, Lemma 3.3,
Lemma 4.1, Lemma 4.2, and Proposition 4.3)
hold unconditionally as stated.

One proof-step discrepancy occurs in the proof of Lemma 4.1 (Section 4,
`YangZhao20260810.tex:546`) regarding the support and continuity domain of the two-height fiber
measure $h(s, t)$.

---

### 1. Nonnegative Fiber Image and Continuity on $[0, 1]^2$ (`YangZhao20260810.tex:546`)

- **Location**: Section 4, Proof of Lemma 4.1 (`YangZhao20260810.tex:546`).
- **Source statement**: For $T\mathbf{y} = \bigl(\sum_{j=1}^{d-1} j y_j,\, \sum_{j=1}^{d-1} (d-j) y_j\bigr)$
  and $h(s, t) := \mathcal{H}^{d-3}\{\mathbf{y} \in \mathbb{R}_{\ge 0}^{d-1} : A\mathbf{y} = s,\ B\mathbf{y} = t\}$,
  the text writes:
  > Note that $[0,1]^2$ is contained in the image of $T$. Indeed, $[0,1]^2 \subseteq \{T\mathbf{y} : \mathbf{y} \in [0,1]^n\}$. Therefore, by the box spline theorem, the function $h(s,t)$ is continuous on $[0,1]^2$ for $d \ge 4$. In fact, for $d = 3$, the map $T$ is invertible and $h \equiv 1$ on $[0,1]^2$.

#### Note

1. **Image containment on $[0, 1]^2$ fails for all $d \ge 3$**: For every $1 \le j \le d - 1$ we have
   $d - j \ge 1 > 0$, so any $\mathbf{y} \in \mathbb{R}_{\ge 0}^{d-1}$ with
   $(T\mathbf{y})_1 = \sum_{j=1}^{d-1} (d - j) y_j = 0$ must satisfy $y_j = 0$ for all $j$, forcing
   $(T\mathbf{y})_0 = 0$. More generally, the nonnegative image $T(\mathbb{R}_{\ge 0}^{d-1})$ is the
   proper cone $\{(s, t) \in \mathbb{R}_{\ge 0}^2 : \tfrac{1}{d-1} s \le t \le (d - 1) s\}$. Thus
   $(1, 0) \in [0, 1]^2$ does not belong to $T(\mathbb{R}_{\ge 0}^{d-1})$ (nor to $T([0, 1]^{d-1})$)
   for any $d \ge 3$.
2. **Fiber measure $h$ on $[0, 1]^2$ for $d = 3$**: When $d = 3$, $T(y_1, y_2) = (y_1 + 2 y_2, 2 y_1 + y_2)$
   is linear and invertible on $\mathbb{R}^2$, so $h(s, t)$ is the indicator function of the cone
   $T(\mathbb{R}_{\ge 0}^2) = \{(s, t) : \tfrac{1}{2} s \le t \le 2 s\}$, not the constant function $1$
   on $[0, 1]^2$. In particular, $h(1, 0) = 0$ and $h(1, 1/4) = 0$ (and likewise $h(1/2, 1/8) = 0$
   inside $(0, 1)^2$), whereas $h(1, 1) = 1$, and $h$ is discontinuous along the cone boundary rays
   $t = \tfrac{1}{2} s$ and $t = 2 s$ inside $[0, 1]^2$.

#### Verified Lean 4 Counterexamples

Formalized in `Papers/arxiv_2608_11921/VolumeRegion.lean` on the canonical Euclidean two-height map
`twoHeightLin` and Hausdorff fiber measure `twoHeightFiberMeasure`:

- `Papers.arxiv_2608_11921.not_mem_image_twoHeightLin_nonneg`: for every `3 ≤ d`, `(1, 0)` does
  not lie in `twoHeightLin d '' {y | ∀ j, 0 ≤ y j}`.
- `Papers.arxiv_2608_11921.twoHeightFiberMeasure_three_one_zero`:
  `twoHeightFiberMeasure 3 1 0 = 0`.
- `Papers.arxiv_2608_11921.twoHeightFiberMeasure_three_one_quarter`:
  `twoHeightFiberMeasure 3 1 (1 / 4) = 0`.
- `Papers.arxiv_2608_11921.twoHeightFiberMeasure_three_one_one`:
  `twoHeightFiberMeasure 3 1 1 = 1`.

#### Resolution

The coarea integral identity in `YangZhao20260810.tex:551–576` remains exact for all $d \ge 3$ when
$h(s, t)$ is extended by zero off the image cone $T(\mathbb{R}_{\ge 0}^{d-1})$ (matching
$\mathcal{H}^{d-3}(\emptyset) = 0$). Taking the limit $L = \log X \to \infty$ by dominated
convergence requires only:

1. Borel measurability of $(s, t) \mapsto h(s, t)$
   (`Papers.arxiv_2608_11921.measurable_twoHeightFiberMeasure`),
2. uniform boundedness of $h(s, t)$ on the quadrant $\{s \le 1, t \le 1\}$
   (`Papers.arxiv_2608_11921.exists_twoHeightFiberMeasure_le`), and
3. continuity of $h$ specifically at the corner point $(1, 1)$
   (`Papers.arxiv_2608_11921.tendsto_twoHeightFiberMeasure_one_one`),
   which holds unconditionally for every $d \ge 3$ because $(1, 1) = T\bigl(\frac{2}{d(d-1)}, \dots, \frac{2}{d(d-1)}\bigr)$
   lies strictly in the interior of $T(\mathbb{R}_{\ge 0}^{d-1})$.

Lemma 4.1 (`Papers.arxiv_2608_11921.tendsto_volume_twoHeightRegion_div`) is thereby proved
unconditionally in full generality for all $d \ge 3$.

## Source & Attribution

- **Title**: *Products of Two Integers Avoiding Perfect Powers*
- **Authors**: Quan-Hui Yang and Lilu Zhao
- **Source**: [`arXiv:2608.11921v1`](https://arxiv.org/abs/2608.11921) (`YangZhao20260810.tex`,
  submitted `2026-08-12`, updated `2026-08-13`, arXiv `math.CO`)
- **Copyright**: Copyright © 2026 Quan-Hui Yang and Lilu Zhao (retained under the source license)
- **Source License**: Creative Commons Attribution 4.0 International
  ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); legal text at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Per Section 5 of CC BY 4.0
  ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the original source material
  is provided as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2608_11921/`, the
  umbrella module `Papers/arxiv_2608_11921.lean`, and this documentation (`README.md`)
  are an AI-generated Lean 4 formalization adapted from the source preprint (mathematical
  statements and proofs translated and formalized in Lean 4, licensed under Apache-2.0), including
  an independent dominated-convergence repair for one proof-step discrepancy documented in
  `## Formalization Notes`.
- **Non-Endorsement**: No endorsement by the original authors or by arXiv is implied.

## Scope

- **Scope**: Complete, unconditional formalization of all definitions, lemmas, propositions,
  theorems, and corollaries in the compiled LaTeX source (`YangZhao20260810.tex`, Sections 1–5),
  including explicit seven-digit decimal enclosures for $C_3$ and $C_4$ in Corollaries 1.3 and 1.4.
- **Formalization notes**: One proof-step discrepancy at `YangZhao20260810.tex:546` (image containment on
  $[0, 1]^2$ and $h \equiv 1$ for $d = 3$) is verified with Lean counterexamples and repaired
  unconditionally; see `## Formalization Notes`.

## Module Overview

- **Umbrella export**: `Papers/arxiv_2608_11921.lean` (`Papers.arxiv_2608_11921`).
- **[`Defs.lean`](Papers/arxiv_2608_11921/Defs.lean)** (Sections 1–2, Eqs. `(1.3)`–`(1.4)`, `(1.7)`, `(2.1)`–`(2.6)`, `(2.8)`):
  `isTrivialPowerSolution`, `NoDistinctPowerProd`, `NoNontrivialPowerProd`,
  `powerAvoidMaxDistinct` ($F_{k,d}(n)$), `powerAvoidMaxRepeat` ($f_{k,d}(n)$),
  `fjkpsProblem35`, `fjkpsProblem34`, `IsDFree`, `dfreeKernel`, `compKernel`, `kernelCriterion`
  (Lemma 2.1), `kernelOrbit`, `boundedPairKernelCount` ($K_d(X)$),
  `selfCompKernelCount` ($E_d(X)$), exact identities (Proposition 2.2, `(2.5)`–`(2.6)`, `(2.8)`,
  `(1.7)`), `twoHeightPolytope` ($\mathcal{P}_d$), `twoHeightJacobian` ($J_d$), `alphaConst`
  ($\alpha_d$), and `twoHeightRegion` ($\mathcal{R}_d(X)$, `(4.1)`).
- **[`DyadicBounds.lean`](Papers/arxiv_2608_11921/DyadicBounds.lean)** (Section 2 kernel factorization & Section 3):
  Unique $d$-free kernel tuple factorization (`dfreeTupleProd`, `dfreeTupleCompProd`,
  `dfreeKernelTupleEquiv`), box-sieve specialization (`boxSieve_twoHeight`, Lemma 3.1),
  and dyadic exponent-vector counting and tail bounds (`sum_dyadicExponentFinset_le_H`,
  Lemma 3.2; `sum_dyadicExponentFinset_le`, Lemma 3.3;
  `card_dyadicVectors_sum_eq`, `card_dyadicVectors_sum_eq_coord_lt`).
- **[`VolumeRegion.lean`](Papers/arxiv_2608_11921/VolumeRegion.lean)** (Section 4, Lemma 4.1):
  Two-height linear map `twoHeightLin`, Gram determinant & normal Jacobian
  `normalJacobian_twoHeightLin` (`(4.5)`), Hausdorff fiber measure
  `twoHeightFiberMeasure`, `YangZhao20260810.tex:546` counterexamples, uniform bound and continuity
  at $(1, 1)$, and volume asymptotics `tendsto_volume_twoHeightRegion_div` (`(4.2)`).
- **[`CoordinateBoundary.lean`](Papers/arxiv_2608_11921/CoordinateBoundary.lean)** (Section 4, Lemma 4.2):
  Small-coordinate volume $V_{d,\varepsilon}(X)$ (`smallCoordTwoHeightVolume`) and integer count
  $N_{d,\varepsilon}(X)$ (`smallCoordTwoHeightIntCount`) bounds and limits
  (`tendsto_limsup_smallCoordTwoHeightVolume_div`, `tendsto_limsup_smallCoordTwoHeightIntCount_div`,
  `(4.6)`).
- **[`KernelAsymptotics.lean`](Papers/arxiv_2608_11921/KernelAsymptotics.lean)** (Section 4, Proposition 4.3):
  Uniform upper bound `exists_boundedPairKernelCount_le` (`(4.8)`), multiplicative-box
  sandwich covering around the central region $D_\varepsilon(X)$ (`centralTwoHeightRegion`), and
  main kernel asymptotic `tendsto_boundedPairKernelCount_div` (`(4.7)`).
- **[`ExplicitConstants.lean`](Papers/arxiv_2608_11921/ExplicitConstants.lean)** (`(1.6)`, Sections 5.1–5.2):
  Leading asymptotic constant `mainAsympConst` ($C_d$), exact polytope and Euler-product formulas
  for $d = 3$ and $d = 4$ (`mainAsympConst_three`, `mainAsympConst_four`), and seven-digit decimal
  enclosures (`mainAsympConst_three_bounds`: $0.7075209 < C_3 < 0.7075210$;
  `mainAsympConst_four_bounds`: $0.0944883 < C_4 < 0.0944884$).
- **[`MainTheorem.lean`](Papers/arxiv_2608_11921/MainTheorem.lean)** (Sections 1 & 5):
  `main_theorem` (Theorem 1.2, `(1.5)`, `(1.6)`, `(1.7)`), `fjkpsProblem35_true`
  (Problem 1 / FJKPS Problem 35), `eventually_fjkps_d3_bounds` (Theorem 1.1),
  `corollary_d3` (Corollary 1.3), `not_fjkpsProblem34_two` (Problem 2 / FJKPS Problem 34 for
  $k = 2, d \ge 4$), and `corollary_d4` (Corollary 1.4).

### Supporting Reusable Infrastructure

- `PaperLib.MeasureTheory.Integral.LinearCoarea`: Coordinate-free normal Gram operator
  $T \circ T^*$, normal Jacobian $\sqrt{\det(T \circ T^*)}$, orthogonal restriction isomorphism
  $(\ker T)^\perp \simeq_{\mathbb{R}} F$, and the linear coarea formula for Lebesgue, real-volume,
  and Bochner integration.
- `PaperLib.NumberTheory.Sieve.SquarefreeBox`: General-$q$ squarefree tuple sieve in
  multiplicative scaling boxes $\prod_{i=1}^q (A_i, \lambda A_i]$, local congruence counts
  $\rho_q(m)$, and convergence of $\Delta_q = \prod_p (1 - 1/p)^q (1 + q/p)$.
