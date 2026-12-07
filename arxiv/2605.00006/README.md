# Discrete Quantization on Spherical Geometries (`arXiv:2605.00006`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of the mathematical theory, exact error formulas, uniqueness,
perturbation stability, and linear-time algorithmic constructions from:

> Mrinal Kanti Roychowdhury, *Discrete Quantization on Spherical Geometries: Explicit Models,
> Computations, and Didactic Exposition*, `arXiv:2605.00006`,
> compiled source `Revisioin2.tex`.

All definitions, lemmas, propositions, theorems, examples, and formalization notes repairs live strictly inside
`namespace Papers.arxiv_2605_00006` and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on canonical carriers from `Mathlib` (`Metric.sphere`) and
`PaperLib.Geometry.Sphere.VoronoiComparison` (`Metric.sphericalDist`, `Metric.sphereSetDist`,
`Metric.sphericalVoronoiCell`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
`Revisioin2.tex` of Mrinal Kanti Roychowdhury, *Discrete Quantization
on Spherical Geometries: Explicit Models, Computations, and Didactic Exposition*
(`arXiv:2605.00006`). Each entry cites the exact location in the source manuscript, explains the
mathematical discrepancy, notes the verified repair formalized in `Papers/arxiv_2605_00006/`, and
points to the corresponding compiling counterexample on `UnitSphere2` in
`Papers/arxiv_2605_00006/ErrataCounterexamples.lean` or `Papers/arxiv_2605_00006/Uniqueness.lean`.

---

### 1. Missing block-size factor in Model I formulas and non-constant `n = 1` distortion

- **Source locations**: `Revisioin2.tex:660-672` (Remarks 3.5--3.6 in Section 3), `Revisioin2.tex:720-730`
  (Theorem 4.2.1, Eq. (5)), `Revisioin2.tex:765-789` (Remark 4.2.2, Case `n = 1`),
  `Revisioin2.tex:806-818` (Proposition 4.3.1, Eq. (6)), `Revisioin2.tex:835-847` and
  `Revisioin2.tex:2446-2464` (Example 4.3.3, `N = 12, n = 5` / Example C.1), and `Revisioin2.tex:2375`
  (Appendix B).
- **Note**:
  1. Throughout Section 3, Section 4, Appendix B, and Appendix C.1, the unnormalized block
     distortion is written as
     $$D(s) := \frac{\Delta^2}{12}(s^2 - 1),$$
     which omits a factor of $s$ (the block cardinality). Using the centered square-sum identity
     (Eq. (3), `Revisioin2.tex:495-498`), the true unnormalized squared sum of a
     block of size $s$ around its midpoint is
     $$\widetilde{D}(s) := s \cdot \frac{\Delta^2}{12}(s^2 - 1) = \frac{\Delta^2}{12}\,s(s^2 - 1).$$
     Consequently:
     - In Eq. (5) (`Revisioin2.tex:726`), substituting the unnormalized average expression yields
       $V_{n,2}(P_N) = \frac{\pi^2}{3N}\bigl(\frac{N^2}{n^2}-1\bigr)$, missing a factor of $m = N/n$
       and retaining an extraneous $1/N$; the true circle-constrained value for $n \mid N$ is
       $$V_{n,2}^{\mathrm{eq}}(P_N) = \frac{\pi^2}{3N^2}\!\left(\frac{N^2}{n^2} - 1\right)
       = \frac{\pi^2}{3}\!\left(\frac{1}{n^2} - \frac{1}{N^2}\right).$$
     - In Eq. (6) (`Revisioin2.tex:813`), $V_{n,2}(P_N) = \frac{1}{N}[(n-r)D(m) + rD(m+1)]$
       evaluates at $N = 12, n = 5$ (`m = 2, r = 2, \Delta = \pi/6`) to $25\pi^2/5184$, whereas the
       true optimal equatorial quantization error is
       $$\frac{1}{12}\big[3\widetilde{D}(2) + 2\widetilde{D}(3)\big] = \frac{11\pi^2}{864}.$$
  2. In Remark 4.2.2 (`Revisioin2.tex:766-768`), the source claims for $n = 1$ that
     *"every point on the equator yields the same total distortion and is therefore optimal."* For
     discrete uniform support $P_N$ with $N \ge 2$, discrete rotational symmetry only preserves
     steps of $2\pi/N$, and the unique optimal single equatorial codepoints modulo $2\pi/N$ are the
     $N$ full-arc midpoints $\bigl(\frac{N - 1}{2} + k\bigr)\frac{2\pi}{N}$ ($k \in \mathbb{Z}$):
     when $N$ is even these are the adjacent-sample midpoints (while sample points have an antipodal
     sample at distance $\pi$ and are strictly worse, as witnessed at $N = 2$), whereas when $N$ is
     odd these are the sample points themselves (while adjacent-sample midpoints have an antipodal
     sample at distance $\pi$ and are strictly worse, as witnessed by `modelI_one_pi_strict_suboptimal`).
- **Counterexamples**:
  - `erratum_divisible_formula_false` (`ErrataCounterexamples.lean`): proves for $N = 4, n = 2$
    that `constrainedQuantError equator (equatorSample 4) 2 = Real.pi ^ 2 / 16 < (Real.pi ^ 2 / (3 * 4)) * ((4 / 2)^2 - 1) = Real.pi ^ 2 / 4`.
  - `erratum_nondivisible_formula_false` (`ErrataCounterexamples.lean`): proves for $N = 12, n = 5$
    that `(1 / 12) * (3 * paperBlockDist (π/6) 2 + 2 * paperBlockDist (π/6) 3) = 25 * Real.pi ^ 2 / 5184 < constrainedQuantError equator (equatorSample 12) 5 = 11 * Real.pi ^ 2 / 864`.
  - `erratum_remark43_single_point_not_all_optimal` (`ErrataCounterexamples.lean`): proves for
    $N = 2$ that the midpoint `spherePoint 0 (π / 2)` gives distortion `π² / 4` while `spherePoint 0 0`
    gives distortion `π² / 2`.
- **Formalization**: `modelI_divisible_exact`, `modelI_divisible_exact_inv_sq`,
  `modelI_nondivisible_exact`, `modelI_one_optimal_iff`, and `modelI_one_pi_strict_suboptimal` in
  `ModelI.lean`, and `blockTotalDistEquator` in `Defs.lean` / `BlockEngine.lean`.

---

### 2. Non-convexity of `σ(φ₀, ·)` on `(0, π)` and `σ(φ₀, ·)²` on `[0, π]`

- **Source locations**: Appendix A.1(iii) (`Revisioin2.tex:2217, 2230-2231`), Section 7.2
  (`Revisioin2.tex:1776`), and global convexity appeals for $\sigma(\phi_0, \cdot)^2$ in
  Theorem 5.4.1 (`Revisioin2.tex:1119`), Theorem 6.3.1 (`Revisioin2.tex:1564`), and Section
  8.3 (`Revisioin2.tex:1951`).
- **Note**:
  1. For $\phi_0 \in (0, \pi/2)$, the source states that $\Delta\theta \mapsto \sigma(\phi_0, \Delta\theta)$
     is strictly convex on $(0, \pi)$. In fact, $\frac{d^2}{d(\Delta\theta)^2}\sigma(\phi_0, \Delta\theta) < 0$
     on $(0, \pi)$, so $\sigma(\phi_0, \cdot)$ is **strictly concave** on $[0, \pi]$ (and strictly
     less than $\cos\phi_0 |\Delta\theta|$ for $\Delta\theta \in (0, \pi]$).
  2. The squared distance $\Delta\theta \mapsto \sigma(\phi_0, \Delta\theta)^2$ is strictly convex on
     $[-\pi/2, \pi/2]$, not on all of $(0, \pi)$ or $[0, \pi]$: for $\phi_0 \in (0, \pi/2)$, its
     derivative vanishes at $\Delta\theta = \pi$ while its secant slope between $\pi/4$ and $\pi/2$
     is strictly positive, contradicting convexity near $\pi$.
- **Counterexamples**:
  - `erratum_sigma_not_convex` (`ErrataCounterexamples.lean`): disproves `ConvexOn ℝ (Set.Ioo 0 Real.pi) (sigma φ₀)` for every $\phi_0 \in (0, \pi/2)$.
  - `erratum_sigma_sq_not_convex_on_Ioo_pi` and `erratum_sigma_sq_not_convex_on_Icc_pi`
    (`ErrataCounterexamples.lean`): disprove convexity of `fun t ↦ sigma φ₀ t ^ 2` on `(0, π)` and
    `[0, π]` for every $\phi_0 \in (0, \pi/2)$.
- **Formalization**: `SigmaProperties.lean` proves `strictConcaveOn_sigma` on `[0, π]` and
  `strictConvexOn_sigma_sq_half` on `[-(π / 2), π / 2]`. `SmallCircleOptimality.lean` proves
  exact small-circle block midpoint optimality (`smallCircle_midpoint_le`,
  `smallCircle_midpoint_eq_iff`, `smallCircle_midpoint_eq_iff_full`) and strict discrete
  convexity of `smallCircleBlockDist` (`smallCircleBlockDist_strict_discrete_convex`) across all
  blocks $1 \le s \le N$ using the complementary-angle bound (`sigma_sq_add_pi_sub_lt`), Chebyshev /
  Lagrange trigonometric positivity, and the $(\arcsin x)^2$ power series rather than convexity of
  $\sigma^2$ at $\pi$.

---

### 3. Unconstrained `S²` codepoints vs. circle-constrained codepoints in Models I, II, and III

- **Source locations**: Section 1 (`Revisioin2.tex:227-244`), Model I (`Revisioin2.tex:706-712, 720-730`),
  Model II (`Revisioin2.tex:903-906, 1108-1115`), and Model III (`Revisioin2.tex:1511-1512, 1545-1558`).
- **Note**: Section 1 defines optimal quantization over arbitrary finite codebooks $Q \subset \mathbb{S}^2$
  (`quantError`), whereas Model I specifies codepoints on the equator while Model II and Model III
  apply one-dimensional block formulas without explicitly constraining $Q$ to the supporting latitude
  circle(s). Without that constraint:
  - In Model I with $N \ge 3$ and $n = 1$, a single codepoint at the north pole yields distortion
    $\pi^2/4$, strictly smaller than the equatorial minimum $\ge 8\pi^2/27$.
  - In Model III with $\phi_0 \in (0, \pi/2)$, $N = 2$, $n = 1$, the north pole yields distortion
    $(\pi/2 - \phi_0)^2 < \sigma(\phi_0, \pi/2)^2$.
  - In Model II with $\phi_0 \in (0, \pi/2)$, $M = 2$, $n = 2$, placing the two codepoints at the
    north and south poles yields distortion $(\pi/2 - \phi_0)^2 < \frac{1}{2} S(2, \phi_0)$ (and
    strictly less than `constrainedQuantError (twoSmallCircles φ₀)` for $\phi_0 \in (\pi/4, \pi/2)$).
- **Counterexamples**:
  - `erratum_modelI_unconstrained_strict_lt` (`N ≥ 3`, `n = 1`),
  - `erratum_modelIII_unconstrained_strict_lt` (`φ₀ ∈ (0, π/2)`, `N = 2, n = 1`),
  - `erratum_modelII_unconstrained_lt_formula` and `erratum_modelII_unconstrained_strict_lt`
    (`M = 2, n = 2`) in `ErrataCounterexamples.lean`.
- **Formalization**: Model I--III theorems in `ModelI.lean`, `ModelIIAndIII.lean`, `Uniqueness.lean`,
  `Stability.lean`, and `Algorithms.lean` explicitly state circle-constrained quantization errors
  `constrainedQuantError equator`, `constrainedQuantError (smallCircle φ₀)`, and
  `constrainedQuantError (twoSmallCircles φ₀)`.

---

### 4. Model II antipodal parity, odd budgets, cross-circle Voronoi cells, and global uniqueness

- **Source locations**: Section 5.1--5.4 (`Revisioin2.tex:906, 991-1122`, Proposition 5.3.1,
  Theorem 5.4.1), and Section 8.1 (`Revisioin2.tex:1879-1885`, Proposition 8.2).
- **Note**:
  1. **Odd `M` breaks antipodal symmetry of the support**: Section 5.1 (`Revisioin2.tex:906`) places
     the same longitudes $2\pi j / M$ ($j = 0, \dots, M-1$) on both $+\phi_0$ and $-\phi_0$, and
     Section 5.2 claims $P_N = P_N \circ (-\mathrm{id})$. For $\phi_0 \in (0, \pi/2)$, the sample
     set is antipodally invariant if and only if $M$ is even (`twoCircleSample_antipodal_iff`),
     though it is always symmetric under equatorial reflection $(x, y, z) \mapsto (x, y, -z)$
     (`twoCircleSample_neg_lat_symm`).
  2. **Symmetry reduction and odd `n`**: The argument $Q^\pm := Q \cup (-Q)$ (`Revisioin2.tex:1008`)
     can double the cardinality of an $n$-point codebook from $n$ to $2n$, violating $|Q^\pm| \le n$;
     and when $n$ is odd, the $n$-th point is not redundant (increasing $n = 2$ to $n = 3$ strictly
     reduces distortion).
  3. **Cross-circle optimality at small latitudes**: The proof of Proposition 5.3.1
     (`Revisioin2.tex:1061-1088`) compares a sample point $x^+(\theta)$ only to $q^+(\theta_0)$ and
     its *same-longitude* southern point $q^-(\theta_0)$, overlooking antipodal pairing $q^-(\theta_0 + \pi)$
     or general cross-circle points. When $\phi_0 \in [0, \pi/4]$, cross-circle Voronoi assignments
     can strictly beat all non-crossing codebooks as well as the formula $\frac{k}{M} S(M/k, \phi_0)$:
     at $\phi_0 = \pi/6, M = 2, n = 2$, the cross-circle antipodal codebook
     `{spherePoint (π/6) 0, spherePoint (-π/6) π}` achieves distortion $\le \pi^2/18 < \arccos(1/4)^2$.
     Same-circle Voronoi separation holds unconditionally across general codebooks in
     `twoSmallCircles φ₀` under the sufficient latitude regime $\phi_0 \in (\pi/4, \pi/2)$ (or under
     an explicit non-crossing constraint for general $\phi_0 \in (0, \pi/2)$).
  4. **Global dihedral uniqueness without antipodal symmetry (Proposition 8.2)**: Even when
     $\phi_0 \in (\pi/4, \pi/2)$, $M$ is even, $k \mid M$, and $m = M/k \ge 2$, the upper and lower
     circles decouple completely (`modelII_no_cross_circle_of_gt_pi_div_four`), so rotating the
     southern circle's $k$-point regular codebook independently by one sample step $2\pi/M$ leaves
     the total distortion optimal while exiting the global dihedral orbit of any antipodal codebook.
     Global dihedral uniqueness in Model II therefore requires either per-circle independent dihedral
     motions (`modelII_divisible_unique_per_circle`) or restricting to antipodally symmetric
     codebooks $Q = -Q$ (`modelII_divisible_antipodal_unique_up_to_rotation`).
- **Counterexamples**:
  - `erratum_modelII_odd_M_not_antipodal`,
  - `erratum_modelII_odd_n_not_redundant`,
  - `erratum_modelII_antipodal_closure_exceeds_budget`,
  - `erratum_modelII_small_lat_nocross_and_formula_false` in `ErrataCounterexamples.lean`, and
  - `modelII_divisible_independent_shift_optimal` in `Uniqueness.lean`.
- **Formalization**: `twoCircleSample_neg_lat_symm`, `twoCircleSample_antipodal_iff`,
  `modelII_no_cross_circle_of_gt_pi_div_four`, `modelII_divisible_exact`, and
  `modelII_nocross_exists_optimal` in `ModelIIAndIII.lean`; `modelII_divisible_unique_per_circle`
  and `modelII_divisible_antipodal_unique_up_to_rotation` in `Uniqueness.lean`.

---

### 5. Block-bound span condition, omitted `4 / π²` factor, and fixed-`n` `M → ∞` asymptotic

- **Source locations**: Lemma 5.5.1 (`Revisioin2.tex:1149-1159`), Eq. (12)
  (`Revisioin2.tex:1270`), and Eq. (18) (`Revisioin2.tex:1365-1368`).
- **Note**:
  1. Lemma 5.5.1 (`Revisioin2.tex:1150`) assumes only $\Delta > 0$ and $s \ge 2$, yet
     the proof substitutes $|\sin(\Delta\theta/2)| \ge \frac{2}{\pi}|\Delta\theta/2|$ which requires
     $|\Delta\theta_j| \le \pi$, i.e., $(s - 1)\Delta \le 2\pi$. Without this span condition, at
     $\phi_0 = 0, s = 2, \Delta = 4\pi$ the block distortion vanishes while the stated lower bound is
     $16$.
  2. Equation (12) (`Revisioin2.tex:1270`) omits the factor $\frac{4}{\pi^2}$ from its
     uniform lower bound, asserting $\cos^2\phi_0\,\frac{\Delta^2}{12}(m^2-1) \le \frac{1}{m}S(m,\phi_0)$.
     Because $\sigma(\phi_0, t) < \cos\phi_0 |t|$ on $(0, \pi]$ for every $\phi_0 \in (0, \pi/2)$,
     the omitted factor strictly reverses the inequality for every $\phi_0 \in (0, \pi/2)$, $\Delta > 0$,
     and $s \ge 2$ with $(s - 1)\Delta \le 2\pi$.
  3. Equation (18) (`Revisioin2.tex:1365-1368`) states
     $V_{n,2}(P_N; \phi_0) = \cos^2\phi_0 \cdot \frac{4\pi^2}{3n^2} + O(M^{-2})$ as $M \to \infty$
     for fixed $n = 2k$. In that limit, $m = M/k \to \infty$ spans the entire circle ($m\Delta = 2\pi$),
     so the small-angle approximation $\sigma(\phi_0, t)^2 = \cos^2\phi_0 t^2 + O(t^4)$ breaks down:
     for fixed $n = 2$ ($k = 1$) and $\phi_0 = \pi/3$,
     $V_{2,2}(P_{2M}; \pi/3) \le \frac{1}{M} S(M, \pi/3) \le \frac{\pi^2}{18} < \frac{\pi^2}{12}
     = \cos^2(\pi/3)\cdot \frac{4\pi^2}{3\cdot 2^2}$
     for every $M \ge 1$. The true asymptotic regime is **simultaneous** growth $k \to \infty$ with
     $k \mid M$ (yielding error $\cos^2\phi_0 \cdot \frac{4\pi^2}{3n^2} + O(k^{-4})$, uniform in $M$).
- **Counterexamples**:
  - `erratum_boundsBlock_unbounded_span`,
  - `erratum_eq572_reversed_inequality`, and
  - `erratum_eq578_fixed_n_asymptotic_false` in `ErrataCounterexamples.lean`.
- **Formalization**: `smallCircleBlockDist_global_bounds` (requiring `(s - 1) * Δ ≤ 2π` and
  keeping `4 / π²`), `smallCircleBlockDist_asym_bounds` in `SigmaProperties.lean`, and
  `modelII_large_k_asymptotic` in `ModelIIAndIII.lean`.

## Source & Attribution

- **Title**: *Discrete Quantization on Spherical Geometries: Explicit Models, Computations, and Didactic Exposition*
- **Author(s)**: Mrinal Kanti Roychowdhury
- **Copyright**: Copyright © 2026 Mrinal Kanti Roychowdhury (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.00006 (`arXiv:2605.00006v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered source scope**: Every formalizable mathematical definition, lemma, proposition,
  theorem, corollary, worked example, and algorithmic specification in Sections 1--8 and
  Appendices A--D of `Revisioin2.tex`. Discrepancies in the
  source manuscript are documented with compiling counterexamples and amended statements (see
  `## Formalization Notes`).
- **Exclusions**: Purely expository motivation, schematic TikZ diagrams (Figures 1--2),
  the numerical `pgfplots` curve in Section 7, and
  Python floating-point syntax in Appendix D (replaced by the exact real-valued mathematical
  definitions and proofs in `Algorithms.lean`) are not formalized as visual figures or floating-point
  code.

## Module Architecture

| Module | Source Sections / Results | Key Results |
|:--- |:--- |:--- |
| `Papers.arxiv_2605_00006.Defs` | Sections 1--6, Definition 2.3 | `UnitSphere2`, `spherePoint`, `sigma`, `smallCircle`, `equator`, `twoSmallCircles`, `discreteDistortion`, `constrainedQuantError`, `quantError`, uniform sample supports, block functionals, `rotateZ`, `reflectXZ` |
| `Papers.arxiv_2605_00006.SigmaProperties` | Section 7.2, Remark 2.4, Eq. (3), Lemma 5.5.1, Remark 5.6, Propositions 6.5--6.6, Appendix A | Arcsine identity `sigma_eq_two_arcsin`, monotonicity, strict concavity `strictConcaveOn_sigma`, strict convexity of `σ²` on `[-π/2, π/2]`, complementary-angle inequality `sigma_sq_add_pi_sub_lt`, `O(\|Δθ\|³)` / `O(Δθ⁴)` bounds, `sum_centered_sq`, global and small-angle block bounds |
| `Papers.arxiv_2605_00006.BlockEngine` | Section 3 (Lemma 3.2), Appendix B | Quadratic block-midpoint identity, `strictConvexOn_blockAvgSq`, `IsStrictlyDiscreteConvexOn`, general smoothing principle (`smoothing_min_sum`, `smoothing_eq_iff`), `circleDist`, circular Voronoi contiguity `sphericalVoronoiCell_inter_sample_is_cyclicBlock`, `blockShiftCost` second-difference and lattice-dominance theorems |
| `Papers.arxiv_2605_00006.SmallCircleOptimality` | Sections 5--6 block optimality | `smallCircle_blockShift_strictMonoOn`, `smallCircle_midpoint_le`, `smallCircle_midpoint_eq_iff`, `smallCircle_midpoint_eq_iff_full`, `smallCircleBlockDist_strict_discrete_convex` for all `φ₀ ∈ [0, π / 2)` and `1 ≤ s ≤ N` |
| `Papers.arxiv_2605_00006.ModelI` | Section 4 (Theorem 4.2.1, Remark 4.2.2, Proposition 4.3.1, Example 4.3.3), Appendix B / C.1 | Repaired divisible and non-divisible equatorial quantization error formulas, `equatorRegularCodebook`, extreme cases `n ≥ N` and `n = 1` (`modelI_one_optimal_iff`), `N = 12, n = 5`, `N = 15, n = 4` |
| `Papers.arxiv_2605_00006.ModelIIAndIII` | Sections 5--6 (Proposition 5.3.1, Theorem 5.4.1, Theorem 6.3.1), Examples C.2--C.3 | Model III exact divisible/non-divisible errors, `smallCircleRegularCodebook`, equatorial reduction, `modelIII_strictAnti_latitude`; Model II symmetry (`twoCircleSample_antipodal_iff`), non-crossing separation for `φ₀ ∈ (π/4, π/2)`, exact error `modelII_divisible_exact`, uniform `O(k⁻⁴)` large-`k` asymptotic `modelII_large_k_asymptotic`, `M = 24, n = 6` |
| `Papers.arxiv_2605_00006.Uniqueness` | Section 8.1 (Proposition 8.2) | `dihedralAct`, geodesic invariance, exact dihedral optimality and lattice-rotation uniqueness for Models I and III, per-circle uniqueness and antipodal uniqueness in Model II (`modelII_divisible_antipodal_unique_up_to_rotation`), independent-shift non-uniqueness without antipodality |
| `Papers.arxiv_2605_00006.Stability` | Section 8.2 (Proposition 8.5) | Global `2π`-Lipschitz continuity (`abs_constrainedQuantError_sub_le`), perturbation continuity, perturbed Voronoi contiguity `perturbed_smallCircle_voronoi_contiguous`, equatorial midpoint uniqueness, `O(L²)` midpoint bound, and `ε-δ` minimizer stability `smallCircle_perturbed_block_minimizer_tendsto` |
| `Papers.arxiv_2605_00006.Algorithms` | Sections 8.3--8.4, Appendix D | `algoBlockDist`, `algoOneCircleError`, `algoTwoCircleError`, `algoBlockSize`, `algoBlockOffset`, `algoOneCircleCodebook`, `algoTwoCircleCodebook`, exact error agreement, boundary cases, and codebook optimality proofs |
| `Papers.arxiv_2605_00006.ErrataCounterexamples` | See `## Formalization Notes` | 17 compiling counterexamples on `UnitSphere2` witnessing every documented discrepancy in `arXiv:2605.00006` |
| `Papers.arxiv_2605_00006` | Root module | Re-exports all 10 submodules above |
