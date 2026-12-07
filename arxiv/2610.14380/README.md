# Formalization of *Lattices with Large Kissing Number from Local Density* (`arXiv:2610.14380`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Huck Bennett, Minki Hhan, Zihan Li, and Noah Stephens-Davidowitz,
*"Lattices with Large Kissing Number from Local Density"* (`arXiv:2610.14380`, dated `2026-10-09`,
compiled source `26-10-09.tex`).

## Source & Attribution

- **Title**: *Lattices with Large Kissing Number from Local Density*
- **Author(s)**: Huck Bennett, Minki Hhan, Zihan Li, Noah Stephens-Davidowitz
- **Copyright**: Copyright © 2026 Huck Bennett, Minki Hhan, Zihan Li, Noah Stephens-Davidowitz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.14380 (`arXiv:2610.14380v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Preprint hypotheses (Section 4.2 & Appendix C)**: Results depending on Daqing Wan's
  unrefereed preprint *NP-hardness of SVP in Euclidean Space* (`arXiv:2603.27398`, 2026,
  Theorem 6.3(2) and Eq. (6.3.2)) take explicit canonical `Prop` hypothesis binders
  `WanBinaryCosetEventuallyGeHypothesis` and `WanBinaryCosetTwoMulBoundHypothesis` defined in
  `CraigConstruction.lean` (building on
  `PaperLib.NumberTheory.IntegralLattice.ReedSolomonLattice.WanDensity`):
  - `wan_rsLattice_local_density` (`thm:locally dense construction`)
  - `wan_rsLattice_endpoint_refinement` (`cor:refinement of wan` / Appendix C, proved
    unconditionally from `WanBinaryCosetTwoMulBoundHypothesis` in `WanDensity`)
  - `wan_craigLattice_isExactLocallyDense` (`thm: Wan locally dense to Craig`)
  - `wan_explicit_craigLattice_kissingNumber_ge`,
    `wan_explicit_craigLattice_kissingNumber_ge_polyTime` (`cor:explicit-construction`,
    including deterministic $\mathrm{poly}(q)$-time construction of the integer basis matrix)
  - `wan_explicit_maxKissingNumber_eventually_ge`,
    `wan_explicit_maxKissingNumber_eventually_ge_polyTime` (all-$n$ deterministic
    $\mathrm{poly}(n)$-time padded construction, Remark 4.8)
  - All other main results—including Theorem 1.1(1) via Craig lattices, Theorem 1.1(2) via
    Hadamard-rotated $D_{2^k}$ direct sums, the equivalence
    $\kappa_p(n)/2 < N_p(n) \le \kappa_p(n+1)$, both $q \nmid s$ and $q \mid s$ regimes of
    sparsification, and the $\mathbb{Z}^n$ construction for $p > p_0$ together with the
    numerical enclosure $|p_0 - 2.1397| < 0.00005$—are proved unconditionally under
    standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Outside mathematical scope**:
  - `Gap-ETH`/`SETH` hardness implications and randomized $\mathrm{poly}(n)$-time remarks in
    Section 1.1 (`Remark 1.4` following Theorem 1.3) are outside the mathematical scope of this
    formalization; all algebraic/geometric lattice constructions, ranks, exact local density,
    kissing-number bounds, and deterministic $\mathrm{poly}(q)$ / $\mathrm{poly}(n)$ lattice basis
    generators (`cor:explicit-construction`, Remark 4.8) are proved in full.
  - Plot-only estimates in `fig:alpha1` and `fig:high_p_plot` (whose `.pdf` figures are absent
    from `arXiv:2610.14380`) and ancillary numerical captions ($p_1 \approx 2.1433$,
    $\alpha_{2.05, 2^{17}} \in (1.000000239, 1.000000246)$) are not tabulated;
    `ThetaPointCount.lean` formally proves existence and uniqueness of $p_0 \in (2, 3)$ with
    $c_{p_0} = 2$, $0 < c_p < 2$ for $p > p_0$, and the decimal approximation
    $2.13965 < p_0 < 2.13975$ (`|p_0 - 2.1397| < 0.00005`), while `DirectSumOptimalAlpha.lean`
    proves $\alpha_p > 1$ for all $p > 2$ and $\lim_{p \to \infty} \alpha_p = 2$.

## Module Structure & Source Correspondence

All paper declarations live inside `namespace Papers.arxiv_2610_14380` across the modules below.

| Module | Source Coverage (`26-10-09.tex`) | Key Declarations |
| :--- | :--- | :--- |
| `LpLattice.lean` | §1.1, §2.1, App. B (`def:locally-dense-lat`, `thm:LDL-KN-equivalence`, `fact: norm conversion`, `lem:well-definedness of lattice`, `thm:kannans-embedding-formal`, `lem:new-KN-to-LDL`) | `lpNorm`, `IsLattice`, `IsRankLattice`, `kissingNumber`, `maxKissingNumber`, `IsExactLocallyDense`, `isLattice_sup_zspan_of_isExactLocallyDense`, `kissingNumber_sup_zspan_ge_of_isExactLocallyDense`, `exists_indexTwo_isExactLocallyDense_of_isRankLattice`, `maxKissingNumber_div_two_lt_maxExactLocallyDense_le` |
| `HadamardMatrix.lean` | §2.3 (`def:Hadamard`, `fact: Hadamard`, `lem:Hamadard norm`, `fact: norm conversion`) | `sylvesterHadamard`, `isHadamard_sylvesterHadamard`, `sylvesterHadamard_transpose_mul_self`, `norm_conversion_lp_ge_l2`, `hadamard_lp_norm_ge`, `hadamard_lp_norm_rpow_ge` |
| `BinomialAsymptotics.lean` | §2.2, §4.1 (`fact:binom`, `thm:craig` binomial bound, `rmk:padding` PNT prime gap) | `choose_isTheta_of_isLittleO`, `choose_isTheta_of_sqrt_sub_isBounded`, `exists_const_mul_exp_sqrt_le_choose_div_pow`, `exists_prime_between_of_lt_one`, `largestPrimeLE` |
| `ChebyshevSparsification.lean` | App. A (`lem:chebyshev`, `lem:sparsification-25` $s=2$ pairing) | `orthoCount`, `uniformZModMeasure`, `integral_orthoCount`, `variance_orthoCount`, `chebyshev_concentration_lt`, `chebyshev_concentration_paired` |
| `ThetaNumericalBounds.lean` | §2.5 (`thm:ball_point_count` part 3 numerical bounds) | `two_lt_truncShiftedTheta_pLo`, `truncShiftedTheta_pHi_add_tail_lt_two`, `two_lt_shiftedSeries_pLo`, `shiftedSeries_pHi_lt_two` |
| `ThetaPointCount.lean` | §2.5, §5.2 (`thm:ball_point_count`, `eq:orthogonal-to-power-theta`, `eq:orthogonal_theta_bound`) | `latticeTheta`, `intTheta`, `intPointBoundConst`, `closedBallCount_lt_sInf_exp_mul_latticeTheta`, `closedBallCount_stdIntLattice_lt_pow_intPointBoundConst`, `znCriticalP`, `znCriticalP_mem_approx`, `abs_znCriticalP_sub_lt`, `intPointBoundConst_lt_two_of_gt_znCriticalP`, `directSumLattice`, `latticeTheta_directSumLattice`, `closedBallCount_directSumLattice_lt` |
| `Sparsification.lean` | §2.6, App. A (`lem:order-of-t`, `lem: short vec not in qL`, `lem: equal norm not independent`, `lem:sparsification-25`) | `annoyingSet`, `annoyingCount`, `goodSet`, `goodCount`, `exists_pos_zsmul_mem_and_isLattice_of_finite_annoyingSet`, `two_mul_sub_one_le_openBallCount_of_mem_smul`, `le_openBallCount_of_sub_smul_mem_smul`, `sparsification_shift_bounds` |
| `SparsificationTheorem.lean` | §3 (`thm:sparsification`, both $q \nmid s$ and $q \mid s$) | `exists_isExactLocallyDense_of_sparsification` |
| `ExplicitCraigBasis.lean` | §4.2 (`cor:explicit-construction`, Remark 4.8 integer basis matrices) | `natSqrtExec`, `isPrimeBool`, `largestPrimeLEExec`, `natModInv`, `craigLagrangeCoeff`, `craigExplicitBasis`, `craigBasisList`, `explicitWanK`, `explicitWanCraigBasisList`, `explicitPaddedCraigBasis`, `explicitPaddedCraigBasisList`, `colLatticeSubmodule_craigExplicitBasis`, `isRankLattice_craigExplicitBasis`, `explicitPaddedCraigBasis_rank_and_kissingNumber` |
| `ExplicitCraigPolyTime.lean` | §4.2 (`cor:explicit-construction`, Remark 4.8 deterministic poly-time certificates) | `craigBasisList_polyTime`, `explicitWanCraigBasisList_polyTime`, `explicitPaddedCraigBasisList_polyTime` |
| `CraigConstruction.lean` | §1.1(1), §2.4, §4.1–4.2, App. C (`def:craig`, `thm:minimum bound`, `def:RS`, `thm:craig`, `cor:craig kn`, `rmk:padding`, `thm:locally dense construction`, `cor:refinement of wan`, `thm: Wan locally dense to Craig`, `cor:explicit-construction`) | `minDist_rsLattice_ge`, `minDist_craigLattice_ge`, `exists_craig_target_simultaneous_exact`, `exists_craig_kissingNumber_ge`, `exists_simultaneous_subexponential_kissingNumber_lattice`, `exists_subexponential_kissingNumber_lattice`, `wan_rsLattice_local_density`, `wan_rsLattice_endpoint_refinement`, `wan_craigLattice_isExactLocallyDense`, `wan_explicit_craigLattice_kissingNumber_ge`, `wan_explicit_craigLattice_kissingNumber_ge_polyTime`, `wan_explicit_maxKissingNumber_eventually_ge`, `wan_explicit_maxKissingNumber_eventually_ge_polyTime` |
| `DirectSumZn.lean` | §5.1 (`thm: new G/A for Zn`, `thm:large p`) | `alphaZn`, `targetHalf`, `one_lt_alphaZn`, `tendsto_alphaZn_atTop_two`, `goodCount_div_annoyingCount_stdIntLattice_ge`, `exists_isExactLocallyDense_stdIntLattice_pow`, `maxKissingNumber_eventually_ge_alphaZn_pow` |
| `DirectSumHadamard.lean` | §5.2.1 (`lem:closestvectorcount`, `thm: general G and A`, `cor: alpha to kissing number`) | `checkerboardLattice`, `hadamardCheckerboardLattice`, `hadamardTarget`, `alphaDirectSum`, `distToLattice_and_ncard_cvpSet_hadamardCheckerboard`, `goodCount_div_annoyingCount_directSum_hadamard`, `exists_isExactLocallyDense_directSum_hadamard`, `exists_lattice_eventually_ge_alphaDirectSum_pow`, `maxKissingNumber_eventually_ge_alphaDirectSum_pow` |
| `DirectSumOptimalAlpha.lean` | §1.1(2), §5.2.2 (`lem: directsumshortbound`, `lem:chosen tau bound`, `thm:last-one`, `thm:kn-lower-bounds-main` item 2) | `latticeTheta_two_hadamardCheckerboard_eq`, `latticeTheta_hadamardCheckerboard_le`, `alphaDirectSum_pow_ge`, `alphaOptimal`, `one_lt_alphaOptimal`, `tendsto_alphaOptimal_atTop_two`, `exists_alphaDirectSum_eq_alphaOptimal`, `exists_lattice_eventually_ge_alphaOptimal_pow`, `maxKissingNumber_eventually_ge_alphaOptimal_pow` |

Upstream shared mathematical prerequisites added under `PaperLib/`:

- `PaperLib.NumberTheory.IntegralLattice.ReedSolomonLattice.Basic`: `rsLattice`, `sumZero`,
  `craigLattice`, `prefixBinaryVec`, `rsBinaryCoset`, discreteness, ranks, minimum distance lower
  bounds, and sharpness counterexamples.
- `PaperLib.NumberTheory.IntegralLattice.ReedSolomonLattice.WanDensity`:
  `wan_reedSolomon_binaryCoset_two_mul_eventually_ge`,
  `wan_reedSolomon_binaryCoset_two_mul_rpow_eventually_ge`, unconditional $k \in \{1, 2\}$ base
  cases (`wan_bound_unconditional_of_le_two`, `wan_bound_unconditional_k_one_exact`), and $q < 2k$
  sharpness witnesses (`wan_sharpness_two_mul_gt`, `wan_sharpness_three_two`).

## Formalization Notes

Source audited: Huck Bennett, Minki Hhan, Zihan Li, and Noah Stephens-Davidowitz,
*"Lattices with Large Kissing Number from Local Density"*, `arXiv:2610.14380` (`2026-10-09`,
compiled TeX `26-10-09.tex`).

### Summary

No mathematical errors were identified in the compiled paper `26-10-09.tex`. The notes below record
explicit parameterizations of tacit standing conventions, generalizations proved in the Lean
formalization, and explicit preprint-hypothesis scoping.

1. **Tacit standing assumptions made explicit**:
   - In `thm:LDL-KN-equivalence`, the paper states the equivalence "For any $p$ and $n$"; the
     formalization (`maxKissingNumber_div_two_lt_maxExactLocallyDense_le` in `LpLattice.lean`)
     makes explicit the standing assumptions $p \ge 1$ and $n \ge 1$ (`n ∈ ℤ⁺`) from
     `def:locally-dense-lat`. (At $n = 0$, $\kappa_p(0) = 0$ and no $(0)$-rank exact locally dense
     lattice exists, so the strict inequality $0 / 2 < N_p(0)$ requires $n \ge 1$.)
   - In `lem:closestvectorcount` (Section 5.2.1), the Hadamard matrix $H_m$ is defined for powers of
     two $m = 2^k$ (so `distToLattice_and_ncard_cvpSet_hadamardCheckerboard` in
     `DirectSumHadamard.lean` takes $k : \mathbb{N}$ with $m = 2^k$, and maps 1-based $\vec{e}_1$ to
     0-based `Pi.single 0 1`).
   - In `IsExactLocallyDense` (`def:locally-dense-lat`), the count parameter `N : ℕ` allows
     `N = 0` rather than restricting to $N \ge 1$. Because `cvpSet p t L` is nonempty for any
     lattice `L` and $1 \le p$, any $(p, n, 0)$-exact locally dense lattice is automatically
     $(p, n, 1)$-exact locally dense, and `maxExactLocallyDense p n` agrees on both definitions.
   - In `thm:sparsification` (`exists_isExactLocallyDense_of_sparsification`), the close-vector
     threshold $G / (8A)$ is rounded up to the natural number `Nat.ceil ((G : ℝ) / (8 * A))`,
     matching the proof step $G / (2q) > G / (8A)$ for integer close-vector counts.
   - In `cor:explicit-construction` (`wan_explicit_craigLattice_kissingNumber_ge_polyTime` in
     `CraigConstruction.lean`), the deterministic $\mathrm{poly}(q)$-time algorithm takes the fixed
     constant $\alpha \in (0, 1)$ as a rational number $\alpha = a / b$ (`0 < a`, `a < b`) so that
     $k = \lfloor (a / b) q^{1/4} / 2 \rfloor = \lfloor \sqrt{\lfloor \sqrt{a^4 q} \rfloor} \rfloor / (2b)$
     is exactly computable from unary $q$, and Remark 4.8 fixes $\alpha = 1 / 2$ identically via
     `explicitPaddedCraigBasisList`.

2. **Generalizations proved unconditionally in Lean**:
   - **All-$n$ sparsification (`thm:sparsification`, `lem:sparsification-25`)**: The paper states
     `lem:sparsification-25` for $n \ge 2$ and `thm:sparsification` "For all sufficiently large $n$",
     assuming $q \nmid s$ in the main proof while noting the $q \mid s$ modification in Appendix A.
     `Sparsification.lean` and `SparsificationTheorem.lean` prove `sparsification_shift_bounds`
     and `exists_isExactLocallyDense_of_sparsification` for all $n$ satisfying the explicit finite
     annoying-vector and $64A \le G$ hypotheses, covering both $q \nmid s$ and $q \mid s$.
   - **All-$(p, k)$ direct-sum corollary (`cor: alpha to kissing number`)**: The paper restricts
     attention to $\alpha_{p, m} > 1$ (noting the remaining case is non-interesting rather than
     false). `DirectSumHadamard.lean` proves both `exists_isExactLocallyDense_directSum_hadamard`
     and `maxKissingNumber_eventually_ge_alphaDirectSum_pow` unconditionally for every $p > 2$ and
     $k \in \mathbb{N}$, deriving the $\alpha_{p, 2^k} \le 1$ case from index-2 sublattice
     conversion and `two_le_kissingNumber`.
   - **Simultaneous-$p$ Craig lattice family (`thm:craig`, `thm:kn-lower-bounds-main` item 1)**:
     `exists_craig_target_simultaneous_exact` and
     `exists_simultaneous_subexponential_kissingNumber_lattice` in `CraigConstruction.lean` produce
     a single lattice $\mathcal{L} \subseteq \mathbb{R}^n$ of rank $n$ working simultaneously for
     all $p \ge 1$, matching the stronger remark in Section 1.1 as well as the existential-per-$p$
     formulation in Theorem 1.1(1).

3. **Preprint hypothesis parameterization (Section 4.2 & Appendix C)**:
   - The results relying on D.~Wan (*NP-hardness of SVP in Euclidean Space*, 2026 unrefereed
     preprint, `arXiv:2603.27398`) take explicit hypothesis binders
     `WanBinaryCosetEventuallyGeHypothesis` and `WanBinaryCosetTwoMulBoundHypothesis` rather than
     postulating unrefereed preprint claims as axioms.

