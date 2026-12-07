# Boundedness of Bilinear Bessel Potentials (`arXiv:2603.15962v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Ana Čolović and Xinyu Gao, *Notes on Bilinear Bessel Potentials* ([`arXiv:2603.15962v1`](https://arxiv.org/abs/2603.15962); source metadata title: *Boundedness of Bilinear Bessel Potentials*).

## Formalization Notes

All statements below refer strictly to the compiled text of `arXiv:2603.15962v1`. Both discrepancies concern recalled preliminary harmonic analysis inequalities rather than the paper's bilinear Bessel potential theorems; in each case the paper's subsequent arguments only invoke the qualitative boundedness conclusions, which hold in full.

### 1. Explicit Constant `3r` in O'Neil's Lorentz Convolution Inequality (Lemma 2.3, Section 2.1)

- **Source location**: `arXiv:2603.15962v1`, Section 2.1, Definition 2.1 (Lorentz spaces), Proposition 2.2 / Eq. (2.1), and Lemma 2.3 (O'Neil's inequality).
- **Formalization note**: The paper defines the Lorentz functional `‖f‖_{L^{p,q}}` using the decreasing rearrangement `f^*` (Definition 2.1) and then states O'Neil's inequality (1963) in Lemma 2.3 with the explicit factor `3r`:
  $$\|f * g\|_{L^{r,\alpha}} \le 3r \,\|f\|_{L^{p,\alpha_1}}\,\|g\|_{L^{q,\alpha_2}}.$$
  In O'Neil (1963), the explicit constant `3r` holds when the Lorentz functional is defined via Calderón's maximal rearrangement $f^{**}(t) = t^{-1}\int_0^t f^*(s)\,ds$. Passing between $f^{**}$ and $f^*$ via Hardy's inequality / Calderón maximal normability introduces a factor $\frac{p}{p-1}$ (which diverges as $p \to 1^+$), so no uniform constant depending solely on `r` can hold for the $f^*$-functional. The paper's downstream arguments only require existence of a finite constant $C(p, q, r, \alpha_1, \alpha_2) > 0$, which holds across the full quasi-Banach range $0 < \alpha_1, \alpha_2, \alpha \le \infty$.
- **Compiling Lean counterexample**: `Papers.arxiv_2603_15962.exists_three_mul_r_lt_eLorentzNorm_conv_eucl1` ([`BesselLorentz.lean`](Papers/arxiv_2603_15962/BesselLorentz.lean#L395-L434)), lifting `MeasureTheory.exists_three_mul_r_lt_eLorentzNorm_convolution` on `(ℝ, volume)` to `(EuclideanSpace ℝ (Fin 1), volume)`. Taking $p = 101/100$, $q = 2$, $r = 202/99$ ($1/p + 1/q = 1/r + 1$), $\alpha_1 = \alpha_2 = \alpha = \infty$, and the truncated power profiles `unitTruncPower p`, `unitTruncPower q` with $\|f\|_{L^{p,\infty}} = \|g\|_{L^{q,\infty}} = 1$, their convolution satisfies `3 * r.toReal = 202 / 33 < 25 < 50 * (1 / 2) ^ (99 / 202) ≤ ‖f ⋆ g‖_{L^{r,∞}}`.
- **Amended formalization**: `Papers.arxiv_2603_15962.oneil_lorentz_convolution` and `Papers.arxiv_2603_15962.memLorentz_convolution_oneil` in [`BesselLorentz.lean`](Papers/arxiv_2603_15962/BesselLorentz.lean#L339-L389) (backed by `MeasureTheory.exists_eLorentzNorm_convolution_le`), establishing existence of a constant `C > 0` depending on the exponents.

### 2. 2D Reciprocal-Projection Non-Collinearity in Three-Point Bilinear Interpolation (Theorem 5.3, Section 5.2)

- **Source location**: `arXiv:2603.15962v1`, Section 5.2, Theorem 5.3 / Eq. (5.2) (citing Grafakos, *Modern Fourier Analysis*, Third Edition, Theorem 7.2.2).
- **Formalization note**: Theorem 5.3 states only that "the points $(p_k, q_k, r_k)$, for $k=1,2,3$ are not collinear" (also a minor indexing shift from $k = 0, 1, 2$ earlier in the statement). Non-collinearity of the triples $(p_k, q_k, r_k)$—or even of the reciprocal triples $(1/p_k, 1/q_k, 1/r_k)$—in $\mathbb{R}^3$ does not by itself imply the strong Lorentz bound for arbitrary $0 < \alpha_1, \alpha_2 \le \infty$ with $1/\alpha = 1/\alpha_1 + 1/\alpha_2$: when one input exponent coordinate is constant across all three endpoints, one obtains an endpoint failure $L^{p, \infty} \not\hookrightarrow L^{p, \alpha_1}$ if $\alpha_1 > 1$ or an uninterpolated $L^{p,\infty}$ factor. As in Grafakos (*Modern Fourier Analysis*, Third Edition, Theorem 7.2.2), the argument requires all three two-dimensional reciprocal projections $(1/p_k, 1/q_k)$, $(1/p_k, 1/r_k)$, and $(1/q_k, 1/r_k)$ to be non-collinear. In Lemma 5.4, the paper's own endpoints $P_0 = (1, 1, 2 - s/n)$, $P_1 = (1/p_0, 0, 1/p_0 - s/n)$, and $P_2 = (0, 1/p_0, 1/p_0 - s/n)$ satisfy non-collinearity in all three 2D projections (verified explicitly in `exists_threePoint_fractional_witness`), so Lemma 5.4 and all subsequent results remain valid without modification.
- **Compiling Lean counterexample**: `Papers.arxiv_2603_15962.exists_collinear_projection_counterexample_eucl2` ([`ThreePointCounterexample.lean`](Papers/arxiv_2603_15962/ThreePointCounterexample.lean#L894-L1147)) on `EuclideanSpace ℝ (Fin 2)` constructs an explicit `ℝ`-bilinear map `T` agreeing with `collinearCounterexampleOp f g x = 1_{B(0, 1)}(x) * (∫_{B(0, 1)} ‖y‖^{-1} f(y) dy) * (∫_{B(0, 1)} g(z) dz)` on all simple functions, satisfying bilinear restricted weak-type bounds at `(p_k, q_k, r_k) = (2, 2, 1), (2, 2, 1/2), (2, 4, 1)`—whose triples and reciprocals are non-collinear in `ℝ³`—with barycenter `(p, q, r) = (2, 12/5, 3/4)` and `(α_1, α_2, α) = (∞, 1, 1)`, yet failing `L^{2, ∞} × L^{12/5, 1} → L^{3/4, 1}` boundedness because `p_k = 2` makes the `(1/p_k, 1/q_k)` projection collinear.
- **Amended formalization**: `Papers.arxiv_2603_15962.exists_eLorentzNorm_bilinear_of_nonneg_subadditive`, `Papers.arxiv_2603_15962.exists_eLorentzNorm_bilinear_simpleFunc_le`, and `Papers.arxiv_2603_15962.bilinearBesselPotential_three_point_lorentz` in [`ThreePointInterp.lean`](Papers/arxiv_2603_15962/ThreePointInterp.lean), adding the predicate `AreThreePointsNoncollinear2D` to each of the three 2D reciprocal coordinate projections.

## Source & Attribution

- **Title**: *Boundedness of Bilinear Bessel Potentials*
- **Author(s)**: Ana Čolović, Xinyu Gao
- **Copyright**: Copyright © 2026 Ana Čolović, Xinyu Gao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.15962 (`arXiv:2603.15962`, formalized version `arXiv:2603.15962v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace and carriers**: Every paper-specific declaration resides in `namespace Papers.arxiv_2603_15962`. Theorems are stated over finite-dimensional real inner product spaces `E` equipped with `volume` (Haar measure) and `Module.finrank ℝ E`, using `ProbabilityTheory.besselKernel`, `ProbabilityTheory.besselPotentialOp`, `MeasureTheory.eLorentzNorm`, `MeasureTheory.MemLorentz`, `MeasureTheory.eLpNorm`, `MeasureTheory.MemLp`, and Schwartz spaces `𝓢(E, ℝ)`.
- **Verified statement repairs**: Two statement-level discrepancies in `arXiv:2603.15962v1` (the fixed constant `3r` in O'Neil's inequality under `f^*` in Lemma 2.3 of Section 2.1, and the missing 2D reciprocal-projection non-collinearity hypothesis in Theorem 5.3 of Section 5.2) are documented with compiling Euclidean counterexamples and amended theorems in `## Formalization Notes`. All downstream bilinear Bessel potential bounds in the paper remain unaffected and are proved in full.

## Section-to-Module Map

| Paper section | Content & source results | Lean module |
|:--- |:--- |:--- |
| Sec. 1, 5.1, 6.1 | Operators `J_s`, `𝒥_s`, `ℐ_s`, domination bounds, exponent predicates | [`Defs.lean`](Papers/arxiv_2603_15962/Defs.lean) |
| Sec. 2.1–2.2 | Lorentz distribution formula (Proposition 2.2, Eq. (2.1)), O'Neil inequality (Lemma 2.3) + `3r` counterexample, Bessel kernel bounds (Lemma 2.4) | [`BesselLorentz.lean`](Papers/arxiv_2603_15962/BesselLorentz.lean) |
| Sec. 3 | Necessary exponent strip on Schwartz inputs (Proposition 3.1, Eq. (3.1)) | [`NecessaryConditions.lean`](Papers/arxiv_2603_15962/NecessaryConditions.lean) |
| Sec. 4.2 (prep) | Dyadic ball averages `B_k`, sub-`L^1` cube-grid bounds, shell weights | [`DyadicBallAvg.lean`](Papers/arxiv_2603_15962/DyadicBallAvg.lean) |
| Sec. 4.1–4.2 | Grafakos–Soria theorem (Theorem 4.1), `L^p × L^q → L^r` (Corollary 4.2), `L^1 × L^1 → L^{1/2}` (Lemma 4.3), full Lebesgue plane (Remark 4.4) | [`LebesgueBounds.lean`](Papers/arxiv_2603_15962/LebesgueBounds.lean) |
| Sec. 5.1 | Kenig–Stein `L^p × L^1` and `L^1 × L^1` bilinear Riesz bounds (Lemma 5.1) and transfer to `𝒥_s` (Remark 5.2, Eq. (5.1)) | [`RieszEndpoint.lean`](Papers/arxiv_2603_15962/RieszEndpoint.lean) |
| Sec. 5.2 (core) | Restricted weak-type predicate (Eq. (5.2)), 2D non-collinearity, dyadic rearrangement sequence norms, Schur bounds | [`ThreePointRearrangement.lean`](Papers/arxiv_2603_15962/ThreePointRearrangement.lean) |
| Sec. 5.2 (interp) | Three-point bilinear Lorentz interpolation (Theorem 5.3) | [`ThreePointInterp.lean`](Papers/arxiv_2603_15962/ThreePointInterp.lean) |
| Sec. 5.2 (formalization note) | Explicit counterexample on `ℝ²` when one 2D reciprocal projection is collinear | [`ThreePointCounterexample.lean`](Papers/arxiv_2603_15962/ThreePointCounterexample.lean) |
| Sec. 5.2 (Bessel) | Interior fractional surface (Lemma 5.4) and supercritical open-strip interpolation | [`FractionalSurface.lean`](Papers/arxiv_2603_15962/FractionalSurface.lean) |
| Sec. 6.1 | Aronszajn–Smith linear bounds (Theorem 6.1) and `L^p × L^∞` bilinear endpoints (Lemma 6.2) | [`LinearEndpoint.lean`](Papers/arxiv_2603_15962/LinearEndpoint.lean) |
| Sec. 6.2–6.3 | Subcritical `L^∞` triangle (Lemma 6.3) and rearrangement interpolation (Lemma 6.4) | [`SubcriticalInterp.lean`](Papers/arxiv_2603_15962/SubcriticalInterp.lean) |
| Sec. 7.1 | Failure of `L^p × L^q → L^∞` on the critical line (Proposition 7.1) and radial log profiles | [`CriticalLineFailure.lean`](Papers/arxiv_2603_15962/CriticalLineFailure.lean) |
| Sec. 7.2 | Sharp fractional Lorentz counterexamples (Lemma 7.2(1)–(3)) | [`FractionalSharpness.lean`](Papers/arxiv_2603_15962/FractionalSharpness.lean) |
| Sec. 3, 6–8 (fibers) | Critical vertical fiber bounds (`1 / p + 1 / q = s / d`), supercritical `L^∞` failure, full red-boundary sharpness (`p = 1` or `q = 1`) | [`CriticalFiber.lean`](Papers/arxiv_2603_15962/CriticalFiber.lean) |
| Sec. 1, 8 | Section 8 polytope vertices (`polytopeP0..Q5`), convex hull characterization, complete `↔` weak/strong/Lorentz classifications, `ℝ²` witnesses | [`ExponentRegion.lean`](Papers/arxiv_2603_15962/ExponentRegion.lean) |

Reusable library foundations factored into `PaperLib`:
- `PaperLib.Analysis.Sobolev.BesselKernelBounds` (Riesz upper/lower bounds, exponential decay, Fourier transform, `L^r`, and weak-`L^{d/(d-s)}` membership of `ProbabilityTheory.besselKernel`).
- `PaperLib.MeasureTheory.Function.LorentzConvolution` (Calderón maximal normability for `0 < q ≤ ∞`, O'Neil rearrangement and Lorentz convolution inequalities, and the `3r` counterexample on `ℝ`).

## Main Results

- **Exponent region classification ([`ExponentRegion.lean`](Papers/arxiv_2603_15962/ExponentRegion.lean))**:
  - `exists_bilinearBesselPotential_weak_bound_iff`: complete `↔` characterization of boundedness `𝒥_s : L^p(E) × L^q(E) → L^{r, ∞}(E)` via `IsWeakPolytopeExponent (dim E) s p q r` (`isWeakPolytopeExponent_iff_mem_convexHull` / `mem_convexHull_polytopeVertices_iff`).
  - `exists_bilinearBesselPotential_strong_bound_iff`: complete `↔` characterization of strong-type boundedness `𝒥_s : L^p(E) × L^q(E) → L^r(E)` via `IsStrongPolytopeExponent (dim E) s p q r` (excluding the red boundary `IsRedBoundaryExponent`).
  - Optimal fractional Lorentz index `↔` characterizations across all fractional regimes: `exists_bilinearBesselPotential_fractional_interior_lorentz_iff`, `exists_bilinearBesselPotential_fractional_top_right_lorentz_iff`, `exists_bilinearBesselPotential_fractional_top_left_lorentz_iff`, `exists_bilinearBesselPotential_fractional_one_right_lorentz_iff`, `exists_bilinearBesselPotential_fractional_one_left_lorentz_iff`, `exists_bilinearBesselPotential_fractional_one_top_lorentz_iff`, and `exists_bilinearBesselPotential_fractional_top_one_lorentz_iff`.
  - `eucl2_polytope_regions_inhabited`: non-vacuity and explicit indicator witnesses on `EuclideanSpace ℝ (Fin 2)` (`d = 2, s = 1`) across every region and boundary of the polytope.
