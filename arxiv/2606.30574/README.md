# The Fundamental Limits of Valid Transport Map Estimation (`arXiv:2606.30574v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Sivaraman Balakrishnan, *The Fundamental Limits of Valid
Transport Map Estimation* (`arXiv:2606.30574v1`,
`transport_lb_clean.tex`).

## Formalization Notes

Formalization of `transport_lb_clean.tex`
(`arXiv:2606.30574v1`, Sivaraman Balakrishnan, *The Fundamental Limits of Valid Transport Map
Estimation*) surfaced one statement discrepancy regarding boundary parameters in Section 3.2.

### 1. Smooth-density lower bound at the density floor `m = 1`

- **Compiled source**: `transport_lb_clean.tex:340-364`,
  Corollary 1 (Smooth-density lower bound for valid transport estimation).
- **Source statement**: For $\Omega = [0, 1]^d$, $s \geq 0$, $L > 0$, $m > 0$, define
  $$\mathfrak{N}^s_{p',q}(L; m) := \left\{ f \in B^s_{p',q}(L) : f \geq m,\ \int_\Omega f(x)\,dx = 1 \right\}.$$
  Corollary 1 states that whenever $d \geq 1$, $s \geq 0$, $2 \leq p' < \infty$,
  $1 \leq q \leq \infty$, and $\mathfrak{N}^s_{p',q}(L; m)$ is nonempty,
  $$\mathfrak{M}_{\mathrm{valid}}\bigl(\mathfrak{N}^s_{p',q}(L; m)\bigr) \gtrsim \begin{cases} n^{-\frac{2(1+s)}{d+2s}}, & d \geq 2, \\ n^{-1}, & d = 1. \end{cases}$$
- **Note**: While $m > 1$ makes the class empty (since $\int_\Omega f \geq m > 1$ contradicts
  $\int_\Omega f = 1$), the hypotheses $m > 0$ and nonemptiness permit the boundary value $m = 1$
  whenever the constant density $1_{[0,1]^d}$ belongs to $B^s_{p',q}(L)$. When $m = 1$, every
  density $f \geq 1$ on $[0, 1]^d$ with $\int_{[0,1]^d} f(x)\,dx = 1$ agrees Lebesgue-a.e. with
  $1$, so $\mathfrak{N}^s_{p',q}(L; 1)$ collapses to the nonempty singleton
  $\{\mathrm{Unif}([0, 1]^d)\}$. On any singleton target class $\{\nu_0\}$, the constant
  transport estimator achieves zero valid-map minimax risk for every sample size $n$, contradicting
  a strictly positive $n^{-1}$ or $n^{-2(1+s)/(d+2s)}$ lower bound. Similarly, when the constant-`1`
  representative has Besov norm equal to $L$ without strict interior slack, small mean-zero
  perturbations can exit $B^s_{p',q}(L)$.
- **Formalized counterexample (standard Lean axioms)**:
  `Papers.arxiv_2606_30574.cor_smooth_density_counterexample_m_one`
  (`Papers/arxiv-2606.30574/CubeBesovModel.lean`) proves, for every `d : ℕ`, `s : ℝ`, `1 ≤ p'`,
  and `1 ≤ q`, the existence of `L > 0` for which `besovDensityClass d φ s p' q L 1` is the
  nonempty singleton `{unifUnitCube d}`, `unifUnitCube d ∈ 𝒫₂(ℝ^d)`, and
  `validminimaxrisk n (unifUnitCube d) (besovDensityClass d φ s p' q L 1) = 0` for all `n : ℕ`.
- **Formalized statement**:
  `Papers.arxiv_2606_30574.cor_smooth_density_valid_map_lower_bound`
  (`Papers/arxiv-2606.30574/SmoothDensity.lean`, combining `cor_smooth_density_lower_bound_one_dim`
  and `cor_smooth_density_lower_bound_ge_two`) establishes the exact `c * n⁻¹` (`d = 1`) and
  `c * n ^ (-(2 * (1 + s)) / (d + 2 * s))` (`d ≥ 2`) lower bounds under the amended assumptions
  `m < 1` and existence of an interior Besov representative `g₀` of the constant `1` on
  `(0, 1)^d` satisfying `‖g₀‖ < L` (and generalizes the integrability range to `1 ≤ p' < ∞`).

## Source & Attribution

- **Title**: *The Fundamental Limits of Valid Transport Map Estimation*
- **Author(s)**: Sivaraman Balakrishnan
- **Copyright**: Copyright © 2026 Sivaraman Balakrishnan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.30574 (`arXiv:2606.30574v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, proposition, theorem, and corollary of `arXiv:2606.30574v1`
  is formalized and proven strictly under **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms.
- For Corollary 1 (Section 3.2, smooth-density lower bound), the formalization
  includes both a standard-Lean-axioms counterexample at the density-floor boundary `m = 1`
  (`Papers.arxiv_2606_30574.cor_smooth_density_counterexample_m_one`) and the repaired lower
  bound (`Papers.arxiv_2606_30574.cor_smooth_density_valid_map_lower_bound`) assuming `m < 1`
  and strict interior Besov slack `‖g₀‖ < L` around the constant density `1` on `(0, 1)^d` (valid
  for all `1 ≤ p' < ∞`); see `## Formalization Notes`.

## Module Map

- `Papers/arxiv-2606.30574.lean`: root umbrella importing all modules below.
- `Papers/arxiv-2606.30574/Defs.lean`: Hellinger affinity/distance, statistical total variation,
  i.i.d. product law (`iidSampleMeasure`), minimax testing error (`minimaxTestingError`), valid and
  quadratic OT maps (`IsValidTransportMap`, `IsQuadraticOTMap`), deterministic losses and minimax
  risks (`lvalidp`, `lvalid`, `lot`, `otLoss`, `rvalid`, `rot`, `otRisk`, `validminimaxrisk`,
  `otminimaxrisk`, `wtwominimaxrisk`), and stochastic kernel losses and risk
  (`IsValidStochasticMap`, `sliceKernel`, `lvalidsp`, `lvalids`, `validsminimaxrisk`).
- `Papers/arxiv-2606.30574/Structural.lean`: Lemma 1 (`lem:ot-stability`:
  `integral_norm_sub_sq_le_of_strongConvexOn_hasLipschitzGrad`,
  `lot_le_of_strongConvexOn_hasLipschitzGrad`), Lemma 2 (`lem:main`:
  `wassersteinEDist_rpow_le_lvalidp`, `lvalidp_eq_wassersteinEDist_rpow_of_otMap`,
  `wassersteinEDist_sq_le_lvalid`, `lvalid_eq_wassersteinEDist_sq_of_otMap`), Lemma 3
  (`lem:wasserstein-lower-bound-valid map`: `wtwominimaxrisk_le_validminimaxrisk`), and
  Proposition 1 (`prop:stability-sandwich`: `otminimaxrisk_le_mul_wtwominimaxrisk`,
  `stability_sandwich`, `stability_sandwich_of_exists_otMap`).
- `Papers/arxiv-2606.30574/CubeBesovModel.lean`: smooth-density Besov model `besovDensityClass` on
  `[0, 1]^d`, the `m = 1` boundary counterexample (`cor_smooth_density_counterexample_m_one`), and
  KL/Bretagnolle–Huber/Kantorovich–Rubinstein helpers.
- `Papers/arxiv-2606.30574/CubeSchwartz.lean`: dyadic subcube Schwartz rescaling, iterated
  directional-derivative and Laplacian scaling, disjoint-support `L^{p'}` norm bounds, and
  oscillatory IBP witness pairs (`exists_witness_pair`, `mem_besovDensityClass_one_add`).
- `Papers/arxiv-2606.30574/BesovPerturbation.lean`: dyadic Besov norm bound
  `norm_toBesovSpaceCLM_dyadic_le`, Lipschitz sum witness (`lipschitzWith_dyadic_sum`), and
  Assouad hypercube averaging (`assouad_hypercube_average`).
- `Papers/arxiv-2606.30574/SmoothDensity.lean`: amended Corollary 1
  (`cor_smooth_density_lower_bound_one_dim`, `cor_smooth_density_lower_bound_ge_two`,
  `cor_smooth_density_valid_map_lower_bound`).
- `Papers/arxiv-2606.30574/PolynomialSeparation.lean`: Lemma 4 (`lem:twopoint-separation`:
  `twopoint_rot_lower`, `twopoint_ot_lower`, `twopoint_valid_upper`,
  `twopoint_valid_upper_iInf`, `twopoint_wtwo_lower`), rotating half-disk construction
  (`fig:rotating-halves`: `T_rot`, `ν_rot`, `φ_rot`, `isQuadraticOTMap_T_rot`,
  `isQuadraticOTMap_ν_rot_unique`), Lemma 5 (`lem:rotating-geometry`: `lot_T_rot_zero_eq`,
  `lot_T_rot_zero_bounds`, `wassersteinEDist_sq_ν_rot_le`, `hellingerSqDist_ν_rot_le`,
  `rotating_geometry_lemma5`), and Theorem 1 (`thm:john-polynomial-separation`:
  `john_polynomial_separation`).
- `Papers/arxiv-2606.30574/Assouad.lean`: Le Cam testing inequality (`leCam_compl_add_le`), Lemma 6
  (`lem:assouad-map-hellinger`: `assouad_map_hellinger`), and tensorization of Hellinger affinity
  (`hellingerAffinity_iidSampleMeasure`).
- `Papers/arxiv-2606.30574/IsolatedBlob.lean`: ball-mixture measures `blobMeasure`, piecewise
  translation `blobMatchingMap`, and Lemma 10 (`lem:isolated-blob-matching`:
  `isOptimalCoupling_isolated_blob_off_diag_eq_zero`, `isQuadraticOTMap_blobMatchingMap`,
  `ae_eq_blobMatchingMap_of_isQuadraticOTMap`, `otLoss_blobMeasure_eq_lot`).
- `Papers/arxiv-2606.30574/ExponentialSeparation.lean`: multi-block adversarial construction
  (`fig:exp-separation-construction`: `expSourceMeasure`, `expTargetMeasure`, `expOTMap`,
  `expTargetClass`), Lemma 11 (`lem:lower-bound-analysis`: `exp_separation_ot_gap`,
  `hellingerAffinity_expTargetMeasure_flip`, `exp_separation_hellinger_lower`), and Theorem 2
  (`thm:exponential-separation`: `exponential_separation`).
- `Papers/arxiv-2606.30574/OneDim.lean`: Appendix A (`sec:oned`) monotone rearrangement
  (`monotoneRearrangement`), Lemma 7 (`lem:one-d-monotonization`:
  `one_dim_monotonization_isometry`, `one_dim_monotonization_valid`, `one_dim_monotonization`,
  `one_dim_monotonization_otLoss`), and Equation (20) (`eq:one-d-minimax-equivalence`:
  `one_dim_minimax_equivalence`, `one_dim_minimax_equivalence_rot`).
- `Papers/arxiv-2606.30574/Stochastic.lean`: Appendix B (`app:stochastic`) Lemma 8
  (`lem:stochastic-main`: `wassersteinEDist_rpow_le_lvalidsp`,
  `lvalidsp_eq_wassersteinEDist_rpow`, `wassersteinEDist_sq_le_lvalids`,
  `lvalids_eq_wassersteinEDist_sq`) and Lemma 9 (`lem:kernel-risk-equals-w2-risk`:
  `wtwominimaxrisk_le_validsminimaxrisk`, `validsminimaxrisk_eq_wtwominimaxrisk`).
