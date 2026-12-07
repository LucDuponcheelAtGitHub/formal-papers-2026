# Lean 4 Formalization of `arXiv:2601.00266v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Wai-Keong Mok, Tobias Haug, Wen Wei Ho, and John Preskill,
*"Nature is stingy: Universality of Scrooge ensembles in quantum many-body systems"*,
`arXiv:2601.00266v3` (`main_v8.tex`, updated `2026-10-07`; Phys. Rev. X 16, 041003 (2026),
DOI <https://doi.org/10.1103/tb52-jxmx>, URL <https://arxiv.org/abs/2601.00266>).

All declarations in `Papers/arxiv_2601_00266/` live inside `namespace Papers.arxiv_2601_00266`
and are proved with zero `sorry`s strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Scope

This formalization covers every mathematical definition, construction, lemma, proposition,
theorem, and corollary in `main_v8.tex` (`arXiv:2601.00266v3`, `2026-10-07`), including the
analytical structural obstructions from Section IV / Figure 2. Numerical simulations and empirical
benchmark plots in Figures 3–5 (together with the numerical plots in Appendix F and Appendices
G–K) are outside the scope of theorem proving and are not reproduced.

In the current `v3` manuscript (`main_v8.tex`):
- Theorem 1 / Appendix C.1 uses the sharpened `O(k ‖σ_diag‖₂)` bound (formalized via
  `traceNorm_randomPhaseMoment_sub_unnormalizedScroogeMoment_le_hsNorm` in
  `UniformPhaseDesign.lean` and the `O(k ‖σ_diag‖₂)` bounds in `GlobalScrooge.lean`).
- Earlier quantitative discrepancies have been resolved in `v3`:
  1. Appendix D, Lemma 8 (`v3` includes `Real.sqrt` on `(D ‖σ‖₂² - 1) / (D + 1)`).
  2. Appendix D (Lemma 7, Theorem 6, Theorem 7) and Sec. III.B (Theorem 2) (`v3` includes the
     `D_B` factor inside `(4^k / k²) D_A² D_B ‖σ‖₂²` and `D_A ‖σ‖₂²`, restricts the proxy sum
     to outcomes with `⟨z|σ_B|z⟩ > 0`, and matches the `O(k! D_A^k ε)` / `D_A^k` scaling).
  3. Appendix E (Theorem 10, including the Cauchy–Schwarz bound at `main_v8.tex:2245`) and
     Sec. III.C (Theorem 3) (`v3` uses Cauchy–Schwarz yielding the sharp `D_B^{2 - 2k}` leading
     scaling and retains the `O(D_{A,k} ε)` variance transfer term).

All sound claims from `main_v8.tex` are proved in full, and the two remaining `arXiv:2601.00266v3`
statement discrepancies are formally disproved on genuine canonical carriers under standard Lean
axioms and replaced by sharp repaired theorems propagated throughout all downstream results (see
[Formalization Notes](#formalization-notes) for full details):

1. Appendix B, Lemma 5 (`counterexample_neg_mom_bounds_fin6`; repaired exponent
   `q(q + 1) / (2(m - q))`).
2. Sec. III.B.2, Proposition 1, and Appendix D.2
   (`counterexample_prop_scrooge_from_temporal`; retained proxy Hilbert–Schmidt variance term
   around `generalizedScroogeMoment`).

## Module Map

### Reusable Domain Infrastructure (`PaperLib/`)
- `PaperLib/Analysis/Matrix/SchattenNorm.lean`: Schatten `p`-norms via singular values,
  Hölder/triangle/ideal inequalities, and Hilbert–Schmidt trace identities.
- `PaperLib/InformationTheory/QuantumEntropy/Gibbs.lean`: thermal Gibbs states
  `Matrix.gibbsDensity`, positive definiteness, and spectral properties.
- `PaperLib/InformationTheory/QuantumEntropy/Multipartite.lean`: multipartite partial traces
  and subsystem marginal identities.
- `PaperLib/InformationTheory/UnitaryDesign/HaarSphereMoment.lean`: replica permutations,
  symmetric-subspace projectors `Matrix.symSubspaceProj`, `Matrix.haarStateMoment`, Stirling /
  Cayley-distance bounds, and exact complex unit-sphere Haar `k`-th moments.
- `PaperLib/InformationTheory/UnitaryDesign/HaarTwirl.lean`: `k`-fold Haar unitary twirling
  and exact/approximate unitary `t`-designs.
- `PaperLib/InformationTheory/UnitaryDesign/Weingarten.lean`: unitary Gram matrix,
  Weingarten calculus, Neumann-series bounds, and Schur–Weyl twirling formulas.
- `PaperLib/InformationTheory/UnitaryDesign/QuditPauli.lean`: multi-qudit Pauli operators and
  orthogonality relations.

### Paper Modules (`Papers/arxiv_2601_00266/`)
- `Defs.lean`: pure-state projectors, tensor powers, ensemble moments, POVMs, accessible
  information, subentropy (`IsHermitian.subentropy_eq`), Scrooge distortion density and moments,
  Schatten trace/Hilbert–Schmidt/operator norms, additive/relative Scrooge designs, Markov
  inequality, bipartite projected moments, and effective dimensions `effDim2` and `effDim4`.
- `Subentropy.lean`: complex-sphere-to-Dirichlet coordinate reduction
  (`map_norm_sq_uniformSphereMeasure`) and the analytic proof of the Jozsa–Robb–Wootters
  eigenvalue formula (`subentropy_dirichlet_eq_eigenvalue_formula`), feeding
  `IsHermitian.subentropy_eq` in `Defs.lean`.
- `MomentApprox.lean`: deterministic and expected trace-norm comparison against unnormalized
  proxies (Lemma 2), relative-error generator variance transfer (Lemma 3), Haar overlap moments
  (Lemma 4), variance of the Scrooge weight, and rising-factorial bounds.
- `NegativeMoments.lean`: complex-sphere Beta distribution, unitary spectral reduction, repaired
  negative-moment exponential and linearized bounds (`beta_neg_moment_le_exp`,
  `integral_scroogeOverlap_rpow_neg_le_gamma`, `integral_scroogeOverlap_zpow_neg_le`,
  `integral_scroogeOverlap_zpow_neg_le_one_add`,
  `integral_scroogeOverlap_zpow_neg_le_one_add_sq`), and `counterexample_neg_mom_bounds_fin6`.
- `ScroogeApprox.lean`: additive `O(k ‖σ‖₂)` and relative `O(4^k k ‖σ‖₂)` Scrooge approximation
  lemmas (Lemma 1, Lemma 6), `weightedHaarMoment`, and `scroogeApprox_witness`.
- `UniformPhaseDesign.lean`: phase-torus ensembles, Nakata–Turner–Murao `O(k^2 / D)` uniform-phase
  `k`-design bound, sharpened `v3` `O(k^2 ‖σ_diag‖₂²)` random-phase proxy bound
  (`traceNorm_randomPhaseMoment_sub_unnormalizedScroogeMoment_le_hsNorm`,
  `traceNorm_unitary_randomPhase_sub_unnormalizedScroogeMoment_le_hsNorm`), `(k)`-th no-resonance
  temporal moment convergence, and permutation Loewner dominance.
- `GlobalScrooge.lean`: global Scrooge `k`-designs (Theorem 1, strengthened in `v3` to
  `O(k ‖σ_diag‖₂)` via `traceNorm_randomPhaseMoment_sub_scroogeMoment_le`,
  `randomPhase_isAdditiveScroogeDesign`, `traceNorm_unitary_randomPhase_sub_scroogeMoment_le`,
  `unitary_randomPhase_isAdditiveScroogeDesign`, and late-time temporal `limsup`/eventual
  bounds), cTPQ (`ctpqState`) and thermal Gibbs cTPQ ensembles, and `globalScrooge_witness`.
- `ScroogeMomentProperties.lean`: symmetric-subspace invariance, unit trace/norm of Scrooge
  moments, Helstrom two-outcome distinguishability (`helstrom_succ_prob_le`), conditional mixed
  blocks, and `generalizedScroogeMoment`.
- `ProjectedHaarMoments.lean` & `ProjectedHaar.lean`: exact Haar projected-ensemble moments,
  variance bounds, emergent local Haar `k`-designs from approximate Haar `2k`-designs
  (Corollary 1), Markov tail concentration, and `projectedHaar_witness`.
- `CondOffDiagBlocks.lean`, `UnnormScroogeOutcomes.lean`, `UnnormScroogeMean.lean`,
  `UnnormScroogeVariance.lean`, & `UnnormScroogeApprox.lean`: off-diagonal conditional blocks,
  unnormalized Scrooge generator `unnormScroogeGen`, proxy mean/cross-replica variance,
  Lemma 7 (`projens_approxScrooge_unnormalized_bound` matching the `v3`
  `(k^{k+2} D_A^{k-1} / D_B)(1 + (4^k / k²) D_A² D_B ‖σ‖₂²)` bound unconditionally), and
  Lemma 8 (`projens_approxScrooge2_repaired` matching the `v3`
  `Real.sqrt ((D ‖σ‖₂² - 1) / (D + 1))` bound).
- `ProjectedGenerator.lean`: `scroogeSphereMeasure`, App. D Theorem 6
  (`projens_approxScrooge_repaired`) and Theorem 7 (`projens_2ktok_scrooge_repaired`),
  Sec. III.B Theorem 2 (`projectedGenerator_2kdesign_bound`,
  `projectedGenerator_2kdesign_traceDist_bound`, `projectedGenerator_2kdesign_prob_bound`),
  cTPQ and Gibbs cTPQ projected-ensemble bounds, and `projectedGenerator_witness`.
- `Errata.lean`: formal disproof and parameter definition for the remaining App. D.2 discrepancy
  under standard Lean axioms (`traceNorm_tensorPower_pureState_sub_haarStateMoment`, `deltaBeta`,
  `deltaBeta_def`, and `counterexample_prop_scrooge_from_temporal`).
- `TemporalProjected.lean`, `TemporalProjectedConvergence.lean`,
  `TemporalProjectedVariance.lean`, `TemporalProjectedWitnessBounds.lean`, &
  `TemporalProjectedWitness.lean`: no-resonance monotonicity
  (`HasNoResonanceCondition.of_le`), repaired App. D.2 random-phase projected bounds
  (`randomPhase_proxy_moment_sum_le`, `randomPhase_projected_norm_sub_proxy_le`,
  `randomPhase_projected_bound`, `randomPhase_projected_traceDist_bound`,
  `randomPhase_projected_prob_bound`), exact `deltaBeta` fluctuation identities
  (`deltaBeta_eq_sum_fluctuation`, `deltaBeta_le_sum_hsNorm_sq`), late-time `T → ∞` convergence
  (`temporal_projected_limsup_le`, `temporal_projected_traceDist_limsup_le`,
  `eventually_temporal_projected_traceDist_le`, `eventually_temporal_projected_prob_bound`),
  proxy-variance and second-moment helper lemmas in `TemporalProjectedVariance.lean`
  (`hsNorm_sq_sub_of_isHermitian`, `posSemidef_trace_mul_nonneg`,
  `hsNorm_sub_le_of_isRelativeOperatorApprox`,
  `hsNorm_unifPhaseMoment_two_sub_haarStateMoment_sq_le`, `randomPhase_proxy_variance_le_product`,
  `integrable_hsNorm_sq_randomPhase_sub`), witness spectral/proxy-variance bounds in
  `TemporalProjectedWitnessBounds.lean` (`witnessSigmaA_hsNorm_lt`,
  `witness_proxy_variance_total`), and joint non-vacuity witness `temporalProjected_witness`.
- `ScrambledOverlap.lean`, `ScrambledUnitaryDesign.lean`, `ScrambledProxyBounds.lean`,
  `ScrambledProxyTrace.lean`, `ThermalHamiltonian.lean`, & `ScrambledBasis.lean`: scrambled
  measurement-basis `k`-designs (Theorem 3, Theorem 10), Weingarten overlap bounds,
  Cauchy–Schwarz `D_B^{2 - 2k}` probability-moment bound
  (`integral_haar_scrambled_sq_sum_projOutcomeProb_pow_le`), relative unitary `2k`-design
  transfer retaining the `O(D_{A,k} ε)` variance term (`scrambled_2kdesign_proxy_hsNorm_sq_le`,
  `scrambled_2kdesign_proxy_traceNorm_le`), thermal Gibbs purification protocol (`Sec. III.C.1`,
  `App. E.1`) with local Pauli Gaussian-spectrum critical inverse temperature `β_c`
  (`thermalGibbs_pauli_gaussian_regime`), and `scrambledBasis_witness`.
- `ResourceObstructions.lean`: Schatten trace-vs-Hilbert–Schmidt equivalences (App. F), exact
  `k = 1` projected Scrooge identity (Sec. V), diagonal-scrambled maximally entangled and
  coherence-free computational basis obstructions (Sec. IV & Fig. 2), and joint `Fin 2 × Fin 2`
  witness.

## Verification Scope

Checked across `Papers.arxiv_2601_00266` with zero `sorry`s; every declaration depends solely
on standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), with no megatheorem
axioms.

## Formalization Notes

Formal verification of Wai-Keong Mok, Tobias Haug, Wen Wei Ho, and John Preskill,
*Nature is stingy: Universality of Scrooge ensembles in quantum many-body systems*
(`arXiv:2601.00266v3`, `main_v8.tex`, updated `2026-10-07`) identified two remaining quantitative
statement discrepancies in `arXiv:2601.00266v3`. Each discrepancy is formally disproved on
genuine canonical carriers under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), and each affected bound is proved in sharp amended form and propagated through all
downstream theorems in `Papers.arxiv_2601_00266`.

---

### 1. Negative-Moment Exponent in Lemma 5 (Appendix B)

- **Source statement**: `arXiv:2601.00266v3`, Appendix B, Lemma 5
  (`main_v8.tex:1295-1305`, citing McGinley–Schuster Lemma 2),
  states that for any density operator $\sigma$ with $m = \lfloor \|\sigma\|_\infty^{-1} \rfloor$
  and integer $0 \le q < m$,
  $$\mathbb{E}_{\phi \sim \mathrm{Haar}(D)}\!\left[(D\langle \phi | \sigma | \phi \rangle)^{-q}\right] \le \exp\!\left(\frac{q^2}{2(m - q)}\right).$$
- **Exact discrepancy**: Because the Beta negative moment is bounded by
  $\prod_{j=1}^q \left(1 + \frac{j}{m - j}\right) \le \exp\!\left(\frac{q(q+1)}{2(m-q)}\right)$,
  the numerator in the exponent is $q(q+1)$ rather than $q^2$, so the printed bound fails for
  small $m - q$. For $q = 1$, $m = 2$, and $D = 6$ with
  $\sigma = \mathrm{diag}(1/2, 1/2, 0, 0, 0, 0)$, exact Beta integration gives
  $\mathbb{E}[(D \langle \phi | \sigma | \phi \rangle)^{-1}] = \frac{5}{3}$, whereas
  $\exp(1^2 / (2(2 - 1))) = \exp(1/2) < \frac{5}{3}$.
- **Disproof theorem**: `Papers.arxiv_2601_00266.counterexample_neg_mom_bounds_fin6`
  (`Papers/arxiv_2601_00266/NegativeMoments.lean`), verified under standard Lean axioms on
  `Fin 6` with `σ = Matrix.diagonal ![(1 / 2 : ℂ), 1 / 2, 0, 0, 0, 0]`, proving `m = 2`,
  `1 < m`, exact expectation `5 / 3`, and `Real.exp (1 / 2) < 5 / 3`.
- **Adjusted formulation and downstream wiring**:
  `Papers.arxiv_2601_00266.beta_neg_moment_le_exp`,
  `Papers.arxiv_2601_00266.integral_scroogeOverlap_rpow_neg_le_gamma`,
  `Papers.arxiv_2601_00266.integral_scroogeOverlap_zpow_neg_le`,
  `Papers.arxiv_2601_00266.integral_scroogeOverlap_zpow_neg_le_one_add`, and
  `Papers.arxiv_2601_00266.integral_scroogeOverlap_zpow_neg_le_one_add_sq`
  (`Papers/arxiv_2601_00266/NegativeMoments.lean`) establish the sharp exponent
  `q * (q + 1) / (2 * (m - q))` and the linear `1 + O(q^2 / m)` corollaries used in
  `Papers/arxiv_2601_00266/ScroogeApprox.lean` and downstream modules.

---

### 2. Omitted Proxy Variance Term in Proposition 1 (Sec. III.B.2 & Appendix D.2)

- **Source statement**: `arXiv:2601.00266v3`, Sec. III.B.2, Proposition 1
  (`main_v8.tex:519-521`, assuming the $k$-th no-resonance condition), and Appendix D.2, Theorem 9
  (`main_v8.tex:2045-2119`, statement at lines 2070–2085). While `v3` corrected
  $\langle z | \sigma_B | z \rangle^{-k}$ in the proof (`main_v8.tex:2098`),
  `main_v8.tex:2070-2074` states that the random-phase expected trace norm is bounded solely by
  $$\sum_{z=1}^{D_B} \langle z | \sigma_B | z \rangle\,\mathcal{O}\!\left(k\|\hat{\sigma}_{A|z}\|_2\right) + \mathcal{O}(\Delta_\beta^{1/2}),$$
  where $\Delta_\beta$ (`deltaBeta`) is defined at `main_v8.tex:2077`.
- **Exact discrepancy**: The term $\Delta_\beta$ (`deltaBeta`) measures probability fluctuations
  $\sum_z q_z^{-1} (\|\sigma_{A|z}\|_2^2 - \mathrm{Var}(p_z))$, which need not control the proxy
  Hilbert–Schmidt variance
  $\sqrt{D_{A,k}\,\mathbb{E}_{\theta}[\|\tilde{\rho}_{\mathcal{E}}^{(k)}(\theta) - S^{(k)}\|_2^2]}$
  around `generalizedScroogeMoment` when the energy eigenbasis unitary acts trivially on
  subsystem $A$ and delocalizes in $B$: e.g., for $U = I_{D_A} \otimes \mathrm{DFT}_{D_A}$ and
  $|\psi_0\rangle = |+\rangle_A \otimes |0\rangle_B$, all post-measurement states are unentangled
  pure product states, yielding exact expected trace norm $2(1 - D_A^{-1}) \ge 1$ at $k = 1$,
  even though $\Delta_\beta = D_A^{-1}$ and $\sum_z q_z \|\hat{\sigma}_{A|z}\|_2 = D_A^{-1/2}$
  both vanish as $D_A \to \infty$.
- **Disproof theorem**: `Papers.arxiv_2601_00266.counterexample_prop_scrooge_from_temporal`
  (`Papers/arxiv_2601_00266/Errata.lean`), proving for every constant `C > 0` the existence of
  `D_A ≥ 2`, `U = I_{D_A} ⊗ DFT_{D_A}`, and `ψ₀` satisfying all standing assumptions with
  `deltaBeta U.1 ψ₀ = D_A⁻¹`, exact random-phase expected trace norm `2 (1 - D_A⁻¹) ≥ 1` at
  `k = 1`, and strict violation of the printed bound.
- **Adjusted formulation and downstream wiring**:
  `Papers.arxiv_2601_00266.randomPhase_proxy_moment_sum_le`,
  `Papers.arxiv_2601_00266.randomPhase_projected_norm_sub_proxy_le`,
  `Papers.arxiv_2601_00266.randomPhase_projected_bound`,
  `Papers.arxiv_2601_00266.randomPhase_projected_traceDist_bound`, and
  `Papers.arxiv_2601_00266.randomPhase_projected_prob_bound`
  (`Papers/arxiv_2601_00266/TemporalProjected.lean`) retain the proxy Hilbert–Schmidt variance
  term explicitly, feeding the late-time `T → ∞` convergence theorems
  `temporal_projected_limsup_le`, `temporal_projected_traceDist_limsup_le`,
  `eventually_temporal_projected_traceDist_le`, and `eventually_temporal_projected_prob_bound`
  (`Papers/arxiv_2601_00266/TemporalProjectedConvergence.lean`, under the `(2k)`-th no-resonance
  condition `HasNoResonanceCondition E (2 * k)` required for $2k$-th moment convergence in the
  proxy variance and normalization error) and the non-vacuous joint witness
  `temporalProjected_witness` (`Papers/arxiv_2601_00266/TemporalProjectedWitness.lean`).

---

### 3. Additional Precision Adjustments (Subentropy, Zero-Weight Outcomes & Fixed-`k` Bounds)

- **Subentropy (`Defs.lean`, `Subentropy.lean`, `main_v8.tex:290-292`)**: The general
  Jozsa–Robb–Wootters (1994) Haar-sphere integral definition
  `Q(σ) = D ∫_φ -(⟨φ|σ|φ⟩ log⟨φ|σ|φ⟩) dφ - ∑_{k=2}^D k⁻¹` is used directly so `subentropy`
  is well-defined for all density matrices without spectral non-degeneracy (avoiding the
  `main_v8.tex:292` `λ_k / (λ_k - λ_j)` typo and degenerate-eigenvalue `0/0`
  singularities). For density matrices with distinct eigenvalues,
  `Papers.arxiv_2601_00266.IsHermitian.subentropy_eq` formally proves equality with the
  corrected Jozsa–Robb–Wootters eigenvalue formula using `λ_j / (λ_j - λ_k)`.
- **Zero-weight conditional outcomes (`UnnormScrooge*`, `ProjectedGenerator.lean`,
  `TemporalProjected*`)**: Every projected-ensemble bound in `UnnormScroogeApprox.lean`,
  `ProjectedGenerator.lean`, `TemporalProjected.lean`, and `TemporalProjectedConvergence.lean`
  holds unconditionally without assuming `∀ z, 0 < ⟨z | σ_B | z⟩`, by proving that outcomes with
  `⟨z | σ_B | z⟩ = 0` occur with probability zero (`projOutcomeProb = 0`) and restricting the
  proxy normalization sum to `{z | 0 < ⟨z | σ_B | z⟩}`.
- **Explicit order-`2k` relative-error constant (`ProjectedGenerator.lean`, `main_v8.tex:1851`)**:
  For `k ≥ 1`, `projens_2ktok_scrooge_repaired`, `projectedGenerator_2kdesign_bound`,
  `ctpq_projectedGenerator_bound`, and `ctpqGibbs_projectedGenerator_bound` instantiate Lemma 6
  at moment order `2 * k` with the explicit non-asymptotic constant
  `3 * 4 ^ (2 * k) * (2 * k - 1) * ‖σ‖₂` (matching `O(4^{2k} k ‖σ‖₂)` rather than the informal
  `O(4^k k ‖σ‖₂)` written in `main_v8.tex:1851`, both `O(‖σ‖₂)` at fixed `k`).

## Source & Attribution

- **Title**: *Nature is stingy: Universality of Scrooge ensembles in quantum many-body systems*
- **Author(s) / Attribution Parties**: Wai-Keong Mok, Tobias Haug, Wen Wei Ho, John Preskill
- **Copyright**: Copyright © 2026 Wai-Keong Mok, Tobias Haug, Wen Wei Ho, John Preskill (retained by
  the authors under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2601.00266> (`arXiv:2601.00266v3`, updated `2026-10-07`);
  DOI: <https://doi.org/10.1103/tb52-jxmx>; Phys. Rev. X 16, 041003 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/>
  (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source material and this adapted work are provided as-is
  without warranties of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation / Modification Notice**: This package (`Papers/arxiv_2601_00266/`, 29 modules)
  is an AI-generated Lean 4 formalization and companion documentation (`README.md`) adapted from
  `arXiv:2601.00266v3`. Mathematical definitions, theorem statements, and proofs have been
  translated into Lean 4, with the two remaining quantitative statement discrepancies formally
  disproved and repaired as documented in [Formalization Notes](#formalization-notes). No
  endorsement by, or affiliation with, the original authors is implied.
